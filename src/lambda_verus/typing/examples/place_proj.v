From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor array slice
  place_own place_proj_rules.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Place rules at a projection sequence ([design_docs/deep-projection-rules.md])

- [replace_at]: [let r = x[i]; x[i] = v; (x, r)] on [x: Box<[i32; 3]>] (as [replace_at] of
  [slice_index.v]), with one rule for the read and one for the write
  ([type_read_proj_instr], [type_write_proj_instr]), at the projections [[PjIndex i]];
- single instructions: [x.f[i]] for [x: Box<S>] (a read at [[PjField 1; PjIndex i]]),
  [( *w)[i]] for a root [w: &mut [i32; 3]] (a read below the borrow), [&mut ( *p)[i]] for a
  local [p: &mut [i32; 3]] blocking the whole array ([type_borrow_proj_instr]), [&mut ( *b)[i]]
  for a local [b: &mut [i32]] blocking the whole slice (the slice example of
  [design_docs/deep-projection-rules.md]), [&s.f[i]] for a shared root [s: &S]
  ([type_share_proj_instr]). The derivations of the elaboration are found by [solve_proj_rd]
  (reads), [solve_proj_unf] and [solve_proj_ctx]. *)

Section place_proj.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition At := array_ty 3 i32t.
  Local Definition Aₛ := arrayₛ 3 i32ₛ.

  (** The element at the index [i] of an array place [a] of [3] elements, through the slice of
      the array (the first element of [a[i..]]); [sidx s i] the same for a slice place [s]. *)
  Notation sidx s i := (PEElem (PESubL (ConstLength 1)
    (PESubR (VariableLength i) (syn_bsize i32ₛ) s))).
  Notation aidx a i := (sidx (PEUnsize 3 a) i).


  (*
  ```
  fn replace_at(mut x: Box<[i32; 3]>, i: usize, v: i32) -> (Box<[i32; 3]>, i32) {
      let r = x[i]; x[i] = v; (x, r)
  }
  ```
  *)
  Definition replace_at : expr := (
    let: "r" := skips 48 (!ᶜ{MInt i32} (pe_addr (aidx ((PEVal "x") .*{Aₛ}) "i")))%E in
    (skips 160 (pe_addr (aidx ((PEVal "x") .*{Aₛ}) "i") <-{MInt i32} "v")%E);;
    jump: "return" ["x"; "r"])%E.

  Definition ret_az : predl_trans' [boxₛ Aₛ; i32ₛ] (Π! [boxₛ Aₛ; i32ₛ]) :=
    λ post '-[a; z], post -[a; z].

  Lemma replace_at_type ϝ (k vx vi vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 12 At; vhd (vtl v) ◁ᵥ i32t] } ret_az]
        +[vx ◁ᵥ own_ty 12 At; vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "x" vx (subst "i" vi (subst "v" vv replace_at))))
        (λ post '-[((l, _), a); i; v], λ mask π, ((i < 3)%Z ∧ ∀ fb,
          post -[((l, fb), parray_set 3 a (<[Z.to_nat i := v]> (array_to_list a)));
                 array_to_list a !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /replace_at. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* let r = x[i] *)
      tylet (eapply (type_read_proj_instr _ _ _ vx (POwn 12 PHole) _ [PjIndex vi] At);
          [solve_proj_rd|apply _|solve_typing|solve_proj_skips; reflexivity|simpl; lia]).
      iIntros (vr). pe_simpl_subst.
      (* x[i] = v *)
      tyseq (eapply (type_write_proj_instr _ _ _ vx vv (POwn 12 PHole) [PjIndex vi] At);
          [solve_proj_unf|done|apply resolve_just|solve_typing|solve_proj_skips; reflexivity|simpl; lia]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_to_own. }
      ty_jump_ret with (apply resolve_tctx_just).
    }
    intros post [[[l bs] a] [i [v []]]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_az /=.
    split; [split; [lia|done]|]. intros x1 ->. split; [split; [lia|done]|].
    intros _ fb _ x1 ->. rewrite (_: ∀ (l: list Z), match l with [] => [] | x :: xs' => x :: xs' end = l); [|by intros []]. rewrite !take_drop /=. exact (Hspec _).
  Qed.
  (** ** Single instructions at projections *)

  Local Definition Sl : syn_typel := [i32ₛ; Aₛ].
  Local Definition SL := c_layout [MInt i32; array_mty (MInt i32) 3].
  Notation St := (struct_ty SL +[i32t; array_ty 3 i32t]).

  (** [x.f[i]] for [x: Box<S>], [S { a: i32, f: [i32; 3] }]: a read at [[PjField 1; PjIndex i]]. *)
  Lemma read_field_index ϝ I (vx vi: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vx ◁ₗown{16} OfTy St; vi ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (aidx ((PEVal vx) .*{structₛ SL Sl} .[struct_offset SL Sl 1]) vi)))%E)
      (λ v, +[v ◁ᵥ i32t; vx ◁ₗown{16} OfTy St; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧
        post -[array_to_list (phd (ptl x.1.2)) !!! Z.to_nat i; x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vx (POwn 16 PHole) _ [PjField 1; PjIndex vi] St);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; reflexivity|simpl; lia]. }
    intros post [[[l x] ζm] [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|].
    intros x1 ->. done.
  Qed.

  (** [( *w)[i]] for a unique borrow [w: &mut [i32; 3]] at the root ([w ◁ₗ{α} OfTy At]): a read
      below the borrow (the array is the whole referent). *)
  Lemma read_uniq_index ϝ α I (vw vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vw ◁ₗ{α} OfTy At; vi ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (aidx ((PEVal vw) .*{Aₛ}) vi)))%E)
      (λ v, +[v ◁ᵥ i32t; vw ◁ₗ{α} OfTy At; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧
        post -[array_to_list (uniq_bor_current (𝔄:=Aₛ) x.1) !!! Z.to_nat i; x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vw (PUniq α PHole) _ [PjIndex vi] At);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; reflexivity|simpl; lia]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|].
    intros x1 ->. by destruct x.
  Qed.

  (** [&mut ( *p)[i]] for a local [p: &mut [i32; 3]] ([p ◁ₗown{8} UniqLty (OfTy At) κ]), blocking
      the whole array: the array is reborrowed at [α] and the reborrow reborrowed at [i]
      ([type_borrow_proj_instr]; the sized analogue of the slice example of the design). *)
  Lemma borrow_whole_index ϝ κ α I (vp vi: val) :
    typed_instr [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I
      +[vp ◁ₗown{8} UniqLty (OfTy At) κ; vi ◁ᵥ int_ty usize]
      (skips 16 (&ᵘ (pe_ptr (aidx ((PEAt vp) .*{Aₛ}) vi)))%E)
      (λ v, +[v ◁ᵥ &uniq{α} i32t; vp ◁ₗown{8} UniqLty (UniqBlocked At α) κ; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧
        ∀ (mw: ~~ (uniq_borₛ Aₛ)) (me: ~~ (uniq_borₛ i32ₛ)),
          uniq_bor_current mw = uniq_bor_current (𝔄:=Aₛ) x.1.2 →
          uniq_bor_current me = array_to_list (uniq_bor_current (𝔄:=Aₛ) x.1.2) !!! Z.to_nat i →
          uniq_bor_future mw π = prfn_den (lty_rfn
            (pctx_plug (PAsSlice 3 i32t (Kidx i32t (VariableLength vi) inhabitant PHole))
              (UniqBlocked i32t α))
            (uniq_bor_current (𝔄:=Aₛ) x.1.2)
            [(pctx_vpath (PUniq α (PAsSlice 3 i32t (Kidx i32t (VariableLength vi) inhabitant PHole))),
              uniq_bor_ξi me)] []) π →
          post -[me; (x.1, (pctx_vpath (𝔅:=Aₛ) (POwn 8 (PUniq κ PHole)), uniq_bor_ξi mw) :: x.2); i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_borrow_proj_instr _ _ _ vp (PLocal 8 (PUniq κ PHole)) α [PjIndex vi] At);
        [solve_proj_unf|done|done|solve_proj_side|solve_typing|solve_typing|
         solve_typing|solve_proj_side|solve_typing|solve_typing|solve_typing|solve_proj_skips; reflexivity|simpl; lia]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|].
    intros mw me ?? Hf. by apply Hp.
  Qed.

  (** [&mut ( *b)[i]] for a local [b: &mut [i32]] ([b ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α],
      the slice example of the design), blocking the whole slice: the slice is reborrowed whole
      at [β] (the fat pointer loaded from [b], [type_borrow_place_instr] at the whole referent), and the reborrow
      reborrowed at [i] ([type_borrow_proj_instr]). *)
  Lemma borrow_slice_whole ϝ α β I (vb vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; β ⊑ₗ [α]] I
      +[vb ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α; vi ◁ᵥ int_ty usize]
      (skips 16 (&ᵘ (pe_ptr (sidx ((PEAt vb) .*{sliceₛ i32ₛ}) vi)))%E)
      (λ v, +[v ◁ᵥ &uniq{β} i32t; vb ◁ₗown{16} UniqLty (UniqBlocked (slice_ty i32t) β) α;
        vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2) ∧
        ∀ (mw: ~~ (uniq_borₛ (sliceₛ i32ₛ))) (me: ~~ (uniq_borₛ i32ₛ)),
          uniq_bor_current mw = uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2 →
          uniq_bor_current me = uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2 !!! Z.to_nat i →
          uniq_bor_future mw π = prfn_den (lty_rfn
            (pctx_plug (Kidx i32t (VariableLength vi) inhabitant PHole) (UniqBlocked i32t β))
            (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2)
            [(pctx_vpath (PUniq β (Kidx i32t (VariableLength vi) inhabitant PHole)),
              uniq_bor_ξi me)] []) π →
          post -[me; (x.1, (pctx_vpath (𝔅:=sliceₛ i32ₛ) (POwn 16 (PUniq α PHole)), uniq_bor_ξi mw)
            :: x.2); i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_borrow_proj_instr _ _ _ vb (PLocal 16 (PUniq α PHole)) β [PjIndex vi]
        (slice_ty i32t));
        [solve_proj_unf|done|done|solve_proj_side|
         solve_typing|solve_typing|solve_typing|solve_proj_side|solve_typing|solve_typing|solve_typing|solve_proj_skips; reflexivity|
         simpl; lia]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|].
    intros mw me ?? Hf. by apply Hp.
  Qed.

  (** [&s.f[i]] for a shared reference [s: &S] at the root of a view ([s ◁ₗ ShrLty (OfTy St) β]):
      the shared borrow at [[PjField 1; PjIndex i]] ([type_share_proj_instr], the view is changed
      along the projections at once). *)
  Lemma share_shr_field_index ϝ β I (vs vi: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy St) β; vi ◁ᵥ int_ty usize]
      (Skip;; &ˢ (pe_ptr (proj_place (PShr β PHole) (PField SL +[OfTy i32t]
        (PAsSlice 3 i32t (Kidx i32t (VariableLength vi) inhabitant PHole)) +[]) vs)))
      (λ v, +[v ◁ᵥ &shr{β} i32t; vs ◁ₗ ShrLty (OfTy St) β; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧ ∀ l,
        post -[(l, array_to_list (phd (ptl x.1.2)) !!! Z.to_nat i); x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_instr _ _ _ vs (PShr β PHole) β (OfTy St) (OfTy St)
        [PjField 1; PjIndex vi] St); [solve_proj_ctx|done|done|
        by split|simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|]. apply Hp.
  Qed.

  (** [x.f[i]] for [x: Box<S>] while [*x] is shared at [β] ([ShrBlocked (OfTy St) β]): the leaf is
      read through its shared view at [β] ([type_read_proj_instr], [prd_shr]); the place does not
      change. *)
  Lemma read_shrblk_field_index ϝ β I (vx vi: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vx ◁ₗown{16} ShrBlocked (OfTy St) β; vi ◁ᵥ int_ty usize]
      (Skip;; !ᶜ{MInt i32} (pe_addr (proj_place (POwn 16 PHole) (PField SL +[OfTy i32t]
        (PAsSlice 3 i32t (Kidx i32t (VariableLength vi) inhabitant PHole)) +[]) vx)))
      (λ v, +[v ◁ᵥ i32t; vx ◁ₗown{16} ShrBlocked (OfTy St) β; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧
        post -[array_to_list (phd (ptl x.1.2)) !!! Z.to_nat i; x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vx (POwn 16 PHole) _ [PjField 1; PjIndex vi] St);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|rewrite /lty_num_skips /=; lia]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|].
    intros x1 ->. by destruct x.
  Qed.
End place_proj.
