From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_own place_puniq place_resolve place_read place_write place_pshr slice_uniq_place.
From lrust.typing Require Import uniq_util. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases place_fat.
Set Default Proof Using "Type".

(** * Slice borrows stored in places ([design_docs/layout-meta-and-slices.md], §14)

A struct [S { f: &mut [i32], g: &[i32] }] in a box [s: Box<S>] (an owned place,
[s ◁ₗown{32} …]). Its fields are fat pointers ([ptr_mty MKLen]); in the place, the field [f] is a
fat pointer node ([UniqLty (OfTy (slice_ty i32t)) α], [uniq_node]) and [g] the view of a shared
reference ([ShrLty … β]).
- [set_f]: [s.f[i] = v], at a runtime index [i]: the field is unfolded into the node
  ([type_unfold_oplace_uniq_instr], which also covers an unsized referent), the referent into the slice
  place of its elements ([type_vplace_ofty_to_slice_instr]), which is split at [i] and [1]
  at the nested borrow ([type_vplace_slice_*_instr]); the element is written with the
  generic [type_write_place_instr] at the place [( *( *s).f)[i]] (through the fat pointer
  [( *s).f]); everything is folded back;
- [get_g]: [s.g[1]], a constant index below the shared reference in the place: in the view of
  its referent, the leaf becomes the slice place ([type_vplace_ofty_to_slice_instr]), split at
  [1] and [1] ([type_vplace_slice_split_const_instr],
  [type_vplace_slice_subslice_to_array_instr]; the preconditions give [2 ≤ len]), the element
  read with the generic [type_read_place_instr], the view changed back by the converse rules;
- [local_rw]: [x = b[i]; b[i] = v] for [b: Box<&mut [i32]>] (a local of type [&mut [i32]]): the
  place [b ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α] (the fat pointer node directly below the
  box), its slice place, the element read and written;
- [borrow_elem]: [&mut b[i]] at a local lifetime (the generic [type_borrow_place_instr]), the
  lifetime ended and the element unblocked ([unblock_tctx_oplace_deep]), folded back. *)

Section slice_field.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.
  Local Definition Sl : syn_typel := [uniq_borₛ Sₛ; at_thin_ptrₛ Sₛ].
  Local Definition SL := c_layout [ptr_mty MKLen; ptr_mty MKLen].
  Local Definition S (α β: lft) := struct_ty SL +[(&uniq{α} St)%T; (&shr{β} St)%T].

  (** The field [f] (below [s]), the element [i] of its referent. *)
  Notation Kf α β := (PField SL +[] PHole +[OfTy (&shr{β} St)%T]).
  Notation Kfu α β := (POwn 32 (PField SL +[] (PUniq α PHole) +[OfTy (&shr{β} St)%T])).
  Notation Ks1 vi := (PConcatR (SliceLty (OfTy i32t)) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty (OfTy i32t))
    (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel α β vi := (POwn 32 (PField SL +[] (PUniq α (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi)))) +[OfTy (&shr{β} St)%T])).

  (** The place [s.f[i]]: the element [i] of the referent of the fat pointer [( *s).f]. *)
  Notation f_elem s i := (PEElem (PESubL (ConstLength 1) (PESubR (VariableLength i)
    (syn_bsize i32ₛ) ((PEVal s) .*{structₛ SL Sl} .[struct_offset SL Sl 0] .*{Sₛ})))).

  Lemma Kel_vexpr α β (vs vi: val) : pctx_vexpr (Kel α β vi) vs = pe_addr (f_elem vs vi).
  Proof. done. Qed.

  Definition ret_s : predl_trans' [boxₛ (structₛ SL Sl)] (boxₛ (structₛ SL Sl)) :=
    λ post '-[s], post s.

  (*
  ```
  struct S<'a, 'b> { f: &'a mut [i32], g: &'b [i32] }
  fn set_f(mut s: Box<S>, i: usize, v: i32) -> Box<S> { s.f[i] = v; s }
  ```
  *)
  Definition set_f : expr := (
    (Skip;; Skip);;                                              (* *s.f as a place *)
    (Skip;; Skip);;                                              (* its slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* its element i *)
    pe_addr (f_elem "s" "i") <-{MInt i32} "v";;                            (* s.f[i] = v *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold s.f *)
    jump: "return" ["s"])%E.

  Lemma set_f_type ϝ α β (k vs vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; ϝ ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 32 (S α β)] } ret_s]
        +[vs ◁ᵥ own_ty 32 (S α β); vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv set_f))))
        (λ post '-[((l, _), -[u; r]); i; v], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) u) ∧
          ∀ u': ~~ (uniq_borₛ Sₛ),
            uniq_bor_current u' = <[Z.to_nat i := v]> (uniq_bor_current (𝔄:=Sₛ) u) →
            uniq_bor_future u' π = uniq_bor_future (𝔄:=Sₛ) u π →
            ∀ fb, post ((l, fb), -[u'; r]) mask π)%type).
  Proof.
    rewrite /set_f. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as an owned place, its fields *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T]). }
      (* *s.f as a place: the fat pointer node *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vs 32 (Kf α β) St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* its slice place *)
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vs (Kfu α β) i32t);
          [done|solve_typing]).
      (* its element i *)
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ vs (Kfu α β) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ vs (Kfu α β) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (Kfu α β) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      (* s.f[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr α β).
        eapply (type_write_place_instr _ _ _ vs vv (Kel α β vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place *)
      tyseq (apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (Kfu α β) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ vs (Kfu α β) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_path_instr _ _ _ vs (Kfu α β) PHole i32t vi);
          [done|done|solve_typing]).
      (* fold s.f *)
      tyseq (apply (type_vplace_slice_to_ofty_instr _ _ _ vs (Kfu α β) i32t); [done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_oplace_uniq_instr _ _ _ vs 32 (Kf α β) St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans;
          [apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T])|].
        apply tctx_oplace_to_own. }
      ty_jump_ret with (apply resolve_tctx_cons_just; apply resolve_tctx_nil).
    }
    intros post [[[l bs] [u [r []]]] [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_s /=.
    destruct u as [[[[[l' xs] ξi] d0] g0] idx0]. simpl. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d g idx.
    rewrite (_: ∀ (l: list Z), match l with [] => [] | x :: xs' => x :: xs' end = l); [|by intros []].
    rewrite !take_drop. apply Hspec.
    - simpl. rewrite drop_0 insert_take_drop //.
    - rewrite /uniq_bor_future !vπ_uniq_bor /=. apply (uniq_prvar_app_irrel (𝔄:=Sₛ)).
  Qed.
  (** The field [g] (below [s]), the element [1] of its referent, below the shared reference. *)
  Notation Kg α := (PField SL +[OfTy (&uniq{α} St)%T] PHole +[]).
  (** The referent of [( *s).g] in the view, and the part [[1..2]] of its slice place. *)
  Notation Kgv α β := (POwn 32 (PField SL +[OfTy (&uniq{α} St)%T] (PShr β PHole) +[])).
  Notation Kg1 := (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1))
    (ConstLength 1)).
  Notation Lg := (ConcatLty (SliceLty (OfTy i32t))
    (ConcatLty (ArrayLty 1 (OfTy i32t)) (SliceLty (OfTy i32t)) (ConstLength 1)) (ConstLength 1)).
  Notation Kr α β := (POwn 32 (PField SL +[OfTy (&uniq{α} St)%T] (PShr β (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty (OfTy i32t)) (ConstLength 1)) (ConstLength 1))) +[])).

  (** The place [s.g[1]]: the element [1] of the referent of the shared reference [( *s).g]. *)
  Notation g_elem s := (PEElem (PESubL (ConstLength 1) (PESubR (ConstLength 1)
    (syn_bsize i32ₛ) ((PEVal s) .*{structₛ SL Sl} .[struct_offset SL Sl 1] .*{Sₛ})))).

  Lemma Kr_vexpr α β (vs: val) : pctx_vexpr (Kr α β) vs = pe_addr (g_elem vs).
  Proof. done. Qed.

  Definition ret_sx : predl_trans' [boxₛ (structₛ SL Sl); i32ₛ] (Π! [boxₛ (structₛ SL Sl); i32ₛ]) :=
    λ post '-[s; x], post -[s; x].

  (*
  ```
  fn get_g(s: Box<S>) -> (Box<S>, i32) { let x = s.g[1]; (s, x) }
  ```
  *)
  Definition get_g : expr := (
    (Skip;; Skip);;                                              (* *s.g as a view *)
    (Skip;; Skip);;                                              (* its slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* its element 1 *)
    let: "x" := !ᶜ{MInt i32} (pe_addr (g_elem "s")) in                     (* s.g[1] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the view back *)
    (Skip;; Skip);;                                              (* the leaf back *)
    (Skip;; Skip);;                                              (* fold s.g *)
    jump: "return" ["s"; "x"])%E.

  Lemma get_g_type ϝ α β (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; ϝ ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 32 (S α β); vhd (vtl v) ◁ᵥ i32t] } ret_sx]
        +[vs ◁ᵥ own_ty 32 (S α β)]
        (subst "return" k (subst "s" vs get_g))
        (λ post '-[((l, _), -[u; r])], λ mask π,
          (2 ≤ length r.2 ∧ ∀ fb, post -[((l, fb), -[u; r]); (r.2 !!! 1%nat)] mask π)%type).
  Proof.
    rewrite /get_g. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T]). }
      (* *s.g as a view *)
      tyapply type_seq.
      { apply (type_unfold_oplace_shr_instr _ _ _ vs 32 (Kg α) β St). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* its slice place *)
      tyapply type_seq.
      { apply (type_vplace_ofty_to_slice_instr _ _ _ vs (Kgv α β) i32t); [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* its element 1: split at 1 and 1, for 2 ≤ len *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (Kgv α β) PHole i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (Kgv α β)
          (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) i32t 1); [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (Kgv α β) Kg1 i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.g[1] *)
      tyapply type_let.
      { rewrite -(Kr_vexpr α β).
        apply (type_read_place_instr _ _ _ vs (Kr α β) (OfTy i32t) i32t static);
          [done|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). pe_simpl_subst.
      (* the view back *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (Kgv α β) Kg1 i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (Kgv α β)
          (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) i32t 1); [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (Kgv α β) PHole i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* the leaf back *)
      tyapply type_seq.
      { apply (type_vplace_slice_to_ofty_instr _ _ _ vs (Kgv α β) i32t); [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold s.g *)
      tyapply type_seq.
      { apply (type_fold_oplace_shr_instr _ _ _ vs 32 (Kg α) β St). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans;
          [apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T])|].
        apply tctx_oplace_to_own. }
      ty_jump_ret.
    }
    intros post [[[l bs] [u [r []]]] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sx /=.
    intros [Hl Hpost].
    destruct r as [lr [|y0 [|y1 ys]]]; simpl in *; [lia|lia|]. split_and!; [lia|lia|done|apply Hpost].
  Qed.
  (** A slice borrow in a box (or a local): [b ◁ₗown{16} UniqLty (OfTy St) α] after the unfolding
      of [*b], the place of §14 ([design_docs/layout-meta-and-slices.md]). *)
  Notation Kb α := (POwn 16 (PUniq α PHole)).
  Notation Kbe α vi := (POwn 16 (PUniq α (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi))))).

  (** The place [b[i]]: the element [i] of the referent of the borrow [*b]. *)
  Notation b_elem b i := (PEElem (PESubL (ConstLength 1) (PESubR (VariableLength i)
    (syn_bsize i32ₛ) ((PEVal b) .*{uniq_borₛ Sₛ} .*{Sₛ})))).

  Lemma Kbe_vexpr α (vb vi: val) : pctx_vexpr (Kbe α vi) vb = pe_addr (b_elem vb vi).
  Proof. done. Qed.

  Lemma Kbe_vptr α (vb vi: val) : pctx_vptr (Kbe α vi) vb = pe_ptr (b_elem vb vi).
  Proof. done. Qed.

  Definition ret_bx : predl_trans' [boxₛ (uniq_borₛ Sₛ); i32ₛ]
      (Π! [boxₛ (uniq_borₛ Sₛ); i32ₛ]) := λ post '-[b; x], post -[b; x].

  (*
  ```
  fn local_rw(mut b: Box<&mut [i32]>, i: usize, v: i32) -> (Box<&mut [i32]>, i32) {
      let x = b[i]; b[i] = v; (b, x)          // through the borrow in the box
  }
  ```
  *)
  Definition local_rw : expr := (
    (Skip;; Skip);;                                              (* **b as a place *)
    (Skip;; Skip);;                                              (* its slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* its element i *)
    let: "x" := !ᶜ{MInt i32} (pe_addr (b_elem "b" "i")) in                 (* x = b[i], through the borrow *)
    pe_addr (b_elem "b" "i") <-{MInt i32} "v";;                            (* b[i] = v, through the borrow *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold *b *)
    jump: "return" ["b"; "x"])%E.

  Lemma local_rw_type ϝ α (k vb vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 16 (&uniq{α} St); vhd (vtl v) ◁ᵥ i32t] } ret_bx]
        +[vb ◁ᵥ own_ty 16 (&uniq{α} St); vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv local_rw))))
        (λ post '-[((l, _), u); i; v], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) u) ∧
          ∀ u': ~~ (uniq_borₛ Sₛ),
            uniq_bor_current u' = <[Z.to_nat i := v]> (uniq_bor_current (𝔄:=Sₛ) u) →
            uniq_bor_future u' π = uniq_bor_future (𝔄:=Sₛ) u π →
            ∀ fb, post -[((l, fb), u'); uniq_bor_current (𝔄:=Sₛ) u !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /local_rw. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* **b as a place: b ◁ₗown{16} UniqLty (OfTy St) α *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) i32t);
          [done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      (* x = b[i], through the borrow *)
      tyapply type_let.
      { rewrite -(Kbe_vexpr α).
        apply (type_read_place_instr _ _ _ vb (Kbe α vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). pe_simpl_subst.
      (* b[i] = v, through the borrow *)
      tyapply type_seq.
      { rewrite -(Kbe_vexpr α).
        eapply (type_write_place_instr _ _ _ vb vv (Kbe α vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyseq (apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_ofty_instr _ _ _ vb (Kb α) i32t); [done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      ty_jump_ret with (apply resolve_tctx_cons_just; apply resolve_tctx_nil).
    }
    intros post [[[l bs] u] [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_bx /=.
    destruct u as [[[[[l' xs] ξi] d0] g0] idx0]. simpl. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d g idx.
    rewrite (_: ∀ (l: list Z), match l with [] => [] | x :: xs' => x :: xs' end = l); [|by intros []].
    rewrite !take_drop.
    rewrite (list_lookup_total_correct xs (Z.to_nat i) x Hx) in Hspec. apply Hspec.
    - simpl. rewrite drop_0 insert_take_drop //.
    - rewrite /uniq_bor_future !vπ_uniq_bor /=. apply (uniq_prvar_app_irrel (𝔄:=Sₛ)).
  Qed.
  Definition ret_b : predl_trans' [boxₛ (uniq_borₛ Sₛ)] (boxₛ (uniq_borₛ Sₛ)) :=
    λ post '-[b], post b.

  (*
  ```
  fn borrow_elem(mut b: Box<&mut [i32]>, i: usize) -> Box<&mut [i32]> {
      { let e = &mut b[i]; }   // a borrow of the element, at a local lifetime
      b
  }
  ```
  *)
  Definition borrow_elem : expr := (
    (Skip;; Skip);; (Skip;; Skip);;                              (* the slice place of *b *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* its element i *)
    Newlft;;                                                     (* β *)
    let: "e" := &ᵘ (pe_ptr (b_elem "b" "i")) in                           (* &mut b[i], at β *)
    Skip;;                                                       (* drop e *)
    Endlft;;                                                     (* end β: unblock b[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold *b *)
    jump: "return" ["b"])%E.

  (** For [i < len]: some box is returned (the value of the element after the borrow is not
      tracked by this specification). *)
  Lemma borrow_elem_type ϝ α (k vb vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 16 (&uniq{α} St)] } ret_b]
        +[vb ◁ᵥ own_ty 16 (&uniq{α} St); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi borrow_elem)))
        (λ post '-[(_, u); i], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) u) ∧ ∀ b', post b' mask π)%type).
  Proof.
    rewrite /borrow_elem. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) i32t);
          [done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut b[i], at β *)
      tyapply type_let.
      { rewrite -(Kbe_vptr α).
        apply (type_borrow_place_instr _ _ _ vb (Kbe α vi) β i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). pe_simpl_subst.
      (* drop e *)
      tyapply type_seq.
      { apply (type_resolve_val_instr ve (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock b[i] *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (PUniq α (PConcatR (SliceLty (OfTy i32t))
            (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty (OfTy i32t)) (ConstLength 1))
            (VariableLength (of_val vi)))) i32t);
            [done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      tyseq (apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_ofty_instr _ _ _ vb (Kb α) i32t); [done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      ty_jump_ret with (apply resolve_tctx_cons_just; apply resolve_tctx_nil).
    }
    intros post [[[l bs] u] [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=.
    destruct u as [[[[[l' xs] ξi] d0] g0] idx0]. simpl. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros m1 _ _ [x' []] _. simpl. intros. apply Hspec.
  Qed.
End slice_field.
