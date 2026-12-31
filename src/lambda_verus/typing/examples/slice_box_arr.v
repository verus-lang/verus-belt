From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_box_place slice_box_arr
  minirust_ops place_view tstruct.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Boxes inside the elements of the slice place of an array

[set_box_arr] is [set_box] ([slice_box.v]) for [a: &mut [(Box<u64>, u64); 4]]: the referent is the
slice place of its elements ([AsSliceLty]), the elements and then the boxes of the column [.0]
unfolded at once ([type_vplace_asslice_unfold_own_at_instr]), the element [i] focused, the pointee
of its box borrowed at a local lifetime [β] and absorbed below the box
([type_vplace_asslice_absorb_instr] at [pctx_cpos]), written, and at the end of [β] the column
unblocked through the boxes ([unblock_tctx_vplace_asslice_col_cpos]); the boxes, the elements and
the array folded back.

[set_tail_box] is [set_box] for the unsized tail of the referent of [b: &mut T] ([struct T { len:
usize, data: [(Box<u64>, u64)] }]): the boxes of the column unfolded at the tail (in [Owned 0] mode
at a fat position, where the backend is [[]]), and at the end of [β] the column unblocked through
the boxes there ([unblock_tctx_vplace_slice_col_tail_cpos]). *)

Section slice_box_arr.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Notation bxt := (own_ty (ty_bsize u64t) u64t).
  Notation bxₛ := (boxₛ u64ₛ).
  Local Definition PL := c_layout [syn_mty bxₛ; MInt u64].
  Local Definition Pl := [bxₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[bxt; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  (** A default value of an element. *)
  Local Definition dflt : ~~ Pₛ := -[((inhabitant, []), 0%Z); 0%Z].

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  (** The element place type with the box of the field [.0] unfolded. *)
  Notation P1 := (pctx_plug Kf0 (OwnPtrLty (ty_bsize u64t) (OfTy u64t))).
  (** The pointee of the box of the field [.0] of a pair. *)
  Notation Kb0 := (PField PL +[] (POwn (ty_bsize u64t) PHole) +[OfTy u64t]).
  (** The pointee of the box [.0] of the focused element [i] of the slice place of the array. *)
  Notation KelA vi := (PAsSlice 4 Pt (PSliceAt P1 (VariableLength (of_val vi)) dflt Kb0)).
  (** The place [*a[i].0] of the referent of the pointer [a] to the array. *)
  Notation fstbA a i := ((((PEIndex (VariableLength i) (syn_bsize Pₛ)
    (PEUnsize 4 ((PEVal a) .*{arrayₛ 4 Pₛ}))) .[struct_offset PL Pl 0]) .*{u64ₛ})).

  Lemma KelA_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (KelA vi)) va = pe_ptr (fstbA va vi).
  Proof. done. Qed.

  Local Definition vals (xs: list (~~ Pₛ)) : list (Z * Z) := (λ x, ((phd x).2, phd (ptl x))) <$> xs.

  (*
  ```
  fn set_box_arr<'a>(a: &'a mut [(Box<u64>, u64); 4], i: usize, v: u64) -> &'a mut [(Box<u64>, u64); 4] {
      'β: { let r = &mut *a[i].0; *r = v; }
      a
  }
  ```
  *)
  Definition set_box_arr : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* *a as the slice place of its elements *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the boxes a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fstbA "a" "i")) in                       (* &mut *a[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *.0 *)
    Seq Skip Skip;;                                                  (* the boxes folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* *a folded *)
    jump: "return" ["a"])%E.

  Definition ret_arr : predl_trans' [uniq_borₛ (arrayₛ 4 Pₛ)] (uniq_borₛ (arrayₛ 4 Pₛ)) :=
    λ post '-[a], post a.

  (** RustHorn's specification on the values as Rust sees them: the returned borrow has the
      current value of [a] with the pointee of the box of the element [i] at [v], and the final
      value of [a]. *)
  Definition set_box_arr_spec :
      predl_trans' [uniq_borₛ (arrayₛ 4 Pₛ); intₛ usize; u64ₛ] (uniq_borₛ (arrayₛ 4 Pₛ)) :=
    λ post '-[a; i; v], λ mask π, (Z.to_nat i < 4)%nat ∧
      ∀ a': ~~ (uniq_borₛ (arrayₛ 4 Pₛ)),
        vals (array_to_list (uniq_bor_current a')) = imap (λ j (x: Z * Z), if decide (j = Z.to_nat i)
          then (v, x.2) else x) (vals (array_to_list (uniq_bor_current a))) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma set_box_arr_type ϝ α (kr va vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (array_ty 4 Pt)] } ret_arr]
        +[va ◁ᵥ &uniq{α} (array_ty 4 Pt); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "v" vv set_box_arr)))) set_box_arr_spec.
  Proof.
    rewrite /set_box_arr. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; its referent as the slice place of its elements, unfolded; the boxes of
         the column .0 unfolded; a[i] focused *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ va α (array_ty 4 Pt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_asslice_instr _ _ _ va 4 (PUniq α PHole) Pt); solve_typing).
      tyseq (apply (type_vplace_asslice_unfold_struct_instr _ _ _ va 4 PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_vplace_asslice_unfold_own_at_instr _ _ _ va 4 Pt (ty_bsize u64t) Kf0
          (PUniq α PHole) u64t); [by left|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_asslice_focus_path_instr _ _ _ va 4 (PUniq α PHole) PHole Pt P1 vi);
          [done|done|by intros|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut *a[i].0, at β; the element i absorbed below the box *)
      tylet (rewrite -(KelA_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (KelA vi)) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_asslice_absorb_instr _ _ _ va 4 (PUniq α PHole) Pt Kb0 u64t β
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing]).
      (* r as a place, *r = v, r as a borrow, r dropped *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vv (PUniq β PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column *.0 through the boxes *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_asslice_col_cpos _ 4 (PUniq α PHole) Pt Kb0 u64t β);
            [done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the boxes, the elements and *a folded; a as a borrow *)
      tyseq (apply (type_vplace_asslice_fold_own_at_instr _ _ _ va 4 Pt (ty_bsize u64t) Kf0
          (PUniq α PHole) u64t); [done|done|solve_typing]).
      tyseq (apply (type_vplace_asslice_fold_struct_instr _ _ _ va 4 PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_fold_vplace_asslice_instr _ _ _ va 4 (PUniq α PHole) Pt); solve_typing).
      tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [a [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_arr /=.
    destruct a as [[[[[la xsa] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    intros [Hi Hspec]. split.
    { refine (eq_ind _ (λ k, (Z.to_nat i < k)%nat) Hi _ _). symmetry. apply (length_array_to_list (𝔄:=Pₛ) (n:=4)). }
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [[[[[[l' xs'] ξ'] d'] g'] idx'] ζm']. simpl in Hx'. injection Hx' as -> -> -> -> -> ->.
    apply Hspec.
    - have Hzw : ∀ j y z, array_to_list xsa !! j = Some y → zs !! j = Some z →
        (λ x : ~~ Pₛ, ((phd x).2, phd (ptl x))) (pctx_wset Kb0 y z.1 z.2) =
          (if decide (j = Z.to_nat i) then (v, (phd (ptl y))) else ((phd y).2, phd (ptl y))).
      { intros j y z Hy Hzj. have Hzv := Hz j y z Hy Hzj. destruct y as [[[yl yb] y0] [y1' []]].
        have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false] = [false; false] ++ fcode n ++ [false] by done.
        rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
        case_decide as Hc; rewrite col_path_elem in Hc.
        + simpl. rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl in Hzv. by rewrite Hzv.
        + have Hj : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
          subst j. simpl. rewrite decide_True; [|by rewrite Hk].
          cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
          rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u64ₛ) y0 v) Hres'. done. }
      destruct xsa as [e0 [e1 [e2 [e3 []]]]].
      destruct zs as [|z0 [|z1 [|z2 [|z3 [|]]]]]; try discriminate Hl.
      rewrite /vals /=. rewrite (Hzw 0%nat e0 z0) // (Hzw 1%nat e1 z1) // (Hzw 2%nat e2 z2) // (Hzw 3%nat e3 z3) //.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=arrayₛ 4 Pₛ)).
  Qed.

  Local Lemma zip_with_fmap_imap {A B C D} (f: A → B → C) (h: C → D) (g: nat → A → D)
      (xs: list A) (zs: list B) :
    length zs = length xs → (∀ j x z, xs !! j = Some x → zs !! j = Some z → h (f x z) = g j x) →
    h <$> zip_with f xs zs = imap g xs.
  Proof.
    intros Hl H. apply list_eq=> j. rewrite list_lookup_fmap lookup_zip_with list_lookup_imap.
    destruct (xs !! j) as [x|] eqn:Hx; simpl; [|done].
    destruct (zs !! j) as [z|] eqn:Hz; simpl.
    - f_equal. by apply H.
    - exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hx. lia.
  Qed.

  (** ** The column unblocked through the boxes at the unsized tail of a referent: [set_tail_box] *)

  (** [struct T { len: usize, data: [(Box<u64>, u64)] }] (the head [S_head] of [examples/tstruct.v]). *)
  Local Definition Tₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ Pₛ]).
  Local Definition T_ty : type Tₛ := tstruct_ty S_head (+[int_ty usize] h++ +[slice_ty Pt]).
  Local Definition T_data_offset : nat := tstruct_toffset S_head [intₛ usize] (syn_align Pₛ).

  Lemma T_goffsets_data : tstruct_goffsets S_head [intₛ usize; sliceₛ Pₛ] PMThin !! 1%nat = Some T_data_offset.
  Proof.
    change [intₛ usize; sliceₛ Pₛ] with ([intₛ usize] ++ [sliceₛ Pₛ]).
    rewrite tstruct_goffsets_snoc lookup_app_r length_tstruct_offsets //.
  Qed.

  (** The context [K] in the tail [data] of [T]. *)
  Notation Kd K := (GPField S_head true +[OfTy (int_ty usize)] K +[]).
  Notation Kr α := (PUniq α (PHole (𝔅:=Tₛ))).
  Notation Krd α := (PUniq α (Kd (PHole (𝔅:=sliceₛ Pₛ)))).
  (** The pointee of the box [.0] of the focused element [i] of the tail. *)
  Notation KelT vi := (PSliceAt P1 (VariableLength (of_val vi)) dflt Kb0).
  (** The place [*( *b).data[i].0] of the pointer [b]. *)
  Notation rfstb b i := ((((PEIndex (VariableLength i) (syn_bsize Pₛ)
    ((PEVal b) .*{Tₛ} .[T_data_offset; MKLen])) .[struct_offset PL Pl 0]) .*{u64ₛ})).

  Lemma KelT_ref_vptr α (vb vi: val) :
    pctx_vptr (PUniq α (Kd (KelT vi))) vb = pe_ptr (rfstb vb vi).
  Proof. by rewrite /pctx_vptr /= T_goffsets_data. Qed.

  (*
  ```
  struct T { len: usize, data: [(Box<u64>, u64)] }
  fn set_tail_box<'a>(b: &'a mut T, i: usize, v: u64) -> &'a mut T {
      'β: { let r = &mut *b.data[i].0; *r = v; }
      b
  }
  ```
  *)
  Definition set_tail_box : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* its referent unfolded *)
    Seq Skip Skip;;                                                  (* the tail as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the boxes data[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( *b).data[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (rfstb "b" "i")) in                       (* &mut *b.data[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *.0 *)
    Seq Skip Skip;;                                                  (* the boxes folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* the tail as a leaf *)
    Seq Skip Skip;;                                                  (* the referent folded *)
    jump: "return" ["b"])%E.

  Definition ret_tr : predl_trans' [uniq_borₛ Tₛ] (uniq_borₛ Tₛ) := λ post '-[b], post b.

  (** RustHorn's specification on the values as Rust sees them: the returned borrow has the
      current value of [b] with the pointee of the box of the element [i] of its tail at [v], and
      the final value of [b]. *)
  Definition set_tail_box_spec : predl_trans' [uniq_borₛ Tₛ; intₛ usize; u64ₛ] (uniq_borₛ Tₛ) :=
    λ post '-[b; i; v], λ mask π, (Z.to_nat i < length (phd (ptl (uniq_bor_current b))))%nat ∧
      ∀ b': ~~ (uniq_borₛ Tₛ),
        phd (uniq_bor_current b') = phd (uniq_bor_current b) →
        vals (phd (ptl (uniq_bor_current b'))) = imap (λ j (x: Z * Z), if decide (j = Z.to_nat i)
          then (v, x.2) else x) (vals (phd (ptl (uniq_bor_current b)))) →
        uniq_bor_future b π = uniq_bor_future b' π →
        post b' mask π.

  Lemma set_tail_box_type ϝ α (kr vb vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} T_ty] } ret_tr]
        +[vb ◁ᵥ &uniq{α} T_ty; vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "v" vv set_tail_box)))) set_tail_box_spec.
  Proof.
    rewrite /set_tail_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its referent unfolded, the tail as a slice place, the elements and the
         boxes of the column .0 unfolded; the element i focused *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α T_ty). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_tstruct_instr _ _ _ vb S_head (Kr α) +[int_ty usize] Pt);
          [done|solve_typing]).
      tyseq (apply (type_tstruct_tail_to_slice_instr _ _ _ vb S_head (Kr α) +[OfTy (int_ty usize)] Pt);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb PL (Krd α)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ vb (ty_bsize u64t) Kf0 (Krd α) u64t);
          [by left|done|done|done|by intros; right|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Krd α) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut *b.data[i].0, at β; the element i absorbed below the box *)
      tylet (rewrite -(KelT_ref_vptr α vb vi);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (Kd (KelT vi))) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ vb (Krd α) Kb0 u64t β (VariableLength vi));
          [done|done|done|done|by right|solve_typing]).
      (* r as a place, *r = v, r as a borrow, r dropped *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vv (PUniq β PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column *.0 through the boxes at the tail of the referent *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_tail_cpos _ (Kr α) (Kd PHole) Kb0 u64t β);
            [done|done|done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the boxes and the elements folded; the tail as a leaf; the referent folded; b as a borrow *)
      tyseq (apply (type_vplace_slice_fold_own_at_instr _ _ _ vb (ty_bsize u64t) Kf0 (Krd α) u64t);
          [done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ vb PL (Krd α)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_tstruct_slice_to_tail_instr _ _ _ vb S_head (Kr α) +[OfTy (int_ty usize)] Pt);
          [done|done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_vplace_tstruct_instr _ _ _ vb S_head (Kr α) +[int_ty usize] Pt);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [b [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_tr /=.
    destruct b as [[[[[lb [len [data []]]] ξb] db] gb] idxb]. cbn [uniq_bor_current] in *.
    intros [Hi Hspec]. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [b' ζm']. simpl in Hx'. subst b'.
    apply Hspec.
    - done.
    - simpl. rewrite /vals imap_fmap. apply zip_with_fmap_imap; [done|]. intros j y z Hy Hzj.
      have Hzv := Hz j y z Hy Hzj. destruct y as [[[yl yb] y0] [y1' []]].
      have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false; true] =
        [false; false] ++ fcode n ++ [false; true] by done.
      rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + simpl. rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl in Hzv. by rewrite Hzv.
      + have Hj : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
        subst j. simpl. rewrite decide_True; [|by rewrite Hk].
        cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
        rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u64ₛ) y0 v) Hres'. done.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=Tₛ)).
  Qed.
End slice_box_arr.
