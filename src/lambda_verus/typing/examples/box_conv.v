From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_own place_puniq place_resolve place_read place_write slice_own_place.
From lrust.typing Require Import uniq_util tyapply place_proj_cases place_fat.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Conversions of nested boxes below unique borrows
    ([design_docs/nested-box-slice-places.md], §3)

The pointee of a box in a place below a unique borrow is converted at the node of the box
([type_change_vplace_own_fat_instr], with the fat-hole conversions [fhole_conv_slice_unfold],
[fhole_conv_tstruct_unfold], [fhole_conv_tail_to_slice] and their converses): in [Owned] mode
below the innermost unique borrow, and in [Uniq] mode when the box is the whole referent of
the borrow.
- [get_bx]: [( **x)[i]] for [x: &mut Box<[i32]>] (the box is the whole referent);
- [set_sb]: [s.b[i] = v] for [s: &mut S2], [struct S2 { a: i32, b: Box<[i32]> }];
- [get_vkdata]: [( *v)[k].data[i]] for [v: &mut [Box<S>]], [struct S { len: usize, data: [i32] }]
  ([examples/tstruct.v]);
- [swap_elem]: a move out of an element of a nested box in an owned place. *)

Section box_conv.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Notation Sₛ := (sliceₛ i32ₛ).

  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).

  (** ** [( **x)[i]] for [x: &mut Box<[i32]>] *)
  Notation Kx κ nb := (PUniq κ (POwn nb (PHole (𝔅:=Sₛ)))).
  Notation Kxe κ nb vi := (PUniq κ (POwn nb (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi))))).

  Notation bx_elem x i := (Proj 0 (Load Na1Ord fat_mty x) +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kxe_vexpr κ nb (vx vi: val) : pctx_vexpr (Kxe κ nb vi) vx = bx_elem (of_val vx) (of_val vi).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_xr : predl_trans' [uniq_borₛ (boxₛ Sₛ); i32ₛ] (Π! [uniq_borₛ (boxₛ Sₛ); i32ₛ]) :=
    λ post '-[x; r], post -[x; r].

  (*
  ```
  fn get_bx(x: &mut Box<[i32]>, i: usize) -> (&mut Box<[i32]>, i32) { let r = ( **x)[i]; (x, r) }
  ```
  *)
  Definition get_bx : expr := (
    Skip;;                                                       (* x as a place *)
    (Skip;; Skip);;                                              (* unfold the box *x *)
    (Skip;; Skip);;                                              (* its pointee as a slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i *)
    let: "r" := !ᶜ{MInt i32} (bx_elem "x" "i") in               (* ( **x)[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);;                                              (* the pointee as a leaf *)
    (Skip;; Skip);;                                              (* fold the box *)
    jump: "return" ["x"; "r"])%E.

  Lemma get_bx_type ϝ κ nb (k vx vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} (own_ty nb (slice_ty i32t)); vhd (vtl v) ◁ᵥ i32t] } ret_xr]
        +[vx ◁ᵥ &uniq{κ} (own_ty nb (slice_ty i32t)); vi ◁ᵥ usizet]
        (subst "return" k (subst "x" vx (subst "i" vi get_bx)))
        (λ post '-[x; i], λ mask π,
          let xs := (uniq_bor_current x).2 in
          (Z.to_nat i < length xs ∧ ∀ fb d g idx,
            post -[uniq_bor_set_meta (uniq_bor_set_current x
              ((bx_loc (uniq_bor_current x), fb), xs)) d g idx; xs !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /get_bx. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vx κ (own_ty nb (slice_ty i32t))). }
      { solve_typing. } { reflexivity. }
      (* unfold the box *x, its pointee as the slice place of its elements *)
      tyapply type_seq.
      { apply (type_unfold_vplace_own_any_instr _ _ _ vx (PUniq κ PHole) nb (slice_ty i32t));
          [by right|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vx (PUniq κ PHole) nb PHole
          (OfTy (slice_ty i32t)) (SliceLty i32t)); [solve_typing|done|apply fhole_conv_slice_unfold|done|done|done|].
        apply lty_wf_to_slice_unfold; (done || by right). }
      { solve_typing. } { reflexivity. }
      (* the element i *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vx (Kx κ nb) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vx (Kx κ nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vx (Kx κ nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { rewrite -(Kxe_vexpr κ nb).
        apply (type_read_place_instr _ _ _ vx (Kxe κ nb vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* fold the slice place, the pointee as a leaf, fold the box *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vx (Kx κ nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vx (Kx κ nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vx (Kx κ nb) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vx (PUniq κ PHole) nb PHole
          (SliceLty i32t) (OfTy (slice_ty i32t))); [solve_typing|done|apply fhole_conv_slice_fold|done|done|done|].
        apply lty_wf_to_slice_fold; (done || by right). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vx (PUniq κ PHole) nb (slice_ty i32t)).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [x [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_xr /=.
    intros [Hi Hpost].
    have Hlt : (Z.to_nat i < length (uniq_bor_current x).2)%nat by lia.
    destruct (lookup_lt_is_Some_2 _ _ Hlt) as [y Hy].
    rewrite (list_lookup_total_correct _ _ _ Hy) in Hpost.
    split; [lia|]. intros Hk. rewrite Hk (drop_S _ y _ Hy) /=.
    split; [lia|]. split; [done|]. intros d g idx.
    move: (Hpost (bx_fbs (uniq_bor_current x)) d g idx).
    by rewrite /bx_fbs -!surjective_pairing uniq_bor_set_current_id.
  Qed.

  (** ** [( *v)[k].data[i]] for [v: &mut [Box<S>]]

      The element [k] of the slice place of the referent is a box ([Owned] mode below the
      borrow): unfolded into its node, its pointee converted into the place of the fields of
      [S] and the tail into the slice place of its elements, at the node. *)
  Local Definition Tₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).
  Local Definition Bs (nb: nat) := own_ty nb S_ty.
  Local Definition BTₛ := boxₛ Tₛ.
  Notation wT := (((loc_dummy, []), -[0%Z; []]) : ~~ BTₛ).
  Notation Kv1 nb vk := (PConcatR (SliceLty (Bs nb)) PHole (VariableLength (of_val vk))).
  Notation Kv2 nb vk := (PConcatR (SliceLty (Bs nb))
    (PConcatL PHole (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk))).
  Notation Kvb κ nb vk := (PUniq κ (PConcatR (SliceLty (Bs nb)) (PConcatL (PElem wT PHole)
    (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk)))).
  Notation Kvd κ nb vk := (PUniq κ (PConcatR (SliceLty (Bs nb)) (PConcatL (PElem wT
    (POwn nb (GPField S_head true +[OfTy usizet] (PHole (𝔅:=sliceₛ i32ₛ)) +[])))
    (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk)))).
  Notation Kve κ nb vk vi := (PUniq κ (PConcatR (SliceLty (Bs nb)) (PConcatL (PElem wT
    (POwn nb (GPField S_head true +[OfTy usizet] (PConcatR (SliceLty i32t)
      (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
      (VariableLength (of_val vi))) +[])))
    (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk)))).

  Notation velem v k i :=
    (Proj 0 (Load Na1Ord fat_mty (Proj 0 v +ₗ k * #(syn_bsize BTₛ))) +ₗ #S_data_off
      +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kve_vexpr κ nb (vv vk vi: val) :
    pctx_vexpr (Kve κ nb vk vi) vv = velem (of_val vv) (of_val vk) (of_val vi).
  Proof. by rewrite /= S_goffs_data /= !eval_path_of_val. Qed.

  Definition ret_vr : predl_trans' [uniq_borₛ (sliceₛ BTₛ); i32ₛ] (Π! [uniq_borₛ (sliceₛ BTₛ); i32ₛ]) :=
    λ post '-[v; r], post -[v; r].

  (*
  ```
  fn get_vkdata(v: &mut [Box<S>], k: usize, i: usize) -> (&mut [Box<S>], i32) {
    let r = ( *v)[k].data[i]; (v, r) }
  ```
  *)
  Definition get_vkdata : expr := (
    Skip;;                                                       (* v as a place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* ( *v)[k] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* unfold it, its fields, its tail *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* ( *v)[k].data[i] *)
    let: "r" := !ᶜ{MInt i32} (velem "v" "k" "i") in
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold ( *v)[k].data *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold ( *v)[k] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold *v *)
    Skip;;                                                       (* v as a borrow *)
    jump: "return" ["v"; "r"])%E.

  Lemma get_vkdata_type ϝ κ nb (k vv vk vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} (slice_ty (Bs nb)); vhd (vtl v) ◁ᵥ i32t] } ret_vr]
        +[vv ◁ᵥ &uniq{κ} (slice_ty (Bs nb)); vk ◁ᵥ usizet; vi ◁ᵥ usizet]
        (subst "return" k (subst "v" vv (subst "k" vk (subst "i" vi get_vkdata))))
        (λ post '-[v; kk; i], λ mask π,
          (∃ (s: ~~ BTₛ) (y: Z), (uniq_bor_current v) !! Z.to_nat kk = Some s ∧
            phd (ptl s.2) !! Z.to_nat i = Some y ∧
            ∀ fb d g idx, post -[uniq_bor_set_meta (𝔄:=sliceₛ BTₛ) (uniq_bor_set_current v
              (<[Z.to_nat kk := ((bx_loc s, fb), s.2)]> (uniq_bor_current v))) d g idx; y] mask π)%type).
  Proof.
    rewrite /get_vkdata. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vv κ (Bs nb)). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* ( *v)[k] *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vv (PUniq κ PHole) PHole (Bs nb) vk);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vv (PUniq κ PHole) (Kv1 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vv (PUniq κ PHole) (Kv2 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* the box ( *v)[k] unfolded into its node; its pointee the place of the fields of S, its
         tail the slice place of its elements (at the node, in [Owned] mode) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_own_any_instr _ _ _ vv (Kvb κ nb vk) nb S_ty);
          [by right|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vv (Kvb κ nb vk) nb PHole
          (OfTy S_ty) (tstruct_fplace S_head (+[usizet]: typel [intₛ usize]) i32t));
          [solve_typing|done|apply fhole_conv_tstruct_unfold|by rewrite lty_fold_tstruct_fplace|
           by rewrite lty_num_receipts_ofty_tstruct_fplace|apply tstruct_fplace_pat|].
        intros _. apply lty_wfg_tstruct_fplace; (done || by right). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vv (Kvb κ nb vk) nb PHole
          (GStructLty S_head true (+[OfTy usizet] h++ +[OfTy (slice_ty i32t)]))
          (GStructLty S_head true (+[OfTy usizet] h++ +[SliceLty i32t])));
          [solve_typing|done|apply fhole_conv_tail_to_slice|done|done|done|].
        intros Hw. apply (lty_wfg_tail_change _ S_head +[OfTy usizet] (OfTy (slice_ty i32t)) (SliceLty i32t)); [done| |exact Hw]. split_and!; try done; exact sized. }
      { solve_typing. } { reflexivity. }
      (* ( *v)[k].data[i] *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vv (Kvd κ nb vk) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vv (Kvd κ nb vk) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vv (Kvd κ nb vk) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { rewrite -(Kve_vexpr κ nb).
        apply (type_read_place_instr _ _ _ vv (Kve κ nb vk vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* fold ( *v)[k].data *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vv (Kvd κ nb vk) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vv (Kvd κ nb vk) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vv (Kvd κ nb vk) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold ( *v)[k] *)
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vv (Kvb κ nb vk) nb PHole
          (GStructLty S_head true (+[OfTy usizet] h++ +[SliceLty i32t]))
          (GStructLty S_head true (+[OfTy usizet] h++ +[OfTy (slice_ty i32t)])));
          [solve_typing|done|apply fhole_conv_slice_to_tail|done|done|done|].
        intros Hw. apply (lty_wfg_tail_change _ S_head +[OfTy usizet] (SliceLty i32t) (OfTy (slice_ty i32t)));
          [done| |exact Hw]. split_and!; done. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vv (Kvb κ nb vk) nb PHole
          (tstruct_fplace S_head (+[usizet]: typel [intₛ usize]) i32t) (OfTy S_ty));
          [solve_typing|done|apply fhole_conv_tstruct_fold|by rewrite lty_fold_tstruct_fplace|
           by rewrite lty_num_receipts_ofty_tstruct_fplace|done|].
        apply lty_wf_to_all=> s'. apply lty_wfg_fold_ofty; [cbn; tauto|done]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vv (Kvb κ nb vk) nb S_ty). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* fold *v; v as a borrow *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vv (PUniq κ PHole) (Kv2 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vv (PUniq κ PHole) (Kv1 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vv (PUniq κ PHole) PHole (Bs nb) vk);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_to_uniq_instr _ _ _ vv κ (Bs nb)); solve_typing. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [v [kk [i []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_vr /=.
    intros (s & y & Hs & Hy & Hpost).
    have Hlt := lookup_lt_Some _ _ _ Hs. have Hlt' := lookup_lt_Some _ _ _ Hy.
    have Hd := drop_S _ s (Z.to_nat kk) Hs.
    have Hd' := drop_S (phd (ptl s.2)) y (Z.to_nat i) Hy.
    split; [lia|]. intros Hek. rewrite Hek Hd /=.
    split; [lia|]. split; [done|].
    change (match s.2 with _ -:: xl' => xl' end) with (ptl s.2).
    split; [lia|]. intros Hei. rewrite Hei Hd' /=. split; [lia|]. split; [done|].
    intros d g idx. move: (Hpost s.1.2 d g idx).
    by rewrite -!surjective_pairing list_insert_id // uniq_bor_set_current_id.
  Qed.
  (** ** [s.b[i] = v] for [s: &mut S2], [struct S2 { a: i32, b: Box<[i32]> }]

      The box [s.b] is a field of the referent ([Owned] mode below the borrow). *)
  Local Definition Sl : syn_typel := [i32ₛ; boxₛ Sₛ].
  Local Definition SL := c_layout [MInt i32; fat_mty].
  Local Definition S2 (nb: nat) := struct_ty SL +[i32t; own_ty nb (slice_ty i32t)].

  Notation Kb κ := (PUniq κ (PField SL +[OfTy i32t] PHole +[])).
  Notation Kbs κ nb := (PUniq κ (PField SL +[OfTy i32t] (POwn nb (PHole (𝔅:=Sₛ))) +[])).
  Notation Kbe κ nb vi := (PUniq κ (PField SL +[OfTy i32t] (POwn nb (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))) +[])).

  Notation sb_elem s i :=
    (Proj 0 (Load Na1Ord fat_mty (s +ₗ #(struct_off SL Sl 1))) +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kbe_vexpr κ nb (vs vi: val) : pctx_vexpr (Kbe κ nb vi) vs = sb_elem (of_val vs) (of_val vi).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_s : predl_trans' [uniq_borₛ (structₛ SL Sl)] (uniq_borₛ (structₛ SL Sl)) :=
    λ post '-[s], post s.

  (*
  ```
  fn set_sb(s: &mut S2, i: usize, v: i32) -> &mut S2 { s.b[i] = v; s }
  ```
  *)
  Definition set_sb : expr := (
    Skip;;                                                       (* s as a place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* *s, s.b, *s.b as a slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i of s.b *)
    sb_elem "s" "i" <-{MInt i32} "v";;                           (* s.b[i] = v *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold *s.b, s.b, *s *)
    jump: "return" ["s"])%E.

  Lemma set_sb_type ϝ κ nb (k vs vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} (S2 nb)] } ret_s]
        +[vs ◁ᵥ &uniq{κ} (S2 nb); vi ◁ᵥ usizet; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv set_sb))))
        (λ post '-[s; i; v], λ mask π,
          let x := uniq_bor_current s in
          (Z.to_nat i < length (phd (ptl x)).2 ∧ ∀ fb d g idx,
            post (uniq_bor_set_meta (uniq_bor_set_current s
              -[phd x; ((bx_loc (phd (ptl x)), fb), <[Z.to_nat i := v]> (phd (ptl x)).2)]) d g idx)
              mask π)%type).
  Proof.
    rewrite /set_sb. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ (S2 nb)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vs SL (PUniq κ PHole)
          +[i32t; own_ty nb (slice_ty i32t)]). simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_own_any_instr _ _ _ vs (Kb κ) nb (slice_ty i32t));
          [by right|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vs (Kb κ) nb PHole
          (OfTy (slice_ty i32t)) (SliceLty i32t)); [solve_typing|done|apply fhole_conv_slice_unfold|done|done|done|].
        apply lty_wf_to_slice_unfold; (done || by right). }
      { solve_typing. } { reflexivity. }
      (* the element i *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (Kbs κ nb) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (Kbs κ nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (Kbs κ nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.b[i] = v *)
      tyapply type_seq.
      { rewrite -(Kbe_vexpr κ nb).
        eapply (type_write_place_instr _ _ _ vs vv (Kbe κ nb vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place, *s.b, s.b, *s *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (Kbs κ nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (Kbs κ nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (Kbs κ nb) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_own_fat_instr _ _ _ vs (Kb κ) nb PHole
          (SliceLty i32t) (OfTy (slice_ty i32t))); [solve_typing|done|apply fhole_conv_slice_fold|done|done|done|].
        apply lty_wf_to_slice_fold; (done || by right). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vs (Kb κ) nb (slice_ty i32t)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_struct_instr _ _ _ vs SL (PUniq κ PHole)
          +[i32t; own_ty nb (slice_ty i32t)]). simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_s /=.
    destruct s as [[[[[ls [a [[lb ys] []]]] ξs] ds] gs] ids]. simpl. intros [Hi Hpost].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length ys)%nat by lia.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hlt) as [y Hy].
    rewrite (drop_S ys y (Z.to_nat i) Hy) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d g idx.
    rewrite (_: ∀ M: list Z, match M with [] => [] | y::ys => y::ys end = M); [|by intros []].
    rewrite !take_drop drop_0 -insert_take_drop //.
  Qed.
  (** ** A move out of an element of a nested box

      [let t = s.b[i]; s.b[i] = w; (s, t)] for [s: Box<S5>], [struct S5 { a: i32, b: Box<[Box<i32>]> }]
      (an owned place): the element is moved out of the slice place of the pointee of the box
      [s.b] ([type_move_place_instr], leaving [Moved]) and the hole is written again
      ([pctx_wty_moved]). *)
  Local Definition Bi (nm: nat) := own_ty nm i32t.
  Local Definition Biₛ := boxₛ i32ₛ.
  Local Definition S5ₛ := sliceₛ Biₛ.
  Local Definition Sl5 : syn_typel := [i32ₛ; boxₛ S5ₛ].
  Local Definition S5 (nb nm: nat) := struct_ty SL +[i32t; own_ty nb (slice_ty (Bi nm))].
  Notation wB := (((loc_dummy, []), 0%Z) : ~~ Biₛ).

  Notation K5 := (PField SL +[OfTy i32t] PHole +[]).
  Notation K5s n0 nb := (POwn n0 (PField SL +[OfTy i32t] (POwn nb (PHole (𝔅:=S5ₛ))) +[])).
  Notation K5s1 nm vi := (PConcatR (SliceLty (Bi nm)) PHole (VariableLength (of_val vi))).
  Notation K5s2 nm vi := (PConcatR (SliceLty (Bi nm))
    (PConcatL PHole (SliceLty (Bi nm)) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation K5e n0 nb nm vi := (POwn n0 (PField SL +[OfTy i32t] (POwn nb (PConcatR (SliceLty (Bi nm))
    (PConcatL (PElem wB PHole) (SliceLty (Bi nm)) (ConstLength 1))
    (VariableLength (of_val vi)))) +[])).

  Notation s5_elem s i :=
    (Proj 0 (Load Na1Ord fat_mty (s +ₗ #(struct_off SL Sl5 1))) +ₗ i * #(syn_bsize Biₛ))%E.

  Lemma K5e_vexpr n0 nb nm (vs vi: val) :
    pctx_vexpr (K5e n0 nb nm vi) vs = s5_elem (of_val vs) (of_val vi).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_st : predl_trans' [boxₛ (structₛ SL Sl5); Biₛ] (Π! [boxₛ (structₛ SL Sl5); Biₛ]) :=
    λ post '-[s; t], post -[s; t].

  (*
  ```
  struct S5 { a: i32, b: Box<[Box<i32>]> }
  fn swap_elem(mut s: Box<S5>, i: usize, w: Box<i32>) -> (Box<S5>, Box<i32>) {
    let t = s.b[i]; s.b[i] = w; (s, t) }   // the move as in MIR
  ```
  *)
  Definition swap_elem : expr := (
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i of s.b *)
    let: "t" := !ᵐ{MPtr} (s5_elem "s" "i") in                    (* move s.b[i] out *)
    s5_elem "s" "i" <-{MPtr} "w";;                               (* s.b[i] = w *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    jump: "return" ["s"; "t"])%E.

  Lemma swap_elem_type ϝ n0 nb nm (k vs vi vw: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty n0 (S5 nb nm); vhd (vtl v) ◁ᵥ Bi nm] } ret_st]
        +[vs ◁ᵥ own_ty n0 (S5 nb nm); vi ◁ᵥ usizet; vw ◁ᵥ Bi nm]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "w" vw swap_elem))))
        (λ post '-[((l, _), -[a; ((lb, _), xs)]); i; w], λ mask π,
          (∃ y, xs !! Z.to_nat i = Some y ∧ ∀ fbb fb,
            post -[((l, fb), -[a; ((lb, fbb), <[Z.to_nat i := w]> xs)]); y] mask π)%type).
  Proof.
    rewrite /swap_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as an owned place, its fields; s.b as a fat pointer node and its slice place *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        eapply tctx_incl_trans;
          [apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[i32t; own_ty nb (slice_ty (Bi nm))])|].
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_own _ _ _ _ K5 nb (slice_ty (Bi nm)));
          [by right|done]|].
        apply (tctx_oplace_own_slice_unfold _ _ _ _ K5 nb (Bi nm)). }
      (* its element i *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (K5s n0 nb) PHole (Bi nm) vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (K5s n0 nb) (K5s1 nm vi) (Bi nm) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (K5s n0 nb) (K5s2 nm vi) (Bi nm) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* move s.b[i] out *)
      tyapply type_let.
      { rewrite -(K5e_vexpr n0 nb nm).
        apply (type_move_place_instr _ _ _ vs (K5e n0 nb nm vi) (Bi nm)). }
      { solve_typing. } { reflexivity. }
      iIntros (vt). simpl_subst.
      (* s.b[i] = w *)
      tyapply type_seq.
      { rewrite -(K5e_vexpr n0 nb nm).
        eapply (type_write_place_instr _ _ _ vs vw (K5e n0 nb nm vi) (Moved (Bi nm)) (Bi nm));
          [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (K5s n0 nb) (K5s2 nm vi) (Bi nm) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (K5s n0 nb) (K5s1 nm vi) (Bi nm) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (K5s n0 nb) PHole (Bi nm) vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply (tctx_oplace_own_slice_fold _ _ _ _ K5 nb (Bi nm))|].
        eapply tctx_incl_trans; [apply (tctx_fold_oplace_own _ _ _ _ K5 nb (slice_ty (Bi nm)))|].
        eapply tctx_incl_trans;
          [apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[i32t; own_ty nb (slice_ty (Bi nm))])|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] [a [[[lb bsb] xs] []]]] [i [w []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_st /=.
    intros (y & Hy & Hpost). have Hlt := lookup_lt_Some _ _ _ Hy.
    split; [lia|]. intros Hk. rewrite Hk (drop_S xs y (Z.to_nat i) Hy) /=.
    split; [lia|]. split; [done|]. intros _ fb _.
    rewrite (_: ∀ M: list (~~ Biₛ), match M with [] => [] | y::ys => y::ys end = M); [|by intros []].
    rewrite !take_drop drop_0 -insert_take_drop //.
  Qed.
End box_conv.
