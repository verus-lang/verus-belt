From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_absorb_dep
  slice_absorb_dep_own slice_unblock_own slice_absorb_dep_box minirust_ops tstruct.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A column of a uniform slice place in a box blocked, at a leaf type with prophecies

[get_box] returns a unique borrow of the field [.0] of the element [i] of a
[&mut Box<[(&mut u64, u64)]>]: as [get] of [slice_absorb_dep.v], but the slice place is the
pointee of the box below the borrow, in [Owned] mode ([type_vplace_slice_absorb_dep_own_instr]):
the leaves of the column in the other elements become prophetic leaves (refined by fresh
variables resolved to their current values and reserved by the borrow of the box), and the byte
tree of the slice changes at them. The final slice is the current one with the field [.0] of the
element [i] at the final value of the result.

[touch_box] borrows the same field at a local lifetime [β] and drops the borrow; at the end of [β]
the column is unblocked in [Owned] mode ([unblock_tctx_vplace_slice_col_own]): the bytes recorded
for the slice in the box get the final bytes of the column, and the returned borrow has elements
with the denotations of the current ones.

[touch_tail] is [touch_box] for a slice that is the unsized tail of a struct in the box
([struct T { len: usize, data: [(&mut u64, u64)] }]): the bytes are written at the offset of the
tail in the bytes recorded for the struct.

[touch_ref] is [touch_tail] for [b: &mut T]: the slice is the unsized tail of the referent of the
borrow, and the column is unblocked there ([unblock_tctx_vplace_slice_col_tail]). *)

Section slice_absorb_dep_own.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition ML := c_layout [syn_mty (uniq_borₛ u64ₛ); MInt u64].
  Local Definition Ml := [uniq_borₛ u64ₛ; u64ₛ].
  Local Definition Mt α := struct_ty ML (+[(&uniq{α} u64t)%T; u64t] : typel Ml).
  Local Definition Mₛ := structₛ ML Ml.
  Local Definition M0 α : lty Mₛ := StructLty ML (hmap (λ _ ty, OfTy ty) (+[(&uniq{α} u64t)%T; u64t] : typel Ml)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField ML +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i] (a default value of the element). *)
  Notation Kel α vi wd := (PSliceAt (M0 α) (VariableLength (of_val vi)) (wd: ~~ Mₛ) Kf0).
  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  (** The place [( **b)[i].0] of the pointer [b]. *)
  Notation fst b i := ((PEIndex (VariableLength i) (syn_bsize Mₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Mₛ)} .*{sliceₛ Mₛ})) .[struct_offset ML Ml 0]).

  Lemma Kel_box_vptr α (vb vi: val) wd : pctx_vptr (PUniq α (POwn 0 (Kel α vi wd))) vb = pe_ptr (fst vb vi).
  Proof. done. Qed.

  (*
  ```
  fn get_box<'a>(b: &'a mut Box<[(&'a mut u64, u64)]>, i: usize) -> &'a mut &'a mut u64 {
      &mut b[i].0
  }
  ```
  *)
  Definition get_box : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    let: "r" := &ᵘ (pe_ptr (fst "b" "i")) in                         (* &mut b[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [uniq_borₛ (uniq_borₛ u64ₛ)] (uniq_borₛ (uniq_borₛ u64ₛ)) :=
    λ post '-[r], post r.

  Definition get_box_spec (wd: ~~ Mₛ) :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Mₛ)); intₛ usize] (uniq_borₛ (uniq_borₛ u64ₛ)) :=
    λ post '-[b; i], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      ∀ r: ~~ (uniq_borₛ (uniq_borₛ u64ₛ)),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current b).2 wd) →
        (uniq_bor_future b π).2 = imap (λ j (x: ~~ Mₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else vπ x π) (uniq_bor_current b).2 →
        post r mask π.

  Lemma get_box_type ϝ α (k vb vi: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (&uniq{α} u64t)] } ret_r]
        +[vb ◁ᵥ &uniq{α} (own_slice (Mt α)); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi get_box))) (get_box_spec wd).
  Proof.
    rewrite /get_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice (Mt α))). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty (Mt α)));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) (Mt α)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb ML (Kb α)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole (M0 α) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kel_box_vptr α vb vi wd);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel α vi wd))) α (&uniq{α} u64t)%T);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_dep_own_instr _ _ _ vb (Kb α) Kf0 (&uniq{α} u64t)%T α
          (VariableLength vi)); [done|done|done|done|solve_typing|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [b [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_r /=.
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hk m1 Hm1 ξs Hξl Hobs Hfin.
    apply Hspec; [by rewrite Hm1 Hk|]. rewrite Hfin /=.
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hp : ∀ n, false :: false :: replicate n true ++ [false] = [false] ++ fcode n ++ [false] by done.
    rewrite !Hp. destruct (decide (j = kk)) as [->|Hj].
    - rewrite decide_True; [|done]. rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
      { rewrite col_path_elem. by intros ?. }
      rewrite /= decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=uniq_borₛ u64ₛ) x0 y1).
    - rewrite decide_False; [|by rewrite -Hk].
      have [ξ Hξ] : is_Some (ξs !! j).
      { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
      rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
      have Hπ := Hobs j x Hj Hx. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ.
      destruct x as [x0 [x1 []]]. simpl in *. by rewrite Hπ.
  Qed.

  (*
  ```
  fn touch_box<'a>(b: &'a mut Box<[(&'a mut u64, u64)]>, i: usize) -> &'a mut Box<[(&'a mut u64, u64)]> {
      'β: { let r = &mut b[i].0; drop(r); }    // the column borrow ends
      b
  }
  ```
  *)
  Definition touch_box : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fst "b" "i")) in                         (* &mut b[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* the pointee as a slice *)
    Seq Skip Skip;;                                                  (* the box folded *)
    jump: "return" ["b"])%E.

  Definition ret_b : predl_trans' [uniq_borₛ (boxₛ (sliceₛ Mₛ))] (uniq_borₛ (boxₛ (sliceₛ Mₛ))) :=
    λ post '-[b], post b.

  (** The returned borrow has the final value of [b], and the elements of its current value have
      the denotations of the current elements of [b]. *)
  Definition touch_box_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Mₛ)); intₛ usize] (uniq_borₛ (boxₛ (sliceₛ Mₛ))) :=
    λ post '-[b; i], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      ∀ b': ~~ (uniq_borₛ (boxₛ (sliceₛ Mₛ))),
        map (λ x: ~~ Mₛ, vπ x π) (uniq_bor_current b').2 = map (λ x: ~~ Mₛ, vπ x π) (uniq_bor_current b).2 →
        uniq_bor_future b π = uniq_bor_future b' π →
        post b' mask π.

  Local Lemma map_vπ_zip_fst (ys: list (~~ Mₛ)) (xs: list (~~ (uniq_borₛ u64ₛ))) π :
    length xs = length ys →
    (∀ j y z, ys !! j = Some y → xs !! j = Some z → vπ z π = vπ (phd y) π) →
    map (λ x: ~~ Mₛ, vπ x π) (zip_with (λ (x: ~~ Mₛ) y, y -:: ptl x) ys xs) = map (λ x: ~~ Mₛ, vπ x π) ys.
  Proof.
    intros Hl H. apply list_eq=> j. rewrite !list_lookup_fmap lookup_zip_with.
    destruct (ys !! j) as [y|] eqn:Hy; [|done].
    destruct (xs !! j) as [z|] eqn:Hz.
    - have Hzy := H j y z Hy Hz. cbn [fmap option_fmap option_map mbind option_bind].
      f_equal. destruct y as [y0 [y1 []]]. simpl in Hzy |- *. f_equal. exact Hzy.
    - exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hy. lia.
  Qed.

  Lemma touch_box_type ϝ α (k vb vi: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (own_slice (Mt α))] } ret_b]
        +[vb ◁ᵥ &uniq{α} (own_slice (Mt α)); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi touch_box))) touch_box_spec.
  Proof.
    rewrite /touch_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice (Mt α))). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty (Mt α)));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) (Mt α)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb ML (Kb α)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole (M0 α) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      tylet (rewrite -(Kel_box_vptr α vb vi wd);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel α vi wd))) β (&uniq{α} u64t)%T);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_dep_own_instr _ _ _ vb (Kb α) Kf0 (&uniq{α} u64t)%T β
          (VariableLength vi)); [done|done|done|done|solve_typing|solve_typing]).
      (* r dropped *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} (&uniq{α} u64t))). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_own _ (Kb α) Kf0 (&uniq{α} u64t)%T β);
            [done|done|done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the elements folded; the pointee as a slice; the box folded; b as a borrow *)
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ vb ML (Kb α)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_ofty_instr _ _ _ vb (Kb α) (Mt α)); [done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty (Mt α))).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [b [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_b /=.
    intros [Hi Hspec]. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 ξs Hξl Hobs Hres [x' []] (Hζ & (xs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
    destruct b as [[[[[lb cb] ξb] db] gb] idxb].
    cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta uniq_bor_ξi] in *.
    destruct x' as [b' ζm']. simpl in Hx'. subst b'.
    apply Hspec.
    - simpl. apply map_vπ_zip_fst; [done|]. intros j y z Hy Hzj.
      have Hzv := Hz j y z Hy Hzj.
      have Hp : ∀ n, false :: false :: replicate n true ++ [false] = [false] ++ fcode n ++ [false] by done.
      rewrite !Hp in Hzv. etrans; [exact Hzv|].
      destruct (decide (j = kk)) as [->|Hj].
      + (* r was resolved: the final value of the field at the element i is its current value *)
        rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
        { rewrite col_path_elem. by intros ?. }
        cbn [blk_lookup_opt]. rewrite decide_True //.
        rewrite Hm1 (nth_lookup_Some _ _ _ _ Hy) in Hres. exact Hres.
      + have [ξ Hξ] : is_Some (ξs !! j).
        { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
        rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
        have Hπ := Hobs j y Hj Hy. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ. exact Hπ.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=boxₛ (sliceₛ Mₛ))).
  Qed.

  (** ** The same column in the unsized tail of a struct in a box *)

  (** [struct T<'a> { len: usize, data: [(&'a mut u64, u64)] }] (the head [S_head] of
      [examples/tstruct.v]). *)
  Local Definition Tₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ Mₛ]).
  Local Definition T_ty α : type Tₛ := tstruct_ty S_head (+[int_ty usize] h++ +[slice_ty (Mt α)]).
  Local Definition T_data_offset : nat := tstruct_toffset S_head [intₛ usize] (syn_align Mₛ).

  Lemma T_goffsets_data : tstruct_goffsets S_head [intₛ usize; sliceₛ Mₛ] PMThin !! 1%nat = Some T_data_offset.
  Proof.
    change [intₛ usize; sliceₛ Mₛ] with ([intₛ usize] ++ [sliceₛ Mₛ]).
    rewrite tstruct_goffsets_snoc lookup_app_r length_tstruct_offsets //.
  Qed.

  (** The context [K] in the tail [data] of [T]. *)
  Notation Kd K := (GPField S_head true +[OfTy (int_ty usize)] K +[]).
  (** The pointee of the box referent of a unique borrow, and its tail. *)
  Notation Kt α nb := (PUniq α (POwn nb (PHole (𝔅:=Tₛ)))).
  Notation Ktd α nb := (PUniq α (POwn nb (Kd (PHole (𝔅:=sliceₛ Mₛ))))).
  (** The place [( **b).data[i].0] of the pointer [b]. *)
  Notation tfst b i := ((PEIndex (VariableLength i) (syn_bsize Mₛ)
    ((PEVal b) .*{boxₛ Tₛ} .*{Tₛ} .[T_data_offset; MKLen])) .[struct_offset ML Ml 0]).

  Lemma Kel_tail_vptr α nb (vb vi: val) wd :
    pctx_vptr (PUniq α (POwn nb (Kd (Kel α vi wd)))) vb = pe_ptr (tfst vb vi).
  Proof. by rewrite /pctx_vptr /= T_goffsets_data. Qed.

  (*
  ```
  fn touch_tail<'a>(b: &'a mut Box<T<'a>>, i: usize) -> &'a mut Box<T<'a>> {
      'β: { let r = &mut b.data[i].0; drop(r); }    // the column borrow ends
      b
  }
  ```
  *)
  Definition touch_tail : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee unfolded *)
    Seq Skip Skip;;                                                  (* the tail as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b).data[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (tfst "b" "i")) in                        (* &mut b.data[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* the tail as a leaf *)
    Seq Skip Skip;;                                                  (* the pointee folded *)
    Seq Skip Skip;;                                                  (* the box folded *)
    jump: "return" ["b"])%E.

  Definition ret_tb : predl_trans' [uniq_borₛ (boxₛ Tₛ)] (uniq_borₛ (boxₛ Tₛ)) :=
    λ post '-[b], post b.

  (** The returned borrow has the final value of [b], its field [len] is that of [b], and the
      elements of its tail have the denotations of the current elements of [b]. *)
  Definition touch_tail_spec :
      predl_trans' [uniq_borₛ (boxₛ Tₛ); intₛ usize] (uniq_borₛ (boxₛ Tₛ)) :=
    λ post '-[b; i], λ mask π, (Z.to_nat i < length (phd (ptl (uniq_bor_current b).2)))%nat ∧
      ∀ b': ~~ (uniq_borₛ (boxₛ Tₛ)),
        phd (uniq_bor_current b').2 = phd (uniq_bor_current b).2 →
        map (λ x: ~~ Mₛ, vπ x π) (phd (ptl (uniq_bor_current b').2)) =
          map (λ x: ~~ Mₛ, vπ x π) (phd (ptl (uniq_bor_current b).2)) →
        uniq_bor_future b π = uniq_bor_future b' π →
        post b' mask π.

  Lemma touch_tail_type ϝ α nb (k vb vi: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (own_ty nb (T_ty α))] } ret_tb]
        +[vb ◁ᵥ &uniq{α} (own_ty nb (T_ty α)); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi touch_tail))) touch_tail_spec.
  Proof.
    rewrite /touch_tail. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_ty nb (T_ty α))). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) nb (T_ty α));
          [by right|solve_typing]).
      tyseq (apply (type_unfold_vplace_tstruct_instr _ _ _ vb S_head (Kt α nb) +[int_ty usize] (Mt α));
          [done|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Ktd α nb) (Mt α)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb ML (Ktd α nb)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Ktd α nb) PHole (M0 α) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      tylet (rewrite -(Kel_tail_vptr α nb vb vi wd);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn nb (Kd (Kel α vi wd)))) β (&uniq{α} u64t)%T);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_dep_own_instr _ _ _ vb (Ktd α nb) Kf0 (&uniq{α} u64t)%T β
          (VariableLength vi)); [done|done|done|done|solve_typing|solve_typing]).
      (* r dropped *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} (&uniq{α} u64t))). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_own _ (Ktd α nb) Kf0 (&uniq{α} u64t)%T β);
            [done|done|done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the elements folded; the tail as a leaf; the pointee and the box folded; b as a borrow *)
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ vb ML (Ktd α nb)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_tstruct_slice_to_tail_instr _ _ _ vb S_head (Kt α nb) +[OfTy (int_ty usize)] (Mt α));
          [done|done|solve_typing]).
      tyseq (apply (type_fold_vplace_tstruct_instr _ _ _ vb S_head (Kt α nb) +[int_ty usize] (Mt α));
          [done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) nb (T_ty α)).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [b [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_tb /=.
    intros [Hi Hspec]. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 ξs Hξl Hobs Hres [x' []] (Hζ & (xs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
    destruct b as [[[[[lb [[lp fbs] [len [data []]]]] ξb] db] gb] idxb].
    cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta uniq_bor_ξi] in *.
    destruct x' as [b' ζm']. simpl in Hx'. subst b'.
    apply Hspec.
    - done.
    - simpl. apply map_vπ_zip_fst; [done|]. intros j y z Hy Hzj.
      have Hzv := Hz j y z Hy Hzj.
      have Hp : ∀ n, false :: false :: replicate n true ++ [false; true; false] =
        [false] ++ fcode n ++ [false; true; false] by done.
      rewrite !Hp in Hzv. etrans; [exact Hzv|].
      destruct (decide (j = kk)) as [->|Hj].
      + (* r was resolved: the final value of the field at the element i is its current value *)
        rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
        { rewrite col_path_elem. by intros ?. }
        cbn [blk_lookup_opt]. rewrite decide_True //.
        rewrite Hm1 (nth_lookup_Some _ _ _ _ Hy) in Hres. exact Hres.
      + have [ξ Hξ] : is_Some (ξs !! j).
        { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
        rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
        have Hπ := Hobs j y Hj Hy. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ. exact Hπ.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=boxₛ Tₛ)).
  Qed.
  (** ** The same column in the unsized tail of the referent of a unique borrow *)

  (** The context [K] in the tail [data] of the referent of a unique borrow of [T]. *)
  Notation Kr α := (PUniq α (PHole (𝔅:=Tₛ))).
  Notation Krd α := (PUniq α (Kd (PHole (𝔅:=sliceₛ Mₛ)))).
  (** The place [( *b).data[i].0] of the pointer [b]. *)
  Notation rfst b i := ((PEIndex (VariableLength i) (syn_bsize Mₛ)
    ((PEVal b) .*{Tₛ} .[T_data_offset; MKLen])) .[struct_offset ML Ml 0]).

  Lemma Kel_ref_vptr α (vb vi: val) wd :
    pctx_vptr (PUniq α (Kd (Kel α vi wd))) vb = pe_ptr (rfst vb vi).
  Proof. by rewrite /pctx_vptr /= T_goffsets_data. Qed.

  (*
  ```
  fn touch_ref<'a>(b: &'a mut T<'a>, i: usize) -> &'a mut T<'a> {
      'β: { let r = &mut b.data[i].0; drop(r); }    // the column borrow ends
      b
  }
  ```
  *)
  Definition touch_ref : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* its referent unfolded *)
    Seq Skip Skip;;                                                  (* the tail as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( *b).data[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (rfst "b" "i")) in                        (* &mut b.data[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* the tail as a leaf *)
    Seq Skip Skip;;                                                  (* the referent folded *)
    jump: "return" ["b"])%E.

  Definition ret_tr : predl_trans' [uniq_borₛ Tₛ] (uniq_borₛ Tₛ) :=
    λ post '-[b], post b.

  (** The returned borrow has the final value of [b], its field [len] is that of [b], and the
      elements of its tail have the denotations of the current elements of [b]. *)
  Definition touch_ref_spec :
      predl_trans' [uniq_borₛ Tₛ; intₛ usize] (uniq_borₛ Tₛ) :=
    λ post '-[b; i], λ mask π, (Z.to_nat i < length (phd (ptl (uniq_bor_current b))))%nat ∧
      ∀ b': ~~ (uniq_borₛ Tₛ),
        phd (uniq_bor_current b') = phd (uniq_bor_current b) →
        map (λ x: ~~ Mₛ, vπ x π) (phd (ptl (uniq_bor_current b'))) =
          map (λ x: ~~ Mₛ, vπ x π) (phd (ptl (uniq_bor_current b))) →
        uniq_bor_future b π = uniq_bor_future b' π →
        post b' mask π.

  Lemma touch_ref_type ϝ α (k vb vi: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (T_ty α)] } ret_tr]
        +[vb ◁ᵥ &uniq{α} (T_ty α); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi touch_ref))) touch_ref_spec.
  Proof.
    rewrite /touch_ref. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (T_ty α)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_tstruct_instr _ _ _ vb S_head (Kr α) +[int_ty usize] (Mt α));
          [done|solve_typing]).
      tyseq (apply (type_tstruct_tail_to_slice_instr _ _ _ vb S_head (Kr α) +[OfTy (int_ty usize)] (Mt α));
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb ML (Krd α)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Krd α) PHole (M0 α) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      tylet (rewrite -(Kel_ref_vptr α vb vi wd);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (Kd (Kel α vi wd))) β (&uniq{α} u64t)%T);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_dep_own_instr _ _ _ vb (Krd α) Kf0 (&uniq{α} u64t)%T β
          (VariableLength vi)); [done|done|done|done|solve_typing|solve_typing]).
      (* r dropped *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} (&uniq{α} u64t))). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column .0 at the tail of the referent *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_tail _ (Kr α) (Kd PHole) Kf0 (&uniq{α} u64t)%T β);
            [done|done|done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the elements folded; the tail as a leaf; the referent folded; b as a borrow *)
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ vb ML (Krd α)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_tstruct_slice_to_tail_instr _ _ _ vb S_head (Kr α) +[OfTy (int_ty usize)] (Mt α));
          [done|done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_vplace_tstruct_instr _ _ _ vb S_head (Kr α) +[int_ty usize] (Mt α));
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [b [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_tr /=.
    intros [Hi Hspec]. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 ξs Hξl Hobs Hres [x' []] (Hζ & (xs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
    destruct b as [[[[[lb [len [data []]]] ξb] db] gb] idxb].
    cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta uniq_bor_ξi] in *.
    destruct x' as [b' ζm']. simpl in Hx'. subst b'.
    apply Hspec.
    - done.
    - simpl. apply map_vπ_zip_fst; [done|]. intros j y z Hy Hzj.
      have Hzv := Hz j y z Hy Hzj.
      have Hp : ∀ n, false :: false :: replicate n true ++ [false; true] =
        [false] ++ fcode n ++ [false; true] by done.
      rewrite !Hp in Hzv. etrans; [exact Hzv|].
      destruct (decide (j = kk)) as [->|Hj].
      + (* r was resolved: the final value of the field at the element i is its current value *)
        rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
        { rewrite col_path_elem. by intros ?. }
        cbn [blk_lookup_opt]. rewrite decide_True //.
        rewrite Hm1 (nth_lookup_Some _ _ _ _ Hy) in Hres. exact Hres.
      + have [ξ Hξ] : is_Some (ξs !! j).
        { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
        rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
        have Hπ := Hobs j y Hj Hy. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ. exact Hπ.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=Tₛ)).
  Qed.
End slice_absorb_dep_own.
