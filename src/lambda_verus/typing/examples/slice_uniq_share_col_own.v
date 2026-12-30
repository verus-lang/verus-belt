From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_res_rslv slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place place_ghost
  place_share slice_uniq_col slice_uniq_share minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Shares of the referents of the unique borrows inside the elements of a slice in a box

[sum_box_col] is [sum_into_col] of [slice_uniq_share_col.v] for [b: &mut Box<[(&mut u64, u64)]>]:
the slice place is the pointee of the box below the borrow, in [Owned] mode. The borrows [.0] are
unfolded at once ([type_vplace_slice_uniq_unfold_own_instr]), the element [i] focused, [*b[i].0]
shared at a local lifetime [γ], the other elements absorbed by the share-absorb through their
borrows in [Owned] mode ([type_vplace_slice_uniq_share_absorb_own_instr]), [*b[j].0] shared again
by the [_blk] focus; the two referents are read and added. When [γ] ends, the column is unblocked
at once ([unblock_tctx_vplace_slice_ushr_own]), [b[k].1] written, the borrows folded back
([type_vplace_slice_uniq_fold_own_instr]) and [b] given up; the sum is returned. *)

Section slice_uniq_share_own_ex.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition ML := c_layout [syn_mty (uniq_borₛ u64ₛ); MInt u64].
  Local Definition Ml := [uniq_borₛ u64ₛ; u64ₛ].
  Local Definition Mt β := struct_ty ML (+[(&uniq{β} u64t)%T; u64t] : typel Ml).
  Local Definition Mₛ := structₛ ML Ml.
  Local Definition M0 β : lty Mₛ :=
    StructLty ML (hmap (λ _ ty, OfTy ty) (+[(&uniq{β} u64t)%T; u64t] : typel Ml)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField ML +[] PHole +[OfTy u64t]).
  (** The element place type with the borrow [.0] unfolded. *)
  Notation MU β := (pctx_plug Kf0 (UniqLty (OfTy u64t) β)).
  (** The element place type with the referent of the borrow [.0] shared at [α]. *)
  Notation MS α β := (pctx_plug Kf0 (UniqLty (ShrBlocked (OfTy u64t) α) β)).
  (** The referent of the field [.0] of the focused element. *)
  Notation Kref β vi wd := (PSliceAt (MU β) (VariableLength (of_val vi)) (wd: ~~ Mₛ)
    (PField ML +[] (PUniq β PHole) +[OfTy u64t])).
  Notation KrefS α β vj wd := (PSliceAt (MS α β) (VariableLength (of_val vj)) (wd: ~~ Mₛ)
    (PField ML +[] (PUniq β PHole) +[OfTy u64t])).
  (** The field [.1] of the focused element, with the borrow [.0] unfolded. *)
  Notation Kel1 β vk wd := (PSliceAt (MU β) (VariableLength (of_val vk)) (wd: ~~ Mₛ)
    (PField ML +[UniqLty (OfTy u64t) β] PHole +[])).
  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  (** The places [( **b)[i].0] and [( **b)[k].1] of the pointer [b], and the referent of the
      borrow [( **b)[i].0]. *)
  Notation fst b i := ((PEIndex (VariableLength i) (syn_bsize Mₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Mₛ)} .*{sliceₛ Mₛ})) .[struct_offset ML Ml 0]).
  Notation snd b k := ((PEIndex (VariableLength k) (syn_bsize Mₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Mₛ)} .*{sliceₛ Mₛ})) .[struct_offset ML Ml 1]).
  Notation rf b i := ((fst b i) .*{u64ₛ}).

  Lemma Kref_box_vptr α β (vb vi: val) wd :
    pctx_vptr (PUniq α (POwn 0 (Kref β vi wd))) vb = pe_ptr (rf vb vi).
  Proof. done. Qed.
  Lemma KrefS_box_vptr α' α β (vb vj: val) wd :
    pctx_vptr (PUniq α' (POwn 0 (KrefS α β vj wd))) vb = pe_ptr (rf vb vj).
  Proof. done. Qed.
  Lemma Kel1_box_vexpr α β (vb vk: val) wd :
    pctx_vexpr (PUniq α (POwn 0 (Kel1 β vk wd))) vb = pe_addr (snd vb vk).
  Proof. done. Qed.

  (** The fold of the column changes only the depths and the indices of the values of the borrows,
      which no denotation reads. *)
  Lemma imap_rel {A B} (R: A → A → Prop) (L ys': list A) (h: nat → A → B) :
    (∀ j y y', R y y' → h j y' = h j y) → Forall2 R L ys' → imap h ys' = imap h L.
  Proof.
    intros Hh HF. revert h Hh. induction HF as [|y y' L ys' Hy _ IH]; intros h Hh; [done|].
    rewrite !imap_cons. f_equal; [by apply Hh|]. apply (IH (λ j, h (S j))). intros j. apply Hh.
  Qed.

  (*
  ```
  fn sum_box_col<'a, 'b>(b: &'a mut Box<[(&'b mut u64, u64)]>, i: usize, j: usize, k: usize) -> u64 {
      let s;
      'γ: {
          let x = &*b[i].0;
          let y = &*b[j].0;
          s = ( *x ).wrapping_add( *y );   // *x + *y, without the overflow check
      }
      b[k].1 = s;
      s
  }
  ```
  *)
  Definition sum_box_col : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    skips (max_usize * 2) (Seq Skip Skip);;                          (* the borrows ( **b)[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    Newlft;;                                                         (* γ *)
    let: "x" := &ˢ (pe_ptr (rf "b" "i")) in                          (* &*b[i].0, at γ *)
    skips max_usize (Seq Skip Skip);;                                (* share-absorb *)
    skips 1 (Seq Skip Skip);;                                        (* focus on ( **b)[j] *)
    let: "y" := &ˢ (pe_ptr (rf "b" "j")) in                          (* &*b[j].0 *)
    Seq Skip Skip;;                                                  (* unfocus *)
    let: "s" := !ᶜ{MInt u64} "x" in let: "t" := !ᶜ{MInt u64} "y" in
    let: "r" := BinOp (IntOp IAdd u64) "s" "t" in
    Endlft;;                                                         (* end γ: unblock the column *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[k] *)
    pe_addr (snd "b" "k") <-{MInt u64} "r";;                         (* b[k].1 = s *)
    Seq Skip Skip;;                                                  (* unfocus *)
    Seq Skip Skip;;                                                  (* the borrows ( **b)[_].0 folded *)
    (Skip;; #☠);;                                                    (* give up b *)
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [u64ₛ] u64ₛ := λ post '-[r], post r.

  (** RustHorn's specification: the result [s] is the sum of the referents of [b[i].0] and
      [b[j].0], and the final slice in the box is its current value (in the denotations of the
      elements) with [b[k].1] set to [s]. *)
  Definition sum_box_col_spec (wd: ~~ Mₛ) :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Mₛ)); intₛ usize; intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[b; i; j; k], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      (Z.to_nat j < length (uniq_bor_current b).2)%nat ∧ (Z.to_nat k < length (uniq_bor_current b).2)%nat ∧
      let s := int_wrap u64
        (uniq_bor_current (phd (nth (Z.to_nat i) (uniq_bor_current b).2 wd): ~~ (uniq_borₛ u64ₛ)) +
         uniq_bor_current (phd (nth (Z.to_nat j) (uniq_bor_current b).2 wd): ~~ (uniq_borₛ u64ₛ))) in
      let rk : ~~ (uniq_borₛ u64ₛ) := phd (nth (Z.to_nat k) (uniq_bor_current b).2 wd) in
      ((uniq_bor_future b π).2 = <[Z.to_nat k := -[vπ rk π; s]]>
          ((λ y: ~~ Mₛ, vπ y π) <$> (uniq_bor_current b).2) →
        post s mask π).

  Lemma sum_box_col_type ϝ α β (kr vb vi vj vk: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_r]
        +[vb ◁ᵥ &uniq{α} (own_slice (Mt β)); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "j" vj (subst "k" vk sum_box_col)))))
        (sum_box_col_spec wd).
  Proof.
    rewrite /sum_box_col. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice (Mt β))). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty (Mt β)));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) (Mt β)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb ML (Kb α)
          (+[(&uniq{β} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_uniq_unfold_own_instr _ _ _ vb (Kb α) Kf0 u64t β);
          [done|done|done|done|solve_typing|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole (MU β) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (γ).
      (* &*b[i].0, at γ *)
      tylet (rewrite -(Kref_box_vptr α β vb vi wd); eapply (type_share_place_instr _ _ _ vb
          (PUniq α (POwn 0 (Kref β vi wd))) γ (OfTy u64t) u64t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      (* the other elements absorbed: the referents of their borrows shared at γ *)
      tyseq (apply (type_vplace_slice_uniq_share_absorb_own_instr _ _ _ vb (Kb α) Kf0 u64t γ β
          (VariableLength vi)); [done|done|done|done|solve_typing..]).
      (* the element j focused, &*b[j].0, unfocused *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ vb (Kb α) PHole (MS γ β) vj);
          [done|done|done|by right|done|solve_typing]).
      cbn [pctx_plug].
      tyapply type_let.
      { rewrite -(KrefS_box_vptr α γ β vb vj wd). eapply (type_share_place_instr _ _ _ vb
          (PUniq α (POwn 0 (KrefS γ β vj wd))) γ (ShrBlocked (OfTy u64t) γ) u64t).
        - done.
        - apply lty_sleaf_shrblk_ofty. solve_typing.
        - simpl. solve_typing.
        - simpl. solve_typing. }
      { solve_typing. }
      { change (lty_size (ShrBlocked (OfTy u64t) γ)) with (lty_size (OfTy u64t)).
        change (pctx_vloc (PUniq α (POwn 0 (KrefS γ β vj wd)))) with (pctx_vloc (PUniq α (POwn 0 (Kref β vj wd)))).
        change (pctx_get (PUniq α (POwn 0 (KrefS γ β vj wd)))) with (pctx_get (PUniq α (POwn 0 (Kref β vj wd)))).
        reflexivity. }
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ vb (Kb α) PHole (MS γ β)
          (VariableLength vj)); [done|done|done|by right|solve_typing]).
      (* *x, *y *)
      tylet (apply (type_load_shr_ty_copy_instr γ u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vs); pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr γ u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vs vt)).
      iIntros (vr); pe_simpl_subst.
      (* x and y dropped *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_incl_resolve_head. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_incl_resolve_head. }
      (* end γ: the column unblocked *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just. apply (unblock_tctx_vplace_slice_ushr_own _ (Kb α) Kf0 u64t γ β);
            [done|done|done|solve_typing|solve_typing|]. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* b[k].1 = s *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u64t). }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole (MU β) vk);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -(Kel1_box_vexpr α β vb vk wd); eapply (type_write_place_instr _ _ _ vb vr
          (PUniq α (POwn 0 (Kel1 β vk wd))) (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ vb (Kb α) PHole (MU β) (VariableLength vk));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_uniq_fold_own_instr _ _ _ vb (Kb α) Kf0 u64t β);
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (OwnPtrLty 0 (SliceLty (M0 β)))); [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [b [i [j [k []]]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_r /=.
    intros (Hi & Hj & Hk & Hspec).
    split; [exact Hi|]. intros Hii. split; [exact Hj|]. intros Hjj.
    rewrite /trans_lower /=.
    intros [s [[x₀ ζm] [k' []]]] (Hs & Hx & Hk' & _). injection Hx as -> ->. subst k'.
    cbn [Datatypes.fst] in *. split; [exact Hk|]. intros Hkk _ fb _ ys' Hys Hfin.
    rewrite Hkk in Hys Hfin |- *. rewrite Hii Hjj in Hs.
    destruct b as [[[[[lb [[bl bbs] ys]] ξb] db] gb] ib].
    cbn [uniq_bor_current uniq_bor_set_current Datatypes.fst Datatypes.snd] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [[[[[[[lr cr] ξr] dr] gr] ir] [n []]] Hp].
    have Hn : nth (Z.to_nat k) ys wd = -[(lr, cr, ξr, dr, gr, ir); n] by apply nth_lookup_Some.
    rewrite Hn in Hspec Hys Hfin |- *. cbn [phd ptl uniq_bor_set_current uniq_bor_current uniq_bor_set_meta] in *.
    rewrite !nth_list_insert in Hys Hfin |- *; [|rewrite ?length_insert; exact Hk..].
    cbn [phd ptl uniq_bor_set_current uniq_bor_current uniq_bor_set_meta] in *.
    rewrite !list_insert_insert in Hys Hfin.
    subst s. apply Hspec.
    apply (f_equal Datatypes.snd) in Hfin. cbn [Datatypes.snd] in Hfin.
    rewrite fmap_imap in Hfin. erewrite (imap_rel _ _ ys') in Hfin; last exact Hys.
    2: { intros j' y y' (d & g & idx & ->). by destruct y as [[[[[[? ?] ?] ?] ?] ?] [? []]]. }
    rewrite -fmap_imap in Hfin.
    rewrite uniq_bor_future_eq in Hfin.
    rewrite (uniq_prvar_app_irrel _ ((bl, bbs, ys) : ~~ (boxₛ (sliceₛ Mₛ)))) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> m. rewrite list_lookup_fmap.
    destruct (decide (m = Z.to_nat k)) as [->|Hm].
    - rewrite list_lookup_insert ?length_fmap //.
      rewrite list_lookup_imap list_lookup_insert //=.
    - rewrite ?list_lookup_fmap ?list_lookup_imap !list_lookup_insert_ne // ?list_lookup_fmap.
      rewrite -option_fmap_compose. apply option_fmap_ext=> y.
      by destruct y as [[[[[[l0 c0] ξ0] ?] ?] ?] [m0 []]].
  Qed.
End slice_uniq_share_own_ex.
