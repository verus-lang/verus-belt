From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own uniq_bor slice
  place_own place_puniq place_resolve place_share place_fat reserved_uniq place_two_phase.
From lrust.typing Require Import uniq_util place_res_rslv tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Giving up a unique borrow whose whole referent is reborrowed

([design_docs/blocked-referent-resolve.md].) A reborrowed whole referent
([UniqLty (UniqBlocked ty α) κ], [uniq_blocked_uniq]) is a compound body of one node, whose
prophecy variable is reserved on that of the reborrow: the borrow can be given up while the
reborrow lives, its final value being that of the reborrow.
- [reborrow]: [fn reborrow<'a>(x: &'a mut i32) -> &'a mut i32 { &mut *x }]: [x] is given up
  at once after the reborrow ([tctx_drop_vplace_uniq]).
- [reborrow_nested]: [fn reborrow_nested<'a, 'b>(w: &'a mut &'b mut [i32]) -> &'a mut [i32]
  { &mut **w }]: the reborrowed referent is the unsized referent of a nested borrow; [w] is
  given up in a step ([type_giveup_vplace_uniq_instr], the nested borrow shared into its view,
  [share_view_uniq_blk]).
- [rsv_give]: [s: &mut i32] given up while a two-phase borrow of [*s] is reserved; the final
  value of [s] is that of the borrow, here its current value.
- [reborrow_field_type]: [x: &mut (&mut i32, i32)], [&mut *x.0] (the whole referent of the
  nested borrow [x.0]), [x] given up in a step.
- [share_give]: [fn share_give<'a>(s: &'a mut [i32]) -> &'a [i32] { &*s }]: [s] is given up
  while its unsized whole referent is shared ([shr_blocked_uniq]); its final value is its
  current value. *)

Section whole_referent.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.

  Definition ret_uniq_i32 : predl_trans' [uniq_borₛ i32ₛ] (uniq_borₛ i32ₛ) :=
    λ post '-[r], post r.

  Definition reborrow : expr := (
    Skip;;                                          (* x as a place *)
    let: "r" := &ᵘ "x" in                           (* &mut *x *)
    jump: "return" ["r"])%E.

  Lemma reborrow_type ϝ α (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t] } ret_uniq_i32]
        +[vx ◁ᵥ &uniq{α} i32t]
        (subst "return" k (subst "x" vx reborrow))
        (λ post '-[m], λ mask π, (∀ r: ~~ (uniq_borₛ i32ₛ),
          uniq_bor_current r = uniq_bor_current (𝔄:=i32ₛ) m →
          uniq_bor_future (𝔄:=i32ₛ) m π = uniq_bor_future r π → post r mask π) : Prop).
  Proof.
    rewrite /reborrow. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vx α i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (PUniq α PHole) α i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      (* give up x, its whole referent reborrowed *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /ret_uniq_i32 /=.
    intros m1 Hc1. rewrite /trans_lower /=. intros Hfin.
    apply Hspec; [done|]. rewrite Hfin.
    rewrite -Hc1. by destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1].
  Qed.

  Definition ret_uniq_s : predl_trans' [uniq_borₛ Sₛ] (uniq_borₛ Sₛ) := λ post '-[r], post r.

  Definition reborrow_nested : expr := (
    Skip;;                                          (* w as a place *)
    Seq Skip Skip;;                                 (* *w unfolded *)
    let: "r" := &ᵘ (Load Na1Ord fat_mty "w") in     (* &mut **w *)
    (Skip;; #☠);;                                   (* w given up *)
    jump: "return" ["r"])%E.

  Lemma reborrow_nested_type ϝ α β (k vw: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} St] } ret_uniq_s]
        +[vw ◁ᵥ &uniq{α} (&uniq{β} St)]
        (subst "return" k (subst "w" vw reborrow_nested))
        (λ post '-[w], λ mask π, (∀ r: ~~ (uniq_borₛ Sₛ),
          uniq_bor_current r = uniq_bor_current (𝔄:=Sₛ) (uniq_bor_current (𝔄:=uniq_borₛ Sₛ) w) →
          uniq_bor_future (𝔄:=uniq_borₛ Sₛ) w π =
            (uniq_bor_future r π, uniq_bor_future (𝔄:=Sₛ) (uniq_bor_current (𝔄:=uniq_borₛ Sₛ) w) π) →
          post r mask π) : Prop).
  Proof.
    rewrite /reborrow_nested. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq.
      { apply (type_uniq_to_vplace_instr _ _ _ vw α (&uniq{β} St)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_instr _ _ _ vw (PUniq α PHole) St β). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vw (PUniq α (PUniq β PHole)) α St);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      (* give up w, the whole referent of the nested borrow reborrowed *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vw α (UniqLty (UniqBlocked St α) β));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [w []] mask π. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /trans_lower /ret_uniq_s /=.
    intros m1 Hc1 Hfin. apply Hspec; [done|]. rewrite Hfin -Hc1.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1].
    destruct w as [[[[[lw [[[[[l2 y2] ξ2] d2] g2] idx2]] ξw] dw] gw] idxw]. simpl in *. by subst.
  Qed.

  Definition ret_none : predl_trans' [] (Π! []) := λ post '-[], post -[].

  Definition rsv_give : expr := (
    Skip;;                                                       (* s as a place *)
    Newlft;; Newlft;;                                            (* β, then β' ⊑ β *)
    let: "r" := &ᵘ "s" in                                        (* two-phase &mut *s *)
    Endlft;;                                                     (* end β': activation *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β *)
    jump: "return" [])%E.

  Lemma rsv_give_type ϝ κ (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_none]
        +[vs ◁ᵥ &uniq{κ} i32t]
        (subst "return" k (subst "s" vs rsv_give))
        (λ post '-[s], λ mask π,
          (uniq_bor_future (𝔄:=i32ₛ) s π = uniq_bor_current (𝔄:=i32ₛ) s → post -[] mask π) : Prop).
  Proof.
    rewrite /rsv_give. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ i32t). }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      tyapply (type_newlft [β]). iIntros (β').
      tyapply type_let.
      { apply (type_two_phase_borrow_place_instr _ _ _ vs (PUniq κ PHole) β β' i32t);
          [done|solve_typing|solve_typing|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* give up s while its two-phase borrow is reserved *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]).
        eapply (tctx_incl_ext _ _ (λ (post: predl []) '(-[x]: plist (~~) [vplaceₛ (uniq_borₛ i32ₛ)]), λ mask π,
          uniq_bor_future (𝔄:=i32ₛ) x.1 π =
            (π (uniq_prvar (uniq_bor_current (𝔄:=i32ₛ) x.1) (blk_lookup x.2 []))).1 →
          post -[] mask π)); [apply tctx_drop_vplace_uniq; [solve_typing|done|done]|].
        intros post [x []] mask π. done. }
      (* end β': the reservation becomes the borrow *)
      tyapply (type_endlft _ _ _ _ β').
      { solve_typing. }
      { apply (unblock_tctx_reserved_uniq _ _ β β' i32t). apply unblock_tctx_nil. }
      (* drop r *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_nil. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_none /=.
    intros Hspec m1 Hc1 Hfin [c []] [-> _].
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. simpl in *. intros Hres _ _.
    apply Hspec. rewrite Hfin -Hc1. exact Hres.
  Qed.

  Definition ret_shr_s : predl_trans' [at_locₛ Sₛ] (at_locₛ Sₛ) := λ post '-[r], post r.

  Definition share_give : expr := (
    Skip;;                                          (* s as a place *)
    let: "r" := &ˢ "s" in                           (* &*s *)
    (Skip;; #☠);;                                   (* s given up *)
    jump: "return" ["r"])%E.

  Lemma share_give_type ϝ κ (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &shr{κ} St] } ret_shr_s]
        +[vs ◁ᵥ &uniq{κ} St]
        (subst "return" k (subst "s" vs share_give))
        (λ post '-[s], λ mask π, (∀ r: ~~ (at_locₛ Sₛ),
          r.2 = uniq_bor_current (𝔄:=Sₛ) s →
          uniq_bor_future (𝔄:=Sₛ) s π = uniq_bor_current (𝔄:=Sₛ) s → post r mask π) : Prop).
  Proof.
    rewrite /share_give. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ St). }
      { solve_typing. } { reflexivity. }
      (* &*s: the whole referent becomes shared-blocked at κ *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) κ (OfTy St) St
          (ShrBlocked (OfTy St) κ)); [done|by constructor; solve_typing|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* give up s while its whole referent is shared *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vs κ (ShrBlocked (OfTy St) κ));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_shr_s /=.
    intros Hspec Hfin. apply Hspec; [done|]. by rewrite Hfin list_fmap_id.
  Qed.

  (* A struct [(&mut i32, i32)]. *)
  Local Definition FL := c_layout [MPtr; MInt i32].
  Local Definition Fₛ := (structₛ FL [uniq_borₛ i32ₛ; i32ₛ])%ST.
  Local Definition Ft β := struct_ty FL +[(&uniq{β} i32t)%T; i32t].
  Local Notation KF α := (PUniq α (PField FL +[] (PHole (𝔅:=uniq_borₛ i32ₛ)) +[OfTy i32t])).
  Local Notation KFf α β := (PUniq α (PField FL +[] (PUniq β (PHole (𝔅:=i32ₛ))) +[OfTy i32t])).

  Definition reborrow_field : expr := (
    Skip;;                                          (* x as a place *)
    Seq Skip Skip;;                                 (* *x unfolded *)
    Seq Skip Skip;;                                 (* *x.0 unfolded *)
    let: "r" := &ᵘ (Load Na1Ord MPtr ("x" +ₗ #(struct_off FL [uniq_borₛ i32ₛ; i32ₛ] 0))) in (* &mut *x.0 *)
    (Skip;; #☠);;                                   (* x given up *)
    jump: "return" ["r"])%E.

  Lemma reborrow_field_type ϝ α β (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t] } ret_uniq_i32]
        +[vx ◁ᵥ &uniq{α} (Ft β)]
        (subst "return" k (subst "x" vx reborrow_field))
        (λ post '-[x], λ mask π, (∀ r: ~~ (uniq_borₛ i32ₛ),
          uniq_bor_current r =
            uniq_bor_current (𝔄:=i32ₛ) (phd (uniq_bor_current (𝔄:=Fₛ) x)) →
          uniq_bor_future (𝔄:=Fₛ) x π =
            -[(uniq_bor_future r π, uniq_bor_future (𝔄:=i32ₛ) (phd (uniq_bor_current (𝔄:=Fₛ) x)) π);
              phd (ptl (uniq_bor_current (𝔄:=Fₛ) x))] →
          post r mask π) : Prop).
  Proof.
    rewrite /reborrow_field. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vx α (Ft β)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vx FL (PUniq α PHole) +[(&uniq{β} i32t)%T; i32t]).
        simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_instr _ _ _ vx (KF α) i32t β). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* &mut *x.0, at α: the whole referent of the borrow of the field *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (KFf α β) α i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      (* give up x, with a nested borrow whose whole referent is reborrowed *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vx α
          (StructLty FL +[UniqLty (UniqBlocked i32t α) β; OfTy i32t]));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [x []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_uniq_i32 /=.
    intros Hspec m1 Hc1 Hfin. apply Hspec; [done|]. rewrite Hfin -Hc1.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1].
    destruct x as [[[[[lx [u [w []]]] ξx] dx] gx] idxx].
    destruct u as [[[[[l2 y2] ξ2] d2] g2] idx2]. simpl in *. by subst.
  Qed.
End whole_referent.
