From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_share
  place_share_comp place_proj_base place_union.
From lrust.typing Require Import tyapply place_fat.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Fields of unions shared and borrowed at independent lifetimes
    ([typing/place_union.v], [design_docs/union-counting.md] §5.1, §5.9)

The union [U { a: (u32, u32), b: u32 }] in a box [u], at the [repr(C)] union layout ([a] and
[b] overlap at [a.0]). Both fields valid, (U) unfolds the union into the leaves of [a] and
[b], and [a] is unfolded into its fields.
- [ex_xz], [ex_zx]: [x = &u.a.0; y = &u.b; end y; z = &mut u.a.1; end x; end z] and the same
  with [z] ending before [x]: two shares at independent lifetimes, the end of [y], (I) at the
  node of [u] ([b] while [a.0] is shared, [type_union_invalidate_node_oplace_instr]: the
  borrow below the union needs [b] invalid, [PctxUExcl]), the borrow of [a.1], and the ends
  of [x] and [z] in either order; then [a] and [u] are folded back. Lifetimes end in the
  reverse order of their creation, so in [ex_xz] the lifetime [γ] of [z] is created before the
  lifetime [α] of [x]. *)

Section union_counting.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Local Definition Al : syn_typel := [intₛ u32; intₛ u32].
  Local Definition AL := c_layout (syn_mty <$> Al).
  Local Definition Aₛ := structₛ AL Al.
  Local Definition At := struct_ty AL +[u32t; u32t].
  Local Definition Ul : syn_typel := [Aₛ; intₛ u32].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[At; u32t].

  (** The field [a] (index 0) of [u] with the sibling [o] (the place of [b]), and the field [b]
      (index 1) with the sibling [o] (the place of [a]). *)
  Local Notation Fa o K := (PUnionF UL +[At; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    0%fin (-[0%Z; 0%Z] : ~~ Aₛ) K).
  Local Notation Fb o := (PUnionF UL +[At; u32t] (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    1%fin (0%Z : ~~ (intₛ u32)) PHole).
  (** The fields [a.0] and [a.1], with the sibling [o]. *)
  Local Notation F0 o := (PField AL +[] PHole +[o]).
  Local Notation F1 o := (PField AL +[o] PHole +[]).
  Local Notation Pa lt0 lt1 := (StructLty AL +[lt0; lt1]).

  Definition ret_u : predl_trans' [boxₛ Uₛ] (boxₛ Uₛ) := λ post '-[u], post u.

  Local Lemma uapart_ab : uapart UL Ul [true; true].
  Proof. intros i j _ _ _ Hc. exfalso. apply Hc. inv_fin i; [done|]. intros i. inv_fin i; [done|]. intros i. inv_fin i. Qed.

  (*
  ```
  fn ex_xz(u: Box<U>) -> Box<U> {   // requires a and b valid
      let x = &u.a.0;                // α
      { let y = &u.b; }              // β ends
      let z = &mut u.a.1;            // γ
      end x; end z;
      u
  }
  ```
  *)
  Definition ex_xz : expr := (
    (Skip;; Skip);;                                              (* u at a, b *)
    (Skip;; Skip);;                                              (* u.a at its fields *)
    Newlft;;                                                     (* γ *)
    Newlft;;                                                     (* α *)
    let: "x" := &ˢ (("u" +ₗ #(union_off UL Ul 0)) +ₗ #(struct_off AL Al 0)) in (* &u.a.0 at α *)
    Newlft;;                                                     (* β *)
    let: "y" := &ˢ ("u" +ₗ #(union_off UL Ul 1)) in            (* &u.b at β *)
    Endlft;;                                                     (* end β *)
    (Skip;; Skip);;                                              (* invalidate u.b *)
    let: "z" := &ᵘ (("u" +ₗ #(union_off UL Ul 0)) +ₗ #(struct_off AL Al 1)) in (* &mut u.a.1 at γ *)
    Skip;;                                                       (* resolve z *)
    Endlft;;                                                     (* end α *)
    Endlft;;                                                     (* end γ *)
    (Skip;; Skip);;                                              (* fold u.a *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma ex_xz_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu ex_xz))
        (λ post '-[u], λ mask π, upat_p u.2.2 = [true; true] ∧ ∀ u', post u' mask π)%type.
  Proof.
    rewrite /ex_xz. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at a, b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[At; u32t] [true; true]);
          [apply uapart_ab|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* u.a at its fields *)
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vu 4 AL (Fa (Some (OfTy u32t)) PHole) +[u32t; u32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (γ).
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.a.0 at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fa (Some (OfTy u32t)) (F0 (OfTy u32t)))) α
          (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &u.b at β *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u32); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), post -[(pctx_vloc (POwn 4 (Fb None))
          (lty_size (OfTy u32t)) x.1, pctx_get (POwn 4 (Fb None)) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fb (Some (Pa (ShrBlocked (OfTy u32t) α) (OfTy u32t))))) β
            (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* end β *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 β (Fb (Some (Pa (ShrBlocked (OfTy u32t) α) (OfTy u32t)))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* (I) at u.b *)
      tyapply type_seq.
      { apply (type_union_invalidate_node_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[At; u32t]
          (+[Some (Pa (ShrBlocked (OfTy u32t) α) (OfTy u32t)); Some (OfTy u32t)]) 1%fin);
          [done|done|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* &mut u.a.1 at γ *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [uniq_borₛ (intₛ u32); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), λ mask π, ∀ m1: ~~ (uniq_borₛ (intₛ u32)),
          uniq_bor_current m1 = pctx_get (POwn 4 (Fa None (F1 (OfTy u32t)))) x.1 →
          post -[m1; (x.1, (pctx_vpath (POwn 4 (Fa None (F1 (OfTy u32t)))), uniq_bor_ξi m1) :: x.2)] mask π));
          last first.
        { apply (type_borrow_place_instr _ _ _ vu (POwn 4 (Fa None (F1 (ShrBlocked (OfTy u32t) α)))) γ u32t);
            [done|solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vz). simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vz (&uniq{γ} u32t)). apply uniq_bor.uniq_resolve.
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { eapply (unblock_tctx_oplace_shr vu 4 α (Fa None (F0 (UniqBlocked u32t γ))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end γ *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (Fa None (F1 (OfTy u32t))) u32t); [done|solve_typing|].
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold u.a, u *)
      tyapply type_seq.
      { apply (type_fold_oplace_struct_instr _ _ _ vu 4 AL (Fa None PHole) +[u32t; u32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[At; u32t]
          (+[Some At; None] : hlist (λ 𝔄, option (type 𝔄)) Ul)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      (* the dead shared references are dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [Hpat Hp]. split; [done|].
    repeat (intros ? || case_match); apply Hp.
  Qed.
  (*
  ```
  fn ex_zx(u: Box<U>) -> Box<U> {   // requires a and b valid
      let x = &u.a.0;                // α
      { let y = &u.b; }              // β ends
      let z = &mut u.a.1;            // γ
      end z; end x;
      u
  }
  ```
  *)
  Definition ex_zx : expr := (
    (Skip;; Skip);;                                              (* u at a, b *)
    (Skip;; Skip);;                                              (* u.a at its fields *)
    Newlft;;                                                     (* α *)
    let: "x" := &ˢ (("u" +ₗ #(union_off UL Ul 0)) +ₗ #(struct_off AL Al 0)) in (* &u.a.0 at α *)
    Newlft;;                                                     (* β *)
    let: "y" := &ˢ ("u" +ₗ #(union_off UL Ul 1)) in            (* &u.b at β *)
    Endlft;;                                                     (* end β *)
    (Skip;; Skip);;                                              (* invalidate u.b *)
    Newlft;;                                                     (* γ *)
    let: "z" := &ᵘ (("u" +ₗ #(union_off UL Ul 0)) +ₗ #(struct_off AL Al 1)) in (* &mut u.a.1 at γ *)
    Skip;;                                                       (* resolve z *)
    Endlft;;                                                     (* end γ *)
    Endlft;;                                                     (* end α *)
    (Skip;; Skip);;                                              (* fold u.a *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma ex_zx_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu ex_zx))
        (λ post '-[u], λ mask π, upat_p u.2.2 = [true; true] ∧ ∀ u', post u' mask π)%type.
  Proof.
    rewrite /ex_zx. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at a, b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[At; u32t] [true; true]);
          [apply uapart_ab|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* u.a at its fields *)
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vu 4 AL (Fa (Some (OfTy u32t)) PHole) +[u32t; u32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.a.0 at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fa (Some (OfTy u32t)) (F0 (OfTy u32t)))) α
          (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &u.b at β *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u32); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), post -[(pctx_vloc (POwn 4 (Fb None))
          (lty_size (OfTy u32t)) x.1, pctx_get (POwn 4 (Fb None)) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fb (Some (Pa (ShrBlocked (OfTy u32t) α) (OfTy u32t))))) β
            (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* end β *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 β (Fb (Some (Pa (ShrBlocked (OfTy u32t) α) (OfTy u32t)))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* (I) at u.b *)
      tyapply type_seq.
      { apply (type_union_invalidate_node_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[At; u32t]
          (+[Some (Pa (ShrBlocked (OfTy u32t) α) (OfTy u32t)); Some (OfTy u32t)]) 1%fin);
          [done|done|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (γ).
      (* &mut u.a.1 at γ *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [uniq_borₛ (intₛ u32); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), λ mask π, ∀ m1: ~~ (uniq_borₛ (intₛ u32)),
          uniq_bor_current m1 = pctx_get (POwn 4 (Fa None (F1 (OfTy u32t)))) x.1 →
          post -[m1; (x.1, (pctx_vpath (POwn 4 (Fa None (F1 (OfTy u32t)))), uniq_bor_ξi m1) :: x.2)] mask π));
          last first.
        { apply (type_borrow_place_instr _ _ _ vu (POwn 4 (Fa None (F1 (ShrBlocked (OfTy u32t) α)))) γ u32t);
            [done|solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vz). simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vz (&uniq{γ} u32t)). apply uniq_bor.uniq_resolve.
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end γ *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { (* the final value of [u] is not needed by the spec *)
        simpl. eapply (unblock_tctx_impl _ _ _ _ _ _ (λ _ _ _, True)); last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (Fa None (F1 (ShrBlocked (OfTy u32t) α))) u32t); [done|solve_typing|].
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        done. }
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { eapply (unblock_tctx_oplace_shr vu 4 α (Fa None (F0 (OfTy u32t))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold u.a, u *)
      tyapply type_seq.
      { apply (type_fold_oplace_struct_instr _ _ _ vu 4 AL (Fa None PHole) +[u32t; u32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[At; u32t]
          (+[Some At; None] : hlist (λ 𝔄, option (type 𝔄)) Ul)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      (* the dead shared references are dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [Hpat Hp]. split; [done|].
    repeat (intros ? || case_match); apply Hp.
  Qed.
End union_counting.
