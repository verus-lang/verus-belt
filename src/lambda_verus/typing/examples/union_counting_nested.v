From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_share
  place_share_comp place_proj_base place_union.
From lrust.typing Require Import tyapply place_fat.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Nested unions: shares and borrows at two levels, a write into the inner union
    ([typing/place_union.v], [design_docs/union-counting.md] §5.9)

The union [U { a: V, b: u32 }] with [V { x: (u16, u16), y: u32 }] in a box [u], at the
[repr(C)] union layouts ([a], [b], [x] and [y] overlap).
- [nest]: [x0 = &u.a.x.0; y = &u.b; w = &u.a.y; end y; end w; z = &mut u.a.x.1; end x0;
  end z] (N9.1): (U) of [u] and of the inner union [u.a], the struct [u.a.x] unfolded, three
  shares at independent lifetimes (the outer field [b] next to the inner node, the inner field
  [y] next to the struct [x]); then (I) at the outer node ([b]) and at the inner node ([y]),
  so that both union steps above [u.a.x.1] have no valid sibling ([PctxUExcl]) for the
  borrow; the ends of [x0] and [z]; the struct, the inner and the outer union folded back.
- [write_inner]: [u.a.y = v] (N9.4): (U) of [u], (I) of [b], and a field write into the inner
  union leaf [u.a] (U-6 through the outer field [a], which has no valid sibling); [u] is
  folded back. *)

Section union_counting_nested.
  Context `{!typeG Σ}.

  Notation u16t := (int_ty u16).
  Notation u32t := (int_ty u32).
  Local Definition Xl : syn_typel := [intₛ u16; intₛ u16].
  Local Definition XL := c_layout (syn_mty <$> Xl).
  Local Definition Xₛ := structₛ XL Xl.
  Local Definition Xt := struct_ty XL +[u16t; u16t].
  Local Definition Vl : syn_typel := [Xₛ; intₛ u32].
  Local Definition VL := c_union_layout (syn_mty <$> Vl).
  Local Definition Vₛ := unionₛ VL Vl.
  Local Definition Vt := union_ty VL +[Xt; u32t].
  Local Definition Ul : syn_typel := [Vₛ; intₛ u32].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[Vt; u32t].

  (** The outer field [a] (index 0) of [u] with the sibling [o] (the place of [b]), and the
      outer field [b] (index 1) with the sibling [o] (the place of [a]). *)
  Local Notation Fa o K := (PUnionF UL +[Vt; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    0%fin (([], -[None; None]) : ~~ Vₛ) K).
  Local Notation Fb o := (PUnionF UL +[Vt; u32t] (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    1%fin (0%Z : ~~ (intₛ u32)) PHole).
  (** The inner fields [a.x] and [a.y], with the sibling [o]. *)
  Local Notation Vx o K := (PUnionF VL +[Xt; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Vl)
    0%fin (-[0%Z; 0%Z] : ~~ Xₛ) K).
  Local Notation Vy o := (PUnionF VL +[Xt; u32t] (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) Vl)
    1%fin (0%Z : ~~ (intₛ u32)) PHole).
  (** The fields [a.x.0] and [a.x.1], with the sibling [o]. *)
  Local Notation F0 o := (PField XL +[] PHole +[o]).
  Local Notation F1 o := (PField XL +[o] PHole +[]).
  Local Notation Px lt0 lt1 := (StructLty XL +[lt0; lt1]).
  Local Notation NV lx ly := (UnionLty VL +[Xt; u32t] (+[lx; ly] : hlist (λ 𝔄, option (lty 𝔄)) Vl)).

  Definition ret_u : predl_trans' [boxₛ Uₛ] (boxₛ Uₛ) := λ post '-[u], post u.

  Local Lemma uapart_ab : uapart UL Ul [true; true].
  Proof. intros i j _ _ _ Hc. exfalso. apply Hc. inv_fin i; [done|]. intros i. inv_fin i; [done|]. intros i. inv_fin i. Qed.
  Local Lemma uapart_xy : uapart VL Vl [true; true].
  Proof. intros i j _ _ _ Hc. exfalso. apply Hc. inv_fin i; [done|]. intros i. inv_fin i; [done|]. intros i. inv_fin i. Qed.

  (*
  ```
  fn nest(u: Box<U>) -> Box<U> {    // requires a, b, a.x and a.y valid
      let x0 = &u.a.x.0;             // α
      let y = &u.b;                  // β
      let w = &u.a.y;                // δ
      end y; end w;
      let z = &mut u.a.x.1;          // γ
      end x0; end z;
      u
  }
  ```
  *)
  Definition nest : expr := (
    (Skip;; Skip);;                                              (* u at a, b *)
    (Skip;; Skip);;                                              (* u.a at x, y *)
    (Skip;; Skip);;                                              (* u.a.x at its fields *)
    Newlft;;                                                     (* γ *)
    Newlft;;                                                     (* α *)
    let: "x0" := &ˢ ((("u" +ₗ #(union_off UL Ul 0)) +ₗ #(union_off VL Vl 0)) +ₗ #(struct_off XL Xl 0)) in
                                                                 (* &u.a.x.0 at α *)
    Newlft;;                                                     (* δ *)
    Newlft;;                                                     (* β *)
    let: "y" := &ˢ ("u" +ₗ #(union_off UL Ul 1)) in            (* &u.b at β *)
    let: "w" := &ˢ (("u" +ₗ #(union_off UL Ul 0)) +ₗ #(union_off VL Vl 1)) in (* &u.a.y at δ *)
    Endlft;;                                                     (* end β *)
    Endlft;;                                                     (* end δ *)
    (Skip;; Skip);;                                              (* invalidate u.b *)
    (Skip;; Skip);;                                              (* invalidate u.a.y *)
    let: "z" := &ᵘ ((("u" +ₗ #(union_off UL Ul 0)) +ₗ #(union_off VL Vl 0)) +ₗ #(struct_off XL Xl 1)) in
                                                                 (* &mut u.a.x.1 at γ *)
    Skip;;                                                       (* resolve z *)
    Endlft;;                                                     (* end α *)
    Endlft;;                                                     (* end γ *)
    (Skip;; Skip);;                                              (* fold u.a.x *)
    (Skip;; Skip);;                                              (* fold u.a *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma nest_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu nest))
        (λ post '-[u], λ mask π, (∃ a b, u.2.2 = -[Some a; Some b] ∧ upat_p a.2 = [true; true]) ∧
          ∀ u', post u' mask π)%type.
  Proof.
    rewrite /nest. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at a, b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[Vt; u32t] [true; true]);
          [apply uapart_ab|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (U) at u.a: x, y *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=VL) _ _ _ vu 4 (Fa (Some (OfTy u32t)) PHole)
          +[Xt; u32t] [true; true]); [apply uapart_xy|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* u.a.x at its fields *)
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vu 4 XL
          (Fa (Some (OfTy u32t)) (Vx (Some (OfTy u32t)) PHole)) +[u16t; u16t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (γ).
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.a.x.0 at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu
          (POwn 4 (Fa (Some (OfTy u32t)) (Vx (Some (OfTy u32t)) (F0 (OfTy u16t))))) α
          (OfTy u16t) u16t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx0). simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (δ).
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &u.b at β *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u32); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), post -[(pctx_vloc (POwn 4 (Fb None))
          (lty_size (OfTy u32t)) x.1, pctx_get (POwn 4 (Fb None)) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu
            (POwn 4 (Fb (Some (NV (Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t))) (Some (OfTy u32t)))))) β
            (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* &u.a.y at δ *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u32); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), post -[(pctx_vloc (POwn 4 (Fa None (Vy None)))
          (lty_size (OfTy u32t)) x.1, pctx_get (POwn 4 (Fa None (Vy None))) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu
            (POwn 4 (Fa (Some (ShrBlocked (OfTy u32t) β)) (Vy (Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t)))))) δ
            (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vw). simpl_subst.
      (* end β *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 β (Fb (Some (NV (Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t)))
            (Some (ShrBlocked (OfTy u32t) δ))))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end δ *)
      tyapply (type_endlft _ _ _ _ δ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 δ (Fa (Some (OfTy u32t))
            (Vy (Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t))))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* (I) at u.b *)
      tyapply type_seq.
      { apply (type_union_invalidate_node_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[Vt; u32t]
          (+[Some (NV (Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t))) (Some (OfTy u32t)));
             Some (OfTy u32t)]) 1%fin);
          [done|done|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (I) at u.a.y *)
      tyapply type_seq.
      { apply (type_union_invalidate_node_oplace_instr (UL:=VL) _ _ _ vu 4 (Fa None PHole) +[Xt; u32t]
          (+[Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t)); Some (OfTy u32t)]) 1%fin);
          [done|done|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* &mut u.a.x.1 at γ *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [uniq_borₛ (intₛ u16); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), λ mask π, ∀ m1: ~~ (uniq_borₛ (intₛ u16)),
          uniq_bor_current m1 = pctx_get (POwn 4 (Fa None (Vx None (F1 (OfTy u16t))))) x.1 →
          post -[m1; (x.1, (pctx_vpath (POwn 4 (Fa None (Vx None (F1 (OfTy u16t))))), uniq_bor_ξi m1) :: x.2)] mask π));
          last first.
        { apply (type_borrow_place_instr _ _ _ vu (POwn 4 (Fa None (Vx None (F1 (ShrBlocked (OfTy u16t) α))))) γ u16t);
            [done|solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vz). simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vz (&uniq{γ} u16t)). apply uniq_bor.uniq_resolve.
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { eapply (unblock_tctx_oplace_shr vu 4 α (Fa None (Vx None (F0 (UniqBlocked u16t γ)))) u16t).
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
          apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end γ *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (Fa None (Vx None (F1 (OfTy u16t)))) u16t); [done|solve_typing|].
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
          apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold u.a.x, u.a, u *)
      tyapply type_seq.
      { apply (type_fold_oplace_struct_instr _ _ _ vu 4 XL (Fa None (Vx None PHole)) +[u16t; u16t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=VL) _ _ _ vu 4 (Fa None PHole) +[Xt; u32t]
          (+[Some Xt; None] : hlist (λ 𝔄, option (type 𝔄)) Vl)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[Vt; u32t]
          (+[Some Vt; None] : hlist (λ 𝔄, option (type 𝔄)) Ul)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      (* the dead shared references are dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). eapply tctx_incl_trans; [apply tctx_incl_resolve_head|].
        eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u.
    cbn - [union_merge syn_val syn_fval syn_fbytes_ok union_off struct_off].
    intros [(a & b & Hu & Ha) Hp]. destruct u as [rc us]. simpl in Hu. subst us.
    split; [done|]. split; [exact Ha|].
    repeat (intros ? || case_match); apply Hp.
  Qed.

  (*
  ```
  fn write_inner(mut u: Box<U>, v: u32) -> Box<U> {   // requires a and b valid
      u.a.y = v;
      u
  }
  ```
  *)
  Definition write_inner : expr := (
    (Skip;; Skip);;                                              (* u at a, b *)
    (Skip;; Skip);;                                              (* invalidate u.b *)
    (("u" +ₗ #(union_off UL Ul 0)) +ₗ #(union_off VL Vl 1)) <-{MInt u32} "v";; (* u.a.y = v *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma write_inner_type ϝ (k vu vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut; vv ◁ᵥ u32t]
        (subst "return" k (subst "u" vu (subst "v" vv write_inner)))
        (λ post '-[u; _], λ mask π, upat_p u.2.2 = [true; true] ∧ ∀ u', post u' mask π)%type.
  Proof.
    rewrite /write_inner. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* (U) at a, b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[Vt; u32t] [true; true]);
          [apply uapart_ab|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (I) at u.b *)
      tyapply type_seq.
      { apply (type_union_invalidate_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[Vt; u32t] [true; true] 1%fin);
          [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* u.a.y = v: a field write of the inner union leaf, through the outer field a *)
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=VL) _ _ _ vu vv (POwn 4 (Fa None PHole)) +[Xt; u32t] 1%fin).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* fold u *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[Vt; u32t]
          (+[Some Vt; None] : hlist (λ 𝔄, option (type 𝔄)) Ul)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] [v []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u.
    cbn - [union_merge syn_val syn_fval syn_fbytes_ok union_off struct_off].
    intros [Hpat Hp]. split; [done|]. split; [by apply uothers_nocell_of_l|].
    repeat (intros ? || case_match); apply Hp.
  Qed.
End union_counting_nested.
