From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_share
  place_share_comp place_proj_base place_union.
From lrust.typing Require Import tyapply place_fat.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Exact shares of unfolded unions while inner fields are shared
    ([design_docs/union-counting.md] §5.9 N9.3, D17)

[type_share_place_instr] with a compound hole ([lty_sleaf_comp], [lty_shrok]) at an unfolded
union: the place [lt] becomes [ShrBlocked lt β] and the new reference is at the value of the
place ([lty_rfn_sval_exact]); the shared-blocked leaves inside (at [α ⊒ β]) are shared again
from their shared views. The types: [V { x: (u16, u16), y: u32 }] and [U { a: V, b: u32 }]
([repr(C)] union layouts, all fields overlapping).
- [share_v] (one level): [x0 = &v.x.0; r = &*v; end r; end x0] for [v: Box<V>] with [x] and
  [y] valid;
- [share_u] (two levels): [x0 = &u.a.x.0; r = &u.a; end r; r2 = &*u; end r2; end x0] for
  [u: Box<U>] with [a], [b], [a.x], [a.y] valid: the inner union shared while the outer node is
  unfolded, then the outer union, containing the unfolded inner one, shared as a whole. *)

Section union_exact_share.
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

  (** The outer field [a] (index 0) with the sibling [o] (the place of [b]). *)
  Local Notation Fa o K := (PUnionF UL +[Vt; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    0%fin (([], -[None; None]) : ~~ Vₛ) K).
  (** The inner field [x] (index 0) with the sibling [o] (the place of [y]). *)
  Local Notation Vx o K := (PUnionF VL +[Xt; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Vl)
    0%fin (-[0%Z; 0%Z] : ~~ Xₛ) K).
  Local Notation F0 o := (PField XL +[] PHole +[o]).
  Local Notation Px lt0 lt1 := (StructLty XL +[lt0; lt1]).
  Local Notation NV lx ly := (UnionLty VL +[Xt; u32t] (+[lx; ly] : hlist (λ 𝔄, option (lty 𝔄)) Vl)).
  Local Notation NU la lb := (UnionLty UL +[Vt; u32t] (+[la; lb] : hlist (λ 𝔄, option (lty 𝔄)) Ul)).
  (** The inner union with [x.0] shared at [α]. *)
  Local Notation NVα α := (NV (Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t))) (Some (OfTy u32t))).

  Local Lemma uapart_ab : uapart UL Ul [true; true].
  Proof. intros i j _ _ _ Hc. exfalso. apply Hc. inv_fin i; [done|]. intros i. inv_fin i; [done|]. intros i. inv_fin i. Qed.
  Local Lemma uapart_xy : uapart VL Vl [true; true].
  Proof. intros i j _ _ _ Hc. exfalso. apply Hc. inv_fin i; [done|]. intros i. inv_fin i; [done|]. intros i. inv_fin i. Qed.

  Definition ret_v : predl_trans' [boxₛ Vₛ] (boxₛ Vₛ) := λ post '-[v], post v.
  Definition ret_u : predl_trans' [boxₛ Uₛ] (boxₛ Uₛ) := λ post '-[u], post u.

  (*
  ```
  fn share_v(v: Box<V>) -> Box<V> {   // requires x and y valid
      let x0 = &v.x.0;                 // α
      let r = &*v;                     // β ⊑ α, r = *v
      end r; end x0;
      v
  }
  ```
  *)
  Definition share_v : expr := (
    (Skip;; Skip);;                                              (* v at x, y *)
    (Skip;; Skip);;                                              (* v.x at its fields *)
    Newlft;;                                                     (* α *)
    let: "x0" := &ˢ (("v" +ₗ #(union_off VL Vl 0)) +ₗ #(struct_off XL Xl 0)) in (* &v.x.0 at α *)
    Newlft;;                                                     (* β *)
    let: "r" := skips 4 (&ˢ "v") in                              (* &*v at β *)
    Endlft;;                                                     (* end β *)
    Endlft;;                                                     (* end α *)
    (Skip;; Skip);;                                              (* fold v.x *)
    (Skip;; Skip);;                                              (* fold v *)
    jump: "return" ["v"])%E.

  Lemma share_v_type ϝ (k vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Vt] } ret_v]
        +[vv ◁ᵥ own_ty 4 Vt]
        (subst "return" k (subst "v" vv share_v))
        (λ post '-[v], λ mask π, upat_p v.2.2 = [true; true] ∧ ∀ v', post v' mask π)%type.
  Proof.
    rewrite /share_v. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at x, y *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=VL) _ _ _ vv 4 PHole +[Xt; u32t] [true; true]);
          [apply uapart_xy|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* v.x at its fields *)
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vv 4 XL (Vx (Some (OfTy u32t)) PHole) +[u16t; u16t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &v.x.0 at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vv (POwn 4 (Vx (Some (OfTy u32t)) (F0 (OfTy u16t)))) α
          (OfTy u16t) u16t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx0). simpl_subst.
      tyapply (type_newlft [α]). iIntros (β).
      (* &*v at β: the unfolded union as a whole, exactly *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ Vₛ; oplaceₛ Vₛ])
          '(-[x]: plist (~~) [oplaceₛ Vₛ]), post -[(pctx_vloc (POwn 4 (PHole (𝔅:=Vₛ)))
          (lty_size (OfTy Vt)) x.1, pctx_get (POwn 4 (PHole (𝔅:=Vₛ))) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vv (POwn 4 PHole) β (NVα α) (lty_fold (NVα α))
            (ShrBlocked (NVα α) β)); [done| |simpl; solve_typing..].
          cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|split].
          - cbn. split_and!; try done; by vm_compute.
          - cbn [lty_shr_bor_ok hcmap foldr]. split_and?; try exact I; solve_typing. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* end β *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_vplace_comp vv β (POwn 4 PHole)); [by apply cunblk_shr; solve_lty_shrin|by left|].
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vv 4 α (Vx (Some (OfTy u32t)) (F0 (OfTy u16t))) u16t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold v.x, v *)
      tyapply type_seq.
      { apply (type_fold_oplace_struct_instr _ _ _ vv 4 XL (Vx (Some (OfTy u32t)) PHole) +[u16t; u16t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=VL) _ _ _ vv 4 PHole +[Xt; u32t]
          (+[Some Xt; Some u32t] : hlist (λ 𝔄, option (type 𝔄)) Vl)). solve_typing. }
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
    intros post [[lb v] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_v.
    cbn - [union_merge syn_val syn_fval syn_fbytes_ok union_off struct_off].
    intros [Hpat Hp]. split; [exact Hpat|].
    repeat (intros ? || case_match); apply Hp.
  Qed.
  (*
  ```
  fn share_u(u: Box<U>) -> Box<U> {   // requires a, b, a.x and a.y valid
      let x0 = &u.a.x.0;               // α
      let r = &u.a;                    // β ⊑ α, r = u.a
      end r;
      let r2 = &*u;                    // δ ⊑ α, r2 = *u
      end r2; end x0;
      u
  }
  ```
  *)
  Definition share_u : expr := (
    (Skip;; Skip);;                                              (* u at a, b *)
    (Skip;; Skip);;                                              (* u.a at x, y *)
    (Skip;; Skip);;                                              (* u.a.x at its fields *)
    Newlft;;                                                     (* α *)
    let: "x0" := &ˢ ((("u" +ₗ #(union_off UL Ul 0)) +ₗ #(union_off VL Vl 0)) +ₗ #(struct_off XL Xl 0)) in
                                                                 (* &u.a.x.0 at α *)
    Newlft;;                                                     (* β *)
    let: "r" := skips 4 (&ˢ ("u" +ₗ #(union_off UL Ul 0))) in   (* &u.a at β *)
    Endlft;;                                                     (* end β *)
    Newlft;;                                                     (* δ *)
    let: "r2" := skips 6 (&ˢ "u") in                             (* &*u at δ *)
    Endlft;;                                                     (* end δ *)
    Endlft;;                                                     (* end α *)
    (Skip;; Skip);;                                              (* fold u.a.x *)
    (Skip;; Skip);;                                              (* fold u.a *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma share_u_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu share_u))
        (λ post '-[u], λ mask π, (∃ a b, u.2.2 = -[Some a; Some b] ∧ upat_p a.2 = [true; true]) ∧
          ∀ u', post u' mask π)%type.
  Proof.
    rewrite /share_u. simpl_subst.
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
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.a.x.0 at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu
          (POwn 4 (Fa (Some (OfTy u32t)) (Vx (Some (OfTy u32t)) (F0 (OfTy u16t))))) α
          (OfTy u16t) u16t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx0). simpl_subst.
      tyapply (type_newlft [α]). iIntros (β).
      (* &u.a at β: the inner unfolded union as a whole, exactly, below the outer node *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ Vₛ; oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), post -[(pctx_vloc (POwn 4 (Fa None PHole))
          (lty_size (OfTy Vt)) x.1, pctx_get (POwn 4 (Fa None PHole)) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fa (Some (OfTy u32t)) PHole)) β (NVα α)
            (lty_fold (NVα α)) (ShrBlocked (NVα α) β)); [done| |simpl; solve_typing..].
          cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|split].
          - cbn. split_and!; try done; by vm_compute.
          - cbn [lty_shr_bor_ok hcmap foldr]. split_and?; try exact I; solve_typing. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* end β *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_vplace_comp vu β (POwn 4 (Fa (Some (OfTy u32t)) PHole)));
            [by apply cunblk_shr; solve_lty_shrin|by left|].
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      tyapply (type_newlft [α]). iIntros (δ).
      (* &*u at δ: the outer unfolded union, containing the unfolded inner one, exactly *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ Uₛ; oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), post -[(pctx_vloc (POwn 4 (PHole (𝔅:=Uₛ)))
          (lty_size (OfTy Ut)) x.1, pctx_get (POwn 4 (PHole (𝔅:=Uₛ))) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu (POwn 4 PHole) δ (NU (Some (NVα α)) (Some (OfTy u32t)))
            (lty_fold (NU (Some (NVα α)) (Some (OfTy u32t))))
            (ShrBlocked (NU (Some (NVα α)) (Some (OfTy u32t))) δ)); [done| |simpl; solve_typing..].
          cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|split].
          - cbn. split_and!; try done; by vm_compute.
          - cbn [lty_shr_bor_ok hcmap foldr]. split_and?; try exact I; solve_typing. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vr2). simpl_subst.
      (* end δ *)
      tyapply (type_endlft _ _ _ _ δ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_vplace_comp vu δ (POwn 4 PHole)); [by apply cunblk_shr; solve_lty_shrin|by left|].
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 α (Fa (Some (OfTy u32t)) (Vx (Some (OfTy u32t)) (F0 (OfTy u16t)))) u16t).
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold u.a.x, u.a, u *)
      tyapply type_seq.
      { apply (type_fold_oplace_struct_instr _ _ _ vu 4 XL (Fa (Some (OfTy u32t)) (Vx (Some (OfTy u32t)) PHole))
          +[u16t; u16t]). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=VL) _ _ _ vu 4 (Fa (Some (OfTy u32t)) PHole) +[Xt; u32t]
          (+[Some Xt; Some u32t] : hlist (λ 𝔄, option (type 𝔄)) Vl)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[Vt; u32t]
          (+[Some Vt; Some u32t] : hlist (λ 𝔄, option (type 𝔄)) Ul)). solve_typing. }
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
End union_exact_share.
