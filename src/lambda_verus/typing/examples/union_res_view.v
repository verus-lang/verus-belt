From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_share
  place_share_comp place_proj_base place_union place_res place_res_rslv place_res_ops.
From lrust.typing Require Import tyapply place_fat.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Unions in the view of a resolved unique borrow, and the give-up of a unique borrow of an
    unfolded union ([design_docs/union-views.md] §3, §2.1, D17)

The types: [U { a: (u32, u32), b: u32 }] and [W { a: (u32, u32), b: (u16, u16) }] ([repr(C)]
union layouts, all fields overlapping).
- [unblock_read] ([x: Box<&mut U>]): [r = &mut ( *x).a.0; resolve x; *r = 5; end r;
  let c = *x]. The leaf [( *x).a.0] is unblocked in the view of the resolved borrow, below the
  union ([unblock_tctx_oplace_res] at [PUnionF]: the chunks of the union get the final bytes of
  the leaf, [pctx_bset]), and the union is then read as a whole in the view
  ([type_read_place_instr], [lty_rleaf_comp], [crleaf_union]). The result is the current value
  of the union after the unblock: its field [a] is [(5, ( *x).a.1)], its field [b] is invalid.
- [giveup_two] ([w: &mut W], both fields valid): [x = &( *w).a.0; y = &( *w).b.0; give up w;
  end y; end x]. The referent is an unfolded union with two valid fields that are not leaves
  (both are unfolded structs with a shared leaf); it has no opened node ([lty_no_opened]), so
  the give-up rule [type_giveup_vplace_uniq_instr] applies. *)

Section union_res_view.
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

  Local Notation Fa o K := (PUnionF UL +[At; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    0%fin (-[0%Z; 0%Z] : ~~ Aₛ) K).
  Local Notation F0 o := (PField AL +[] PHole +[o]).
  Local Notation Pa lt0 lt1 := (StructLty AL +[lt0; lt1]).
  Local Notation NU la lb := (UnionLty UL +[At; u32t] (+[la; lb] : hlist (λ 𝔄, option (lty 𝔄)) Ul)).

  (** The valid fields of a cell-free union are apart ([uapart]). *)
  Local Ltac solve_uapart :=
    let i := fresh "i" in let j := fresh "j" in let Hc := fresh "Hc" in
    intros i j ? ? ? Hc; exfalso; apply Hc; repeat (inv_fin i; [done|intros i]); inv_fin i.

  Local Notation NUa := (NU (Some (Pa (OfTy u32t) (OfTy u32t))) None).

  Local Lemma crleaf_NUa : lty_crleaf Uₛ NUa.
  Proof.
    apply crleaf_union; [apply _|]. apply ucrleafs_some; [done| |].
    { apply crleaf_struct; [done|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|]. apply crleafs_nil. }
    apply ucrleafs_none, ucrleafs_nil.
  Qed.

  Definition ret_c : predl_trans' [Uₛ] Uₛ := λ post '-[c], post c.

  (*
  ```
  fn unblock_read<'a>(x: Box<&'a mut U>) -> U {   // requires a valid
      /* invalidate ( *x).b */
      let r = &mut ( *x).a.0;      // γ
      /* resolve x */              // ( *x).a.0 is blocked
      *r = 5;
      end r;                       // ( *x).a.0 is unblocked in the view
      let c = *x;                  // the union read as a whole in the view
      c                            // x is dropped
  }
  ```
  *)
  Definition unblock_read : expr := (
    ReBor;;                                                      (* unfold *x *)
    (Skip;; Skip);;                                              (* invalidate ( *x).b *)
    (Skip;; Skip);;                                              (* *x at a *)
    (Skip;; Skip);;                                              (* ( *x).a at its fields *)
    Newlft;;                                                     (* γ *)
    let: "r" := &ᵘ (((Load Na1Ord MPtr "x") +ₗ #(union_off UL Ul 0)) +ₗ #(struct_off AL Al 0)) in
                                                                 (* &mut ( *x).a.0 at γ *)
    (Skip;; Skip;; #☠);;                                         (* resolve x *)
    let: "five" := MLit (VInt 5) in
    Skip;;                                                       (* r as a place *)
    "r" <-{MInt u32} "five";;                                    (* *r = 5 *)
    Skip;;                                                       (* resolve r *)
    Endlft;;                                                     (* unblock ( *x).a.0 *)
    let: "c" := !ᶜ{ty_mty Ut} (Load Na1Ord MPtr "x") in          (* *x *)
    (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "x"]);;   (* drop x *)
    jump: "return" ["c"])%E.

  Lemma unblock_read_type ϝ α (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ Ut] } ret_c]
        +[vx ◁ᵥ own_ty PTR_SIZE (&uniq{α} Ut)]
        (subst "return" k (subst "x" vx unblock_read))
        (λ post '-[(_, m)], λ mask π, is_Some ((uniq_bor_current (𝔄:=Uₛ) m).2 -!! 0%fin) ∧
          ∀ c: ~~ Uₛ, c.2 -!! 0%fin = Some -[5%Z; phd (ptl (default -[0%Z; 0%Z]
            ((uniq_bor_current (𝔄:=Uₛ) m).2 -!! 0%fin)))] → c.2 -!! 1%fin = None →
          post c mask π)%type.
  Proof.
    rewrite /unblock_read. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vx PTR_SIZE PHole Ut α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_oplace_instr (UL:=UL) _ _ _ vx PTR_SIZE (PUniq α PHole)
          +[At; u32t] 1%fin); [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vx PTR_SIZE (PUniq α PHole)
          +[At; u32t] [true; false]); [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vx PTR_SIZE AL (PUniq α (Fa None PHole))
          +[u32t; u32t]). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [α]). iIntros (γ).
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (POwn PTR_SIZE (PUniq α (Fa None (F0 (OfTy u32t)))))
          γ u32t); [done|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* resolve x *)
      tyapply type_seq.
      { eapply (type_resolve_place_instr _ _ _ vx (POwn PTR_SIZE PHole)
          (UniqLty (NU (Some (Pa (UniqBlocked u32t γ) (OfTy u32t))) None) α) _ _ (λ _ _ _ _, True));
          [eapply lty_res_impl;
            [apply lty_res_uniq_cpd; [solve_typing|solve_typing|done|done]|done]|by intros []|solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr γ u32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr v5 (PUniq γ PHole) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{γ} u32t)).
        apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end γ: unblock ( *x).a.0 in the view, below the union *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { eapply (unblock_tctx_oplace_res vx PTR_SIZE γ PHole α (Fa None (F0 (OfTy u32t))) u32t);
          [done|solve_typing|solve_typing|].
        apply unblock_tctx_nil. }
      (* *x: the union read as a whole in the view *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx (POwn PTR_SIZE (PResUniq α PHole)) NUa Ut (lty_rlft NUa));
          [|apply _|simpl; solve_typing].
        split; [|done]. apply (lty_rleaf_comp NUa); [done|apply crleaf_NUa]. }
      { solve_typing. } { reflexivity. }
      iIntros (vc). simpl_subst.
      (* drop x *)
      tyapply type_seq.
      { apply (type_drop_oplace_res_instr _ _ _ vx PTR_SIZE (Z.of_nat PTR_SIZE)
          (ResUniqLty NUa α)); [done|done|done|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lx m] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_c.
    cbn - [union_merge syn_val syn_fval syn_fbytes_ok union_off struct_off pctx_bset uniq_bor_set_current].
    intros [Ha Hp]. destruct m as [[[[[l [cs [o0 [o1 []]]]] ξi] d] g] idx].
    destruct Ha as [a Ha]. cbn in Ha. subst o0. rewrite !uniq_bor_current_set.
    split; [done|]. intros m1 Hm1.
    intros _ _ fb5 _ d' g' idx' Hrr [x' []] (_ & _ & Hfb & Hv & _).
    destruct m1 as [[[[[l1 w1] ξ1] d1] g1] idx1]. simpl in Hrr, Hm1, Hv |- *.
    have H5: (π (uniq_prvar (𝔄:=intₛ u32) 5%Z ξ1)).1 = 5%Z by exact Hrr.
    rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=intₛ u32) _ 5%Z) H5 in Hv.
    rewrite Hv in Hfb. apply Hp; rewrite Hfb !uniq_bor_current_set; simpl; [|done].
    rewrite /union_get /=. by destruct a as [? [? []]].
  Qed.

  (** The union [W { a: (u32, u32), b: (u16, u16) }]. *)
  Notation u16t := (int_ty u16).
  Local Definition Bl : syn_typel := [intₛ u16; intₛ u16].
  Local Definition BL := c_layout (syn_mty <$> Bl).
  Local Definition Bₛ := structₛ BL Bl.
  Local Definition Bt := struct_ty BL +[u16t; u16t].
  Local Definition Wl : syn_typel := [Aₛ; Bₛ].
  Local Definition WL := c_union_layout (syn_mty <$> Wl).
  Local Definition Wₛ := unionₛ WL Wl.
  Local Definition Wt := union_ty WL +[At; Bt].

  Local Notation Wa o K := (PUnionF WL +[At; Bt] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Wl)
    0%fin (-[0%Z; 0%Z] : ~~ Aₛ) K).
  Local Notation Wb o K := (PUnionF WL +[At; Bt] (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) Wl)
    1%fin (-[0%Z; 0%Z] : ~~ Bₛ) K).
  Local Notation B0 o := (PField BL +[] PHole +[o]).
  Local Notation Pb lt0 lt1 := (StructLty BL +[lt0; lt1]).
  Local Notation NW la lb := (UnionLty WL +[At; Bt] (+[la; lb] : hlist (λ 𝔄, option (lty 𝔄)) Wl)).

  Definition ret_none : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (*
  ```
  fn giveup_two<'a>(w: &'a mut W) {   // requires a and b valid
      let x = &( *w).a.0;              // β
      let y = &( *w).b.0;              // δ
      /* give up w */                  // two valid fields of the union are not leaves
      end y; end x;
  }
  ```
  *)
  Definition giveup_two : expr := (
    Skip;;                                                       (* w as a place *)
    (Skip;; Skip);;                                              (* *w at a, b *)
    (Skip;; Skip);;                                              (* ( *w).a at its fields *)
    (Skip;; Skip);;                                              (* ( *w).b at its fields *)
    Newlft;;                                                     (* β *)
    let: "x" := &ˢ (("w" +ₗ #(union_off WL Wl 0)) +ₗ #(struct_off AL Al 0)) in (* &( *w).a.0 at β *)
    Newlft;;                                                     (* δ *)
    let: "y" := &ˢ (("w" +ₗ #(union_off WL Wl 1)) +ₗ #(struct_off BL Bl 0)) in (* &( *w).b.0 at δ *)
    (Skip;; #☠);;                                                (* w given up *)
    Endlft;;                                                     (* end δ *)
    Endlft;;                                                     (* end β *)
    jump: "return" [])%E.

  Lemma giveup_two_type ϝ α (k vw: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_none]
        +[vw ◁ᵥ &uniq{α} Wt]
        (subst "return" k (subst "w" vw giveup_two))
        (λ post '-[m], λ mask π, upat_p (uniq_bor_current (𝔄:=Wₛ) m).2 = [true; true] ∧
          post -[] mask π)%type.
  Proof.
    rewrite /giveup_two. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vw α Wt). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=WL) _ _ _ vw (PUniq α PHole) +[At; Bt] [true; true]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vw AL (PUniq α (Wa (Some (OfTy Bt)) PHole)) +[u32t; u32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vw BL
          (PUniq α (Wb (Some (Pa (OfTy u32t) (OfTy u32t))) PHole)) +[u16t; u16t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [α]). iIntros (β).
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vw (PUniq α (Wa (Some (Pb (OfTy u16t) (OfTy u16t))) (F0 (OfTy u32t)))) β
          (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      tyapply (type_newlft [α]). iIntros (δ).
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u16); vplaceₛ (uniq_borₛ Wₛ)])
          '(-[x]: plist (~~) [vplaceₛ (uniq_borₛ Wₛ)]), post -[(pctx_vloc (PUniq α (Wb None (B0 (OfTy u16t))))
          (lty_size (OfTy u16t)) x.1, pctx_get (PUniq α (Wb None (B0 (OfTy u16t)))) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vw
            (PUniq α (Wb (Some (Pa (ShrBlocked (OfTy u32t) β) (OfTy u32t))) (B0 (OfTy u16t)))) δ
            (OfTy u16t) u16t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* give up w: two valid fields of the union are not leaves ([lty_no_opened]) *)
      tyapply type_seq.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [])
          '(-[_]: plist (~~) [vplaceₛ (uniq_borₛ Wₛ)]), post -[])); last first.
        { apply (type_giveup_vplace_uniq_instr _ _ _ vw α
            (NW (Some (Pa (ShrBlocked (OfTy u32t) β) (OfTy u32t)))
                (Some (Pb (ShrBlocked (OfTy u16t) δ) (OfTy u16t)))));
            [solve_typing|solve_typing|done]. }
        by intros post [x []] mask π Hp _. }
      { solve_typing. } { reflexivity. }
      (* end δ, β *)
      tyapply (type_endlft _ _ _ _ δ).
      { solve_typing. }
      { apply unblock_tctx_cons_just, unblock_tctx_cons_just, unblock_tctx_nil. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just, unblock_tctx_cons_just, unblock_tctx_nil. }
      (* the dead shared references are dropped *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_none /=.
    intros [Hpat Hp]. split; [exact Hpat|].
    repeat (intros ? || case_match); apply Hp.
  Qed.
End union_res_view.
