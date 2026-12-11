From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_union
  place_proj_cases.
From lrust.typing Require Import tyapply.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Unions below a box inside the region of a unique borrow

The union [U { a: u32, b: [u8; 4] }] (as in [examples/union.v]). Inside the region of a unique
borrow, a union in the pointee of a box may be unfolded (U): the denotation of the box node is
that of the refinement of its pointee ([prfn_den]; the node pins the bytes of the pointee,
[prfn_breg]), so the chunks of the union come from the current bytes of the pointee ([design_docs/box-bytes.md], §12).
- [f]: [let r = &mut ( **s).a; *r = 5] for [s: &mut Box<U>] with [a] valid: the box unfolded,
  [b] invalidated (IL) and the union unfolded at [a] (U) at [PUniq α (POwn n PHole)], a reborrow
  of the field at a local lifetime, a write through it, the end of the reborrow, (F), the box
  folded back and [s] resolved. The final value of
  [s] is the box at the same location, its union with the chunks merged at [a] with bytes of
  [5] and [a] valid at [5], and the box at bytes of that union (the current bytes of the
  pointee, given by the fold of the box).
- [g]: [( *s.bx).a = 5] for [s: &mut S], [S { n: u32, bx: Box<U> }] with [a] valid: the referent
  unfolded, the box unfolded, (IL) and (U) below the box inside the borrowed struct, a write,
  (F), and the box folded back. The final value of [s]: [n] unchanged, the box as in [f]. *)

Section union_box_example.
  Context `{!typeG Σ}.

  (** The valid fields of a cell-free union are apart ([uapart]). *)
  Local Ltac solve_uapart :=
    let i := fresh "i" in let j := fresh "j" in let Hc := fresh "Hc" in
    intros i j ? ? ? Hc; exfalso; apply Hc; repeat (inv_fin i; [done|intros i]); inv_fin i.

  Notation u32t := (int_ty u32).
  Notation u8t := (int_ty u8).
  Local Definition Bl : syn_typel := [intₛ u8; intₛ u8; intₛ u8; intₛ u8].
  Local Definition BL := c_layout (syn_mty <$> Bl).
  Local Definition Bₛ := structₛ BL Bl.
  Local Definition Bt := struct_ty BL +[u8t; u8t; u8t; u8t].
  Local Definition Ul : syn_typel := [intₛ u32; Bₛ].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[u32t; Bt].

  Definition ret_unit : predl_trans' [] ()%ST := λ post '-[], post ().

  (** [**s] and [( **s).a] for [s: &mut Box<U>]. *)
  Local Notation Kb α n := (PUniq α (POwn n PHole)).
  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul).
  Local Notation Ua := (+[Some u32t; None] : hlist (λ 𝔄, option (type 𝔄)) Ul).
  Local Notation Kba α n := (PUniq α (POwn n (PUnionF UL +[u32t; Bt] Unone 0%fin (0%Z: ~~ (intₛ u32)) PHole))).

  (*
  ```
  fn f(s: &mut Box<U>) { let r = &mut ( **s).a; *r = 5 }
  ```
  (requires [a] valid)
  *)
  Definition f : expr := (
    Skip;;                                                       (* s as a place *)
    (Skip;; Skip);;                                              (* unfold the box *s *)
    (Skip;; Skip);;                                              (* invalidate ( **s).b *)
    (Skip;; Skip);;                                              (* ( **s) at a *)
    Newlft;;                                                     (* β *)
    let: "r" := &ᵘ (Load Na1Ord MPtr "s" +ₗ #(union_off UL Ul 0)) in (* &mut ( **s).a, at β *)
    let: "five" := MLit (VInt 5) in
    Skip;;                                                       (* r as a place *)
    "r" <-{MInt u32} "five";;                                    (* *r = 5 *)
    Skip;;                                                       (* resolve r *)
    Endlft;;                                                     (* end β: unblock ( **s).a *)
    (Skip;; Skip);;                                              (* fold ( **s) *)
    (Skip;; Skip);;                                              (* fold the box *)
    jump: "return" [])%E.

  Lemma f_type ϝ α (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vs ◁ᵥ &uniq{α} (own_ty 4 Ut)]
        (subst "return" k (subst "s" vs f))
        (λ post '-[m], λ mask π, is_Some ((uniq_bor_current (𝔄:=boxₛ Uₛ) m).2.2 -!! 0%fin) ∧
          ∀ fb,
          let u := (union_merge UL Ul (uniq_bor_current (𝔄:=boxₛ Uₛ) m).2.1 0%fin fb,
            ponly (Xl:=Ul) 0%fin (Some 5%Z)) in
          ∀ fbu,
          uniq_bor_future (𝔄:=boxₛ Uₛ) m π = (((uniq_bor_current (𝔄:=boxₛ Uₛ) m).1.1, fbu), u) →
          post tt mask π)%type.
  Proof.
    rewrite /f. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs α (own_ty 4 Ut)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_own_any_instr _ _ _ vs (PUniq α PHole) 4 Ut);
          [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vs (Kb α 4) +[u32t; Bt] 1%fin);
          [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vs (Kb α 4) +[u32t; Bt] [true; false]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vs (Kba α 4) β u32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β u32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr v5 (PUniq β PHole) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_deep _ _ (Kba α 4) u32t); [done|solve_typing|].
          apply unblock_tctx_nil. }
        intros π xl xl' H. unfold vplace_blk_fin in H. cbn [pctx_get pctx_set pctx_vpath] in H. exact H. }
      tyapply type_seq.
      { apply (type_fold_vplace_union_instr (UL:=UL) _ _ _ vs (Kb α 4) +[u32t; Bt] Ua);
          simpl; solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vs (PUniq α PHole) 4 Ut). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π H.
    destruct m as [[[[[l [l' [cs [o0 [o1 []]]]]] ξi] d0] g0] idx0].
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit.
    simpl in H. destruct H as [[a Ha] Hp]. simpl in Ha. subst o0. simpl. split; [done|].
    intros m1 Hm1 _ fb5 _ d g idx Hres [x' []] (Hx' & _ & Hv & _) Hf.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
    destruct x' as [[[[[[lx [lx' [csx [ox0 [ox1 []]]]]] ξx] dx] gx] idxx] bm].
    simpl in *. subst y1. rewrite /pctx_wset /union_put in Hx'.
    rewrite /union_get /union_put in Hx'. rewrite /union_get in Hv.
    cbn - [PlaceGhostB union_merge_at list_inserts vplace_blk_finb] in Hx'.
    cbn - [PlaceGhostB union_merge_at list_inserts vplace_blk_finb] in Hv. rewrite !Nat.add_0_r in Hx'.
    rewrite /union_put in Hx'. cbn - [PlaceGhostB union_merge_at list_inserts vplace_blk_finb] in Hx'.
    injection Hx' as -> Hlx Hcs Ho0 Ho1 -> -> -> ->.
    have Hz5 : default 0 ox0 = 5%Z.
    { rewrite Hv -Hres. apply (uniq_prvar_app_irrel (𝔄:=intₛ u32)). }
    rewrite Hz5 in Ho0. subst ox0 ox1.
    apply (Hp (vplace_blk_finb (PUniq α (POwn 4 (PUnionF UL +[u32t; Bt] Unone 0%fin 0%Z PHole)))
      (l, (l', (cs, -[Some a; None])), ξi, d0, g0, idx0, [([false; false], ζ1)]) π) lx'.2).
    etrans; [|etrans; [exact Hf|]]; last first.
    { rewrite Hlx Hcs. reflexivity. }
    rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=boxₛ Uₛ)).
  Qed.

  (*
  ```
  struct S { n: u32, bx: Box<U> }
  fn g(s: &mut S) { ( *s.bx).a = 5 }
  ```
  (requires [a] valid)
  *)
  Local Definition Sl : syn_typel := [intₛ u32; boxₛ Uₛ].
  Local Definition SL := c_layout (syn_mty <$> Sl).
  Local Definition Sₛ := structₛ SL Sl.
  Local Definition St := struct_ty SL +[u32t; own_ty 4 Ut].
  (** [( *s).bx], [*( *s).bx] and [( *( *s).bx).a]. *)
  Local Notation Kx α := (PUniq α (PField SL +[OfTy u32t] PHole +[])).
  Local Notation Kxb α := (PUniq α (PField SL +[OfTy u32t] (POwn 4 PHole) +[])).
  Local Notation Kxba α := (PUniq α (PField SL +[OfTy u32t]
    (POwn 4 (PUnionF UL +[u32t; Bt] Unone 0%fin (0%Z: ~~ (intₛ u32)) PHole)) +[])).

  Definition g : expr := (
    Skip;;                                                       (* s as a place *)
    (Skip;; Skip);;                                              (* *s *)
    (Skip;; Skip);;                                              (* unfold the box ( *s).bx *)
    (Skip;; Skip);;                                              (* invalidate ( *( *s).bx).b *)
    (Skip;; Skip);;                                              (* *( *s).bx at a *)
    let: "five" := MLit (VInt 5) in
    (Load Na1Ord MPtr ("s" +ₗ #(struct_off SL Sl 1)) +ₗ #(union_off UL Ul 0))
      <-{MInt u32} "five";;                                      (* ( *s.bx).a = 5 *)
    (Skip;; Skip);;                                              (* fold *( *s).bx *)
    (Skip;; Skip);;                                              (* fold the box *)
    jump: "return" [])%E.

  Lemma g_type ϝ α (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vs ◁ᵥ &uniq{α} St]
        (subst "return" k (subst "s" vs g))
        (λ post '-[m], λ mask π,
          is_Some ((phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).2.2 -!! 0%fin) ∧
          ∀ fb, syn_fbytes_ok (5%Z: ~~ (intₛ u32)) fb →
          let u := (union_merge UL Ul (phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).2.1 0%fin fb,
            ponly (Xl:=Ul) 0%fin (Some 5%Z)) in
          ∀ fbu,
          uniq_bor_future (𝔄:=Sₛ) m π =
            -[phd (uniq_bor_current (𝔄:=Sₛ) m);
              (((phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).1.1, fbu), u)] →
          post tt mask π)%type.
  Proof.
    rewrite /g. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs α St). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vs SL (PUniq α PHole) +[u32t; own_ty 4 Ut]).
        simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_own_any_instr _ _ _ vs (Kx α) 4 Ut); [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vs (Kxb α) +[u32t; Bt] 1%fin);
          [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vs (Kxb α) +[u32t; Bt] [true; false]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs v5 (Kxba α) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_union_instr (UL:=UL) _ _ _ vs (Kxb α) +[u32t; Bt] Ua);
          simpl; solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vs (Kx α) 4 Ut). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π H.
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit.
    destruct m as [[[[[l [n0 [[lb [cs [o0 [o1 []]]]] []]]] ξi] d0] g0] idx0].
    cbn - [union_merge union_merge_at union_off list_inserts syn_val syn_fval syn_fbytes_ok] in H |- *.
    destruct H as [[a Ha] Hp]. simpl in Ha. subst o0. split; [done|].
    intros _ fb Hfb Hf. eapply (Hp fb); [apply syn_vfbytes_ok_sized; [done|apply Hfb]|].
    etrans; [|etrans; [exact Hf|]].
    - match goal with |- (π (PrVar (_ ↾ ?p) _)).1 = (π (PrVar (_ ↾ ?q) _)).1 => by rewrite (proof_irrel p q) end.
    - rewrite /union_put. cbn - [union_merge_at union_off list_inserts]. rewrite !Nat.add_0_r. reflexivity.
  Qed.

End union_box_example.
