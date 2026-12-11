From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_fat place_own place_puniq place_read place_write place_share place_proj_rules
  slice_uniq_place.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Sharing the whole referent of a unique borrow while keeping it
    ([design_docs/deep-projection-rules.md])

A unique borrow [s: &mut T] made a place ([s ◁ₗ{κ} OfTy T], [type_uniq_to_vplace_instr]) is
shared whole by the generic shared borrow rule ([type_share_place_instr]; for an unsized [T],
the program is the fat pointer [s] itself): its
leaf becomes [ShrBlocked (OfTy T) β] ([shr_blocked_uniq] of [ltype.v]), which stays readable and
re-shareable while [β] is alive; after [β] it is unblocked ([unblock_tctx_vplace_shr_deep]) at the
same value, and the place is the borrow again ([tctx_vplace_to_uniq]).
- [read_while_shared]: ['β: { let r = &*s; let r2 = &*s; let b = *s; let c = *r; } (s, b + c)]:
  reads of [*s] and a re-share while [&*s] is alive;
- [len_then_write]: ['β: { let r = &*s; let n = r.len(); } s[i] = v; (s, n)] for
  [s: &mut [i32]] (the shared counterpart of [examples/uniq_slice_whole.v]);
- [share_slice_whole_index]: [&( *p)[i]] for a local [p: &mut [i32]]
  ([p ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α]), blocking the whole
  slice shared ([type_share_proj_instr], which does not require the shared place to be
  [Sized]). *)

Section uniq_shr_blocked.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).

  Definition ret_sbc : predl_trans' [uniq_borₛ i32ₛ; i32ₛ; i32ₛ] (Π! [uniq_borₛ i32ₛ; i32ₛ; i32ₛ]) :=
    λ post '-[s; b; c], post -[s; b; c].

  (*
  ```
  fn read_while_shared<'a>(s: &'a mut i32) -> (&'a mut i32, i32, i32) {
      let (b, c) = { let r = &*s; let r2 = &*s; let b = *s; let c = *r2; (b, c) };
      (s, b, c)
  }
  ```
  *)
  Definition read_while_shared : expr := (
    Skip;;                                                       (* s as a place *)
    Newlft;;                                                     (* β *)
    let: "r" := &ˢ "s" in                                        (* &*s *)
    let: "r2" := &ˢ "s" in                                       (* &*s again *)
    let: "b" := !ᶜ{MInt i32} "s" in                              (* *s *)
    let: "c" := Load Na1Ord (MInt i32) "r2" in                   (* *r2 *)
    Skip;; Skip;;                                                (* drop r, r2 *)
    Endlft;;                                                     (* end β: unblock *s *)
    jump: "return" ["s"; "b"; "c"])%E.

  Lemma read_while_shared_type ϝ κ (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 3, +[vhd v ◁ᵥ &uniq{κ} i32t; vhd (vtl v) ◁ᵥ i32t;
            vhd (vtl (vtl v)) ◁ᵥ i32t] } ret_sbc]
        +[vs ◁ᵥ &uniq{κ} i32t]
        (subst "return" k (subst "s" vs read_while_shared))
        (λ post '-[s], λ mask π,
          let x := uniq_bor_current (𝔄:=i32ₛ) s in
          (∀ s': ~~ (uniq_borₛ i32ₛ),
            uniq_bor_current s' = x → uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'; x; x] mask π) : Prop).
  Proof.
    rewrite /read_while_shared. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ i32t). }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &*s: the whole referent becomes shared-blocked at β *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) β (OfTy i32t) i32t
          (ShrBlocked (OfTy i32t) β)); [done|by constructor; solve_typing|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* &*s again: a re-share of the shared-blocked referent *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _
          (λ (post: predl [at_locₛ i32ₛ; vplaceₛ (uniq_borₛ i32ₛ)])
            (xl: plist (~~) [vplaceₛ (uniq_borₛ i32ₛ)]), let '-[x] := xl in
            post -[(pctx_vloc (PUniq κ (PHole (𝔅:=i32ₛ))) (lty_size (OfTy i32t)) x.1,
              pctx_get (PUniq κ (PHole (𝔅:=i32ₛ))) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) β (ShrBlocked (OfTy i32t) β) i32t
            (ShrBlocked (OfTy i32t) β)); [done|by apply lty_sleaf_shrblk_ofty; solve_typing|solve_typing|solve_typing]. }
        intros ? [? []] ?? H. exact H. }
      { solve_typing. } { reflexivity. }
      iIntros (vr2). simpl_subst.
      (* *s, while shared *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vs (PUniq κ PHole) (ShrBlocked (OfTy i32t) β) i32t β);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      (* *r2 *)
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr β i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vc). simpl_subst.
      (* drop r, r2 *)
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq. { apply (type_resolve_val_instr vr2 (&shr{β} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *s *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_shr_deep_ofty _ β (PUniq κ PHole) i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sbc /=.
    intros Hpost _ _ [c [b [[s1 ζ] []]]] (Hc & Hb & Hs & _) d g idx. simpl in *.
    injection Hs as -> ->. subst b c. destruct s as [[[[[l x] ξ] d0] g0] idx0].
    by apply Hpost.
  Qed.

  (** The element [s[i]] of the slice place of [s] at [κ]. *)
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel κ vi := (PUniq κ (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma Kel_vexpr κ (vs vi: val) :
    pctx_vexpr (Kel κ vi) vs =
      BinOp OffsetOp (Proj 0 vs) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize i32ₛ))))).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_sn : predl_trans' [uniq_borₛ (sliceₛ i32ₛ); intₛ usize]
      (Π! [uniq_borₛ (sliceₛ i32ₛ); intₛ usize]) :=
    λ post '-[s; n], post -[s; n].

  (*
  ```
  fn len_then_write<'a>(s: &'a mut [i32], i: usize, v: i32) -> (&'a mut [i32], usize) {
      let n = { let r: &[i32] = &*s; r.len() };   // the whole slice shared, s kept
      s[i] = v;                                   // after the share has ended
      (s, n)
  }
  ```
  *)
  Definition len_then_write : expr := (
    Skip;;                                                       (* s as a place *)
    Newlft;;                                                     (* β *)
    let: "r" := &ˢ "s" in                                        (* &*s: the fat pointer s *)
    let: "n" := Proj 1 "r" in                                    (* r.len() *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β: unblock *s *)
    Skip;;                                                       (* s as a slice place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* its element i *)
    slice_elem "s" "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;       (* s[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* fold the slice place *)
    Skip;;                                                       (* s as a borrow *)
    jump: "return" ["s"; "n"])%E.

  Lemma len_then_write_type ϝ κ (k vs vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} (slice_ty i32t); vhd (vtl v) ◁ᵥ usizet] } ret_sn]
        +[vs ◁ᵥ &uniq{κ} (slice_ty i32t); vi ◁ᵥ usizet; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv len_then_write))))
        (λ post '-[s; i; v], λ mask π,
          let x := uniq_bor_current (𝔄:=sliceₛ i32ₛ) s in
          ((Z.to_nat i < length x)%nat ∧
          ∀ s': ~~ (uniq_borₛ (sliceₛ i32ₛ)),
            uniq_bor_current s' = <[Z.to_nat i := v]> x →
            uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'; Z.of_nat (length x)] mask π) : Prop).
  Proof.
    rewrite /len_then_write /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ (slice_ty i32t)). }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &*s: the whole slice shared at β (the fat pointer s) *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _
          (λ (post: predl [at_locₛ (sliceₛ i32ₛ); vplaceₛ (uniq_borₛ (sliceₛ i32ₛ))])
            (xl: plist (~~) [vplaceₛ (uniq_borₛ (sliceₛ i32ₛ))]), let '-[x] := xl in
            post -[(pctx_vloc (PUniq κ (PHole (𝔅:=sliceₛ i32ₛ))) (lty_size (OfTy (slice_ty i32t))) x.1,
              pctx_get (PUniq κ (PHole (𝔅:=sliceₛ i32ₛ))) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) β (OfTy (slice_ty i32t))
            (slice_ty i32t) (ShrBlocked (OfTy (slice_ty i32t)) β));
            [done|
             by constructor; solve_typing|solve_typing|solve_typing]. }
        intros ? [? []] ?? H. exact H. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* r.len() *)
      tyapply type_let. { apply (type_slice_len_instr β i32t vr). }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* drop r *)
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β} (slice_ty i32t))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *s *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_shr_deep_ofty _ β (PUniq κ PHole) (slice_ty i32t)); [solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      (* s as a borrow again, then as a slice place; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vs κ i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (PUniq κ PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (PUniq κ PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (PUniq κ PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr κ vs vi).
        eapply (type_write_place_instr _ _ _ vs vv (Kel κ vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place back; s as a borrow *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (PUniq κ PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (PUniq κ PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (PUniq κ PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_to_uniq_instr _ _ _ vs κ i32t); solve_typing. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sn /=.
    destruct s as [[[[[ls xs] ξs] ds] gs] ids]. simpl.
    intros [Hi Hpost] _ [n [x1 [i' [v' []]]]] (Hn & -> & <- & <- & _) d g idx. simpl in *.
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d0 g0 idx0. subst n.
    apply Hpost.
    { rewrite /= drop_0. set L := take _ xs ++ v :: drop _ xs.
      rewrite (_: match take 1 (drop (Z.to_nat i) L) with [] => [] | x0 :: xs' => x0 :: xs' end =
        take 1 (drop (Z.to_nat i) L)); [|by destruct (take 1 _)].
      rewrite take_drop take_drop /L insert_take_drop //. }
    rewrite /uniq_bor_future /=. exact (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ) _ xs ξs π).
  Qed.

  (** [&( *p)[i]] for a local [p: &mut [i32]] ([p ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α], the
      user's slice example), blocking the whole slice shared: the slice is shared whole at [β]
      (the fat pointer loaded from [p], [type_share_place_instr] at the whole referent), the shared reference viewed
      and changed along [[PjIndex i]], and the element shared ([type_share_proj_instr]). The
      referent stays readable while [β] is alive. *)
  Lemma share_slice_whole_index ϝ α β I (vp vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; β ⊑ₗ [α]] I
      +[vp ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α; vi ◁ᵥ int_ty usize]
      (Skip;; &ˢ (pe_ptr (proj_place (POwn 16 (PUniq α PHole))
        (Kidx i32t (VariableLength vi) inhabitant PHole) vp)))
      (λ v, +[v ◁ᵥ &shr{β} i32t; vp ◁ₗown{16} UniqLty (ShrBlocked (OfTy (slice_ty i32t)) β) α;
        vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2) ∧
        ∀ l, post -[(l, uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2 !!! Z.to_nat i); x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_instr _ _ _ vp (POwn 16 (PUniq α PHole)) β
        (OfTy (slice_ty i32t)) (ShrBlocked (OfTy (slice_ty i32t)) β) [PjIndex vi] (slice_ty i32t));
        [solve_proj_ctx|done|done|simpl; constructor; solve_typing|
         simpl; solve_typing|simpl; solve_typing|
         simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|]. apply Hp.
  Qed.
End uniq_shr_blocked.
