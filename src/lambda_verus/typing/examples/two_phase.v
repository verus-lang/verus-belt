From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  uniq_bor place_own place_puniq place_resolve place_read place_write place_share place_fat
  reserved_uniq place_two_phase.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Two-phase borrows ([design_docs/two-phase-borrows.md])

A two-phase borrow of the whole referent of [s: &mut i32] ([type_two_phase_borrow_place_instr]
at [PUniq κ PHole], at [β] with a reservation lifetime [β' ⊑ β]): the reservation
[r ◁ᵥ &rsv{β, β'} i32t] and the reserved-blocked place [s ◁ₗ{κ} RsvBlocked i32t β β'].
- [rsv_read]: [let r = &two_phase mut *s; let b = *s; (activation) drop r; (s, b)]: the
  reserved place is read in the first phase ([type_read_place_instr], [lty_rleaf_rsvblk]); when
  [β'] ends, [r] becomes [&uniq{β} i32t] ([unblock_tctx_reserved_uniq]) and the place
  [UniqBlocked i32t β] ([unblock_tctx_vplace_rsv_deep]); [r] is resolved, and the place unblocked
  at its final value when [β] ends.
- [rsv_share_write]: the reserved place is also shared ([type_share_place_instr],
  [lty_sleaf_rsvblk]) and read through the shared reference, the reservation reads
  ([tctx_reserved_uniq_shr]), and the activated borrow is written.
- [rsv_set_snd]: an owned place ([x.1] of a box of a pair, the [Owned]-mode creation), read
  while reserved and written through the activated borrow; the spec is [post 5]. *)

Section two_phase.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  Definition ret_sb : predl_trans' [uniq_borₛ i32ₛ; i32ₛ] (Π! [uniq_borₛ i32ₛ; i32ₛ]) :=
    λ post '-[s; b], post -[s; b].

  (*
  ```
  fn rsv_read<'a>(s: &'a mut i32) -> (&'a mut i32, i32) {
      let b = { let r = &two_phase mut *s; let b = *s; drop(r); b };
      (s, b)
  }
  ```
  *)
  Definition rsv_read : expr := (
    Skip;;                                                       (* s as a place *)
    Newlft;; Newlft;;                                            (* β, then β' ⊑ β *)
    let: "r" := &ᵘ "s" in                                        (* two-phase &mut *s *)
    let: "b" := !ᶜ{MInt i32} "s" in                              (* *s, reserved *)
    Endlft;;                                                     (* end β': activation *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β: unblock *s *)
    jump: "return" ["s"; "b"])%E.

  Lemma rsv_read_type ϝ κ (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_sb]
        +[vs ◁ᵥ &uniq{κ} i32t]
        (subst "return" k (subst "s" vs rsv_read))
        (λ post '-[s], λ mask π,
          let x := uniq_bor_current (𝔄:=i32ₛ) s in
          (∀ s': ~~ (uniq_borₛ i32ₛ),
            uniq_bor_current s' = x → uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'; x] mask π) : Prop).
  Proof.
    rewrite /rsv_read. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ i32t). }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      tyapply (type_newlft [β]). iIntros (β').
      (* the two-phase borrow of *s: a reservation, the referent reserved-blocked *)
      tyapply type_let.
      { apply (type_two_phase_borrow_place_instr _ _ _ vs (PUniq κ PHole) β β' i32t);
          [done|solve_typing|solve_typing|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* *s, while reserved *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vs (PUniq κ PHole) (RsvBlocked i32t β β') i32t β');
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      (* end β': the reservation becomes the borrow, the place blocked *)
      tyapply (type_endlft _ _ _ _ β').
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_rsv_deep _ β β' (PUniq κ PHole) i32t); [solve_typing|solve_typing|].
        apply (unblock_tctx_reserved_uniq _ _ β β' i32t).
        apply unblock_tctx_nil. }
      (* drop r *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *s *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_uniq _ _ κ (PUniq κ PHole) i32t); [done|solve_typing|].
        apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sb /=.
    intros Hpost m1 Hm1 [b [[s1 ζ] [r []]]] (Hb & Hs & Hr & _) Hres
      [b' [[s2 ζ2] []]] (Hb' & Hs2 & Hζ2 & Hfin & _) d g idx. simpl in *.
    injection Hs as -> ->. subst b b' r.
    destruct s as [[[[[l x] ξ] d0] g0] idx0]. destruct m1 as [[[[[l1 x1] ξ1] e1] f1] j1].
    destruct s2 as [[[[[l2 x2] ξ2] e2] f2] j2]. simpl in *.
    rewrite /vplace_blk_fin /= in Hfin.
    injection Hs2 as -> -> -> -> ->. subst x1.
    have -> : x2 = x by rewrite Hfin; exact Hres. by apply Hpost.
  Qed.
  (*
  ```
  fn rsv_share_write<'a>(s: &'a mut i32) -> (&'a mut i32, i32) {
      let r = &two_phase mut *s;
      let c = { let q = &*s; *q };     // a shared borrow of the reserved place
      let e = *&*r;                    // a read by the reservation
      *r = e;                          // activation, then a write through r
      (s, c)
  }
  ```
  *)
  Definition rsv_share_write : expr := (
    Skip;;                                                       (* s as a place *)
    Newlft;; Newlft;;                                            (* β, then β' ⊑ β *)
    let: "r" := &ᵘ "s" in                                        (* two-phase &mut *s *)
    Newlft;;                                                     (* α ⊑ β' *)
    let: "q" := &ˢ "s" in                                        (* &*s, reserved *)
    let: "c" := Load Na1Ord (MInt i32) "q" in                    (* *q *)
    Skip;;                                                       (* drop q *)
    Endlft;;                                                     (* end α *)
    let: "e" := Load Na1Ord (MInt i32) "r" in                    (* *&*r, by the reservation *)
    Skip;;                                                       (* drop &*r *)
    Endlft;;                                                     (* end β': activation *)
    Skip;;                                                       (* r as a place *)
    "r" <-{MInt i32} "e";;                                       (* *r = e *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β: unblock *s *)
    jump: "return" ["s"; "c"])%E.

  Lemma rsv_share_write_type ϝ κ (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_sb]
        +[vs ◁ᵥ &uniq{κ} i32t]
        (subst "return" k (subst "s" vs rsv_share_write))
        (λ post '-[s], λ mask π,
          let x := uniq_bor_current (𝔄:=i32ₛ) s in
          (∀ s': ~~ (uniq_borₛ i32ₛ),
            uniq_bor_current s' = x → uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'; x] mask π) : Prop).
  Proof.
    rewrite /rsv_share_write. simpl_subst.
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
      tyapply (type_newlft [β']). iIntros (α).
      (* &*s, reserved: the place does not change *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _
          (λ (post: predl [at_locₛ i32ₛ; vplaceₛ (uniq_borₛ i32ₛ)])
            (xl: plist (~~) [vplaceₛ (uniq_borₛ i32ₛ)]), let '-[x] := xl in
            post -[(pctx_vloc (PUniq κ (PHole (𝔅:=i32ₛ))) (lty_size (OfTy i32t)) x.1,
              pctx_get (PUniq κ (PHole (𝔅:=i32ₛ))) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) α (RsvBlocked i32t β β') i32t
            (RsvBlocked i32t β β')); [done|by constructor; solve_typing|solve_typing|solve_typing]. }
        intros ? [? []] ?? H. exact H. }
      { solve_typing. } { reflexivity. }
      iIntros (vq). simpl_subst.
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr α i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vc). simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vq (&shr{α} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply unblock_tctx_nil. }
      (* *&*r: the reservation reads *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_reserved_uniq_shr. }
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr β' i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β'} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      (* end β': activation *)
      tyapply (type_endlft _ _ _ _ β').
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_rsv_deep _ β β' (PUniq κ PHole) i32t); [solve_typing|solve_typing|].
        apply (unblock_tctx_reserved_uniq _ _ β β' i32t).
        apply unblock_tctx_nil. }
      (* *r = e *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr ve (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* drop r *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_frame_r. apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *s *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_uniq _ _ κ (PUniq κ PHole) i32t); [done|solve_typing|].
        apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s []] mask π. simpl.
    unfold trans_upper, trans_tail, trans_lower, ret_sb; simpl.
    intros Hpost m1 Hm1 _ [c [[s1 ζ] [r []]]] (Hc & Hs & Hr & _). simpl.
    intros _ [e [c' [[s2 ζ2] [r' []]]]] (He & Hc' & Hs2 & Hr2 & _). simpl.
    intros _ ? _ d g idx Hres [c'' [[s3 ζ3] []]] (Hc'' & Hs3a & Hs3b & Hfin & _) d0 g0 idx0.
    simpl in *. injection Hs as <- <-. subst c r.
    destruct s as [[[[[l x] ξ] d1] g1] idx1]. destruct m1 as [[[[[l1 x1] ξ1] e1] f1] j1].
    destruct s3 as [[[[[l3 x3] ξ3] e3] f3] j3]. simpl in *.
    rewrite /vplace_blk_fin /= in Hfin.
    injection Hs2 as -> ->. subst r' c' c'' x1 e. simpl in *.
    injection Hs3a as -> -> -> -> ->. simpl in Hfin.
    have -> : x3 = x by rewrite Hfin; exact Hres. by apply Hpost.
  Qed.
  (** An owned place: the field [x.1] of a box of a pair, borrowed in two phases (the
      [Owned]-mode creation); it is read while reserved, written through the activated borrow,
      and unblocked at its final value. *)
  Local Definition Pl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].

  (*
  ```
  fn rsv_set_snd(mut x: (i32, i32)) -> i32 {
      { let r = &two_phase mut x.1; let a = x.1; *r = 5; }
      x.1
  }
  ```
  *)
  Definition rsv_set_snd : expr := (
    Newlft;; Newlft;;                                            (* β, then β' ⊑ β *)
    let: "r" := &ᵘ ("x" +ₗ #(struct_off PL Pl 1)) in             (* two-phase &mut x.1 *)
    let: "a" := !ᶜ{MInt i32} ("x" +ₗ #(struct_off PL Pl 1)) in   (* x.1, reserved *)
    Skip;;                                                       (* drop a *)
    Endlft;;                                                     (* end β': activation *)
    let: "five" := MLit (VInt 5) in
    Skip;;                                                       (* r as a place *)
    "r" <-{MInt i32} "five";;                                    (* *r = 5 *)
    Skip;;                                                       (* resolve r *)
    Endlft;;                                                     (* end β: unblock x.1 *)
    let: "v" := !ᶜ{MInt i32} ("x" +ₗ #(struct_off PL Pl 1)) in   (* x.1 *)
    ((#☠;; (#☠;; #☠));; delete [ #8; #4; "x"]);;                (* drop x *)
    jump: "return" ["v"])%E.

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  Lemma rsv_set_snd_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ own_ty 8 Pt]
        (subst "return" k (subst "x" vx rsv_set_snd))
        (λ post '-[_], λ mask π, post 5%Z mask π).
  Proof.
    rewrite /rsv_set_snd. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ PL PHole +[i32t; i32t]). }
      tyapply (type_newlft []). iIntros (β).
      tyapply (type_newlft [β]). iIntros (β').
      (* two-phase &mut x.1 *)
      tyapply type_let.
      { eapply (type_two_phase_borrow_place_instr _ _ _ vx (POwn _ (PField PL +[OfTy i32t] PHole +[]))
          β β' i32t); [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* x.1, reserved *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx (POwn 8 (PField PL +[OfTy i32t] PHole +[]))
          (RsvBlocked i32t β β') i32t β'); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr va i32t). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      (* end β': activation *)
      tyapply (type_endlft _ _ _ _ β').
      { solve_typing. }
      { apply (unblock_tctx_oplace_rsv_deep _ _ β β' (PField PL +[OfTy i32t] PHole +[]) i32t);
          [solve_typing|solve_typing|].
        apply (unblock_tctx_reserved_uniq _ _ β β' i32t).
        apply unblock_tctx_nil. }
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr v5 (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vr (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock x.1 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ (PField PL +[OfTy i32t] PHole +[]) i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      (* x.1 *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx (POwn 8 (PField PL +[OfTy i32t] PHole +[])) (OfTy i32t) i32t
          static); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* drop x *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vx 8 8 (StructLty PL +[OfTy i32t; OfTy i32t])
          (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lx [a [b []]]] []] mask π Hspec. unfold trans_upper, trans_tail, ret_z; simpl.
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ [[[lx' xs] ζ] [r []]] (Hx & Hr & _) _ ? _ d g idx Hres
      [[[lx'' xs'] ζ'] []] (_ & _ & Hfin & _) _.
    simpl in Hc1, Hx, Hr, Hres, Hfin |- *. subst w1 r. injection Hx as -> -> ->.
    rewrite /uniq_bor_set_meta /uniq_bor_set_current /= in Hres.
    rewrite Hfin /oplace_blk_fin /= (uniq_util.uniq_prvar_app_irrel b 5%Z ζi π) Hres. apply Hspec.
  Qed.
End two_phase.
