From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  uniq_bor slice place_own place_puniq place_resolve place_read place_write place_share
  place_fat place_raw place_proj_rules.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Two-phase borrows ([design_docs/two-phase-p-design.md])

A two-phase borrow is a reservation, the pointer to the place as a raw pointer
([type_reserve_place_instr]: the place is unchanged), and an activation, the mutable borrow at
the reserved pointer ([type_activate_place_instr]: its specification requires the pointer to
be the pointer to the place at activation). Between the two, the place is used as usual.
- [rsv_read] (`v.push(v.len())`, [v: &mut i32]): the reserved place is read, then activated.
- [rsv_share_write]: the reserved place is shared and read through the shared reference, then
  activated and written.
- [rsv_set_snd] (`v.push(v.len())` for a field of a box): the field [x.1] of a box of a pair
  ([Owned] mode), read while reserved and written through the activated borrow.
- [d2_box] (`let r = &*v; v.push(r.len())`, [v: Box<i32>]): the reservation while the place is
  shared ([ShrBlocked]); the activation after the shared borrow ends.
- [d2_uniq] (`let r = &*s; s.push(r.len())`, [s: &mut i32]): the same at the whole referent
  of a unique borrow.
- [rsv_struct] (`let r = &x.0; x.set({ x.1 = 3; r.len() })`): the whole struct reserved while
  its field is shared ([StructLty] with a shared-blocked field), a sibling written in the first
  phase, the struct folded and activated.
- [rsv_in_shared] (`let r = &*x; x.0.push(r.1)`): a field reserved inside a shared struct, by a
  shared reborrow of the field inside the shared-blocked leaf ([type_share_proj_instr]) cast to
  a raw pointer ([tctx_shr_to_rptr]); the struct unfolded and the field activated after the
  shared borrow ends.
- [rsv_shr_uniq] (`let r = &m; m.push(r.len())`, [m: &mut i32] in a box): the referent of a
  shared unique borrow reserved, by a shared reborrow through the shared-blocked leaf of [m]
  ([type_share_proj_instr]) cast to a raw pointer; [*m] unfolded and activated after the shared
  borrow ends.
- [rsv_slice] (`s.swap(0, s.len() - 1)`, [s: &mut [i32]]): the fat pointer to the unsized whole
  referent, its length read through a shared borrow in the first phase. *)

Section two_phase.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  Definition ret_sb : predl_trans' [uniq_borₛ i32ₛ; i32ₛ] (Π! [uniq_borₛ i32ₛ; i32ₛ]) :=
    λ post '-[s; b], post -[s; b].

  Definition rsv_read : expr := (
    Skip;;                                                       (* s as a place *)
    let: "r" := &ᵘ (pe_ptr ((PEVal "s") .*{i32ₛ})) in                                     (* two-phase &mut *s: reservation *)
    let: "b" := !ᶜ{MInt i32} (pe_addr ((PEVal "s") .*{i32ₛ})) in                              (* *s, in the first phase *)
    Newlft;;                                                     (* β *)
    let: "r'" := &ᵘ "r" in                                       (* activation *)
    Skip;;                                                       (* drop r' *)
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
    rewrite /rsv_read. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ i32t). }
      { solve_typing. } { reflexivity. }
      (* the reservation: the pointer to *s *)
      tylet (apply (type_reserve_place_instr _ _ _ vs (PUniq κ PHole) (OfTy i32t));
          [done|by intros []|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      (* *s, in the first phase *)
      tylet (apply (type_read_place_instr _ _ _ vs (PUniq κ PHole) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vb). pe_simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* the activation: the borrow at the reserved pointer *)
      tylet (apply (type_activate_place_instr _ _ _ vs vr (PUniq κ PHole) β i32t);
          [done|solve_typing|solve_typing|simpl; solve_typing]).
      iIntros (vr'). pe_simpl_subst.
      (* drop r' *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr' (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *s *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_vplace_uniq _ _ κ (PUniq κ PHole) i32t); [done|solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      ty_jump_ret with (apply resolve_tctx_nil).
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sb /=.
    intros Hpost. split; [done|].
    intros m1 Hm1 Hres [[s2 ζ2] [b []]] (Hs2 & Hζ2 & Hfin & Hb & _) d g idx. simpl in *. subst b.
    destruct s as [[[[[l x] ξ] d0] g0] idx0]. destruct m1 as [[[[[l1 x1] ξ1] e1] f1] j1].
    destruct s2 as [[[[[l2 x2] ξ2] e2] f2] j2]. simpl in *.
    rewrite /vplace_blk_fin /= in Hfin.
    injection Hs2 as -> -> -> -> ->. subst x1.
    have -> : x2 = x by rewrite Hfin; exact Hres. by apply Hpost.
  Qed.

  (* rsv_share_write: reservation, then a share of the reserved place in phase 1 *)
  Definition rsv_share_write : expr := (
    Skip;;                                                       (* s as a place *)
    let: "r" := &ᵘ (pe_ptr ((PEVal "s") .*{i32ₛ})) in                                     (* two-phase &mut *s: reservation *)
    Newlft;;                                                     (* α *)
    let: "q" := &ˢ (pe_ptr ((PEVal "s") .*{i32ₛ})) in                                        (* &*s *)
    let: "c" := Load Na1Ord (MInt i32) "q" in                    (* *q *)
    let: "e" := Load Na1Ord (MInt i32) "q" in                    (* *q *)
    Skip;;                                                       (* drop q *)
    Endlft;;                                                     (* end α *)
    Newlft;;                                                     (* β *)
    let: "r'" := &ᵘ "r" in                                       (* activation *)
    Skip;;                                                       (* r' as a place *)
    pe_addr ((PEVal "r'") .*{i32ₛ}) <-{MInt i32} "e";;                                      (* *r' = e *)
    Skip;;                                                       (* drop r' *)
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
    rewrite /rsv_share_write. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ i32t). }
      { solve_typing. } { reflexivity. }
      tylet (apply (type_reserve_place_instr _ _ _ vs (PUniq κ PHole) (OfTy i32t));
          [done|by intros []|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (α).
      tylet (apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) α (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|solve_typing|solve_typing]).
      iIntros (vq). pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr α i32t); [apply _|solve_typing|solve_typing]).
      iIntros (vc). pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr α i32t); [apply _|solve_typing|solve_typing]).
      iIntros (ve). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vq (&shr{α} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_shr_deep_ofty _ α (PUniq κ PHole) i32t); [solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      tylet (apply (type_activate_place_instr _ _ _ vs vr (PUniq κ PHole) β i32t);
          [done|solve_typing|solve_typing|simpl; solve_typing]).
      iIntros (vr'). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr' β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr' ve (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_frame_r. apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr' (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_vplace_uniq _ _ κ (PUniq κ PHole) i32t); [done|solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      ty_jump_ret with (apply resolve_tctx_nil).
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sb /=.
    intros Hpost _ [c [e [s1 [a []]]]] (Hc & He & Hs1 & Ha & _). simpl. subst.
    split; [done|]. intros m1 Hm1 _ fb _ d g idx Hres [[s2 ζ2] [c' []]] (Hs2 & Hζ2 & Hfin & Hc' & _) d0 g0 idx0.
    simpl in *. subst c'.
    destruct s as [[[[[l x] ξ] d1] g1] idx1]. destruct m1 as [[[[[l1 x1] ξ1] e1] f1] j1].
    destruct s2 as [[[[[l2 x2] ξ2] e2] f2] j2]. simpl in *.
    rewrite /vplace_blk_fin /= in Hfin.
    injection Hs2 as -> -> -> -> ->.
    have -> : x2 = x by rewrite Hfin; exact Hres. by apply Hpost.
  Qed.
  Local Definition Pl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].
  Local Notation Pₛ := (structₛ PL Pl).

  Definition rsv_set_snd : expr := (
    let: "r" := &ᵘ (pe_ptr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 1])) in             (* two-phase &mut x.1: reservation *)
    let: "a" := !ᶜ{MInt i32} (pe_addr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 1])) in   (* x.1, in the first phase *)
    Skip;;                                                       (* drop a *)
    Newlft;;                                                     (* β *)
    let: "r'" := &ᵘ "r" in                                       (* activation *)
    let: "five" := MLit (VInt 5) in
    Skip;;                                                       (* r' as a place *)
    pe_addr ((PEVal "r'") .*{i32ₛ}) <-{MInt i32} "five";;                                   (* *r' = 5 *)
    Skip;;                                                       (* resolve r' *)
    Endlft;;                                                     (* end β: unblock x.1 *)
    let: "v" := !ᶜ{MInt i32} (pe_addr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 1])) in   (* x.1 *)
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
    rewrite /rsv_set_snd. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ PL PHole +[i32t; i32t]). }
      (* the reservation: the pointer to x.1 *)
      tylet (eapply (type_reserve_place_instr _ _ _ vx (POwn _ (PField PL +[OfTy i32t] PHole +[]))
          (OfTy i32t)); [done|by intros []|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      tylet (apply (type_read_place_instr _ _ _ vx (POwn 8 (PField PL +[OfTy i32t] PHole +[]))
          (OfTy i32t) i32t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (va). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr va i32t). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft []). iIntros (β).
      (* the activation *)
      tylet (eapply (type_activate_place_instr _ _ _ vx vr (POwn _ (PField PL +[OfTy i32t] PHole +[]))
          β i32t); [done|solve_typing..]).
      iIntros (vr'). pe_simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr' β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr' v5 (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vr' (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ (PField PL +[OfTy i32t] PHole +[]) i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      tylet (apply (type_read_place_instr _ _ _ vx (POwn 8 (PField PL +[OfTy i32t] PHole +[])) (OfTy i32t) i32t
          static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vv). pe_simpl_subst.
      tyseq (apply (type_drop_oplace_instr _ _ _ vx 8 8 (StructLty PL +[OfTy i32t; OfTy i32t])
          (const (const True))); [done|done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [[lx [a [b []]]] []] mask π Hspec. unfold trans_upper, trans_tail, ret_z; simpl.
    intros _. split; [done|].
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb _ d g idx Hres [[[lx'' xs'] ζ'] []] (_ & _ & Hfin & _).
    simpl in Hc1, Hres, Hfin |- *. subst w1. intros _.
    rewrite Hfin /oplace_blk_fin /= (uniq_util.uniq_prvar_app_irrel b 5%Z ζi π) Hres. apply Hspec.
  Qed.
  Definition d2_box : expr := (
    Newlft;;                                                     (* β *)
    let: "r" := &ˢ (pe_ptr ((PEVal "x") .*{i32ₛ})) in                                        (* let r = &*x *)
    let: "t" := &ᵘ (pe_ptr ((PEVal "x") .*{i32ₛ})) in                                        (* two-phase &mut *x: reservation *)
    let: "n" := Load Na1Ord (MInt i32) "r" in                    (* *r *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β *)
    Newlft;;                                                     (* α *)
    let: "t'" := &ᵘ "t" in                                       (* activation *)
    Skip;;                                                       (* t' as a place *)
    pe_addr ((PEVal "t'") .*{i32ₛ}) <-{MInt i32} "n";;                                      (* *t' = n *)
    Skip;;                                                       (* drop t' *)
    Endlft;;                                                     (* end α: unblock *x *)
    let: "v" := !ᶜ{MInt i32} (pe_addr ((PEVal "x") .*{i32ₛ})) in                              (* *x *)
    (#☠;; delete [ #4; #4; "x"]);;                               (* drop x *)
    jump: "return" ["v"])%E.

  Lemma d2_box_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ own_ty 4 i32t]
        (subst "return" k (subst "x" vx d2_box))
        (λ post '-[x], λ mask π, post x.2 mask π).
  Proof.
    rewrite /d2_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply (type_newlft []). iIntros (β).
      tylet (apply (type_share_place_instr _ _ _ vx (POwn 4 PHole) β (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|solve_typing|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      (* the reservation, while *x is shared *)
      tylet (apply (type_reserve_place_instr _ _ _ vx (POwn 4 PHole) (ShrBlocked (OfTy i32t) β));
          [done|by intros []|solve_typing]).
      iIntros (vtable). pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr β i32t); [apply _|solve_typing|solve_typing]).
      iIntros (vn). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ PHole i32t). apply unblock_tctx_nil. }
      tyapply (type_newlft []). iIntros (α).
      (* the activation *)
      tylet (apply (type_activate_place_instr _ _ _ vx vtable (POwn 4 PHole) α i32t);
          [done|solve_typing..]).
      iIntros (vtable'). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vtable' α i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vtable' vn (PUniq α PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vtable' (&uniq{α} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      tylet (apply (type_read_place_instr _ _ _ vx (POwn 4 PHole) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vv). pe_simpl_subst.
      tyseq (apply (type_drop_oplace_instr _ _ _ vx 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [[lx a] []] mask π Hspec. unfold trans_upper, trans_tail, ret_z; simpl.
    intros _ [n [t [x' []]]] (-> & <- & -> & _). split; [done|].
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb _ d g idx Hres.
    simpl in Hc1, Hres |- *. subst w1.
    intros [[[lx'' xs'] ζ'] []] (_ & _ & Hfin & _) _. simpl in Hfin |- *.
    rewrite Hfin /oplace_blk_fin /= (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) _ n ζi π) Hres. apply Hspec.
  Qed.
  Definition rsv_struct : expr := (
    Newlft;;                                                     (* β *)
    let: "r" := &ˢ (pe_ptr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 0])) in             (* let r = &x.0 *)
    let: "t" := &ᵘ (pe_ptr ((PEVal "x") .*{Pₛ})) in                                        (* two-phase &mut *x: reservation *)
    let: "three" := MLit (VInt 3) in
    pe_addr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 1]) <-{MInt i32} "three";;        (* x.1 = 3, a sibling of r *)
    let: "n" := Load Na1Ord (MInt i32) "r" in                    (* *r *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β *)
    Newlft;;                                                     (* α *)
    let: "t'" := &ᵘ "t" in                                       (* activation *)
    Skip;;                                                       (* drop t' *)
    Endlft;;                                                     (* end α: unblock *x *)
    (#☠;; delete [ #8; #4; "x"]);;                               (* drop x *)
    jump: "return" ["n"])%E.

  Lemma rsv_struct_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ own_ty 8 Pt]
        (subst "return" k (subst "x" vx rsv_struct))
        (λ post '-[x], λ mask π, post (phd x.2) mask π).
  Proof.
    rewrite /rsv_struct. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ PL PHole +[i32t; i32t]). }
      tyapply (type_newlft []). iIntros (β).
      tylet (eapply (type_share_place_instr _ _ _ vx
          (POwn 8 (PField PL +[] PHole +[OfTy i32t])) β (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      (* the reservation of *x, while x.0 is shared *)
      tylet (apply (type_reserve_place_instr _ _ _ vx (POwn 8 PHole)
          (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t])); [done|by intros []|solve_typing]).
      iIntros (vtable). pe_simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v3). pe_simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx v3
          (POwn 8 (PField PL +[ShrBlocked (OfTy i32t) β] PHole +[])) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tylet (apply (type_load_shr_ty_copy_instr β i32t); [apply _|solve_typing|solve_typing]).
      iIntros (vn). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ (PField PL +[] PHole +[OfTy i32t]) i32t).
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] _ +[_]).
        apply (tctx_fold_oplace_struct _ _ _ _ PL PHole +[i32t; i32t]). }
      tyapply (type_newlft []). iIntros (α).
      (* the activation *)
      tylet (apply (type_activate_place_instr _ _ _ vx vtable (POwn 8 PHole) α Pt);
          [done|solve_typing..]).
      iIntros (vtable'). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vtable' (&uniq{α} Pt)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ PHole Pt); [solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vx 8 8 (OfTy Pt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [[lx [a [b []]]] []] mask π Hspec. unfold trans_upper, trans_tail, ret_z; simpl.
    intros _ fb _ _ [n [x' [t []]]] (-> & -> & <- & _). rewrite /trans_lower /=.
    split; [reflexivity|]. intros m1 Hm1 Hres [x'' [c []]] (_ & _ & _ & <- & _) _. exact Hspec.
  Qed.
  Definition d2_uniq : expr := (
    Skip;;                                                       (* s as a place *)
    Newlft;;                                                     (* β *)
    let: "r" := &ˢ (pe_ptr ((PEVal "s") .*{i32ₛ})) in                                        (* let r = &*s *)
    let: "t" := &ᵘ (pe_ptr ((PEVal "s") .*{i32ₛ})) in                                     (* two-phase &mut *s: reservation *)
    let: "n" := Load Na1Ord (MInt i32) "r" in                    (* *r *)
    let: "c" := Load Na1Ord (MInt i32) "r" in                    (* *r *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β *)
    Newlft;;                                                     (* α *)
    let: "t'" := &ᵘ "t" in                                       (* activation *)
    Skip;;                                                       (* t' as a place *)
    pe_addr ((PEVal "t'") .*{i32ₛ}) <-{MInt i32} "n";;                                      (* *t' = n *)
    Skip;;                                                       (* drop t' *)
    Endlft;;                                                     (* end α: unblock *s *)
    jump: "return" ["s"; "c"])%E.

  Lemma d2_uniq_type ϝ κ (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_sb]
        +[vs ◁ᵥ &uniq{κ} i32t]
        (subst "return" k (subst "s" vs d2_uniq))
        (λ post '-[s], λ mask π,
          let x := uniq_bor_current (𝔄:=i32ₛ) s in
          (∀ s': ~~ (uniq_borₛ i32ₛ),
            uniq_bor_current s' = x → uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'; x] mask π) : Prop).
  Proof.
    rewrite /d2_uniq. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ i32t). }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      tylet (apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) β (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|solve_typing|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      (* the reservation, while *s is shared *)
      tyapply type_let.
      { apply (type_reserve_place_instr _ _ _ vs (PUniq κ PHole) (ShrBlocked (OfTy i32t) β));
          [done|by intros []|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vtable). pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr β i32t); [apply _|solve_typing|solve_typing]).
      iIntros (vn). pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr β i32t); [apply _|solve_typing|solve_typing]).
      iIntros (vc). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_shr_deep_ofty _ β (PUniq κ PHole) i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      tyapply (type_newlft [ϝ]). iIntros (α).
      tylet (apply (type_activate_place_instr _ _ _ vs vtable (PUniq κ PHole) α i32t);
          [done|solve_typing|solve_typing|simpl; solve_typing]).
      iIntros (vtable'). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vtable' α i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vtable' vn (PUniq α PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_frame_r. apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vtable' (&uniq{α} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply (unblock_tctx_vplace_uniq _ _ κ (PUniq κ PHole) i32t); [done|solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      ty_jump_ret with (apply resolve_tctx_nil).
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sb /=.
    intros Hpost _ [c [n [a [s1 []]]]] (Hc & Hn & Ha & Hs1 & _). simpl. subst.
    split; [done|]. intros m1 Hm1 _ fb _ d g idx Hres [[s2 ζ2] [c' []]] (Hs2 & Hζ2 & Hfin & Hc' & _) d0 g0 idx0.
    simpl in *. subst c'.
    destruct s as [[[[[l x] ξ] d1] g1] idx1]. destruct m1 as [[[[[l1 x1] ξ1] e1] f1] j1].
    destruct s2 as [[[[[l2 x2] ξ2] e2] f2] j2]. simpl in *.
    rewrite /vplace_blk_fin /= in Hfin.
    injection Hs2 as -> -> -> -> ->.
    have -> : x2 = x by rewrite Hfin; exact Hres. by apply Hpost.
  Qed.
  Definition rsv_in_shared : expr := (
    Newlft;;                                                     (* β *)
    let: "r" := &ˢ (pe_ptr ((PEVal "x") .*{Pₛ})) in                                        (* let r = &*x *)
    let: "t" := Skip;; &ˢ (pe_ptr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 0])) in      (* two-phase &mut x.0: reservation *)
    let: "n" := Skip;; Skip;; Skip;; Skip;; Skip;; !ᶜ{MInt i32} (pe_addr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 1])) in  (* r.1 *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β *)
    Newlft;;                                                     (* α *)
    let: "t'" := &ᵘ "t" in                                       (* activation *)
    Skip;;                                                       (* t' as a place *)
    pe_addr ((PEVal "t'") .*{i32ₛ}) <-{MInt i32} "n";;                                      (* *t' = n *)
    Skip;;                                                       (* drop t' *)
    Endlft;;                                                     (* end α: unblock x.0 *)
    let: "v" := !ᶜ{MInt i32} (pe_addr ((PEVal "x") .*{Pₛ} .[struct_offset PL Pl 0])) in   (* x.0 *)
    ((#☠;; (#☠;; #☠));; delete [ #8; #4; "x"]);;                (* drop x *)
    jump: "return" ["v"])%E.

  Lemma rsv_in_shared_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ own_ty 8 Pt]
        (subst "return" k (subst "x" vx rsv_in_shared))
        (λ post '-[x], λ mask π, post (phd (ptl x.2)) mask π).
  Proof.
    rewrite /rsv_in_shared. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply (type_newlft []). iIntros (β).
      tylet (apply (type_share_place_instr _ _ _ vx (POwn 8 PHole) β (OfTy Pt) Pt);
          [done|apply lty_sleaf_ofty; solve_typing|solve_typing|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      (* the reservation of x.0 inside the shared leaf: a shared reborrow at β, as a raw
         pointer *)
      tyapply type_let.
      { eapply (typed_instr_tr_eq _ _ _ _ _ _ _
          (λ (post: predl (at_thin_ptrₛ i32ₛ :: oplaceₛ (structₛ PL Pl) :: replicate 0 (intₛ usize)))
             (xl: plist (~~) (oplaceₛ (structₛ PL Pl) :: replicate 0 (intₛ usize))),
             let '(x -:: zs) := xl in λ mask π,
             post ((x.1.1.1 +ₗ struct_goffset PL false Pl PMThin 0, phd x.1.2) -:: x -:: zs) mask π)).
        { eapply (type_share_proj_instr _ _ _ vx (POwn 8 PHole) β (ShrBlocked (OfTy Pt) β)
            (ShrBlocked (OfTy Pt) β) [PjField 0] Pt).
          { rewrite /Pt. solve_proj_ctx. } all: try done.
          { apply lty_sleaf_shrblk_ofty. solve_typing. } all: simpl; solve_typing. }
        intros post [x []] mask π H. split; [done|]. rewrite /pctx_vloc /=. exact H. }
      { solve_typing. } { reflexivity. }
      iIntros (vtable). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] _ +[_; _]). apply tctx_shr_to_rptr. }
      (* r.1 *)
      tyapply type_let.
      { eapply (type_read_proj_instr _ _ _ vx (POwn 8 PHole) (ShrBlocked (OfTy Pt) β) [PjField 1] Pt);
          [rewrite /Pt; solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|rewrite /lty_num_skips /=; lia]. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β} Pt)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ PHole Pt).
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] _ +[_]).
        apply (tctx_unfold_oplace_struct _ _ _ _ PL PHole +[i32t; i32t]). }
      tyapply (type_newlft []). iIntros (α).
      (* the activation *)
      tylet (eapply (type_activate_place_instr _ _ _ vx vtable (POwn _ (PField PL +[] PHole +[OfTy i32t]))
          α i32t); [done|solve_typing..]).
      iIntros (vtable'). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vtable' α i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vtable' vn (PUniq α PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vtable' (&uniq{α} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ (PField PL +[] PHole +[OfTy i32t]) i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      tylet (apply (type_read_place_instr _ _ _ vx (POwn 8 (PField PL +[] PHole +[OfTy i32t])) (OfTy i32t) i32t
          static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vv). pe_simpl_subst.
      tyseq (apply (type_drop_oplace_instr _ _ _ vx 8 8 (StructLty PL +[OfTy i32t; OfTy i32t])
          (const (const True))); [done|done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [[lx [a [b []]]] []] mask π Hspec. unfold trans_upper, trans_tail, ret_z; simpl.
    split; [done|]. intros x1 -> _ [n [x' [t []]]] (-> & -> & <- & _). rewrite /trans_lower /=.
    split; [by rewrite /pctx_vloc /=|].
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb _ d g idx Hres.
    simpl in Hc1, Hres |- *. subst w1.
    intros [[[lx'' xs'] ζ'] []] (_ & _ & Hfin & _) _. simpl in Hfin |- *.
    rewrite Hfin /oplace_blk_fin /= (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) _ n ζi π) Hres. apply Hspec.
  Qed.
  Definition ret_m : predl_trans' [boxₛ (uniq_borₛ i32ₛ)] (boxₛ (uniq_borₛ i32ₛ)) :=
    λ post '-[m], post m.

  Definition rsv_shr_uniq : expr := (
    Newlft;;                                                     (* β *)
    let: "r" := &ˢ (pe_ptr ((PEVal "m") .*{uniq_borₛ i32ₛ})) in                                        (* let r = &m *)
    let: "t" := Skip;; &ˢ (pe_ptr ((PEVal "m") .*{uniq_borₛ i32ₛ} .*{i32ₛ})) in              (* two-phase &mut *m: reservation *)
    let: "n" := Skip;; !ᶜ{MInt i32} (pe_addr ((PEVal "m") .*{uniq_borₛ i32ₛ} .*{i32ₛ})) in     (* **r *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β *)
    ReBor;;                                                      (* unfold *m *)
    Newlft;;                                                     (* α *)
    let: "t'" := &ᵘ "t" in                                       (* activation *)
    Skip;;                                                       (* t' as a place *)
    pe_addr ((PEVal "t'") .*{i32ₛ}) <-{MInt i32} "n";;                                      (* *t' = n *)
    Skip;;                                                       (* drop t' *)
    Endlft;;                                                     (* end α: unblock *m *)
    ReBor;;                                                      (* fold *m *)
    jump: "return" ["m"])%E.

  Lemma rsv_shr_uniq_type ϝ κ (k vm: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty PTR_SIZE (&uniq{κ} i32t)] } ret_m]
        +[vm ◁ᵥ own_ty PTR_SIZE (&uniq{κ} i32t)]
        (subst "return" k (subst "m" vm rsv_shr_uniq))
        (λ post '-[m], λ mask π, let x := uniq_bor_current (𝔄:=i32ₛ) m.2 in
          (∀ m', uniq_bor_current (𝔄:=i32ₛ) m'.2 = x → post m' mask π) : Prop).
  Proof.
    rewrite /rsv_shr_uniq. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      tylet (apply (type_share_place_instr _ _ _ vm (POwn PTR_SIZE PHole) β (OfTy (&uniq{κ} i32t)) (&uniq{κ} i32t));
          [done|apply lty_sleaf_ofty; solve_typing|solve_typing|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      (* the reservation of *m inside the shared leaf of m: a shared reborrow at β, as a raw
         pointer *)
      tyapply type_let.
      { eapply (typed_instr_tr_eq _ _ _ _ _ _ _
          (λ (post: predl (at_thin_ptrₛ i32ₛ :: oplaceₛ (uniq_borₛ i32ₛ) :: replicate 0 (intₛ usize)))
             (xl: plist (~~) (oplaceₛ (uniq_borₛ i32ₛ) :: replicate 0 (intₛ usize))),
             let '(x -:: zs) := xl in λ mask π,
             post ((pctx_vloc (PUniq κ (PHole (𝔅:=i32ₛ))) 4 (x.1.2: ~~ (uniq_borₛ i32ₛ)),
               uniq_bor_current (𝔄:=i32ₛ) x.1.2) -:: x -:: zs) mask π)).
        { eapply (type_share_proj_instr _ _ _ vm (POwn PTR_SIZE PHole) β (ShrBlocked (OfTy (&uniq{κ} i32t)) β)
            (ShrBlocked (OfTy (&uniq{κ} i32t)) β) [PjDeref] (&uniq{κ} i32t)).
          { solve_proj_ctx. } all: try done.
          { apply lty_sleaf_shrblk_ofty. solve_typing. } all: simpl; solve_typing. }
        intros post [x []] mask π H. split; [done|]. rewrite /pctx_vloc /=. exact H. }
      { solve_typing. } { reflexivity. }
      iIntros (vtable). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] _ +[_; _]). apply tctx_shr_to_rptr. }
      (* **r *)
      tyapply type_let.
      { eapply (type_read_proj_instr _ _ _ vm (POwn PTR_SIZE PHole) (ShrBlocked (OfTy (&uniq{κ} i32t)) β)
          [PjDeref] (&uniq{κ} i32t));
          [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|rewrite /lty_num_skips /=; lia]. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vr (&shr{β} (&uniq{κ} i32t))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ PHole (&uniq{κ} i32t)).
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vm PTR_SIZE PHole i32t κ). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* the activation at *m *)
      tylet (eapply (type_activate_place_instr _ _ _ vm vtable (POwn PTR_SIZE (PUniq κ PHole)) α i32t);
          [done|solve_typing..]).
      iIntros (vtable'). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vtable' α i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vtable' vn (PUniq α PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vtable' (&uniq{α} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply (unblock_tctx_vplace_uniq _ _ κ (POwn PTR_SIZE (PUniq κ PHole)) i32t); [done|solve_typing|].
        apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_fold_oplace_uniq_instr _ _ _ vm PTR_SIZE PHole i32t κ). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      ty_jump_ret.
    }
    intros post [m []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_m /=.
    intros Hpost. split; [done|]. intros x1 -> _ [b [a [w []]]] (Hb & Ha & Hw & _). simpl. subst.
    split; [by rewrite /pctx_vloc /=|].
    intros m1 Hm1 _ fb _ d g idx Hres [c []] (Hc1 & Hc2 & Hfin & _) d0 g0 idx0.
    destruct m as [lm [[[[[l x] ξ] d1] g1] idx1]]. destruct m1 as [[[[[l1 x1] ξ1] e1] f1] j1].
    destruct c as [[[lc bc] [[[[[l2 x2] ξ2] e2] f2] j2]] bm]. simpl in *.
    rewrite /vplace_blk_fin /= in Hfin.
    apply Hpost. simpl. rewrite Hfin. exact Hres.
  Qed.
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.

  Definition ret_sn : predl_trans' [uniq_borₛ Sₛ; intₛ usize] (Π! [uniq_borₛ Sₛ; intₛ usize]) :=
    λ post '-[s; n], post -[s; n].

  Definition rsv_slice : expr := (
    Skip;;                                                       (* s as a place *)
    let: "t" := &ᵘ (pe_ptr ((PEVal "s") .*{Sₛ})) in                                        (* two-phase &mut *s: reservation *)
    Newlft;;                                                     (* α *)
    let: "q" := &ˢ (pe_ptr ((PEVal "s") .*{Sₛ})) in                                        (* &*s *)
    let: "n" := UnOp MetaOp "q" in                                    (* (&*s).len() *)
    Skip;;                                                       (* drop q *)
    Endlft;;                                                     (* end α *)
    Newlft;;                                                     (* β *)
    let: "t'" := &ᵘ "t" in                                       (* activation *)
    Skip;;                                                       (* drop t' (the call) *)
    Endlft;;                                                     (* end β: unblock *s *)
    jump: "return" ["s"; "n"])%E.

  Lemma rsv_slice_type ϝ κ (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} St; vhd (vtl v) ◁ᵥ int_ty usize] } ret_sn]
        +[vs ◁ᵥ &uniq{κ} St]
        (subst "return" k (subst "s" vs rsv_slice))
        (λ post '-[s], λ mask π,
          let x := uniq_bor_current (𝔄:=Sₛ) s in
          (∀ s': ~~ (uniq_borₛ Sₛ),
            uniq_bor_current s' = x → uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'; Z.of_nat (length x)] mask π) : Prop).
  Proof.
    rewrite /rsv_slice. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ St). }
      { solve_typing. } { reflexivity. }
      (* the reservation: the fat pointer to *s *)
      tylet (apply (type_reserve_place_instr _ _ _ vs (PUniq κ PHole) (OfTy St));
          [done|by intros []|solve_typing]).
      iIntros (vtable). pe_simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (α).
      tylet (apply (type_share_place_instr _ _ _ vs (PUniq κ PHole) α (OfTy St) St);
          [done|apply lty_sleaf_ofty; solve_typing|solve_typing|solve_typing]).
      iIntros (vq). pe_simpl_subst.
      tylet (apply (type_slice_len_instr α i32t)).
      iIntros (vn). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vq (&shr{α} St)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_shr_deep_ofty _ α (PUniq κ PHole) St); [solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* the activation *)
      tylet (apply (type_activate_place_instr _ _ _ vs vtable (PUniq κ PHole) β St);
          [done|solve_typing|solve_typing|simpl; solve_typing]).
      iIntros (vtable'). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vtable' (&uniq{β} St)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_vplace_uniq _ _ κ (PUniq κ PHole) St); [done|solve_typing|].
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      ty_jump_ret with (apply resolve_tctx_nil).
    }
    intros post [s []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sn /=.
    intros Hpost _ [n [s1 [a []]]] (Hn & Hs1 & Ha & _). simpl. subst.
    split; [done|]. intros m1 Hm1 Hres [[s2 ζ2] [n' []]] (Hs2 & Hζ2 & Hfin & Hn' & _).
    simpl in *. subst n'.
    destruct s as [[[[[l x] ξ] d1] g1] idx1]. destruct m1 as [[[[[l1 x1] ξ1] e1] f1] j1].
    destruct s2 as [[[[[l2 x2] ξ2] e2] f2] j2]. simpl in *.
    rewrite /vplace_blk_fin /= in Hfin. rewrite !list_fmap_id in Hres.
    injection Hs2 as -> -> -> -> ->. subst x1. rewrite list_fmap_id in Hfin.
    intros d g idx. have -> : x2 = x. { rewrite Hfin. rewrite -{2}Hres. rewrite /uniq_prvar /uniq_cell_tyi /=. by rewrite list_fmap_id. } by apply Hpost.
  Qed.
End two_phase.
