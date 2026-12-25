From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool unit value_ctx own shr_bor uniq_bor
  uniq_util place_own place_puniq place_resolve place_read place_write place_share place_shr.
From lrust.typing Require Import tyapply place_fat elaborated_drop.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Joins of different struct trees, by a continuation typed at several signatures

An owned pair [a: (i32, i32)] ([struct_ty] at a C layout) is borrowed differently on the two
paths of an [if]; the paths join at a continuation [k] that is typed once per signature, so
the two place types of [a] need no common weakening. In [k], each signature resolves its
reference, ends the lifetime, unblocks the blocked leaf of [a] and folds [a] back, and jumps to
the return continuation with [a: OfTy].
- [mut_or_shr_fields]: [&mut a.0] (written) on one path, [&a.1] on the other: the signatures
  have the struct trees [Struct[UniqBlocked; OfTy]] and [Struct[OfTy; ShrBlocked]], unblocked
  at a field context ([unblock_tctx_oplace], [unblock_tctx_oplace_shr]).
- [mut_whole_or_shr_field]: [&mut a] (written through at [( *x).0]) on one path, [&a.0] on the
  other: a blocked leaf in one signature and a struct with a shared-blocked field in the other.
In both specs, the final value of [a] has [5] at field 0 on the borrowing path, and is
unchanged on the sharing path. *)

Section joins_struct.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition Sl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition SL := c_layout [MInt i32; MInt i32].
  Local Definition Sₛ := structₛ SL Sl.
  Local Definition St := struct_ty SL +[i32t; i32t].
  Local Notation K0 n := (POwn n (PField SL +[] (PHole (𝔅:=i32ₛ)) +[OfTy i32t])).
  Local Notation Ka n := (POwn n (PHole (𝔅:=Sₛ))).
  Local Notation K1 n := (POwn n (PField SL +[OfTy i32t] (PHole (𝔅:=i32ₛ)) +[])).

  Local Definition ret_a : predl_trans' [oplaceₛ Sₛ] (oplaceₛ Sₛ) := λ post '-[a], post a.

  Local Ltac ex_closed := rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val);
    try (apply is_closed_nil_weaken; first [apply pctx_vexpr_closed, is_closed_of_val
      |apply pctx_vptr_closed, is_closed_of_val]).

  (*
  ```
  let x; let y;
  if c { x = &mut a.0; *x = 5 } else { y = &a.1 }   // join at k, x or y live
  // k: the borrow ends
  ```
  *)
  Definition mut_or_shr_fields (n: nat) (vc va kn: val) : expr := (
    Newlft;;
    letcont: "k" ["r"] := Skip;; Endlft;; jump: kn [] in
    if: vc then
      let: "x" := &ᵘ (pe_ptr ((PEVal va) .*{Sₛ} .[struct_offset SL Sl 0])) in
      let: "v" := MLit (VInt 5) in
      Skip;; pe_addr ((PEVal "x") .*{i32ₛ}) <-{MInt i32} "v";; jump: "k" ["x"]
    else
      let: "y" := &ˢ (pe_ptr ((PEVal va) .*{Sₛ} .[struct_offset SL Sl 1])) in jump: "k" ["y"])%E.

  Lemma mut_or_shr_fields_type ϝ n (vc va kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[va ◁ₗown{n} OfTy St] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_a]
        +[vc ◁ᵥ bool_ty; va ◁ₗown{n} OfTy St] (mut_or_shr_fields n vc va kn)
        (λ post '-[c; a], λ mask π,
          ∀ a', (if c then a'.1.2 = (-[5%Z; phd (ptl (a.1.2: plist _ Sl))]: ~~ Sₛ) else a' = a) → post a' mask π)%type.
  Proof.
    intros I T'. rewrite /mut_or_shr_fields.
    tyapply (type_newlft []).
    iIntros (κ).
    iApply (type_cont_norec_multi [BNamed "r"]
      [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t;
            va ◁ₗown{n} StructLty SL +[UniqBlocked i32t κ; OfTy i32t]]) _;
       CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &shr{κ} i32t;
            va ◁ₗown{n} StructLty SL +[OfTy i32t; ShrBlocked (OfTy i32t) κ]]) _]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* x: resolved; κ ends, a.0 is unblocked; a is folded *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace _ _ _ (PField SL +[] PHole +[OfTy i32t]) i32t);
            [solve_typing|apply unblock_tctx_nil]. }
        tyapply typed_body_tctx_incl.
        { apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[i32t; i32t]). }
        ty_jump_ret.
      - (* y: dropped; κ ends, a.1 is unshared; a is folded *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&shr{κ} i32t)); apply resolve_just).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace_shr _ _ _ (PField SL +[OfTy i32t] PHole +[]) i32t).
          apply unblock_tctx_nil. }
        tyapply typed_body_tctx_incl.
        { apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[i32t; i32t]). }
        ty_jump_ret. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { (* a unfolded *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]).
        apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[i32t; i32t]). }
      iApply (type_if_val vc). { solve_typing. }
    - (* x = &mut a.0; *x = 5 *)
      tylet (apply (type_borrow_place_instr _ _ _ va (K0 n) κ i32t); [done|solve_typing..]).
      iIntros (vx). pe_simpl_subst.
      tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v5). pe_simpl_subst.
      tyseq (apply (type_uniq_to_vplace_instr _ _ _ vx κ i32t)).
      tyseq (eapply (type_write_place_instr _ _ _ vx v5 (PUniq κ PHole) (OfTy i32t) i32t);
        [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      jump_sig 0%nat.
    - (* y = &a.1 *)
      tylet (eapply (type_share_place_instr _ _ _ va (K1 n) κ (OfTy i32t) i32t);
        [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vy). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [c [a []]] mask π Hspec.
    destruct c; rewrite /trans_upper /trans_tail /ret_a /=;
      repeat (first [intros [? []]|intro]); apply Hspec; [|done].
    match goal with
    | Hw: _.1 = pctx_wset _ _ _ _, Hfin: _ = oplace_blk_fin _ _ _ ∧ _,
      Hres: (let (_, _) := uniq_bor_set_meta _ _ _ _ in _).2 = _ |- _ =>
      rewrite Hw; destruct Hfin as [-> _]; move: Hres end.
    rewrite /oplace_blk_fin /=.
    destruct p as [[[[l x0] ξi] d1] g1]. simpl.
    rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) _ 5%Z ξi π) /uniq_prvar=> ->.
    destruct a as [[[? ?] [? [? []]]] ?]. done.
  Qed.

  (*
  ```
  let x; let y;
  if c { x = &mut a; ( *x).0 = 5 } else { y = &a.0 }   // join at k, x or y live
  // k: the borrow ends
  ```
  *)
  Definition mut_whole_or_shr_field (n: nat) (vc va kn: val) : expr := (
    Newlft;;
    letcont: "k" ["r"] := Skip;; Endlft;; jump: kn [] in
    if: vc then
      let: "x" := &ᵘ (pe_ptr ((PEVal va) .*{Sₛ})) in
      let: "v" := MLit (VInt 5) in
      Skip;; (Skip;; Skip);; pe_addr ((PEVal "x") .*{Sₛ} .[struct_offset SL Sl 0]) <-{MInt i32} "v";;
      (Skip;; Skip);;
      jump: "k" ["x"]
    else
      let: "y" := &ˢ (pe_ptr ((PEVal va) .*{Sₛ} .[struct_offset SL Sl 0])) in jump: "k" ["y"])%E.

  Lemma mut_whole_or_shr_field_type ϝ n (vc va kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[va ◁ₗown{n} OfTy St] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_a]
        +[vc ◁ᵥ bool_ty; va ◁ₗown{n} OfTy St] (mut_whole_or_shr_field n vc va kn)
        (λ post '-[c; a], λ mask π,
          ∀ a', (if c then a'.1.2 = (-[5%Z; phd (ptl (a.1.2: plist _ Sl))]: ~~ Sₛ) else a' = a) →
            post a' mask π)%type.
  Proof.
    intros I T'. rewrite /mut_whole_or_shr_field.
    tyapply (type_newlft []).
    iIntros (κ).
    iApply (type_cont_norec_multi [BNamed "r"]
      [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} St; va ◁ₗown{n} UniqBlocked St κ]) _;
       CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &shr{κ} i32t;
            va ◁ₗown{n} StructLty SL +[ShrBlocked (OfTy i32t) κ; OfTy i32t]]) _]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* x: resolved; κ ends, a is unblocked *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ} St)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace _ _ _ PHole St); [solve_typing|apply unblock_tctx_nil]. }
        ty_jump_ret.
      - (* y: dropped; κ ends, a.0 is unshared; a is folded *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&shr{κ} i32t)); apply resolve_just).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace_shr _ _ _ (PField SL +[] PHole +[OfTy i32t]) i32t).
          apply unblock_tctx_nil. }
        tyapply typed_body_tctx_incl.
        { apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[i32t; i32t]). }
        ty_jump_ret. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { iApply (type_if_val vc). { solve_typing. }
    - (* x = &mut a; ( *x).0 = 5 *)
      tylet (apply (type_borrow_place_instr _ _ _ va (Ka n) κ St); [done|solve_typing..]).
      iIntros (vx). pe_simpl_subst.
      tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v5). pe_simpl_subst.
      tyseq (apply (type_uniq_to_vplace_instr _ _ _ vx κ St)).
      tyseq (apply (type_unfold_vplace_struct_instr _ _ _ vx SL (PUniq κ PHole) +[i32t; i32t]);
        simpl; solve_typing).
      tyseq (eapply (type_write_place_instr _ _ _ vx v5 (PUniq κ (PField SL +[] PHole +[OfTy i32t]))
          (OfTy i32t) i32t); [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]).
      tyseq (apply (type_fold_vplace_struct_instr _ _ _ vx SL (PUniq κ PHole) +[i32t; i32t]);
        simpl; solve_typing).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      jump_sig 0%nat.
    - (* y = &a.0, below a unfolded *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[i32t; i32t]). }
      tylet (eapply (type_share_place_instr _ _ _ va (K0 n) κ (OfTy i32t) i32t);
        [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vy). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [c [a []]] mask π Hspec.
    destruct c; rewrite /trans_upper /trans_tail /ret_a /=;
      repeat (first [intros [? []]|intro]); apply Hspec; [|done].
    match goal with
    | Hcur: uniq_bor_current _ = _, Hfin: _ = oplace_blk_fin _ _ _ ∧ _,
      Hres: (let (_, _) := uniq_bor_set_meta _ _ _ _ in _).2 = _ |- ?a'.1.2 = _ =>
      destruct Hfin as [Hfin _]; move: Hcur Hres Hfin; destruct a' as [[[la ba] [z0 [z1 []]]] bma];
      cbn [fst snd]
    end.
    rewrite /oplace_blk_fin /=.
    destruct p as [[[[l x0] ξi] d1] g1]. simpl=> <-.
    rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=Sₛ) x0 (5%Z -:: ptl x0) ξi π) /uniq_prvar=> -> [-> ->].
    by destruct x0 as [? [? []]].
  Qed.
End joins_struct.
