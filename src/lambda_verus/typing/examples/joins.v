From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool unit value_ctx own shr_bor uniq_bor
  uniq_util place_own place_puniq place_resolve place_read place_write place_share place_shr.
From lrust.typing Require Import tyapply place_fat elaborated_drop.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Joins by continuations typed at several signatures ([type_cont_norec_multi])

Two paths that reach a continuation [k] in different states join without a common weakening
of the states: [k] is typed at one signature per incoming state ([csigs_cctx]), its body is
typed once per signature, and each jump picks its signature.
- [mut_or_shr_type]: [if c { x = &mut a; *x = 5 } else { y = &a }]: [a] is unique-blocked on
  one path and shared-blocked on the other; after the join the lifetime ends, by
  [unblock_tctx_oplace] in the first signature and by [unblock_tctx_oplace_shr] in the second.
  The spec is path-sensitive: [a] is [5] after the first path and unchanged after the second. *)

Section joins.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Notation Ka n := (PLocal n (PHole (𝔅:=i32ₛ))).

  Local Definition ret_a : predl_trans' [oplaceₛ i32ₛ] (oplaceₛ i32ₛ) := λ post '-[a], post a.

  Local Ltac ex_closed := first [solve_closed_pe | rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val);
    try (apply is_closed_nil_weaken; first [apply pctx_vexpr_closed, is_closed_of_val
      |apply pctx_vptr_closed, is_closed_of_val])].

  (*
  ```
  let x; let y;
  if c { x = &mut a; *x = 5 } else { y = &a }   // join at k, x or y live
  // k: the borrow ends
  ```
  *)
  Definition mut_or_shr (n: nat) (vc va kn: val) : expr := (
    Newlft;;
    letcont: "k" ["r"] := Skip;; Endlft;; jump: kn [] in
    if: vc then
      let: "x" := &ᵘ (pe_ptr (PEAt va)) in
      let: "v" := MLit (VInt 5) in
      Skip;; pe_addr ((PEVal "x") .*{i32ₛ}) <-{MInt i32} "v";; jump: "k" ["x"]
    else
      let: "y" := &ˢ (pe_ptr (PEAt va)) in jump: "k" ["y"])%E.

  Lemma mut_or_shr_type ϝ n (vc va kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[va ◁ₗown{n} OfTy i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_a]
        +[vc ◁ᵥ bool_ty; va ◁ₗown{n} OfTy i32t] (mut_or_shr n vc va kn)
        (λ post '-[c; a], λ mask π,
          ∀ a', (if c then a'.1.2 = 5%Z else a' = a) → post a' mask π)%type.
  Proof.
    intros I T'. rewrite /mut_or_shr.
    tyapply (type_newlft []).
    iIntros (κ).
    iApply (type_cont_norec_multi [BNamed "r"]
      [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; va ◁ₗown{n} UniqBlocked i32t κ]) _;
       CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &shr{κ} i32t; va ◁ₗown{n} ShrBlocked (OfTy i32t) κ]) _]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* x: resolved; κ ends, a is unblocked *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        ty_jump_ret.
      - (* y: dropped; κ ends, a is unshared *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&shr{κ} i32t)); apply resolve_just).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace_shr _ _ _ PHole i32t). apply unblock_tctx_nil. }
        ty_jump_ret. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { iApply (type_if_val vc). { solve_typing. }
    - (* x = &mut a; *x = 5 *)
      tylet (apply (type_borrow_place_instr _ _ _ va (Ka n) κ i32t); [done|solve_typing..]).
      iIntros (vx). pe_simpl_subst.
      tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v5). pe_simpl_subst.
      tyseq (apply (type_uniq_to_vplace_instr _ _ _ vx κ i32t)).
      tyseq (eapply (type_write_place_instr _ _ _ vx v5 (PUniq κ PHole) (OfTy i32t) i32t);
        [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      jump_sig 0%nat.
    - (* y = &a *)
      tylet (eapply (type_share_place_instr _ _ _ va (Ka n) κ (OfTy i32t) i32t);
        [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vy). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [c [a []]] mask π Hspec.
    destruct c; rewrite /trans_upper /trans_tail /ret_a /=;
      repeat (first [intros [? []]|intro]); apply Hspec; [|done].
    match goal with
    | Hfin: _.1.2 = oplace_blk_fin _ _ _ ∧ _, Hres: (let (_, _) := uniq_bor_set_meta _ _ _ _ in _).2 = _ |- _ =>
      destruct Hfin as [-> _]; move: Hres end.
    destruct p as [[[[l x0] ξi] d1] g1]. rewrite /oplace_blk_fin /=.
    by rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) a.1.2 5%Z ξi π).
  Qed.
End joins.
