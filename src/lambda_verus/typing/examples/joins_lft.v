From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool unit value_ctx own shr_bor uniq_bor
  uniq_util place_own place_puniq place_resolve place_read place_write place_share place_shr
  minirust_ops.
From lrust.typing Require Import tyapply place_fat elaborated_drop.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Joins and lifetimes: continuations typed at several signatures

Joins whose incoming states differ in their borrows, typed with [type_cont_norec_multi]: the
continuation [k] has one signature per incoming state, its body is typed once per signature,
and each jump picks its signature ([jump_sig i]). The lifetimes are created ([Newlft]) before
the [letcont], so that the signatures can mention them; in a signature where a lifetime blocks
nothing, [Endlft] ends it with [unblock_tctx_just] (or [unblock_tctx_cons_just] for the
elements it does not block).
- [mut_or_none_type]: [if c { x = &mut a; *x = 5 }] without [else]: [a] is unique-blocked
  on one path and free on the other; the second signature carries a dummy unit argument for
  the shared arity of [k].
- [mut_a_or_b_type]: [let r = if c { &mut a } else { &mut b }; *r += 1]: [r] points to [a] in
  the first signature and to [b] in the second; [*r += 1] is typed in both.
- [mut_two_lfts_type]: the same place borrowed at [κ1] on one path and at [κ2] on the other;
  the body ends both lifetimes, each signature unblocking [a] at its own lifetime.
- [non_lifo_type]: lifetimes ended in non-LIFO order on one path: [κa], created first, ends
  first, after [typed_body_llctx_permut] brings it to the head of [L].
- [non_lifo_if_type]: the two paths of an [if] end [κa] and [κb] in different orders and join
  afterwards at one signature.
The specs are path-sensitive (the final values of the places depend on the path). *)

Section joins_lft.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Notation Ka n := (PLocal n (PHole (𝔅:=i32ₛ))).

  Local Definition ret_a : predl_trans' [oplaceₛ i32ₛ] (oplaceₛ i32ₛ) := λ post '-[a], post a.

  Local Ltac ex_closed := first [solve_closed_pe |
    rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val)].

  (** The final value of a place unblocked after a write [z] through a resolved borrow is [z]:
      the goal [(π (uniq_prvar x0 ξi)).1 = z] follows from the resolution of the borrow
      (its prophecy of the current value). *)
  Local Ltac fin_prvar :=
    match goal with p: (thin_ptr * Z * positive * nat * nat)%type |- _ =>
      let x0 := fresh "x0" in let ξi := fresh "ξi" in destruct p as [[[[? x0] ξi] ?] ?] end;
    rewrite /oplace_blk_fin; simpl in *;
    match goal with Hres: (?π (PrVar (_ ↾ to_inh_syn_type (uniq_cell_dflt ?v)) ?ξ)).1 = _ |- _ =>
      rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) _ v ξ π);
      etrans; [exact Hres|]; congruence end.

  (** [x = &mut a] at [κ] (into [vx]), then [*x = z]: the borrow, the literal, [x] as a place,
      the write, [x] back to a value. *)
  Local Ltac borrow_write va n κ :=
    tylet (apply (type_borrow_place_instr _ _ _ va (Ka n) κ i32t); [done|solve_typing..]);
    let vx := fresh "vx" in let vz := fresh "vz" in
    iIntros (vx); pe_simpl_subst;
    tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute);
    iIntros (vz); pe_simpl_subst;
    tyseq (apply (type_uniq_to_vplace_instr _ _ _ vx κ i32t));
    tyseq (eapply (type_write_place_instr _ _ _ vx vz (PUniq κ PHole) (OfTy i32t) i32t);
      [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]);
    tyapply typed_body_tctx_incl;
    [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_to_uniq|].

  (*
  ```
  let x;
  if c { x = &mut a; *x = 5 }   // join at k, x live on the first path only
  // k: the borrow ends
  ```
  *)
  Definition mut_or_none (n: nat) (vc va kn: val) : expr := (
    Newlft;;
    letcont: "k" ["r"] := Skip;; Endlft;; jump: kn [] in
    if: vc then
      let: "x" := &ᵘ (pe_ptr (PEAt va)) in
      let: "v" := MLit (VInt 5) in
      Skip;; pe_addr ((PEVal "x") .*{i32ₛ}) <-{MInt i32} "v";; jump: "k" ["x"]
    else
      let: "u" := MkTuple [] in jump: "k" ["u"])%E.

  Lemma mut_or_none_type ϝ n (vc va kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[va ◁ₗown{n} OfTy i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_a]
        +[vc ◁ᵥ bool_ty; va ◁ₗown{n} OfTy i32t] (mut_or_none n vc va kn)
        (λ post '-[c; a], λ mask π,
          ∀ a', (if c then a'.1.2 = 5%Z else a' = a) → post a' mask π)%type.
  Proof.
    intros I T'. rewrite /mut_or_none.
    tyapply (type_newlft []).
    iIntros (κ).
    iApply (type_cont_norec_multi [BNamed "r"]
      [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; va ◁ₗown{n} UniqBlocked i32t κ]) _;
       CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ (); va ◁ₗown{n} OfTy i32t]) _]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* x: resolved; κ ends, a is unblocked *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        ty_jump_ret.
      - (* the dummy argument: resolved; κ ends, blocking nothing *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr ()); apply resolve_just).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply unblock_tctx_just. }
        ty_jump_ret. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { iApply (type_if_val vc). { solve_typing. }
    - (* x = &mut a; *x = 5 *)
      borrow_write va n κ. jump_sig 0%nat.
    - (* no borrow *)
      tylet (apply type_val_unit_instr).
      iIntros (vu). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [c [a []]] mask π Hspec.
    destruct c; rewrite /trans_upper /trans_tail /ret_a /=;
      repeat (first [intros [? []]|intro]); apply Hspec.
    - match goal with Hfin: _.1.2 = oplace_blk_fin _ _ _ ∧ _ |- _ => destruct Hfin as [-> _] end.
      fin_prvar.
    - by match goal with H: -[_] = -[_] |- _ => injection H end.
  Qed.

  Local Definition ret_ab : predl_trans' [oplaceₛ i32ₛ; oplaceₛ i32ₛ] (oplaceₛ i32ₛ * oplaceₛ i32ₛ) :=
    λ post '-[a; b], post (a, b).

  (** [*r += 1] through [r: &uniq{κ} i32]: [r] as a place, read, wrapping add, write, [r]
      back to a value; then [r] is resolved. *)
  Local Ltac incr_resolve vr κ :=
    tyseq (apply (type_uniq_to_vplace_instr _ _ _ vr κ i32t));
    tylet (apply (type_read_place_instr _ _ _ vr (PUniq κ PHole) (OfTy i32t) i32t static);
      [by constructor|apply _|solve_typing|solve_typing]);
    let vx := fresh "vx" in let v1 := fresh "v1" in let vy := fresh "vy" in
    iIntros (vx); pe_simpl_subst;
    tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute);
    iIntros (v1); pe_simpl_subst;
    tylet (apply (type_add_instr i32 vx v1));
    iIntros (vy); pe_simpl_subst;
    tyseq (eapply (type_write_place_instr _ _ _ vr vy (PUniq κ PHole) (OfTy i32t) i32t);
      [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]);
    tyapply typed_body_tctx_incl;
    [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_to_uniq|];
    tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
      solve_typing).

  (*
  ```
  let r = if c { &mut a } else { &mut b };   // join at k, r points to a or to b
  // k:
  *r += 1;
  // the borrow ends, a and b are back
  ```
  *)
  Definition mut_a_or_b (n m: nat) (vc va vb kn: val) : expr := (
    Newlft;;
    letcont: "k" ["r"] :=
      Skip;;
      let: "x" := !ᶜ{MInt i32} (pe_addr ((PEVal "r") .*{i32ₛ})) in
      let: "one" := MLit (VInt 1) in
      let: "y" := BinOp (IntOp IAdd i32) "x" "one" in
      pe_addr ((PEVal "r") .*{i32ₛ}) <-{MInt i32} "y";;
      Skip;;
      Endlft;; jump: kn [] in
    if: vc then
      let: "r" := &ᵘ (pe_ptr (PEAt va)) in jump: "k" ["r"]
    else
      let: "r" := &ᵘ (pe_ptr (PEAt vb)) in jump: "k" ["r"])%E.

  Lemma mut_a_or_b_type ϝ n m (vc va vb kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[va ◁ₗown{n} OfTy i32t; vb ◁ₗown{m} OfTy i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_ab]
        +[vc ◁ᵥ bool_ty; va ◁ₗown{n} OfTy i32t; vb ◁ₗown{m} OfTy i32t] (mut_a_or_b n m vc va vb kn)
        (λ post '-[c; a; b], λ mask π,
          ∀ a' b', (if c then a'.1.2 = int_wrap i32 (a.1.2 + 1) ∧ b' = b
                    else a' = a ∧ b'.1.2 = int_wrap i32 (b.1.2 + 1)) →
            post (a', b') mask π)%type.
  Proof.
    intros I T'. rewrite /mut_a_or_b.
    tyapply (type_newlft []).
    iIntros (κ).
    iApply (type_cont_norec_multi [BNamed "r"]
      [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; va ◁ₗown{n} UniqBlocked i32t κ;
                           vb ◁ₗown{m} OfTy i32t]) _;
       CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; va ◁ₗown{n} OfTy i32t;
                           vb ◁ₗown{m} UniqBlocked i32t κ]) _]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* r points to a *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        incr_resolve vr κ.
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_just]. }
        ty_jump_ret.
      - (* r points to b *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        incr_resolve vr κ.
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        ty_jump_ret. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { iApply (type_if_val vc). { solve_typing. }
    - tylet (apply (type_borrow_place_instr _ _ _ va (Ka n) κ i32t); [done|solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat.
    - tylet (apply (type_borrow_place_instr _ _ _ vb (Ka m) κ i32t); [done|solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [c [a [b []]]] mask π Hspec.
    destruct c; rewrite /trans_upper /trans_tail /ret_ab /=;
      repeat (first [intros [? []]|intro]); apply Hspec.
    - match goal with Hfin: _.1.2 = oplace_blk_fin _ _ _ ∧ _ -:: _ = _ |- _ =>
        destruct Hfin as [-> Hb]; injection Hb as -> end.
      split; [|done].
      match goal with Hres: (let (_, _) := uniq_bor_set_meta _ _ _ _ in _).2 = _ |- _ => move: Hres end.
      destruct p as [[[[l x0] ξi] d1] g1]. rewrite /oplace_blk_fin /=.
      match goal with Hc: uniq_bor_current _ = _ .1.2 |- _ => rewrite -Hc /= end.
      by rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) x0 (int_wrap i32 (x0 + 1)) ξi π).
    - match goal with Ha: a = _ |- _ => rewrite -Ha end.
      match goal with Hfin: _ ∧ _.1.2 = oplace_blk_fin _ _ _ ∧ _ |- _ =>
        destruct Hfin as [_ [-> _]] end.
      split; [done|].
      match goal with Hres: (let (_, _) := uniq_bor_set_meta _ _ _ _ in _).2 = _ |- _ => move: Hres end.
      destruct p as [[[[l x0] ξi] d1] g1]. rewrite /oplace_blk_fin /=.
      match goal with Hc: uniq_bor_current _ = _ .1.2 |- _ => rewrite -Hc /= end.
      by rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) x0 (int_wrap i32 (x0 + 1)) ξi π).
  Qed.

  (*
  ```
  let x;                            // two regions 'k1, 'k2
  if c { x = &'k1 mut a; *x = 5 } else { x = &'k2 mut a; *x = 7 }   // join at k
  // k: both regions end
  ```
  *)
  Definition mut_two_lfts (n: nat) (vc va kn: val) : expr := (
    Newlft;; Newlft;;
    letcont: "k" ["x"] := Skip;; Endlft;; Endlft;; jump: kn [] in
    if: vc then
      let: "x" := &ᵘ (pe_ptr (PEAt va)) in
      let: "v" := MLit (VInt 5) in
      Skip;; pe_addr ((PEVal "x") .*{i32ₛ}) <-{MInt i32} "v";; jump: "k" ["x"]
    else
      let: "x" := &ᵘ (pe_ptr (PEAt va)) in
      let: "v" := MLit (VInt 7) in
      Skip;; pe_addr ((PEVal "x") .*{i32ₛ}) <-{MInt i32} "v";; jump: "k" ["x"])%E.

  Lemma mut_two_lfts_type ϝ n (vc va kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[va ◁ₗown{n} OfTy i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_a]
        +[vc ◁ᵥ bool_ty; va ◁ₗown{n} OfTy i32t] (mut_two_lfts n vc va kn)
        (λ post '-[c; a], λ mask π,
          ∀ a', a'.1.2 = (if c then 5 else 7)%Z → post a' mask π)%type.
  Proof.
    intros I T'. rewrite /mut_two_lfts.
    tyapply (type_newlft []).
    iIntros (κ1).
    tyapply (type_newlft []).
    iIntros (κ2).
    iApply (type_cont_norec_multi [BNamed "x"]
      [CSig [κ2 ⊑ₗ []; κ1 ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ1} i32t; va ◁ₗown{n} UniqBlocked i32t κ1]) _;
       CSig [κ2 ⊑ₗ []; κ1 ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ2} i32t; va ◁ₗown{n} UniqBlocked i32t κ2]) _]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* x at κ1: κ2 ends blocking nothing, κ1 ends and unblocks a *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ1} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ2). { solve_typing. } { apply unblock_tctx_just. }
        tyapply (type_endlft _ _ _ _ κ1). { solve_typing. }
        { apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        ty_jump_ret.
      - (* x at κ2: κ2 ends and unblocks a, κ1 ends blocking nothing *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ2} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ2). { solve_typing. }
        { apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        tyapply (type_endlft _ _ _ _ κ1). { solve_typing. } { apply unblock_tctx_just. }
        ty_jump_ret. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { iApply (type_if_val vc). { solve_typing. }
    - borrow_write va n κ1. jump_sig 0%nat.
    - borrow_write va n κ2. jump_sig 1%nat. }
    intros post [c [a []]] mask π Hspec.
    destruct c; rewrite /trans_upper /trans_tail /ret_a /=;
      repeat (first [intros [? []]|intro]); apply Hspec;
      repeat match goal with H: -[_] = -[_] |- _ => injection H as -> end;
      match goal with Hfin: _.1.2 = oplace_blk_fin _ _ _ ∧ _ |- _ => destruct Hfin as [-> _] end;
      fin_prvar.
  Qed.

  (** [x += 1] on the owned place [x] (of [n] bytes): read, wrapping add, write. *)
  Local Ltac incr_own vx n :=
    tylet (apply (type_read_place_instr _ _ _ vx (Ka n) (OfTy i32t) i32t static);
      [by constructor|apply _|solve_typing|solve_typing]);
    let vtable := fresh "vtable" in let v1 := fresh "v1" in let vu := fresh "vu" in
    iIntros (vtable); pe_simpl_subst;
    tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute);
    iIntros (v1); pe_simpl_subst;
    tylet (apply (type_add_instr i32 vtable v1));
    iIntros (vu); pe_simpl_subst;
    tyseq (eapply (type_write_place_instr _ _ _ vx vu (Ka n) (OfTy i32t) i32t);
      [by apply pctx_wty_same|apply resolve_just|solve_typing]).

  (** The final values of places unblocked after their borrows were resolved: each equation
      [v.1.2 = (π (uniq_prvar _ ξ)).1] of an unblocking becomes [v.1.2 = z], with [z] the
      value the resolution of the borrow of prophecy [ξ] fixed. *)
  Local Ltac uniq_fins :=
    repeat match goal with H: _ ∧ _ |- _ => destruct H end;
    repeat match goal with
    | Hf: ?v.1.2 = (?π (uniq_prvar _ ?ξ)).1 |- _ =>
      match goal with Hr: (π (PrVar (_ ↾ to_inh_syn_type (uniq_cell_dflt ?z)) ξ)).1 = _ |- _ =>
        let Hv := fresh "Hv" in
        assert (Hv: v.1.2 = z)
          by (rewrite Hf (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) _ z ξ π); exact Hr);
        clear Hf end
    end.

  (*
  ```
  let a = &mut x;    // 'ka
  let b = &mut y;    // 'kb
  *a += 1;
  x += 1;            // 'ka ends here, before 'kb
  *b += 1;
  y += 1;
  ```
  *)
  Definition non_lifo (n m: nat) (vx vy kn: val) : expr := (
    Newlft;; Newlft;;
    let: "a" := &ᵘ (pe_ptr (PEAt vx)) in
    let: "b" := &ᵘ (pe_ptr (PEAt vy)) in
    Skip;;
    let: "t" := !ᶜ{MInt i32} (pe_addr ((PEVal "a") .*{i32ₛ})) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr ((PEVal "a") .*{i32ₛ}) <-{MInt i32} "u";;
    Skip;;
    Endlft;;
    let: "t" := !ᶜ{MInt i32} (pe_addr (PEAt vx)) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr (PEAt vx) <-{MInt i32} "u";;
    Skip;;
    let: "t" := !ᶜ{MInt i32} (pe_addr ((PEVal "b") .*{i32ₛ})) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr ((PEVal "b") .*{i32ₛ}) <-{MInt i32} "u";;
    Skip;;
    Endlft;;
    let: "t" := !ᶜ{MInt i32} (pe_addr (PEAt vy)) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr (PEAt vy) <-{MInt i32} "u";;
    jump: kn [])%E.

  Lemma non_lifo_type ϝ n m (vx vy kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} OfTy i32t; vy ◁ₗown{m} OfTy i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_ab]
        +[vx ◁ₗown{n} OfTy i32t; vy ◁ₗown{m} OfTy i32t] (non_lifo n m vx vy kn)
        (λ post '-[x; y], λ mask π,
          ∀ x' y', x'.1.2 = int_wrap i32 (int_wrap i32 (x.1.2 + 1) + 1) →
            y'.1.2 = int_wrap i32 (int_wrap i32 (y.1.2 + 1) + 1) → post (x', y') mask π)%type.
  Proof.
    intros I T'. rewrite /non_lifo.
    tyapply (type_newlft []). iIntros (κa).
    tyapply (type_newlft []). iIntros (κb).
    tyapply typed_body_impl; last first.
    { tylet (apply (type_borrow_place_instr _ _ _ vx (Ka n) κa i32t); [done|solve_typing..]).
      iIntros (va). pe_simpl_subst.
      tylet (apply (type_borrow_place_instr _ _ _ vy (Ka m) κb i32t); [done|solve_typing..]).
      iIntros (vb). pe_simpl_subst.
      incr_resolve va κa.
      iApply (typed_body_llctx_permut _ _ [κa ⊑ₗ []; κb ⊑ₗ []; ϝ ⊑ₗ []]).
      { apply Permutation_swap. }
      tyapply (type_endlft _ _ _ _ κa). { solve_typing. }
      { do 2 apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
      incr_own vx n.
      incr_resolve vb κb.
      tyapply (type_endlft _ _ _ _ κb). { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
      incr_own vy m.
      ty_jump_ret. }
    intros post [x [y []]] mask π Hspec.
    rewrite /trans_upper /trans_tail /ret_ab /=.
    repeat (first [intros [? []]|intro
      |match goal with l: *[_] |- _ => destruct l as [? []]; simpl end]); apply Hspec.
    all: destruct p as [[[[la xa] ξa] da] ga], p0 as [[[[lb xb] ξb] db] gb].
    all: subst; unfold oplace_blk_fin in *; simpl in *.
    all: uniq_fins; congruence.
  Qed.

  (*
  ```
  let a = &mut x;    // 'ka
  let b = &mut y;    // 'kb
  if c { *a += 1; x += 1; *b += 1 }   // 'ka ends before 'kb
  else { *b += 1; y += 1; *a += 1 }   // 'kb ends before 'ka
  // join at k, both lifetimes ended
  ```
  *)
  Definition non_lifo_if (n m: nat) (vc vx vy kn: val) : expr := (
    Newlft;; Newlft;;
    let: "a" := &ᵘ (pe_ptr (PEAt vx)) in
    let: "b" := &ᵘ (pe_ptr (PEAt vy)) in
    letcont: "k" [] := jump: kn [] in
    if: vc then
      Skip;; let: "t" := !ᶜ{MInt i32} (pe_addr ((PEVal "a") .*{i32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr ((PEVal "a") .*{i32ₛ}) <-{MInt i32} "u";; Skip;; Endlft;;
      let: "t" := !ᶜ{MInt i32} (pe_addr (PEAt vx)) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr (PEAt vx) <-{MInt i32} "u";;
      Skip;; let: "t" := !ᶜ{MInt i32} (pe_addr ((PEVal "b") .*{i32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr ((PEVal "b") .*{i32ₛ}) <-{MInt i32} "u";; Skip;; Endlft;;
      jump: "k" []
    else
      Skip;; let: "t" := !ᶜ{MInt i32} (pe_addr ((PEVal "b") .*{i32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr ((PEVal "b") .*{i32ₛ}) <-{MInt i32} "u";; Skip;; Endlft;;
      let: "t" := !ᶜ{MInt i32} (pe_addr (PEAt vy)) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr (PEAt vy) <-{MInt i32} "u";;
      Skip;; let: "t" := !ᶜ{MInt i32} (pe_addr ((PEVal "a") .*{i32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd i32) "t" "one" in pe_addr ((PEVal "a") .*{i32ₛ}) <-{MInt i32} "u";; Skip;; Endlft;;
      jump: "k" [])%E.

  Lemma non_lifo_if_type ϝ n m (vc vx vy kn: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} OfTy i32t; vy ◁ₗown{m} OfTy i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_ab]
        +[vc ◁ᵥ bool_ty; vx ◁ₗown{n} OfTy i32t; vy ◁ₗown{m} OfTy i32t]
        (non_lifo_if n m vc vx vy kn)
        (λ post '-[c; x; y], λ mask π,
          ∀ x' y', (if c then x'.1.2 = int_wrap i32 (int_wrap i32 (x.1.2 + 1) + 1) ∧
                              y'.1.2 = int_wrap i32 (y.1.2 + 1)
                    else x'.1.2 = int_wrap i32 (x.1.2 + 1) ∧
                         y'.1.2 = int_wrap i32 (int_wrap i32 (y.1.2 + 1) + 1)) →
            post (x', y') mask π)%type.
  Proof.
    intros I T'. rewrite /non_lifo_if.
    tyapply (type_newlft []). iIntros (κa).
    tyapply (type_newlft []). iIntros (κb).
    tyapply typed_body_impl; last first.
    { tylet (apply (type_borrow_place_instr _ _ _ vx (Ka n) κa i32t); [done|solve_typing..]).
      iIntros (va). pe_simpl_subst.
      tylet (apply (type_borrow_place_instr _ _ _ vy (Ka m) κb i32t); [done|solve_typing..]).
      iIntros (vb). pe_simpl_subst.
      iApply (type_cont_norec_multi []
        [CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[vx ◁ₗown{n} OfTy i32t; vy ◁ₗown{m} OfTy i32t]) _]).
      2: { rewrite big_andL_singleton. cbn [cs_L cs_I cs_T cs_tr].
        iIntros (k v). inv_vec v. pe_simpl_subst. ty_jump_ret. }
      iIntros (k). pe_simpl_subst.
      iApply (type_if_val vc). { solve_typing. }
      - (* 'ka first: brought to the head of L *)
        incr_resolve va κa.
        iApply (typed_body_llctx_permut _ _ [κa ⊑ₗ []; κb ⊑ₗ []; ϝ ⊑ₗ []]).
        { apply Permutation_swap. }
        tyapply (type_endlft _ _ _ _ κa). { solve_typing. }
        { do 2 apply unblock_tctx_cons_just.
          apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        incr_own vx n.
        incr_resolve vb κb.
        tyapply (type_endlft _ _ _ _ κb). { solve_typing. }
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        jump_sig 0%nat.
      - (* 'kb first: the head of L *)
        incr_resolve vb κb.
        tyapply (type_endlft _ _ _ _ κb). { solve_typing. }
{ apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_just]. }
        incr_own vy m.
        incr_resolve va κa.
        tyapply (type_endlft _ _ _ _ κa). { solve_typing. }
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_oplace _ _ _ PHole i32t); [solve_typing|apply unblock_tctx_nil]. }
        jump_sig 0%nat. }
    intros post [c [x [y []]]] mask π Hspec.
    destruct c; rewrite /trans_upper /trans_tail /ret_ab /=;
      repeat (first [intros [? []]|intro
        |match goal with l: *[_] |- _ => destruct l as [? []]; simpl end]); apply Hspec.
    all: destruct p as [[[[la xa] ξa] da] ga], p0 as [[[[lb xb] ξb] db] gb].
    all: unfold oplace_blk_fin in *; simplify_eq/=; uniq_fins.
    2: match goal with H: -[_; _] = _ |- _ =>
      injection H; clear H; intros; subst; simpl in *; uniq_fins end.
    all: repeat split; congruence.
  Qed.
End joins_lft.
