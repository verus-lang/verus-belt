From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import programs cont lpath.
Set Default Proof Using "Type".

(** * Applying typing rules outside of the proof mode

A typing derivation ([typing/examples/]) applies one rule [Ps → (A -∗ typed_body …)] after
the other. With [iApply], every step goes through the proof mode, whose proof terms mention
the goal several times; the goal contains the predicate transformer of the derivation, an
evar that is instantiated, step by step, with the composition of the transformers of all the
later steps. So the proof term has a number of copies of the (growing) transformer that is
quadratic in the length of the derivation, and the kernel check at [Qed] re-typechecks every
copy. Applying the rules at the level of Coq ([tyapply]: [eapply] through
[emp_valid_wand_apply]) mentions the goal once per step: for example, the [Qed] of
[swap_snd_n_type] ([typing/examples/new.v]) takes 12 s instead of 92 s with [iApply].

- [tyapply r]: the goal is [⊢ B] (or a proof-mode goal with an empty context) and [r] proves
  [Ps → (A -∗ B')]; leaves the goals [Ps] (except the [Closed]/[IntoVecVal] side conditions,
  solved by type classes, as [iApply] does) and then [⊢ A].
- [tyexact r]: the same for a rule [Ps → ⊢ B'] without a continuation ([type_jump]). *)

Lemma emp_valid_wand_apply {PROP : bi} (A B : PROP) : (⊢ A -∗ B) → (⊢ A) → ⊢ B.
Proof. intros HAB HA. iApply HAB. iApply HA. Qed.

(** Leave the proof mode if its context is empty. *)
Ltac ty_stop := try (iStopProof; lazymatch goal with |- (_ ⊢ _) => idtac end).

Ltac ty_solve_inst := try lazymatch goal with
  | |- Closed _ _ => solve [apply _]
  | |- IntoVecVal _ _ => solve [apply _]
  end.

Tactic Notation "tyapply" uconstr(r) :=
  ty_stop; eapply emp_valid_wand_apply; [eapply r; ty_solve_inst|].
Tactic Notation "tyexact" uconstr(r) := ty_stop; eapply r; ty_solve_inst.

(** Shorthands for the most frequent steps of the examples:
- [tyseq t], [tylet t]: [type_seq], [type_let] with the instruction proved by [t], then the
  extraction of its context ([solve_typing]) and the equation of the transformer
  ([reflexivity]); leave the continuation.
- [ty_jump_ret]: [type_jump] to the single continuation of the context (the return), with
  the extraction of its arguments and the resolution of the rest of the context
  ([solve_typing]) and the equation of the transformer; [ty_jump_ret with t] resolves the rest
  with [t]. *)
Tactic Notation "tyseq" tactic3(t) := tyapply type_seq; [t|solve_typing|reflexivity|].
Tactic Notation "tylet" tactic3(t) := tyapply type_let; [t|solve_typing|reflexivity|].
Tactic Notation "ty_jump_ret" "with" tactic3(t) :=
  tyexact type_jump; [rewrite elem_of_list_singleton; reflexivity|solve_typing|t|reflexivity].
Tactic Notation "ty_jump_ret" := ty_jump_ret with solve_typing.

(** [jump_sig i]: [type_jump] to the [i]-th entry of the continuation context (e.g. one of the
    signatures of a continuation typed at several signatures, [csigs_cctx]), with the
    extraction of its arguments ([solve_typing]) and the resolution of the rest of the context
    ([solve_typing]; [jump_sig i with t] resolves it with [t]). The entry's types and transformer
    are given to [type_jump] explicitly, so that the jump does not depend on unification picking
    the right entry. *)
Ltac cctx_nth C i :=
  lazymatch i with
  | O => lazymatch C with ?c :: _ => c end
  | S ?j => lazymatch C with _ :: ?C' => cctx_nth C' j end
  end.
Ltac jump_sig_in C i t :=
  let C' := eval cbn [csigs_cctx fmap list_fmap app cs_L cs_I cs_Al cs_T cs_tr] in C in
  let c := cctx_nth C' i in
  lazymatch c with @CCtxe _ _ ?D _ _ _ ?Al _ ?T ?tr =>
    tyexact (type_jump (𝔅l:=Al) (𝔇:=D) T _ _ _ tr);
      [apply (elem_of_list_lookup_2 _ i); reflexivity|solve_typing|t|reflexivity]
  end.
Tactic Notation "jump_sig" constr(i) "with" tactic3(t) :=
  ty_stop;
  lazymatch goal with
  | |- (⊢ typed_body _ _ _ ?C _ _ _) => jump_sig_in C i t
  | |- (_ ⊢ typed_body _ _ _ ?C _ _ _) => jump_sig_in C i t
  end.
Tactic Notation "jump_sig" constr(i) := jump_sig i with solve_typing.

(** [wp_bind] without the final [simpl] on the whole goal: only [fill] is reduced. (After the
    [simpl], the [Qed] of [test_box_pair_swap] ([typing/examples/own.v]) spent about a minute
    on each [wp_bind] converting the goal with its simplified form.) *)
Tactic Notation "wp_bind_nosimpl" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- environments.envs_entails _ (wp ?s ?E ?e ?Q) =>
    reshape_expr e ltac:(fun K e' => match e' with efoc => unify e' efoc;
      apply (tac_wp_bind K); cbn [ectxi_language.fill foldl flip fill_item] end)
  | _ => fail "wp_bind_nosimpl: not a 'wp'"
  end.

(** In the examples, [/=] unfolds the programs of a concrete place context
    ([design_docs/place-expressions.md], §4.4); not in the library, whose proofs keep the
    programs of abstract contexts folded and use the step equations ([pctx_expr_own],
    [pctx_vexpr_own], …). *)
Global Arguments pctx_expr {_ _ _ _} !K e /.
Global Arguments pctx_ptr {_ _ _ _} !K e /.
Global Arguments pctx_vexpr {_ _ _ _} !K e /.
Global Arguments pctx_vptr {_ _ _ _} !K e /.
