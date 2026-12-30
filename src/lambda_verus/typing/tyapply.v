From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import programs cont lpath function.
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
    programs of abstract contexts folded and use the step equations ([pctx_place_app], …). *)
Global Arguments pctx_expr {_ _ _ _} !K e /.
Global Arguments pctx_ptr {_ _ _ _} !K e /.
Global Arguments pctx_vexpr {_ _ _ _} !K e /.
Global Arguments pctx_vptr {_ _ _ _} !K e /.

(** In the examples, the places of the programs ([pe_addr], [pe_ptr] of a place expression)
    stay folded: [simpl] does not unfold them, and [pe_simpl_subst] substitutes into the
    roots of the places ([pe_addr_subst], [pe_ptr_subst]). *)
Global Arguments pe_addr : simpl never.
Global Arguments pe_ptr : simpl never.

(** One step of [subst] ([subst] is [simpl never], and [simpl_subst] cannot reify the folded
    places): [push_subst_in] pushes the substitutions step by step. *)
Definition subst_step (x : string) (es : expr) (e : expr) : expr :=
  match e with
  | Var y => if bool_decide (y = x) then es else Var y
  | Rec f xl e =>
    Rec f xl $ if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es e else e
  | BinOp op e1 e2 => BinOp op (subst x es e1) (subst x es e2)
  | NdInt => NdInt
  | App e el => App (subst x es e) (map (subst x es) el)
  | Alloc e1 e2 => Alloc (subst x es e1) (subst x es e2)
  | Free e1 e2 e3 => Free (subst x es e1) (subst x es e2) (subst x es e3)
  | Case e el => Case (subst x es e) (map (subst x es) el)
  | Fork e => Fork (subst x es e)
  | GlobalLock => GlobalLock
  | GlobalUnlock => GlobalUnlock
  | MLit v => MLit v
  | Load o m e => Load o m (subst x es e)
  | Store o m e1 e2 => Store o m (subst x es e1) (subst x es e2)
  | MemCopy o m e1 e2 => MemCopy o m (subst x es e1) (subst x es e2)
  | MkTuple el => MkTuple (map (subst x es) el)
  | Proj i e => Proj i (subst x es e)
  | MkVariant t e => MkVariant t (subst x es e)
  | VariantTag e => VariantTag (subst x es e)
  | VariantData e => VariantData (subst x es e)
  | MCAS m e0 e1 e2 => MCAS m (subst x es e0) (subst x es e1) (subst x es e2)
  | GetDiscr m e => GetDiscr m (subst x es e)
  | MkUnion m i e => MkUnion m i (subst x es e)
  | UnOp op e => UnOp op (subst x es e)
  | FnAlloc e => FnAlloc (subst x es e)
  | FnLoad e => FnLoad (subst x es e)
  | VtableAlloc sz al e => VtableAlloc sz al (subst x es e)
  | Abort => Abort
  end.

Lemma subst_step_eq x es e : subst x es e = subst_step x es e.
Proof. by destruct e. Qed.

(** The conditions of [subst] on names ([Var], [Rec]) are decided, in [H]. *)
Ltac eval_subst_conds_in H :=
  repeat match type of H with
  | context [@bool_decide (@eq string ?a ?b) ?d] =>
      let b' := eval vm_compute in (@bool_decide (@eq string a b) d) in
      change (@bool_decide (@eq string a b) d) with b' in H
  | context [@bool_decide (BNamed ?x ≠ ?f ∧ BNamed ?x ∉ ?xl) ?d] =>
      let b' := eval vm_compute in (@bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) d) in
      change (@bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) d) with b' in H
  end.

(** The condition of [pe_addr_subst], [pe_ptr_subst]: the variable is not one of the variables
    bound around the paths of the place, or its paths are closed. *)
Ltac solve_pe_subst_ok :=
  rewrite /pe_subst_ok;
  first [ left; split; discriminate
        | right; cbn [pe_pclosed px_closed]; repeat split; solve [apply is_closed_of_val | done] ].

(** All the substitutions in [H] are pushed to the leaves, and into the places
    ([pe_addr_subst], [pe_ptr_subst]) and the [skips] of a number of steps that does not compute
    ([subst_skips], e.g. [max_usize]). *)
Ltac push_subst_in H :=
  try (match type of H with context [subst_plv _ _ _] => cbn [subst_plv subst'] in H end);
  repeat match type of H with
  | context [subst ?x ?es (of_val ?v)] =>
      rewrite (is_closed_nil_subst (of_val v) x es (is_closed_of_val [] v)) in H
  | context [subst ?x ?es (pe_ptr ?p)] =>
      rewrite (pe_ptr_subst x es p ltac:(solve_pe_subst_ok)) in H
  | context [subst ?x ?es (pe_addr ?p)] =>
      rewrite (pe_addr_subst x es p ltac:(solve_pe_subst_ok)) in H
  | context [subst ?x ?es (skips ?k ?e)] =>
      lazymatch k with O => fail | S _ => fail | _ => idtac end;
      rewrite (subst_skips x es k e) in H
  | context [subst ?x ?es ?e] =>
      lazymatch e with
      | subst _ _ _ => fail | of_val _ => fail | pe_ptr _ => fail | pe_addr _ => fail
      | skips ?k _ => lazymatch k with O => idtac | S _ => idtac | _ => fail end
      | _ => idtac end;
      let e' := eval hnf in e in change (subst x es e) with (subst x es e') in H;
      rewrite (subst_step_eq x es e') in H; cbn [subst_step List.map] in H;
      eval_subst_conds_in H; cbn beta iota in H
  end; cbn [pe_subst px_subst] in H.

(** [simpl_subst] for programs with places: each outermost substitution of the goal is computed
    apart, in an equation ([push_subst_in]), so that no place program is unfolded and the goal
    is not simplified as a whole; [simpl_subst] for the goals without places. *)
Ltac pe_simpl_subst_places :=
  lazymatch goal with
  | |- context [pe_ptr _] => idtac
  | |- context [pe_addr _] => idtac
  end;
  try unfold subst_v; try (unfold subst'; cbn beta iota);
  repeat match goal with |- context [subst ?x ?es ?e] =>
    let t := fresh "t" in let Ht := fresh "Ht" in
    remember (subst x es e) as t eqn:Ht; symmetry in Ht; push_subst_in Ht; subst t
  | |- context [subst_plv ?bl ?vl ?e] =>
    let t := fresh "t" in let Ht := fresh "Ht" in
    remember (subst_plv bl vl e) as t eqn:Ht; symmetry in Ht; push_subst_in Ht; subst t
  end.
Ltac pe_simpl_subst := first [pe_simpl_subst_places | simpl_subst].

(** A program containing places is closed if the roots of its places are ([pe_addr_closed],
    [pe_ptr_closed]): [is_closed] is computed around the folded places and the [skips] (whose
    number of steps need not compute, [is_closed_skips]); a root that contains a place is closed
    in the same way. *)
Ltac solve_closed_pe :=
  lazymatch goal with |- Closed ?X ?e =>
    lazymatch e with context [pe_ptr _] => idtac | context [pe_addr _] => idtac end;
    change (Is_true (is_closed X e)) end;
  try unfold subst_v;
  repeat match goal with |- context [subst ?x ?es ?e] =>
    let t := fresh "t" in let Ht := fresh "Ht" in
    remember (subst x es e) as t eqn:Ht; symmetry in Ht; push_subst_in Ht; subst t
  end;
  repeat match goal with |- context [pe_ptr ?p] =>
    let e0 := fresh "e" in let H := fresh "He" in remember (pe_ptr p) as e0 eqn:H end;
  repeat match goal with |- context [pe_addr ?p] =>
    let e0 := fresh "e" in let H := fresh "He" in remember (pe_addr p) as e0 eqn:H end;
  repeat match goal with |- context [of_val ?v] =>
    let e0 := fresh "e" in let H := fresh "He" in remember (of_val v) as e0 eqn:H end;
  repeat match goal with |- context [skips ?k ?e] =>
    lazymatch k with O => fail | S _ => fail | _ => idtac end;
    let e0 := fresh "e" in let H := fresh "He" in remember (skips k e) as e0 eqn:H end;
  cbn [is_closed forallb]; repeat (apply (proj2 (andb_True _ _)); split); subst;
  lazymatch goal with
  | |- context [skips ?k ?e] =>
      lazymatch k with O => fail | S _ => fail | _ => idtac end;
      apply (is_closed_skips _ k e); solve_closed_pe_root
  | |- context [pe_ptr ?p] =>
      apply (pe_ptr_closed _ p); cbn [pe_closed px_closed]; repeat split;
        solve [apply is_closed_of_val | vm_compute; exact I | solve_closed_pe_root]
  | |- context [pe_addr ?p] =>
      apply (pe_addr_closed _ p); cbn [pe_closed px_closed]; repeat split;
        solve [apply is_closed_of_val | vm_compute; exact I | solve_closed_pe_root]
  | |- context [of_val ?v] => apply (is_closed_of_val _ v)
  | _ => vm_compute; exact I
  end
with solve_closed_pe_root :=
  lazymatch goal with
  | |- Closed _ _ => idtac
  | |- Is_true (is_closed ?X ?e) => change (Closed X e)
  | |- (if is_closed ?X ?e then True else False) => change (Closed X e)
  end; first [solve_closed_pe | vm_compute; exact I].
Global Hint Extern 1 (Closed _ _) => solve_closed_pe : typeclass_instances.
