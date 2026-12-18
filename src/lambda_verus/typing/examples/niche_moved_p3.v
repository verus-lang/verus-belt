From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  place_own place_puniq place_sum place_sum_any drop_box elaborated_drop uniq_bor.
From lrust.typing Require Import place_deep.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Reading a niche through a moved-out payload, after a join by a continuation typed at
      several signatures

The program of [examples/niche_moved.v]: [e: Option<Box<i32>>] at the null niche
([null_niche_layout]), [match e { None => …, Some(b) => { let x = b; … } }] moves the box out on
one path; both paths jump to a continuation [k] typed at one signature per variant
([type_cont_norec_multi]): [e] is the sum place at [None] with its payload whole, or at [Some]
with the payload moved out. The body of [k] (the elaborated drop of [e], which reads the
discriminant again, through the bytes left by the move) is typed once per signature; there is
no rule for the drop of an opened enum at a sum place of a known variant, so in each signature
the sum place is first made an enum at any variant ([tctx_oplace_sum_sumany], inside the body)
and dropped by [edt_ok_enum_any]. *)

Section niche_moved_joins.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition boxt := box_ty i32t.
  (* [Option<Box<i32>>], at the null niche. *)
  Local Definition El : syn_typel := [unitₛ; boxₛ (intₛ i32)].
  Local Definition NL := null_niche_layout.
  Local Definition tyl : typel El := +[()%T; boxt].
  Local Definition et := enum_ty NL tyl.
  Local Definition bw : ~~ (boxₛ (intₛ i32)) := (((1%positive, 0%Z), []), 0%Z).
  Local Definition ws : plist (~~) El := -[(); bw].

  Local Definition ret_u {𝔄} : predl_trans' [𝔄] unitₛ := λ post '-[_], post ().

  (* [jump_sig], leaving the rest of the context unresolved ([resolve_tctx_just]). *)

  (** The states of [e] after the arms: whole at [None], the box moved out at [Some]. *)
  Local Definition lts : hlist lty El := +[OfTy ()%T; Moved boxt].

  (** The drop of [e]: both payloads are dead; the drop reads the discriminant (a niche read
      in the moved-out payload of [Some]). *)
  Local Definition tree : edt (enumₛ NL El) := EOpenEnum (EL:=NL) (𝔄l:=El) +[EDead; EDead].

  Lemma tree_ok E L : edt_ok E L tree (SumAnyLty NL lts).
  Proof.
    apply (edt_ok_enum_any _ _ _ _ _ ws).
    - intros j. right. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]]; by apply edt_ok_dead.
  Qed.

  (** The body of the continuation at the signature of variant [i]. *)
  Lemma niche_move_drop_body ϝ n (kn ku vx: val) (i: fin 2) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved et] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} SumLty NL tyl i (lts +!! i)] (elaborated_drop tree vx kn ku)
        (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π).
  Proof.
    intros I T'.
    tyapply typed_body_impl; last first.
    { tyapply typed_body_tctx_incl.
    { apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl i lts).
      - by inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]].
      - apply lty_wf_to_sum_sumany; [done|done| |].
        + intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
        + intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
            simpl; split_and!; done.
      - intros j e mm. inv_fin j; [inv_fin i; [done|intros i; inv_fin i; [done|intros i; inv_fin i]]|].
        intros j. inv_fin j; [inv_fin i; [done|intros i; inv_fin i; [done|intros i; inv_fin i]]|].
        intros j. inv_fin j. }
    tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n (SumAnyLty NL lts) tree +[]
      kn ku ret_u ret_u).
    - solve_typing.
    - apply lctx_ictx_alive_nil. solve_typing.
    - apply tree_ok.
    - by apply elem_of_list_here.
    - intros _. by apply elem_of_list_further, elem_of_list_here. }
    intros post [x []] mask π Hπ y. by split.
  Qed.

  Local Definition K1 n : pctx (boxₛ (intₛ i32)) (boxₛ (enumₛ NL El)) :=
    POwn n (PSum NL tyl 1%fin bw PHole).

  (*
  ```
  match e { None => { }, Some(b) => { let x = b; } }   // the arms join at k
  // k: drop(e)
  ```
  *)
  Definition niche_move_drop (m: mty) (n: nat) (kn ku vx: val) : expr := (
    letcont: "k" [] := elaborated_drop tree vx kn ku in
    case: GetDiscr m (pctx_expr (PHole (𝔅:=enumₛ NL El)) vx) of
      [ jump: "k" [];
        let: "x" := !ᵐ{ty_mty boxt} (pctx_vexpr (K1 n) vx) in jump: "k" [] ])%E.

  Lemma niche_move_drop_type ϝ n (kn ku vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved et] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} OfTy et] (niche_move_drop (syn_mty (enumₛ NL El)) n kn ku vx)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /niche_move_drop.
    (* The layout of the enum is not computed by [simpl]. *)
    remember (syn_mty (enumₛ NL El)) as m eqn:Hm.
    have Hc : Closed [] (elaborated_drop tree vx kn ku).
    { rewrite /elaborated_drop.
      apply edrop_closed; [simpl; apply is_closed_of_val|apply is_closed_of_val|
        intros u [= <-]; apply is_closed_of_val]. }
    iApply (type_cont_norec_multi []
      [CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[vx ◁ₗown{n} SumLty NL tyl 0%fin (lts +!! 0%fin)])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π);
       CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[vx ◁ₗown{n} SumLty NL tyl 1%fin (lts +!! 1%fin)])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π)]).
    all: try (apply is_closed_nil_weaken; exact Hc).
    all: try (rewrite /Closed /=; repeat (apply andb_True; split); try done;
      apply is_closed_nil_weaken; first [apply pctx_expr_closed, is_closed_of_val
        |apply pctx_vexpr_closed, is_closed_of_val|apply is_closed_of_val]).
    2: { simpl. iSplit; [|iSplit; [|done]]; iIntros (k v); inv_vec v;
        change (subst_v [] [#] ?e) with e; rewrite /subst' is_closed_nil_subst; try exact Hc;
        iApply niche_move_drop_body. }
    iIntros (k). simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (POwn n PHole) tyl +[] _ _ -[_; _]);
        [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* None *)
      simpl. jump_sig 0%nat.
    - (* Some(b): the box moved out *)
      tyapply type_let; [apply (type_move_place_instr _ _ _ vx (K1 n) boxt); solve_typing|solve_typing
        |simpl; reflexivity|].
      iIntros (vb). simpl_subst.
      jump_sig 1%nat with apply resolve_tctx_just. }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ. by destruct x0 as [a|[a|[]]].
  Qed.
End niche_moved_joins.
