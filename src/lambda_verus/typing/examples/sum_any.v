From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  place_own place_puniq place_sum place_sum_any drop_box elaborated_drop uniq_bor.
From lrust.typing Require Import place_deep.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Enums at any variant ([typing/place_sum_any.v], [design_docs/multi-variant-sum.md] §4)

Two paths that opened different variants of an enum
[e: Either<(i32, Box<i32>), (Box<i32>, i32)>] (at a tagged layout) join:
- [move_join_drop_type]: [match e { Left((x, _)) => …, Right((_, y)) => … }] moves [x] out on
  one path and [y] on the other; both paths jump to the same continuation with [e] an enum at
  any variant ([tctx_oplace_sum_sumany]), whose elaborated drop drops [Left.1] or [Right.0],
  depending on the variant ([edt_ok_enum_any]: the drop reads the tag while a payload field is
  moved out).
- [borrow_join_unblock_type]: the same arms bind [x] by mutable reference ([ref mut]) at a
  lifetime [κ]: [Left.0] or [Right.1] is blocked; the paths join with [x: &mut i32] and [e] an
  enum at any variant; when [κ] ends, the blocked field of the variant is unblocked
  ([unblock_tctx_oplace_sumany], by [unblock_tctx_oplace] at each variant), and [e] is folded
  back to its leaf ([tctx_incl_oplace_sumany_elim] with the folds of a struct and of a sum at
  each variant). *)

Section sum_any_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition boxt := box_ty i32t.
  (* [(i32, Box<i32>)] and [(Box<i32>, i32)]. *)
  Local Definition TL := c_layout [MInt i32; MPtr].
  Local Definition UL := c_layout [MPtr; MInt i32].
  Local Definition t0ₛ := (structₛ TL [intₛ i32; boxₛ (intₛ i32)])%ST.
  Local Definition t1ₛ := (structₛ UL [boxₛ (intₛ i32); intₛ i32])%ST.
  Local Definition t0 := struct_ty TL +[i32t; boxt].
  Local Definition t1 := struct_ty UL +[boxt; i32t].
  (* [Either<_, _>], at the tagged layout. *)
  Local Definition El : syn_typel := [t0ₛ; t1ₛ].
  Local Definition EL := tagged_layout (syn_mty <$> El).
  Local Definition tyl : typel El := +[t0; t1].
  Local Definition et := enum_ty EL tyl.
  Local Definition bw : ~~ (boxₛ (intₛ i32)) := (((1%positive, 0%Z), []), 0%Z).
  Local Definition w0 : ~~ t0ₛ := -[0%Z; bw].
  Local Definition w1 : ~~ t1ₛ := -[bw; 0%Z].
  Local Definition ws : plist (~~) El := -[w0; w1].

  Local Definition ret_u {𝔄} : predl_trans' [𝔄] unitₛ := λ post '-[_], post ().

  (** The place after the join: [Left.0] moved out at variant [Left], [Right.1] at [Right]. *)
  Local Definition lts : hlist lty El :=
    +[StructLty TL +[Moved i32t; OfTy boxt]; StructLty UL +[OfTy boxt; Moved i32t]].

  (** Its drop: the box of the variant is dropped (by a dangling drop glue), the moved-out
      field is dead. *)
  Local Definition tree : edt (enumₛ EL El) :=
    EOpenEnum (EL:=EL) (𝔄l:=El)
      +[EOpenStruct (L:=TL) +[EDead; EStatic true (drop_box_forget_fn i32t)];
        EOpenStruct (L:=UL) +[EStatic true (drop_box_forget_fn i32t); EDead]].

  Lemma tree_ok E L : edt_ok E L tree (SumAnyLty EL lts).
  Proof.
    apply (edt_ok_enum_any _ _ _ _ _ ws); [apply sumany_discr_tagged|].
    intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
      apply edt_ok_struct; repeat apply edt_oks_cons; try apply edt_oks_nil;
      first [by apply edt_ok_dead
            |apply edt_ok_static_dangle;
             (apply typed_val_drop_glue_dangle, drop_box_forget_fn_type || apply _)].
  Qed.

  Local Definition K0 n : pctx (intₛ i32) (boxₛ (enumₛ EL El)) :=
    POwn n (PSum EL tyl 0%fin w0 (PField TL +[] PHole +[OfTy boxt])).
  Local Definition K1 n : pctx (intₛ i32) (boxₛ (enumₛ EL El)) :=
    POwn n (PSum EL tyl 1%fin w1 (PField UL +[OfTy boxt] PHole +[])).

  (*
  ```
  match e { Left((x, _)) => { … } , Right((_, y)) => { … } }   // the arms join at k
  // k: drop(e)
  ```
  *)
  Definition move_join_drop (m: mty) (n: nat) (kn ku vx: val) : expr := (
    letcont: "k" [] := elaborated_drop tree vx kn ku in
    case: GetDiscr m (pctx_expr (PHole (𝔅:=enumₛ EL El)) vx) of
      [ let: "x" := !ᵐ{ty_mty i32t} (pctx_vexpr (K0 n) vx) in jump: "k" [];
        let: "y" := !ᵐ{ty_mty i32t} (pctx_vexpr (K1 n) vx) in jump: "k" [] ])%E.

  (** The join: the components of the variants have no opened nodes, and the other one is
      well-formed at the payload. *)
  Lemma lts_wf_to n (i: fin 2) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=enumₛ EL El)))) (SumLty EL tyl i (lts +!! i))
      (SumAnyLty EL lts).
  Proof.
    apply lty_wf_to_sum_sumany; [done|done| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; done.
  Qed.

  Lemma move_join_drop_type ϝ n (kn ku vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved et] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} OfTy et] (move_join_drop (syn_mty (enumₛ EL El)) n kn ku vx)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /move_join_drop.
    (* The layout of the enum is not computed by [simpl]. *)
    remember (syn_mty (enumₛ EL El)) as m eqn:Hm.
    have Hc : Closed [] (elaborated_drop tree vx kn ku).
    { rewrite /elaborated_drop.
      apply edrop_closed; [simpl; apply is_closed_of_val|apply is_closed_of_val|
        intros u [= <-]; apply is_closed_of_val]. }
    iApply (type_cont_norec [] (λ _: vec val 0, +[vx ◁ₗown{n} SumAnyLty EL lts])
      (λ (post: pred' (~~ unitₛ)) '-[_], λ mask π, post tt mask π) [ϝ ⊑ₗ []] I).
    all: try (apply is_closed_nil_weaken; exact Hc).
    all: try (rewrite /Closed /=; repeat (apply andb_True; split); try done;
      apply is_closed_nil_weaken; first [apply pctx_expr_closed, is_closed_of_val
        |apply pctx_vexpr_closed, is_closed_of_val|apply is_closed_of_val]).
    2: { iIntros (k v). inv_vec v. change (subst_v [] [#] ?e) with e.
      rewrite /subst' is_closed_nil_subst; [|exact Hc].
      tyapply typed_body_impl; last first.
      { tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n (SumAnyLty EL lts) tree +[]
          kn ku ret_u ret_u).
        - solve_typing.
        - apply lctx_ictx_alive_nil. solve_typing.
        - apply tree_ok.
        - by apply elem_of_list_here.
        - intros _. by apply elem_of_list_further, elem_of_list_here. }
      intros post [x []] mask π Hπ y. by split. }
    iIntros (k). simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (POwn n PHole) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((x, _)): x moved out *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt]). }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vx (K0 n) i32t); solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vx0). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 0%fin lts).
        - reflexivity.
        - apply lts_wf_to.
        - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
      tyexact (type_jump (𝔅l:=[oplaceₛ (enumₛ EL El)])).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    - (* Right((_, y)): y moved out *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n UL (PSum EL tyl 1%fin w1 PHole) +[boxt; i32t]). }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vx (K1 n) i32t); solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 1%fin lts).
        - reflexivity.
        - apply lts_wf_to.
        - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
      tyexact (type_jump (𝔅l:=[oplaceₛ (enumₛ EL El)])).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. } }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ. by destruct x0 as [a|[a|[]]].
  Qed.

  (** The place after the join of the borrows, and after their unblocking. *)
  Local Definition ltsb (κ: lft) : hlist lty El :=
    +[StructLty TL +[UniqBlocked i32t κ; OfTy boxt]; StructLty UL +[OfTy boxt; UniqBlocked i32t κ]].
  Local Definition ltsu : hlist lty El :=
    +[StructLty TL +[OfTy i32t; OfTy boxt]; StructLty UL +[OfTy boxt; OfTy i32t]].

  (*
  ```
  match e { Left((ref mut x, _)) => { … } , Right((_, ref mut x)) => { … } }   // join at k
  // k: x is dead (κ ends): e is whole again
  ```
  *)
  Definition borrow_join_unblock (m: mty) (n: nat) (kn vx: val) : expr := (
    Newlft;;
    letcont: "k" ["x"] := Skip;; Endlft;; jump: kn [] in
    case: GetDiscr m (pctx_expr (PHole (𝔅:=enumₛ EL El)) vx) of
      [ let: "x" := &ᵘ (pctx_vptr (K0 n) vx) in jump: "k" ["x"];
        let: "x" := &ᵘ (pctx_vptr (K1 n) vx) in jump: "k" ["x"] ])%E.

  Lemma ltsb_wf_to κ n (i: fin 2) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=enumₛ EL El)))) (SumLty EL tyl i (ltsb κ +!! i))
      (SumAnyLty EL (ltsb κ)).
  Proof.
    apply lty_wf_to_sum_sumany; [done|done| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; done.
  Qed.

  Lemma borrow_join_unblock_type ϝ n (kn vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} OfTy et] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} OfTy et] (borrow_join_unblock (syn_mty (enumₛ EL El)) n kn vx)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /borrow_join_unblock.
    remember (syn_mty (enumₛ EL El)) as m eqn:Hm.
    tyapply (type_newlft []).
    { rewrite /Closed /=. repeat (apply andb_True; split); try done;
      apply is_closed_nil_weaken; first [apply pctx_expr_closed, is_closed_of_val
        |apply pctx_vptr_closed, is_closed_of_val|apply is_closed_of_val]. }
    iIntros (κ).
    iApply (type_cont_norec [BNamed "x"]
      (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; vx ◁ₗown{n} SumAnyLty EL (ltsb κ)])
      (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π) _ I).
    all: try (rewrite /Closed /=; repeat (apply andb_True; split); try done;
      apply is_closed_nil_weaken; first [apply pctx_expr_closed, is_closed_of_val
        |apply pctx_vptr_closed, is_closed_of_val|apply is_closed_of_val]).
    2: { iIntros (k v). inv_vec v=> vr. simpl_subst.
      tyapply typed_body_impl; last first.
      { (* x is dead *)
        tyapply type_seq. { apply (type_resolve_val_instr vr (&uniq{κ} i32t)).
          apply uniq_bor.uniq_resolve. solve_typing. }
        { solve_typing. } { reflexivity. }
        (* end κ: the blocked field of the variant is unblocked *)
        tyapply (type_endlft _ _ _ _ κ).
        { solve_typing. }
        { eapply (unblock_tctx_oplace_sumany vx n κ PHole (ltsb κ) ltsu +[] +[] _ _ _
            (λ _ _ _ _, True)); [done| | | |apply unblock_tctx_nil].
          - apply lty_wf_to_sumany.
            + intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
            + intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
                simpl; split_and!; done.
          - intros j e mm. inv_fin j; [simpl; lia|]. intros j. inv_fin j; [simpl; lia|].
            intros j. inv_fin j.
          - intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]].
            + eapply unblock_tctx_impl; [|apply (unblock_tctx_oplace vx n κ
                (PSum EL (sumany_tyl (ltsb κ)) 0%fin w0 (PField TL +[] PHole +[OfTy boxt])) i32t);
                [solve_typing|apply unblock_tctx_nil]]. done.
            + eapply unblock_tctx_impl; [|apply (unblock_tctx_oplace vx n κ
                (PSum EL (sumany_tyl (ltsb κ)) 1%fin w1 (PField UL +[OfTy boxt] PHole +[])) i32t);
                [solve_typing|apply unblock_tctx_nil]]. done. }
        (* fold back at every variant *)
        tyapply typed_body_tctx_incl.
        { apply (tctx_incl_oplace_sumany_elim _ _ vx n PHole ltsu +[] _
            (λ _ (post: predl [oplaceₛ (enumₛ EL El)]) '-[x], post -[x])).
          intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]].
          - eapply tctx_incl_impl; [eapply tctx_incl_trans;
              [apply (tctx_fold_oplace_struct _ _ vx n TL (PSum EL (sumany_tyl ltsu) 0%fin w0 PHole)
                +[i32t; boxt])|apply (tctx_fold_oplace_sum _ _ vx n PHole (sumany_tyl ltsu) 0%fin)]|
              done|intros ?? Heq [? []] ??; simpl; by apply Heq].
          - eapply tctx_incl_impl; [eapply tctx_incl_trans;
              [apply (tctx_fold_oplace_struct _ _ vx n UL (PSum EL (sumany_tyl ltsu) 1%fin w1 PHole)
                +[boxt; i32t])|apply (tctx_fold_oplace_sum _ _ vx n PHole (sumany_tyl ltsu) 1%fin)]|
              done|intros ?? Heq [? []] ??; simpl; by apply Heq]. }
        tyexact (type_jump (𝔅l:=[oplaceₛ (enumₛ EL El)])).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. } }
      intros post [m1 [x []]] mask π Hπ _ [[[[l' bs'] x0'] ζm'] []] _. simpl.
      by destruct x0' as [a|[a|[]]]. }
    iIntros (k). simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (POwn n PHole) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt]). }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (K0 n) κ i32t); [done|solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 0%fin (ltsb κ)).
        - reflexivity.
        - apply ltsb_wf_to.
        - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
      tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); oplaceₛ (enumₛ EL El)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    - (* Right((_, ref mut x)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n UL (PSum EL tyl 1%fin w1 PHole) +[boxt; i32t]). }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (K1 n) κ i32t); [done|solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 1%fin (ltsb κ)).
        - reflexivity.
        - apply ltsb_wf_to.
        - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
      tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); oplaceₛ (enumₛ EL El)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. } }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ.
    destruct x0 as [a|[a|[]]]; rewrite /trans_upper /trans_tail /=; intros; done.
  Qed.
  (** The place after the join of a borrow on one path with nothing on the other, and after
      the unblocking. *)
  Local Definition ltsa (κ: lft) : hlist lty El :=
    +[StructLty TL +[UniqBlocked i32t κ; OfTy boxt]; OfTy t1].
  Local Definition ltsau : hlist lty El := +[StructLty TL +[OfTy i32t; OfTy boxt]; OfTy t1].

  (*
  ```
  match e { Left((ref mut x, _)) => { … } , Right(_) => { } }   // join at k
  // k: κ ends: e is whole again
  ```
  *)
  Definition borrow_skip_join (m: mty) (n: nat) (kn vx: val) : expr := (
    Newlft;;
    letcont: "k" [] := Endlft;; jump: kn [] in
    case: GetDiscr m (pctx_expr (PHole (𝔅:=enumₛ EL El)) vx) of
      [ let: "x" := &ᵘ (pctx_vptr (K0 n) vx) in jump: "k" [];
        skips 1 Skip;; jump: "k" [] ])%E.

  Lemma ltsa_wf_to κ n (i: fin 2) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=enumₛ EL El)))) (SumLty EL tyl i (ltsa κ +!! i))
      (SumAnyLty EL (ltsa κ)).
  Proof.
    apply lty_wf_to_sum_sumany; [done|done| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; done.
  Qed.

  (** An asymmetric join: the path that borrows [Left.0] holds the receipt of the blocked leaf,
      the other path holds none, so the join on that path pays it with one step
      ([type_sum_sumany_oplace_instr]). *)
  Lemma borrow_skip_join_type ϝ n (kn vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} OfTy et] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} OfTy et] (borrow_skip_join (syn_mty (enumₛ EL El)) n kn vx)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /borrow_skip_join.
    remember (syn_mty (enumₛ EL El)) as m eqn:Hm.
    tyapply (type_newlft []).
    { rewrite /Closed /=. repeat (apply andb_True; split); try done;
      apply is_closed_nil_weaken; first [apply pctx_expr_closed, is_closed_of_val
        |apply pctx_vptr_closed, is_closed_of_val|apply is_closed_of_val]. }
    iIntros (κ).
    iApply (type_cont_norec []
      (λ _: vec val 0, +[vx ◁ₗown{n} SumAnyLty EL (ltsa κ)])
      (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π) _ I).
    all: try (rewrite /Closed /=; repeat (apply andb_True; split); try done;
      apply is_closed_nil_weaken; first [apply pctx_expr_closed, is_closed_of_val
        |apply pctx_vptr_closed, is_closed_of_val|apply is_closed_of_val]).
    2: { iIntros (k v). inv_vec v. simpl_subst.
      tyapply typed_body_impl; last first.
      { (* end κ: the blocked field of variant [Left] is unblocked *)
        tyapply (type_endlft _ _ _ _ κ).
        { solve_typing. }
        { eapply (unblock_tctx_oplace_sumany vx n κ PHole (ltsa κ) ltsau +[] +[] _ _ _
            (λ _ _ _ _, True)); [done| | | |apply unblock_tctx_nil].
          - apply lty_wf_to_sumany.
            + intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
            + intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
                simpl; split_and!; done.
          - intros j e mm. inv_fin j; [simpl; lia|]. intros j. inv_fin j; [simpl; lia|].
            intros j. inv_fin j.
          - intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]].
            + eapply unblock_tctx_impl; [|apply (unblock_tctx_oplace vx n κ
                (PSum EL (sumany_tyl (ltsa κ)) 0%fin w0 (PField TL +[] PHole +[OfTy boxt])) i32t);
                [solve_typing|apply unblock_tctx_nil]]. done.
            + eapply unblock_tctx_impl; [|apply unblock_tctx_just]. done. }
        (* fold back at every variant *)
        tyapply typed_body_tctx_incl.
        { apply (tctx_incl_oplace_sumany_elim _ _ vx n PHole ltsau +[] _
            (λ _ (post: predl [oplaceₛ (enumₛ EL El)]) '-[x], post -[x])).
          intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]].
          - eapply tctx_incl_impl; [eapply tctx_incl_trans;
              [apply (tctx_fold_oplace_struct _ _ vx n TL (PSum EL (sumany_tyl ltsau) 0%fin w0 PHole)
                +[i32t; boxt])|apply (tctx_fold_oplace_sum _ _ vx n PHole (sumany_tyl ltsau) 0%fin)]|
              done|intros ?? Heq [? []] ??; simpl; by apply Heq].
          - eapply tctx_incl_impl; [apply (tctx_fold_oplace_sum _ _ vx n PHole (sumany_tyl ltsau) 1%fin)|
              done|intros ?? Heq [? []] ??; simpl; by apply Heq]. }
        tyexact (type_jump (𝔅l:=[oplaceₛ (enumₛ EL El)])).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. } }
      intros post [x []] mask π Hπ [[[[l' bs'] x0'] ζm'] []] _. simpl.
      by destruct x0' as [a|[a|[]]]. }
    iIntros (k). simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (POwn n PHole) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt]). }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (K0 n) κ i32t); [done|solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 0%fin (ltsa κ)).
        - reflexivity.
        - apply ltsa_wf_to.
        - intros j e mm. inv_fin j; [simpl; lia|]. intros j. inv_fin j; [simpl; lia|]. intros j. inv_fin j. }
      tyexact (type_jump (𝔅l:=[oplaceₛ (enumₛ EL El)]) _ _ _ [#]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    - (* Right(_): the join pays the receipt of the other path's blocked leaf *)
      tyapply type_seq.
      { apply (type_sum_sumany_oplace_instr (EL:=EL) _ _ _ vx n PHole tyl 1%fin (ltsa κ) 1).
        - reflexivity.
        - apply ltsa_wf_to.
        - simpl. lia. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[oplaceₛ (enumₛ EL El)]) _ _ _ [#]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. } }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ.
    destruct x0 as [a|[a|[]]]; rewrite /trans_upper /trans_tail /=; intros; done.
  Qed.
End sum_any_examples.
