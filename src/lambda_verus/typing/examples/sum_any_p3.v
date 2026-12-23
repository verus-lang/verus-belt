From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  place_own place_puniq place_sum place_sum_any drop_box elaborated_drop uniq_bor.
From lrust.typing Require Import place_deep.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Joins of paths that opened different variants of an enum, by continuations typed at
      several signatures

The programs of [examples/sum_any.v]: two paths that opened different variants of an enum
[e: Either<(i32, Box<i32>), (Box<i32>, i32)>] (at a tagged layout) join at a continuation [k]
typed at one signature per variant ([type_cont_norec_multi]): in signature [i], [e] is the sum
place at variant [i] ([SumLty]), whose payload is the state left by the arm; the body of [k] is
typed once per signature, at a known variant.
- [move_join_drop_type]: [match e { Left((x, _)) => …, Right((_, y)) => … }] moves [x] out on
  one path and [y] on the other; the body of [k] is the elaborated drop of [e], which reads the
  tag. There is no rule for the drop of an opened enum at a sum place of a known variant, so in
  each signature the sum place is first made an enum at any variant inside the body
  ([tctx_oplace_sum_sumany]) and dropped by [edt_ok_enum_any] ([move_join_drop_body], one lemma
  for both signatures).
- [borrow_join_unblock_type]: [match e { Left((ref mut x, _)) => …, Right((_, ref mut x)) => … }]
  at a lifetime [κ]: [Left.0] or [Right.1] is blocked; when [κ] ends, the blocked field is
  unblocked ([unblock_tctx_oplace] at the field of the variant of the signature), and [e] is
  folded back to its leaf ([tctx_fold_oplace_struct], [tctx_fold_oplace_sum]).
- [borrow_skip_join_type]: [match e { Left((ref mut x, _)) => …, Right(_) => { } }]: the path
  of [Right] folds [e] back in its step ([type_fold_vplace_sum_deep_instr]) and jumps at the
  signature with the whole enum, where [κ] ends with nothing to unblock. *)

Section sum_any_joins.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition boxt := box_ty i32t.
  (* [(i32, Box<i32>)] and [(Box<i32>, i32)]. *)
  Local Definition TL := c_layout [MInt i32; ptr_mty MKThin].
  Local Definition UL := c_layout [ptr_mty MKThin; MInt i32].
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

  (* [jump_sig], leaving the rest of the context unresolved ([resolve_tctx_just]). *)

  Local Ltac ex_closed := first [solve_closed_pe | rewrite /Closed /=; repeat (apply andb_True; split); try done;
    apply is_closed_nil_weaken; first [apply pctx_expr_closed, is_closed_of_val
      |apply pctx_vptr_closed, is_closed_of_val|apply is_closed_of_val]].

  (* The fields [Left.0] and [Right.1] of the local [e] (at [vx]): their contexts and their
     places. *)
  Local Definition K0 n : pctx (intₛ i32) (boxₛ (enumₛ EL El)) :=
    PLocal n (PSum EL tyl 0%fin w0 (PField TL +[] PHole +[OfTy boxt])).
  Local Definition K1 n : pctx (intₛ i32) (boxₛ (enumₛ EL El)) :=
    PLocal n (PSum EL tyl 1%fin w1 (PField UL +[OfTy boxt] PHole +[])).
  Local Definition T0l : syn_typel := [intₛ i32; boxₛ (intₛ i32)].
  Local Definition T1l : syn_typel := [boxₛ (intₛ i32); intₛ i32].
  Local Notation e_l0 vx := ((PEAt vx) .as[0] .[enum_off EL El 0] .[struct_off TL T0l 0]).
  Local Notation e_r1 vx := ((PEAt vx) .as[1] .[enum_off EL El 1] .[struct_off UL T1l 1]).

  (** The states of [e] after the arms: [Left.0] moved out at variant [Left], [Right.1] at
      [Right]. *)
  Local Definition lts : hlist lty El :=
    +[StructLty TL +[Moved i32t; OfTy boxt]; StructLty UL +[OfTy boxt; Moved i32t]].

  (** The drop of [e]: the box of the variant is dropped (by a dangling drop glue), the
      moved-out field is dead. *)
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

  (** The body of the continuation at the signature of variant [i]: the drop of [e] at the
      variant [i]. The drop tree reads the discriminant, and there is no rule for the drop of
      an opened enum at a sum place of a known variant: the sum place is first made an enum at
      any variant ([tctx_oplace_sum_sumany], inside the body), dropped by [edt_ok_enum_any]. *)
  Lemma move_join_drop_body ϝ n (kn ku vx: val) (i: fin 2) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved et] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} SumLty EL tyl i (lts +!! i)] (elaborated_drop tree vx kn ku)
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
    tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n (SumAnyLty EL lts) tree +[]
      kn ku ret_u ret_u).
    - solve_typing.
    - apply lctx_ictx_alive_nil. solve_typing.
    - apply tree_ok.
    - by apply elem_of_list_here.
    - intros _. by apply elem_of_list_further, elem_of_list_here. }
    intros post [x []] mask π Hπ y. by split.
  Qed.

  (*
  ```
  match e { Left((x, _)) => { … } , Right((_, y)) => { … } }   // the arms join at k
  // k: drop(e)
  ```
  *)
  Definition move_join_drop (m: mty) (n: nat) (kn ku vx: val) : expr := (
    letcont: "k" [] := elaborated_drop tree vx kn ku in
    case: GetDiscr m (pe_addr (PEAt vx)) of
      [ let: "x" := !ᵐ{ty_mty i32t} (pe_addr (e_l0 vx)) in jump: "k" [];
        let: "y" := !ᵐ{ty_mty i32t} (pe_addr (e_r1 vx)) in jump: "k" [] ])%E.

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
    iApply (type_cont_norec_multi []
      [CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[vx ◁ₗown{n} SumLty EL tyl 0%fin (lts +!! 0%fin)])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π);
       CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[vx ◁ₗown{n} SumLty EL tyl 1%fin (lts +!! 1%fin)])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π)]).
    all: try (apply is_closed_nil_weaken; exact Hc).
    all: try solve_closed_pe.
    2: { simpl. iSplit; [|iSplit; [|done]]; iIntros (k v); inv_vec v;
        change (subst_v [] [#] ?e) with e; rewrite /subst' is_closed_nil_subst; try exact Hc;
        iApply move_join_drop_body. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (PLocal n PHole) tyl +[] _ _ -[_; _]);
        [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((x, _)): x moved out *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt]). }
      tylet (apply (type_move_place_instr _ _ _ vx (K0 n) i32t); solve_typing).
      iIntros (vx0). pe_simpl_subst.
      jump_sig 0%nat with apply resolve_tctx_just.
    - (* Right((_, y)): y moved out *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n UL (PSum EL tyl 1%fin w1 PHole) +[boxt; i32t]). }
      tylet (apply (type_move_place_instr _ _ _ vx (K1 n) i32t); solve_typing).
      iIntros (vy). pe_simpl_subst.
      jump_sig 1%nat with apply resolve_tctx_just. }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ. by destruct x0 as [a|[a|[]]].
  Qed.

  (*
  ```
  match e { Left((ref mut x, _)) => { … } , Right((_, ref mut x)) => { … } }   // join at k
  // k: x is dead (κ ends): e is whole again
  ```
  *)
  Definition borrow_join_unblock (m: mty) (n: nat) (kn vx: val) : expr := (
    Newlft;;
    letcont: "k" ["x"] := Skip;; Endlft;; jump: kn [] in
    case: GetDiscr m (pe_addr (PEAt vx)) of
      [ let: "x" := &ᵘ (pe_ptr (e_l0 vx)) in jump: "k" ["x"];
        let: "x" := &ᵘ (pe_ptr (e_r1 vx)) in jump: "k" ["x"] ])%E.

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
    iIntros (κ).
    iApply (type_cont_norec_multi [BNamed "x"]
      [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; vx ◁ₗown{n}
            SumLty EL tyl 0%fin (StructLty TL +[UniqBlocked i32t κ; OfTy boxt])])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π);
       CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; vx ◁ₗown{n}
            SumLty EL tyl 1%fin (StructLty UL +[OfTy boxt; UniqBlocked i32t κ])])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π)]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* Left: Left.0 is unblocked *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
            solve_typing).
          tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
          { apply (unblock_tctx_oplace vx n κ
              (PSum EL tyl 0%fin w0 (PField TL +[] PHole +[OfTy boxt])) i32t);
              [solve_typing|apply unblock_tctx_nil]. }
          tyapply typed_body_tctx_incl.
          { eapply tctx_incl_trans;
              [apply (tctx_fold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt])
              |apply (tctx_fold_oplace_sum _ _ vx n PHole tyl 0%fin)]. }
          ty_jump_ret. }
        intros post [? [? []]] mask π Hπ _ [? []] _. exact Hπ.
      - (* Right: Right.1 is unblocked *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
            solve_typing).
          tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
          { apply (unblock_tctx_oplace vx n κ
              (PSum EL tyl 1%fin w1 (PField UL +[OfTy boxt] PHole +[])) i32t);
              [solve_typing|apply unblock_tctx_nil]. }
          tyapply typed_body_tctx_incl.
          { eapply tctx_incl_trans;
              [apply (tctx_fold_oplace_struct _ _ vx n UL (PSum EL tyl 1%fin w1 PHole) +[boxt; i32t])
              |apply (tctx_fold_oplace_sum _ _ vx n PHole tyl 1%fin)]. }
          ty_jump_ret. }
        intros post [? [? []]] mask π Hπ _ [? []] _. exact Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (PLocal n PHole) tyl +[] _ _ -[_; _]);
        [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt]). }
      tylet (apply (type_borrow_place_instr _ _ _ vx (K0 n) κ i32t); [done|solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat.
    - (* Right((_, ref mut x)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n UL (PSum EL tyl 1%fin w1 PHole) +[boxt; i32t]). }
      tylet (apply (type_borrow_place_instr _ _ _ vx (K1 n) κ i32t); [done|solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ.
    destruct x0 as [a|[a|[]]]; rewrite /trans_upper /trans_tail /=; intros; done.
  Qed.
  (*
  ```
  match e { Left((ref mut x, _)) => { … } , Right(_) => { } }   // join at k
  // k: κ ends: e is whole again
  ```
  *)
  Definition borrow_skip_join (m: mty) (n: nat) (kn vx: val) : expr := (
    Newlft;;
    letcont: "k" [] := Endlft;; jump: kn [] in
    case: GetDiscr m (pe_addr (PEAt vx)) of
      [ let: "x" := &ᵘ (pe_ptr (e_l0 vx)) in jump: "k" [];
        skips 1 Skip;; jump: "k" [] ])%E.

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
    iIntros (κ).
    iApply (type_cont_norec_multi []
      [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
         (λ _: vec val 0, +[vx ◁ₗown{n}
            SumLty EL tyl 0%fin (StructLty TL +[UniqBlocked i32t κ; OfTy boxt])])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π);
       CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I (λ _: vec val 0, +[vx ◁ₗown{n} OfTy et])
         (λ (post: pred' (~~ unitₛ)) _, λ mask π, post tt mask π)]).
    all: try ex_closed.
    2: { simpl. iSplit; [|iSplit; [|done]].
      - (* Left: Left.0 is unblocked *)
        iIntros (k v). inv_vec v. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
          { apply (unblock_tctx_oplace vx n κ
              (PSum EL tyl 0%fin w0 (PField TL +[] PHole +[OfTy boxt])) i32t);
              [solve_typing|apply unblock_tctx_nil]. }
          tyapply typed_body_tctx_incl.
          { eapply tctx_incl_trans;
              [apply (tctx_fold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt])
              |apply (tctx_fold_oplace_sum _ _ vx n PHole tyl 0%fin)]. }
          ty_jump_ret. }
        intros post [? []] mask π Hπ [? []] _. exact Hπ.
      - (* Right: nothing is blocked *)
        iIntros (k v). inv_vec v. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply (type_endlft _ _ _ _ κ). { solve_typing. } { apply unblock_tctx_just. }
          ty_jump_ret. }
        intros post [? []] mask π Hπ [? []] _. exact Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (PLocal n PHole) tyl +[] _ _ -[_; _]);
        [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[i32t; boxt]). }
      tylet (apply (type_borrow_place_instr _ _ _ vx (K0 n) κ i32t); [done|solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat with apply resolve_tctx_just.
    - (* Right(_): e folded back *)
      simpl. tyseq (apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vx (PLocal n PHole) tyl 1%fin);
        solve_typing).
      jump_sig 1%nat. }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ.
    destruct x0 as [a|[a|[]]]; rewrite /trans_upper /trans_tail /=; intros; done.
  Qed.
End sum_any_joins.
