From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor bool
  place_own place_sum place_sum_any drop_box elaborated_drop drop_flag maybe_moved.
From lrust.typing Require Import place_deep.
From lrust.typing Require Import tyapply minirust_ops.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Maybe-moved places and drop flags ([typing/maybe_moved.v], [typing/drop_flag.v],
    [design_docs/maybe-moved.md] §5)

- [cond_drop_type]: [fn ex1(c: bool) { let x = Box::new(1); if c { drop(x) } }]: the drop
  flag [f] of [x] is set when [x] is initialized and cleared when it is moved out; at the end
  of the scope, [x] is maybe-moved ([MaybeMoved]: the paths join with the flag linked), and its
  elaborated drop tests the flag ([ECond]). The moved-out box is passed on (here, forgotten).
  The flag is then abandoned (a bool local again) before the continuations of the function.
- [match_drop_type]: [e: Either<(Box<i32>, i32), i32>] (at a tagged layout),
  [match e { Left(p) => { if c { drop(p.0) } }, Right(_) => {} }]: the paths that reach the end
  of the match with the variant [Left] in two states (the box moved out or not) join with the
  box maybe-moved ([tctx_maybe_moved_intro]), and the path [Right] joins them as an enum at any
  variant ([tctx_oplace_sum_sumany]; its flag gives up half of its token). The elaborated drop
  of [e] switches on the variant, and at [Left] tests the flag. *)

Section maybe_moved_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition boxt := box_ty i32t.

  Local Definition ret_u {𝔄 𝔅} : predl_trans' [𝔄; 𝔅] unitₛ := λ post '-[_; _], post ().

  (** The flag of a local. *)
  Local Notation Kf := (POwn 1 (PHole (𝔅:=boolₛ))).

  (** The continuations: a jump to [k], the drop of [x]. *)
  Local Lemma kj_closed (k: val) : Closed [] (jump: k [])%E.
  Proof. rewrite /Closed /=. repeat (apply andb_True; split); try done. apply is_closed_of_val. Qed.
  Local Definition kj (k: val) : val := @RecV BAnon [] (jump: k [])%E (kj_closed k).

  (** The drop of [x]: if its flag is set, the box is dropped by its drop glue. *)
  Local Definition tree (vf: val) : edt (boxₛ (intₛ i32)) :=
    ECond vf (EStatic true (drop_box_forget_fn i32t)).

  (*
  ```
  let x = Box::new(1);   // f = true
  if c { drop(x) }       // f = false; the move of x
  // k: if f { drop(x) }, then the scope ends
  ```
  *)
  Local Lemma kdrop_closed (vx vf kn ku: val) :
    Closed [] (elaborated_drop (tree vf) vx (kj kn) (kj ku)).
  Proof.
    apply edrop_closed; [simpl; apply is_closed_of_val|exact (is_closed_of_val _ (kj kn))|
      intros u [= <-]; exact (is_closed_of_val _ (kj ku))].
  Qed.
  Local Definition kdrop (vx vf kn ku: val) : val :=
    @RecV BAnon [] (elaborated_drop (tree vf) vx (kj kn) (kj ku)) (kdrop_closed vx vf kn ku).

  Definition cond_drop (n: nat) (vc vx vf kn ku: val) : expr :=
    let k := kdrop vx vf kn ku in
    (pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool true));;
     if: vc then
       pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool false));;
       let: "y" := !ᵐ{ty_mty boxt} (pctx_vexpr (POwn n (PHole (𝔅:=boxₛ (intₛ i32)))) vx) in jump: k []
     else jump: k [])%E.

  Local Lemma wf_to_ex φ n (lt: lty (boxₛ (intₛ i32))) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=boxₛ (intₛ i32))))) lt (MaybeMoved φ boxt).
  Proof. solve_lty_wf_to. Qed.

  (** Forgetting the known value of a linked flag, in front of [T]. *)
  Local Lemma tctx_dflag_link_tail {𝔄l} E L (f: path) φ b (T: tctx 𝔄l) :
    tctx_incl E L (f ◁ᵇ{φ, true} Some b +:: T) (f ◁ᵇ{φ, true} None +:: T) (λ post xl, post xl).
  Proof.
    split; [by intros ????|]. iIntros (G tid [x xl] mask post ?) "_ _ _ _ _ _ $ [F T] Obs".
    iModIntro. iExists (x -:: xl). iFrame "Obs T".
    by iApply (tctx_elt_dflag_weaken with "F"); [right|left].
  Qed.

  (** An inclusion of the head of a context. *)
  Local Lemma tctx_incl_head {𝔄 𝔅 𝔄l} E L (t: tctx_elt 𝔄) (t': tctx_elt 𝔅) (T: tctx 𝔄l) tr :
    tctx_incl E L +[t] +[t'] tr → tctx_incl E L (t +:: T) (t' +:: T) (trans_upper tr).
  Proof. intros H. apply (tctx_incl_frame_r +[t] +[t'] T), H. Qed.

  Local Ltac ex_closed := rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val); try (apply is_closed_nil_weaken; apply pctx_vexpr_closed, is_closed_of_val).

  Lemma cond_drop_type ϝ n (vc vx vf kn ku: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved boxt; vf ◁ₗown{1} OfTy bool_ty] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vf ◁ₗown{1} OfTy bool_ty; vx ◁ₗown{n} OfTy boxt; vc ◁ᵥ bool_ty] (cond_drop n vc vx vf kn ku)
        (λ post '-[_; _; _], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /cond_drop.
    apply typed_body_dflag_new. intros φ.
    set Tf := λ _: vec val 0, +[vx ◁ₗown{n} Moved boxt; of_val vf ◁ᵇ{φ, true} None].
    set Tk := λ _: vec val 0, +[vx ◁ₗown{n} MaybeMoved φ boxt; of_val vf ◁ᵇ{φ, true} None].
    (* The continuations after the drop: the flag is abandoned. *)
    iApply (type_cont_val [] (jump: kn [])%E Tf ret_u [ϝ ⊑ₗ []] I (Closed0:=kj_closed kn)); last first.
    { iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e.
      tyapply typed_body_impl; last first.
      { tyapply (typed_body_tctx_incl _ _ _ (T' [#])).
        { apply tctx_incl_tail, tctx_dflag_abandon. }
        tyexact (type_jump_ctx T' kn [] [#]). by apply elem_of_list_here. }
      by intros post [? [? []]] mask π. }
    iApply (type_cont_val [] (jump: ku [])%E Tf ret_u [ϝ ⊑ₗ []] I (Closed0:=kj_closed ku)); last first.
    { iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e.
      tyapply typed_body_impl; last first.
      { tyapply (typed_body_tctx_incl _ _ _ (T' [#])).
        { apply tctx_incl_tail, tctx_dflag_abandon. }
        tyexact (type_jump_ctx T' ku [] [#]).
        by apply elem_of_list_further, elem_of_list_further, elem_of_list_here. }
      by intros post [? [? []]] mask π. }
    (* The drop of [x]: the flag is tested. *)
    iApply (type_cont_val [] (elaborated_drop (tree vf) vx (kj kn) (kj ku)) Tk ret_u [ϝ ⊑ₗ []] I
      (Closed0:=kdrop_closed vx vf kn ku)); last first.
    { iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e.
      tyapply typed_body_impl; last first.
      { tyexact (type_elaborated_drop_flags [] [ϝ ⊑ₗ []] [] ϝ _ vx n [(vf, φ)]
          (MaybeMoved φ boxt) (tree vf) +[] (kj kn) (kj ku) ret_u ret_u).
        - solve_typing.
        - apply lctx_ictx_alive_nil. solve_typing.
        - apply edt_ok_cond; [done|by apply elem_of_list_here|].
          apply edt_ok_static_dangle;
            (apply typed_val_drop_glue_dangle, drop_box_forget_fn_type || apply _).
        - by apply elem_of_list_further, elem_of_list_here.
        - intros _. by apply elem_of_list_here. }
      intros post [x [f []]] mask π Hπ y. by split. }
    tyapply typed_body_impl; last first.
    { tyapply type_seq.
      { ex_closed. }
      { apply (type_dflag_write_instr _ _ _ vf φ None true). }
      { solve_typing. } { reflexivity. }
      iApply (type_if_val vc).
      { solve_typing. }
      - (* c: x is moved out *)
        tyapply type_seq.
        { ex_closed. }
        { apply (type_dflag_write_instr _ _ _ vf φ (Some true) false). }
        { solve_typing. } { reflexivity. }
        tyapply type_let.
        { apply (type_move_place_instr _ _ _ vx (POwn n PHole) boxt). }
        { solve_typing. } { reflexivity. }
        iIntros (vy). rewrite /subst' is_closed_nil_subst; [|ex_closed].
        tyapply (typed_body_tctx_incl _ _ _
          +[vy ◁ᵥ boxt; vf ◁ᵇ{φ, true} None; vx ◁ₗown{n} MaybeMoved φ boxt]).
        { apply tctx_incl_tail. eapply tctx_incl_trans; [apply tctx_incl_swap|].
          eapply tctx_incl_trans;
            [apply (tctx_maybe_moved_intro_moved _ _ vf φ vx n PHole boxt); apply wf_to_ex|].
          apply tctx_dflag_link_tail. }
        tyexact type_jump.
        { by apply elem_of_list_here. }
        { rewrite /Tk. solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* not c: x is kept *)
        tyapply (typed_body_tctx_incl _ _ _ +[vf ◁ᵇ{φ, true} None; vx ◁ₗown{n} MaybeMoved φ boxt]).
        { eapply tctx_incl_trans;
            [apply (tctx_maybe_moved_intro_init _ _ vf φ vx n PHole boxt); apply wf_to_ex|].
          apply tctx_dflag_link_tail. }
        tyexact type_jump.
        { by apply elem_of_list_here. }
        { rewrite /Tk. solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. } }
    intros post [xf [x [c []]]] mask π Hπ. rewrite /trans_upper /trans_tail /=. by destruct c.
  Qed.
  (** ** The same variant in different states ([design_docs/multi-variant-sum.md], D12) *)

  (* [Either<(Box<i32>, i32), i32>], at the tagged layout. *)
  Local Definition TL := c_layout [MPtr; MInt i32].
  Local Definition t0ₛ := (structₛ TL [boxₛ (intₛ i32); intₛ i32])%ST.
  Local Definition t0 := struct_ty TL +[boxt; i32t].
  Local Definition El : syn_typel := [t0ₛ; intₛ i32].
  Local Definition EL := tagged_layout (syn_mty <$> El).
  Local Definition tyl : typel El := +[t0; i32t].
  Local Definition et := enum_ty EL tyl.
  Local Definition bw : ~~ (boxₛ (intₛ i32)) := (((1%positive, 0%Z), []), 0%Z).
  Local Definition w0 : ~~ t0ₛ := -[bw; 0%Z].
  Local Definition ws : plist (~~) El := -[w0; 0%Z].

  (** The place after the join: at variant [Left], the box is maybe-moved. *)
  Local Definition lts φ : hlist lty El :=
    +[StructLty TL +[MaybeMoved φ boxt; OfTy i32t]; OfTy i32t].

  (** Its drop: at variant [Left], the box is dropped if its flag is set. *)
  Local Definition tree2 (vf: val) : edt (enumₛ EL El) :=
    EOpenEnum (EL:=EL) (𝔄l:=El)
      +[EOpenStruct (L:=TL) +[ECond vf (EStatic true (drop_box_forget_fn i32t)); EDead]; EDead].

  Lemma tree2_ok E L vf φ : edt_okf E L [(vf, φ)] (tree2 vf) (SumAnyLty EL (lts φ)).
  Proof.
    apply (edt_ok_enum_any _ _ _ _ _ ws); [apply sumany_discr_tagged|].
    intros j. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]].
    - apply edt_ok_struct. repeat apply edt_oks_cons; try apply edt_oks_nil.
      + apply edt_ok_cond; [done|by apply elem_of_list_here|].
        apply edt_ok_static_dangle;
          (apply typed_val_drop_glue_dangle, drop_box_forget_fn_type || apply _).
      + by apply edt_ok_dead.
    - by apply edt_ok_dead.
  Qed.

  Local Lemma lts_wf_to φ n (i: fin 2) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=enumₛ EL El)))) (SumLty EL tyl i (lts φ +!! i))
      (SumAnyLty EL (lts φ)).
  Proof.
    apply lty_wf_to_sum_sumany; [done|done| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; apply _.
  Qed.

  Local Lemma lts_nrc φ i : ∀ j e mm, (lty_num_receipts (lts φ +!! j) e mm ≤ lty_num_receipts (lts φ +!! i) e mm)%nat.
  Proof.
    intros j e mm. inv_fin j; [inv_fin i; [done|]; intros i; inv_fin i; [done|]; intros i; inv_fin i|].
    intros j. inv_fin j; [inv_fin i; [done|]; intros i; inv_fin i; [done|]; intros i; inv_fin i|].
    intros j. inv_fin j.
  Qed.

  (** The payload context of the box at variant [Left]. *)
  Local Definition KL : pctx (boxₛ (intₛ i32)) (enumₛ EL El) :=
    PSum EL tyl 0%fin w0 (PField TL +[] PHole +[OfTy i32t]).

  Local Lemma wf_to_KL φ n (lt: lty (boxₛ (intₛ i32))) :
    lty_wf_to (pctx_pos (POwn n KL)) lt (MaybeMoved φ boxt).
  Proof. solve_lty_wf_to. Qed.

  Local Lemma kdrop2_closed (vx vf kn ku: val) :
    Closed [] (elaborated_drop (tree2 vf) vx (kj kn) (kj ku)).
  Proof.
    apply edrop_closed; [simpl; apply is_closed_of_val|exact (is_closed_of_val _ (kj kn))|
      intros u [= <-]; exact (is_closed_of_val _ (kj ku))].
  Qed.
  Local Definition kdrop2 (vx vf kn ku: val) : val :=
    @RecV BAnon [] (elaborated_drop (tree2 vf) vx (kj kn) (kj ku)) (kdrop2_closed vx vf kn ku).

  (*
  ```
  let e: Either<(Box<i32>, i32), i32> = …;   // f = true
  match e { Left(p) => { if c { drop(p.0) } }, Right(_) => {} }   // f = false; the move of p.0
  // k: drop(e): at Left, if f { drop(p.0) }
  ```
  *)
  Definition match_drop (m: mty) (n: nat) (vc vx vf kn ku: val) : expr :=
    let k := kdrop2 vx vf kn ku in
    (pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool true));;
     case: GetDiscr m (pctx_expr (PHole (𝔅:=enumₛ EL El)) vx) of
       [ if: vc then
           pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool false));;
           let: "y" := !ᵐ{ty_mty boxt} (pctx_vexpr (POwn n KL) vx) in jump: k []
         else jump: k [];
         jump: k [] ])%E.

  Lemma match_drop_type ϝ n (vc vx vf kn ku: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved et; vf ◁ₗown{1} OfTy bool_ty] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vf ◁ₗown{1} OfTy bool_ty; vx ◁ₗown{n} OfTy et; vc ◁ᵥ bool_ty]
        (match_drop (syn_mty (enumₛ EL El)) n vc vx vf kn ku)
        (λ post '-[_; _; _], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /match_drop.
    apply typed_body_dflag_new. intros φ.
    set Tf := λ _: vec val 0, +[vx ◁ₗown{n} Moved et; of_val vf ◁ᵇ{φ, true} None].
    set Tk := λ _: vec val 0, +[vx ◁ₗown{n} SumAnyLty EL (lts φ); of_val vf ◁ᵇ{φ, true} None].
    (* The continuations after the drop: the flag is abandoned. *)
    iApply (type_cont_val [] (jump: kn [])%E Tf ret_u [ϝ ⊑ₗ []] I (Closed0:=kj_closed kn));
      last first.
    { iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e.
      tyapply typed_body_impl; last first.
      { tyapply (typed_body_tctx_incl _ _ _ (T' [#])).
        { apply tctx_incl_tail, tctx_dflag_abandon. }
        tyexact (type_jump_ctx T' kn [] [#]). by apply elem_of_list_here. }
      by intros post [? [? []]] mask π. }
    iApply (type_cont_val [] (jump: ku [])%E Tf ret_u [ϝ ⊑ₗ []] I (Closed0:=kj_closed ku));
      last first.
    { iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e.
      tyapply typed_body_impl; last first.
      { tyapply (typed_body_tctx_incl _ _ _ (T' [#])).
        { apply tctx_incl_tail, tctx_dflag_abandon. }
        tyexact (type_jump_ctx T' ku [] [#]).
        by apply elem_of_list_further, elem_of_list_further, elem_of_list_here. }
      by intros post [? [? []]] mask π. }
    (* The drop of [e]. *)
    iApply (type_cont_val [] (elaborated_drop (tree2 vf) vx (kj kn) (kj ku)) Tk ret_u [ϝ ⊑ₗ []] I
      (Closed0:=kdrop2_closed vx vf kn ku)); last first.
    { iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e.
      tyapply typed_body_impl; last first.
      { tyexact (type_elaborated_drop_flags [] [ϝ ⊑ₗ []] [] ϝ _ vx n [(vf, φ)]
          (SumAnyLty EL (lts φ)) (tree2 vf) +[] (kj kn) (kj ku) ret_u ret_u).
        - solve_typing.
        - apply lctx_ictx_alive_nil. solve_typing.
        - apply tree2_ok.
        - by apply elem_of_list_further, elem_of_list_here.
        - intros _. by apply elem_of_list_here. }
      intros post [x [f []]] mask π Hπ y. by split. }
    tyapply typed_body_impl; last first.
    { tyapply type_seq.
      { ex_closed. }
      { apply (type_dflag_write_instr _ _ _ vf φ None true). }
      { solve_typing. } { reflexivity. }
      tyapply (typed_body_tctx_incl _ _ _ +[vx ◁ₗown{n} OfTy et; vf ◁ᵇ{φ} true; vc ◁ᵥ bool_ty]).
      { apply tctx_incl_swap. }
      iApply (type_case_vplace_deep _ _ _ _ vx (POwn n PHole) tyl +[vf ◁ᵇ{φ} true; vc ◁ᵥ bool_ty] _ _ -[_; _]); [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* Left(p) *)
        tyapply typed_body_tctx_incl.
        { exact (tctx_incl_head _ _ _ _ _ _
            (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[boxt; i32t])). }
        cbn [plookup]. iApply (type_if_val vc). { solve_typing. }
        + (* c: p.0 is moved out *)
          tyapply type_seq.
          { ex_closed. }
          { apply (type_dflag_write_instr _ _ _ vf φ (Some true) false). }
          { solve_typing. } { reflexivity. }
          tyapply type_let.
          { apply (type_move_place_instr _ _ _ vx (POwn n KL) boxt). }
          { solve_typing. } { reflexivity. }
          iIntros (vy). rewrite /subst' is_closed_nil_subst; [|ex_closed].
          tyapply (typed_body_tctx_incl _ _ _
            +[vy ◁ᵥ boxt; vf ◁ᵇ{φ, true} None; vx ◁ₗown{n} pctx_plug PHole (SumAnyLty EL (lts φ))]).
          { apply tctx_incl_tail. eapply tctx_incl_trans; [apply tctx_incl_swap|].
            eapply tctx_incl_trans;
              [apply (tctx_maybe_moved_intro_moved _ _ vf φ vx n KL boxt); apply wf_to_KL|].
            eapply tctx_incl_trans; [apply tctx_dflag_link_tail|].
            apply tctx_incl_tail, (tctx_oplace_sum_sumany _ _ vx n PHole tyl 0%fin (lts φ)).
            - reflexivity.
            - apply lts_wf_to.
            - exact (lts_nrc φ 0%fin). }
          tyexact type_jump.
          { by apply elem_of_list_here. }
          { rewrite /Tk. solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. }
        + (* not c: p.0 is kept *)
          tyapply (typed_body_tctx_incl _ _ _
            +[vf ◁ᵇ{φ, true} None; vx ◁ₗown{n} pctx_plug PHole (SumAnyLty EL (lts φ))]).
          { eapply tctx_incl_trans; [apply tctx_incl_swap|].
            eapply tctx_incl_trans;
              [apply (tctx_maybe_moved_intro_init _ _ vf φ vx n KL boxt); apply wf_to_KL|].
            eapply tctx_incl_trans; [apply tctx_dflag_link_tail|].
            apply tctx_incl_tail, (tctx_oplace_sum_sumany _ _ vx n PHole tyl 0%fin (lts φ)).
            - reflexivity.
            - apply lts_wf_to.
            - exact (lts_nrc φ 0%fin). }
          tyexact type_jump.
          { by apply elem_of_list_here. }
          { rewrite /Tk. solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. }
      - (* Right(_): the flag gives up half of its token *)
        tyapply (typed_body_tctx_incl _ _ _
          +[vx ◁ₗown{n} pctx_plug PHole (SumAnyLty EL (lts φ)); vf ◁ᵇ{φ, true} None;
            vc ◁ᵥ bool_ty]).
        { eapply tctx_incl_trans;
            [exact (tctx_incl_head _ _ _ _ _ _
              (tctx_oplace_sum_sumany _ _ vx n PHole tyl 1%fin (lts φ) eq_refl
                (lts_wf_to φ n 1%fin) (lts_nrc φ 1%fin)))|].
          apply tctx_incl_tail.
          exact (tctx_incl_head _ _ _ _ _ _ (tctx_dflag_weaken _ _ vf φ false true _ None
            (or_introl eq_refl) (or_introl eq_refl))). }
        tyexact type_jump.
        { by apply elem_of_list_here. }
        { rewrite /Tk. solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. } }
    intros post [xf [[[[l bs] x0] ζm] [c []]]] mask π Hπ. rewrite /trans_upper /trans_tail /=.
    destruct x0 as [a|[a|[]]]; simpl; by destruct c.
  Qed.
End maybe_moved_examples.
