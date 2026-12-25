From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor bool
  place_own place_sum place_sum_any drop_box elaborated_drop drop_flag.
From lrust.typing Require Import tyapply minirust_ops place_deep.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Drop flags at a continuation typed at several signatures

- [cond_drop_sigs_type]: [fn ex1(c: bool) { let x = Box::new(1); if c { drop(x) } }], the
  program of [cond_drop_type] ([examples/maybe_moved.v]): the drop flag [f] of [x] is set when
  [x] is initialized and cleared when it is moved out. The end of the scope is a continuation
  typed at two signatures: [x] moved out with [f] known to be [false], and [x] initialized with
  [f] known to be [true]. Its elaborated drop tests the flag ([ECond]); in each signature only
  the live branch of the test is typed ([type_if_dflag_known]): the drop of the box, or the
  jump past it. The flag is then abandoned (a bool local again) before the continuations of
  the function.
- [match_drop_sigs_type]: [e: Either<(Box<i32>, i32), i32>] (at a tagged layout),
  [match e { Left(p) => { if c { drop(p.0) } }, Right(_) => {} }], the program of
  [match_drop_type] ([examples/maybe_moved.v]). The end of the match is a continuation typed
  at three signatures: [Left] with the box moved out and [f] known to be [false], [Left] with
  the box initialized and [f] known to be [true], and [Right] (the payload whole, [f] known to
  be [true]). The elaborated drop of [e] switches on the variant; at each signature only the
  branch of its variant is typed ([edt_ok_enum_known]), at [Left] with the test of the known
  flag ([edt_ok_cond_known_false], [edt_ok_cond_known_true]; [type_elaborated_drop_known]).
  The flag stays unlinked; the continuations after the drop have a signature per value of
  the flag. *)

Section maybe_moved_p3.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition boxt := box_ty i32t.

  Local Definition ret_u {𝔄 𝔅} : predl_trans' [𝔄; 𝔅] unitₛ := λ post '-[_; _], post ().

  Local Ltac ex_closed := rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val).

  (** The continuations: a jump to [k], the drop of [x]. *)
  Local Lemma kj_closed (k: val) : Closed [] (jump: k [])%E.
  Proof. rewrite /Closed /=. repeat (apply andb_True; split); try done. apply is_closed_of_val. Qed.
  Local Definition kj (k: val) : val := @RecV BAnon [] (jump: k [])%E (kj_closed k).

  (** The drop of [x]: if its flag is set, the box is dropped by its drop glue. *)
  Local Definition tree (vf: val) : edt (boxₛ (intₛ i32)) :=
    ECond vf (EStatic true (drop_box_forget_fn i32t)).

  Local Lemma edrop_tree_eq (vx vf kn ku: val) :
    elaborated_drop (tree vf) vx kn ku =
      (if: !ᶜ{syn_mty boolₛ} (pe_addr (PEAt vf))
       then elaborated_drop (𝔄:=boxₛ (intₛ i32)) (EStatic true (drop_box_forget_fn i32t)) vx kn ku
       else jump: kn [])%E.
  Proof. done. Qed.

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

  Definition cond_drop_sigs (n: nat) (vc vx vf kn ku: val) : expr :=
    let k := kdrop vx vf kn ku in
    (pe_addr (PEAt vf) <-{syn_mty boolₛ} (MLitV (VBool true));;
     if: vc then
       pe_addr (PEAt vf) <-{syn_mty boolₛ} (MLitV (VBool false));;
       let: "y" := !ᵐ{ty_mty boxt} (pe_addr (PEAt vx)) in jump: k []
     else jump: k [])%E.

  Lemma cond_drop_sigs_type ϝ n (vc vx vf kn ku: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved boxt; vf ◁ₗown{1} OfTy bool_ty] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vf ◁ₗown{1} OfTy bool_ty; vx ◁ₗown{n} OfTy boxt; vc ◁ᵥ bool_ty]
        (cond_drop_sigs n vc vx vf kn ku)
        (λ post '-[_; _; _], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /cond_drop_sigs.
    apply typed_body_dflag_new. intros φ.
    set Tf := λ _: vec val 0, +[vx ◁ₗown{n} Moved boxt; of_val vf ◁ᵇ{φ, false} None].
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
    (* The drop of [x], at two signatures: moved out ([f] false), initialized ([f] true). *)
    iApply (type_cont_val_multi [] (elaborated_drop (tree vf) vx (kj kn) (kj ku))
      [CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[of_val vf ◁ᵇ{φ} false; vx ◁ₗown{n} Moved boxt]) ret_u;
       CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[of_val vf ◁ᵇ{φ} true; vx ◁ₗown{n} OfTy boxt]) ret_u]
      (Closed0:=kdrop_closed vx vf kn ku)); last first.
    { simpl. iSplit; [|iSplit; [|done]].
      - (* x moved out: the jump past the drop *)
        iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e. rewrite edrop_tree_eq.
        iApply type_if_dflag_known. simpl.
        tyapply typed_body_impl; last first.
        { tyapply (typed_body_tctx_incl _ _ _ (Tf [#])).
          { eapply tctx_incl_trans; [|apply tctx_incl_swap].
            eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_dflag_weaken; by left. }
          tyexact (type_jump_ctx Tf (kj kn) [] [#]).
          by apply elem_of_list_further, elem_of_list_here. }
        by intros post [? [? []]] mask π.
      - (* x initialized: the drop of the box *)
        iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e. rewrite edrop_tree_eq.
        iApply type_if_dflag_known. simpl.
        tyapply typed_body_impl; last first.
        { tyapply (typed_body_tctx_incl _ _ _
            +[vx ◁ₗown{n} OfTy boxt; of_val vf ◁ᵇ{φ, false} None]).
          { eapply tctx_incl_trans; [|apply tctx_incl_swap].
            eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_dflag_weaken; by left. }
          tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n (OfTy boxt)
            (EStatic true (drop_box_forget_fn i32t)) +[of_val vf ◁ᵇ{φ, false} None]
            (kj kn) (kj ku) ret_u ret_u).
          - solve_typing.
          - apply lctx_ictx_alive_nil. solve_typing.
          - apply edt_ok_static_dangle;
              (apply typed_val_drop_glue_dangle, drop_box_forget_fn_type || apply _).
          - by apply elem_of_list_further, elem_of_list_here.
          - intros _. by apply elem_of_list_here. }
        intros post [x [f []]] mask π Hπ y. by split. }
    tyapply typed_body_impl; last first.
    { tyapply type_seq.
      { apply (type_dflag_write_instr _ _ _ vf φ None true). }
      { solve_typing. } { reflexivity. }
      iApply (type_if_val vc).
      { solve_typing. }
      - (* c: x is moved out *)
        tyapply type_seq.
        { apply (type_dflag_write_instr _ _ _ vf φ (Some true) false). }
        { solve_typing. } { reflexivity. }
        tylet (apply (type_move_place_instr _ _ _ vx (PLocal n PHole) boxt); solve_typing).
        iIntros (vy). rewrite /subst' is_closed_nil_subst; [|ex_closed].
        tyexact (type_jump (𝔅l:=[dflagₛ; oplaceₛ (boxₛ (intₛ i32))])
          (λ _: vec val 0, +[of_val vf ◁ᵇ{φ} false; vx ◁ₗown{n} Moved boxt]) _ _ _ ret_u).
        { apply (elem_of_list_lookup_2 _ 0). reflexivity. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* not c: x is kept *)
        jump_sig 1%nat. }
    intros post [xf [x [c []]]] mask π Hπ. rewrite /trans_upper /trans_tail /=. by destruct c.
  Qed.
  (** ** The same variant in different states *)

  (** An inclusion of the head of a context. *)
  Local Lemma tctx_incl_head {𝔄 𝔅 𝔄l} E L (t: tctx_elt 𝔄) (t': tctx_elt 𝔅) (T: tctx 𝔄l) tr :
    tctx_incl E L +[t] +[t'] tr → tctx_incl E L (t +:: T) (t' +:: T) (trans_upper tr).
  Proof. intros. by apply (tctx_incl_frame_r +[_] +[_]). Qed.

  (* [Either<(Box<i32>, i32), i32>], at the tagged layout. *)
  Local Definition TL := c_layout [ptr_mty MKThin; MInt i32].
  Local Definition t0ₛ := (structₛ TL [boxₛ (intₛ i32); intₛ i32])%ST.
  Local Definition t0 := struct_ty TL +[boxt; i32t].
  Local Definition El : syn_typel := [t0ₛ; intₛ i32].
  Local Definition EL := tagged_layout (syn_mty <$> El).
  Local Definition tyl : typel El := +[t0; i32t].
  Local Definition et := enum_ty EL tyl.
  Local Definition bw : ~~ (boxₛ (intₛ i32)) := (((1%positive, 0%Z), []), 0%Z).
  Local Definition w0 : ~~ t0ₛ := -[bw; 0%Z].
  Local Definition ws : plist (~~) El := -[w0; 0%Z].

  (** The payload at [Left], the box initialized ([true]) or moved out ([false]). *)
  Local Definition ltL (b: bool) : lty t0ₛ :=
    StructLty TL +[if b then OfTy boxt else Moved boxt; OfTy i32t].

  (** The drop of [e]: at variant [Left], the box is dropped if its flag is set. *)
  Local Definition tree2 (vf: val) : edt (enumₛ EL El) :=
    EOpenEnum (EL:=EL) (𝔄l:=El)
      +[EOpenStruct (L:=TL) +[ECond vf (EStatic true (drop_box_forget_fn i32t)); EDead]; EDead].

  Lemma tree2_ok_left E L vf φ b :
    edt_okk E L [] [(vf, φ, b)] (tree2 vf) (SumLty EL tyl 0%fin (ltL b)).
  Proof.
    apply (edt_ok_enum_known _ _ _ (𝔄l:=El) _ _ 0%fin w0); [left; apply discr_rest_tagged|].
    apply edt_ok_struct. repeat apply edt_oks_cons; try apply edt_oks_nil.
    - destruct b.
      + apply (edt_ok_cond_known_true _ _ _ vf φ); [by apply elem_of_list_here|].
        apply edt_ok_static_dangle;
          (apply typed_val_drop_glue_dangle, drop_box_forget_fn_type || apply _).
      + apply (edt_ok_cond_known_false _ _ _ vf φ). by apply elem_of_list_here.
    - by apply edt_ok_dead.
  Qed.

  Lemma tree2_ok_right E L vf φ b :
    edt_okk E L [] [(vf, φ, b)] (tree2 vf) (SumLty EL tyl 1%fin (OfTy i32t)).
  Proof.
    apply (edt_ok_enum_known _ _ _ (𝔄l:=El) _ _ 1%fin 0%Z); [left; apply discr_rest_tagged|].
    by apply edt_ok_dead.
  Qed.

  (** The payload context of the box at variant [Left]. *)
  Local Definition KL : pctx (boxₛ (intₛ i32)) (enumₛ EL El) :=
    PSum EL tyl 0%fin w0 (PField TL +[] PHole +[OfTy i32t]).

  (** Its place in the local [e] (at [x]): [e.Left.0]. *)
  Local Notation pl_L x := ((PEAt x) .as[0] .[enum_offset EL El 0]
    .[struct_offset TL [boxₛ (intₛ i32); intₛ i32] 0]).

  Local Lemma kdrop2_closed (vx vf kn ku: val) :
    Closed [] (elaborated_drop (tree2 vf) vx (kj kn) (kj ku)).
  Proof.
    apply edrop_closed; [simpl; apply is_closed_of_val|exact (is_closed_of_val _ (kj kn))|
      intros u [= <-]; exact (is_closed_of_val _ (kj ku))].
  Qed.
  Local Definition kdrop2 (vx vf kn ku: val) : val :=
    @RecV BAnon [] (elaborated_drop (tree2 vf) vx (kj kn) (kj ku)) (kdrop2_closed vx vf kn ku).

  (** After the drop, at either value of the flag: the flag is abandoned before the jump to
      [k]. *)
  Local Lemma kj_body_type ϝ n (vx vf k: val) φ b (C: cctx unitₛ) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved et; vf ◁ₗown{1} OfTy bool_ty] in
    k ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u ∈ C →
    ⊢ typed_body [] [ϝ ⊑ₗ []] I C +[vx ◁ₗown{n} Moved et; of_val vf ◁ᵇ{φ} b] (jump: k [])
        ret_u.
  Proof.
    intros I T' Hk. tyapply typed_body_impl; last first.
    { tyapply (typed_body_tctx_incl _ _ _ (T' [#])).
      { apply tctx_incl_tail, tctx_dflag_abandon. }
      by tyexact (type_jump_ctx T' k [] [#]). }
    by intros post [? [? []]] mask π.
  Qed.

  (** The drop of [e] at a signature: [lt] at a known variant, the known flags [Fk]. *)
  Local Ltac drop_sig Fk lt ok ikn iku :=
    let vl := fresh "vl" in iIntros (vl); inv_vec vl; change (subst_v [] [#] ?e) with e;
    tyapply typed_body_impl; last first;
    [ tyexact (type_elaborated_drop_known _ _ [] _ _ _ _ [] Fk lt _ +[] _ _ ret_u ret_u);
      [ solve_typing
      | apply lctx_ictx_alive_nil; solve_typing
      | apply ok
      | apply (elem_of_list_lookup_2 _ ikn); reflexivity
      | intros _; apply (elem_of_list_lookup_2 _ iku); reflexivity ]
    | intros post [x [f []]] mask π Hπ y; by split ].

  (*
  ```
  let e: Either<(Box<i32>, i32), i32> = …;   // f = true
  match e { Left(p) => { if c { drop(p.0) } }, Right(_) => {} }   // f = false; the move of p.0
  // k: drop(e): at Left, if f { drop(p.0) }
  ```
  *)
  Definition match_drop_sigs (m: mty) (n: nat) (vc vx vf kn ku: val) : expr :=
    let k := kdrop2 vx vf kn ku in
    (pe_addr (PEAt vf) <-{syn_mty boolₛ} (MLitV (VBool true));;
     case: GetDiscr m (pe_addr (PEAt vx)) of
       [ if: vc then
           pe_addr (PEAt vf) <-{syn_mty boolₛ} (MLitV (VBool false));;
           let: "y" := !ᵐ{ty_mty boxt} (pe_addr (pl_L vx)) in jump: k []
         else jump: k [];
         jump: k [] ])%E.

  Lemma match_drop_sigs_type ϝ n (vc vx vf kn ku: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved et; vf ◁ₗown{1} OfTy bool_ty] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vf ◁ₗown{1} OfTy bool_ty; vx ◁ₗown{n} OfTy et; vc ◁ᵥ bool_ty]
        (match_drop_sigs (syn_mty (enumₛ EL El)) n vc vx vf kn ku)
        (λ post '-[_; _; _], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /match_drop_sigs.
    apply typed_body_dflag_new. intros φ.
    set Tf := λ b (_: vec val 0), +[vx ◁ₗown{n} Moved et; of_val vf ◁ᵇ{φ} b].
    (* The continuations after the drop, at the two values of the flag. *)
    iApply (type_cont_val_multi [] (jump: kn [])%E
      [CSig [ϝ ⊑ₗ []] I (Tf false) ret_u; CSig [ϝ ⊑ₗ []] I (Tf true) ret_u]
      (Closed0:=kj_closed kn)); last first.
    { simpl. iSplit; [|iSplit; [|done]]; iIntros (vl); inv_vec vl;
        change (subst_v [] [#] ?e) with e; iApply kj_body_type; by apply elem_of_list_here. }
    iApply (type_cont_val_multi [] (jump: ku [])%E
      [CSig [ϝ ⊑ₗ []] I (Tf false) ret_u; CSig [ϝ ⊑ₗ []] I (Tf true) ret_u]
      (Closed0:=kj_closed ku)); last first.
    { simpl. iSplit; [|iSplit; [|done]]; iIntros (vl); inv_vec vl;
        change (subst_v [] [#] ?e) with e; iApply kj_body_type;
        apply (elem_of_list_lookup_2 _ 3); reflexivity. }
    (* The drop of [e], at three signatures. *)
    iApply (type_cont_val_multi [] (elaborated_drop (tree2 vf) vx (kj kn) (kj ku))
      [CSig [ϝ ⊑ₗ []] I (λ _: vec val 0,
         +[vx ◁ₗown{n} SumLty EL tyl 0%fin (ltL false); of_val vf ◁ᵇ{φ} false]) ret_u;
       CSig [ϝ ⊑ₗ []] I (λ _: vec val 0,
         +[vx ◁ₗown{n} SumLty EL tyl 0%fin (ltL true); of_val vf ◁ᵇ{φ} true]) ret_u;
       CSig [ϝ ⊑ₗ []] I (λ _: vec val 0,
         +[vx ◁ₗown{n} SumLty EL tyl 1%fin (OfTy i32t); of_val vf ◁ᵇ{φ} true]) ret_u]
      (Closed0:=kdrop2_closed vx vf kn ku)); last first.
    { simpl. iSplit; [|iSplit; [|iSplit; [|done]]].
      - (* Left, the box moved out *)
        drop_sig ([(vf, φ, false)]) (SumLty EL tyl 0%fin (ltL false)) tree2_ok_left 2%nat 0%nat.
      - (* Left, the box initialized *)
        drop_sig ([(vf, φ, true)]) (SumLty EL tyl 0%fin (ltL true)) tree2_ok_left 3%nat 1%nat.
      - (* Right *)
        drop_sig ([(vf, φ, true)]) (SumLty EL tyl 1%fin (OfTy i32t)) tree2_ok_right 3%nat 1%nat. }
    tyapply typed_body_impl; last first.
    { tyapply type_seq.
      { apply (type_dflag_write_instr _ _ _ vf φ None true). }
      { solve_typing. } { reflexivity. }
      tyapply (typed_body_tctx_incl _ _ _ +[vx ◁ₗown{n} OfTy et; vf ◁ᵇ{φ} true; vc ◁ᵥ bool_ty]).
      { apply tctx_incl_swap. }
      iApply (type_case_vplace_deep _ _ _ _ vx (PLocal n PHole) tyl +[vf ◁ᵇ{φ} true; vc ◁ᵥ bool_ty] _ _ -[_; _]); [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* Left(p) *)
        tyapply typed_body_tctx_incl.
        { exact (tctx_incl_head _ _ _ _ _ _
            (tctx_unfold_oplace_struct _ _ vx n TL (PSum EL tyl 0%fin w0 PHole) +[boxt; i32t])). }
        cbn [plookup]. iApply (type_if_val vc). { solve_typing. }
        + (* c: p.0 is moved out *)
          tyapply type_seq.
          { apply (type_dflag_write_instr _ _ _ vf φ (Some true) false). }
          { solve_typing. } { reflexivity. }
          tylet (apply (type_move_place_instr _ _ _ vx (PLocal n KL) boxt); solve_typing).
          iIntros (vy). rewrite /subst' is_closed_nil_subst; [|ex_closed].
          jump_sig 0%nat with apply resolve_tctx_just.
        + (* not c: p.0 is kept *)
          jump_sig 1%nat.
      - (* Right(_) *)
        tyapply (typed_body_tctx_incl _ _ _
          +[vx ◁ₗown{n} SumLty EL tyl 1%fin (OfTy i32t); vf ◁ᵇ{φ} true; vc ◁ᵥ bool_ty]).
        { apply tctx_incl_refl. }
        jump_sig 2%nat with apply resolve_tctx_just. }
    intros post [xf [[[[l bs] x0] ζm] [c []]]] mask π Hπ. rewrite /trans_upper /trans_tail /=.
    destruct x0 as [a|[a|[]]]; simpl; by destruct c.
  Qed.
End maybe_moved_p3.
