From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor bool
  place_own drop_box elaborated_drop drop_flag.
From lrust.typing Require Import tyapply minirust_ops.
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
  the function. *)

Section maybe_moved_p3.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition boxt := box_ty i32t.

  Local Definition ret_u {𝔄 𝔅} : predl_trans' [𝔄; 𝔅] unitₛ := λ post '-[_; _], post ().

  (** The flag of a local. *)
  Local Notation Kf := (POwn 1 (PHole (𝔅:=boolₛ))).

  Local Ltac ex_closed := rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val);
    try (apply is_closed_nil_weaken; apply pctx_vexpr_closed, is_closed_of_val).

  (** The continuations: a jump to [k], the drop of [x]. *)
  Local Lemma kj_closed (k: val) : Closed [] (jump: k [])%E.
  Proof. rewrite /Closed /=. repeat (apply andb_True; split); try done. apply is_closed_of_val. Qed.
  Local Definition kj (k: val) : val := @RecV BAnon [] (jump: k [])%E (kj_closed k).

  (** The drop of [x]: if its flag is set, the box is dropped by its drop glue. *)
  Local Definition tree (vf: val) : edt (boxₛ (intₛ i32)) :=
    ECond vf (EStatic true (drop_box_forget_fn i32t)).

  Local Lemma edrop_tree_eq (vx vf kn ku: val) :
    elaborated_drop (tree vf) vx kn ku =
      (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr Kf vf)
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
    (pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool true));;
     if: vc then
       pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool false));;
       let: "y" := !ᵐ{ty_mty boxt} (pctx_vexpr (POwn n (PHole (𝔅:=boxₛ (intₛ i32)))) vx) in jump: k []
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
        tylet (apply (type_move_place_instr _ _ _ vx (POwn n PHole) boxt); solve_typing).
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
End maybe_moved_p3.
