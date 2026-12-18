From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own uniq_bor bool
  place_own place_puniq place_write drop_box elaborated_drop drop_flag maybe_moved.
From lrust.typing Require Import tyapply place_proj_cases.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Moved on one path, borrowed on the other: a continuation typed at several signatures

- [moved_or_borrowed_type]: [let a = Box::new(1); if c { drop(a) } else { let x = &mut a;
  **x = 5 }]. The continuation [k1] at the join is typed at two signatures: [a] moved out with
  its drop flag [false], or [a] blocked by the borrow [x] with its flag [true]. Its body resolves
  [x] (second signature) and ends the borrow's lifetime; then the two states join into the one
  signature of the drop continuation, with [a] maybe-moved ([MaybeMoved]) and its flag linked.
  The elaborated drop of [a] tests the flag ([ECond]), as in [examples/maybe_moved.v]. The flag
  is then abandoned (a bool local again) before the continuations of the function. *)

Section joins_moved.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition boxt := box_ty i32t.

  Local Definition ret_u {𝔄 𝔅} : predl_trans' [𝔄; 𝔅] unitₛ := λ post '-[_; _], post ().

  (** The flag of a local; the local [a]; the pointee of the box behind [x]. *)
  Local Notation Kf := (POwn 1 (PHole (𝔅:=boolₛ))).
  Local Notation Ka n := (POwn n (PHole (𝔅:=boxₛ i32ₛ))).
  Local Notation Kb κ := (PUniq κ (POwn (ty_bsize i32t) (PHole (𝔅:=i32ₛ)))).

  Local Ltac ex_closed := rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val);
    try (apply is_closed_nil_weaken; first [apply pctx_vexpr_closed, is_closed_of_val
      |apply pctx_vptr_closed, is_closed_of_val]).

  (** The continuations: a jump to [k], the drop of [a]. *)
  Local Lemma kj_closed (k: val) : Closed [] (jump: k [])%E.
  Proof. rewrite /Closed /=. repeat (apply andb_True; split); try done. apply is_closed_of_val. Qed.
  Local Definition kj (k: val) : val := @RecV BAnon [] (jump: k [])%E (kj_closed k).

  (** The drop of [a]: if its flag is set, the box is dropped by its drop glue. *)
  Local Definition tree (vf: val) : edt (boxₛ i32ₛ) :=
    ECond vf (EStatic true (drop_box_forget_fn i32t)).

  Local Lemma kdrop_closed (va vf kn ku: val) :
    Closed [] (elaborated_drop (tree vf) va (kj kn) (kj ku)).
  Proof.
    apply edrop_closed; [simpl; apply is_closed_of_val|exact (is_closed_of_val _ (kj kn))|
      intros u [= <-]; exact (is_closed_of_val _ (kj ku))].
  Qed.
  Local Definition kdrop (va vf kn ku: val) : val :=
    @RecV BAnon [] (elaborated_drop (tree vf) va (kj kn) (kj ku)) (kdrop_closed va vf kn ku).

  Local Lemma wf_to_ex φ n (lt: lty (boxₛ i32ₛ)) :
    lty_wf_to (pctx_pos (Ka n)) lt (MaybeMoved φ boxt).
  Proof. solve_lty_wf_to. Qed.

  (** Forgetting the known value of a linked flag, in front of [T]. *)
  Local Lemma tctx_dflag_link_tail {𝔄l} E L (f: path) φ b (T: tctx 𝔄l) :
    tctx_incl E L (f ◁ᵇ{φ, true} Some b +:: T) (f ◁ᵇ{φ, true} None +:: T) (λ post xl, post xl).
  Proof.
    split; [by intros ????|]. iIntros (G tid [x xl] mask post ?) "_ _ _ _ _ _ $ [F T] Obs".
    iModIntro. iExists (x -:: xl). iFrame "Obs T".
    by iApply (tctx_elt_dflag_weaken with "F"); [right|left].
  Qed.

  (*
  ```
  let a = Box::new(1);         // f = true
  let x;
  if c { drop(a) }             // f = false; the move of a
  else { x = &mut a; **x = 5 }
  // k1: x or the moved-out box; the borrow ends
  // k: if f { drop(a) }, then the scope ends
  ```
  *)
  Definition moved_or_borrowed (n: nat) (vc va vf kn ku: val) : expr :=
    let k := kdrop va vf kn ku in
    (pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool true));;
     Newlft;;
     letcont: "k1" ["r"] := Skip;; Endlft;; jump: k [] in
     if: vc then
       pctx_vexpr Kf vf <-{syn_mty boolₛ} (MLitV (VBool false));;
       let: "y" := !ᵐ{ty_mty boxt} (pctx_vexpr (Ka n) va) in jump: "k1" ["y"]
     else
       let: "x" := &ᵘ (pctx_vptr (Ka n) va) in
       let: "v" := MLit (VInt 5) in
       Skip;;                                   (* x as a place *)
       (Skip;; Skip);;                          (* unfold the box *x *)
       Load Na1Ord MPtr "x" <-{MInt i32} "v";;  (* **x = 5 *)
       (Skip;; Skip);;                          (* fold the box *)
       jump: "k1" ["x"])%E.

  Lemma moved_or_borrowed_type ϝ n (vc va vf kn ku: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[va ◁ₗown{n} Moved boxt; vf ◁ₗown{1} OfTy bool_ty] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vf ◁ₗown{1} OfTy bool_ty; va ◁ₗown{n} OfTy boxt; vc ◁ᵥ bool_ty]
        (moved_or_borrowed n vc va vf kn ku)
        (λ post '-[_; _; _], λ mask π, post () mask π).
  Proof.
    intros I T'. rewrite /moved_or_borrowed.
    apply typed_body_dflag_new. intros φ.
    set Tf := λ _: vec val 0, +[va ◁ₗown{n} Moved boxt; of_val vf ◁ᵇ{φ, true} None].
    set Tk := λ _: vec val 0, +[va ◁ₗown{n} MaybeMoved φ boxt; of_val vf ◁ᵇ{φ, true} None].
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
    (* The drop of [a]: the flag is tested. *)
    iApply (type_cont_val [] (elaborated_drop (tree vf) va (kj kn) (kj ku)) Tk ret_u [ϝ ⊑ₗ []] I
      (Closed0:=kdrop_closed va vf kn ku)); last first.
    { iIntros (vl). inv_vec vl. change (subst_v [] [#] ?e) with e.
      tyapply typed_body_impl; last first.
      { tyexact (type_elaborated_drop_flags [] [ϝ ⊑ₗ []] [] ϝ _ va n [(vf, φ)]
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
      (* The transformer of the rest does not depend on the lifetime [κ] of the borrow. *)
      tyapply (typed_body_impl (𝔅:=unitₛ) _ (λ post (_: plist _ _) mask π, post () mask π));
        last first.
      { tyapply (type_newlft []). { ex_closed. }
        iIntros (κ).
        iApply (type_cont_norec_multi [BNamed "r"]
          [CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
             (λ v: vec val 1, +[vhd v ◁ᵥ boxt; va ◁ₗown{n} Moved boxt; of_val vf ◁ᵇ{φ} false]) _;
           CSig [κ ⊑ₗ []; ϝ ⊑ₗ []] I
             (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} boxt; va ◁ₗown{n} UniqBlocked boxt κ;
                of_val vf ◁ᵇ{φ} true]) _]).
        all: try ex_closed.
        2: { rewrite !big_andL_cons big_andL_nil. iSplit; [|iSplit; [|done]].
          - (* the moved-out box: forgotten; κ ends, nothing is blocked *)
            iIntros (k v). inv_vec v=> vr. cbn [cs_L cs_I cs_Al cs_T cs_tr vhd].
            change (subst' "k1" k (subst_v ["r"] [#vr] ?e)) with (subst "k1" k (subst "r" vr e)).
            rewrite !is_closed_nil_subst; [|ex_closed..]. change (vhd [#vr]) with vr.
            tyseq (apply (type_resolve_val_instr vr boxt); apply resolve_just).
            tyapply (type_endlft _ _ _ _ κ). { solve_typing. } { apply unblock_tctx_just. }
            tyapply (typed_body_tctx_incl _ _ _ +[vf ◁ᵇ{φ, true} None; va ◁ₗown{n} MaybeMoved φ boxt]).
            { eapply tctx_incl_trans; [apply tctx_incl_swap|].
              eapply tctx_incl_trans;
                [apply (tctx_maybe_moved_intro_moved _ _ vf φ va n PHole boxt); apply wf_to_ex|].
              apply tctx_dflag_link_tail. }
            tyexact type_jump.
            { by apply elem_of_list_here. }
            { rewrite /Tk. solve_typing. }
            { apply resolve_tctx_just. }
            { reflexivity. }
          - (* x: resolved; κ ends, a is unblocked *)
            iIntros (k v). inv_vec v=> vr. cbn [cs_L cs_I cs_Al cs_T cs_tr vhd].
            change (subst' "k1" k (subst_v ["r"] [#vr] ?e)) with (subst "k1" k (subst "r" vr e)).
            rewrite !is_closed_nil_subst; [|ex_closed..]. change (vhd [#vr]) with vr.
            tyseq (apply (type_resolve_val_instr vr (&uniq{κ} boxt)); apply uniq_bor.uniq_resolve;
              solve_typing).
            tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
            { apply (unblock_tctx_oplace _ _ _ PHole boxt); [solve_typing|apply unblock_tctx_just]. }
            tyapply (typed_body_tctx_incl _ _ _ +[vf ◁ᵇ{φ, true} None; va ◁ₗown{n} MaybeMoved φ boxt]).
            { eapply tctx_incl_trans; [apply tctx_incl_swap|].
              eapply tctx_incl_trans;
                [apply (tctx_maybe_moved_intro_init _ _ vf φ va n PHole boxt); apply wf_to_ex|].
              apply tctx_dflag_link_tail. }
            tyexact type_jump.
            { by apply elem_of_list_here. }
            { rewrite /Tk. solve_typing. }
            { apply resolve_tctx_just. }
            { reflexivity. } }
        iIntros (k1). simpl_subst.
        tyapply typed_body_impl; last first.
        { iApply (type_if_val vc). { solve_typing. }
        - (* c: a is moved out *)
          tyseq (apply (type_dflag_write_instr _ _ _ vf φ (Some true) false)).
          tylet (apply (type_move_place_instr _ _ _ va (Ka n) boxt); solve_typing).
          iIntros (vy). simpl_subst.
          jump_sig 0%nat.
        - (* not c: x = &mut a; **x = 5 *)
          tylet (apply (type_borrow_place_instr _ _ _ va (Ka n) κ boxt); [done|solve_typing..]).
          iIntros (vx). simpl_subst.
          tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v5). simpl_subst.
          tyseq (apply (type_uniq_to_vplace_instr _ _ _ vx κ boxt)).
          tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vx (PUniq κ PHole) (ty_bsize i32t) i32t);
            [by left|solve_typing]).
          tyseq (eapply (type_write_place_instr _ _ _ vx v5 (Kb κ) (OfTy i32t) i32t);
            [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]).
          tyseq (apply (type_fold_vplace_own_any_instr _ _ _ vx (PUniq κ PHole) (ty_bsize i32t) i32t);
            solve_typing).
          tyapply typed_body_tctx_incl.
          { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
          jump_sig 1%nat. }
        intros post [f [a [c []]]] mask π Hπ.
        destruct c; rewrite /trans_upper /trans_tail /ret_u /=;
          repeat (first [intros [? []]|intro]);
          lazymatch goal with |- (let '-[] := ?x in _) _ _ => by destruct x end. }
      intros post xl mask π H. exact H. }
    intros post [f [a [c []]]] mask π Hπ. by rewrite /trans_upper /trans_tail /=.
  Qed.
End joins_moved.
