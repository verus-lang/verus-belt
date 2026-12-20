From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx uniq_bor
  uniq_util place_own place_puniq place_resolve place_read place_write minirust_ops.
From lrust.typing Require Import tyapply elaborated_drop.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Loops

A loop is a recursive continuation, its head typed by [type_cont_multi] at a list of
signatures; the transformer of a signature is the loop invariant. The body is typed once per
signature (under [□], with the head in the continuation context at every signature), and
[typed_body_impl] shows that the invariant implies the transformer of the body.
- [count_up_type]: [while i < n { i += 1 }] on values, the counter passed as the argument of
  the head; the result is [max 0 n].
- [bump_to_type]: [while *r < n { *r += 1 }] through [r: &mut i32]; the invariant is the
  specification itself: the final value of [*r] is [max (current) n].
- [last_count_type]: a loop whose head is typed at two signatures, an uninitialized local
  [last] ([Moved]) on entry and initialized on the back edge ([last = i] in the body).

The additions [i + 1] are unchecked: [i < n] and [n] in the range of [i32] show that they do
not overflow. *)

Section loops.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  Local Ltac ex_closed := rewrite /Closed; cbn [is_closed]; repeat (apply andb_True; split);
    try done; try (apply is_closed_of_val);
    try (apply is_closed_nil_weaken; apply pctx_vexpr_closed, is_closed_of_val).

  Local Definition ret_i : predl_trans' [i32ₛ] i32ₛ := λ post '-[a], post a.

  (*
  ```
  let mut i = 0; while i < n { i += 1 } i
  ```
  *)
  Definition count_up (vn kr: val) : expr := (
    letcont: "loop" ["i"] :=
      let: "c" := "i" < vn in
      if: "c" then
        let: "one" := MLit (VInt 1) in
        let: "j" := BinOp (IntOp IAddUnchecked i32) "i" "one" in
        jump: "loop" ["j"]
      else jump: kr ["i"]
    in
    let: "zero" := MLit (VInt 0) in jump: "loop" ["zero"])%E.

  (** The loop invariant: [0 ≤ i ≤ max 0 n]. *)
  Local Definition count_inv : predl_trans' [i32ₛ; i32ₛ] i32ₛ := λ post '-[i; n], λ mask π,
    (int_in_range i32 n ∧ 0 ≤ i ≤ Z.max 0 n ∧ post (Z.max 0 n) mask π)%type.

  Lemma count_up_type ϝ (vn kr: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let Tr := λ v: vec val 1, +[vhd v ◁ᵥ i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kr ◁cont{[ϝ ⊑ₗ []], I, Tr} ret_i]
        +[vn ◁ᵥ i32t] (count_up vn kr)
        (λ post '-[n], λ mask π, (int_in_range i32 n ∧ post (Z.max 0 n) mask π)%type).
  Proof.
    intros I Tr. rewrite /count_up.
    iApply (type_cont_multi [BNamed "i"]
      [CSig [ϝ ⊑ₗ []] I (λ v: vec val 1, +[vhd v ◁ᵥ i32t; vn ◁ᵥ i32t]) count_inv]).
    all: try ex_closed.
    2: { iModIntro. simpl. iSplit; [|done].
      iIntros (k v). inv_vec v=> vi. pe_simpl_subst.
      tyapply typed_body_impl; last first.
      { tyapply typed_body_tctx_incl.
        { eapply tctx_incl_trans; [apply (copy_val_tctx_incl i32t)|].
          eapply (tctx_incl_frame_l +[_] +[_; _] +[_; _]). apply (copy_val_tctx_incl i32t). }
        iApply (type_lt i32 vi vn); [solve_typing|].
        iIntros (vc). pe_simpl_subst.
        iApply (type_if_val vc). { solve_typing. }
        - tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v1). pe_simpl_subst.
          tylet (apply (type_add_unchecked_instr i32 vi v1)).
          iIntros (vj). pe_simpl_subst.
          jump_sig 0%nat.
        - (* the integer n is forgotten *)
          jump_sig 1%nat with apply resolve_tctx_just. }
      intros post [i [n []]] mask π.
      rewrite /count_inv /trans_upper /trans_lower /trans_tail /ret_i /=.
      intros (Hn & Hi & Hp). case_bool_decide.
      - move: Hn. rewrite /int_in_range /=. intros Hn.
        split; [lia|]. split; [done|]. split; [lia|done].
      - by have -> : i = Z.max 0 n by lia. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v0). pe_simpl_subst.
      jump_sig 0%nat. }
    intros post [n []] mask π. rewrite /count_inv /trans_upper /trans_tail /=.
    intros [Hn Hp]. split; [done|]. split; [lia|done].
  Qed.
  Local Definition ret_none : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (*
  ```
  fn bump_to(r: &mut i32, n: i32) { while *r < n { *r += 1 } }
  ```
  *)
  Definition bump_to (vr vn kr: val) : expr := (
    letcont: "loop" [] :=
      Skip;;                                                    (* r as a place *)
      let: "v" := !ᶜ{MInt i32} (pe_addr ((PEVal vr) .*{i32ₛ})) in
      let: "c" := "v" < vn in
      if: "c" then
        let: "one" := MLit (VInt 1) in
        let: "w" := BinOp (IntOp IAddUnchecked i32) "v" "one" in
        pe_addr ((PEVal vr) .*{i32ₛ}) <-{MInt i32} "w";;
        jump: "loop" []
      else Skip;; jump: kr []                                   (* r resolved *)
    in jump: "loop" [])%E.

  (** The specification, also the loop invariant: the final value of [*r] is
      [max (current) n]. *)
  Local Definition bump_inv : predl_trans' [uniq_borₛ i32ₛ; i32ₛ] (Π! []) :=
    λ post '-[r; n], λ mask π,
      (int_in_range i32 n ∧ int_in_range i32 (uniq_bor_current r) ∧
       (uniq_bor_future r π = Z.max (uniq_bor_current r) n → post -[] mask π))%type.

  Lemma bump_to_type ϝ α (vr vn kr: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T0 := λ v: vec val 0, +[] in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I [kr ◁cont{[ϝ ⊑ₗ []], I, T0} ret_none]
        +[vr ◁ᵥ &uniq{α} i32t; vn ◁ᵥ i32t] (bump_to vr vn kr) bump_inv.
  Proof.
    intros I T0. rewrite /bump_to.
    iApply (type_cont_multi []
      [CSig [ϝ ⊑ₗ []] I (λ _: vec val 0, +[vr ◁ᵥ &uniq{α} i32t; vn ◁ᵥ i32t]) bump_inv]).
    all: try ex_closed.
    2: { iModIntro. simpl. iSplit; [|done].
      iIntros (k v). inv_vec v. pe_simpl_subst.
      tyapply typed_body_impl; last first.
      { tyseq (apply (type_uniq_to_vplace_instr _ _ _ vr α i32t)).
        tylet (apply (type_read_place_instr _ _ _ vr (PUniq α PHole) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vv). pe_simpl_subst.
        tyapply typed_body_tctx_incl.
        { eapply tctx_incl_trans; [apply (copy_val_tctx_incl i32t)|].
          eapply (tctx_incl_frame_l +[_] +[_; _] +[_; _; _]). apply (copy_val_tctx_incl i32t). }
        iApply (type_lt i32 vv vn); [solve_typing|].
        iIntros (vc). pe_simpl_subst.
        iApply (type_if_val vc). { solve_typing. }
        - tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v1). pe_simpl_subst.
          tylet (apply (type_add_unchecked_instr i32 vv v1)).
          iIntros (vw). pe_simpl_subst.
          tyseq (eapply (type_write_place_instr _ _ _ vr vw (PUniq α PHole) (OfTy i32t) i32t);
            [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]).
          tyapply typed_body_tctx_incl.
          { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
          jump_sig 0%nat.
        - tyapply typed_body_tctx_incl.
          { eapply (tctx_incl_frame_l +[_; _] +[_; _] +[_]).
            eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
          simpl.
          tyseq (apply (type_resolve_val_instr vr (&uniq{α} i32t)); apply uniq_bor.uniq_resolve;
            solve_typing).
          jump_sig 1%nat with apply resolve_tctx_just. }
      intros post [r [n []]] mask π.
      destruct r as [[[[[l x0] ξi] d] g] idx].
      rewrite /bump_inv /trans_upper /trans_lower /trans_tail /ret_none /=.
      intros (Hn & Hx & Hp). rewrite /uniq_bor_future /= in Hp.
      case_bool_decide as Hlt.
      - split. { move: Hn Hx. rewrite /int_in_range /=. lia. }
        intros _ fb _ d' g' idx'. split; [done|].
        split. { move: Hn Hx. rewrite /int_in_range /=. lia. }
        rewrite /uniq_bor_future /=. rewrite (uniq_prvar_app_irrel (𝔄:=i32ₛ) (x0 + 1) x0 ξi π).
        intros Hf. apply Hp. etrans; [apply Hf|lia].
      - intros _ _ _ Hf. apply Hp. lia. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first. { jump_sig 0%nat. }
    intros post [r [n []]] mask π. by rewrite /trans_tail /=.
  Qed.
  Local Notation Kl := (PLocal 4 (PHole (𝔅:=i32ₛ))).

  (*
  ```
  let mut last;                               // uninitialized
  let mut i = 0; while i < n { last = i; i += 1 } i
  ```
  The loop head has two signatures: [last] uninitialized ([Moved], on entry) and initialized
  (on the back edge).
  *)
  Definition last_count (vn vl kr: val) : expr := (
    letcont: "loop" ["i"] :=
      let: "c" := "i" < vn in
      if: "c" then
        pe_addr (PEAt vl) <-{MInt i32} "i";;
        let: "one" := MLit (VInt 1) in
        let: "j" := BinOp (IntOp IAddUnchecked i32) "i" "one" in
        jump: "loop" ["j"]
      else jump: kr ["i"]
    in
    let: "zero" := MLit (VInt 0) in jump: "loop" ["zero"])%E.

  (** The invariants: on entry, [i = 0]; on the back edge, [0 < i ≤ max 0 n]. *)
  Local Definition last_inv0 {𝔄} : predl_trans' [i32ₛ; i32ₛ; 𝔄] i32ₛ :=
    λ post '-[i; n; _], λ mask π,
      (int_in_range i32 n ∧ i = 0 ∧ post (Z.max 0 n) mask π)%type.
  Local Definition last_inv1 {𝔄} : predl_trans' [i32ₛ; i32ₛ; 𝔄] i32ₛ :=
    λ post '-[i; n; _], λ mask π,
      (int_in_range i32 n ∧ 0 < i ≤ Z.max 0 n ∧ post (Z.max 0 n) mask π)%type.

  Lemma last_count_type ϝ (vn vl kr: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let Tr := λ v: vec val 1, +[vhd v ◁ᵥ i32t] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kr ◁cont{[ϝ ⊑ₗ []], I, Tr} ret_i]
        +[vn ◁ᵥ i32t; vl ◁ₗown{4} Moved i32t] (last_count vn vl kr)
        (λ post '-[n; _], λ mask π, (int_in_range i32 n ∧ post (Z.max 0 n) mask π)%type).
  Proof.
    intros I Tr. rewrite /last_count.
    iApply (type_cont_multi [BNamed "i"]
      [CSig [ϝ ⊑ₗ []] I (λ v: vec val 1,
         +[vhd v ◁ᵥ i32t; vn ◁ᵥ i32t; vl ◁ₗown{4} Moved i32t]) last_inv0;
       CSig [ϝ ⊑ₗ []] I (λ v: vec val 1,
         +[vhd v ◁ᵥ i32t; vn ◁ᵥ i32t; vl ◁ₗown{4} OfTy i32t]) last_inv1]).
    all: try ex_closed.
    2: { iModIntro. simpl. iSplit; [|iSplit; [|done]].
      - iIntros (k v). inv_vec v=> vi. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply typed_body_tctx_incl.
          { eapply tctx_incl_trans; [apply (copy_val_tctx_incl i32t)|].
            eapply tctx_incl_trans; [apply (copy_val_tctx_incl i32t)|].
            eapply (tctx_incl_frame_l +[_; _] +[_; _; _] +[_; _; _]).
            apply (copy_val_tctx_incl i32t). }
          iApply (type_lt i32 vi vn); [solve_typing|].
          iIntros (vc). pe_simpl_subst.
          iApply (type_if_val vc). { solve_typing. }
          - tyseq (eapply (type_write_place_instr _ _ _ vl vi Kl (Moved i32t) i32t);
              [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing]).
            tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
            iIntros (v1). pe_simpl_subst.
            tylet (apply (type_add_unchecked_instr i32 vi v1)).
            iIntros (vj). pe_simpl_subst.
            jump_sig 1%nat.
          - jump_sig 2%nat with apply resolve_tctx_just. }
        intros post [i [n [x []]]] mask π.
        rewrite /last_inv0 /last_inv1 /trans_upper /trans_lower /trans_tail /ret_i /=.
        intros (Hn & -> & Hp). move: (Hn). rewrite /int_in_range /=. intros Hn'.
        case_bool_decide.
        + intros _ fb _. split; [lia|]. split; [done|]. split; [lia|done].
        + have Hm : Z.max 0 n = 0 by lia. by rewrite Hm in Hp.
      - iIntros (k v). inv_vec v=> vi. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply typed_body_tctx_incl.
          { eapply tctx_incl_trans; [apply (copy_val_tctx_incl i32t)|].
            eapply tctx_incl_trans; [apply (copy_val_tctx_incl i32t)|].
            eapply (tctx_incl_frame_l +[_; _] +[_; _; _] +[_; _; _]).
            apply (copy_val_tctx_incl i32t). }
          iApply (type_lt i32 vi vn); [solve_typing|].
          iIntros (vc). pe_simpl_subst.
          iApply (type_if_val vc). { solve_typing. }
          - tyseq (eapply (type_write_place_instr _ _ _ vl vi Kl (OfTy i32t) i32t);
              [by apply pctx_wty_same|apply resolve_just|solve_typing]).
            tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
            iIntros (v1). pe_simpl_subst.
            tylet (apply (type_add_unchecked_instr i32 vi v1)).
            iIntros (vj). pe_simpl_subst.
            jump_sig 1%nat.
          - jump_sig 2%nat with apply resolve_tctx_just. }
        intros post [i [n [x []]]] mask π.
        rewrite /last_inv1 /trans_upper /trans_lower /trans_tail /ret_i /=.
        intros (Hn & Hi & Hp). move: (Hn). rewrite /int_in_range /=. intros Hn'.
        case_bool_decide.
        + intros _ fb _. split; [lia|]. split; [done|]. split; [lia|done].
        + by have -> : i = Z.max 0 n by lia. }
    iIntros (k). pe_simpl_subst.
    tyapply typed_body_impl; last first.
    { tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v0). pe_simpl_subst.
      jump_sig 0%nat. }
    intros post [n [x []]] mask π. rewrite /last_inv0 /trans_upper /trans_tail /=.
    intros [Hn Hp]. done.
  Qed.
End loops.
