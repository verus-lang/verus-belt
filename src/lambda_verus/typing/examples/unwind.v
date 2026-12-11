From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs bool cont int unit value_ctx uniq_bor function. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Unwinding ([design_docs/unwinding.md])

[may_panic] may unwind ([fn↯]): it panics ([unwind:], a jump to its unwind continuation)
if its argument is [true]. [catch] (a function that does not unwind) holds a unique
borrow across a call of [may_panic], with an unwind continuation that resolves the borrow
and returns normally ([type_call_unwind]); [propagate] (a function that may unwind)
resolves the borrow and unwinds in turn. *)

Section unwind_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).

  (*
  ```
  fn may_panic(b: bool) { if b { panic!() } }
  ```
  *)
  Definition may_panic_f : val :=
    fn: ["b"] :=
      if: "b" then unwind:
      else let: "r" := MkTuple [] in return: ["r"].

  Definition may_panic_spec : fn_spec [boolₛ] () () :=
    λ _ post post_u '-[b], λ mask π, if b then post_u mask π else post () mask π.

  Lemma may_panic_type :
    typed_val may_panic_f ((fn↯(∅; bool_ty) → ()) may_panic_spec) (may_panic_f, ()).
  Proof.
    unfold may_panic_f. unlock.
    opose proof (@type_fn _ _ _ [boolₛ] () () true ()
      (λ _: (), FP ∅ +[bool_ty] () AtomicClosed) may_panic_spec _ [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vb []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      iApply (type_if_val _ _ +[]). { solve_typing. }
      - (* panic!() *)
        tyexact type_jump.
        + apply fn_cctx_unwind.
        + solve_typing.
        + apply resolve_tctx_nil.
        + reflexivity.
      - tyapply type_let.
        { apply type_val_unit_instr. } { apply tctx_extract_ctx_nil. } { reflexivity. }
        iIntros (r). simpl_subst. tyexact type_jump.
        + apply fn_cctx_ret.
        + solve_typing.
        + apply resolve_tctx_nil.
        + reflexivity.
    }
    intros post [b []] mask π. rewrite /fn_spec_opt /may_panic_spec.
    by destruct b.
  Qed.

  (** The resolution of a unique borrow [m]: its final value is its current value. *)
  Definition uniq_resolved (m: ~~ (uniq_borₛ (intₛ i32))) (π: proph_asn) : Prop :=
    snd (vπ m π) = fst (vπ m π).

  (*
  ```
  fn catch<'a>(x: &'a mut i32, b: bool) -> i32 {
    match catch_unwind(|| may_panic(b)) { Ok(()) => 1, Err(_) => 0 }   // x is resolved on both paths
  }
  ```
  *)
  Definition catch_f : val :=
    fn: ["x"; "b"] :=
      let: "f" := may_panic_f in
      letcont: "k" ["r"] := Skip;; let: "z" := #1 in return: ["z"] in
      letcont: "ku" [] := Skip;; let: "z" := #0 in return: ["z"] in
      call: "f" ["b"] → "k" ⇝ "ku".

  Definition catch_spec : fn_spec [uniq_borₛ (intₛ i32); boolₛ] (intₛ i32) () :=
    λ _ post _ '-[m; b], λ mask π, uniq_resolved m π → post (if b then 0 else 1)%Z mask π.

  Lemma catch_type :
    typed_val catch_f
      ((fn<α>(∅; &uniq{α} i32t, bool_ty) → i32t) catch_spec) (catch_f, ()).
  Proof.
    unfold catch_f. unlock.
    opose proof (@type_fn _ _ _ [uniq_borₛ (intₛ i32); boolₛ] (intₛ i32) () false ()
      (λ α, FP ∅ +[&uniq{α} i32t; bool_ty]%T i32t%T AtomicClosed) catch_spec _
      [BNamed "x"; BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros α ϝ k ku wl. destruct wl as [vx [vb []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply may_panic_type. } { apply tctx_extract_ctx_nil. } { reflexivity. }
      iIntros (vf). simpl_subst.
      (* the return continuation of the call: resolve [x], return [1] *)
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ (); vx ◁ᵥ &uniq{α} i32t])
        (λ (post: pred' (~~ (optionₛ (intₛ i32)))) '-[_; m], λ mask π, uniq_resolved m π → post (Some 1%Z) mask π)%type
        [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)).
      2: { iIntros (kr v). inv_vec v=> vr. simpl_subst.
        tyapply typed_body_impl; last first. {
          tyapply type_seq. { apply (type_resolve_val_instr vx (&uniq{α} i32t)).
            apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          tyapply type_let.
          { by apply (type_val_int_instr i32 1). } { apply tctx_extract_ctx_nil. } { reflexivity. }
          iIntros (vz). simpl_subst. tyexact type_jump.
          + apply fn_cctx_ret.
          + solve_typing.
          + apply resolve_tctx_just.
          + reflexivity. }
        intros post [? [m []]] mask π H. exact H. }
      iIntros (kr). simpl_subst.
      (* the unwind continuation of the call: resolve [x], return [0] *)
      iApply (type_cont_norec []
        (λ _: vec val 0, +[vx ◁ᵥ &uniq{α} i32t])
        (λ (post: pred' (~~ (optionₛ (intₛ i32)))) '-[m], λ mask π, uniq_resolved m π → post (Some 0%Z) mask π)%type
        [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)).
      2: { iIntros (kur v). inv_vec v. simpl_subst.
        tyapply typed_body_impl; last first. {
          tyapply type_seq. { apply (type_resolve_val_instr vx (&uniq{α} i32t)).
            apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          tyapply type_let.
          { by apply (type_val_int_instr i32 0). } { apply tctx_extract_ctx_nil. } { reflexivity. }
          iIntros (vz). simpl_subst. tyexact type_jump.
          + apply elem_of_list_further, fn_cctx_ret.
          + solve_typing.
          + apply resolve_tctx_nil.
          + reflexivity. }
        intros post [m []] mask π H. exact H. }
      iIntros (kur). simpl_subst.
      iApply (type_call_unwind (𝔈l := [unitₛ; uniq_borₛ (intₛ i32)]) (𝔊l := [uniq_borₛ (intₛ i32)])
        () (λ _: (), FP ∅ +[bool_ty] () AtomicClosed)).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      { apply elem_of_list_further, elem_of_list_here. }
      { intros ret. apply tctx_incl_refl. }
      { apply elem_of_list_here. }
      { apply tctx_incl_refl. }
    }
    intros post [m [b []]] mask π. rewrite /fn_spec_opt /catch_spec /may_panic_spec /=.
    rewrite /trans_upper /trans_tail /uniq_resolved /=.
    intros Hpost. destruct b; simpl; intros; by apply Hpost.
  Qed.

  (*
  ```
  fn propagate<'a>(x: &'a mut i32, b: bool) { may_panic(b) }   // x is resolved on both paths
  ```
  *)
  Definition propagate_f : val :=
    fn: ["x"; "b"] :=
      let: "f" := may_panic_f in
      letcont: "k" ["r"] := Skip;; return: ["r"] in
      letcont: "ku" [] := Skip;; unwind: in
      call: "f" ["b"] → "k" ⇝ "ku".

  Definition propagate_spec : fn_spec [uniq_borₛ (intₛ i32); boolₛ] () () :=
    λ _ post post_u '-[m; b], λ mask π,
      uniq_resolved m π → if b then post_u mask π else post () mask π.

  Lemma propagate_type :
    typed_val propagate_f
      ((fn↯<α>(∅; &uniq{α} i32t, bool_ty) → ()) propagate_spec) (propagate_f, ()).
  Proof.
    unfold propagate_f. unlock.
    opose proof (@type_fn _ _ _ [uniq_borₛ (intₛ i32); boolₛ] () () true ()
      (λ α, FP ∅ +[&uniq{α} i32t; bool_ty]%T ()%T AtomicClosed) propagate_spec _
      [BNamed "x"; BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros α ϝ k ku wl. destruct wl as [vx [vb []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply may_panic_type. } { apply tctx_extract_ctx_nil. } { reflexivity. }
      iIntros (vf). simpl_subst.
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ (); vx ◁ᵥ &uniq{α} i32t])
        (λ (post: pred' (~~ (optionₛ ()))) '-[_; m], λ mask π, uniq_resolved m π → post (Some tt) mask π)%type
        [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)).
      2: { iIntros (kr v). inv_vec v=> vr. simpl_subst.
        tyapply typed_body_impl; last first. {
          tyapply type_seq. { apply (type_resolve_val_instr vx (&uniq{α} i32t)).
            apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          tyexact type_jump.
          + apply fn_cctx_ret.
          + solve_typing.
          + apply resolve_tctx_nil.
          + reflexivity. }
        intros post [[] [m []]] mask π H. exact H. }
      iIntros (kr). simpl_subst.
      (* the unwind continuation of the call: resolve [x], and unwind *)
      iApply (type_cont_norec []
        (λ _: vec val 0, +[vx ◁ᵥ &uniq{α} i32t])
        (λ (post: pred' (~~ (optionₛ ()))) '-[m], λ mask π, uniq_resolved m π → post None mask π)%type
        [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)).
      2: { iIntros (kur v). inv_vec v. simpl_subst.
        tyapply typed_body_impl; last first. {
          tyapply type_seq. { apply (type_resolve_val_instr vx (&uniq{α} i32t)).
            apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          tyexact type_jump.
          + apply elem_of_list_further, fn_cctx_unwind.
          + solve_typing.
          + apply resolve_tctx_nil.
          + reflexivity. }
        intros post [m []] mask π H. exact H. }
      iIntros (kur). simpl_subst.
      iApply (type_call_unwind (𝔈l := [unitₛ; uniq_borₛ (intₛ i32)]) (𝔊l := [uniq_borₛ (intₛ i32)])
        () (λ _: (), FP ∅ +[bool_ty] () AtomicClosed)).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      { apply elem_of_list_further, elem_of_list_here. }
      { intros ret. apply tctx_incl_refl. }
      { apply elem_of_list_here. }
      { apply tctx_incl_refl. }
    }
    intros post [m [b []]] mask π. rewrite /fn_spec_opt /propagate_spec /may_panic_spec /=.
    rewrite /trans_upper /trans_tail /uniq_resolved /=.
    intros Hpost. destruct b; simpl; intros; by apply Hpost.
  Qed.
End unwind_examples.
