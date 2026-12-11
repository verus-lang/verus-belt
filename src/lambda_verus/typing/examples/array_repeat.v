From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own array function. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Array repeat ([array_repeat], [typing/array.v])

[[x; 3]] of a [Copy] element ([type_array_repeat_copy_instr]), [[x; 0]] (the value is dropped
without a resolution), and [[b; 1]] of a non-[Copy] element, a box
([type_array_repeat_one_instr]). *)

Section array_repeat_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  (*
  ```
  fn rep3(x: i32) -> [i32; 3] { [x; 3] }
  ```
  *)
  Definition rep3_f : val :=
    fn: ["x"] := let: "a" := array_repeat 3 "x" in return: ["a"].

  Definition rep3_spec : fn_spec [i32ₛ] (arrayₛ 3 i32ₛ) () :=
    λ _ post _ '-[z], post -[z; z; z].

  Lemma rep3_type :
    typed_val rep3_f ((fn(∅; i32t) → array_ty 3 i32t) rep3_spec) (rep3_f, ()).
  Proof.
    unfold rep3_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ] (arrayₛ 3 i32ₛ) () false ()
      (λ _: (), FP ∅ +[i32t] (array_ty 3 i32t) AtomicClosed) rep3_spec _ [BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_array_repeat_copy_instr 3 i32t vx). apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst. tyexact type_jump.
      + apply fn_cctx_ret.
      + solve_typing.
      + apply resolve_tctx_nil.
      + reflexivity.
    }
    intros post [z []] mask π. done.
  Qed.

  (*
  ```
  fn rep0(x: i32) -> [i32; 0] { [x; 0] }
  ```
  *)
  Definition rep0_f : val :=
    fn: ["x"] := let: "a" := array_repeat 0 "x" in return: ["a"].

  Definition rep0_spec : fn_spec [i32ₛ] (arrayₛ 0 i32ₛ) () :=
    λ _ post _ '-[_], post -[].

  Lemma rep0_type :
    typed_val rep0_f ((fn(∅; i32t) → array_ty 0 i32t) rep0_spec) (rep0_f, ()).
  Proof.
    unfold rep0_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ] (arrayₛ 0 i32ₛ) () false ()
      (λ _: (), FP ∅ +[i32t] (array_ty 0 i32t) AtomicClosed) rep0_spec _ [BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_array_repeat_copy_instr 0 i32t vx). apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst. tyexact type_jump.
      + apply fn_cctx_ret.
      + solve_typing.
      + apply resolve_tctx_nil.
      + reflexivity.
    }
    intros post [z []] mask π. done.
  Qed.

  (*
  ```
  fn rep1(b: Box<i32>) -> [Box<i32>; 1] { [b; 1] }
  ```
  *)
  Local Definition boxt := own_ty 4 i32t.
  Local Definition bxₛ := boxₛ i32ₛ.

  Definition rep1_f : val :=
    fn: ["b"] := let: "a" := array_repeat 1 "b" in return: ["a"].

  Definition rep1_spec : fn_spec [bxₛ] (arrayₛ 1 bxₛ) () :=
    λ _ post _ '-[b], post -[b].

  Lemma rep1_type :
    typed_val rep1_f ((fn(∅; boxt) → array_ty 1 boxt) rep1_spec) (rep1_f, ()).
  Proof.
    unfold rep1_f. unlock.
    opose proof (@type_fn _ _ _ [bxₛ] (arrayₛ 1 bxₛ) () false ()
      (λ _: (), FP ∅ +[boxt] (array_ty 1 boxt) AtomicClosed) rep1_spec _ [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vb []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_array_repeat_one_instr boxt vb). }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst. tyexact type_jump.
      + apply fn_cctx_ret.
      + solve_typing.
      + apply resolve_tctx_nil.
      + reflexivity.
    }
    intros post [b []] mask π. done.
  Qed.
End array_repeat_examples.
