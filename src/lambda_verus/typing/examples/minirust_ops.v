From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs bool cont int unit value_ctx minirust_ops function.
From lrust.typing Require Import tyapply ghost.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".
Open Scope Z_scope.

(** * MiniRust's operators and intrinsics ([typing/minirust_ops.v])

[arith] computes [(x + y) * 2 - 1] with MiniRust's unchecked arithmetic: each operation has
the precondition that its result is in the range of [i32] ([type_add_unchecked_instr],
[type_mul_unchecked_instr], [type_sub_unchecked_instr]). [sign] feeds a comparison [x > 0] to
[type_if_val]. [abs] keeps a copy of [x] ([copy_val_tctx_incl]) for the branches after the
comparison [x < 0]. [safe_div] assumes ([type_assume_instr]) a non-zero divisor before a
division ([type_div_instr]). [checked_add] is Rust's checked addition: an overflowing addition
([type_int_ovf_res_instr], [type_int_ovf_flag_instr]) and an abort on overflow
([type_abort]). [byte_sum] is a wrapping addition of bytes cast to [i8] ([type_add_instr],
[type_int_cast_instr]). The typed bodies at the end use the rules of the other operators
([design_docs/minirust-ops.md]): the three-way comparison of Booleans, the tuple of
an overflowing addition, in-bounds offsets and distances of pointers into a box (with the box,
or with a raw pointer and its permission), sizes and alignments, and transmutes. The last
ones ([design_docs/pointer-addresses.md]) use pointers without provenance and the comparisons
of pointers by address: [int_ptr] transmutes an integer to a pointer without provenance
([type_transmute_int_ptr_instr]), compares it with a literal pointer without provenance
([type_ptr_without_prov_instr], [type_ptr_eq_instr]) and gets its address back
([type_expose_instr]); [wptr_eq] compares two wide raw pointers ([type_wptr_eq_instr]). *)

Section minirust_ops_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  (*
  ```
  fn arith(x: i32, y: i32) -> i32 { (x + y) * 2 - 1 }
  ```
  *)
  Definition arith_f : val :=
    fn: ["x"; "y"] :=
      let: "s" := BinOp (IntOp IAddUnchecked i32) "x" "y" in
      let: "two" := #2 in
      let: "d" := BinOp (IntOp IMulUnchecked i32) "s" "two" in
      let: "one" := #1 in
      let: "r" := BinOp (IntOp ISubUnchecked i32) "d" "one" in
      return: ["r"].

  Definition arith_spec : fn_spec [i32ₛ; i32ₛ] i32ₛ () :=
    λ _ post _ '-[x; y], λ mask π,
      int_in_range i32 (x + y) ∧ int_in_range i32 ((x + y) * 2) ∧
      int_in_range i32 ((x + y) * 2 - 1) ∧ post ((x + y) * 2 - 1) mask π.

  Lemma arith_type :
    typed_val arith_f ((fn(∅; i32t, i32t) → i32t) arith_spec) (arith_f, ()).
  Proof.
    unfold arith_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ; i32ₛ] i32ₛ () false ()
      (λ _: (), FP ∅ +[i32t; i32t] i32t AtomicClosed) arith_spec _
      [BNamed "x"; BNamed "y"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx [vy []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_add_unchecked_instr i32 vx vy). } { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v2). simpl_subst.
      tyapply type_let.
      { apply (type_mul_unchecked_instr i32 vs v2). } { solve_typing. } { reflexivity. }
      iIntros (vd). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v1). simpl_subst.
      tyapply type_let.
      { apply (type_sub_unchecked_instr i32 vd v1). } { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      + apply fn_cctx_ret.
      + solve_typing.
      + apply resolve_tctx_nil.
      + reflexivity.
    }
    intros post [x [y []]] mask π. rewrite /fn_spec_opt /arith_spec /=.
    rewrite /trans_upper /trans_tail /=. done.
  Qed.

  (*
  ```
  fn sign(x: i32) -> i32 { if x > 0 { 1 } else { 0 } }
  ```
  *)
  Definition sign_f : val :=
    fn: ["x"] :=
      let: "zero" := #0 in
      let: "c" := "x" > "zero" in
      if: "c" then let: "r" := #1 in return: ["r"]
      else let: "r" := #0 in return: ["r"].

  Definition sign_spec : fn_spec [i32ₛ] i32ₛ () :=
    λ _ post _ '-[x], post (if bool_decide (x > 0) then 1 else 0).

  Lemma sign_type :
    typed_val sign_f ((fn(∅; i32t) → i32t) sign_spec) (sign_f, ()).
  Proof.
    unfold sign_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ] i32ₛ () false ()
      (λ _: (), FP ∅ +[i32t] i32t AtomicClosed) sign_spec _ [BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v0). simpl_subst.
      iApply (type_gt i32 vx v0); [solve_typing|].
      iIntros (vc). simpl_subst.
      iApply (type_if_val _ _ +[]). { solve_typing. }
      - tyapply type_let.
        { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
        { apply tctx_extract_ctx_nil. } { reflexivity. }
        iIntros (vr). simpl_subst. tyexact type_jump.
        + apply fn_cctx_ret.
        + solve_typing.
        + apply resolve_tctx_nil.
        + reflexivity.
      - tyapply type_let.
        { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
        { apply tctx_extract_ctx_nil. } { reflexivity. }
        iIntros (vr). simpl_subst. tyexact type_jump.
        + apply fn_cctx_ret.
        + solve_typing.
        + apply resolve_tctx_nil.
        + reflexivity.
    }
    intros post [x []] mask π. rewrite /fn_spec_opt /sign_spec /=.
    rewrite /trans_upper /trans_tail /=. by case_bool_decide.
  Qed.

  (*
  ```
  fn abs(x: i32) -> i32 { if x < 0 { 0 - x } else { x } }
  ```
  *)
  Definition abs_f : val :=
    fn: ["x"] :=
      let: "zero" := #0 in
      let: "c" := "x" < "zero" in
      if: "c" then let: "z" := #0 in let: "r" := BinOp (IntOp ISubUnchecked i32) "z" "x" in
        return: ["r"]
      else return: ["x"].

  Definition abs_spec : fn_spec [i32ₛ] i32ₛ () :=
    λ _ post _ '-[x], λ mask π,
      if bool_decide (x < 0) then int_in_range i32 (- x) ∧ post (- x) mask π
      else post x mask π.

  Lemma abs_type :
    typed_val abs_f ((fn(∅; i32t) → i32t) abs_spec) (abs_f, ()).
  Proof.
    unfold abs_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ] i32ₛ () false ()
      (λ _: (), FP ∅ +[i32t] i32t AtomicClosed) abs_spec _ [BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* keep a copy of x for the branches *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl i32t). }
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v0). simpl_subst.
      iApply (type_lt i32 vx v0); [solve_typing|].
      iIntros (vc). simpl_subst.
      iApply (type_if_val _ _ +[_]). { solve_typing. }
      - tyapply type_let.
        { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyapply type_let.
        { apply (type_sub_unchecked_instr i32 vz vx). } { solve_typing. } { reflexivity. }
        iIntros (vr). simpl_subst. tyexact type_jump.
        + apply fn_cctx_ret.
        + solve_typing.
        + apply resolve_tctx_nil.
        + reflexivity.
      - tyexact type_jump.
        + apply fn_cctx_ret.
        + solve_typing.
        + apply resolve_tctx_nil.
        + reflexivity.
    }
    intros post [x []] mask π. rewrite /fn_spec_opt /abs_spec /=.
    rewrite /trans_upper /trans_tail /=. case_bool_decide; [|done]. by rewrite Z.sub_0_l.
  Qed.

  (*
  ```
  fn safe_div(d: i32, n: i32) -> i32 { assume(d != 0); n / d }
  ```
  *)
  Definition safe_div_f : val :=
    fn: ["d"; "n"] :=
      let: "zero" := #0 in
      let: "c" := "d" ≠ "zero" in
      assume "c";;
      let: "r" := BinOp (IntOp IDiv i32) "n" "d" in
      return: ["r"].

  Definition safe_div_spec : fn_spec [i32ₛ; i32ₛ] i32ₛ () :=
    λ _ post _ '-[d; n], λ mask π, d ≠ 0 ∧ int_in_range i32 (n ÷ d) ∧ post (n ÷ d) mask π.

  Lemma safe_div_type :
    typed_val safe_div_f ((fn(∅; i32t, i32t) → i32t) safe_div_spec) (safe_div_f, ()).
  Proof.
    unfold safe_div_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ; i32ₛ] i32ₛ () false ()
      (λ _: (), FP ∅ +[i32t; i32t] i32t AtomicClosed) safe_div_spec _
      [BNamed "d"; BNamed "n"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vd [vn []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* keep a copy of d for the division *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl i32t). }
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v0). simpl_subst.
      tyapply type_let.
      { apply (type_int_ne_instr i32 vd v0). } { solve_typing. } { reflexivity. }
      iIntros (vc). simpl_subst.
      tyapply type_seq.
      { apply (type_assume_instr vc). } { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_div_instr i32 vn vd). } { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      + apply fn_cctx_ret.
      + solve_typing.
      + apply resolve_tctx_nil.
      + reflexivity.
    }
    intros post [d [n []]] mask π. rewrite /fn_spec_opt /safe_div_spec /=.
    rewrite /trans_upper /trans_tail /=. intros (? & ? & ?). split; [by case_bool_decide|].
    done.
  Qed.

  (*
  ```
  fn checked_add(x: i32, y: i32) -> i32 {
      let (r, o) = x.overflowing_add(y); if o { abort() } else { r }
  }
  ```
  *)
  Definition checked_add_f : val :=
    fn: ["x"; "y"] :=
      let: "r" := Proj 0 (BinOp (IntOvfOp OAdd i32) "x" "y") in
      let: "o" := Proj 1 (BinOp (IntOvfOp OAdd i32) "x" "y") in
      if: "o" then Abort else return: ["r"].

  Definition checked_add_spec : fn_spec [i32ₛ; i32ₛ] i32ₛ () :=
    λ _ post _ '-[x; y], λ mask π, int_in_range i32 (x + y) → post (x + y) mask π.

  Lemma checked_add_type :
    typed_val checked_add_f ((fn(∅; i32t, i32t) → i32t) checked_add_spec) (checked_add_f, ()).
  Proof.
    unfold checked_add_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ; i32ₛ] i32ₛ () false ()
      (λ _: (), FP ∅ +[i32t; i32t] i32t AtomicClosed) checked_add_spec _
      [BNamed "x"; BNamed "y"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx [vy []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* copies of x and y for the two components *)
      tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply (copy_val_tctx_incl i32t). }
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl i32t). }
      tyapply type_let.
      { apply (type_int_ovf_res_instr OAdd i32 vx vy). } { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply type_let.
      { apply (type_int_ovf_flag_instr OAdd i32 vx vy). } { solve_typing. } { reflexivity. }
      iIntros (vo). simpl_subst.
      iApply (type_if_val _ _ +[_]). { solve_typing. }
      - iApply type_abort.
      - tyexact type_jump.
        + apply fn_cctx_ret.
        + solve_typing.
        + apply resolve_tctx_nil.
        + reflexivity.
    }
    intros post [x [y []]] mask π. rewrite /fn_spec_opt /checked_add_spec /=.
    rewrite /trans_upper /trans_tail /=. intros Hpost.
    case_bool_decide as Hr; [done|].
    rewrite int_wrap_id //. by apply Hpost.
  Qed.

  (*
  ```
  fn byte_sum(x: u8, y: u8) -> i8 { x.wrapping_add(y) as i8 }
  ```
  *)
  Definition byte_sum_f : val :=
    fn: ["x"; "y"] :=
      let: "s" := BinOp (IntOp IAdd u8) "x" "y" in
      let: "r" := UnOp (IntCastOp i8) "s" in
      return: ["r"].

  Definition byte_sum_spec : fn_spec [intₛ u8; intₛ u8] (intₛ i8) () :=
    λ _ post _ '-[x; y], post (int_wrap i8 (int_wrap u8 (x + y))).

  Lemma byte_sum_type :
    typed_val byte_sum_f ((fn(∅; int_ty u8, int_ty u8) → int_ty i8) byte_sum_spec) (byte_sum_f, ()).
  Proof.
    unfold byte_sum_f. unlock.
    opose proof (@type_fn _ _ _ [intₛ u8; intₛ u8] (intₛ i8) () false ()
      (λ _: (), FP ∅ +[int_ty u8; int_ty u8] (int_ty i8) AtomicClosed) byte_sum_spec _
      [BNamed "x"; BNamed "y"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx [vy []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_add_instr u8 vx vy). } { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      tyapply type_let.
      { apply (type_int_cast_instr u8 i8 vs). rewrite /i8 /=. lia. } { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      + apply fn_cctx_ret.
      + solve_typing.
      + apply resolve_tctx_nil.
      + reflexivity.
    }
    intros post [x [y []]] mask π. rewrite /fn_spec_opt /byte_sum_spec /=.
    rewrite /trans_upper /trans_tail /=. done.
  Qed.

  (** ** Examples of the rules of the other operators ([design_docs/minirust-ops.md]), as typed bodies
      with a return continuation [k] of one value. *)
  Local Definition ret1 {𝔄} : predl_trans' [𝔄] (Π! [𝔄]) := λ post '-[x], post -[x].

  (*
  ```
  fn bool_cmp(a: bool, b: bool) -> i8 { a.cmp(&b) as i8 }
  ```
  *)
  Definition bool_cmp : expr := (
    let: "c" := BinOp CmpOp "a" "b" in
    jump: "return" ["c"])%E.

  Lemma bool_cmp_type ϝ (k va vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty i8] } ret1]
        +[va ◁ᵥ bool_ty; vb ◁ᵥ bool_ty]
        (subst "return" k (subst "a" va (subst "b" vb bool_cmp)))
        (λ post '-[a; b], λ mask π,
          post -[if a then (if b then 0 else 1) else (if b then -1 else 0)] mask π).
  Proof.
    rewrite /bool_cmp. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_bool_cmp_instr va vb). } { solve_typing. } { reflexivity. }
      iIntros (c). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [a [b []]] mask π. rewrite /trans_upper /trans_tail /ret1 /=.
    by destruct a, b.
  Qed.

  (*
  ```
  fn ovf_pair(x: i32, y: i32) -> (i32, bool) { x.overflowing_add(y) }
  ```
  *)
  Local Definition OL := c_layout [MInt i32; MBool].
  Local Definition Ot := struct_ty OL +[i32t; bool_ty].

  Definition ovf_pair : expr := (
    let: "r" := BinOp (IntOvfOp OAdd i32) "x" "y" in
    jump: "return" ["r"])%E.

  Lemma ovf_pair_type ϝ (k vx vy: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ Ot] } ret1]
        +[vx ◁ᵥ i32t; vy ◁ᵥ i32t]
        (subst "return" k (subst "x" vx (subst "y" vy ovf_pair)))
        (λ post '-[x; y], λ mask π,
          post -[-[int_wrap i32 (x + y); bool_decide (¬ int_in_range i32 (x + y))]] mask π).
  Proof.
    rewrite /ovf_pair. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_int_ovf_instr OAdd i32 OL vx vy). } { solve_typing. } { reflexivity. }
      iIntros (r). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [x [y []]] mask π. rewrite /trans_upper /trans_tail /ret1 /=. done.
  Qed.

  (*
  ```
  fn box_span(b: Box<i32>) -> isize {
      let s = b.as_ptr().offset(0); let e = b.as_ptr().offset(4);  // in bounds
      unsafe { e.offset_from(s) }                                   // 4
  }
  ```
  *)
  Definition box_span : expr := (
    let: "z" := #0 in
    let: "s" := BinOp OffsetInbOp "b" "z" in
    let: "four" := #4 in
    let: "e" := BinOp OffsetInbOp "b" "four" in
    let: "d" := BinOp (OffsetFromOp true true) "e" "s" in
    jump: "return" ["d"])%E.

  Lemma box_span_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty isize] } ret1]
        +[vb ◁ᵥ own_ty 4 i32t]
        (subst "return" k (subst "b" vb box_span))
        (λ post _, λ mask π, post -[4] mask π).
  Proof.
    rewrite /box_span. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_val_int_instr isize). apply int_in_range_small; [apply PTR_SIZE_pos|lia]. }
      { solve_typing. } { reflexivity. }
      iIntros (z). simpl_subst.
      tyapply type_let.
      { apply (type_offset_inb_own_instr 4 i32t vb z). } { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr isize). apply int_in_range_small; [apply PTR_SIZE_pos|lia]. }
      { solve_typing. } { reflexivity. }
      iIntros (four). simpl_subst.
      tyapply type_let.
      { apply (type_offset_inb_own_instr 4 i32t vb four). } { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      tyapply type_let.
      { apply (type_offset_from_inb_own_instr 4 i32t true ve vs vb). }
      { solve_typing. } { reflexivity. }
      iIntros (d). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    }
    intros post [[[l bs] x] []] mask π. rewrite /trans_upper /trans_tail /ret1 /loc_in_range /=.
    intros Hpost. split; [lia|]. split; [lia|].
    replace (l.2 + 4 - (l.2 + 0)) with 4 by lia.
    split_and!; [done|lia|lia|done|lia|lia| |intros; lia|done].
    apply int_in_range_small; [apply PTR_SIZE_pos|lia].
  Qed.

  (*
  ```
  fn raw_span(b: Box<i32>) -> isize {
      let (p, perm) = b.into_raw();                    // p: *const i32, perm: PointsTo<i32>
      let e = p.offset(4); unsafe { e.offset_from(p) } // 4
  }
  ```
  *)
  Definition raw_span : expr := (
    let: "perm" := GhostOp in
    let: "four" := #4 in
    let: "e" := BinOp OffsetInbOp "b" "four" in
    let: "d" := BinOp (OffsetFromOp true false) "e" "b" in
    jump: "return" ["d"])%E.

  Lemma raw_span_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty isize] } ret1]
        +[vb ◁ᵥ own_ty 4 i32t]
        (subst "return" k (subst "b" vb raw_span))
        (λ post _, λ mask π, post -[4] mask π).
  Proof.
    rewrite /raw_span /GhostOp. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (typed_pptr_from_own vb i32t). } { solve_typing. } { reflexivity. }
      iIntros (perm). simpl_subst.
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl ptr_ty). }
      tyapply type_let.
      { apply (type_val_int_instr isize). apply int_in_range_small; [apply PTR_SIZE_pos|lia]. }
      { solve_typing. } { reflexivity. }
      iIntros (four). simpl_subst.
      tyapply type_let.
      { apply (type_offset_inb_perm_instr i32t vb four perm). } { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      tyapply type_let.
      { apply (type_offset_from_inb_perm_instr i32t false ve vb perm). }
      { solve_typing. } { reflexivity. }
      iIntros (d). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    }
    intros post [[[l bs] x] []] mask π. rewrite /trans_upper /trans_tail /ret1 /loc_in_range /=.
    intros Hpost. replace (l.2 + 4 - l.2) with 4 by lia.
    split_and!; [done|lia|lia|done|lia|lia|done|lia|lia|done|lia|lia| |done|done].
    apply int_in_range_small; [apply PTR_SIZE_pos|lia].
  Qed.

  (*
  ```
  fn layout() -> usize {
      // size_of::<u64>() + align_of::<u64>() + size_of_val::<S>(3)
      // for struct S { h: u32, t: [u16] } (head at 0, tail at 4: 4 + 3 * 2 = 10, aligned: 12)
  }
  ```
  *)
  Local Definition HL := c_layout [MInt u32].

  Definition layout_f : expr := (
    let: "u" := MkTuple [] in
    let: "sz" := UnOp (SizeOfOp (LSSized 8 8)) "u" in
    let: "u'" := MkTuple [] in
    let: "al" := UnOp (AlignOfOp (LSSized 8 8)) "u'" in
    let: "n" := #3 in
    let: "tl" := UnOp (SizeOfOp (LSTail HL (LSSlice 2 2))) "n" in
    let: "a" := BinOp (IntOp IAdd usize) "sz" "al" in
    let: "r" := BinOp (IntOp IAdd usize) "a" "tl" in
    jump: "return" ["r"])%E.

  Lemma layout_f_type ϝ (k: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret1]
        +[] (subst "return" k layout_f) (λ post _, λ mask π, post -[28] mask π).
  Proof.
    rewrite /layout_f. simpl_subst.
    have Hr8 : int_in_range usize 8 by apply int_in_range_small; [apply PTR_SIZE_pos|lia].
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply type_val_unit_instr. } { solve_typing. } { reflexivity. }
      iIntros (u). simpl_subst.
      tyapply type_let. { by apply (type_size_of_sized_instr 8 8 u). }
      { solve_typing. } { reflexivity. }
      iIntros (sz). simpl_subst.
      tyapply type_let. { apply type_val_unit_instr. } { solve_typing. } { reflexivity. }
      iIntros (u'). simpl_subst.
      tyapply type_let. { by apply (type_align_of_sized_instr 8 8 u'). }
      { solve_typing. } { reflexivity. }
      iIntros (al). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr usize). apply int_in_range_small; [apply PTR_SIZE_pos|lia]. }
      { solve_typing. } { reflexivity. }
      iIntros (n). simpl_subst.
      tyapply type_let. { apply (type_size_of_tail_instr HL (LSSlice 2 2) n). }
      { solve_typing. } { reflexivity. }
      iIntros (tl). simpl_subst.
      tyapply type_let. { apply (type_add_instr usize sz al). } { solve_typing. } { reflexivity. }
      iIntros (a). simpl_subst.
      tyapply type_let. { apply (type_add_instr usize a tl). } { solve_typing. } { reflexivity. }
      iIntros (r). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [] mask π. rewrite /trans_upper /trans_tail /ret1 /=. intros Hpost.
    have Hs : ∀ z, 0 ≤ z < 128 → int_in_range usize z.
    { intros. apply int_in_range_small; [apply PTR_SIZE_pos|lia]. }
    exists 12%nat, 4%nat. split; [by vm_compute|]. split; [apply Hs; lia|].
    rewrite (int_wrap_id usize (Z.of_nat 8 + Z.of_nat 8)); [|apply Hs; lia].
    rewrite (int_wrap_id usize (Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 12)); [|apply Hs; lia].
    exact Hpost.
  Qed.

  (*
  ```
  fn transmutes(b: bool, p: *const i32) -> (bool, usize) {  // (b, p.addr())
      (transmute::<u8, bool>(transmute::<bool, u8>(b)), transmute::<*const i32, usize>(p))
  }
  ```
  *)
  Definition transmutes : expr := (
    let: "x" := UnOp (TransmuteOp MBool (MInt u8)) "b" in
    let: "b'" := UnOp (TransmuteOp (MInt u8) MBool) "x" in
    let: "a" := UnOp (TransmuteOp MPtr (MInt usize)) "p" in
    jump: "return" ["b'"; "a"])%E.

  Local Definition ret2 {𝔄 𝔅} : predl_trans' [𝔄; 𝔅] (Π! [𝔄; 𝔅]) :=
    λ post '-[x; y], post -[x; y].

  Lemma transmutes_type ϝ (k vb vp: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ bool_ty; vhd (vtl v) ◁ᵥ int_ty usize] } ret2]
        +[vb ◁ᵥ bool_ty; vp ◁ᵥ ptr_ty]
        (subst "return" k (subst "b" vb (subst "p" vp transmutes)))
        (λ post '-[b; l], λ mask π, post -[b; int_wrap usize l.2] mask π).
  Proof.
    rewrite /transmutes. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { by apply (type_transmute_bool_int_instr u8 vb). }
      { solve_typing. } { reflexivity. }
      iIntros (x). simpl_subst.
      tyapply type_let. { by apply (type_transmute_int_bool_instr u8 x). }
      { solve_typing. } { reflexivity. }
      iIntros (b'). simpl_subst.
      tyapply type_let. { by apply (type_transmute_ptr_int_instr usize vp). }
      { solve_typing. } { reflexivity. }
      iIntros (a). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [b [l []]] mask π. rewrite /trans_upper /trans_tail /ret2 /=. intros Hpost.
    split; [by destruct b; auto|]. by destruct b.
  Qed.

  (*
  ```
  fn int_ptr(a: usize) -> (bool, usize) {
      let p = transmute::<usize, *const i32>(a);   // a pointer without provenance
      (p == without_provenance(8), p.addr())
  }
  ```
  *)
  Definition int_ptr : expr := (
    let: "p" := UnOp (TransmuteOp (MInt usize) MPtr) "a" in
    let: "q" := MLit (VPtr (addr_ptr 8)) in
    let: "b" := BinOp EqOp "p" "q" in
    let: "r" := UnOp ExposeOp "p" in
    jump: "return" ["b"; "r"])%E.

  Lemma int_ptr_type ϝ (k va: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ bool_ty; vhd (vtl v) ◁ᵥ int_ty usize] } ret2]
        +[va ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va int_ptr))
        (λ post '-[a], λ mask π, (int_wrap usize a ≠ 0 ∧
          post -[bool_decide (int_wrap usize a = 8); int_wrap usize a] mask π)%type).
  Proof.
    rewrite /int_ptr. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { by apply (type_transmute_int_ptr_instr usize va). }
      { solve_typing. } { reflexivity. }
      iIntros (p). simpl_subst.
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl ptr_ty). }
      tyapply type_let.
      { apply (type_ptr_without_prov_instr 8).
        have := int_in_range_small usize 8 PTR_SIZE_pos ltac:(lia).
        rewrite /ptr_valid /ptr_valid_range /int_in_range /=. lia. }
      { solve_typing. } { reflexivity. }
      iIntros (q). simpl_subst.
      tyapply type_let. { apply (type_ptr_eq_instr p q). }
      { solve_typing. } { reflexivity. }
      iIntros (b). simpl_subst.
      tyapply type_let. { apply (type_expose_instr p). }
      { solve_typing. } { reflexivity. }
      iIntros (r). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [a []] mask π. rewrite /trans_upper /trans_tail /ret2 /=. intros [Ha Hpost].
    by split.
  Qed.

  (*
  ```
  fn wptr_eq(p: *const [i32], q: *const [i32]) -> bool { p == q }
  ```
  *)
  Definition wptr_eq : expr := (
    let: "b" := BinOp EqOp "p" "q" in
    jump: "return" ["b"])%E.

  Lemma wptr_eq_type ϝ (k vp vq: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ bool_ty] } ret1]
        +[vp ◁ᵥ rptr_ty MKLen; vq ◁ᵥ rptr_ty MKLen]
        (subst "return" k (subst "p" vp (subst "q" vq wptr_eq)))
        (λ post '-[x; y], post -[bool_decide (x.1.2 = y.1.2 ∧ pm_len x.2 = pm_len y.2)]).
  Proof.
    rewrite /wptr_eq. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply (type_wptr_eq_instr vp vq). }
      { solve_typing. } { reflexivity. }
      iIntros (b). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [x [y []]] mask π. rewrite /trans_upper /trans_tail /ret1 /=. done.
  Qed.
End minirust_ops_examples.
