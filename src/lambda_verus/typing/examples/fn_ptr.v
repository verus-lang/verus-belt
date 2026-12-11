From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs bool cont int unit value_ctx minirust_ops function fn_ptr own sum place_own place_read place_resolve place_sum.
From lrust.typing Require Import place_deep.
From lrust.typing Require Import tyapply.
From lrust.typing.examples Require Import niche. (* null_niche_bsize, null_niche_align *)
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".
Open Scope Z_scope.

(** * Function pointers ([typing/fn_ptr.v], [design_docs/function-pointers.md])

```
fn inc(x: i32) -> i32 { x.wrapping_add(1) }
fn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
fn main() -> i32 { let p: fn(i32) -> i32 = inc; apply(p, 41) }
```
[inc] has the function type [fz] of "a function from [i32] to [i32] whose behaviour is its
function value [c]" ([fz_spec]). [apply] reads its function pointer ([*ᶠ]) and calls it
([type_letcall_ptr]); its result is [x.2.2 z], the function value of the pointee at [z].
[main] turns [inc] into a function pointer ([type_fn_alloc_instr]) and passes it to [apply];
the result is [42]. [same_ptr] compares a function pointer with a copy of itself
([type_fn_ptr_eq_instr]): [true]. [call_boxed] reads a function pointer out of a box (it is
stored in memory as a pointer, [MPtr]) and calls it; [call_opt] matches on an
[Option<fn(i32) -> i32>] in a box, laid out with the null niche, and calls the function of
[Some]. Only the generic place rules and the rules of [typing/fn_ptr.v] are used. (The
language-level tests of [FnAlloc]/[FnLoad] are in [lang/minirust_tests.v]; [&ᶠ f == &ᶠ f]
is [false] there, [test_fn_alloc_ne].) *)

Section fn_ptr_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation fzₛ := (funₛ i32ₛ i32ₛ).

  Definition fz_spec : fn_spec [i32ₛ] i32ₛ fzₛ :=
    λ c post _ '-[z], λ mask π, post (c z) mask π.
  Notation fz := ((fn(∅; i32t) → i32t)%T fz_spec).

  Definition inc_f : val :=
    fn: ["x"] :=
      let: "one" := #1 in
      let: "r" := BinOp (IntOp IAdd i32) "x" "one" in
      return: ["r"].

  Lemma inc_type : typed_val inc_f fz (inc_f, λ z, int_wrap i32 (z + 1)).
  Proof.
    unfold inc_f. unlock.
    opose proof (@type_fn _ _ _ [i32ₛ] i32ₛ fzₛ false (λ z, int_wrap i32 (z + 1))
      (λ _: (), FP ∅ +[i32t] i32t AtomicClosed) fz_spec _ [BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v1). simpl_subst.
      tyapply type_let.
      { apply (type_add_instr i32 vx v1). } { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [z []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /=. auto.
  Qed.

  Definition apply_f : val :=
    fn: ["f"; "x"] :=
      letcallptr: "r" := "f" ["x"] in
      return: ["r"].

  Definition apply_spec : fn_spec [at_locₛ (exec_funₛ fzₛ); i32ₛ] i32ₛ () :=
    λ _ post _ '-[p; z], λ mask π, post (p.2.2 z) mask π.

  Lemma apply_type :
    typed_val apply_f ((fn(∅; fn_ptr_ty fz, i32t) → i32t) apply_spec) (apply_f, ()).
  Proof.
    unfold apply_f. unlock.
    opose proof (@type_fn _ _ _ [at_locₛ (exec_funₛ fzₛ); i32ₛ] i32ₛ () false ()
      (λ _: (), FP ∅ +[fn_ptr_ty fz; i32t] i32t AtomicClosed) apply_spec _
      [BNamed "f"; BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vf [vx []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      iApply (type_letcall_ptr () (λ _: (), FP ∅ +[i32t] i32t AtomicClosed) fz_spec vf [vx: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [p [z []]] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /fz_spec /=. auto.
  Qed.

  Definition main_f : val :=
    fn: [] :=
      let: "f" := inc_f in
      let: "p" := &ᶠ "f" in
      let: "g" := apply_f in
      let: "x" := #41 in
      letcall: "r" := "g" ["p"; "x"] in
      return: ["r"].

  Definition main_spec : fn_spec [] i32ₛ () := λ _ post _ _, λ mask π, post 42 mask π.

  Lemma main_f_type : typed_val main_f ((fn(∅) → i32t) main_spec) (main_f, ()).
  Proof.
    unfold main_f. unlock.
    opose proof (@type_fn _ _ _ [] i32ₛ () false ()
      (λ _: (), FP ∅ +[] i32t AtomicClosed) main_spec _ [] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply inc_type. } { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      tyapply type_let.
      { apply (type_fn_alloc_instr false (λ _: (), FP ∅ +[i32t] i32t AtomicClosed) fz_spec vf). }
      { solve_typing. } { reflexivity. }
      iIntros (vp). simpl_subst.
      (* the function [inc] is not needed any more *)
      tyapply (typed_body_tctx_incl _ _ _ +[vp ◁ᵥ fn_ptr_ty fz]).
      { apply tctx_incl_tail, tctx_incl_resolve_head. }
      tyapply type_let. { apply apply_type. } { solve_typing. } { reflexivity. }
      iIntros (vg). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      iApply (type_letcall () (λ _: (), FP ∅ +[fn_ptr_ty fz; i32t] i32t AtomicClosed)
        apply_spec vg [vp: expr; vx: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /apply_spec /main_spec /=. auto.
  Qed.

  (*
  ```
  fn same_ptr(p: fn(i32) -> i32) -> bool { let q = p; p == q }
  ```
  A function pointer equals a copy of itself ([copy_val_tctx_incl], [type_fn_ptr_eq_instr]).
  *)
  Definition same_ptr_f : val :=
    fn: ["p"] :=
      let: "b" := "p" = "p" in
      return: ["b"].

  Definition same_ptr_spec : fn_spec [at_locₛ (exec_funₛ fzₛ)] boolₛ () :=
    λ _ post _ '-[p], λ mask π, post true mask π.

  Lemma same_ptr_type :
    typed_val same_ptr_f ((fn(∅; fn_ptr_ty fz) → bool_ty) same_ptr_spec) (same_ptr_f, ()).
  Proof.
    unfold same_ptr_f. unlock.
    opose proof (@type_fn _ _ _ [at_locₛ (exec_funₛ fzₛ)] boolₛ () false ()
      (λ _: (), FP ∅ +[fn_ptr_ty fz] bool_ty AtomicClosed) same_ptr_spec _
      [BNamed "p"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vp []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl (fn_ptr_ty fz) +[] vp). }
      tyapply type_let. { apply (type_fn_ptr_eq_instr fz vp vp). }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [p []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /same_ptr_spec /=.
    rewrite bool_decide_true //.
  Qed.

  (*
  ```
  fn call_boxed(b: Box<fn(i32) -> i32>, x: i32) -> i32 { let f = *b; drop(b); f(x) }
  ```
  A function pointer stored in memory: it is read back from the box (a typed [Load] of
  [MPtr], [type_read_place_instr]), and called.
  *)
  Definition call_boxed_f : val :=
    fn: ["b"; "x"] :=
      let: "f" := !ᶜ{MPtr} "b" in
      (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "b"]);;
      letcallptr: "r" := "f" ["x"] in
      return: ["r"].

  Definition call_boxed_spec :
      fn_spec [boxₛ (at_locₛ (exec_funₛ fzₛ)); i32ₛ] i32ₛ () :=
    λ _ post _ '-[b; z], λ mask π, post (b.2.2.2 z) mask π.

  Lemma call_boxed_type :
    typed_val call_boxed_f
      ((fn(∅; own_ty PTR_SIZE (fn_ptr_ty fz), i32t) → i32t) call_boxed_spec) (call_boxed_f, ()).
  Proof.
    unfold call_boxed_f. unlock.
    opose proof (@type_fn _ _ _ [boxₛ (at_locₛ (exec_funₛ fzₛ)); i32ₛ] i32ₛ () false ()
      (λ _: (), FP ∅ +[own_ty PTR_SIZE (fn_ptr_ty fz); i32t] i32t AtomicClosed) call_boxed_spec _
      [BNamed "b"; BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vb [vx []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vb (POwn PTR_SIZE PHole) (OfTy (fn_ptr_ty fz))
          (fn_ptr_ty fz) static); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE) (OfTy (fn_ptr_ty fz))
          (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      iApply (type_letcall_ptr () (λ _: (), FP ∅ +[i32t] i32t AtomicClosed) fz_spec vf [vx: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [b [z []]] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /fz_spec /call_boxed_spec /=. auto.
  Qed.

  (*
  ```
  fn call_opt(o: Box<Option<fn(i32) -> i32>>, x: i32) -> i32 {
      match *o { None => 0, Some(f) => f(x) }
  }
  ```
  [Option<fn(i32) -> i32>] has the null niche ([null_niche_layout]): [None] is the null
  address. The function pointer is read out of the payload of [Some], and called.
  *)
  Local Definition Ofz : syn_typel := [unitₛ; at_locₛ (exec_funₛ fzₛ)].
  Local Definition optf := (enum_ty null_niche_layout +[(); fn_ptr_ty fz])%T.
  Local Definition optfₛ := (enumₛ null_niche_layout Ofz).

  Definition call_opt : expr := (
    case: (GetDiscr (syn_mty optfₛ) "o") of
    [ (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "o"]);;
      let: "z" := MLit (VInt 0) in
      jump: "return" ["z"];
      let: "f" := !ᶜ{MPtr} ("o" +ₗ #(enum_off null_niche_layout Ofz 1)) in
      (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "o"]);;
      letcallptr: "r" := "f" ["x"] in
      jump: "return" ["r"]])%E.

  Definition ret_z : predl_trans' [i32ₛ] i32ₛ := λ post '-[z], post z.

  Definition call_opt_spec : predl_trans' [boxₛ optfₛ; i32ₛ] i32ₛ :=
    λ post '-[(_, m); z], λ mask π,
      (m = pinj (Xl:=Ofz) 0%fin () → post 0 mask π) ∧
      (∀ p, m = pinj (Xl:=Ofz) 1%fin p → post (p.2.2 z) mask π).

  (** A default value of a function pointer, for the projection on [Some]. *)
  Local Definition fz_dflt : ~~ (at_locₛ (exec_funₛ fzₛ)) := (addr_ptr 0, (MLitV (VTuple []), id)).

  Lemma call_opt_type ϝ (k vo vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vo ◁ᵥ own_ty PTR_SIZE optf; vx ◁ᵥ i32t]
        (subst "return" k (subst "o" vo (subst "x" vx call_opt))) call_opt_spec.
  Proof.
    rewrite /call_opt. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      iApply (type_case_vplace_deep _ _ _ _ vo (POwn PTR_SIZE PHole) +[(); fn_ptr_ty fz]%T _ _ _ -[_; _]); [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo PTR_SIZE (Z.of_nat PTR_SIZE)
            (SumLty null_niche_layout +[(); fn_ptr_ty fz]%T 0%fin (OfTy ())) (const (const True)));
            [done|by rewrite /lty_size null_niche_bsize|done|by rewrite /lty_align null_niche_align|
             apply lty_resolve_just]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply (typed_body_tctx_incl _ _ _ +[]). { apply tctx_incl_resolve_head. }
        tyapply type_let. { apply (type_val_int_instr i32 0). apply (bool_decide_unpack _); by vm_compute. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(f): read f, drop o, call f *)
        tyapply type_let.
        { apply (type_read_place_instr _ _ _ vo
            (POwn PTR_SIZE (PSum null_niche_layout +[(); fn_ptr_ty fz]%T 1%fin fz_dflt PHole))
            (OfTy (fn_ptr_ty fz)) (fn_ptr_ty fz) static); [by constructor|apply _|solve_typing]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vf). simpl_subst.
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo PTR_SIZE (Z.of_nat PTR_SIZE)
            (SumLty null_niche_layout +[(); fn_ptr_ty fz]%T 1%fin (OfTy (fn_ptr_ty fz)))
            (const (const True)));
            [done|by rewrite /lty_size null_niche_bsize|done|by rewrite /lty_align null_niche_align|
             apply lty_resolve_just]. }
        { solve_typing. } { reflexivity. }
        iApply (type_letcall_ptr () (λ _: (), FP ∅ +[i32t] i32t AtomicClosed) fz_spec vf [vx: expr]).
        { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
        { solve_typing. } { solve_typing. }
        iIntros (vr). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[l bs] m] [z []]] mask π. simpl.
    intros [Hnone Hsome]. destruct m as [[]|[p|[]]];
      rewrite /trans_upper /trans_tail /ret_z /fz_spec /=; intros _; [by apply Hnone|by eapply Hsome].
  Qed.
End fn_ptr_examples.
