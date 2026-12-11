From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  place_own place_resolve function fn_ptr uniq_drop drop_box.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Dropping a box of a reference whose lifetime may have ended ([typing/drop_box.v])

```
fn drop_box_ref<'a>(x: Box<&'a i32>) { drop(x) }   // 'a may have ended
```
The caller knows nothing about [α] ([E = []]). The local [x] (a slot of a box of a
[&shr{α} i32]) is lent out by a droppable borrow at a new lifetime [κ]
([type_borrow_droppable_place_instr]), and the drop function [drop_box_forget_fn] of
[Box<&'a i32>] frees the box. Its type [drop_fn_ty] has the live list [[κ]]: the call only
needs [κ] alive, not [α] ([drop_box_ref_after_type]). With the implied bounds
([drop_fn_live_ty]), the call would need [κ ⊑ α] and [ϝ' ⊑ α], which do not follow from
[E = []]. [drop_box_box_ref_type]: the drop glue of [Box<Box<&'a i32>>] composed from it by
[drop_box_glue_fn], also with [α] dangling. [drop_box_ref_ptr_type]: a function pointer to
[drop_box_forget_fn] ([&ᶠ]) is used at the type with the implied bounds
([tctx_fn_ptr_subtype], [drop_fn_ty_live]). *)

Section dangle_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).

  Definition ret_unit : predl_trans' [unitₛ] unitₛ := λ post '-[r], post r.

  Definition drop_box_ref_after (α: lft) : expr := (
    Newlft;;
    let: "b" := &ᵘ "x" in
    let: "f" := drop_box_forget_fn (&shr{α} i32t) in
    letcall: "r" := "f" ["b"] in
    Endlft;;
    (#☠;; new_delete.delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "x"]);;
    jump: "return" ["r"])%E.

  Lemma drop_box_ref_after_type ϝ α (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ ()] } ret_unit]
        +[vx ◁ᵥ own_ty PTR_SIZE (box_ty (&shr{α} i32t))]
        (subst "return" k (subst "x" vx (drop_box_ref_after α)))
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    rewrite /drop_box_ref_after. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply (type_newlft []). iIntros (κ).
      tyapply type_let.
      { apply (type_borrow_droppable_place_instr _ _ _ vx PTR_SIZE PHole κ
          (box_ty (&shr{α} i32t))). }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      tyapply type_let. { apply drop_box_forget_fn_type. } { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      (* The call premise is [ϝ' ⊑ₑ κ] only. With [drop_fn_live_ty], it would also contain
         [κ ⊑ₑ α] (the [ty_E] of [&uniq_droppable{κ} _]) and [ϝ' ⊑ₑ α] (the implied bounds),
         which do not follow from [E = []]. *)
      iApply (type_letcall κ (λ κ, FPlive ∅ [κ] +[&uniq_droppable{κ} (box_ty (&shr{α} i32t))]%T
        ()%T AtomicClosed) drop_spec vf [vb: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). simpl_subst.
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_drop _ _ _ PHole (box_ty (&shr{α} i32t))).
        apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vx PTR_SIZE (Z.of_nat PTR_SIZE)
          (Moved (box_ty (&shr{α} i32t))) (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [x []] mask π Hspec.
    rewrite /trans_upper /trans_tail /ret_unit /drop_spec /fn_spec_opt /=.
    intros _ [[] [x' []]] _ _. done.
  Qed.

  (** The drop glue of [Box<Box<&'a i32>>], from the drop of [Box<&'a i32>]: [α] dangles. *)
  Lemma drop_box_box_ref_type α :
    typed_val (drop_box_glue_fn (box_ty (&shr{α} i32t)) (drop_box_forget_fn (&shr{α} i32t)))
      (drop_fn_ty (box_ty (box_ty (&shr{α} i32t))))
      (drop_box_glue_fn (box_ty (&shr{α} i32t)) (drop_box_forget_fn (&shr{α} i32t)), ()).
  Proof. apply (drop_box_glue_fn_type _ _ ()), drop_box_forget_fn_type. Qed.

  (** A pointer to the dangling drop function of [Box<&'a i32>] (from [&ᶠ]) is returned as a
      pointer to a drop function with the implied bounds ([tctx_fn_ptr_subtype] at
      [drop_fn_ty_live]). *)
  Definition ret_fn_ptr
    : predl_trans' [at_locₛ (exec_funₛ unitₛ)] (at_locₛ (exec_funₛ unitₛ)) :=
    λ post '-[r], post r.

  Definition drop_box_ref_ptr (α: lft) : expr := (
    let: "f" := drop_box_forget_fn (&shr{α} i32t) in
    let: "p" := &ᶠ "f" in
    jump: "return" ["p"])%E.

  Lemma drop_box_ref_ptr_type ϝ α (k: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ fn_ptr_ty (drop_fn_live_ty (box_ty (&shr{α} i32t)))] }
          ret_fn_ptr]
        +[] (subst "return" k (drop_box_ref_ptr α))
        (λ post '-[], λ mask π,
          ∀ l, post (l, (drop_box_forget_fn (&shr{α} i32t), tt)) mask π)%type.
  Proof.
    rewrite /drop_box_ref_ptr. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply drop_box_forget_fn_type. } { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      tyapply type_let.
      { apply (type_fn_alloc_instr false (λ κ, FPlive ∅ [κ]
          +[&uniq_droppable{κ} (box_ty (&shr{α} i32t))]%T ()%T AtomicClosed) drop_spec vf). }
      { solve_typing. } { reflexivity. }
      iIntros (vp). simpl_subst.
      tyapply (typed_body_tctx_incl _ _ _
        +[vp ◁ᵥ fn_ptr_ty (drop_fn_ty (box_ty (&shr{α} i32t)))]).
      { apply tctx_incl_tail, tctx_incl_resolve_head. }
      tyapply typed_body_tctx_incl.
      { apply (tctx_fn_ptr_subtype _ (drop_fn_live_ty (box_ty (&shr{α} i32t))) idₛ);
          [done|apply drop_fn_ty_live]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [] mask π Hpost. rewrite /ret_fn_ptr /=. done.
  Qed.
End dangle_examples.
