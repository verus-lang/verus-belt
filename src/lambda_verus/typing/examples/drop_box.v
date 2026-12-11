From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own uniq_util
  place_own place_puniq place_resolve place_forget place_forget_gen function uniq_drop drop_box
  slice_ty.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Dropping a box through a droppable borrow ([typing/drop_box.v], [typing/uniq_drop.v])

```
fn drop_box_i32(x: Box<i32>) { drop(x) }   // through the drop function of Box<i32>
```
The local [x] (a slot of a box of an [i32]) is dropped as a compiler does it with a drop
table: its pointee is forgotten into uninitialized memory
([type_forget_oplace_uninit_instr]), the slot is lent out by a droppable borrow
([type_borrow_droppable_place_instr], the slot becomes [DropBlocked _ α]), the drop
function of [Box<MaybeUninit<i32>>] frees the box ([drop_box_fn_nounwind_type]), and once [α] has
ended the slot is moved-out ([unblock_tctx_oplace_drop]) and is freed
([type_drop_oplace_instr]). [drop_box_slice] is the same for a [Box<[i32]>]: the pointee
(a slice) is forgotten at its length ([type_forget_oplace_uninit_gen_instr]) and the box is
freed by the drop function of the layout of a slice of [i32]. *)

Section drop_box_examples.
  Context `{!typeG Σ}.

  Notation lm4 := (ulm_sz 4 4).

  Definition ret_unit : predl_trans' [unitₛ] unitₛ := λ post '-[r], post r.

  Definition drop_box_i32 : expr := (
    (Skip;; Skip);;                                       (* forget *x *)
    Newlft;;
    let: "b" := &ᵘ "x" in
    let: "f" := drop_box_fn lm4 in
    letcall: "r" := "f" ["b"] in
    Endlft;;
    (#☠;; new_delete.delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "x"]);;
    jump: "return" ["r"])%E.

  Lemma drop_box_i32_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ ()] } ret_unit]
        +[vx ◁ᵥ own_ty PTR_SIZE (own_ty 4 (int_ty i32))]
        (subst "return" k (subst "x" vx drop_box_i32))
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    rewrite /drop_box_i32. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_own _ _ _ _ PHole); [by left|done]. }
      tyapply type_seq.
      { apply (type_forget_oplace_uninit_instr _ _ _ vx PTR_SIZE (POwn 4 PHole) (OfTy (int_ty i32)));
          done. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply (tctx_fold_oplace_own _ _ _ _ PHole 4 (↯{4} 4)). }
      tyapply (type_newlft []). iIntros (α).
      tyapply type_let.
      { apply (type_borrow_droppable_place_instr _ _ _ vx PTR_SIZE PHole α (box_ty (↯{4} 4))). }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      tyapply type_let. { apply drop_box_fn_nounwind_type. } { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      iApply (type_letcall α (λ κ, FP ∅ +[&uniq_droppable{κ} (box_ty (uninit lm4))]%T ()%T
        AtomicClosed) drop_spec vf [vb: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). simpl_subst.
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_drop _ _ _ PHole (box_ty (↯{4} 4))). apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vx PTR_SIZE (Z.of_nat PTR_SIZE)
          (Moved (box_ty (↯{4} 4))) (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [x []] mask π Hspec.
    rewrite /trans_upper /trans_tail /ret_unit /drop_spec /fn_spec_opt /=.
    intros bs _ _ [[] [x' []]] _ _. done.
  Qed.
  Notation lms := (syn_ulm (sliceₛ (intₛ i32))).
  Notation i32t := (int_ty i32).

  Definition drop_box_slice : expr := (
    (Skip;; Skip);;                                       (* forget *x *)
    Newlft;;
    let: "b" := &ᵘ "x" in
    let: "f" := drop_box_fn lms in
    letcall: "r" := "f" ["b"] in
    Endlft;;
    (#☠;; new_delete.delete [ #(Z.of_nat (2 * PTR_SIZE)); #(Z.of_nat PTR_ALIGN); "x"]);;
    jump: "return" ["r"])%E.

  Lemma drop_box_slice_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ ()] } ret_unit]
        +[vx ◁ᵥ own_ty (2 * PTR_SIZE) (box_ty (slice_ty i32t))]
        (subst "return" k (subst "x" vx drop_box_slice))
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    rewrite /drop_box_slice. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_own _ _ _ _ PHole); [by right|done]. }
      tyapply type_seq.
      { apply (type_forget_oplace_uninit_gen_instr _ _ _ vx (2 * PTR_SIZE) (POwn 0 PHole)
          (OfTy (slice_ty i32t))); [done|done|by right]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply (tctx_fold_oplace_own _ _ _ _ PHole (ty_bsize (slice_ty i32t)) (uninit lms)). }
      tyapply (type_newlft []). iIntros (α).
      tyapply type_let.
      { apply (type_borrow_droppable_place_instr _ _ _ vx (2 * PTR_SIZE) PHole α
          (box_ty (uninit lms))). }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      tyapply type_let. { apply drop_box_fn_nounwind_type. } { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      iApply (type_letcall α (λ κ, FP ∅ +[&uniq_droppable{κ} (box_ty (uninit lms))]%T ()%T
        AtomicClosed) drop_spec vf [vb: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). simpl_subst.
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_drop _ _ _ PHole (box_ty (uninit lms))). apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vx (2 * PTR_SIZE) (Z.of_nat (2 * PTR_SIZE))
          (Moved (box_ty (uninit lms))) (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [x []] mask π Hspec.
    rewrite /trans_upper /trans_tail /ret_unit /drop_spec /fn_spec_opt /=.
    intros bs _ _ [[] [x' []]] _ _. done.
  Qed.
End drop_box_examples.
