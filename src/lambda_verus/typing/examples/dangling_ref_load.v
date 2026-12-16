From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  place_own place_resolve place_read place_write place_share place_shr place_fat.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * A typed load of a dangling shared reference

```
fn f<'a>(x: Box<i32>, mut b: Box<&'a i32>) {
    { let s = &*x; *b = s; }   // share x at a new lifetime κ, store the reference in b; end κ
    drop(x);                   // free the referent
    let r = *b;                // copy the reference out of b
    drop(b);
}
```
Rust's borrow checker rejects this program ([r] is used after the referent is freed). Here it
is typed: ending [κ] does not remove the leaf [&shr{κ} i32] of [b], and
[type_read_place_instr] copies an [OfTy ty] leaf with only the path to the box alive
([lty_rleaf_ofty]: [κs = static]), not the lifetimes of [ty]. The copy is [Load MPtr], which
VerusBelt defines for any non-null pointer ([decode_ptr]). In MiniRust, the load of [*b] at
type [&i32] runs [check_ptr] on the loaded value (spec/lang/representation.md,
[typed_load], [check_value]), and the pointer is not dereferenceable (its allocation is
dead): UB. See design_docs/minirust-audit.md (B1). *)

Section dangling_ref_load.
  Context `{!typeG Σ}.
  Notation i32t := (int_ty i32).

  Definition ret_unit : predl_trans' [unitₛ] unitₛ := λ post '-[r], post r.

  Definition dangling_ref_load : expr := (
    Newlft;;
    let: "s" := &ˢ "x" in
    "b" <-{MPtr} "s";;
    Endlft;;
    (#☠;; delete [ #4; #4; "x"]);;
    let: "r" := !ᶜ{MPtr} "b" in
    (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "b"]);;
    let: "u" := MkTuple [] in
    jump: "return" ["u"])%E.

  Lemma dangling_ref_load_type ϝ α (k vx vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ ()] } ret_unit]
        +[vx ◁ᵥ own_ty 4 i32t; vb ◁ᵥ own_ty PTR_SIZE (&shr{α} i32t)]
        (subst "return" k (subst "x" vx (subst "b" vb dangling_ref_load)))
        (λ post _, λ mask π, post () mask π).
  Proof.
    rewrite /dangling_ref_load. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_own_to_oplace. }
      tyapply (type_newlft []). iIntros (κ).
      tylet (eapply (type_share_place_instr _ _ _ vx (POwn 4 PHole) κ (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vs). simpl_subst.
      tyseq (eapply (type_write_place_instr _ _ _ vb vs (POwn PTR_SIZE PHole)
          (OfTy (&shr{α} i32t)) (&shr{κ} i32t));
          [apply pctx_wty_strong; [done|done|done|done|done]|apply resolve_just|solve_typing]).
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ PHole i32t).
        apply unblock_tctx_nil. }
      simpl.
      (* the referent is freed *)
      tyseq (apply (type_drop_oplace_instr _ _ _ vx 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      (* the dangling reference is copied out of [b]: only the box path must be alive *)
      tylet (apply (type_read_place_instr _ _ _ vb (POwn PTR_SIZE PHole)
          (OfTy (&shr{κ} i32t)) (&shr{κ} i32t) static); [by constructor|apply _|solve_typing]).
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vb PTR_SIZE PTR_SIZE
          (OfTy (&shr{κ} i32t)) (const (const True))); [done|done|done|done|apply lty_resolve_just]).
      tyapply type_let. { apply type_val_unit_instr. } { solve_typing. } { reflexivity. }
      iIntros (vu). simpl_subst.
      ty_jump_ret.
    }
    intros post [x [b []]] mask π Hpost. rewrite /trans_upper /trans_tail /trans_lower /ret_unit /=.
    intros _ fb _ [? [? []]] _ _ _. done.
  Qed.
End dangling_ref_load.
