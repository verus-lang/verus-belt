From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int uninit value_ctx own place_own
  place_resolve place_read place_write storage.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A local in memory: [StorageLive], a write, a read, [StorageDead] ([typing/storage.v])

```
fn local_int() -> i32 {
    StorageLive(x);   // x: i32, a local whose storage is an allocation
    x = 5;
    let v = x;
    StorageDead(x);
    v
}
```
*)

Section storage_example.
  Context `{!typeG Σ}.
  Notation i32t := (int_ty i32).

  Definition ret_i32 : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[r], post r.

  Definition local_int : expr := (
    let: "x" := storage_live 4 4 in
    let: "five" := MLit (VInt 5) in
    pe_addr (PEAt "x") <-{MInt i32} "five";;
    let: "v" := !ᶜ{MInt i32} (pe_addr (PEAt "x")) in
    (#☠;; storage_dead 4 4 "x");;
    jump: "return" ["v"])%E.

  Lemma local_int_type ϝ (k: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_i32]
        +[] (subst "return" k local_int)
        (λ post '-[], λ mask π, post 5%Z mask π).
  Proof.
    rewrite /local_int /storage_live /storage_dead. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tylet (apply (type_storage_live_instr 4 4);
          [lia|by apply int_in_range_isize_small|by exists (S (S O))|by apply Nat.Lcm0.mod_divide]).
      iIntros (vx). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). pe_simpl_subst.
      tyseq (eapply (type_write_place_instr _ _ _ vx v5 (PLocal 4 PHole) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply resolve_just|solve_typing]).
      simpl.
      tylet (apply (type_read_place_instr _ _ _ vx (PLocal 4 PHole) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vv). pe_simpl_subst.
      tyseq (apply (type_storage_dead_instr _ _ _ vx 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [] mask π Hpost. rewrite /trans_upper /trans_tail /trans_lower /ret_i32 /=.
    intros _ _ _ _ _ _. done.
  Qed.
End storage_example.
