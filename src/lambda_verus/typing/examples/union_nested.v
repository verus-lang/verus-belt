From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_union
  place_proj_cases.
From lrust.typing Require Import tyapply.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Unfolded places below a nested unique borrow inside the region of a unique borrow

The denotation of a nested unique borrow node is that of the refinement of its referent
([prfn_den]), whose byte state is pinned in the state of the nested body
([design_docs/box-bytes.md], §14). So boxes and unions may be unfolded below a nested unique
borrow.
- [store3]: [***x = 5] for [x: &mut &mut Box<u32>]: the nested borrow and the box unfolded, a
  write, the box and the nested borrow folded back, and [x] resolved. *)

Section union_nested_example.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).

  Definition ret_unit : predl_trans' [] ()%ST := λ post '-[], post ().

  (*
  ```
  fn store3(x: &mut &mut Box<u32>) { ***x = 5 }
  ```
  *)
  Definition store3 : expr := (
    Skip;;                                                       (* x as a place *)
    (Skip;; Skip);;                                              (* unfold *x *)
    (Skip;; Skip);;                                              (* unfold the box **x *)
    let: "five" := MLit (VInt 5) in
    Load Na1Ord MPtr (Load Na1Ord MPtr "x") <-{MInt u32} "five";; (* ***x = 5 *)
    (Skip;; Skip);;                                              (* fold the box *)
    (Skip;; Skip);;                                              (* fold *x *)
    Skip;;                                                       (* resolve x *)
    jump: "return" [])%E.

  Lemma store3_type ϝ α β (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vx ◁ᵥ &uniq{α} (&uniq{β} (own_ty 4 u32t))]
        (subst "return" k (subst "x" vx store3))
        (λ post '-[m], λ mask π,
          ∀ fb, syn_vfbytes_ok (5%Z: ~~ (intₛ u32)) fb →
          uniq_bor_future m π =
            (((bx_loc (uniq_bor_current (uniq_bor_current m)),
               list_inserts 0 fb (bx_fbs (uniq_bor_current (uniq_bor_current m)))), 5%Z),
             uniq_bor_future (uniq_bor_current m) π) →
          post tt mask π)%type.
  Proof.
    rewrite /store3. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vx α (&uniq{β} (own_ty 4 u32t))). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_instr _ _ _ vx (PUniq α PHole) (own_ty 4 u32t) β).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_own_any_instr _ _ _ vx (PUniq α (PUniq β PHole)) 4 u32t);
          [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx v5 (PUniq α (PUniq β (POwn 4 PHole))) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vx (PUniq α (PUniq β PHole)) 4 u32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_uniq_instr _ _ _ vx (PUniq α PHole) (own_ty 4 u32t) β). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vx (&uniq{α} (&uniq{β} (own_ty 4 u32t)))).
        apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π H.
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit.
    simpl. intros _ fb Hfb d g idx d0 g0 idx0 Hf.
    destruct m as [[[[[l [[[[[l' [[lb bs] v]] ξ'] d1] g1] idx1]] ξi] dm] gm] idxm].
    simpl in *. apply (H fb (proj1 Hfb)). rewrite !uniq_bor_future_eq /uniq_prvar /uniq_cell_tyi /=.
    match type of Hf with context [PrVar (_ ↾ ?q) ξi] =>
      match goal with |- context [PrVar (_ ↾ ?p) ξi] => rewrite (proof_irrel p q) end end.
    rewrite Hf. match goal with |- (_, (π (PrVar (_ ↾ ?p) ξ')).1) = (_, (π (PrVar (_ ↾ ?q) ξ')).1) =>
      by rewrite (proof_irrel p q) end.
  Qed.

End union_nested_example.
