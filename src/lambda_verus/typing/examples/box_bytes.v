From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own uniq_bor
  place_own place_puniq place_resolve place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_proj_cases bytes_layout.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * The bytes of the pointee of a box ([design_docs/box-bytes.md], §6.2)

A box value [((l, fbs), x)] ([boxₛ 𝔄]) has the fancy bytes [fbs] of its pointee [x].
- [keep]: [**b = 5; b] for [b: &mut Box<u32>]: the box is unfolded below the borrow, its
  pointee written, and the box folded back ([type_fold_vplace_own_any_instr]): the returned
  borrow is at the box [((l, list_inserts 0 fb bs), 5)], where [bs] are the bytes of the box
  [b] points to and [fb] the bytes written, which are fancy bytes of [5] ([syn_vfbytes_ok]);
  its final value is that of [b], whose pointee location is [l].
- [store5]: [*b = 5] for [b: Box<u32>] (a typed store into a box value,
  [type_store_own_ty_instr]): the box has the canonical bytes of [5] ([syn_venc]). *)
Section box_bytes.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).
  Notation Kb κ := (PUniq κ (POwn 4 (PHole (𝔅:=u32ₛ)))).

  Lemma Kb_vexpr κ (vb: val) : pctx_vexpr (Kb κ) vb = Load Na1Ord MPtr (of_val vb).
  Proof. done. Qed.

  Definition ret_b : predl_trans' [uniq_borₛ (boxₛ u32ₛ)] (uniq_borₛ (boxₛ u32ₛ)) :=
    λ post '-[b], post b.

  (*
  ```
  fn keep(b: &mut Box<u32>) -> &mut Box<u32> { **b = 5; b }
  ```
  *)
  Definition keep : expr := (
    Skip;;                                                       (* b as a place *)
    (Skip;; Skip);;                                              (* unfold the box *b *)
    let: "five" := MLit (VInt 5) in
    Load Na1Ord MPtr "b" <-{MInt u32} "five";;                   (* **b = 5 *)
    (Skip;; Skip);;                                              (* fold the box *)
    jump: "return" ["b"])%E.

  Lemma keep_type ϝ κ (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} (own_ty 4 u32t)] } ret_b]
        +[vb ◁ᵥ &uniq{κ} (own_ty 4 u32t)]
        (subst "return" k (subst "b" vb keep))
        (λ post '-[b], λ mask π,
          ∀ fb, syn_vfbytes_ok (5%Z: ~~ u32ₛ) fb → ∀ d g idx,
            post (uniq_bor_set_meta (uniq_bor_set_current b
              (bx_of (bx_loc (uniq_bor_current b)) (list_inserts 0 fb (bx_fbs (uniq_bor_current b)))
                5%Z)) d g idx) mask π)%type.
  Proof.
    rewrite /keep. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb κ (own_ty 4 u32t)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq κ PHole) 4 u32t);
          [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq.
      { rewrite -(Kb_vexpr κ vb).
        eapply (type_write_place_instr _ _ _ vb v5 (Kb κ) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vb (PUniq κ PHole) 4 u32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=.
    destruct b as [[[[[l [[lb bs] y]] ξ] d0] g0] idx0]. simpl. intros Hpost _ fb [Hfb _].
    by apply Hpost.
  Qed.

  (*
  ```
  fn store5(b: Box<u32>) -> Box<u32> { *b = 5; b }
  ```
  *)
  Definition store5 : expr := (
    let: "five" := MLit (VInt 5) in
    "b" <-{MInt u32} "five";;                                    (* *b = 5 *)
    jump: "return" ["b"])%E.

  Definition ret_box : predl_trans' [boxₛ u32ₛ] (boxₛ u32ₛ) := λ post '-[b], post b.

  Lemma store5_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 u32t] } ret_box]
        +[vb ◁ᵥ own_ty 4 u32t]
        (subst "return" k (subst "b" vb store5))
        (λ post '-[b], λ mask π,
          post (bx_of (bx_loc b) (default [] (syn_venc (5%Z: ~~ u32ₛ))) 5%Z) mask π).
  Proof.
    rewrite /store5. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq.
      { apply (type_store_own_ty_instr 4 u32t vb v5). }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_box /=.
    intros Hpost fb Hfb _. specialize (Hfb I). move: Hpost.
    rewrite /syn_venc /= in Hfb |- *.
    injection Hfb as <-. done.
  Qed.
End box_bytes.
