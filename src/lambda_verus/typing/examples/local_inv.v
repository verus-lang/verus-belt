From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont unit value_ctx shr_bor tracked ghost
  local_inv spawn.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Local invariants: open through a shared reference, close, end the lifetime; [Send]

The body opens a local invariant through a shared reference [&shr{κ} (local_inv_ty ty pred)]
([typed_local_inv_open]: open tokens keep [κ] alive, the counts of [κ] and of its parent [ϝ]
go up), closes it with the contents it got ([typed_local_inv_close]: the counts go down
again), and then ends [κ] ([type_endlft], which needs the count of [κ] to be [0]). *)

Section local_inv_example.
  Context `{!typeG Σ}.

  Local Definition open_close_b : expr := (
    let: "v" := GhostOp in        (* let (v, closer) = open(&inv) *)
    GhostOp;;                       (* close(v, closer) *)
    Endlft;;
    jump: "return" [])%E.

  Local Definition ret_unit : predl_trans' [] unitₛ := λ post '-[], post ().

  Lemma open_close_type {𝔄 ℭ} (ty: type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop)
      ϝ κ (k p: val) :
    ⊢ typed_body [] [κ ⊑ₗ [ϝ]; ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[p ◁ᵥ &shr{κ} (local_inv_ty ty pred)]
        (subst "return" k open_close_b)
        (λ post '-[(_, (N, c))], λ mask π, ↑N ⊆ mask ∧ post tt mask π)%type.
  Proof.
    (* [GhostOp] is unfolded, so that [simpl_subst] can reflect the body *)
    rewrite /open_close_b /GhostOp. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let_with_inv.
      { eapply (typed_local_inv_open p). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (v). simpl_subst.
      tyapply type_seq_with_inv.
      { eapply (@typed_local_inv_close _ _ _ _ v v _ _ _ _ _ _ _ _ κ [(κ, [ϝ]); (ϝ, [])]). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply unblock_tctx_nil. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l [N c]] []] mask π [HN Hpost].
    rewrite /trans_upper /trans_tail /ret_unit /=. split; [done|]. intros v Hv.
    split; [done|]. intros [] _.
    have Heq : mask ∖ ↑N ∪ ↑N = mask by rewrite comm_L -union_difference_L.
    by rewrite Heq.
  Qed.

  (** [Send]: a local invariant can be passed to a spawned thread ([spawn_type] needs
      [Send] of the argument type, found by [local_inv_ty_send]). *)
  Local Lemma spawn_local_inv_type `{!lib.spawn.spawnG Σ} {𝔄 𝔅 ℭ 𝔇} (ty: type 𝔄)
      (pred: abstracted_syn_type 𝔄 → ~~𝔇 → Prop) (retty: type 𝔅) `{!Send ty, !Send retty}
      (c: ~~ℭ) Φ call_once_val call_once_tr call_once :
    typed_val call_once ((fn<()>(∅; local_inv_ty ty pred) → retty) call_once_tr)
      (call_once_val, c) →
    let E ϝ := ty_outlives_E (local_inv_ty ty pred) static ++ ty_outlives_E retty static in
    typed_val (spawn (syn_mty 𝔅) call_once)
      ((fn(E; local_inv_ty ty pred) → join_handle Φ retty)
      (λ c, (λ post _ '-[a], λ Mask π, ∀ a', syn_abstract a = syn_abstract a' →
         call_once_tr c (λ b Mask π, Φ c b Mask π) (λ _ _, False%type) -[a'] ⊤ π ∧
         ∀ li, post (li, c) Mask π)))
      (spawn (syn_mty 𝔅) call_once, c).
  Proof. intros Hc. exact (spawn_type _ _ _ _ _ _ _ Hc). Qed.
End local_inv_example.
