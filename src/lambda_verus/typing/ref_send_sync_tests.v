From lrust.typing Require Import type int own unit struct shr_bor uniq_bor pcell.
Set Default Proof Using "Type".

(** * Tests: [Send] and [Sync] of the references [&shr{κ}] and [&uniq{κ}]

The instances are found by type class search, also nested ([&shr] of [&uniq], references
to boxes, structs (at any layout [L]) and cells). *)

Section ref_send_sync_tests.
  Context `{!typeG Σ}.

  Goal ∀ κ, Send (&shr{κ} int) ∧ Sync (&shr{κ} int).
  Proof. split; apply _. Qed.

  Goal ∀ κ, Send (&uniq{κ} int) ∧ Sync (&uniq{κ} int).
  Proof. split; apply _. Qed.

  Goal ∀ κ κ' n, Send (&shr{κ} (&uniq{κ'} (own_ty n int))).
  Proof. apply _. Qed.

  Goal ∀ L κ κ', Sync (&uniq{κ} (&shr{κ'} (struct_ty L +[int; int]))).
  Proof. apply _. Qed.

  (** [uniq_send]: [&uniq{κ} ty] is [Send] when [ty] is [Send] (not necessarily [Sync]). *)
  Goal ∀ 𝔄 (ty: type 𝔄) κ, Send ty → Send (&uniq{κ} ty).
  Proof. intros. apply _. Qed.

  Goal ∀ 𝔄 (ty: type 𝔄) L κ κ' n,
    Send ty → Send (&uniq{κ} (struct_ty L +[own_ty n (&uniq{κ'} ty); int])).
  Proof. intros. apply _. Qed.

  (** A shared reference to a cell can be sent (as [&PCell<T>] in Verus). *)
  Goal ∀ κ, Send (&shr{κ} (pcell_ty (syn_wlm (intₛ i32)))).
  Proof. apply _. Qed.
End ref_send_sync_tests.
