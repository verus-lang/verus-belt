From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.lang.lib Require Export new_delete storage.
From lrust.typing Require Import type_context value_ctx programs place_resolve subtype.
From lrust.typing Require Export type own uninit place_own.
Set Default Proof Using "Type".

(** * Typing of [StorageLive] and [StorageDead] ([lang/lib/storage.v]) *)

Section storage_typing.
  Context `{!typeG Σ}.

  (** The new storage of a local: a box of uninitialized bytes (at a layout whose alignment
      divides its size, as every MiniRust layout). *)
  Lemma type_storage_live_instr (n a: nat) E L I :
    (0 < n)%nat → int_in_range isize n → is_pow2 a → Nat.divide a n →
    typed_instr E L I +[] (storage_live n a) (λ v, +[v ◁ᵥ own_ty n (↯{a} n)%T])
      (λ post _ mask π, ∀ l junk, post -[((l, replicate n (inr Uninit)), junk)] mask π).
  Proof. apply type_new_bytes_instr. Qed.

  (** The end of the storage of a local, an owned place of [n] bytes: its boxes are dropped
      ([drop_boxes]; MIR drops a local before its [StorageDead]), its value is resolved, and
      its storage is freed at the layout of the place. *)
  Lemma type_storage_dead_instr {𝔄} E L I p n a (lt: lty 𝔄) Φ :
    lty_freeb lt = true → n = lty_size lt → a = lty_align lt → lty_resolve E L lt Φ →
    typed_instr E L I +[p ◁ₗown{n} lt] (drop_boxes lt p #☠;; storage_dead n a p)
      (λ _, +[]) (λ post '-[x], λ mask π, Φ x.1.2 π → post -[] mask π).
  Proof. intros ?? -> ?. by apply type_drop_oplace_instr. Qed.
End storage_typing.
