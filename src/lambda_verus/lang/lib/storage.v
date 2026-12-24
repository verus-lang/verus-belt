From lrust.lang Require Export notation.
From lrust.lang Require Import heap lifting proofmode.
From lrust.lang.lib Require Export new_delete.
Set Default Proof Using "Type".

(** * MiniRust's [StorageLive] and [StorageDead] for allocation-backed locals

The locals of VerusBelt are values (let-bound variables). A local whose storage is in memory is
a box: its storage is an allocation, and the variable holds the pointer. [storage_live n a] is
MiniRust's [StorageLive(x)] for such a local [x] of a type of size [n] and alignment [a]
(spec/lang/step/statements.md, [storage_live]): it allocates [n] bytes aligned to [a]
([Alloc]: MiniRust's [allocate]; UB if [n] is not an [isize]), and its value is the pointer of
the local. [storage_dead n a e] is [StorageDead(x)] for the local at the pointer [e]: it frees
the storage at the layout of the local ([delete]: MiniRust's [deallocate]). [StorageLive(x)] of a
live local is [storage_dead n a e;; storage_live n a]: the old storage is freed first. Deviation: zero-sized
locals have no storage (VerusBelt has no zero-sized allocations, [AllocS]): [storage_live 0 a]
has no step, and [storage_dead 0 a e] frees nothing ([delete]). *)
Definition storage_live (n a : nat) : expr := Alloc #n #a.
Definition storage_dead (n a : nat) (e : expr) : expr := (delete [ #n; #a; e])%E.

Section storage.
  Context `{!lrustGS Σ}.

  Lemma wp_storage_live E (n a : nat) :
    (0 < n)%nat → int_in_range isize n → is_pow2 a →
    {{{ True }}} storage_live n a @ E
    {{{ l, RET #l; ⌜thin_ptr_aligned l a⌝ ∗ ⌜ptr_valid_range l n⌝ ∗ †l…n ∗ alloc_align l a ∗
        l ↦b replicate n Uninit }}}.
  Proof.
    iIntros (? Hn Ha Φ) "_ HΦ". have ? := is_pow2_pos a Ha.
    iApply wp_alloc_bytes; [lia|done|by rewrite Nat2Z.id|lia|done|].
    iIntros "!>" (l sz) "(%Hsz & %Hal & %Hv & H† & Ha & H↦)". have ? : sz = n by lia. subst sz.
    rewrite Nat2Z.id in Hal. iEval (rewrite Nat2Z.id) in "Ha". iApply "HΦ". by iFrame "∗%".
  Qed.

  Lemma wp_storage_dead E (n a : nat) l bs :
    ↑naN ⊆ E → n = length bs → is_pow2 a →
    {{{ l ↦b bs ∗ †l…n ∗ alloc_align l a }}} storage_dead n a #l @ E {{{ RET #☠; True }}}.
  Proof.
    iIntros (? -> ? Φ) "(H↦ & H† & Ha) HΦ".
    iApply (wp_delete with "[$H↦ H† Ha]"); [done|done|done|by iLeft; iFrame|]. iIntros "!> _".
    by iApply "HΦ".
  Qed.
End storage.
