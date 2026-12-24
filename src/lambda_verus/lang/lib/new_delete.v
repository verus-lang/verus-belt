From lrust.lang Require Export notation.
From lrust.lang Require Import heap lifting proofmode.
Set Default Proof Using "Type".

(** [new [n; a]] allocates [n] bytes aligned to [a] (a power of two). A zero-sized
    allocation allocates one byte (which is never freed: [delete] of zero bytes does
    nothing), so that the pointer is aligned. *)
Definition new : val :=
  λ: ["n"; "a"],
    if: "n" ≤ #0 then Alloc #1 "a"
    else Alloc "n" "a".

(** [delete [n; a; l]] frees the [n] bytes at [l], allocated by [new [n; a]]. *)
Definition delete : val :=
  λ: ["n"; "a"; "thin_ptr"],
    if: "n" ≤ #0 then #☠
    else Free "n" "a" "thin_ptr".

Section specs.
  Context `{!lrustGS Σ}.

  Lemma wp_new E n (a : nat) :
    0 ≤ n → int_in_range isize n → is_pow2 a →
    {{{ True }}} new [ #n; #a ] @ E
    {{{ l, RET #l;
        ⌜thin_ptr_aligned l a⌝ ∗ ⌜ptr_valid_range l (Z.to_nat n)⌝ ∗
        (†l…(Z.to_nat n) ∗ alloc_align l a ∨ ⌜n = 0⌝) ∗
        l ↦b replicate (Z.to_nat n) Uninit }}}.
  Proof.
    iIntros (? Hn Ha Φ) "_ HΦ". have ? := is_pow2_pos a Ha. wp_lam. wp_op; case_bool_decide.
    - wp_if. assert (n = 0) as -> by lia.
      iApply wp_alloc_bytes; [lia|apply int_in_range_isize_small; lia|by rewrite Nat2Z.id|lia|done|].
      iIntros "!>" (l sz) "(_ & %Hal & %Hv & _ & _)". iApply "HΦ". rewrite Nat2Z.id in Hal.
      rewrite heap_mapsto_bytes_nil. iSplit; [done|]. iSplit; [|by iSplit; [iRight|]].
      iPureIntro. eapply ptr_valid_range_le; [done|lia].
    - wp_if. iApply wp_alloc_bytes; [lia|done|by rewrite Nat2Z.id|lia|done|].
      iIntros "!>" (l sz) "(-> & %Hal & %Hv & H† & Ha & H↦)".
      iApply "HΦ". rewrite !Nat2Z.id in Hal Hv |- *. iFrame. auto.
  Qed.

  Lemma wp_delete bs (n: Z) (a : nat) l E :
    ↑naN ⊆ E → n = length bs → is_pow2 a →
    {{{ l ↦b bs ∗ (†l…(length bs) ∗ alloc_align l a ∨ ⌜n = 0⌝) }}}
      delete [ #n; #a; #l] @ E
    {{{ RET #☠; True }}}.
  Proof.
    iIntros (?? Ha Φ) "(H↦ & [[H† #Hal]|%]) HΦ";
      wp_lam; wp_op; case_bool_decide; try lia; wp_if; try by iApply "HΦ".
    have ? := is_pow2_pos a Ha.
    iApply (wp_free_bytes with "[$H↦ $H† Hal]"); [done|done|by rewrite Nat2Z.id|lia|by rewrite Nat2Z.id|]. iIntros "!> _". by iApply "HΦ".
  Qed.
End specs.
