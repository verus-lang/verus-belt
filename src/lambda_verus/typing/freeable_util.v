From lrust.typing Require Export type.
From lrust.typing Require Import uninit type_context programs.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Section freeable.
  Context `{!typeG Σ}.

  (** The part [sz/n] of the freeable permission of the block of [n] bytes at [l], with the
      alignment [al] of its allocation ([alloc_align], needed to free it). *)
  Definition freeable_sz (n sz al: nat) (l: loc) : iProp Σ :=
    match sz, n with 0%nat, _ => True | _, 0%nat => False |
      sz, n => †{pos_to_Qp (Pos.of_nat sz) / pos_to_Qp (Pos.of_nat n)}l…sz ∗ alloc_align l al end.
  Arguments freeable_sz: simpl never.

  Global Instance freeable_sz_timeless n sz al l : Timeless (freeable_sz n sz al l).
  Proof. case sz, n; apply _. Qed.

  Lemma freeable_sz_full n al l :
    freeable_sz n n al l ⊣⊢ †{1}l…n ∗ alloc_align l al ∨ ⌜Z.of_nat n = 0⌝.
  Proof.
    case n=> [|n']. { iSplit; iIntros; by [iRight|]. }
    have ->: Z.of_nat (S n') = 0 ↔ False by done.
    by rewrite right_id /freeable_sz Qp.div_diag.
  Qed.

  Lemma freeable_sz_align n sz al al' l : al = al' → freeable_sz n sz al l ⊣⊢ freeable_sz n sz al' l.
  Proof. by intros ->. Qed.

  (* Make sure 'simpl' doesn't unfold. *)
  Global Opaque freeable_sz.
End freeable.
