From iris.proofmode Require Import proofmode.
Require Import guarding.guard guarding.storage_protocol.protocol.
From scratch Require Import counting.
Section s.
Context {Σ: gFunctors} `{!co_logicG Σ} `{!invGS_gen hlc Σ}.

(* the counter (not only the refs) guards the stored resource *)
Lemma co_counter_guard (R: iProp Σ) γ z :
  m γ R ⊢ own_counter γ z &&{ {[γ]} }&&> ▷ R.
Proof.
  unfold m, own_counter.
  assert (R ⊣⊢ (family R 1)) as X.
  { unfold family, sep_pow. iSplit; [iIntros "$"|iIntros "[$ _]"]. }
  setoid_rewrite X at 2. apply sp_guard; last set_solver.
  rewrite eq_storage_protocol_guards_ii. intros co _.
  apply nat_ge_to_exists. unfold "⋅" in *. unfold co_op in *. destruct co; unfold sp_interp, co_interp_instance; lia.
Qed.

Lemma own_counter_timeless γ z : Timeless (own_counter γ z).
Proof. unfold own_counter. rewrite /sp_own. apply _. Qed.
Lemma own_ref_timeless γ : Timeless (own_ref γ).
Proof. unfold own_ref. apply _. Qed.

(* alloc a token / return a token *)
Lemma co_alloc_ref γ z : own_counter γ z ⊣⊢ own_counter γ (z+1) ∗ own_ref γ.
Proof. rewrite co_join. by replace (z + 1 - 1)%Z with z by lia. Qed.
End s.
