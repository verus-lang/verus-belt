From iris.proofmode Require Import proofmode.
From lrust.prophecy Require Import prophecy.
From lrust.lifetime Require Import lifetime_full.
From lrust.typing Require Import type gcont gsp_protocol gsp_uniq.
From lrust.lang Require Import time.
From guarding Require Import guard.
Set Default Proof Using "All".

(** Tests of the protocol resource [gsp_ty] ([typing/gsp_uniq.v]), for an abstract protocol
    over ghost values of [tyC]:
- an instance allocated with the settle mask [lazyE] and the lock namespace [gspNL] gives
  the ownership of [gsp_ty] at [(γ, p)], which settles at [⊤ ∖ ↑advN] to the owned element
  ([test_gsp_ty_alloc_settle]);
- a claim of a lazy lend with a constant map [λ _, p] is the ownership of [gsp_ty] at
  [(γ, p)]; it settles at [⊤ ∖ ↑advN] ([test_gsp_ty_claim_settle]);
- a share registered at a lifetime whose token is owned is the ownership of [gsp_ty]; it
  settles to the owned element, by ending the lifetime ([test_gsp_ty_share_settle]);
- a lend from an owned element, with any map of the lender's element, gives back the
  element at the map of the final value of the new borrow ([test_gsp_lend_owned]). *)

Local Lemma mask_ok : lazyE ∪ ↑gspNL ⊆ ⊤ ∖ ↑advN.
Proof. destruct gspNL_advN. set_solver. Qed.

Section gsp_uniq_tests.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Context (𝔄_const : ∀ (x : ~~𝔄) π1 π2, @vπ 𝔄 x π1 = @vπ 𝔄 x π2).
  Context (tyC : ghost_type ℭ) (tid : thread_id).

  Local Notation gty := (gsp_ty 𝔄_const tyC).

  Lemma test_gsp_ty_alloc_settle p t (d g : nat) :
    llft_ctx -∗ ⟨π, vsp_rel p t π⟩ -∗ ([∗ map] k ↦ v ∈ t, tyC.(gt_gho) v tid) -∗ £ 1
      ={⊤ ∖ ↑advN}=∗ ∃ γ, gsp_own γ p ∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL.
  Proof.
    iIntros "#LFT Obs T £".
    iMod (gsp_alloc _ lazyE gspNL p t (gsp_tyg tyC tid) with "Obs T") as (γ) "[#Sto Own]";
      [apply gspNL_disj..|].
    iAssert (ty_gho_own gty (γ, p) d g tid) with "[Own]" as "Gho".
    { rewrite gsp_ty_gho. by iApply (gsp_gho_own tyC with "Sto Own"). }
    rewrite gsp_ty_gho.
    iMod (gsp_gho_settle_own tyC with "LFT Gho £") as "[_ Own]"; [apply mask_ok|].
    iModIntro. iExists γ. iFrame "Own Sto".
  Qed.

  Lemma test_gsp_ty_claim_settle γ k p (d g : nat) :
    llft_ctx -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗
    gsp_claim γ (gsp_tyg tyC tid) lazyE gspNL k (λ _, p) (λ v', ⌜(λ _ : ~~ℭ, p) v' = p⌝) -∗
    £ 1 ={⊤ ∖ ↑advN}=∗ gsp_own γ p.
  Proof.
    iIntros "#LFT #Sto C £".
    iAssert (ty_gho_own gty (γ, p) d g tid) with "[C]" as "Gho".
    { rewrite gsp_ty_gho. by iApply (gsp_gho_claim tyC with "Sto C"). }
    rewrite gsp_ty_gho.
    iMod (gsp_gho_settle_own tyC with "LFT Gho £") as "[_ $]"; [apply mask_ok|]. done.
  Qed.

  Lemma test_gsp_ty_share_settle γ p (d g : nat) :
    llft_ctx -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗ gsp_own γ p -∗ £ 1
      ={⊤ ∖ ↑advN}=∗ gsp_own γ p.
  Proof.
    iIntros "#LFT #Sto Own £".
    iMod (llftl_begin' with "LFT") as (α) "[α %Hne]"; [solve_ndisj|].
    iMod (gsp_register _ _ _ _ _ _ α with "Sto Own") as (i) "Reg"; [solve_ndisj|].
    iAssert (ty_gho_own gty (γ, p) d g tid) with "[Reg α]" as "Gho".
    { rewrite gsp_ty_gho. by iApply (gsp_gho_share tyC with "Sto Reg α"). }
    rewrite gsp_ty_gho.
    iMod (gsp_gho_settle_own tyC with "LFT Gho £") as "[_ $]"; [apply mask_ok|]. done.
  Qed.
End gsp_uniq_tests.

Section gsp_lend_owned_tests.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Context (tyC : ghost_type ℭ) (tid : thread_id).

  (** A lend from an owned element, with any map [upd] of the lender's element: after the
      lifetime of the lend ends (here without a write through the new borrow, so the lend
      is settled by the lender), the claim object gives back the lender's element at
      [upd v'], where [v'] is the final value of the new borrow. *)
  Lemma test_gsp_lend_owned γ pm (upd : ~~ℭ → ~~𝔄) k (s : ~~ (trackedₛ ℭ)) d g (l : thin_ptr) :
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗
    ⟨π, vsp_lends vsp_unit pm k s upd π⟩ -∗ ⧖(S d `max` g) -∗ ⧗1 -∗ £ 8 -∗ gsp_own γ pm
    ={⊤ ∖ ↑advN}=∗ ∃ (v' : ~~ℭ) ζi, gsp_own γ (upd v') ∗
      ⟨π, @vπ (trackedₛ ℭ) v' π = (π (uniq_prvar (v' : ~~ (trackedₛ ℭ)) ζi)).1⟩.
  Proof.
    iIntros "#LFT #PROPH #UNIQ #Sto #Obs #⧖ ⧗ £ Own".
    iDestruct (lc_split 7 1 with "£") as "[£ £1]".
    iMod (llftl_begin' with "LFT") as (κ) "[κ %Hne]"; [solve_ndisj|].
    iMod (gsp_lend_owned_unit tyC γ pm upd k s d g κ tid l _ (@[κ])
      with "LFT PROPH UNIQ Sto Obs [] κ ⧖ ⧗ £ Own") as (ζi ζidx) "(_ & Lent & κ)";
      [destruct gspNL_advN; set_solver| |].
    { iApply guards_refl. }
    iMod (fupd_mask_subseteq (↑Nllft)) as "Close"; [solve_ndisj|].
    iMod (llftl_end' with "LFT κ") as "End"; [done|].
    iMod (lc_fupd_elim_later with "£1 End") as "End".
    iMod "End" as "#Dead". iMod "Close" as "_".
    iMod (gsp_lent_unblock tyC with "PROPH Dead Lent") as (v') "(_ & Own & Obs')";
      [apply mask_ok|].
    iModIntro. iExists v', ζi. by iFrame.
  Qed.
End gsp_lend_owned_tests.
