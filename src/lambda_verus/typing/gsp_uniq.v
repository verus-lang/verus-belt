From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From lrust.prophecy Require Import syn_type prophecy.
From lrust.lifetime Require Import lifetime_full.
From lrust.typing Require Export type.
From iris.base_logic.lib Require Import ghost_var.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Import uniq_cmra gcont own uniq_util tracked bytes_layout lifetime.
From lrust.util Require Import proph_bor.
From lrust.typing Require Import gsp_protocol.
From guarding Require Import guard.
Set Default Proof Using "Type".

(** * Prophetic lends of the [gsp] library, and the protocol resource of ghost stores

- [gsp_lend_proph_map_lazy] is the lazy prophetic lend (L3p) of [typing/gsp_protocol.v] for
  the generalized prophetic borrows of [util/proph_bor.v]: given the guard of a registered
  share [gsp_reg γ i ps α] at [κ] (with [κ ⊑ α]), a prophetic borrow at [κ] whose payload
  holds the lender's element [pm] is replaced by a fresh prophetic borrow at [κ] (of another
  prophecy variable [ζ], to which the old one is pre-resolved through [fπ],
  [proph_idx_bor_gen_map_special_dead]) whose payload holds the component [k]. When [κ]
  ends, the way back stores the final payload lazily with a settle law
  ([gsp_lend_stop_lazy]), and the old payload is rebuilt from the lender's claim.
  [gsp_lend_proph_map_lazy_unit] is the same without a share element.
- [gsp_ty] is the protocol resource of an instance whose stored values are ghost values of
  [tyC] ([g k c := tyC.(gt_gho) c tid]), with the settle mask [lazyE] (the ghost contents
  of the bodies of unique borrows are under [guarded_upd lazyE], [typing/type.v]) and the
  lock namespace [gspNL] (outside [lazyE] and [advN]). Its ownership at [(γ, p)] is the
  instance and one of: the owned element [gsp_own γ p]; a share of [p] registered at a
  lifetime [α] whose token is owned (ending [α] gives the element back, [gsp_gho_settle_own]);
  a claim of a lazy lend whose settled element is [p]. A claim can only
  be taken at a mask that contains [lazyE ∪ ↑gspNL] ([gsp_gho_settle]), e.g. [⊤ ∖ ↑advN],
  not in a lazy update (mask [lazyE]).

- [gsp_lend_uniq] (and [gsp_lend_uniq_unit], without a share element) is the analog of
  [gmb_lend_uniq] ([typing/gmb_uniq.v]): the body of a unique borrow of [gsp_ty] at
  [(γ, pm)] becomes the body of a unique borrow of the component, as [tracked_ty tyC]. The
  map of the lender's element must be constant ([λ _, pm']): the restored old borrow is
  unblocked in a lazy update at [lazyE], which cannot take the claim, so its value cannot
  depend on the final value of the component ([design_docs/sp-guarded-mutable-borrows.md],
  §17).
- [gsp_lend_owned] (and [gsp_lend_owned_unit]) lends out of an owned element, with any map
  of the lender's element: the element is consumed, and the lender gets a claim object
  ([gsp_lent_own]) which, after [κ], gives back the element at the map of the final value of
  the new borrow ([gsp_lent_unblock]); see [design_docs/gsp-ghost-bytes.md], §8. *)

(** The namespace of the settle lock and of the claim invariants of the instances of
    [gsp_ty]. *)
Definition gspNL : namespace := nroot .@ "gsp_lend".

Lemma gspNL_disj : lazyE ## ↑gspNL ∧ (↑gspNL : coPset) ## ↑Nllft.
Proof.
  split; [|rewrite /gspNL /Nllft; solve_ndisj].
  rewrite /lazyE /gspNL /Nllft /prophN /uniqN /gmbN /NllftUsr. solve_ndisj.
Qed.

Lemma gspNL_advN : (↑gspNL : coPset) ⊆ ⊤ ∖ ↑advN ∧ lazyE ⊆ ⊤ ∖ ↑advN.
Proof.
  split; [rewrite /gspNL /advN; solve_ndisj|].
  rewrite /lazyE /advN /Nllft /prophN /uniqN /gmbN /NllftUsr. solve_ndisj.
Qed.

Section gsp_proph.
  Context `{!typeG Σ}.
  Context {K V M : Type} `{Countable K} `{!VerusSP K V M} `{!gspG Σ K V M}.
  Implicit Types (γ : gname) (κ α : lft) (ξ : proph_var) (g : K → V → iProp Σ).

  (* The lend, given the start of the lend of [k]: the start takes the lender's element
     with the special token, and gives the component. *)
  Local Lemma gsp_lend_proph_map_lazy_gen E κ ξ x idx (Pb: pv_val ξ → pv_proph ξ → iProp Σ)
      (𝔅i: syn_typei) (y: ~~ (`𝔅i)) (Qb: ~~ (`𝔅i) → proph (`𝔅i) → iProp Σ)
      (fπ: `𝔅i → proj1_sig (pv_ty ξ)) G γ g EB NL ps k (upd: V → M) :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E → (∀ v, pc_cstr y v → pc_cstr x (fπ v)) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (∀ pm v, gsp_sto γ g EB NL -∗ ⟨π, vsp_lends ps pm k v upd π⟩ -∗ special_open κ -∗
       gsp_own γ pm ={E}=∗ ▷ g k v ∗ gsp_lent_lz γ k κ upd) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗
    (∀ G' wπ, ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗ ▷ Pb x wπ ={E}=∗
       G' ∗ ∃ pm v, gsp_sto γ g EB NL ∗ ⟨π, vsp_lends ps pm k v upd π⟩ ∗ gsp_own γ pm ∗
       (▷ g k v ={E}=∗ ∃ wζ, ⟨π, pc_cstr y (wζ π)⟩ ∗ ▷ Qb y wζ ∗
         (∀ ζi y' wζ', ⌜cell_pmeta y' = cell_pmeta y⌝ -∗ ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ -∗
            ▷ .PC[PrVar 𝔅i ζi] y' wζ' -∗ ▷ Qb y' wζ' -∗ gsp_bdead κ ={↑NllftUsr ∪ ↑NllftUsr2}=∗
            ∃ (QS: iProp Σ) (R: V → iProp Σ), ▷ QS ∗
              (QS -∗ gsp_bdead κ ={EB}=∗ ∃ v', g k v' ∗ R v') ∗
              (gsp_claim γ g EB NL k upd R -∗
                 ▷ ∃ x', ⌜cell_pmeta x' = cell_pmeta x⌝ ∗
                   Pb x' (λ π, fπ (π (PrVar 𝔅i ζi))))))) -∗
    G -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx Pb ={E}=∗ ∃ ζi,
      ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ ∗ proph_constr (PrVar 𝔅i ζi) (pc_cstr y) ∗
      (∃ idx', proph_bor_tok (PrVar 𝔅i ζi) y idx' ∗
         proph_idx_bor_gen κ (PrVar 𝔅i ζi) idx' Qb) ∗ G.
  Proof using All.
    iIntros (HG Hmask Hf) "#LFT #PROPH #UNIQ Start #Gk Wand G Tok IBor".
    iApply (proph_idx_bor_gen_map_special_dead with "LFT PROPH UNIQ Gk [Wand Start] G Tok IBor");
      [done..|].
    iIntros (G' wπ ?) "#G'k G' Sp P".
    iMod ("Wand" with "[//] G'k G' P") as "($ & %pm & %v & #Sto & Hl & F & ToQ)".
    iMod ("Start" with "Sto Hl Sp F") as "[Gk' Lent]".
    iMod ("ToQ" with "Gk'") as (wζ) "(Owζ & Q & Back)".
    iModIntro. iExists wζ. iFrame "Owζ Q".
    iIntros (ζi y' wζ' Hy) "#Obs Pc Q #Dead".
    iMod ("Back" with "[//] Obs Pc Q Dead") as (QS R) "(QS & Law & ToP)".
    iMod (gsp_lend_stop_lazy with "Sto Lent QS Dead Law") as "[Cl $]".
    iModIntro. by iApply "ToP".
  Qed.

  (** Lazy (L3p), out of a registered share [ps]: the transformation of the payload splits
      the lender's element [pm] off the old payload, with the observation of the lending law
      at the value [v] of the component at the start of the lend, and builds the new
      payload from the component [g k v]. The way back gets a dead token for an outer
      lifetime of [κ], and splits the final new payload into a stored part [QS], with a
      settle law that forces the component with the settle mask [EB], and a way to build
      the old payload from the lender's claim. The credits [£ 1] and [£ 4] are stored with
      the lend record ([gsp_lend_start_gen]), with the credits [£ m] of the inclusion of
      [κ] in [α] (with [m] laters). The forward transformation also gives the instance. *)
  Lemma gsp_lend_proph_map_lazy E κ ξ x idx (Pb: pv_val ξ → pv_proph ξ → iProp Σ)
      (𝔅i: syn_typei) (y: ~~ (`𝔅i)) (Qb: ~~ (`𝔅i) → proph (`𝔅i) → iProp Σ)
      (fπ: `𝔅i → proj1_sig (pv_ty ξ)) G γ g EB NL i ps α k (upd: V → M) n m :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E → (∀ v, pc_cstr y v → pc_cstr x (fπ v)) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ (@[κ] &&{↑NllftG; m}&&> @[α]) -∗ £ m -∗
    £ n -∗ £ 1 -∗ £ 4 -∗
    (G &&{↑NllftG}&&> @[κ]) -∗
    (∀ G' wπ, ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗ ▷ Pb x wπ ={E}=∗
       G' ∗ ∃ pm v, gsp_sto γ g EB NL ∗ ⟨π, vsp_lends ps pm k v upd π⟩ ∗ gsp_own γ pm ∗
       (▷ g k v ={E}=∗ ∃ wζ, ⟨π, pc_cstr y (wζ π)⟩ ∗ ▷ Qb y wζ ∗
         (∀ ζi y' wζ', ⌜cell_pmeta y' = cell_pmeta y⌝ -∗ ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ -∗
            ▷ .PC[PrVar 𝔅i ζi] y' wζ' -∗ ▷ Qb y' wζ' -∗ gsp_bdead κ ={↑NllftUsr ∪ ↑NllftUsr2}=∗
            ∃ (QS: iProp Σ) (R: V → iProp Σ), ▷ QS ∗
              (QS -∗ gsp_bdead κ ={EB}=∗ ∃ v', g k v' ∗ R v') ∗
              (gsp_claim γ g EB NL k upd R -∗
                 ▷ ∃ x', ⌜cell_pmeta x' = cell_pmeta x⌝ ∗
                   Pb x' (λ π, fπ (π (PrVar 𝔅i ζi))))))) -∗
    G -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx Pb ={E}=∗ ∃ ζi,
      ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ ∗ proph_constr (PrVar 𝔅i ζi) (pc_cstr y) ∗
      (∃ idx', proph_bor_tok (PrVar 𝔅i ζi) y idx' ∗
         proph_idx_bor_gen κ (PrVar 𝔅i ζi) idx' Qb) ∗ G.
  Proof using All.
    iIntros (HG Hmask Hf) "#LFT #PROPH #UNIQ #SA #Incl £m Lc £1 £4".
    iApply (gsp_lend_proph_map_lazy_gen with "LFT PROPH UNIQ [£m Lc £1 £4]"); [done..|].
    iIntros (pm v) "#Sto Hl Sp F".
    iApply (gsp_lend_start_gen true with "LFT PROPH Sto Hl SA Incl £m Lc £1 £4 Sp F").
    set_solver.
  Qed.

  (** Lazy (L3p) without a share element. *)
  Lemma gsp_lend_proph_map_lazy_unit E κ ξ x idx (Pb: pv_val ξ → pv_proph ξ → iProp Σ)
      (𝔅i: syn_typei) (y: ~~ (`𝔅i)) (Qb: ~~ (`𝔅i) → proph (`𝔅i) → iProp Σ)
      (fπ: `𝔅i → proj1_sig (pv_ty ξ)) G γ g EB NL k (upd: V → M) :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E → (∀ v, pc_cstr y v → pc_cstr x (fπ v)) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ £ 1 -∗ £ 4 -∗
    (G &&{↑NllftG}&&> @[κ]) -∗
    (∀ G' wπ, ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗ ▷ Pb x wπ ={E}=∗
       G' ∗ ∃ pm v, gsp_sto γ g EB NL ∗ ⟨π, vsp_lends vsp_unit pm k v upd π⟩ ∗ gsp_own γ pm ∗
       (▷ g k v ={E}=∗ ∃ wζ, ⟨π, pc_cstr y (wζ π)⟩ ∗ ▷ Qb y wζ ∗
         (∀ ζi y' wζ', ⌜cell_pmeta y' = cell_pmeta y⌝ -∗ ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ -∗
            ▷ .PC[PrVar 𝔅i ζi] y' wζ' -∗ ▷ Qb y' wζ' -∗ gsp_bdead κ ={↑NllftUsr ∪ ↑NllftUsr2}=∗
            ∃ (QS: iProp Σ) (R: V → iProp Σ), ▷ QS ∗
              (QS -∗ gsp_bdead κ ={EB}=∗ ∃ v', g k v' ∗ R v') ∗
              (gsp_claim γ g EB NL k upd R -∗
                 ▷ ∃ x', ⌜cell_pmeta x' = cell_pmeta x⌝ ∗
                   Pb x' (λ π, fπ (π (PrVar 𝔅i ζi))))))) -∗
    G -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx Pb ={E}=∗ ∃ ζi,
      ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ ∗ proph_constr (PrVar 𝔅i ζi) (pc_cstr y) ∗
      (∃ idx', proph_bor_tok (PrVar 𝔅i ζi) y idx' ∗
         proph_idx_bor_gen κ (PrVar 𝔅i ζi) idx' Qb) ∗ G.
  Proof using All.
    iIntros (HG Hmask Hf) "#LFT #PROPH #UNIQ £1 £4".
    iApply (gsp_lend_proph_map_lazy_gen with "LFT PROPH UNIQ [£1 £4]"); [done..|].
    iIntros (pm v) "#Sto Hl Sp F".
    iApply (gsp_lend_start_unit_gen true with "LFT PROPH Sto Hl £1 £4 Sp F").
    set_solver.
  Qed.
End gsp_proph.

Section gsp_ty.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Variable (tyC : ghost_type ℭ).

  (** The stored resources of the instances: ghost values of [tyC]. *)
  Definition gsp_tyg (tid : thread_id) : K → ~~ℭ → iProp Σ := λ _ c, tyC.(gt_gho) c tid.

  (** The ownership of the protocol resource [(γ, p)]. *)
  Definition gsp_gho (γ : gname) (p : ~~𝔄) (tid : thread_id) : iProp Σ :=
    gsp_sto γ (gsp_tyg tid) lazyE gspNL ∗
    (gsp_own γ p ∨ (∃ i α, gsp_reg γ i p α ∗ @[α] ∗ ⌜α ≠ llft_empty⌝) ∨
     (∃ k (upd : ~~ℭ → ~~𝔄),
        gsp_claim γ (gsp_tyg tid) lazyE gspNL k upd (λ v', ⌜upd v' = p⌝))).

  Lemma gsp_gho_own γ p tid :
    gsp_sto γ (gsp_tyg tid) lazyE gspNL -∗ gsp_own γ p -∗ gsp_gho γ p tid.
  Proof. iIntros "$ $". Qed.

  Lemma gsp_gho_share γ i p α tid :
    α ≠ llft_empty →
    gsp_sto γ (gsp_tyg tid) lazyE gspNL -∗ gsp_reg γ i p α -∗ @[α] -∗ gsp_gho γ p tid.
  Proof. iIntros (?) "$ R A". iRight. iLeft. iExists i, α. by iFrame. Qed.

  Lemma gsp_gho_claim γ k (upd : ~~ℭ → ~~𝔄) p tid :
    gsp_sto γ (gsp_tyg tid) lazyE gspNL -∗
    gsp_claim γ (gsp_tyg tid) lazyE gspNL k upd (λ v', ⌜upd v' = p⌝) -∗ gsp_gho γ p tid.
  Proof. iIntros "$ C". iRight. iRight. iExists k, upd. iFrame. Qed.

  (** Settling: a claim is taken (at a mask that contains [lazyE ∪ ↑gspNL]); the result
      is owned, or a dead share. *)
  Lemma gsp_gho_settle E γ p tid :
    lazyE ∪ ↑gspNL ⊆ E →
    gsp_gho γ p tid ={E}=∗ gsp_sto γ (gsp_tyg tid) lazyE gspNL ∗
      (gsp_own γ p ∨ ∃ i α, gsp_reg γ i p α ∗ @[α] ∗ ⌜α ≠ llft_empty⌝).
  Proof.
    iIntros (HE) "[#Sto [Own|[Reg|(%k & %upd & C)]]]"; iFrame "Sto".
    - by iLeft.
    - by iRight.
    - iMod (gsp_claim_take with "Sto C") as (v') "[F ->]".
      { etrans; [|exact HE].
        have ?: (↑NllftUsr ∪ ↑NllftUsr2 : coPset) ⊆ ↑Nllft by rewrite /NllftUsr2; solve_ndisj.
        rewrite /lazyE. set_solver. }
      by iLeft.
  Qed.

  (** Settling to the owned element: the lifetime of a share is ended (with the credit),
      and the share is unregistered. *)
  Lemma gsp_gho_settle_own E γ p tid :
    lazyE ∪ ↑gspNL ⊆ E →
    llft_ctx -∗ gsp_gho γ p tid -∗ £ 1 ={E}=∗ gsp_sto γ (gsp_tyg tid) lazyE gspNL ∗ gsp_own γ p.
  Proof.
    iIntros (HE) "#LFT Gho £".
    have ?: ↑Nllft ⊆ E by etrans; [|exact HE]; rewrite /lazyE; set_solver.
    iMod (gsp_gho_settle with "Gho") as "[#Sto [$|(%i & %α & Reg & α & %Hne)]]"; [done| |];
      iFrame "Sto".
    { by iModIntro. }
    iMod (fupd_mask_subseteq (↑Nllft)) as "Close"; [done|].
    iMod (llftl_end' with "LFT α") as "End"; [done|].
    iMod (lc_fupd_elim_later with "£ End") as "End".
    iMod "End" as "#Dead". iMod "Close" as "_".
    iApply (gsp_unregister with "LFT Sto Reg Dead"). etrans; [|exact HE].
    rewrite /lazyE. set_solver.
  Qed.

End gsp_ty.

Section gsp_ty_def.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Hypothesis (𝔄_const : ∀ (x : ~~𝔄) π1 π2, @vπ 𝔄 x π1 = @vπ 𝔄 x π2).
  Variable (tyC : ghost_type ℭ).

  Program Definition gsp_ty : type (ghostₛ (positiveₛ * 𝔄)) :=
    ty_of_gt ({|
      gt_gho v tid := let '(γ, p) := v in gsp_gho tyC γ p tid;
    |}%I : ghost_type (ghostₛ (positiveₛ * 𝔄))).
  Next Obligation.
    move=> v. unfold indep_interp_of_syn_type in v. fold indep_interp_of_syn_type in v.
    destruct v as [γ v]. move=> π1 π2. specialize (𝔄_const v π1 π2). simpl. by f_equal.
  Qed.
  Next Obligation. done. Qed.

  Lemma gsp_ty_gho γ p d g tid : ty_gho_own gsp_ty (γ, p) d g tid ⊣⊢ gsp_gho tyC γ p tid.
  Proof. done. Qed.
End gsp_ty_def.

Section gsp_lend_uniq.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Hypothesis (𝔄_const : ∀ (x : ~~𝔄) π1 π2, @vπ 𝔄 x π1 = @vπ 𝔄 x π2).
  Variable (tyC : ghost_type ℭ).
  Local Notation gty := (gsp_ty 𝔄_const tyC).

  Local Lemma vbytes_frz_tracked c l : ⊢ vbytes_frz (tracked_ty tyC) l c [].
  Proof.
    iApply vbytes_own_zst; [by rewrite ty_vsize_sized /ty_bsize -ty_mty_eq|].
    by rewrite vbytes_own_sized bytes_own_zst_true.
  Qed.

  Local Lemma vbytes_frz_gty x l : ⊢ vbytes_frz gty l x [].
  Proof.
    iApply vbytes_own_zst; [by rewrite ty_vsize_sized /ty_bsize -ty_mty_eq|].
    by rewrite vbytes_own_sized bytes_own_zst_true.
  Qed.

  (** The lend of the body of a unique borrow of [gty] at [(γ, pm)], for a constant map of
      the lender's element [λ _, pm'], given the start of the lend. *)
  Local Lemma gsp_lend_uniq_gen γ (pm pm' : ~~𝔄) (k : K) ps (s : ~~ (trackedₛ ℭ)) ξi d g idx κ tid l E G :
    Timeless G → lazyE ∪ ↑gspNL ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ⟨π, vsp_lends ps pm k s (λ _, pm') π⟩ -∗
    (∀ pm v, gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗ ⟨π, vsp_lends ps pm k v (λ _, pm') π⟩ -∗
       special_open κ -∗ gsp_own γ pm ={E}=∗
       ▷ gsp_tyg tyC tid k v ∗ gsp_lent_lz γ k κ (λ _, pm')) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £ 2 -∗
    uniq_body gty (γ, pm) ξi d g idx κ tid l ={E}=∗ ∃ ζi ζidx,
      ⟨π, (π (uniq_prvar ((γ, pm) : ~~ (ghostₛ (positiveₛ * 𝔄))) ξi)).1 = (γ, pm')⟩ ∗
      uniq_body (tracked_ty tyC) s ζi d g ζidx κ tid l ∗ G.
  Proof using All.
    iIntros (HT HE) "#LFT #PROPH #UNIQ #Obs Start #Gk G £".
    iDestruct (lc_split 1 1 with "£") as "[£1 £1']".
    iIntros "(%κp & %γo & #Inclp & (Gho & Tok) & ⧗ & #Bor)".
    have ?: ↑Nllft ∪ ↑prophN ⊆ E.
    { etrans; [|done]. rewrite /lazyE. set_solver. }
    have ?: lazyE ⊆ E by set_solver.
    iMod (ghost_var_alloc (lstate_triv s)) as (γn) "[Ghn Ghn']".
    set x : ~~ (ghostₛ (positiveₛ * 𝔄)) := (γ, pm).
    set x' : ~~ (ghostₛ (positiveₛ * 𝔄)) := (γ, pm').
    set fπ := λ (cc: (uniq_cellₛ (trackedₛ ℭ))),
      ((x' : ghostₛ (positiveₛ * 𝔄), ([], (1%positive, (1%positive, 1%positive)))) :
        uniq_cellₛ (ghostₛ (positiveₛ * 𝔄))).
    iMod (gsp_lend_proph_map_lazy_gen E κ (uniq_prvar x ξi) (uniq_cell x d g γo) idx
      (uniq_gbody κp gty (syn_pmeta x) tid l) (uniq_cell_tyi s) (uniq_cell s d g γn)
      (uniq_gbody κ (tracked_ty tyC) (syn_pmeta s) tid l) fπ G γ _ lazyE gspNL ps k (λ _, pm')
      with "LFT PROPH UNIQ Start Gk [Gho Ghn' £1 £1'] G Tok Bor")
      as (ζi) "(#Obs' & _ & Bor' & G)"; [rewrite /lazyE in HE; set_solver| | |].
    { intros v _. by apply pc_cstr_uniq_intro. }
    { iIntros (G' wπ ?) "#G'k G' Body".
      iMod (uniq_gbody_triv_open with "Gho Body") as "(_ & Gho & Gho' & P)".
      iMod (uniq_payload_force with "[] G' £1 P") as "(G' & #⧖ & GhoP & _)"; [done| |].
      { iApply (guards_transitive with "G'k []"). iApply lft_incl_static. }
      iMod (gsp_gho_settle_own with "LFT GhoP £1'") as "[#Sto Own]"; [done|].
      iModIntro. iFrame "G'". iExists pm, s. iFrame "Sto Obs Own". iIntros "C".
      iModIntro. iExists (uniq_cellπ s [] d g γn).
      iSplitR. { iApply proph_obs_true=> π. by apply pc_cstr_cellπ. }
      iSplitL "Ghn' C".
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ [] with "Ghn'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. iFrame "⧖ C". iApply vbytes_frz_tracked. }
      (* the way back, in the back-map: store the final new body lazily *)
      iIntros (ζi y' wζ' Eqζ) "_ _ Body #Dead".
      iEval (rewrite /uniq_gbody) in "Body".
      iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (r) "(Ok & _ & _ & C)".
      iMod (ghost_var_update_halves (lstate_triv x') with "Gho Gho'") as "[Gho _]".
      iModIntro.
      iExists (pat_ok κ p ∗ leaf_contents κ (tracked_ty tyC) (syn_pmeta s) p r
        (λ π, (wζ' π).1) (λ π, (wζ' π).2.1) (cell_d y') (cell_g y') tid l)%I,
        (λ v', ⌜(λ _ : ~~ℭ, pm') v' = pm'⌝)%I.
      iSplitL "Ok C". { iNext. iFrame. }
      iSplitR.
      { (* the settle law: force the component with the dead token *)
        iIntros "[#Ok C] #D".
        iDestruct "D" as (κ') "[#Incl' #Dead']".
        iMod (llftl_incl_dead_implies_dead with "LFT Incl' Dead'") as "#†κ";
          [apply lazyE_NllftG|].
        iDestruct (leaf_contents_unblock with "LFT Ok †κ C") as "U".
        iMod (fupd_mask_mono with "U") as (fv' fbs') "[_ Upd]"; [apply lazyB_lazyE|].
        iMod (guarded_upd_run _ _ _ _ (@[static]) with "[] [] Upd")
          as "(_ & %d' & %g' & _ & %c & _ & _ & Gh)"; [done|iApply guards_refl|
          iApply llftl_tok_unit|].
        iModIntro. iExists c. by iFrame "Gh". }
      (* the old body, at the constant value [(γ, pm')], from the claim *)
      iIntros "Cl". iNext. iExists (uniq_cell x' d g γo).
      iSplit. { iPureIntro. by rewrite !cell_pmeta_uniq_cell !syn_pmeta_sized. }
      rewrite (_ : syn_pmeta x = syn_pmeta x'); [|by rewrite !syn_pmeta_sized].
      iApply (uniq_gbody_triv_close' _ _ _ _ _ _ [] with "Gho"); [done|done|].
      iSplitR; [iApply vbytes_frz_gty|]. iApply guarded_upd_intro. iModIntro. iFrame "⧖".
      rewrite gsp_ty_gho. by iApply (gsp_gho_claim with "Sto Cl"). }
    iDestruct "Bor'" as (ζidx) "[Tok' #Bor']".
    iModIntro. iExists ζi, ζidx. iFrame "G".
    iSplitR. { iApply (proph_obs_impl with "Obs'")=> π ->. done. }
    iExists κ, γn. iFrame "Tok' Bor' ⧗ Ghn". rewrite /uniq_pat_lft. iApply guards_refl.
  Qed.

  (** (L3p) for the body of a unique borrow, out of a registered share [ps]: the body of a
      unique borrow at [κ] of the protocol resource [(γ, pm)] becomes the body of a fresh
      unique borrow at [κ] of the component [s] at [k] (as [tracked_ty tyC], at the same
      location), given the lending law with the constant map [λ _, pm'] of the lender's
      element, and an inclusion of [κ] in the lifetime [α] of the share with [m] laters. The
      old borrow is resolved to [(γ, pm')]. When [κ] ends, the final value of
      the component is stored back lazily; the old borrow gets the claim of the lend
      (the claim case of [gsp_ty]), which settles to [gsp_own γ pm'] at a mask that
      contains [lazyE ∪ ↑gspNL] ([gsp_gho_settle]). *)
  Lemma gsp_lend_uniq γ i ps α (pm pm' : ~~𝔄) (k : K) (s : ~~ (trackedₛ ℭ))
      ξi d g idx κ tid l E G n m :
    Timeless G → lazyE ∪ ↑gspNL ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ⟨π, vsp_lends ps pm k s (λ _, pm') π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ (@[κ] &&{↑NllftG; m}&&> @[α]) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £ 7 -∗ £ n -∗ £ m -∗
    uniq_body gty (γ, pm) ξi d g idx κ tid l ={E}=∗ ∃ ζi ζidx,
      ⟨π, (π (uniq_prvar ((γ, pm) : ~~ (ghostₛ (positiveₛ * 𝔄))) ξi)).1 = (γ, pm')⟩ ∗
      uniq_body (tracked_ty tyC) s ζi d g ζidx κ tid l ∗ G.
  Proof using All.
    iIntros (HT HE) "#LFT #PROPH #UNIQ #Obs #Ga #Incl #Gk G £ Lc £m".
    iDestruct (lc_split 2 5 with "£") as "[£1 £5]".
    iDestruct (lc_split 1 4 with "£5") as "[£1' £4]".
    iApply (gsp_lend_uniq_gen with "LFT PROPH UNIQ Obs [Lc £m £1' £4] Gk G £1"); [done..|].
    iIntros (pm0 v) "#Sto Hl Sp F".
    iApply (gsp_lend_start_gen true with "LFT PROPH Sto Hl Ga Incl £m Lc £1' £4 Sp F").
    etrans; [|exact HE]. rewrite /lazyE. set_solver.
  Qed.

  (** (L3p) for the body of a unique borrow, without a share element. *)
  Lemma gsp_lend_uniq_unit γ (pm pm' : ~~𝔄) (k : K) (s : ~~ (trackedₛ ℭ))
      ξi d g idx κ tid l E G :
    Timeless G → lazyE ∪ ↑gspNL ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ⟨π, vsp_lends vsp_unit pm k s (λ _, pm') π⟩ -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £ 7 -∗
    uniq_body gty (γ, pm) ξi d g idx κ tid l ={E}=∗ ∃ ζi ζidx,
      ⟨π, (π (uniq_prvar ((γ, pm) : ~~ (ghostₛ (positiveₛ * 𝔄))) ξi)).1 = (γ, pm')⟩ ∗
      uniq_body (tracked_ty tyC) s ζi d g ζidx κ tid l ∗ G.
  Proof using All.
    iIntros (HT HE) "#LFT #PROPH #UNIQ #Obs #Gk G £".
    iDestruct (lc_split 2 5 with "£") as "[£1 £5]".
    iDestruct (lc_split 1 4 with "£5") as "[£1' £4]".
    iApply (gsp_lend_uniq_gen with "LFT PROPH UNIQ Obs [£1' £4] Gk G £1"); [done..|].
    iIntros (pm0 v) "#Sto Hl Sp F".
    iApply (gsp_lend_start_unit_gen true with "LFT PROPH Sto Hl £1' £4 Sp F").
    etrans; [|exact HE]. rewrite /lazyE. set_solver.
  Qed.
End gsp_lend_uniq.

(** ** Lends from owned elements

    The lender's element [pm] is owned and consumed by the lend: there is no restored lender,
    so the map [upd] of the lender's element may depend on the final value of the component.
    [gsp_lend_owned] (and [gsp_lend_owned_unit], without a share element) starts the lend
    from [gsp_own γ pm]. It puts the element into a fresh prophetic borrow at [κ] of a
    variable [ξ] of type [boolₛ * trackedₛ ℭ] ([gsp_lent_body]: the owned element at a value
    [(false, _)], the claim at a value [(true, _)]) and lends out of it with
    [gsp_lend_proph_map_lazy_gen]. The variable [ξ] is resolved to [(true, v)], where [v] is
    the final value of the new borrow of the component. The settle law runs at [lazyE], as
    for [gsp_lend_uniq]; it keeps the controller of the new borrow and gives the residue
    [gsp_lent_res]: the second component of [ξ] equals the stored value (an equalizer under a
    later). The lender's part is the claim object [gsp_lent_own]: after [κ], it gives back
    [gsp_own γ (upd v')] with an observation that [v'] is the final value of the new borrow
    ([gsp_lent_unblock], at a mask that contains [lazyE ∪ ↑gspNL]). *)
Section gsp_lend_owned.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Variable (tyC : ghost_type ℭ).

  Local Notation lentₛ := (prodₛ boolₛ (trackedₛ ℭ)).

  (** The prophecy variable of the lender's element of an owned lend. *)
  Definition gsp_lentξ (i : inh_syn_type lentₛ) (ξi : positive) : proph_var :=
    PrVar (lentₛ ↾ i) ξi.

  (** The residue of an owned lend at the stored value [v']. *)
  Definition gsp_lent_res (i : inh_syn_type lentₛ) (ξi : positive) (v' : ~~ℭ) : iProp Σ :=
    (▷ ((λ π, (π (gsp_lentξ i ξi) : lentₛ).2) :== @vπ (trackedₛ ℭ) v'))%I.

  (** The body of the borrow of the lender's element: before the lend, the owned element
      (with a constant prophecy whose flag is [false]); after it, the claim. *)
  Definition gsp_lent_body γ k (upd : ~~ℭ → ~~𝔄) i ξi (pm : ~~𝔄) tid
      (x : ~~ lentₛ) (wπ : proph lentₛ) : iProp Σ :=
    if x.1 then gsp_claim γ (gsp_tyg tyC tid) lazyE gspNL k upd (gsp_lent_res i ξi)
    else (∃ c, ⌜∀ π, wπ π = (false, c)⌝ ∗ gsp_own γ pm)%I.

  (** The claim object of an owned lend of [k] at [κ], for the new borrow [ζi]. *)
  Definition gsp_lent_own γ k (upd : ~~ℭ → ~~𝔄) κ (ζi : positive) tid : iProp Σ :=
    (∃ i ξi pm (s0 : ~~ (trackedₛ ℭ)), gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL ∗ £ 2 ∗
      ⟨π, π (gsp_lentξ i ξi) = ((true, (π (uniq_prvar s0 ζi)).1) : lentₛ)⟩ ∗
      ([†κ] ={↑Nllft}=∗ ▷ ∃ x' wπ', .PC[gsp_lentξ i ξi] x' wπ' ∗
        gsp_lent_body γ k upd i ξi pm tid x' wπ'))%I.

  Local Lemma uniq_prvar_fst_irrel {𝔅} (x x' : ~~𝔅) ξi (π : proph_asn) :
    (π (uniq_prvar x ξi)).1 = (π (uniq_prvar x' ξi)).1.
  Proof.
    rewrite /uniq_prvar /uniq_cell_tyi.
    generalize (to_inh_syn_type (uniq_cell_dflt (@vπ 𝔅 x inhabitant))) as i.
    generalize (to_inh_syn_type (uniq_cell_dflt (@vπ 𝔅 x' inhabitant))) as i'.
    intros i' i. by rewrite (proof_irrel i i').
  Qed.

  (** After [κ], the claim object gives the lender's element at the stored value [v'], which
      is the final value of the new borrow. *)
  Lemma gsp_lent_unblock E γ k (upd : ~~ℭ → ~~𝔄) κ ζi tid :
    lazyE ∪ ↑gspNL ⊆ E →
    proph_ctx -∗ [†κ] -∗ gsp_lent_own γ k upd κ ζi tid ={E}=∗ ∃ v' : ~~ℭ,
      gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL ∗ gsp_own γ (upd v') ∗
      ⟨π, @vπ (trackedₛ ℭ) v' π = (π (uniq_prvar (v' : ~~ (trackedₛ ℭ)) ζi)).1⟩.
  Proof.
    iIntros (HE) "#PROPH #†κ (%i & %ξi & %pm & %s0 & #Sto & £ & #Link & Lend)".
    have ?: ↑Nllft ⊆ E by etrans; [|exact HE]; rewrite /lazyE; set_solver.
    have ?: ↑prophN ⊆ E by etrans; [|exact HE]; rewrite /lazyE; set_solver.
    iDestruct (lc_split 1 1 with "£") as "[£1 £2]".
    iMod (fupd_mask_subseteq (↑Nllft)) as "Close"; [done|].
    iMod ("Lend" with "†κ") as "Body". iMod "Close" as "_".
    iMod (lc_fupd_elim_later with "£1 Body") as (x' wπ') "[Pc Body]".
    destruct x' as [[|] c']; rewrite /gsp_lent_body /=.
    - iMod (gsp_claim_take with "Sto Body") as (v') "[Own Res]".
      { etrans; [|exact HE].
        have ?: (↑NllftUsr ∪ ↑NllftUsr2 : coPset) ⊆ ↑Nllft by rewrite /NllftUsr2; solve_ndisj.
        rewrite /lazyE. set_solver. }
      iMod (lc_fupd_elim_later with "£2 Res") as "Res".
      iMod (proph_eqz_const_obs _ (@vπ (trackedₛ ℭ) v' inhabitant) with "[Res]") as "#O";
        [done| |].
      { iApply (proph_eqz_eq with "Res"); [done|]. fun_ext=> π. apply (gt_const _ tyC). }
      iModIntro. iExists v'. iFrame "Sto Own". iCombine "Link O" as "LO".
      iApply (proph_obs_impl with "LO"). intros π [Hl Hv]. rewrite Hl /= in Hv.
      rewrite (uniq_prvar_fst_irrel _ s0) Hv. apply (gt_const _ tyC).
    - iDestruct "Body" as (c) "[%Hc _]".
      iDestruct (proph_ctrl_eqz with "PROPH Pc") as "Eqz".
      iMod (proph_eqz_const_obs _ (false, c) with "[Eqz]") as "O"; [done| |].
      { iApply (proph_eqz_eq with "Eqz"); [done|]. by fun_ext. }
      iCombine "Link O" as "LO".
      iMod (proph_obs_sat with "PROPH LO") as %(π & Hl & Ho); [done|].
      by rewrite Hl in Ho.
  Qed.

  (** The lend from the owned element [pm], given the start of the lend. *)
  Local Lemma gsp_lend_owned_gen γ (pm : ~~𝔄) (upd : ~~ℭ → ~~𝔄) (k : K) ps
      (s : ~~ (trackedₛ ℭ)) d g κ tid l E G :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗
    ⟨π, vsp_lends ps pm k s upd π⟩ -∗
    (∀ pm v, gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗ ⟨π, vsp_lends ps pm k v upd π⟩ -∗
       special_open κ -∗ gsp_own γ pm ={E}=∗
       ▷ gsp_tyg tyC tid k v ∗ gsp_lent_lz γ k κ upd) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ ⧖(S d `max` g) -∗ ⧗1 -∗ £ 2 -∗ gsp_own γ pm ={E}=∗
    ∃ ζi ζidx, uniq_body (tracked_ty tyC) s ζi d g ζidx κ tid l ∗
      gsp_lent_own γ k upd κ ζi tid ∗ G.
  Proof using All.
    iIntros (HT HE) "#LFT #PROPH #UNIQ #Sto #Obs Start #Gk G #⧖ ⧗ £ Own".
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { etrans; [|exact HE]. rewrite /lazyE. set_solver. }
    have ?: ↑prophN ∪ ↑uniqN ⊆ E. { etrans; [|exact HE]. rewrite /lazyE. set_solver. }
    have ?: ↑Nllft ⊆ E by set_solver.
    set c0 := @vπ (trackedₛ ℭ) s inhabitant.
    set i : inh_syn_type lentₛ := to_inh_syn_type ((false, c0) : lentₛ).
    iMod (proph_loan_intro (lentₛ ↾ i) E ((false, s) : ~~ lentₛ) with "PROPH UNIQ")
      as (ξi) "Loan"; [by exists (false, c0)|done|].
    iMod (proph_loan_borrow_gen_pc E κ (gsp_lentξ i ξi) ((false, s) : ~~ lentₛ)
      (λ _, (false, c0)) (gsp_lent_body γ k upd i ξi pm tid) with "LFT UNIQ [] Loan [Own]")
      as (idx) "(Tok & #Bor & Lend)"; [done| | |].
    { by iApply proph_obs_true. }
    { iNext. rewrite /gsp_lent_body /=. iExists c0. by iFrame "Own". }
    iMod (ghost_var_alloc (lstate_triv s)) as (γn) "[Ghn Ghn']".
    set fπ := λ (cc: (uniq_cellₛ (trackedₛ ℭ))), ((true, cc.1) : lentₛ).
    iMod (gsp_lend_proph_map_lazy_gen E κ (gsp_lentξ i ξi) ((false, s) : ~~ lentₛ) idx
      (gsp_lent_body γ k upd i ξi pm tid) (uniq_cell_tyi s) (uniq_cell s d g γn)
      (uniq_gbody κ (tracked_ty tyC) (syn_pmeta s) tid l) fπ G γ _ lazyE gspNL ps k upd
      with "LFT PROPH UNIQ Start Gk [Ghn'] G Tok Bor")
      as (ζi) "(#Link & _ & Bor' & G)"; [done|done| |].
    { iIntros (G' wπ ?) "_ G' Body".
      rewrite /gsp_lent_body /=.
      iMod (bi.later_exist_except_0 with "Body") as (c) "[_ >Own]".
      iModIntro. iFrame "G'". iExists pm, s. iFrame "Sto Obs Own". iIntros "C".
      iModIntro. iExists (uniq_cellπ s [] d g γn).
      iSplitR. { iApply proph_obs_true=> π. by apply pc_cstr_cellπ. }
      iSplitL "Ghn' C".
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ [] with "Ghn'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. iFrame "⧖ C".
        iApply (vbytes_frz_tracked tyC). }
      (* the way back, in the back-map: store the final new body lazily, with the
         controller of the new borrow *)
      iIntros (ζi y' wζ' Eqζ) "#Link Pc Body #Dead".
      iEval (rewrite /uniq_gbody) in "Body".
      iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (r) "(Ok & >%Hw0 & _ & C)".
      iModIntro.
      iExists (pat_ok κ p ∗ leaf_contents κ (tracked_ty tyC) (syn_pmeta s) p r
        (λ π, (wζ' π).1) (λ π, (wζ' π).2.1) (cell_d y') (cell_g y') tid l ∗
        .PC[PrVar (uniq_cell_tyi s) ζi] y' wζ')%I, (gsp_lent_res i ξi).
      iSplitL "Ok C Pc". { iNext. iFrame. }
      iSplitR.
      { (* the settle law: force the component with the dead token; the residue is the
           equalizer of the final value *)
        iIntros "(#Ok & C & Pc) #D".
        iDestruct "D" as (κ') "[#Incl' #Dead']".
        iMod (llftl_incl_dead_implies_dead with "LFT Incl' Dead'") as "#†κ";
          [apply lazyE_NllftG|].
        iDestruct (leaf_contents_unblock with "LFT Ok †κ C") as "U".
        iMod (fupd_mask_mono with "U") as (fv' fbs') "[B Upd]"; [apply lazyB_lazyE|].
        iDestruct "B" as (x0 Hx0 Hpm) "B".
        iDestruct (vbytes_frz_pbrel_all with "B") as %Hall.
        iMod (guarded_upd_run _ _ _ _ (@[static]) with "[] [] Upd")
          as "(_ & %d' & %g' & _ & %v' & %Hv' & Rel & Gh)"; [done|iApply guards_refl|
          iApply llftl_tok_unit|].
        iModIntro. iExists v'. iFrame "Gh". rewrite /gsp_lent_res.
        iDestruct (place_rfn_brel_rel with "Rel") as "Rel".
        iDestruct (place_rfn_rel_eqz with "Rel") as "Eqz". iNext.
        iDestruct (uniq_ctrl_eqz_fst _ _ _ _ (vπ v') fbs' with "PROPH [] Pc [Eqz]") as "Eqz".
        { iApply proph_obs_true=> π. split; [done|apply Hall; by rewrite Hv' Hx0]. }
        { iApply (proph_eqz_eq with "Eqz"); [|done]. fun_ext=>π /=.
          by rewrite (prfn_place_v_ok _ _ Hw0). }
        iApply (proph_eqz_modify with "[] Eqz").
        iApply (proph_obs_impl with "Link")=> π ->. done. }
      (* the lender's element: the claim *)
      iIntros "Cl". iNext. iExists ((true, s) : ~~ lentₛ). iSplit; [done|].
      by rewrite /gsp_lent_body /=. }
    iDestruct "Bor'" as (ζidx) "[Tok' #Bor']".
    iModIntro. iExists ζi, ζidx. iFrame "G".
    iSplitL "Tok' ⧗ Ghn".
    { iExists κ, γn. iFrame "Tok' Bor' ⧗ Ghn". rewrite /uniq_pat_lft. iApply guards_refl. }
    iExists i, ξi, pm, s. iFrame "Sto £ Lend". done.
  Qed.

  (** A lend from the owned element [pm], out of a registered share [ps]: the element
      becomes the body of a fresh unique borrow at [κ] of the component [s] at [k] (as
      [tracked_ty tyC], at any location [l]) and the claim object of the lend, given the
      lending law with any map [upd] of the lender's element and an inclusion of [κ] in
      the lifetime [α] of the share with [m] laters. *)
  Lemma gsp_lend_owned γ i ps α (pm : ~~𝔄) (upd : ~~ℭ → ~~𝔄) (k : K) (s : ~~ (trackedₛ ℭ))
      d g κ tid l E G n m :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗
    ⟨π, vsp_lends ps pm k s upd π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ (@[κ] &&{↑NllftG; m}&&> @[α]) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ ⧖(S d `max` g) -∗ ⧗1 -∗ £ 7 -∗ £ n -∗ £ m -∗
    gsp_own γ pm ={E}=∗ ∃ ζi ζidx,
      uniq_body (tracked_ty tyC) s ζi d g ζidx κ tid l ∗ gsp_lent_own γ k upd κ ζi tid ∗ G.
  Proof using All.
    iIntros (HT HE) "#LFT #PROPH #UNIQ #Sto #Obs #Ga #Incl #Gk G #⧖ ⧗ £ Lc £m Own".
    iDestruct (lc_split 2 5 with "£") as "[£2 £5]".
    iDestruct (lc_split 1 4 with "£5") as "[£1 £4]".
    iApply (gsp_lend_owned_gen with "LFT PROPH UNIQ Sto Obs [Lc £m £1 £4] Gk G ⧖ ⧗ £2 Own");
      [done..|].
    iIntros (pm0 v) "_ Hl Sp F".
    iApply (gsp_lend_start_gen true with "LFT PROPH Sto Hl Ga Incl £m Lc £1 £4 Sp F").
    etrans; [|exact HE]. rewrite /lazyE. set_solver.
  Qed.

  (** A lend from the owned element, without a share element. *)
  Lemma gsp_lend_owned_unit γ (pm : ~~𝔄) (upd : ~~ℭ → ~~𝔄) (k : K) (s : ~~ (trackedₛ ℭ))
      d g κ tid l E G :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗
    ⟨π, vsp_lends vsp_unit pm k s upd π⟩ -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ ⧖(S d `max` g) -∗ ⧗1 -∗ £ 7 -∗
    gsp_own γ pm ={E}=∗ ∃ ζi ζidx,
      uniq_body (tracked_ty tyC) s ζi d g ζidx κ tid l ∗ gsp_lent_own γ k upd κ ζi tid ∗ G.
  Proof using All.
    iIntros (HT HE) "#LFT #PROPH #UNIQ #Sto #Obs #Gk G #⧖ ⧗ £ Own".
    iDestruct (lc_split 2 5 with "£") as "[£2 £5]".
    iDestruct (lc_split 1 4 with "£5") as "[£1 £4]".
    iApply (gsp_lend_owned_gen with "LFT PROPH UNIQ Sto Obs [£1 £4] Gk G ⧖ ⧗ £2 Own");
      [done..|].
    iIntros (pm0 v) "_ Hl Sp F".
    iApply (gsp_lend_start_unit_gen true with "LFT PROPH Sto Hl £1 £4 Sp F").
    etrans; [|exact HE]. rewrite /lazyE. set_solver.
  Qed.
End gsp_lend_owned.
