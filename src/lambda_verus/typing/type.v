From iris.algebra Require Import numbers list dfrac_agree.
From iris.base_logic.lib Require Export ghost_var.
From lrust.util Require Export basic vector update fancy_lists cancellable cancellable_na_invariants.
From lrust.prophecy Require Export prophecy.
From lrust.lang Require Export proofmode notation heap.
From lrust.typing Require Export base uniq_cmra lstate.
From lrust.typing Require Export lft_contexts.
From lrust.typing Require Export lifetime.
From lrust.lifetime Require Import lifetime_full.
From lrust.lifetime Require Export guarded_bor.
From lrust.typing Require Export gcont.
From guarding.lib Require Import fractional cancellable.
From guarding.lib Require Export vcounting.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅 ℭ: syn_type) (𝔄l 𝔅l: syn_typel).

Global Instance AbstractByte_countable : Countable AbstractByte.
Proof.
  refine (inj_countable'
    (λ b, match b with Uninit => None | Init z p => Some (z, p) end)
    (λ o, match o with None => Uninit | Some (z, p) => Init z p end) _).
  by intros [].
Qed.

Class typeG Σ := TypeG {
  #[global] type_lrustGS :: lrustGS Σ;
  #[global] type_prophG :: prophG Σ;
  #[global] type_uniqG :: uniqG Σ;
  #[global] type_lftGS :: llft_logicGS Σ;
  #[global] type_lcntGS :: lcntGS Σ;
  #[global] type_frac_logicG :: frac_logicG Σ;
  #[global] type_ecInv_logicΣ :: ecInv_logicG Σ;
  #[global] type_agree_pairΣ :: inG Σ (dfrac_agreeR (leibnizO nat));
  (** The states of the pinned bodies of unique borrows (see [uniq_util.v]). *)
  #[global] type_lstate_ghost_varG :: ghost_varG Σ ltype_state;
  (** The registry of the cells (see [gcont.v]). *)
  #[global] type_gcellsGS :: gcellsGS Σ;
  (** The counting instances of the byte backends (see [bytes_backend.v]). *)
  #[global] type_vcounting_logicG :: vcounting_logicG thin_ptr fbyte Σ
}.

Definition lrustN := nroot .@ "lrust".
Definition shrN := lrustN .@ "shr".

Definition thread_id := na_inv_pool_name.

(** * Sharing *)

(** About steps in the sharing law [ty_share]. As in RustBelt, the sharing law ends in a
    step-update [|={E}▷=>^d |={E}=> …] whose number of steps is the depth [d] of the
    ownership predicate. A structural type uses the steps to look under the laters in
    front of its contents: [own_ty] takes one step to turn the borrow of the
    [▷ gho_own] of its contents into a borrow of [gho_own], and [&uniq] takes one step
    to strip the later in front of the lazy contents of its borrow (whose ownership
    predicate also gives the persistent predicate that the recursive call needs). Both decrease the depth by one, so [d] steps suffice. A
    product shares its components in parallel (splitting the guard [G] in halves), so
    the number of steps does not grow with the width of the type.

    The sharing law is also given the persistent predicate [ty_gho_pers]. This is what
    lets [&uniq] unnest the borrow of its contents right away: the persistent part of
    the inner borrow is in the persistent predicate of [&uniq], not under a later. The
    payload of [&uniq] is lazy (see [uniq_payload]): [&uniq] opens the borrow of its
    contents before its step and runs the lazy update after the step, so the step count
    stays [d].

    Taking no steps and keeping laters ([▷^k]) in front of both the borrowed ownership
    predicate and the resulting sharing predicate instead would not work for [&uniq] below
    [own_ty], which needs non-timeless information from under those laters right away.

    Callers pay for the steps with later credits (e.g. obtained from time receipts, as in
    [resolve_uniq_body]) or with program steps. *)

Section guards_sep.
  Context `{!typeG Σ}.

  (** A guard of a persistent proposition and a guard of another proposition by the
      same left-hand side can be combined. *)
  Lemma guards_sep_pers (P Q1 Q2 : iProp Σ) F n :
    Persistent Q1 →
    (P &&{F; n}&&> Q1) -∗ (P &&{F; n}&&> Q2) -∗ (P &&{F; n}&&> Q1 ∗ Q2).
  Proof.
    iIntros (?) "#G1 #G2".
    iAssert (P &&{F; n}&&> ∃ _: unit, Q2)%I as "#G2'".
    { iApply (guards_transitive_left with "G2"). iApply guards_weaken.
      iIntros "!> Q2". iSplitL; [by iExists ()|]. by iIntros "[% $]". }
    iDestruct (guards_strengthen_exists unit P Q1 (λ _, Q1) (λ _, Q2) F n
      (λ _, bi.and_elim_l _ _) _ with "G1 G2'") as "G".
    iApply (guards_transitive_left with "G"). iApply guards_weaken.
    iIntros "!> [%u [Q2 #Q1]]". iFrame "Q1 Q2". iIntros "[_ Q2]". iExists u. by iFrame.
  Qed.
End guards_sep.

Section share_util.
  Context `{!typeG Σ}.

  (** A guard of the tokens of two lifetimes is a guard of the token of their
      intersection. *)
  Lemma guards_llft_glb (W: iProp Σ) κ κ' F n :
    (W &&{F; n}&&> @[κ]) -∗ (W &&{F; n}&&> @[κ']) -∗ (W &&{F; n}&&> @[κ ⊓ κ']).
  Proof.
    iIntros "A B". iApply (guards_and_point with "A B"); [exact: point_prop_llft_alive|].
    by rewrite llftl_tok_inter_and.
  Qed.

  (** Taking a step to remove the later in front of the contents of a borrow. *)
  Lemma llftl_bor_later_step E κ G P :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} (▷ P) ={E}=∗ ▷ |={E}=> G ∗ &{κ} P.
  Proof.
    iIntros (??) "#LFT #Gκ G Bor".
    iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[P Back]"; [done|].
    iModIntro. iNext. iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [done|].
    iMod ("Back" $! P with "[P]") as "[$ $]"; [|done].
    iSplitR "P"; [|done]. iIntros "!> P". iModIntro. by iNext.
  Qed.

  (** Reading a persistent consequence of the contents of a borrow, given a guard for
      [κ]. The borrow is kept. *)
  Lemma llftl_bor_guarded_extract E κ G P Q :
    Timeless G → Persistent Q → ↑Nllft ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} P -∗ □ (P -∗ Q) ={E}=∗
      G ∗ &{κ} P ∗ ▷ Q.
  Proof.
    iIntros (???) "#LFT #Gκ G Bor #PQ".
    iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[P Back]"; [done|].
    iAssert (▷ Q)%I as "#Q". { iNext. by iApply "PQ". }
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [done|].
    iMod ("Back" $! P with "[P]") as "[$ $]".
    { iSplitR "P"; [|done]. iIntros "!> P". by iModIntro. }
    iMod "Upd" as "_". by iModIntro.
  Qed.

  (** Running two sharing-like step-updates in parallel, each with half of a guard for
      [κ]. This is how a product shares its components without adding up the steps. *)
  Lemma share_par E κ G n (S1 S2: iProp Σ) :
    Timeless G → ↑NllftG ⊆ E →
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    (∀ H, ⌜Timeless H⌝ -∗ (H &&{↑NllftG}&&> @[κ]) -∗ H ={E}=∗ |={E}▷=>^n |={E}=> H ∗ S1) -∗
    (∀ H, ⌜Timeless H⌝ -∗ (H &&{↑NllftG}&&> @[κ]) -∗ H ={E}=∗ |={E}▷=>^n |={E}=> H ∗ S2) ={E}=∗
      |={E}▷=>^n |={E}=> G ∗ S1 ∗ S2.
  Proof.
    iIntros (??) "#Gκ G Sh1 Sh2".
    iMod (fractional.frac_split_guard_in_half with "G Gκ") as (γ) "[H1 [H2 [#Gh #Back]]]";
      [done|].
    iMod ("Sh1" with "[%] Gh H1") as "Sh1"; [apply _|].
    iMod ("Sh2" with "[%] Gh H2") as "Sh2"; [apply _|].
    iCombine "Sh1 Sh2" as "Sh". iModIntro. iApply (step_fupdN_wand with "Sh").
    iIntros "[>[H1 $] >[H2 $]]". iApply (fupd_mask_mono with "[H1 H2]"); [done|].
    iApply ("Back" with "H1 H2").
  Qed.

  (** Reading a persistent proposition out of a borrow, given a guard for [κ]. *)
  Lemma llftl_bor_guarded_pers E κ G P :
    Timeless G → Persistent P → ↑Nllft ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} P ={E}=∗ G ∗ ▷ P.
  Proof.
    iIntros (???) "#LFT #Gκ G Bor".
    iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[#P Back]"; [done..|].
    iDestruct ("Back" $! P with "[]") as "Close". { iFrame "P". iIntros "!> H". by iModIntro. }
    iMod (fupd_mask_mono with "Close") as "[_ $]"; [done|]. by iModIntro.
  Qed.
End share_util.

(** * Guarded updates

    [guarded_upd E P Q] is a fancy update (with mask [E]) to [Q] that can only be run
    given a guard for [P]: whoever runs it lends it a timeless proposition [G] that
    guards [P], and gets [G] back. This is how lazy contents can depend on a lifetime
    being alive. The payload of [&uniq] ([uniq_payload]) is a guarded update for the
    lifetime of the referent type, so that running it can open borrows at that lifetime
    (e.g. the restored inner borrow of a nested [&uniq &uniq], see
    [typing/place_puniq.v]); the pending ownership of a blocked leaf of a place
    ([uniq_blocked_owned]) is a guarded update too. *)
Section guarded_upd.
  Context `{!typeG Σ}.

  Definition guarded_upd (E: coPset) (P Q: iProp Σ) : iProp Σ :=
    ∀ G, ⌜Timeless G⌝ -∗ (G &&{↑NllftG}&&> P) -∗ G ={E}=∗ G ∗ Q.

  Global Instance guarded_upd_ne E P : NonExpansive (guarded_upd E P).
  Proof. solve_proper. Qed.
  Global Instance guarded_upd_proper E P : Proper ((≡) ==> (≡)) (guarded_upd E P).
  Proof. solve_proper. Qed.

  Lemma guarded_upd_intro E P Q : (|={E}=> Q) -∗ guarded_upd E P Q.
  Proof. iIntros "Q" (G ?) "_ G". iMod "Q". by iFrame. Qed.

  Lemma guarded_upd_run E E' P Q G :
    Timeless G → E ⊆ E' →
    (G &&{↑NllftG}&&> P) -∗ G -∗ guarded_upd E P Q ={E'}=∗ G ∗ Q.
  Proof. iIntros (??) "Gk G Upd". iApply (fupd_mask_mono with "(Upd [%] Gk G)"); done. Qed.

  (** Mapping, where the map may use the guard. *)
  Lemma guarded_upd_wand E P Q Q' :
    (∀ G, ⌜Timeless G⌝ -∗ (G &&{↑NllftG}&&> P) -∗ G -∗ Q ={E}=∗ G ∗ Q') -∗
    guarded_upd E P Q -∗ guarded_upd E P Q'.
  Proof.
    iIntros "W Upd" (G ?) "#Gk G". iMod ("Upd" with "[//] Gk G") as "[G Q]".
    iApply ("W" with "[//] Gk G Q").
  Qed.

  Lemma guarded_upd_mono E P Q Q' :
    (Q ={E}=∗ Q') -∗ guarded_upd E P Q -∗ guarded_upd E P Q'.
  Proof.
    iIntros "W". iApply guarded_upd_wand. iIntros (G ?) "_ $ Q". by iApply "W".
  Qed.

  Lemma guarded_upd_weaken E P P' Q :
    (P' &&{↑NllftG}&&> P) -∗ guarded_upd E P Q -∗ guarded_upd E P' Q.
  Proof.
    iIntros "#P'P Upd" (G ?) "#Gk G". iApply ("Upd" with "[//] [] G").
    iApply (guards_transitive with "Gk P'P").
  Qed.

  Lemma guarded_upd_mask_mono E E' P Q :
    E ⊆ E' → guarded_upd E P Q -∗ guarded_upd E' P Q.
  Proof.
    iIntros (HE) "Upd". iIntros (G ?) "Gk G".
    iApply (fupd_mask_mono with "(Upd [%] Gk G)"); done.
  Qed.

  Lemma guarded_upd_sep E P Q1 Q2 :
    guarded_upd E P Q1 -∗ guarded_upd E P Q2 -∗ guarded_upd E P (Q1 ∗ Q2).
  Proof.
    iIntros "U1 U2" (G ?) "#Gk G". iMod ("U1" with "[//] Gk G") as "[G $]".
    iApply ("U2" with "[//] Gk G").
  Qed.

  (** Guarded updates for equivalent lifetimes are equivalent. *)
  Lemma guarded_upd_lft_equiv E κ κ' Q :
    (⊢ κ ≡ₗ κ') → guarded_upd E @[κ] Q ⊣⊢ guarded_upd E @[κ'] Q.
  Proof.
    intros Hκ. iDestruct Hκ as "#[A B]".
    iSplit; iApply guarded_upd_weaken; done.
  Qed.

  (** Running a guarded update inside a full borrow at [κ], given a guard for [κ] (half
      of which keeps the borrow open, the other half runs the update) and a later credit
      for the later in front of the borrowed contents. *)
  Lemma llftl_bor_guarded_upd E M κ P Q G :
    Timeless G → ↑Nllft ⊆ E → M ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ (@[κ] &&{↑NllftG}&&> P) -∗ G -∗ £1 -∗
    &{κ} (guarded_upd M P Q) ={E}=∗ &{κ} Q ∗ G.
  Proof.
    iIntros (???) "#LFT #Gk #κP G £ Bor".
    iMod (fractional.frac_split_guard_in_half with "G Gk") as (γ) "[H1 [H2 [#Gh #Back]]]";
      [solve_ndisj|].
    iMod (llftl_bor_acc_guarded with "LFT Bor Gh H1") as "[Upd Close]"; [done|].
    iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
    iMod (guarded_upd_run M E P Q with "[] H2 Upd") as "[H2 Q]"; [done| |].
    { iApply (guards_transitive with "Gh κP"). }
    iDestruct ("Close" $! Q with "[Q]") as "Close".
    { iSplitR; [|by iNext]. iIntros "!> Q !> !>". iApply guarded_upd_intro. by iModIntro. }
    iMod (fupd_mask_mono with "Close") as "[$ H1]"; [done|].
    iApply (fupd_mask_mono with "(Back H1 H2)"). solve_ndisj.
  Qed.
End guarded_upd.

(** * Guarded prophecies

    [proph_grd R n vπ]: the prophecy [vπ] is, as an observation, a function [wπ] of variables
    whose tokens are guarded by [R] (with [n] laters). This is what the sharing predicate of a
    value gives about its prophecy ([ty_shr_guard_proph]); [wπ] is [vπ] where the variables
    resolved already (e.g. those of resolved unique borrows below shared references) are
    replaced by their values. *)
Section proph_grd.
  Context `{!typeG Σ}.

  Definition proph_grd {A} (R: iProp Σ) (n: nat) (vπ: proph A) : iProp Σ :=
    ∃ (wπ: proph A) (ζl: list proph_var), ⌜wπ ./ ζl⌝ ∗ ⟨π, vπ π = wπ π⟩ ∗
      [∗ list] ζ ∈ ζl, R &&{↑NllftG; n}&&> 1:[ζ].

  Global Instance proph_grd_persistent {A} R n (vπ: proph A) : Persistent (proph_grd R n vπ).
  Proof. apply _. Qed.

  Lemma proph_grd_toks {A} R n (vπ: proph A) ζl : vπ ./ ζl →
    (∀ ζ, ⌜ζ ∈ ζl⌝ -∗ R &&{↑NllftG; n}&&> 1:[ζ]) -∗ proph_grd R n vπ.
  Proof.
    iIntros (Dep) "#G". iExists vπ, ζl. iSplit; [done|]. iSplit; [by iApply proph_obs_true|].
    iApply big_sepL_intro. iIntros "!>" (k ζ Hk). iApply "G". iPureIntro.
    by eapply elem_of_list_lookup_2.
  Qed.

  Lemma proph_grd_const {A} R n (a: A) : ⊢ proph_grd R n (λ _, a).
  Proof.
    iApply (proph_grd_toks _ _ _ []); [by move=> ???|]. iIntros (ζ Hζ).
    by apply not_elem_of_nil in Hζ.
  Qed.

  Lemma syn_indep_nil {𝔄} (x: ~~𝔄) : ξl x = [] → vπ x ./ [].
  Proof. intros H. rewrite -H. apply syn_indep. Qed.

  Lemma proph_grd_nil {A} R n (vπ: proph A) : vπ ./ [] → ⊢ proph_grd R n vπ.
  Proof.
    intros Dep. iApply (proph_grd_toks _ _ _ []); [done|]. iIntros (ζ Hζ).
    by apply not_elem_of_nil in Hζ.
  Qed.

  Lemma proph_grd_mono {A} R n n' (vπ: proph A) :
    n ≤ n' → proph_grd R n vπ -∗ proph_grd R n' vπ.
  Proof.
    iIntros (?) "(%wπ & %ζl & % & O & G)". iExists wπ, ζl. iSplit; [done|]. iFrame "O".
    iApply (big_sepL_impl with "G"). iIntros "!>" (k ζ _) "#G".
    by iApply lguards_weaken_later.
  Qed.

  Lemma proph_grd_guard {A} R R' m n (vπ: proph A) :
    (R' &&{↑NllftG; m}&&> R) -∗ proph_grd R n vπ -∗ proph_grd R' (m + n) vπ.
  Proof.
    iIntros "#RR (%wπ & %ζl & % & O & G)". iExists wπ, ζl. iSplit; [done|]. iFrame "O".
    iApply (big_sepL_impl with "G"). iIntros "!>" (k ζ _) "#G".
    iApply (guards_transitive_additive with "RR G").
  Qed.

  Lemma proph_grd_obs {A} R n (vπ vπ': proph A) :
    ⟨π, vπ' π = vπ π⟩ -∗ proph_grd R n vπ -∗ proph_grd R n vπ'.
  Proof.
    iIntros "#O' (%wπ & %ζl & % & #O & G)". iExists wπ, ζl. iFrame "G". iSplit; [done|].
    iCombine "O' O" as "O2". iApply (proph_obs_impl with "O2")=> π [-> ->] //.
  Qed.

  Lemma proph_grd_eq {A} R n (vπ vπ': proph A) :
    (∀ π, vπ' π = vπ π) → proph_grd R n vπ -∗ proph_grd R n vπ'.
  Proof. iIntros (H). iApply proph_grd_obs. by iApply proph_obs_true. Qed.

  Lemma proph_grd_map {A B} R n (f: A → B) (vπ: proph A) :
    proph_grd R n vπ -∗ proph_grd R n (λ π, f (vπ π)).
  Proof.
    iIntros "(%wπ & %ζl & %Dep & O & G)". iExists (f ∘ wπ), ζl. iFrame "G". iSplit.
    - iPureIntro. by apply proph_dep_constr.
    - iApply (proph_obs_impl with "O")=> π /= -> //.
  Qed.

  Lemma proph_grd_pair {A B} R n (vπ: proph A) (vπ': proph B) :
    proph_grd R n vπ -∗ proph_grd R n vπ' -∗ proph_grd R n (λ π, (vπ π, vπ' π)).
  Proof.
    iIntros "(%wπ & %ζl & %Dep & O & G) (%wπ' & %ζl' & %Dep' & O' & G')".
    iExists (λ π, (wπ π, wπ' π)), (ζl ++ ζl'). iFrame "G G'". iSplit.
    - iPureIntro. by apply (proph_dep_constr2 pair).
    - iCombine "O O'" as "O2". iApply (proph_obs_impl with "O2")=> π /= [-> ->] //.
  Qed.

  Lemma proph_grd_map2 {A B C} R n (f: A → B → C) (vπ: proph A) (vπ': proph B) :
    proph_grd R n vπ -∗ proph_grd R n vπ' -∗ proph_grd R n (λ π, f (vπ π) (vπ' π)).
  Proof.
    iIntros "G G'". iDestruct (proph_grd_pair with "G G'") as "G".
    iApply (proph_grd_map _ _ (λ p, f p.1 p.2) with "G").
  Qed.

  Lemma proph_grd_list {A} R n (vπl: list (proph A)) :
    ([∗ list] vπ ∈ vπl, proph_grd R n vπ) -∗ proph_grd R n (λ π, (λ vπ, vπ π) <$> vπl).
  Proof.
    iIntros "Gs". iInduction vπl as [|vπ vπl] "IH".
    - iApply proph_grd_const.
    - iDestruct "Gs" as "[G Gs]". iDestruct ("IH" with "Gs") as "Gs".
      iApply (proph_grd_map2 _ _ cons with "G Gs").
  Qed.

  (** The prophecy tokens of the variables of a value give its guarded prophecy. *)
  Lemma proph_grd_of_toks {𝔄} R n (x: ~~𝔄) :
    (∀ ζ, ⌜ζ ∈ ξl x⌝ -∗ R &&{↑NllftG; n}&&> 1:[ζ]) -∗ proph_grd R n (vπ x).
  Proof. iApply proph_grd_toks. apply syn_indep. Qed.

  (** The guards of the tokens of the variables of a value, under laters, give its guarded
      prophecy. *)
  Lemma proph_grd_of_toks_laterN {𝔄} (P R: iProp Σ) `{!Persistent P} k n (x: ~~𝔄) :
    □ (∀ ξ, ⌜ξ ∈ ξl x⌝ -∗ ▷^k (P -∗ R &&{↑NllftG; n}&&> 1:[ξ])) -∗
    ▷^k (P -∗ proph_grd R n (vπ x)).
  Proof.
    iIntros "#H". iAssert (▷^k □ (∀ ξ, ⌜ξ ∈ ξl x⌝ -∗ P -∗ R &&{↑NllftG; n}&&> 1:[ξ]))%I
      as "#H'".
    { iApply bi.laterN_intuitionistically_2. iModIntro.
      rewrite bi.laterN_forall. iIntros (ξ). destruct (decide (ξ ∈ ξl x)) as [Hin|Hin].
      - iSpecialize ("H" $! ξ Hin). iNext. by iIntros "_".
      - iApply bi.laterN_intro. by iIntros (?). }
    iNext. iIntros "#P". iApply proph_grd_of_toks. iIntros (ξ Hξ). by iApply "H'".
  Qed.

  Lemma proph_grd_tok R n (ξ: proph_var) :
    (R &&{↑NllftG; n}&&> 1:[ξ]) -∗ proph_grd R n (λ π, π ξ).
  Proof.
    iIntros "#G". iApply (proph_grd_toks _ _ _ [ξ]); [apply proph_dep_one|].
    iIntros (ζ ->%elem_of_list_singleton). done.
  Qed.

  (** Combining the guarded prophecies of the parts of a value, under laters. *)
  Lemma proph_grd_laterN_map {A B} (P R: iProp Σ) `{!Persistent P} k n
      (f: A → B) (vπ1: proph A) (vπ: proph B) :
    (∀ π, vπ π = f (vπ1 π)) →
    ▷^k (P -∗ proph_grd R n vπ1) -∗ ▷^k (P -∗ proph_grd R n vπ).
  Proof.
    iIntros (H) "G". iNext. iIntros "#P". iDestruct ("G" with "P") as "G".
    iApply (proph_grd_eq with "[G]"); [exact H|]. by iApply proph_grd_map.
  Qed.

  Lemma proph_grd_laterN_pair {A B C} (P R: iProp Σ) `{!Persistent P} k n
      (f: A → B → C) (vπ1: proph A) (vπ2: proph B) (vπ: proph C) :
    (∀ π, vπ π = f (vπ1 π) (vπ2 π)) →
    ▷^k (P -∗ proph_grd R n vπ1) -∗ ▷^k (P -∗ proph_grd R n vπ2) -∗
    ▷^k (P -∗ proph_grd R n vπ).
  Proof.
    iIntros (H) "G1 G2". iNext. iIntros "#P".
    iDestruct ("G1" with "P") as "G1". iDestruct ("G2" with "P") as "G2".
    iApply (proph_grd_eq with "[G1 G2]"); [exact H|]. by iApply (proph_grd_map2 with "G1 G2").
  Qed.

  Lemma proph_grd_laterN_list {A} (P R: iProp Σ) `{!Persistent P} k n
      (vπl: list (proph A)) (vπ: proph (list A)) :
    (∀ π, vπ π = (λ v, v π) <$> vπl) →
    ([∗ list] v ∈ vπl, ▷^k (P -∗ proph_grd R n v)) -∗ ▷^k (P -∗ proph_grd R n vπ).
  Proof.
    iIntros (H) "Gs". iInduction vπl as [|v vπl] "IH" forall (vπ H).
    - iApply bi.laterN_intro. iIntros "_". iApply (proph_grd_eq with "[]"); [exact H|].
      iApply proph_grd_const.
    - iDestruct "Gs" as "[G Gs]". iDestruct ("IH" $! (λ π, (λ v, v π) <$> vπl) with "[//] Gs")
        as "Gs".
      iApply (proph_grd_laterN_pair _ _ _ _ cons with "G Gs"). exact H.
  Qed.

  Lemma proph_grd_laterN_mono {A} (P R: iProp Σ) k k' n n' (vπ: proph A) :
    k ≤ k' → n ≤ n' → ▷^k (P -∗ proph_grd R n vπ) -∗ ▷^k' (P -∗ proph_grd R n' vπ).
  Proof.
    iIntros (??) "G". iApply (bi.laterN_le k); [done|]. iNext. iIntros "P".
    iApply proph_grd_mono; [done|]. by iApply "G".
  Qed.
End proph_grd.

(** [ty_shr_guard_proph] for a type whose values have no prophecy variables. *)
Ltac solve_guard_proph_nil :=
  intros; iIntros "_ _ _"; iApply bi.laterN_intro; iIntros "_";
  iApply proph_grd_nil; apply syn_indep_nil; by simpl in *.

(** The default sharing predicate: a guard of the ownership predicate by [@[κ]] (with
    [g+1] laters), at some depth no larger than the given one. Closing it downwards in
    the depth makes depth monotonicity hold for any ownership predicate; for a type whose
    ownership predicate is depth monotone, see [default_shr_guard]. *)
Definition default_shr `{!typeG Σ} {𝔄} (gho: ~~𝔄 → nat → nat → thread_id → iProp Σ)
    (κ: lft) (x: ~~𝔄) (d g: nat) (tid: thread_id) : iProp Σ :=
  ∃ d0 g0, ⌜(d0 ≤ d)%nat ∧ (g0 ≤ g)%nat⌝ ∗ (@[κ] &&{↑NllftG; g+1}&&> gho x d0 g0 tid).
Global Instance: Params (@default_shr) 3 := {}.
Global Arguments default_shr : simpl never.

(** Depth monotonicity of an ownership predicate, and the guarding of the prophecy
    tokens by a guard of the ownership predicate. A type with the default sharing
    predicate proves [ty_shr_guard_proph] from these two (see
    [default_shr_guard_proph]). *)
Definition gho_own_depth_mono_stmt `{!typeG Σ} {𝔄}
    (gho: ~~𝔄 → nat → nat → thread_id → iProp Σ) : Prop :=
  ∀ d g d' g' x tid, (d ≤ d')%nat → (g ≤ g')%nat → gho x d g tid -∗
    gho x d' g' tid ∗ (gho x d' g' tid -∗ gho x d g tid).

Definition guard_proph_stmt `{!typeG Σ} {𝔄} (lfts: list lft)
    (gho pers: ~~𝔄 → nat → nat → thread_id → iProp Σ) : Prop :=
  ∀ κ x n d g tid R,
    llft_ctx -∗ κ ⊑ lft_intersect_list lfts -∗ ▷ pers x d g tid -∗
    ▷^(d*(g+2)) (
        (R &&{↑NllftG; n}&&> @[κ]) -∗
        (R &&{↑NllftG; n}&&> gho x d g tid) -∗
        proph_grd R (n + d*(g+1)) (vπ x)).

Section default_shr.
  Context `{!typeG Σ} {𝔄} (gho: ~~𝔄 → nat → nat → thread_id → iProp Σ).

  Global Instance default_shr_persistent κ x d g tid :
    Persistent (default_shr gho κ x d g tid).
  Proof. rewrite /default_shr. apply _. Qed.

  Lemma default_shr_lft_mono κ κ' x n d g tid :
    (@[κ'] &&{↑NllftG; n}&&> @[κ]) -∗ default_shr gho κ x d g tid -∗
    default_shr gho κ' x d (g+n) tid.
  Proof.
    iIntros "#Incl Shr". iDestruct "Shr" as (d0 g0) "[%Le #Guard]". iExists d0, g0.
    iSplit. { iPureIntro. lia. } replace (g + n + 1) with (n + (g + 1)) by lia.
    iApply (guards_transitive_additive with "Incl Guard").
  Qed.

  Lemma default_shr_depth_mono κ d g d' g' x tid :
    (d ≤ d')%nat → (g ≤ g')%nat →
    default_shr gho κ x d g tid -∗ default_shr gho κ x d' g' tid.
  Proof.
    iIntros (??) "Shr". iDestruct "Shr" as (d0 g0) "[%Le #Guard]". iExists d0, g0.
    iSplit. { iPureIntro. lia. } leaf_goal laters to (g+1). { lia. } iFrame "Guard".
  Qed.

  (** The sharing law for the default sharing predicate. It takes no steps. *)
  Lemma default_shr_share E κ x d g tid (G: iProp Σ) :
    ↑Nllft ⊆ E →
    llft_ctx -∗ G -∗ &{κ} (gho x d g tid) ={E}=∗
      |={E}▷=>^d |={E}=> G ∗ default_shr gho κ x d g tid.
  Proof.
    iIntros (?) "#LFT G Bor".
    iMod (llftl_bor_guard with "LFT Bor") as "#Guard"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro.
    iFrame "G". iExists d, g. iSplit; [done|]. leaf_goal laters to 1. { lia. }
    iFrame "Guard".
  Qed.

  (** The same from the ownership itself: it is borrowed, and the inheritance gives it back
      ([ty_share_res] of a type whose resolved ownership is [gho]). *)
  Lemma default_shr_share_res E κ x d g tid (G: iProp Σ) :
    ↑Nllft ⊆ E →
    llft_ctx -∗ G -∗ gho x d g tid ={E}=∗
      |={E}▷=>^d |={E}=> G ∗ default_shr gho κ x d g tid ∗
        ([†κ] ={↑Nllft}=∗ ▷ gho x d g tid).
  Proof.
    iIntros (?) "#LFT G P".
    iMod (llftl_borrow _ κ with "LFT [P]") as "[Bor Inh]"; [done|iNext; iExact "P"|].
    iMod (default_shr_share with "LFT G Bor") as "Upd"; [done|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ $] !>". iExact "Inh".
  Qed.

  Lemma default_shr_from_guard κ x d g tid :
    (@[κ] &&{↑NllftG; g+1}&&> gho x d g tid) -∗ default_shr gho κ x d g tid.
  Proof. iIntros "#Guard". iExists d, g. by iFrame "Guard". Qed.

  Lemma default_shr_guard κ x d g tid :
    gho_own_depth_mono_stmt gho →
    default_shr gho κ x d g tid ⊣⊢ (@[κ] &&{↑NllftG; g+1}&&> gho x d g tid).
  Proof.
    move=> Mono. iSplit.
    - iIntros "Shr". iDestruct "Shr" as (d0 g0) "[[%Le %Le'] #Guard]".
      iApply (guards_transitive_left with "Guard"). leaf_by_sep. by iApply Mono.
    - iApply default_shr_from_guard.
  Qed.

  Lemma default_shr_guard_proph lfts pers κ x n d g tid R :
    gho_own_depth_mono_stmt gho → guard_proph_stmt lfts gho pers →
    llft_ctx -∗ κ ⊑ lft_intersect_list lfts -∗ ▷ pers x d g tid -∗
    default_shr gho κ x d g tid -∗
    ▷^(d*(g+2)) (
        (R &&{↑NllftG; n}&&> @[κ]) -∗ proph_grd R (n + (d+1)*(g+1)) (vπ x)).
  Proof.
    iIntros (Mono GP) "#LFT #Incl Pers #Shr".
    iDestruct (GP κ x (n + (g+1)) d g tid R with "LFT Incl Pers") as "GP".
    iNext. iIntros "#Rκ".
    iDestruct (default_shr_guard with "Shr") as "#Guard"; [done|].
    replace (n + (d+1)*(g+1)) with (n + (g+1) + d*(g+1)) by lia.
    iApply "GP".
    - leaf_goal laters to n. { lia. } iFrame "Rκ".
    - iApply (guards_transitive_additive with "Rκ Guard").
  Qed.

  Lemma default_shr_change_tid κ x d g tid tid' :
    (∀ d g, gho x d g tid ⊣⊢ gho x d g tid') →
    default_shr gho κ x d g tid ⊣⊢ default_shr gho κ x d g tid'.
  Proof. move=> Eq. rewrite /default_shr. by setoid_rewrite Eq. Qed.

  Lemma default_shr_ne n gho' κ x d g tid :
    (∀ x d g tid, gho x d g tid ≡{n}≡ gho' x d g tid) →
    default_shr gho κ x d g tid ≡{n}≡ default_shr gho' κ x d g tid.
  Proof. move=> Eq. rewrite /default_shr. do 6 f_equiv. apply Eq. Qed.

  Lemma default_shr_proper gho' κ x d g tid :
    (∀ x d g tid, gho x d g tid ≡ gho' x d g tid) →
    default_shr gho κ x d g tid ≡ default_shr gho' κ x d g tid.
  Proof. move=> Eq. rewrite /default_shr. do 6 f_equiv. apply Eq. Qed.

  Lemma default_shr_contractive n gho' κ x d g tid :
    (∀ x d g tid, dist_later n (gho x d g tid) (gho' x d g tid)) →
    default_shr gho κ x d g tid ≡{n}≡ default_shr gho' κ x d g tid.
  Proof.
    move=> Eq. rewrite /default_shr. do 5 f_equiv.
    apply guards_contractive_right_if_n_ge_1; [lia|]. apply Eq.
  Qed.

  Lemma default_shr_incl {𝔅} (gho': ~~𝔅 → nat → nat → thread_id → iProp Σ) (h: ~~𝔄 → ~~𝔅) :
    □ (∀ x d g tid, gho x d g tid -∗ gho' (h x) d g tid ∗ (gho' (h x) d g tid -∗ gho x d g tid)) -∗
    □ (∀ κ x d g tid, default_shr gho κ x d g tid -∗ default_shr gho' κ (h x) d g tid).
  Proof.
    iIntros "#In !>" (κ x d g tid) "Shr". iDestruct "Shr" as (d0 g0) "[%Le #Guard]".
    iExists d0, g0. iSplit; [done|]. iApply (guards_transitive_left with "Guard").
    leaf_by_sep. iApply "In".
  Qed.
End default_shr.

Lemma default_shr_True `{!typeG Σ} {𝔄} κ (x: ~~𝔄) d g tid :
  ⊢ default_shr (λ _ _ _ _, True%I) κ x d g tid.
Proof. iExists d, g. iSplit; [done|]. iApply guards_true. Qed.

(** Discharges the obligations about [ty_shr] of a type defined with [default_shr]. *)
Ltac solve_default_shr :=
  intros; first
    [ apply _
    | apply default_shr_lft_mono
    | apply default_shr_depth_mono; assumption
    | iIntros "#LFT _ _ _ G Bor";
      iApply (default_shr_share with "LFT G [Bor]"); first [solve_ndisj | iExact "Bor"]
      (* [ty_share_res] for a type whose resolved ownership is the ownership *)
    | iIntros "#LFT _ _ G Res";
      iApply (default_shr_share_res with "LFT G [Res]"); first [solve_ndisj | iExact "Res"]
      (* [ty_shr_guard_proph] for a type without prophecy variables *)
    | iIntros "_ _ _"; iApply bi.laterN_intro; iIntros "_";
      iApply proph_grd_nil; apply syn_indep_nil; by simpl ].

(** The vtable of a trait-object metadata [(vtable, m)]: [m] is well-formed, and the (persistent)
    points-to of a vtable at [vtable] of the size and the alignment of [m]. [syn_vtable_own x] owns
    the vtables of the trait-object metadata of [x] ([syn_vtables]), [pm_vtable_own pm] those of the
    metadata [pm]. *)
Definition vtable_own `{!typeG Σ} (vm: thin_ptr * mty) : iProp Σ :=
  ⌜mty_wf vm.2⌝ ∗ ∃ ps, vm.1 ↦ᵛᵗ VTable (mty_size vm.2) (mty_align vm.2) ps.
Definition syn_vtable_own `{!typeG Σ} {𝔄} (x: ~~𝔄) : iProp Σ := [∗ list] vm ∈ syn_vtables x, vtable_own vm.
Definition pm_vtable_own `{!typeG Σ} (pm: ptr_meta) : iProp Σ := [∗ list] vm ∈ pm_vtables pm, vtable_own vm.
Global Instance vtable_own_persistent `{!typeG Σ} vm : Persistent (vtable_own vm).
Proof. apply _. Qed.
Global Instance vtable_own_timeless `{!typeG Σ} vm : Timeless (vtable_own vm).
Proof. apply _. Qed.
Global Instance syn_vtable_own_persistent `{!typeG Σ} {𝔄} (x: ~~𝔄) : Persistent (syn_vtable_own x).
Proof. apply _. Qed.
Global Instance syn_vtable_own_timeless `{!typeG Σ} {𝔄} (x: ~~𝔄) : Timeless (syn_vtable_own x).
Proof. apply _. Qed.
Global Instance pm_vtable_own_persistent `{!typeG Σ} pm : Persistent (pm_vtable_own pm).
Proof. apply _. Qed.
Global Instance pm_vtable_own_timeless `{!typeG Σ} pm : Timeless (pm_vtable_own pm).
Proof. apply _. Qed.

(** The trait-object metadata of the metadata of a value are among its trait-object
    metadata. *)
Lemma syn_vtables_pmeta {𝔄} (x: ~~𝔄) : pm_vtables (syn_pmeta x) ⊆ syn_vtables x.
Proof.
  move: 𝔄 x. fix FIX 1. intros 𝔄; destruct 𝔄; intros x;
    try (clear FIX; first [done|apply list_subseteq_nil]).
  destruct b; [|clear FIX; apply list_subseteq_nil]. simpl.
  induction l as [|𝔅 l IH]; [apply list_subseteq_nil|]. destruct x as [y x]. simpl.
  specialize (IH x).
  destruct (plist_to_list (pmap (λ 𝔅 x0, @syn_pmeta 𝔅 x0) x)) as [|p ps] eqn:E.
  - simpl. etrans; [apply FIX|]. apply list_subseteq_app_l, reflexivity.
  - simpl. etrans; [apply IH|]. apply list_subseteq_app_r, reflexivity.
Qed.

Lemma syn_vtable_own_pmeta `{!typeG Σ} {𝔄} (x: ~~𝔄) : syn_vtable_own x -∗ pm_vtable_own (syn_pmeta x).
Proof.
  rewrite /syn_vtable_own /pm_vtable_own !big_sepL_forall. iIntros "#H" (k vm Hk).
  apply elem_of_list_lookup_2, syn_vtables_pmeta, elem_of_list_lookup in Hk as [k' Hk'].
  by iApply "H".
Qed.

(** Discharges [ty_gho_pers_vtable] for a type without trait-object metadata. *)
Ltac solve_vtable_nil := intros; iIntros "_"; rewrite /syn_vtable_own /=; done.

(** A value that agrees with the fancy value of a MiniRust value [w] passes the check if [w]
    does (outside unions, it is [w]). *)
Lemma fv_agree_check σ m w v : fv_agree m (fv_lift w) v → check_value σ m w → check_value σ m v.
Proof.
  revert w v. induction m as [it| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
    intros w v Hag; try (by destruct w, v; simpl in Hag; simplify_eq/=; try (rewrite (fv_lift_inj _ _ Hag))).
  - destruct w as [| | | |ws| |], v as [| | | |vs| |]; simpl in Hag;
      try (by intros; rewrite (fv_lift_inj _ _ Hag)); try done.
    apply (proj1 (fv_agree_tuple fs sz al (map fv_lift ws) vs)) in Hag as [Hl Hag].
    rewrite !check_value_tuple. intros Hc i o f x Hf Hx.
    rewrite length_map in Hl. destruct (lookup_lt_is_Some_2 ws i) as [w Hw].
    { rewrite Hl. by eapply lookup_lt_Some. }
    have Hf' := Forall_lookup_1 _ _ _ _ IH Hf. simpl in Hf'.
    eapply Hf'; [|by eapply Hc]. eapply Hag; [done| |done]. by rewrite list_lookup_map Hw.
  - destruct w as [| | | | |t w|], v as [| | | | |t' x|]; simpl in Hag;
      try (by intros; rewrite (fv_lift_inj _ _ Hag)); try done.
    apply (proj1 (fv_agree_enum vars d sz al t (fv_lift w) t' x)) in Hag as [<- Hag].
    rewrite !check_value_enum.
    destruct (vars !! Z.to_nat t) as [[[vm o] tg]|] eqn:Hv; [|done].
    have Hv' := Forall_lookup_1 _ _ _ _ IH Hv. simpl in Hv'. by apply Hv'.
Qed.

(** For a type without cells, a value that agrees with the fancy value of [x] passes the check
    if the MiniRust value of [x] does. *)
Lemma syn_fval_agree_nocell {𝔄} (x : ~~𝔄) fv v :
  syn_fval x = Some fv → fv_agree (syn_mty 𝔄) fv v → syn_nocell 𝔄 →
  ∃ w, syn_val x = Some w ∧ ∀ σ, check_value σ (syn_mty 𝔄) w → check_value σ (syn_mty 𝔄) v.
Proof.
  intros Hf Ha Hn. rewrite syn_fval_nocell // in Hf.
  destruct (syn_val x) as [w|]; simplify_eq/=. exists w. split; [done|]. intros σ.
  by apply fv_agree_check.
Qed.

(** The check of a value that agrees with a fancy value, for the trivial cases of
    [solve_ty_check_triv]: no check at the MiniRust type ([check_value_erase],
    [check_value_triv]), or the fancy value of a MiniRust value that passes the check
    ([fv_agree_check]). *)
Ltac solve_check_agree :=
  first [done|apply check_value_erase|apply check_value_triv; simpl; tauto|
    match goal with |- check_value _ _ ?v => by simpl; destruct v end|
    match goal with Hf : syn_fval _ = Some _, Ha : fv_agree _ _ _ |- _ =>
      let w := fresh "w" in let Hw := fresh "Hw" in let Hc := fresh "Hc" in
      destruct (syn_fval_agree_nocell _ _ _ Hf Ha ltac:(done)) as (w & Hw & Hc);
      apply Hc; simpl in Hw; simplify_eq;
      first [done|apply check_value_triv; simpl; tauto|apply check_value_erase] end].

(** The result of [ty_check] ([▷^n ◇ ⌜φ⌝]): introduced from a fact, weakened, combined. *)
Lemma laterN_except_0_pure_intro {PROP : bi} n (φ : Prop) : φ → ⊢@{PROP} ▷^n ◇ ⌜φ⌝.
Proof. iIntros (Hφ). iApply bi.laterN_intro. iModIntro. by iPureIntro. Qed.
Lemma laterN_except_0_pure_mono {PROP : bi} n (φ ψ : Prop) :
  (φ → ψ) → ▷^n ◇ ⌜φ⌝ ⊢@{PROP} ▷^n ◇ ⌜ψ⌝.
Proof. intros H. apply bi.laterN_mono, bi.except_0_mono, bi.pure_mono, H. Qed.
Lemma laterN_except_0_pure_sep {PROP : bi} n (φ ψ : Prop) :
  ⊢@{PROP} ▷^n ◇ ⌜φ⌝ -∗ ▷^n ◇ ⌜ψ⌝ -∗ ▷^n ◇ ⌜φ ∧ ψ⌝.
Proof. iIntros "A B". iNext. iMod "A" as %?. iMod "B" as %?. by iPureIntro. Qed.

(** Discharges [ty_check] (and [st_check]) for a type whose values pass the check without
    any ownership ([solve_check_agree]). *)
Ltac solve_ty_check_triv :=
  intros; iIntros "_ _ G σ O"; iModIntro; iFrame; iApply laterN_except_0_pure_intro;
  solve_check_agree.
(** The same for [pt_check] and [gt_check]. *)
Ltac solve_pt_check_triv := intros; iIntros "_ _"; iPureIntro; solve_check_agree.
Ltac solve_gt_check_triv := intros; solve_check_agree.

(** * Type *)

Record type `{!typeG Σ} 𝔄 := {
  ty_lfts: list lft;
  ty_E: elctx;
  
  ty_gho_pers: ~~𝔄 → nat → nat → thread_id → iProp Σ;
  ty_gho_own: ~~𝔄 → nat → nat → thread_id → iProp Σ;
  (* The resolved ownership: what remains of the ownership of a value once it has been
     resolved ([resolve_keep]), and can still be read (see the place type [OfRes] of
     [typing/ltype.v]). For [&uniq{κ} ty] it is either the ownership (not resolved,
     e.g. at a dead κ) or the shared view of the referent at κ (as produced by
     [resolve_uniq_body]); it is structural for [own_ty], products,
     sums, [mod_ty] and [tracked]; for the other types it is [ty_gho_own]. Its laws in
     the record are [ty_gho_res_of_own] (the ownership gives the resolved ownership,
     without resolving anything), [ty_gho_pers_of_res] and [ty_share_res] (it can be
     shared, as the ownership); its other relations to [ty_gho_own] are
     given by [resolve_keep] (per type) and by [ResOwn] (types where it is
     [ty_gho_own]); it is not part of the OFE structure of types (it is not used for
     fixpoints: [fix_ty] takes its [ty_gho_own]). *)
  ty_gho_res: ~~𝔄 → nat → nat → thread_id → iProp Σ;
  (* The layout metadata of the type ([syn_meta]): its MiniRust type [ty_mty], its cell
     region [ty_cells] and its possible bytes [ty_pbytes] (projections, below), and the
     MiniRust value of [x] (if any, see [syn_val]). They are determined by the syntactic
     type ([ty_meta_eq], [ty_val_eq]): a parent owns bytes that decode to [ty_val x] at
     [ty_mty] (see [ty_bytes]); the size in bytes is [ty_bsize = mty_size ty_mty].
     [ty_fval x] is the fancy value of [x] (see [syn_fval] and [lang/fvalue.v]): its
     MiniRust value where the cells it embeds are their ids. It is determined by the
     syntactic type too ([ty_fval_eq]); for a type without cells it is
     [fv_lift <$> ty_val x] ([ty_fval_nocell]). Outside the cell region (see [syn_cells]),
     the fancy bytes of a value are plain ([typing/bytes_layout.v]). *)
  ty_meta: layout_meta;
  ty_val: ~~𝔄 → option Value;
  ty_fval: ~~𝔄 → option FValue;
  
  ty_meta_eq : syn_meta 𝔄 = ty_meta;
  ty_val_eq x : syn_val x = ty_val x;
  ty_fval_eq x : syn_fval x = ty_fval x;
  
  ty_gho_own_depth_mono d g d' g' x tid :
    (d ≤ d')%nat → (g ≤ g')%nat → ty_gho_own x d g tid -∗
        ty_gho_own x d' g' tid ∗ (ty_gho_own x d' g' tid -∗ ty_gho_own x d g tid) ;
        
  ty_gho_pers_depth_mono d g d' g' x tid :
    (d ≤ d')%nat → (g ≤ g')%nat → ty_gho_pers x d g tid -∗ ty_gho_pers x d' g' tid;
  
  ty_gho_pers_pers x d g tid :
      Persistent (ty_gho_pers x d g tid) ;
  ty_gho_pers_impl x d g tid :
      ty_gho_own x d g tid -∗ ty_gho_pers x d g tid ;

  (* The sharing predicate, for sharing at the lifetime κ. *)
  ty_shr: lft → ~~𝔄 → nat → nat → thread_id → iProp Σ;
  ty_shr_persistent κ x d g tid : Persistent (ty_shr κ x d g tid);
  (* Lifetime monotonicity, for an inclusion with laters: the laters of the inclusion
     are absorbed into the depth [g]. *)
  ty_shr_lft_mono κ κ' x n d g tid :
      (@[κ'] &&{↑NllftG; n}&&> @[κ]) -∗ ty_shr κ x d g tid -∗ ty_shr κ' x d (g+n) tid;
  ty_shr_depth_mono κ d g d' g' x tid :
      (d ≤ d')%nat → (g ≤ g')%nat → ty_shr κ x d g tid -∗ ty_shr κ x d' g' tid;
  (* The sharing law: a full borrow of the ownership predicate at κ can be turned into
     the sharing predicate at κ, given the persistent predicate and a guard G for κ.
     The guard (rather than a token) lets the borrow be opened non-atomically, so that
     fancy updates (e.g. a lazy payload) can be run inside. The law ends in [d] steps;
     see the comment at the top of the file. *)
  ty_share E κ x d g tid G :
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
      llft_ctx -∗ κ ⊑ lft_intersect_list ty_lfts -∗ ty_gho_pers x d g tid -∗
      (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
      &{κ} (ty_gho_own x d g tid) ={E}=∗ |={E}▷=>^d |={E}=> G ∗ ty_shr κ x d g tid;
  (* The prophecy of the value is, as an observation, a function of variables whose
     tokens are guarded by anything that guards [@[κ]] ([proph_grd]), given the sharing
     predicate at κ. (It is not always [vπ x] itself: a shared value may contain resolved
     unique borrows, whose variables have no tokens any more.) Only the sharing predicate
     is needed: a type whose guard needs more keeps it in its sharing predicate (a simple
     type keeps its ownership there under a later, [ty_of_st]), so that a shared value
     needs no persistent predicate. The sharing predicate is taken before the laters,
     since a structural sharing predicate has the sharing predicates of its contents
     under a later. The budget of laters is [g+2] per level of depth (rather than the
     [g+1] laters of the resulting guard). *)
  ty_shr_guard_proph κ x n d g tid R :
      llft_ctx -∗
      κ ⊑ lft_intersect_list ty_lfts -∗
      ty_shr κ x d g tid -∗
      ▷^(d*(g+2)) (
          (R &&{↑NllftG; n}&&> @[κ]) -∗ proph_grd R (n + (d+1)*(g+1)) (vπ x)
      );

  (* The resolved ownership is weaker than the ownership: any value can be "resolved" by
     forgetting (part of) its ownership, without any knowledge about its lifetimes (for
     [&uniq{κ} ty], the unresolved disjunct of its [ty_gho_res]). So every type is
     resolved by [resolve_keep_just]. *)
  ty_gho_res_of_own x d g tid : ty_gho_own x d g tid -∗ ty_gho_res x d g tid;
  (* The resolved ownership gives the persistent predicate (for [&uniq{κ} ty], its
     resolved disjunct keeps the persistent component of the body). *)
  ty_gho_pers_of_res x d g tid : ty_gho_res x d g tid -∗ ty_gho_pers x d g tid;
  (* The sharing law of the resolved ownership (a resolved leaf [OfRes] in a place that is
     shared): as [ty_share], but from the resolved ownership itself rather than from a
     borrow of it (the resolved ownership of [&uniq{κ} ty] is a disjunction, which a borrow
     cannot be split on without a step); it also gives back the resolved ownership once κ
     has ended. The new laws are the last fields, so that their obligations are the last
     ones of each definition. *)
  ty_share_res E κ x d g tid G :
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
      llft_ctx -∗ κ ⊑ lft_intersect_list ty_lfts -∗
      (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ ty_gho_res x d g tid ={E}=∗
        |={E}▷=>^d |={E}=> G ∗ ty_shr κ x d g tid ∗
          ([†κ] ={↑Nllft}=∗ ▷ ty_gho_res x d g tid);
  (* The persistent predicate owns the vtables of the trait-object metadata of the value
     ([syn_vtable_own]): a trait object owns its vtable, and so do uninitialized memory and a cell
     of the layout of a trait object, and a struct with a trait-object tail; a value without
     trait-object metadata (outside pointers) has nothing to own. *)
  ty_gho_pers_vtable x d g tid : ty_gho_pers x d g tid -∗ syn_vtable_own x;
  (* The validity ([check_value], MiniRust's [check_value] at a typed load) of a MiniRust
     value [v] that agrees with the fancy value of [x] outside its cells ([fv_agree]; e.g.
     the MiniRust value of [x], or the value of a typed move of [x]), in any heap [σ], from
     the ownership, under [S g] laters: the referent of a shared reference to a [Freeze]
     pointee outside indirection is under a guard of [g+1] laters. If there are such
     references ([mty_nsafe]), also from a guard [G] of the lifetimes of the type. *)
  ty_check E x d g tid G σ fv v :
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
      syn_fval x = Some fv → fv_agree (syn_mty 𝔄) fv v →
      llft_ctx -∗
      (⌜mty_nsafe (syn_mty 𝔄) ≠ 0⌝ → G &&{↑NllftG}&&> @[lft_intersect_list ty_lfts]) -∗ G -∗
      heap_ctx σ -∗ ty_gho_own x d g tid ={E}=∗
        (▷^(S g) ◇ ⌜check_value σ (syn_mty 𝔄) v⌝) ∗ G ∗ heap_ctx σ ∗ ty_gho_own x d g tid;

 (* ty_gho_own_depth_mono d g d' g' vπ tid :
    (d ≤ d')%nat → (g ≤ g')%nat → ty_gho_own vπ d g tid -∗ ty_gho_own vπ d' g' tid;
  ty_gho_own_depth_mono_guard d g d' g' vπ tid :
    (d ≤ d')%nat → (g ≤ g')%nat → ⊢ ty_gho_own vπ d g tid &&{↑NllftG}&&> ty_gho_own vπ d' g' tid;
 *)

  (* not sure if straight guard will work here
    (we need to use the lifetimes somewhere here)
  ty_proph E vπ d κ tid l κ' q :
    ty_gho_own vπ d g tid &&{↑NllftG}&&> 1:+[ξl]
    *)

}.
(*Global Existing Instance ty_shr_persistent.*)
Global Instance: Params (@ty_lfts) 3 := {}.
Global Instance: Params (@ty_E) 3 := {}.
Global Instance: Params (@ty_gho_own) 3 := {}.
Global Instance: Params (@ty_gho_pers) 3 := {}.
Global Instance: Params (@ty_gho_res) 3 := {}.
Global Instance: Params (@ty_meta) 3 := {}.
Global Instance: Params (@ty_val) 3 := {}.
Global Instance: Params (@ty_fval) 3 := {}.
Arguments ty_lfts {_ _ _} _ / : simpl nomatch.
Arguments ty_E {_ _ _} _ / : simpl nomatch.
Arguments ty_gho_own {_ _ _} _ _ _ _ / : simpl nomatch.
Arguments ty_gho_pers {_ _ _} _ _ _ _ / : simpl nomatch.
Arguments ty_gho_res {_ _ _} _ _ _ _ / : simpl nomatch.
Arguments ty_meta {_ _ _} _ / : simpl nomatch.
Arguments ty_val {_ _ _} _ _ / : simpl nomatch.
Arguments ty_fval {_ _ _} _ _ / : simpl nomatch.
Arguments ty_meta_eq {_ _ _}.
Arguments ty_val_eq {_ _ _}.
Arguments ty_fval_eq {_ _ _}.
Arguments ty_gho_own_depth_mono {_ _ _}.
Arguments ty_gho_pers_depth_mono {_ _ _}.
Global Existing Instance ty_gho_pers_pers.
Global Existing Instance ty_shr_persistent.
Global Instance: Params (@ty_shr) 3 := {}.
Arguments ty_shr {_ _ _} _ _ _ _ _ _ / : simpl nomatch.
Arguments ty_shr_lft_mono {_ _ _}.
Arguments ty_shr_depth_mono {_ _ _}.
Arguments ty_share {_ _ _}.
Arguments ty_shr_guard_proph {_ _ _}.
Arguments ty_gho_res_of_own {_ _ _}.
Arguments ty_gho_pers_of_res {_ _ _}.
Arguments ty_share_res {_ _ _}.
Arguments ty_gho_pers_vtable {_ _ _}.
Arguments ty_check {_ _ _}.

Notation ty_lft ty := (lft_intersect_list ty.(ty_lfts)).

(** The ownership and the resolved ownership own the vtables of the value. *)
Lemma ty_gho_own_vtable `{!typeG Σ} {𝔄} (ty: type 𝔄) x d g tid :
  ty.(ty_gho_own) x d g tid -∗ syn_vtable_own x.
Proof. iIntros "O". iApply ty_gho_pers_vtable. by iApply ty_gho_pers_impl. Qed.

Lemma ty_gho_res_vtable `{!typeG Σ} {𝔄} (ty: type 𝔄) x d g tid :
  ty.(ty_gho_res) x d g tid -∗ syn_vtable_own x.
Proof. iIntros "O". iApply ty_gho_pers_vtable. by iApply ty_gho_pers_of_res. Qed.

(** The ownership owns the vtable of the metadata of the value. *)
Lemma ty_gho_own_pm_vtable `{!typeG Σ} {𝔄} (ty: type 𝔄) x d g tid :
  ty.(ty_gho_own) x d g tid -∗ pm_vtable_own (syn_pmeta x).
Proof. iIntros "O". iApply syn_vtable_own_pmeta. by iApply ty_gho_own_vtable. Qed.


(** The projections of the layout metadata, with their laws. *)
Definition ty_mty `{!typeG Σ} {𝔄} (ty: type 𝔄) : mty := lm_mty ty.(ty_meta).
Definition ty_cells `{!typeG Σ} {𝔄} (ty: type 𝔄) : cell_region := lm_cells ty.(ty_meta).
Definition ty_pbytes `{!typeG Σ} {𝔄} (ty: type 𝔄) : pbytes := lm_pbytes ty.(ty_meta).
Global Instance: Params (@ty_mty) 3 := {}.
Global Instance: Params (@ty_cells) 3 := {}.
Global Instance: Params (@ty_pbytes) 3 := {}.
Arguments ty_mty {_ _ _} !_ / : simpl nomatch.
Arguments ty_cells {_ _ _} !_ / : simpl nomatch.
Arguments ty_pbytes {_ _ _} !_ / : simpl nomatch.

Lemma ty_mty_eq `{!typeG Σ} {𝔄} (ty: type 𝔄) : syn_mty 𝔄 = (ty_mty ty).
Proof. by rewrite /ty_mty -ty_meta_eq. Qed.
(** The check of a typed load of a value [v] that agrees with the fancy value of [x], from
    the law [ty_check]: a closure for the WP lemmas of the typed loads ([check_upd]), from a
    guard of the lifetimes of the type (if the check needs one), [£ (S g)] and the ownership,
    which it gives back. *)
Lemma ty_check_upd `{!typeG Σ} {𝔄} (ty: type 𝔄) E x d g tid G fv v :
  ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
  ty.(ty_fval) x = Some fv → fv_agree (ty_mty ty) fv v →
  llft_ctx -∗ (⌜mty_nsafe (ty_mty ty) ≠ 0⌝ → G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ £ (S g) -∗
  ty.(ty_gho_own) x d g tid -∗
  check_upd E (ty_mty ty) v True (G ∗ ty.(ty_gho_own) x d g tid).
Proof.
  intros HE Hfv Hag. rewrite -!ty_mty_eq in Hag |- *.
  iIntros "#LFT Gκ G £ Own". iIntros (σ) "_ σ".
  iMod (ty_check with "LFT Gκ G σ Own") as "(Hc & G & σ & Own)";
    [done|by rewrite (ty_fval_eq ty)|done|].
  iMod (lc_fupd_elim_laterN with "£ Hc") as ">%Hc". iModIntro. by iFrame.
Qed.

(** The same for the MiniRust value of [x]. *)
Lemma ty_check_upd_val `{!typeG Σ} {𝔄} (ty: type 𝔄) E x d g tid G v :
  ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → ty.(ty_val) x = Some v →
  llft_ctx -∗ (⌜mty_nsafe (ty_mty ty) ≠ 0⌝ → G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ £ (S g) -∗
  ty.(ty_gho_own) x d g tid -∗
  check_upd E (ty_mty ty) v True (G ∗ ty.(ty_gho_own) x d g tid).
Proof.
  intros HE Hv. apply (ty_check_upd _ _ _ _ _ _ _ (fv_lift v)); [done| |apply fv_agree_refl].
  rewrite -(ty_fval_eq ty). apply syn_fval_val. by rewrite (ty_val_eq ty).
Qed.

Lemma ty_cells_eq `{!typeG Σ} {𝔄} (ty: type 𝔄) : syn_cells 𝔄 = (ty_cells ty).
Proof. by rewrite /ty_cells -ty_meta_eq. Qed.
Lemma ty_pbytes_eq `{!typeG Σ} {𝔄} (ty: type 𝔄) : syn_pbytes 𝔄 = (ty_pbytes ty).
Proof. by rewrite /ty_pbytes -ty_meta_eq. Qed.

(** * MiniRust types and values of semantic types *)

(** The size in bytes. *)
Definition ty_bsize `{!typeG Σ} {𝔄} (ty: type 𝔄) : nat := mty_size (ty_mty ty).
Global Arguments ty_bsize {_ _ _} _ / : simpl nomatch.
(** The alignment. *)
Definition ty_align `{!typeG Σ} {𝔄} (ty: type 𝔄) : nat := mty_align (ty_mty ty).
Global Arguments ty_align {_ _ _} _ / : simpl nomatch.

(** The value-dependent MiniRust type of a value ([syn_vmty]): the type's, for a sized type;
    the array of its elements, for a slice (see [design_docs/layout-meta-and-slices.md],
    §4.2). It describes the bytes that a pointer owns for its pointee ([bytes_own]). *)
Definition ty_vmty `{!typeG Σ} {𝔄} (ty: type 𝔄) (x: ~~𝔄) : mty :=
  lm_vmty ty.(ty_meta) (syn_pmeta x).
Definition ty_vsize `{!typeG Σ} {𝔄} (ty: type 𝔄) (x: ~~𝔄) : nat := mty_size (ty_vmty ty x).
Global Instance: Params (@ty_vmty) 3 := {}.
Global Instance: Params (@ty_vsize) 3 := {}.

Lemma ty_vmty_eq `{!typeG Σ} {𝔄} (ty: type 𝔄) x : syn_vmty x = ty_vmty ty x.
Proof. by rewrite /ty_vmty -ty_meta_eq. Qed.

Lemma ty_vmty_wf `{!typeG Σ} {𝔄} (ty: type 𝔄) x : mty_wf (ty_vmty ty x).
Proof. rewrite -ty_vmty_eq. apply syn_vmty_wf. Qed.

Lemma ty_vmty_align `{!typeG Σ} {𝔄} (ty: type 𝔄) x :
  lm_hasdyn (syn_meta 𝔄) = false → mty_align (ty_vmty ty x) = ty_align ty.
Proof. intros Hd. by rewrite -ty_vmty_eq syn_vmty_align // /ty_align -ty_mty_eq. Qed.

(** A pointee aligned to its value-dependent alignment is aligned to the static alignment (the
    static alignment divides the value-dependent one, [lm_align_divide_vmty]). *)
Lemma ty_align_vmty_aligned `{!typeG Σ} {𝔄} (ty: type 𝔄) l x :
  thin_ptr_aligned l (mty_align (ty_vmty ty x)) → thin_ptr_aligned l (ty_align ty).
Proof.
  apply thin_ptr_aligned_divide. rewrite /ty_align -ty_mty_eq -ty_vmty_eq /syn_mty /syn_vmty.
  rewrite -lm_align_mty. apply lm_align_divide_vmty.
Qed.

Lemma ty_vmty_same `{!typeG Σ} {𝔄} (ty ty': type 𝔄) x : ty_vmty ty x = ty_vmty ty' x.
Proof. by rewrite -!ty_vmty_eq. Qed.

(** The metadata of a fat pointer is valid if its length is in the range of [usize] (MiniRust's
    [PointerMeta::ElementCount] is a [usize]) or its vtable pointer is a valid pointer
    ([PointerMeta::VTablePointer]); the metadata of a thin pointer is trivially valid. *)
Definition pm_valid (pm: ptr_meta) : Prop :=
  match pm with
  | PMThin => True
  | PMLen n => int_in_range usize (Z.of_nat n)
  | PMVtable vtable _ => ptr_valid vtable
  end.

(** The validity of a pointer to [x] at [l]: the addresses of the bytes of [x] are valid
    ([ptr_valid_range] at the value-dependent size) and, for an unsized [x] (a slice), its
    metadata is valid, so that the fat pointer has a MiniRust value ([ptr_val_vvalid]). For a
    sized type it is the validity at the static size ([ty_vvalid_sized], an equality). *)
Definition ty_vvalid `{!typeG Σ} {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : Prop :=
  if syn_sized 𝔄 then ptr_valid_range l (ty_vsize ty x)
  else ptr_valid_range l (ty_vsize ty x) ∧ pm_valid (syn_pmeta x).
Global Instance: Params (@ty_vvalid) 3 := {}.

Lemma ty_vvalid_same `{!typeG Σ} {𝔄} (ty ty': type 𝔄) l x : ty_vvalid ty l x = ty_vvalid ty' l x.
Proof. by rewrite /ty_vvalid /ty_vsize (ty_vmty_same ty ty'). Qed.

Lemma ty_vvalid_range `{!typeG Σ} {𝔄} (ty: type 𝔄) l x :
  ty_vvalid ty l x → ptr_valid_range l (ty_vsize ty x).
Proof. rewrite /ty_vvalid. by destruct (syn_sized 𝔄); [|intros [??]]. Qed.

(** For an unsized type, the validity is the range and the metadata. *)
Lemma ty_vvalid_unsized `{!typeG Σ} {𝔄} (ty: type 𝔄) l x :
  ¬ syn_sized 𝔄 → ty_vvalid ty l x = (ptr_valid_range l (ty_vsize ty x) ∧ pm_valid (syn_pmeta x)).
Proof. rewrite /ty_vvalid. by destruct (syn_sized 𝔄). Qed.

(** A pointer at a valid range has a MiniRust value. *)
Lemma ptr_val_vvalid `{!typeG Σ} {𝔄} (ty: type 𝔄) l x :
  ty_vvalid ty l x → ptr_val l (syn_pmeta x) = Some (ptr_value l (syn_pmeta x)).
Proof.
  rewrite /ty_vvalid /ptr_val. destruct (syn_sized 𝔄) eqn:Hs.
  - intros [??]. rewrite decide_True; [|split; lia]. rewrite syn_pmeta_sized //. by rewrite Hs.
  - intros [[??] Hm]. rewrite decide_True; [|split; lia].
    destruct (syn_pmeta x) as [|n|vtable m]; [done|by rewrite decide_True..].
Qed.

(** [ty_bytes ty x bs]: the bytes [bs] represent the value [x] of [ty], i.e. [x] has a
    MiniRust value ([ty_val x]) and [bs] decode to it at [ty_mty] (so they have the size
    [ty_bsize ty], [ty_bytes_length]). A value without a MiniRust value (a closure, a
    cell) has no byte representation. This is what a parent owns for its pointee (see
    [own_ty] in [typing/own.v]). *)
Definition ty_bytes `{!typeG Σ} {𝔄} (ty: type 𝔄) (x: ~~𝔄) (bs: list abyte) : Prop :=
  ∃ v, ty.(ty_val) x = Some v ∧ decode_value (ty_mty ty) bs = Some v.

(** [ty_fbytes R ty x fbs]: the fancy bytes [fbs] (positions of cells or bytes) represent the
    value [x] of [ty], with a local registry [R] of the cells: they have the size
    [ty_bsize ty], and represent the fancy value [ty_fval x] at [ty_mty] ([frepr]). This
    is what a parent owns for its pointee (see [bytes_own] in [typing/own.v]). For a
    value with a MiniRust value, and so for every value of a type without cells, the fancy
    bytes are the plain bytes of [ty_bytes] (see [typing/bytes_layout.v]). *)
Definition ty_fbytes `{!typeG Σ} {𝔄} (R: gmap positive (mty * list positive)) (ty: type 𝔄)
    (x: ~~𝔄) (fbs: list (positive + abyte)) : Prop :=
  length fbs = ty_bsize ty ∧ ∃ fv, ty.(ty_fval) x = Some fv ∧ frepr R (ty_mty ty) fbs fv.

(** The byte-preserving maps ([syn_fbytes], [syn_bincl], [syn_bincl_iso]) are in
    [prophecy/syn_type.v], with [Isoₛ]. *)

(** The syntactic types without cells ([syn_nocell]), as a class: for a syntactic type
    whose head constructor is known, it is solved by computation (or by the instances for
    structs and sums). The byte rules that read a value of a generic type ([Load] and
    [MemCopy] of the leaf of a place) need it: the bytes of a value with cells are not
    plain. *)
Class NoCell (𝔄: syn_type) : Prop := no_cell : syn_nocell 𝔄.
Global Hint Extern 1 (NoCell _) => exact I : typeclass_instances.

(** Lists of syntactic types without cells, for structs and enums (of type variables). *)
Class NoCellL (𝔄l: list syn_type) : Prop := no_cell_l : forallb syn_nocell 𝔄l.
Global Instance nil_nocell : NoCellL [].
Proof. done. Qed.
Global Instance cons_nocell 𝔄 𝔄l : NoCell 𝔄 → NoCellL 𝔄l → NoCellL (𝔄 :: 𝔄l).
Proof. rewrite /NoCellL /NoCell /=. intros. by apply andb_True. Qed.
Global Instance enum_nocell EL 𝔄l : NoCellL 𝔄l → NoCell (enumₛ EL 𝔄l).
Proof. done. Qed.
Global Instance struct_nocell L 𝔄l : NoCellL 𝔄l → NoCell (structₛ L 𝔄l).
Proof. done. Qed.

(** The sized syntactic types ([syn_sized]): all but the slices. Like [NoCell], it is a
    computable fact about the syntactic type, solved by computation for a concrete type. *)
Class Sized (𝔄: syn_type) : Prop := sized : syn_sized 𝔄.
Global Hint Extern 1 (Sized _) => exact I : typeclass_instances.

(** For a sized type, the value-dependent MiniRust type is the static one. *)
Lemma ty_vmty_sized `{!typeG Σ} {𝔄} `{!Sized 𝔄} (ty: type 𝔄) x : ty_vmty ty x = ty_mty ty.
Proof. by rewrite -ty_vmty_eq -ty_mty_eq syn_vmty_sized. Qed.
Lemma ty_vsize_sized `{!typeG Σ} {𝔄} `{!Sized 𝔄} (ty: type 𝔄) x : ty_vsize ty x = ty_bsize ty.
Proof. by rewrite /ty_vsize ty_vmty_sized. Qed.
Lemma ty_vvalid_sized `{!typeG Σ} {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l x :
  ty_vvalid ty l x = ptr_valid_range l (ty_bsize ty).
Proof.
  rename select (Sized 𝔄) into Hs. rewrite /ty_vvalid (ty_vsize_sized ty x). move: Hs.
  rewrite /Sized. by destruct (syn_sized 𝔄).
Qed.

Lemma ty_vvalid_sized_syn `{!typeG Σ} {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l x :
  ty_vvalid ty l x = ptr_valid_range l (syn_bsize 𝔄).
Proof. by rewrite ty_vvalid_sized /ty_bsize -ty_mty_eq. Qed.

(** The value-dependent size and validity of a pointee only depend on its metadata. *)
Lemma ty_vsize_pmeta `{!typeG Σ} {𝔄} (ty: type 𝔄) x x' :
  syn_pmeta x = syn_pmeta x' → ty_vsize ty x = ty_vsize ty x'.
Proof. intros H. by rewrite /ty_vsize -!ty_vmty_eq /syn_vmty H. Qed.

Lemma ty_vvalid_pmeta `{!typeG Σ} {𝔄} (ty: type 𝔄) l x x' :
  syn_pmeta x = syn_pmeta x' → ty_vvalid ty l x = ty_vvalid ty l x'.
Proof. intros H. by rewrite /ty_vvalid (ty_vsize_pmeta ty x x') // H. Qed.

(** The alignment and the vtables of a pointer of the metadata [pm] to a referent of type [𝔄]
    at [l]: [l] is aligned to the value-dependent alignment of the referent (that of the
    vtable of [pm] for a trait object), and the vtables of [pm] are owned ([pm_vtable_own]).
    [vptr_ok l x] is that of a pointer to [x]. References, boxes and the pointer steps of
    places keep it next to [ty_vvalid]: a dereference computes the alignment of its referent
    from the metadata. For a sized type it is the static alignment ([vptr_ok_sized]). *)
Definition vptr_okm `{!typeG Σ} (𝔄: syn_type) (l: thin_ptr) (pm: ptr_meta) : iProp Σ :=
  ⌜thin_ptr_aligned l (mty_align (lm_vmty (syn_meta 𝔄) pm))⌝ ∗ pm_vtable_own pm.
Definition vptr_ok `{!typeG Σ} {𝔄} (l: thin_ptr) (x: ~~𝔄) : iProp Σ := vptr_okm 𝔄 l (syn_pmeta x).
Global Instance: Params (@vptr_okm) 4 := {}.
Global Instance: Params (@vptr_ok) 4 := {}.

Global Instance vptr_okm_persistent `{!typeG Σ} 𝔄 l pm : Persistent (vptr_okm 𝔄 l pm).
Proof. apply _. Qed.
Global Instance vptr_okm_timeless `{!typeG Σ} 𝔄 l pm : Timeless (vptr_okm 𝔄 l pm).
Proof. apply _. Qed.
Global Instance vptr_ok_persistent `{!typeG Σ} {𝔄} l (x: ~~𝔄) : Persistent (vptr_ok l x).
Proof. apply _. Qed.
Global Instance vptr_ok_timeless `{!typeG Σ} {𝔄} l (x: ~~𝔄) : Timeless (vptr_ok l x).
Proof. apply _. Qed.

Lemma vptr_ok_pmeta `{!typeG Σ} {𝔄} l (x x': ~~𝔄) :
  syn_pmeta x = syn_pmeta x' → vptr_ok l x = vptr_ok l x'.
Proof. intros H. by rewrite /vptr_ok H. Qed.

Lemma vptr_ok_sized_eq `{!typeG Σ} {𝔄} `{!Sized 𝔄} l (x x': ~~𝔄) : vptr_ok l x = vptr_ok l x'.
Proof. apply vptr_ok_pmeta. rewrite !syn_pmeta_sized //; apply sized. Qed.

Lemma vptr_ok_aligned `{!typeG Σ} {𝔄} (ty: type 𝔄) l x :
  vptr_ok l x -∗ ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝.
Proof. rewrite -ty_vmty_eq. by iIntros "[$ _]". Qed.

Lemma vptr_ok_vtable `{!typeG Σ} {𝔄} l (x: ~~𝔄) : vptr_ok l x -∗ pm_vtable_own (syn_pmeta x).
Proof. by iIntros "[_ $]". Qed.

Lemma vptr_ok_intro `{!typeG Σ} {𝔄} (ty: type 𝔄) l x :
  thin_ptr_aligned l (mty_align (ty_vmty ty x)) → pm_vtable_own (syn_pmeta x) -∗ vptr_ok l x.
Proof. rewrite -ty_vmty_eq. by iIntros (?) "$". Qed.

Lemma vptr_ok_sized `{!typeG Σ} {𝔄} l (x: ~~𝔄) :
  syn_sized 𝔄 → vptr_ok l x ⊣⊢ ⌜thin_ptr_aligned l (syn_align 𝔄)⌝.
Proof.
  intros Hs. rewrite /vptr_ok /vptr_okm syn_pmeta_sized // /pm_vtable_own /=.
  rewrite bi.sep_emp. have H := syn_vmty_sized x Hs. rewrite /syn_vmty syn_pmeta_sized // in H.
  by rewrite H.
Qed.

Lemma vptr_ok_Sized `{!typeG Σ} {𝔄} `{!Sized 𝔄} l (x: ~~𝔄) :
  vptr_ok l x ⊣⊢ ⌜thin_ptr_aligned l (syn_align 𝔄)⌝.
Proof. apply vptr_ok_sized, sized. Qed.

(** The MiniRust value [ptr_value l pm] of a pointer passes the check of [l] at the metadata
    value of [pm]. *)
Lemma check_value_ptr_value σ pt l pm :
  check_value σ (MPtr pt) (ptr_value l pm) ↔ check_ptr σ pt l (pm_mval pm).
Proof. by destruct pm. Qed.

(** The checks of a safe pointer to [x] at [l] ([check_safe_ptr]): the size and the alignment
    of the referent ([ComputeSize], [ComputeAlign]), non-null, aligned and inhabited, from the
    validity of the range ([ty_vvalid]), the alignment and the vtables ([vptr_ok], whose
    vtables are in the heap [σ]); with [full], given that the bytes of the referent are live. *)
Lemma check_safe_ptr_intro `{!typeG Σ} {𝔄} (ty: type 𝔄) σ (full: bool) l x :
  ty_vvalid ty l x →
  (full = true → ∀ i : Z, (0 ≤ i < Z.of_nat (ty_vsize ty x))%Z → thin_ptr_alive σ (l +ₗ i)) →
  heap_ctx σ -∗ vptr_ok l x -∗
  ⌜check_safe_ptr σ full (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)) l
    (pm_mval (syn_pmeta x))⌝.
Proof.
  iIntros (Hvv Hfull) "σ [%Hal Vtable]".
  have Hval : lm_valid (syn_meta 𝔄).
  { apply (lm_vmty_invalid_size l _ (syn_pmeta x)). apply ty_vvalid_range in Hvv.
    by rewrite /ty_vsize -ty_vmty_eq in Hvv. }
  iAssert ⌜∀ vtable m, syn_pmeta x = PMVtable vtable m →
    mty_wf m ∧ ∃ ps, vtable_lookup σ vtable = Some (VTable (mty_size m) (mty_align m) ps)⌝%I as %Hvtable.
  { iIntros (vtable m Hpm). rewrite /pm_vtable_own Hpm /=. iDestruct "Vtable" as "[[%Hwf [%ps Hv]] _]".
    iDestruct (heap_vtable_lookup with "σ Hv") as %Hl. iPureIntro. split; [done|]. by exists ps. }
  iAssert ⌜full = true → int_in_range isize (Z.of_nat (ty_vsize ty x)) ∧
    dereferenceable σ l (ty_vsize ty x)⌝%I as %Hd.
  { destruct full; [|by iIntros (?)]. iDestruct (heap_ctx_deref with "σ") as %?; [by apply Hfull|].
    by iIntros (_). }
  iPureIntro. exists (ty_vsize ty x), (mty_align (lm_vmty (syn_meta 𝔄) (syn_pmeta x))).
  split_and!; [|apply ty_vvalid_range in Hvv; destruct Hvv; lia|done|apply (syn_inhabited_of _ x)|].
  - rewrite /syn_pointee /= lm_pointee_ls_valid //.
    rewrite (ls_size_align_lm_vtable _ _ _ _ Hval Hvtable); [|by rewrite syn_kind_pmeta syn_kind_meta].
    by rewrite /ty_vsize -ty_vmty_eq.
  - done.
Qed.

(** A type without cells is sized (a slice counts as a cell, [syn_nocell]). *)
Global Instance nocell_sized 𝔄 : NoCell 𝔄 → Sized 𝔄 | 50.
Proof.
  rewrite /NoCell /Sized. intros H. destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|].
  by rewrite syn_nocell_unsized in H.
Qed.

Lemma ty_vmty_abstract `{!typeG Σ} {𝔄} (ty: type 𝔄) x x' :
  syn_abstract x = syn_abstract x' → ty_vmty ty x = ty_vmty ty x'.
Proof. intros H. by rewrite /ty_vmty (syn_abstract_pmeta _ _ H). Qed.
Lemma ty_vvalid_abstract `{!typeG Σ} {𝔄} (ty: type 𝔄) l x x' :
  syn_abstract x = syn_abstract x' → ty_vvalid ty l x = ty_vvalid ty l x'.
Proof. intros H. by rewrite /ty_vvalid /ty_vsize (ty_vmty_abstract _ _ _ H) (syn_abstract_pmeta _ _ H). Qed.

(** A pointer at a valid range of the static size of its pointee points to a sized type
    ([ptr_valid_range_sized]). *)
Lemma ptr_valid_range_Sized {𝔄} l : ptr_valid_range l (syn_bsize 𝔄) → Sized 𝔄.
Proof. apply ptr_valid_range_sized. Qed.

(** A value with a MiniRust value is of a sized type. *)
Lemma syn_val_sized {𝔄} (x: ~~𝔄) v : syn_val x = Some v → Sized 𝔄.
Proof.
  intros Hv. destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|].
  by rewrite syn_val_unsized in Hv.
Qed.

(** A well-formed MiniRust value at the MiniRust type of a syntactic type: the type is sized
    (an unsized type has the uninhabited [never_mty]). *)
Lemma val_wf_sized {𝔄} w : val_wf (syn_mty 𝔄) w → Sized 𝔄.
Proof.
  intros Hw. destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|].
  destruct (syn_mty_unsized _ Hs) as [a Ha]. rewrite Ha /never_mty in Hw.
  inversion Hw. by simplify_list_eq.
Qed.

Section ty_mty_lemmas.
  Context `{!typeG Σ}.

  Lemma ty_mty_wf {𝔄} (ty: type 𝔄) : mty_wf (ty_mty ty).
  Proof. rewrite -ty_mty_eq. apply syn_mty_wf. Qed.

  Lemma ty_val_wf {𝔄} (ty: type 𝔄) x v : ty.(ty_val) x = Some v → val_wf (ty_mty ty) v.
  Proof. rewrite -ty_mty_eq -ty_val_eq. apply syn_val_wf. Qed.

  Lemma ty_bsize_eq {𝔄} (ty: type 𝔄) : ty_bsize ty = syn_bsize 𝔄.
  Proof. by rewrite /ty_bsize -ty_mty_eq. Qed.

  Lemma ty_align_eq {𝔄} (ty: type 𝔄) : ty_align ty = syn_align 𝔄.
  Proof. by rewrite /ty_align -ty_mty_eq. Qed.

  (** Types of the same syntactic type have the same MiniRust types and values. *)
  Lemma ty_mty_same {𝔄} (ty ty': type 𝔄) : (ty_mty ty) = (ty_mty ty').
  Proof. by rewrite -!ty_mty_eq. Qed.
  Lemma ty_val_same {𝔄} (ty ty': type 𝔄) x : ty.(ty_val) x = ty'.(ty_val) x.
  Proof. by rewrite -!ty_val_eq. Qed.
  Lemma ty_bytes_same {𝔄} (ty ty': type 𝔄) x bs : ty_bytes ty x bs ↔ ty_bytes ty' x bs.
  Proof. by rewrite /ty_bytes (ty_mty_same ty ty') (ty_val_same ty ty'). Qed.
  Lemma ty_fval_same {𝔄} (ty ty': type 𝔄) x : ty.(ty_fval) x = ty'.(ty_fval) x.
  Proof. by rewrite -!ty_fval_eq. Qed.

  (** For a type without cells, the fancy value is the MiniRust value. *)
  Lemma ty_fval_nocell {𝔄} (ty: type 𝔄) x :
    syn_nocell 𝔄 → ty.(ty_fval) x = fv_lift <$> ty.(ty_val) x.
  Proof. rewrite -ty_fval_eq -ty_val_eq. apply syn_fval_nocell. Qed.
  Lemma ty_fval_nocell_cells {𝔄} (ty: type 𝔄) x fv :
    syn_nocell 𝔄 → ty.(ty_fval) x = Some fv → fv_cells fv = [].
  Proof.
    intros H. rewrite ty_fval_nocell // => /fmap_Some [v [_ ->]]. apply fv_cells_lift.
  Qed.

  Lemma ty_fbytes_same {𝔄} (ty ty': type 𝔄) R x fbs :
    ty_fbytes R ty x fbs ↔ ty_fbytes R ty' x fbs.
  Proof. by rewrite /ty_fbytes /ty_bsize (ty_mty_same ty ty') (ty_fval_same ty ty'). Qed.

  Lemma ty_bytes_decode {𝔄} (ty: type 𝔄) x bs v :
    ty_bytes ty x bs → ty.(ty_val) x = Some v → decode_value (ty_mty ty) bs = Some v.
  Proof. intros (w & Hw & Hd) Hv. by rewrite Hd -Hw Hv. Qed.

  Lemma ty_bytes_length {𝔄} (ty: type 𝔄) x bs : ty_bytes ty x bs → length bs = ty_bsize ty.
  Proof. intros (v & _ & Hd). by eapply decode_value_length. Qed.

  Lemma ty_bytes_val {𝔄} (ty: type 𝔄) x bs : ty_bytes ty x bs → is_Some (ty.(ty_val) x).
  Proof. intros (v & Hv & _). by eexists. Qed.

  (** The encoding of the value of [x] represents [x]. *)
  Lemma ty_bytes_encode {𝔄} (ty: type 𝔄) x v :
    ty.(ty_val) x = Some v → ty_bytes ty x (encode_value (ty_mty ty) v).
  Proof.
    intros Hv. exists v. split; [done|].
    apply decode_encode_value; [apply ty_mty_wf|by eapply ty_val_wf].
  Qed.
End ty_mty_lemmas.

Section ty_shr_lemmas.
  Context `{!typeG Σ}.

  (** Lifetime monotonicity for a lifetime inclusion (without laters). *)
  Lemma ty_shr_lft_mono0 {𝔄} (ty: type 𝔄) κ κ' x d g tid :
    κ' ⊑ κ -∗ ty.(ty_shr) κ x d g tid -∗ ty.(ty_shr) κ' x d g tid.
  Proof.
    iIntros "Incl Shr". iDestruct (ty_shr_lft_mono with "Incl Shr") as "Shr".
    by rewrite Nat.add_0_r.
  Qed.

  (** Whether a type uses the default sharing predicate. This is the case for every
      type defined with [ty_shr := default_shr ...] (and provable by [done]). *)
  Definition ty_shr_is_default {𝔄} (ty: type 𝔄) : Prop :=
    ∀ κ x d g tid, ty.(ty_shr) κ x d g tid = default_shr ty.(ty_gho_own) κ x d g tid.

  Lemma ty_shr_default_guard {𝔄} (ty: type 𝔄) κ x d g tid :
    ty_shr_is_default ty →
    ty.(ty_shr) κ x d g tid ⊣⊢ (@[κ] &&{↑NllftG; g+1}&&> ty.(ty_gho_own) x d g tid).
  Proof.
    move=> Def. rewrite Def. apply default_shr_guard. exact (ty_gho_own_depth_mono ty).
  Qed.
  Lemma ty_shr_default_to_guard {𝔄} (ty: type 𝔄) κ x d g tid :
    ty_shr_is_default ty →
    ty.(ty_shr) κ x d g tid -∗ (@[κ] &&{↑NllftG; g+1}&&> ty.(ty_gho_own) x d g tid).
  Proof. move=> ?. rewrite ty_shr_default_guard //. iIntros "$". Qed.

  Lemma ty_shr_default_from_guard {𝔄} (ty: type 𝔄) κ x d g tid :
    ty_shr_is_default ty →
    (@[κ] &&{↑NllftG; g+1}&&> ty.(ty_gho_own) x d g tid) -∗ ty.(ty_shr) κ x d g tid.
  Proof. move=> ?. rewrite ty_shr_default_guard //. iIntros "$". Qed.
End ty_shr_lemmas.

Notation typel := (hlist type).

Definition ty_outlives_E `{!typeG Σ} {𝔄} (ty: type 𝔄) (κ: lft) : elctx :=
  (λ α, κ ⊑ₑ α) <$> ty.(ty_lfts).

Lemma ty_outlives_E_elctx_sat `{!typeG Σ} {𝔄} E L (ty: type 𝔄) α β :
  ty_outlives_E ty β ⊆+ E → lctx_lft_incl E L α β →
  elctx_sat E L (ty_outlives_E ty α).
Proof.
  rewrite /ty_outlives_E. elim ty.(ty_lfts)=> [|?? IH]; [by solve_typing|].
  move=> Sub Incl. apply elctx_sat_lft_incl.
  - etrans; [by apply Incl|].
    eapply lctx_lft_incl_external, elem_of_submseteq, Sub. set_solver.
  - apply IH, Incl. etrans; [|by apply Sub]. by apply submseteq_cons.
Qed.

Lemma ty_outlives_E_elctx_sat_mono `{!typeG Σ} {𝔄} κ κ' (ty: type 𝔄) E L :
  lctx_lft_incl E L κ' κ → elctx_sat E L (ty_outlives_E ty κ) →
  elctx_sat E L (ty_outlives_E ty κ').
Proof.
  move=> ?. rewrite /ty_outlives_E. elim (ty_lfts ty); [done|]=>/= ?? IH ?.
  apply elctx_sat_lft_incl. { etrans; [done|]. by eapply elctx_sat_head. }
  apply IH. by eapply elctx_sat_tail.
Qed.

Lemma elctx_interp_ty_outlives_E `{!typeG Σ} {𝔄} (ty: type 𝔄) α :
  elctx_interp (ty_outlives_E ty α) ⊣⊢ α ⊑ ty_lft ty.
Proof.
  rewrite /ty_outlives_E /elctx_elt_interp big_sepL_fmap /=.
  elim ty.(ty_lfts)=>/= [|κ l ->].
  { iSplit; iIntros "_"; [|done]. iApply lft_incl_static. }
  iSplit.
  - iIntros "#[??]". by iApply llftl_incl_glb.
  - iIntros "#Incl".
    iSplit; (iApply llftl_incl_trans; [iApply "Incl"|]);
      [iApply llftl_intersect_incl_l|iApply llftl_intersect_incl_r].
Qed.

Definition tyl_lfts `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) : list lft :=
  concat ((λ _, ty_lfts) +c<$> tyl).
Definition tyl_lft `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) : lft :=
  lft_intersect_list (tyl_lfts tyl).
Definition tyl_E `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) : elctx :=
  concat ((λ _, ty_E) +c<$> tyl).
Definition tyl_outlives_E `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) (κ: lft) : elctx :=
  concat ((λ _ ty, ty_outlives_E ty κ) +c<$> tyl).

Lemma tyl_lfts_lookup_sublist `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) i :
  ty_lfts (tyl +!! i) `sublist_of` tyl_lfts tyl.
Proof.
  move: i. elim: tyl=>/=. { move=> i. inv_fin i. }
  move=> > IH i. inv_fin i=>/=. { exact: sublist_inserts_r. }
  etrans; [exact: IH|]. exact: sublist_inserts_l.
Qed.

Lemma tyl_outlives_E_elctx_sat `{!typeG Σ} {𝔄l} E L (tyl: typel 𝔄l) α β :
  tyl_outlives_E tyl β ⊆+ E → lctx_lft_incl E L α β →
  elctx_sat E L (tyl_outlives_E tyl α).
Proof.
  elim tyl; [solve_typing|]=> > IH Outlv Incl. apply elctx_sat_app.
  - eapply ty_outlives_E_elctx_sat; [|by apply Incl]. etrans; [|by apply Outlv].
    by apply submseteq_inserts_r.
  - apply IH; [|done]. etrans; [|by apply Outlv]. by apply submseteq_inserts_l.
Qed.

Lemma tyl_outlives_E_elctx_sat_mono `{!typeG Σ} {𝔄l} κ κ' (tyl: typel 𝔄l) E L :
  lctx_lft_incl E L κ' κ → elctx_sat E L (tyl_outlives_E tyl κ) →
  elctx_sat E L (tyl_outlives_E tyl κ').
Proof.
  move=> ?. rewrite /tyl_outlives_E. elim tyl; [done|]=>/= ???? IH ?.
  apply elctx_sat_app; last first. { apply IH. by eapply elctx_sat_app_r. }
  eapply ty_outlives_E_elctx_sat_mono; [done|]. by eapply elctx_sat_app_l.
Qed.

(** Simple Type *)

Record simple_type `{!typeG Σ} 𝔄 := {
  st_lfts: list lft;
  st_E: elctx;
  
  st_gho: ~~𝔄 → nat → nat → thread_id → iProp Σ;
  
  st_gho_persistent x d g tid: Persistent (st_gho x d g tid);
  
  st_gho_depth_mono d g d' g' x tid :
    (d ≤ d')%nat → (g ≤ g')%nat → st_gho x d g tid -∗
        st_gho x d' g' tid ;
        
  st_guard_proph κ x n d g tid R :
      llft_ctx -∗
      κ ⊑ lft_intersect_list st_lfts -∗
      ▷ st_gho x d g tid -∗
      ▷^(d*(g+2)) (
          (R &&{↑NllftG; n}&&> @[κ]) -∗
          (R &&{↑NllftG; n}&&> st_gho x d g tid) -∗
          proph_grd R (n + d*(g+1)) (vπ x)
      );
  (* As [ty_gho_pers_vtable]. *)
  st_gho_vtable x d g tid : st_gho x d g tid -∗ syn_vtable_own x;
  (* As [ty_check]. *)
  st_check E x d g tid G σ fv v :
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
      syn_fval x = Some fv → fv_agree (syn_mty 𝔄) fv v →
      llft_ctx -∗
      (⌜mty_nsafe (syn_mty 𝔄) ≠ 0⌝ → G &&{↑NllftG}&&> @[lft_intersect_list st_lfts]) -∗ G -∗
      heap_ctx σ -∗ st_gho x d g tid ={E}=∗
        (▷^(S g) ◇ ⌜check_value σ (syn_mty 𝔄) v⌝) ∗ G ∗ heap_ctx σ;
}.
Global Existing Instance st_gho_persistent.
Global Instance: Params (@vπ) 3 := {}.
Global Instance: Params (@st_lfts) 3 := {}.
Global Instance: Params (@st_E) 3 := {}.
Global Instance: Params (@st_gho) 3 := {}.
Arguments st_lfts {_ _ _} _ / : simpl nomatch.
Arguments st_E {_ _ _} _ / : simpl nomatch.
Arguments st_gho {_ _ _} _ _ _ _ / : simpl nomatch.

Program Definition ty_of_st `{!typeG Σ} {𝔄} (st: simple_type 𝔄) : type 𝔄 := {|
  ty_lfts := st.(st_lfts);
  ty_E := st.(st_E);
  ty_gho_own := st.(st_gho);
  ty_gho_res := st.(st_gho);
  ty_gho_pers := st.(st_gho);
  ty_meta := syn_meta 𝔄; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
  ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
  ty_shr κ x d g tid := default_shr st.(st_gho) κ x d g tid ∗ ▷ st.(st_gho) x d g tid;
|}%I.
Next Obligation. move=> >. intros. iIntros "#A".
  iSplit. { by iApply st_gho_depth_mono. } iIntros "_". iFrame "A".
Qed.
Next Obligation. move=> >. intros. iIntros "#A". by iApply st_gho_depth_mono. Qed.
Next Obligation. move=> >. iIntros. iFrame "#". Qed.
Solve All Obligations with
  try (intros; cbn beta; first
    [ apply _
    | iIntros "#Incl [S #G]"; iSplitL "S"; [by iApply (default_shr_lft_mono with "Incl S")|];
      iNext; iApply (st_gho_depth_mono with "G"); lia
    | iIntros "[S #G]"; iSplitL "S"; [by iApply default_shr_depth_mono|];
      iNext; by iApply st_gho_depth_mono
    | iIntros "#LFT _ #P _ G Bor";
      iMod (default_shr_share with "LFT G Bor") as "U"; [solve_ndisj|];
      iModIntro; iApply (step_fupdN_wand with "U"); iIntros ">[$ $] !>"; by iNext
    | iIntros "#LFT _ _ G #P";
      iMod (default_shr_share_res with "LFT G P") as "U"; [solve_ndisj|];
      iModIntro; iApply (step_fupdN_wand with "U"); iIntros ">($ & $ & $) !>"; by iNext ]).
Next Obligation.
  intros Σ ? 𝔄 st κ x n d g tid R. iIntros "#LFT #Incl [Shr Gho]".
  iApply (default_shr_guard_proph with "LFT Incl Gho Shr").
  - move=> > ??. iIntros "#A". iSplit; [by iApply st_gho_depth_mono|]. by iIntros "_".
  - move=> >. apply st_guard_proph.
Qed.
Next Obligation. by iIntros. Qed.
Next Obligation. by iIntros. Qed.
Next Obligation. intros. apply st_gho_vtable. Qed.
Next Obligation.
  intros. iIntros "LFT Gκ G σ #Own".
  iMod (st_check with "LFT Gκ G σ Own") as "($ & $ & $)"; [done..|]. by iFrame "Own".
Qed.

Coercion ty_of_st: simple_type >-> type.

(** Plain Type *)

Record plain_type `{!typeG Σ} 𝔄 := {
  pt_gho: ~~𝔄 → thread_id → iProp Σ;
  pt_gho_persistent x tid : Persistent (pt_gho x tid);
  pt_const : ∀ (x : ~~𝔄) π1 π2 , @vπ 𝔄 x π1 = @vπ 𝔄 x π2;
  pt_non_prophetic (x: ~~𝔄) : ξl x = [];
  (* A plain value has no trait-object metadata. *)
  pt_novts (x: ~~𝔄) : syn_vtables x = [];
  (* As [ty_check]: the ownership gives the validity of the value (e.g. a vtable pointer
     owns its vtable). *)
  pt_check x tid σ fv v : syn_fval x = Some fv → fv_agree (syn_mty 𝔄) fv v →
    pt_gho x tid -∗ heap_ctx σ -∗
    ⌜check_value σ (syn_mty 𝔄) v⌝;
}.
Global Existing Instance pt_gho_persistent.
Global Instance: Params (@pt_gho) 3 := {}.
Arguments pt_gho {_ _ _} _ _ _ / : simpl nomatch.

Program Definition st_of_pt `{!typeG Σ} {𝔄} (pt: plain_type 𝔄) : simple_type 𝔄 := {|
  st_lfts := [];
  st_E := [];
  st_gho x d g tid := pt.(pt_gho) x tid;
|}%I.
Next Obligation. iIntros. iFrame "#". Qed.
Next Obligation.
  intros. iIntros "_ _ _". iApply bi.laterN_intro. iIntros "_ _".
  iApply proph_grd_nil. apply syn_indep_nil. apply (pt_non_prophetic _ pt).
Qed.
Next Obligation. intros. iIntros "_". by rewrite /syn_vtable_own pt_novts. Qed.
Next Obligation.
  intros. iIntros "_ _ $ σ Own". iDestruct (pt_check with "Own σ") as %?; [done..|].
  iFrame. by iApply laterN_except_0_pure_intro.
Qed.

Coercion st_of_pt: plain_type >-> simple_type.

Declare Scope lrust_type_scope.
Delimit Scope lrust_type_scope with T.
Bind Scope lrust_type_scope with type.

(** Ghost Type *)

Record ghost_type `{!typeG Σ} 𝔄 := {
  gt_gho : ~~𝔄 → thread_id → iProp Σ;
  gt_const : ∀ (x : ~~𝔄) π1 π2 , @vπ 𝔄 x π1 = @vπ 𝔄 x π2;
  gt_non_prophetic (x: ~~𝔄) : @ξl 𝔄 x = [];
  (* A ghost value has no trait-object metadata. *)
  gt_novts (x: ~~𝔄) : syn_vtables x = [];
  (* As [ty_check]: a MiniRust value that agrees with the fancy value of a ghost value is
     valid. *)
  gt_check σ (x: ~~𝔄) fv v :
    syn_fval x = Some fv → fv_agree (syn_mty 𝔄) fv v → check_value σ (syn_mty 𝔄) v;
}.
Global Instance: Params (@gt_gho) 3 := {}.
Arguments gt_gho {_ _ _} _ _ / : simpl nomatch.

Program Definition ty_of_gt `{!typeG Σ} {𝔄} (gt: ghost_type 𝔄) : type 𝔄 := {|
  ty_lfts := [];
  ty_E := [];
  ty_gho_own x d g tid := gt.(gt_gho) x tid;
  ty_gho_res x d g tid := gt.(gt_gho) x tid;
  ty_gho_pers x d g tid := True%I;
  ty_meta := syn_meta 𝔄; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
  ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
  ty_shr := default_shr (λ x d g tid, gt.(gt_gho) x tid);
|}%I.
Next Obligation. iIntros "**". iFrame. iIntros. done. Qed.
Next Obligation. iIntros "**". iFrame. iIntros. done. Qed.
Next Obligation. iIntros. done. Qed.
Solve All Obligations with try solve_default_shr.
Next Obligation.
  intros. iIntros "_ _ _". iApply bi.laterN_intro. iIntros "_".
  iApply proph_grd_nil. apply syn_indep_nil. apply (gt_non_prophetic _ gt).
Qed.
Next Obligation. by iIntros. Qed.
Next Obligation. by iIntros. Qed.
Next Obligation. intros. iIntros "_". by rewrite /syn_vtable_own gt_novts. Qed.
Next Obligation.
  intros. iIntros "_ _ $ $ $ !>". iApply laterN_except_0_pure_intro. by eapply gt_check.
Qed.

Coercion ty_of_gt: ghost_type >-> type.

(** * OFE Structures on Types *)

Section ofe.
  Context `{!typeG Σ}.

  (**  Type *)

  Inductive type_equiv' {𝔄} (ty ty': type 𝔄) : Prop := TypeEquiv :
    ty.(ty_lfts) = ty'.(ty_lfts) →
    ty.(ty_E) = ty'.(ty_E) →
    (∀x d g tid, ty.(ty_gho_own) x d g tid ≡ ty'.(ty_gho_own) x d g tid) →
    (∀x d g tid, (ty.(ty_gho_pers) x d g tid)%I ≡ (ty'.(ty_gho_pers) x d g tid)%I) →
    (∀κ x d g tid, ty.(ty_shr) κ x d g tid ≡ ty'.(ty_shr) κ x d g tid) →
    type_equiv' ty ty'.
  Global Instance type_equiv {𝔄} : Equiv (type 𝔄) := type_equiv'.
  Inductive type_dist' {𝔄} (n: nat) (ty ty': type 𝔄) : Prop := TypeDist:
    ty.(ty_lfts) = ty'.(ty_lfts) → ty.(ty_E) = ty'.(ty_E) →
    (∀x d g tid, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid) →
    (∀x d g tid, (ty.(ty_gho_pers) x d g tid)%I ≡{n}≡ (ty'.(ty_gho_pers) x d g tid)%I) →
    (∀κ x d g tid, ty.(ty_shr) κ x d g tid ≡{n}≡ ty'.(ty_shr) κ x d g tid) →
    type_dist' n ty ty'.
  Global Instance type_dist {𝔄} : Dist (type 𝔄) := type_dist'.

  Definition type_unpack {𝔄} (ty: type 𝔄)
    : prodO (prodO (prodO (prodO
        (listO lftO)
        (listO (prodO lftO lftO)))
        (~~𝔄 -d> nat -d> nat -d> thread_id -d> iProp Σ))
        (~~𝔄 -d> nat -d> nat -d> thread_id -d> iProp Σ))
        (lft -d> ~~𝔄 -d> nat -d> nat -d> thread_id -d> iProp Σ) :=
    (ty.(ty_lfts), ty.(ty_E), ty.(ty_gho_own), ty.(ty_gho_pers), ty.(ty_shr)).

  Definition type_ofe_mixin {𝔄} : OfeMixin (type 𝔄).
  Proof.
    apply (iso_ofe_mixin type_unpack);
    (rewrite /type_unpack; split; [by move=> [->->???]|]);
    move=> [[[[/=??]?]?]?]; constructor; try apply leibniz_equiv;
    try done; by eapply (discrete_iff _ _).
  Qed.
  Canonical Structure typeO 𝔄 : ofe := Ofe (type 𝔄) type_ofe_mixin.
End ofe.

Section ofe_lemmas.
  Context `{!typeG Σ}.

  Global Instance ty_lfts_ne {𝔄} n : Proper (dist n ==> (=)) (ty_lfts (𝔄:=𝔄)).
  Proof. move=> ?? Eqv. apply Eqv. Qed.
  Global Instance ty_lfts_proper {𝔄} : Proper ((≡) ==> (=)) (ty_lfts (𝔄:=𝔄)).
  Proof. move=> ?? Eqv. apply Eqv. Qed.
  Global Instance ty_E_ne {𝔄} n : Proper (dist n ==> (=)) (ty_E (𝔄:=𝔄)).
  Proof. move=> ?? Eqv. apply Eqv. Qed.
  Global Instance ty_E_proper {𝔄} : Proper ((≡) ==> (=)) (ty_E (𝔄:=𝔄)).
  Proof. move=> ?? Eqv. apply Eqv. Qed.
  Global Instance ty_outlives_E_ne {𝔄} n :
    Proper (dist n ==> (=) ==> (=)) (ty_outlives_E (𝔄:=𝔄)).
  Proof. rewrite /ty_outlives_E. by move=> ?? [-> _ _ _]. Qed.
  Global Instance ty_outlives_E_proper {𝔄} :
    Proper ((≡) ==> (=) ==> (=)) (ty_outlives_E (𝔄:=𝔄)).
  Proof. rewrite /ty_outlives_E. by move=> ?? [-> _ _ _]. Qed.

  Global Instance tyl_lfts_ne {𝔄l} n : Proper (dist n ==> (=)) (tyl_lfts (𝔄l:=𝔄l)).
  Proof.
    rewrite /tyl_lfts /dist=> tyl tyl' Eq. f_equal.
    induction Eq; [done|]. by rewrite/= H IHEq.
  Qed.
  Global Instance tyl_lfts_proper {𝔄l} : Proper ((≡) ==> (=)) (tyl_lfts (𝔄l:=𝔄l)).
  Proof.
    rewrite /tyl_lfts /equiv=> tyl tyl' Eq. f_equal.
    induction Eq; [done|]. by rewrite/= H IHEq.
  Qed.
  Global Instance tyl_lft_ne {𝔄l} n : Proper (dist n ==> (=)) (tyl_lft (𝔄l:=𝔄l)).
  Proof. rewrite /tyl_lft. by move=> ??->. Qed.
  Global Instance tyl_lft_proper {𝔄l} : Proper ((≡) ==> (=)) (tyl_lft (𝔄l:=𝔄l)).
  Proof. rewrite /tyl_lft. by move=> ??->. Qed.
  Global Instance tyl_E_ne {𝔄l} n : Proper (dist n ==> (=)) (tyl_E (𝔄l:=𝔄l)).
  Proof.
    rewrite /tyl_E /dist=> tyl tyl' Eq.
    induction Eq; [done|]. by rewrite/= H IHEq.
  Qed.
  Global Instance tyl_E_proper {𝔄l} : Proper ((≡) ==> (=)) (tyl_E (𝔄l:=𝔄l)).
  Proof.
    rewrite /tyl_E /equiv=> tyl tyl' Eq.
    induction Eq; [done|]. by rewrite/= H IHEq.
  Qed.
  Global Instance tyl_outlives_E_ne {𝔄l} n :
    Proper (dist n ==> (=) ==> (=)) (tyl_outlives_E (𝔄l:=𝔄l)).
  Proof.
    rewrite /tyl_outlives_E /dist=> tyl tyl' Eq ??->.
    induction Eq; [done|]. by rewrite/= H IHEq.
  Qed.
  Global Instance tyl_outlives_E_proper {𝔄l} :
    Proper ((≡) ==> (=) ==> (=)) (tyl_outlives_E (𝔄l:=𝔄l)).
  Proof.
    rewrite /tyl_outlives_E /equiv=> tyl tyl' Eq ??->.
    induction Eq; [done|]. by rewrite/= H IHEq.
  Qed.

  Global Instance ty_gho_own_ne {𝔄} n:
    Proper (dist n ==> (=) ==> (=) ==> (=) ==> (=) ==> dist n) (ty_gho_own (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->. apply Eqv. Qed.
  Global Instance ty_gho_pers_ne {𝔄} n:
    Proper (dist n ==> (=) ==> (=) ==> (=) ==> (=) ==> dist n) (ty_gho_pers (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->. apply Eqv. Qed.
  Global Instance ty_gho_own_proper {𝔄} :
    Proper ((≡) ==> (=) ==> (=) ==> (=) ==> (=) ==> (≡)) (ty_gho_own (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->. apply Eqv. Qed.
  Global Instance ty_gho_pers_proper {𝔄} :
    Proper ((≡) ==> (=) ==> (=) ==> (=) ==> (=) ==> (≡)) (ty_gho_pers (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->. apply Eqv. Qed.
  Global Instance ty_shr_ne {𝔄} n:
    Proper (dist n ==> (=) ==> (=) ==> (=) ==> (=) ==> (=) ==> dist n) (ty_shr (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->??->. apply Eqv. Qed.
  Global Instance ty_shr_proper {𝔄} :
    Proper ((≡) ==> (=) ==> (=) ==> (=) ==> (=) ==> (=) ==> (≡)) (ty_shr (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->??->. apply Eqv. Qed.
  
  (** Simple Type *)

  Section simple_type_ofe.
  Inductive simple_type_equiv' {𝔄} (st st': simple_type 𝔄) : Prop := SimpleTypeEquiv:
    st.(st_lfts) = st'.(st_lfts) → st.(st_E) = st'.(st_E) →
    (∀x d g tid, st.(st_gho) x d g tid ≡ st'.(st_gho) x d g tid) →
    simple_type_equiv' st st'.
  Global Instance simple_type_equiv {𝔄} : Equiv (simple_type 𝔄) := simple_type_equiv'.
  Inductive simple_type_dist' {𝔄} (n: nat) (st st': simple_type 𝔄) : Prop :=
    SimpleTypeDist:
    st.(st_lfts) = st'.(st_lfts) → st.(st_E) = st'.(st_E) →
    (∀x d g tid, st.(st_gho) x d g tid ≡{n}≡ st'.(st_gho) x d g tid) →
    simple_type_dist' n st st'.
  Global Instance simple_type_dist {𝔄} : Dist (simple_type 𝔄) := simple_type_dist'.

  Definition simple_type_ofe_mixin {𝔄} : OfeMixin (simple_type 𝔄).
  Proof.
    apply (iso_ofe_mixin ty_of_st); (split=> Eqv; split; try by apply Eqv);
    move=> > /=; f_equiv; first [apply default_shr_proper | apply default_shr_ne | f_equiv];
    apply Eqv.
  Qed.
  Canonical Structure simple_typeO 𝔄 : ofe := Ofe (simple_type 𝔄) simple_type_ofe_mixin.
  End simple_type_ofe.
  
  Global Instance st_gho_ne {𝔄} n:
    Proper (dist n ==> (=) ==> (=) ==> (=) ==> (=) ==> dist n) (st_gho (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->. apply Eqv. Qed.
  Global Instance st_gho_proper {𝔄} :
    Proper ((≡) ==> (=) ==> (=) ==> (=) ==> (=) ==> (≡)) (st_gho (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->??->??->. apply Eqv. Qed.

  Global Instance ty_of_st_ne {𝔄} : NonExpansive (@ty_of_st _ _ 𝔄).
  Proof.
    move=> ??? Eqv. split; try apply Eqv. move=> */=. f_equiv; [apply default_shr_ne|f_equiv]; apply Eqv.
  Qed.
  Global Instance ty_of_st_proper {𝔄} : Proper ((≡) ==> (≡)) (ty_of_st (𝔄:=𝔄)).
  Proof. apply (ne_proper _). Qed.

  (** Plain Type *)

  Section plain_type_ofe.
  Inductive plain_type_equiv' {𝔄} (pt pt': plain_type 𝔄) : Prop := PlainTypeEquiv:
    (∀x tid, pt.(pt_gho) x tid ≡ pt'.(pt_gho) x tid) →
    plain_type_equiv' pt pt'.
  Global Instance plain_type_equiv {𝔄} : Equiv (plain_type 𝔄) := plain_type_equiv'.
  Inductive plain_type_dist' {𝔄} (n: nat) (pt pt': plain_type 𝔄) : Prop := PlainTypeDist:
    (∀x tid, pt.(pt_gho) x tid ≡{n}≡ (pt'.(pt_gho) x tid)) →
    plain_type_dist' n pt pt'.
  Global Instance plain_type_dist {𝔄} : Dist (plain_type 𝔄) := plain_type_dist'.

  Definition plain_type_unpack {𝔄} (pt: plain_type 𝔄)
    : (~~𝔄 -d> thread_id -d> iPropO Σ) :=
    pt.(pt_gho).

  Definition plain_type_ofe_mixin {𝔄} : OfeMixin (plain_type 𝔄).
  Proof.
    apply (iso_ofe_mixin plain_type_unpack); rewrite /plain_type_unpack=> *;
    split=>//; by case.
  Qed.
  Canonical Structure plain_typeO 𝔄 : ofe := Ofe (plain_type 𝔄) plain_type_ofe_mixin.
  End plain_type_ofe.

  Global Instance pt_gho_ne n {𝔄} :
    Proper (dist n ==> (=) ==> (=) ==> dist n) (pt_gho (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->. apply Eqv. Qed.
  Global Instance pt_gho_proper {𝔄} :
    Proper ((≡) ==> (=) ==> (=) ==> (≡)) (pt_gho (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->. apply Eqv. Qed.
  

  Global Instance st_of_pt_ne {𝔄} : NonExpansive (@st_of_pt _ _ 𝔄).
  Proof.
    move=> ??? [Eqv]. split=>//= *.
  Qed.
  Global Instance st_of_pt_proper {𝔄} : Proper ((≡) ==> (≡)) (st_of_pt (𝔄:=𝔄)).
  Proof. apply (ne_proper _). Qed.

  (** Ghost Type *)

  Section ghost_type_ofe.
  Inductive ghost_type_equiv' {𝔄} (gt gt': ghost_type 𝔄) : Prop := GhostTypeEquiv:
    (∀vπ tid, gt.(gt_gho) vπ tid ≡ gt'.(gt_gho) vπ tid) →
    ghost_type_equiv' gt gt'.
  Global Instance ghost_type_equiv {𝔄} : Equiv (ghost_type 𝔄) := ghost_type_equiv'.
  Inductive ghost_type_dist' {𝔄} (n: nat) (gt gt': ghost_type 𝔄) : Prop :=
    GhostTypeDist:
    (∀vπ tid, gt.(gt_gho) vπ tid ≡{n}≡ gt'.(gt_gho) vπ tid) →
    ghost_type_dist' n gt gt'.
  Global Instance ghost_type_dist {𝔄} : Dist (ghost_type 𝔄) := ghost_type_dist'.

  Definition ghost_type_unpack {𝔄} (gt: ghost_type 𝔄)
    : (~~𝔄 -d> thread_id -d> iPropO Σ) :=
    gt.(gt_gho).

  Definition ghost_type_ofe_mixin {𝔄} : OfeMixin (ghost_type 𝔄).
  Proof.
    apply (iso_ofe_mixin ghost_type_unpack); rewrite /ghost_type_unpack=> *;
    split=>//; by case.
  Qed.
  Canonical Structure ghost_typeO 𝔄 : ofe := Ofe (ghost_type 𝔄) ghost_type_ofe_mixin.
  End ghost_type_ofe.
  
  Global Instance gt_gho_ne {𝔄} n:
    Proper (dist n ==> (=) ==> (=) ==> dist n) (gt_gho (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->. apply Eqv. Qed.
  Global Instance gt_gho_proper {𝔄} :
    Proper ((≡) ==> (=) ==> (=) ==> (≡)) (gt_gho (𝔄:=𝔄)).
  Proof. move=> ?? Eqv ??->??->. apply Eqv. Qed.

  Global Instance ty_of_gt_ne {𝔄} : NonExpansive (@ty_of_gt _ _ 𝔄).
  Proof.
    move => n x y [Eqv].
    constructor => //= *. by apply default_shr_ne.
  Qed.
  Global Instance ty_of_gt_proper {𝔄} : Proper ((≡) ==> (≡)) (ty_of_gt (𝔄:=𝔄)).
  Proof. apply (ne_proper _). Qed.

  (** For types with the default sharing predicate, the sharing predicates are as
      close as the ownership predicates. *)
  Lemma type_dist_default {𝔄} n (ty ty': type 𝔄) :
    ty_shr_is_default ty → ty_shr_is_default ty' →
    ty.(ty_lfts) = ty'.(ty_lfts) → ty.(ty_E) = ty'.(ty_E) →
    (∀x d g tid, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid) →
    (∀x d g tid, ty.(ty_gho_pers) x d g tid ≡{n}≡ ty'.(ty_gho_pers) x d g tid) →
    ty ≡{n}≡ ty'.
  Proof.
    move=> Def Def' ????. split=>// *. rewrite Def Def'. by apply default_shr_ne.
  Qed.
End ofe_lemmas.

Ltac solve_ne_type :=
  constructor;
  solve_proper_core ltac:(fun _ => (
    (eapply ty_lfts_ne || eapply ty_E_ne ||
     eapply ty_outlives_E_ne || eapply ty_gho_own_ne ||
     eapply ty_shr_ne); try reflexivity
  ) || (apply default_shr_ne; intros) || f_equiv).

(** * Nonexpansiveness/Contractiveness of Type Morphisms *)

Inductive TypeLftMorphism `{!typeG Σ} {𝔄 𝔅} (T: type 𝔄 → type 𝔅) : Prop :=
| type_lft_morphism_add α βs E :
    (∀ty, ⊢ ty_lft (T ty) ≡ₗ α ⊓ ty_lft ty) →
    (∀ty, elctx_interp (T ty).(ty_E) ⊣⊢
      elctx_interp E ∗ elctx_interp ty.(ty_E) ∗ [∗ list] β ∈ βs, β ⊑ ty_lft ty) →
    TypeLftMorphism T
| type_lft_morphism_const α E :
    (∀ty, ⊢ ty_lft (T ty) ≡ₗ α) →
    (∀ty, elctx_interp (T ty).(ty_E) ⊣⊢ elctx_interp E) →
    TypeLftMorphism T.
Existing Class TypeLftMorphism.

Section type_lft_morphism.
Context `{!typeG Σ}.

Lemma type_lft_morphism_id_like {𝔄 𝔅} (T: type 𝔄 → type 𝔅) :
  (∀ty, (T ty).(ty_lfts) = ty.(ty_lfts)) → (∀ty, (T ty).(ty_E) = ty.(ty_E)) →
  TypeLftMorphism T.
Proof.
  move=> EqLfts EqE. apply (type_lft_morphism_add _ static [] [])=> ?.
  + rewrite left_id EqLfts. apply lft_equiv_refl.
  + by rewrite/= left_id right_id EqE.
Qed.

Lemma type_lft_morphism_add_one {𝔄 𝔅} κ (T: type 𝔄 → type 𝔅) :
  (∀ty, (T ty).(ty_lfts) = κ :: ty.(ty_lfts)) →
  (∀ty, (T ty).(ty_E) = ty.(ty_E) ++ ty_outlives_E ty κ) →
  TypeLftMorphism T.
Proof.
  move=> EqLfts EqE. apply (type_lft_morphism_add _ κ [κ] [])=> ?.
  + rewrite EqLfts. apply lft_equiv_refl.
  + by rewrite EqE elctx_interp_app elctx_interp_ty_outlives_E /= left_id right_id.
Qed.

Global Instance type_lft_morphism_compose {𝔄 𝔅 ℭ}
    (T: type 𝔅 → type ℭ) (U: type 𝔄 → type 𝔅) :
  TypeLftMorphism T → TypeLftMorphism U → TypeLftMorphism (T ∘ U).
Proof.
  case=> [αT βst ET HTα HTE|αT ET HTα HTE]; case=> [αU βsU EU HUα HUE|αU EU HUα HUE].
  - apply (type_lft_morphism_add _ (αT ⊓ αU) (βst ++ βsU)
                                 (ET ++ EU ++ ((λ β, β ⊑ₑ αU) <$> βst)))=>ty.
    + iApply lft_equiv_trans. iApply HTα. rewrite -assoc.
      iApply lft_intersect_equiv_proper; [iApply lft_equiv_refl|iApply HUα].
    + rewrite HTE HUE !elctx_interp_app big_sepL_app -!assoc.
      setoid_rewrite (lft_incl_equiv_proper_r _ _ _ (HUα _)). iSplit.
      * iIntros "($ & $ & $ & $ & H)". rewrite big_sepL_fmap.
        iSplit; iApply (big_sepL_impl with "H"); iIntros "!> * _ #H";
        (iApply llftl_incl_trans; [done|]);
        [iApply llftl_intersect_incl_l|iApply llftl_intersect_incl_r].
      * iIntros "($ & $ & H1 & $ & H2 & $)".
        rewrite big_sepL_fmap. iCombine "H1 H2" as "H".
        rewrite -big_sepL_sep. iApply (big_sepL_impl with "H").
        iIntros "!> * _ #[??]". by iApply llftl_incl_glb.
  - apply (type_lft_morphism_const _ (αT ⊓ αU)
            (ET ++ EU ++ ((λ β, β ⊑ₑ αU) <$> βst)))=>ty.
    + iApply lft_equiv_trans. iApply HTα.
      iApply lft_intersect_equiv_proper; [iApply lft_equiv_refl|iApply HUα].
    + rewrite HTE HUE !elctx_interp_app big_sepL_fmap.
      do 5 f_equiv. by apply lft_incl_equiv_proper_r.
  - apply (type_lft_morphism_const _ αT ET)=>//=.
  - apply (type_lft_morphism_const _ αT ET)=>//=.
Qed.

Lemma type_lft_morphism_lft_equiv_proper {𝔄 𝔅} (T: type 𝔄 → type 𝔅)
  {HT: TypeLftMorphism T} ty ty' :
  ty_lft ty ≡ₗ ty_lft ty' -∗ ty_lft (T ty) ≡ₗ ty_lft (T ty').
Proof.
  iIntros "#?". case HT=> [α βs E Hα HE|α E Hα HE].
  - iApply lft_equiv_trans; [|iApply lft_equiv_sym; iApply Hα].
    iApply lft_equiv_trans; [iApply Hα|].
    iApply lft_intersect_equiv_proper; [iApply lft_equiv_refl|done].
  - iApply lft_equiv_trans; [|iApply lft_equiv_sym; iApply Hα].
    iApply lft_equiv_trans; [iApply Hα|]. iApply lft_equiv_refl.
Qed.

Lemma type_lft_morphism_elctx_interp_proper {𝔄 𝔅} (T: type 𝔄 → type 𝔅)
  {HT: TypeLftMorphism T} ty ty' :
  elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) → (⊢ ty_lft ty ≡ₗ ty_lft ty') →
  elctx_interp (T ty).(ty_E) ≡ elctx_interp (T ty').(ty_E).
Proof.
  move=> EqvE EqvLft. move: HT=> [|] > ? HE; [|by rewrite !HE].
  rewrite !HE EqvE. do 5 f_equiv. by apply lft_incl_equiv_proper_r.
Qed.
End type_lft_morphism.

(** The sharing predicate is treated as living "one step later" than the ownership
    predicates (as in RustBelt): the ownership predicates of [T ty] may depend on the
    sharing predicate of [ty] without a later (e.g. [&shr{κ} ty]), but then the sharing
    predicate of [T ty] may only depend on the ownership predicates of [ty] under one
    more later than on its sharing predicate. Concretely, a non-expansive [T] maps types
    that are n-close in their ownership predicates and (n+1)-close in their sharing
    predicates to such types, and a contractive [T] does so given types that are
    (n-1)-close in their ownership predicates and n-close in their sharing predicates. *)
Class TypeNonExpansive `{!typeG Σ} {𝔄 𝔅} (T: type 𝔄 → type 𝔅) : Prop := {
  #[global] type_ne_type_lft_morphism :: TypeLftMorphism T;
  type_ne_ty_gho_own n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, ty.(ty_gho_own) vπ d g tid ≡{n}≡ ty'.(ty_gho_own) vπ d g tid) →
    (∀vπ d g tid, ty.(ty_gho_pers) vπ d g tid ≡{n}≡ ty'.(ty_gho_pers) vπ d g tid) →
    (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{S n}≡ ty'.(ty_shr) κ vπ d g tid) →
    (∀vπ d g tid, (T ty).(ty_gho_own) vπ d g tid ≡{n}≡ (T ty').(ty_gho_own) vπ d g tid);
  type_ne_ty_gho_pers n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, ty.(ty_gho_own) vπ d g tid ≡{n}≡ ty'.(ty_gho_own) vπ d g tid) →
    (∀vπ d g tid, ty.(ty_gho_pers) vπ d g tid ≡{n}≡ ty'.(ty_gho_pers) vπ d g tid) →
    (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{S n}≡ ty'.(ty_shr) κ vπ d g tid) →
    (∀vπ d g tid, (T ty).(ty_gho_pers) vπ d g tid ≡{n}≡ (T ty').(ty_gho_pers) vπ d g tid);
  type_ne_ty_shr n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
    (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{n}≡ ty'.(ty_shr) κ vπ d g tid) →
    (∀κ vπ d g tid, (T ty).(ty_shr) κ vπ d g tid ≡{n}≡ (T ty').(ty_shr) κ vπ d g tid);
}.

Class TypeContractive `{!typeG Σ} {𝔄 𝔅} (T: type 𝔄 → type 𝔅) : Prop := {
  type_contractive_type_lft_morphism : TypeLftMorphism T;
  type_contractive_ty_gho_own n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
    (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{n}≡ ty'.(ty_shr) κ vπ d g tid) →
    (∀vπ d g tid, (T ty).(ty_gho_own) vπ d g tid ≡{n}≡ (T ty').(ty_gho_own) vπ d g tid);
  type_contractive_ty_gho_pers n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
    (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{n}≡ ty'.(ty_shr) κ vπ d g tid) →
    (∀vπ d g tid, (T ty).(ty_gho_pers) vπ d g tid ≡{n}≡ (T ty').(ty_gho_pers) vπ d g tid);
  (* The ownership predicates are only required to be (n-2)-close here. *)
  type_contractive_ty_shr n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, dist_later (pred n) (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
    (∀vπ d g tid, dist_later (pred n) (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
    (∀κ vπ d g tid, dist_later n (ty.(ty_shr) κ vπ d g tid) (ty'.(ty_shr) κ vπ d g tid)) →
    (∀κ vπ d g tid, (T ty).(ty_shr) κ vπ d g tid ≡{n}≡ (T ty').(ty_shr) κ vπ d g tid);
}.

Class ListTypeNonExpansive `{!typeG Σ} {𝔄 𝔅l} (T: type 𝔄 → typel 𝔅l) : Prop :=
  type_list_non_expansive: ∃Tl, T = (Tl +$.) ∧ TCHForall (λ _, TypeNonExpansive) Tl.

Class ListTypeContractive `{!typeG Σ} {𝔄 𝔅l} (T: type 𝔄 → typel 𝔅l) : Prop :=
  type_list_contractive: ∃Tl, T = (Tl +$.) ∧ TCHForall (λ _, TypeContractive) Tl.

Section type_contractive.
  Context `{!typeG Σ}.

  Lemma dist_later_pred {A: ofe} n (x y: A) : dist_later n x y → dist_later (pred n) x y.
  Proof. move=> [Eq]. split=> ??. apply Eq. lia. Qed.

  Global Instance type_contractive_type_ne {𝔄 𝔅} (T: type 𝔄 → type 𝔅) :
    TypeContractive T → TypeNonExpansive T.
  Proof.
    move=> HT. split; [by apply HT| | |].
    - move=> *. apply HT=>// *; by [apply dist_dist_later|apply dist_S].
    - move=> *. apply HT=>// *; by [apply dist_dist_later|apply dist_S].
    - move=> *. apply HT=>// *; by [apply dist_later_pred|apply dist_dist_later].
  Qed.

  (* The hypotheses on [ty] and [ty'], weakened to a smaller step-index. *)
  Local Ltac type_ne_hyps :=
    intros; repeat match goal with
    | H: ∀ _ _ _ _, dist_later _ _ _ |- dist_later _ _ _ =>
        split=> ??; eapply dist_later_lt; [apply H|lia]
    | H: ∀ _ _ _ _ _, dist_later _ _ _ |- dist_later _ _ _ =>
        split=> ??; eapply dist_later_lt; [apply H|lia]
    | H: ∀ _ _ _ _, dist_later _ _ _ |- dist _ _ _ =>
        eapply dist_later_lt; [apply H|lia]
    | H: ∀ _ _ _ _ _, dist_later _ _ _ |- dist _ _ _ =>
        eapply dist_later_lt; [apply H|lia]
    | H: ∀ _ _ _ _, dist _ _ _ |- dist_later _ _ _ =>
        split=> ??; eapply dist_le; [apply H|lia]
    | H: ∀ _ _ _ _, dist _ _ _ |- dist _ _ _ => eapply dist_le; [apply H|lia]
    | H: ∀ _ _ _ _ _, dist _ _ _ |- dist_later _ _ _ =>
        split=> ??; eapply dist_le; [apply H|lia]
    | H: ∀ _ _ _ _ _, dist _ _ _ |- dist _ _ _ => eapply dist_le; [apply H|lia]
    end.

  (* Applies the clause [clause] of the class instance [HT'] for the inner type morphism,
     at a step-index to be determined, and discharges its hypotheses. *)
  Local Ltac type_ne_inner HT' :=
    intros; first
      [ apply HT'; first [done|type_ne_hyps]
      | split=> ??; apply HT'; first [done|type_ne_hyps] ].

  Local Ltac type_ne_outer HT HT' :=
    move=> n ty ty' *; apply HT;
    [ by iApply type_lft_morphism_lft_equiv_proper
    | apply type_lft_morphism_elctx_interp_proper=>//; apply _
    | type_ne_inner HT' .. ].

  Global Instance type_ne_ne_compose {𝔄 𝔅 ℭ} (T: type 𝔅 → type ℭ) (T': type 𝔄 → type 𝔅) :
    TypeNonExpansive T → TypeNonExpansive T' → TypeNonExpansive (T ∘ T').
  Proof.
    move=> HT HT'. split; [by apply _| | |].
    - type_ne_outer HT HT'.
    - type_ne_outer HT HT'.
    - type_ne_outer HT HT'.
  Qed.

  Global Instance type_contractive_compose_right {𝔄 𝔅 ℭ} (T: type 𝔅 → type ℭ) (T': type 𝔄 → type 𝔅) :
    TypeContractive T → TypeNonExpansive T' → TypeContractive (T ∘ T').
  Proof.
    move=> HT HT'. split; [by apply _| | |].
    - type_ne_outer HT HT'.
    - type_ne_outer HT HT'.
    - type_ne_outer HT HT'.
  Qed.

  Global Instance type_contractive_compose_left {𝔄 𝔅 ℭ}
         (T: type 𝔅 → type ℭ) (T': type 𝔄 → type 𝔅) :
    TypeNonExpansive T → TypeContractive T' → TypeContractive (T ∘ T').
  Proof.
    move=> HT HT'. split; [by apply _| | |].
    - type_ne_outer HT HT'.
    - type_ne_outer HT HT'.
    - type_ne_outer HT HT'.
  Qed.

  Global Instance const_type_contractive {𝔄 𝔅} (ty: type 𝔄) :
    TypeContractive (λ _: type 𝔅, ty).
  Proof. split; move=>// *. eright=> _; by [iApply lft_equiv_refl|]. Qed.

  Global Instance id_type_ne {𝔄} : TypeNonExpansive (id: type 𝔄 → type 𝔄).
  Proof. split=>//. by apply type_lft_morphism_id_like. Qed.

  Global Instance type_list_non_expansive_nil {𝔄} :
    ListTypeNonExpansive (λ _: type 𝔄, +[]).
  Proof. exists +[]. split; by [|constructor]. Qed.
  Global Instance type_list_contractive_nil {𝔄} :
    ListTypeContractive (λ _: type 𝔄, +[]).
  Proof. exists +[]. split; by [|constructor]. Qed.
  Global Instance type_list_non_expansive_cons {𝔄 𝔅 𝔅l}
         (T: type 𝔄 → type 𝔅) (T': type 𝔄 → typel 𝔅l) :
    TypeNonExpansive T → ListTypeNonExpansive T' →
    ListTypeNonExpansive (λ ty, T ty +:: T' ty).
  Proof. move=> ? [Tl[->?]]. exists (T +:: Tl). split; by [|constructor]. Qed.
  Global Instance type_list_contractive_cons {𝔄 𝔅 𝔅l}
         (T: type 𝔄 → type 𝔅) (T': type 𝔄 → typel 𝔅l) :
    TypeContractive T → ListTypeContractive T' →
    ListTypeContractive (λ ty, T ty +:: T' ty).
  Proof. move=> ? [Tl[->?]]. exists (T +:: Tl). split; by [|constructor]. Qed.
  (** For type morphisms producing types with the default sharing predicate, the
      clauses about the sharing predicate follow from the others. *)
  Lemma type_ne_default {𝔄 𝔅} (T: type 𝔄 → type 𝔅) :
    (∀ty, ty_shr_is_default (T ty)) →
    TypeLftMorphism T →
    (∀ n ty ty',
      (⊢ ty_lft ty ≡ₗ ty_lft ty') →
      elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
      (∀vπ d g tid, ty.(ty_gho_own) vπ d g tid ≡{n}≡ ty'.(ty_gho_own) vπ d g tid) →
      (∀vπ d g tid, ty.(ty_gho_pers) vπ d g tid ≡{n}≡ ty'.(ty_gho_pers) vπ d g tid) →
      (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{S n}≡ ty'.(ty_shr) κ vπ d g tid) →
      (∀vπ d g tid, (T ty).(ty_gho_own) vπ d g tid ≡{n}≡ (T ty').(ty_gho_own) vπ d g tid)) →
    (∀ n ty ty',
      (⊢ ty_lft ty ≡ₗ ty_lft ty') →
      elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
      (∀vπ d g tid, ty.(ty_gho_own) vπ d g tid ≡{n}≡ ty'.(ty_gho_own) vπ d g tid) →
      (∀vπ d g tid, ty.(ty_gho_pers) vπ d g tid ≡{n}≡ ty'.(ty_gho_pers) vπ d g tid) →
      (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{S n}≡ ty'.(ty_shr) κ vπ d g tid) →
      (∀vπ d g tid, (T ty).(ty_gho_pers) vπ d g tid ≡{n}≡ (T ty').(ty_gho_pers) vπ d g tid)) →
    TypeNonExpansive T.
  Proof.
    move=> Def ? Own ?. split=>//. move=> n ty ty' ?????? *. rewrite !Def.
    apply default_shr_contractive=> *. split=> ??. apply Own; first [done|type_ne_hyps].
  Qed.

  Lemma type_contractive_default {𝔄 𝔅} (T: type 𝔄 → type 𝔅) :
    (∀ty, ty_shr_is_default (T ty)) →
    TypeLftMorphism T →
    (∀ n ty ty',
      (⊢ ty_lft ty ≡ₗ ty_lft ty') →
      elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
      (∀vπ d g tid, dist_later n (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
      (∀vπ d g tid, dist_later n (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
      (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{n}≡ ty'.(ty_shr) κ vπ d g tid) →
      (∀vπ d g tid, (T ty).(ty_gho_own) vπ d g tid ≡{n}≡ (T ty').(ty_gho_own) vπ d g tid)) →
    (∀ n ty ty',
      (⊢ ty_lft ty ≡ₗ ty_lft ty') →
      elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
      (∀vπ d g tid, dist_later n (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
      (∀vπ d g tid, dist_later n (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
      (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{n}≡ ty'.(ty_shr) κ vπ d g tid) →
      (∀vπ d g tid, (T ty).(ty_gho_pers) vπ d g tid ≡{n}≡ (T ty').(ty_gho_pers) vπ d g tid)) →
    TypeContractive T.
  Proof.
    move=> Def ? Own ?. split=>//. move=> n ty ty' ?????? *. rewrite !Def.
    apply default_shr_contractive=> *. split=> ??. apply Own; first [done|type_ne_hyps].
  Qed.
End type_contractive.

(** * Traits *)

Fixpoint shr_locsE (l: thin_ptr) (n: nat) : coPset :=
  match n with O => ∅ | S n => ↑shrN.@l ∪ shr_locsE (l +ₗ 1) n end.

Class Copy `{!typeG Σ} {𝔄} (ty: type 𝔄) := {
  (* A value of a [Copy] type has no cells ([NoCell]): its bytes are plain, so it can be
     read and copied by a typed [Load] or a [MemCopy]. *)
  copy_nocell : NoCell 𝔄;
  copy_persistent x d g tid : Persistent (ty.(ty_gho_own) x d g tid);
  (* Copying out of a shared reference: the sharing predicate gives (persistent)
     access to the ownership predicate while κ is alive. *)
  copy_shr κ x d g tid :
    ty.(ty_shr) κ x d g tid ⊢ (@[κ] &&{↑NllftG; g+1}&&> ty.(ty_gho_own) x d g tid);
}.
Global Existing Instance copy_persistent.
Global Arguments copy_nocell {_ _ _} _ {_}.
Global Instance: Params (@Copy) 3 := {}.

Notation ListCopy := (TCHForall (λ 𝔄, @Copy _ _ 𝔄)).

Lemma list_copy_nocell `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) : ListCopy tyl → NoCellL 𝔄l.
Proof. induction 1; [done|]. apply cons_nocell; [exact (copy_nocell _)|done]. Qed.

(** [NoCell] (and [NoCellL]) from a [Copy] (or [ListCopy]) hypothesis. *)
Global Hint Extern 10 (NoCell ?A) =>
  match goal with H : @Copy _ _ A ?ty |- _ => exact (@copy_nocell _ _ A ty H) end
  : typeclass_instances.
Global Hint Extern 10 (NoCellL ?Al) =>
  match goal with H : @TCHForall _ _ _ Al ?tyl |- _ => exact (list_copy_nocell tyl H) end
  : typeclass_instances.

(** [Send]: the ownership predicate does not depend on the thread, as in RustBelt. *)
Class Send `{!typeG Σ} {𝔄} (ty: type 𝔄) :=
  send_change_tid tid tid' x d g :
    ty.(ty_gho_own) x d g tid ⊣⊢ ty.(ty_gho_own) x d g tid'.
Global Instance: Params (@Send) 3 := {}.

Notation ListSend := (TCHForall (λ 𝔄, @Send _ _ 𝔄)).

Class Sync `{!typeG Σ} {𝔄} (ty: type 𝔄) :=
  sync_change_tid tid tid' x d g :
    (ty.(ty_gho_own) x d g tid ⊣⊢ ty.(ty_gho_own) x d g tid') ∧
    (ty.(ty_gho_pers) x d g tid ⊣⊢ ty.(ty_gho_pers) x d g tid') ∧
    (∀κ, ty.(ty_shr) κ x d g tid ⊣⊢ ty.(ty_shr) κ x d g tid').
Global Instance: Params (@Sync) 3 := {}.

Notation ListSync := (TCHForall (λ 𝔄, @Sync _ _ 𝔄)).

Section traits.
  Context `{!typeG Σ}.

  (** Lemmas on Copy *)

  Global Instance copy_equiv {𝔄} : Proper ((≡) ==> impl) (Copy (𝔄:=𝔄)).
  Proof.
    move=> ty ty' [? ? EqOwn EqPers EqShr] Hcopy. split=> >.
    - exact (copy_nocell ty).
    - rewrite -EqOwn. apply _.
    - rewrite -EqShr. setoid_rewrite <-EqOwn. apply copy_shr.
  Qed.

  Lemma copy_shr_default {𝔄} (ty: type 𝔄) κ x d g tid :
    ty_shr_is_default ty →
    ty.(ty_shr) κ x d g tid ⊢ (@[κ] &&{↑NllftG; g+1}&&> ty.(ty_gho_own) x d g tid).
  Proof. move=> ?. by iApply ty_shr_default_to_guard. Qed.

  (** The sharing predicate of a simple type guards its ownership. *)
  Lemma copy_shr_st {𝔄} (st: simple_type 𝔄) κ x d g tid :
    (ty_of_st st).(ty_shr) κ x d g tid ⊢
      (@[κ] &&{↑NllftG; g+1}&&> (ty_of_st st).(ty_gho_own) x d g tid).
  Proof.
    iIntros "[S _]". rewrite default_shr_guard; [iExact "S"|].
    move=> > ??. iIntros "#A". iSplit; [by iApply st_gho_depth_mono|]. by iIntros "_".
  Qed.

  Global Program Instance simple_type_copy {𝔄} `{!NoCell 𝔄} (st: simple_type 𝔄) : Copy st.
  Next Obligation. intros. by apply copy_shr_st. Qed.

  (** Lemmas on Send and Sync *)

  Global Instance send_equiv {𝔄} : Proper ((≡) ==> impl) (Send (𝔄:=𝔄)).
  Proof. move=> ?? [_ _ Eqv _ _] Hyp ?????. rewrite -!Eqv. apply Hyp. Qed.

  Global Instance sync_equiv {𝔄} : Proper ((≡) ==> impl) (Sync (𝔄:=𝔄)).
  Proof. move=> ?? [_ _ Eqv Eqv2 Eqv4] Hyp. rewrite /Sync=> *. split; [|split].
    + rewrite -!Eqv. apply Hyp.
    + rewrite -!Eqv2. apply Hyp.
    + move=> ?. rewrite -!Eqv4. apply Hyp.
  Qed.

  (** For a type with the default sharing predicate, Sync follows from the
      tid-independence of the other components. *)
  Lemma sync_default {𝔄} (ty: type 𝔄) :
    ty_shr_is_default ty →
    (∀ tid tid' x d g,
      (ty.(ty_gho_own) x d g tid ⊣⊢ ty.(ty_gho_own) x d g tid') ∧
      (ty.(ty_gho_pers) x d g tid ⊣⊢ ty.(ty_gho_pers) x d g tid')) →
    Sync ty.
  Proof.
    move=> Def Hyp tid tid' x d g. destruct (Hyp tid tid' x d g) as (?&?).
    do 2 (split; [done|]). move=> ?. rewrite !Def. apply default_shr_change_tid.
    move=> *. apply Hyp.
  Qed.

  (** For a simple type, Sync follows from the tid-independence of its ownership. *)
  Lemma sync_st {𝔄} (st: simple_type 𝔄) :
    (∀ tid tid' x d g, st.(st_gho) x d g tid ⊣⊢ st.(st_gho) x d g tid') → Sync st.
  Proof.
    move=> Hyp tid tid' x d g. do 2 (split; [apply Hyp|]). move=> ? /=.
    rewrite default_shr_change_tid; [|move=> *; apply Hyp]. by rewrite (Hyp tid tid').
  Qed.

  (** A [Sync] type is [Send]: [Sync] includes the thread-independence of [ty_gho_own]
      (in RustBelt, [Sync] says nothing about the ownership of the type). *)
  Lemma sync_send {𝔄} (ty: type 𝔄) : Sync ty → Send ty.
  Proof. move=> Hsync ?????. apply Hsync. Qed.

  (* VerusBelt: this doesn't work anymore; Sync is proved on a per-type basis
  Global Instance simple_type_sync {𝔄} (st: simple_type 𝔄) : Send st → Sync st.
  Proof. move=> Eq >/=. by setoid_rewrite Eq at 1. Qed.
  *)
    
End traits.

(** * resolve *)

Definition resolve `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (ty: type 𝔄) (Φ: ~~ 𝔄 → proph_asn → Prop) : Prop :=
  ∀G F x d g tid, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗ (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    ty.(ty_gho_own) x d g tid ={F}=∗ |={F}▷=>^(d*(g+1)) |={F}=> ⟨π, Φ x π⟩ ∗ G.
Global Instance: Params (@resolve) 3 := {}.

Definition resolvel `{!typeG Σ} {𝔄l} (E: elctx) (L: llctx) (tyl: typel 𝔄l)
                 (Φl: plist (λ 𝔄, ~~ 𝔄 → proph_asn → Prop) 𝔄l) : Prop :=
  HForall_1 (λ _, resolve E L) tyl Φl.

Definition resolve' `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (ty: type 𝔄)
                 (Φ: ~~ 𝔄 → proph_asn → Prop → Prop) :=
  resolve E L ty (λ a π, ∀φ, Φ a π φ → φ).

(** Resolution that keeps the resolved ownership [ty_gho_res] (see the place type [OfRes]
    of [typing/ltype.v]): as [resolve], and in addition the resolved ownership of the
    value is left. *)
Definition resolve_keep `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (ty: type 𝔄)
    (Φ: ~~ 𝔄 → proph_asn → Prop) : Prop :=
  ∀G F x d g tid, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗ (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    ty.(ty_gho_own) x d g tid ={F}=∗ |={F}▷=>^(d*(g+1)) |={F}=>
      ⟨π, Φ x π⟩ ∗ G ∗ ty.(ty_gho_res) x d g tid.
Global Instance: Params (@resolve_keep) 3 := {}.

(** The types whose resolved ownership is their ownership (no unique borrow is reachable
    from their values). *)
Class ResOwn `{!typeG Σ} {𝔄} (ty: type 𝔄) :=
  res_own x d g tid : ty.(ty_gho_res) x d g tid ⊣⊢ ty.(ty_gho_own) x d g tid.
Global Instance: Params (@ResOwn) 3 := {}.

(** The types whose ownership holds of every value at any depths (they own no ghost state and
    no resources, e.g. integers, booleans, raw pointers and structs of those). *)
Class GhostTrivial `{!typeG Σ} {𝔄} (ty: type 𝔄) : Prop :=
  ghost_trivial x d g tid : ⊢ ty.(ty_gho_own) x d g tid.
Global Instance: Params (@GhostTrivial) 3 := {}.

Section resolve.
  Context `{!typeG Σ}.

  Global Instance simple_type_res_own {𝔄} (st: simple_type 𝔄) : ResOwn st.
  Proof. done. Qed.
  Global Instance ghost_type_res_own {𝔄} (gt: ghost_type 𝔄) : ResOwn gt.
  Proof. done. Qed.

  Lemma resolve_keep_resolve {𝔄} (ty: type 𝔄) E L Φ :
    resolve_keep E L ty Φ → resolve E L ty Φ.
  Proof.
    move=> Rslv > ?. iIntros "LFT LCNT PROPH UNIQ TIME E L G ty".
    iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E L G ty") as "Upd"; [done..|].
    iApply (step_fupdN_wand with "Upd"). iIntros "!> >($ & $ & _)". done.
  Qed.

  Lemma resolve_keep_impl {𝔄} (ty: type 𝔄) E L (Φ Φ': ~~𝔄 → proph_asn → Prop) :
    resolve_keep E L ty Φ → (∀a π, Φ a π → Φ' a π) → resolve_keep E L ty Φ'.
  Proof.
    move=> Rslv Imp > ?. iIntros "LFT LCNT PROPH UNIQ TIME E L G ty".
    iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E L G ty") as "Upd"; [done..|].
    iApply (step_fupdN_wand with "Upd"). iIntros "!> >(Obs & $ & $) !>".
    iApply proph_obs_impl; [|done]=>/= ?. apply Imp.
  Qed.

  (** Every type is resolved, learning nothing, by forgetting the part of its ownership
      that is not resolved ([ty_gho_res_of_own]; no lifetime needs to be alive). *)
  Lemma resolve_keep_just {𝔄} (ty: type 𝔄) E L :
    resolve_keep E L ty (const (const True)).
  Proof.
    move=> > ?. iIntros "_ _ _ _ _ _ _ $ ty !>". iApply step_fupdN_full_intro.
    iDestruct (ty_gho_res_of_own with "ty") as "$". by iApply proph_obs_true.
  Qed.
End resolve.

Section resolve.
  Context `{!typeG Σ}.

  Lemma resolve_just {𝔄} (ty: type 𝔄) E L : resolve E L ty (const (const True)).
  Proof.
    move=> > ?. iIntros "_ _ _ _ _ _ _ $ _!>". iApply step_fupdN_full_intro.
    by iApply proph_obs_true.
  Qed.

  Lemma resolve_impl {𝔄} (ty: type 𝔄) E L (Φ Φ': ~~𝔄 → proph_asn → Prop) :
    resolve E L ty Φ → (∀a π, Φ a π → Φ' a π) → resolve E L ty Φ'.
  Proof.
    move=> Rslv Imp > ?. iIntros "LFT LCNT PROPH UNIQ TIME E #L G ty".
    iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E L G ty") as "ToObs"; [done|].
    iApply (step_fupdN_wand with "ToObs"). iIntros "!> >[? $] !>".
    iApply proph_obs_impl; [|done]=>/= ?. apply Imp.
  Qed.

  Lemma resolvel_nil E L : resolvel E L +[] -[].
  Proof. constructor. Qed.
  Lemma resolvel_cons {𝔄 𝔄l} E L (ty: type 𝔄) (tyl: typel 𝔄l) Φ Φl :
    resolve E L ty Φ → resolvel E L tyl Φl → resolvel E L (ty +:: tyl) (Φ -:: Φl).
  Proof. by constructor. Qed.

  Lemma resolve'_post {𝔄} (ty: type 𝔄) E L Φ :
    resolve E L ty Φ → resolve' E L ty (λ a π φ, Φ a π → φ).
  Proof. move=> ?. eapply resolve_impl; [done|]=>/= ???? Imp. by apply Imp. Qed.

  Lemma resolve'_just {𝔄} (ty: type 𝔄) E L Φ :
    resolve E L ty (const Φ) → resolve' E L ty (const (const id)).
  Proof. move=> _. by eapply resolve_impl; [apply resolve_just|]=>/=. Qed.

  (** A [Copy] type is resolved from a copy of its (persistent) ownership. *)
  Lemma resolve_keep_copy {𝔄} (ty: type 𝔄) `{!Copy ty, !ResOwn ty} E L Φ :
    resolve E L ty Φ → resolve_keep E L ty Φ.
  Proof.
    move=> Rslv > ?. iIntros "LFT LCNT PROPH UNIQ TIME E L G #ty".
    iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E L G ty") as "Upd"; [done..|].
    iApply (step_fupdN_wand with "Upd"). iIntros "!> >[$ $] !>". by rewrite res_own.
  Qed.
End resolve.

(** * Subtyping *)

Set Printing Implicit.
Definition type_incl `{!typeG Σ} {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅)
  : iProp Σ :=
  ⌜syn_bincl f⌝ ∗ (ty_lft ty' ⊑ ty_lft ty) ∗
  (□ ∀x d g tid, ty.(ty_gho_own) x d g tid -∗ ty'.(ty_gho_own) (f ~~$ₛ x) d g tid
                    ∗ (ty'.(ty_gho_own) (f ~~$ₛ x) d g tid -∗ ty.(ty_gho_own) x d g tid)) ∗
  (□ ∀x d g tid, ty.(ty_gho_pers) x d g tid -∗ ty'.(ty_gho_pers) (f ~~$ₛ x) d g tid) ∗
  (□ ∀κ x d g tid, ty.(ty_shr) κ x d g tid -∗ ty'.(ty_shr) κ (f ~~$ₛ x) d g tid).
Global Instance: Params (@type_incl) 4 := {}.

Definition subtype `{!typeG Σ} {𝔄 𝔅} E L (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅)
  : Prop := llctx_interp L -∗ □ (elctx_interp E -∗ type_incl ty ty' f).
Global Instance: Params (@subtype) 6 := {}.

Definition eqtype `{!typeG Σ} {𝔄 𝔅} E L (ty: type 𝔄) (ty': type 𝔅)
  (f: 𝔄 →ₛ 𝔅) (g: 𝔅 →ₛ 𝔄) : Prop := subtype E L ty ty' f ∧ subtype E L ty' ty g.
Global Instance: Params (@eqtype) 6 := {}.

Definition subtype_id `{!typeG Σ} {𝔄} E L (ty ty': type 𝔄) : Prop
  := subtype E L ty ty' idₛ.
Definition eqtype_id `{!typeG Σ} {𝔄} E L (ty ty': type 𝔄) : Prop
  := eqtype E L ty ty' idₛ idₛ.

Definition subtypel `{!typeG Σ} {𝔄l 𝔅l} E L (tyl: typel 𝔄l) (tyl': typel 𝔅l)
  (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) : Prop :=
  HForall2_1 (λ _ _ ty ty' f, subtype E L ty ty' f) tyl tyl' fl.
Definition eqtypel `{!typeG Σ} {𝔄l 𝔅l} E L (tyl: typel 𝔄l) (tyl': typel 𝔅l)
  (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) (gl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔅l 𝔄l) : Prop :=
  HForall2_2flip (λ _ _ ty ty' f g, eqtype E L ty ty' f g) tyl tyl' fl gl.

Section subtyping.
  Context `{!typeG Σ}.

  (** Subtyping *)

  Lemma eqtype_unfold {𝔄 𝔅} E L f g `{!Isoₛ f g} (ty : type 𝔄) (ty' : type 𝔅) :
    (llctx_interp L -∗ □ (elctx_interp E -∗
      ty_lft ty ≡ₗ ty_lft ty' ∗
      (□ ∀x d g tid, ty.(ty_gho_own) x d g tid ↔ ty'.(ty_gho_own) (f ~~$ₛ x) d g tid) ∗
      (□ ∀x d g tid, ty.(ty_gho_pers) x d g tid ↔ ty'.(ty_gho_pers) (f ~~$ₛ x) d g tid) ∗
      (□ ∀κ x d g tid, ty.(ty_shr) κ x d g tid ↔ ty'.(ty_shr) κ (f ~~$ₛ x) d g tid)))
    ↔ eqtype E L ty ty' f g.
  Proof.
    split.
    - move=> Eqt. split; iIntros "L".
      + iDestruct (Eqt with "L") as "#Eqt". iIntros "!> #E".
        iDestruct ("Eqt" with "E") as "([#EqLft1 #EqLft2] & EqOwn & EqOwnPers & EqShr)".
        iSplit; [iPureIntro; apply syn_iso_bincl|]. iSplit; [done|]. iSplit.
        * iIntros "!>". iIntros. iSplitL.
          { iApply "EqOwn". iFrame. }
          { iIntros. iApply "EqOwn". iFrame. }
        * iSplitL.
          { iModIntro. iIntros. iApply "EqOwnPers". iFrame "#". }
          { iModIntro. iIntros. iApply "EqShr". iFrame "#". }
      + iDestruct (Eqt with "L") as "#Eqt". iIntros "!> #E".
        iDestruct ("Eqt" with "E") as "([#EqLft1 #EqLft2] & EqOwn & EqOwnPers & EqShr)".
        iSplit; [iPureIntro; by eapply syn_bincl_iso|]. iSplit; [done|]. iSplit; [|iSplit].
        * iIntros "!>". iIntros. iSplitL. { iApply "EqOwn". iFrame.
            destruct Isoₛ0. rewrite semi_iso'. done. }
          { iIntros "x". iDestruct ("EqOwn" with "x") as "x".
            destruct Isoₛ0. rewrite semi_iso'. done. }
        * iIntros "!>". iIntros.
            { iIntros. iApply "EqOwnPers". destruct Isoₛ0. rewrite semi_iso'. done. }
        * iIntros "!>". iIntros.
            { iIntros. iApply "EqShr". destruct Isoₛ0. rewrite semi_iso'. done. }
    - iIntros ([Sub Sub']) "L". iDestruct (Sub with "L") as "#Sub".
      iDestruct (Sub' with "L") as "#Sub'". iIntros "!> #E".
      iDestruct ("Sub" with "E") as "[_ [B[InOwn [InPers InShr]]]]".
      iDestruct ("Sub'" with "E") as "[_ [F[InOwn' [InPers' InShr']]]]".
      iFrame "B". iFrame "F".
      iSplit; [|iSplit].
      + iIntros "!>*". iSplit.
        { iIntros "x". iDestruct ("InOwn" with "x") as "[y y']". iFrame "y". }
        { iIntros "x". iDestruct ("InOwn'" with "x") as "[y y']".
          destruct Isoₛ0. rewrite semi_iso'. iFrame "y". }
      + iIntros "!>*". iSplit.
        { iIntros "X". iApply "InPers". iFrame "X". }
        { iIntros "X". iDestruct ("InPers'" with "X") as "X".
            destruct Isoₛ0. rewrite semi_iso'. iFrame "X". }
      + iIntros "!>*". iSplit.
        { iIntros "X". iApply "InShr". iFrame "X". }
        { iIntros "X". iDestruct ("InShr'" with "X") as "X".
            destruct Isoₛ0. rewrite semi_iso'. iFrame "X". }
  Qed.

  (** A variant of [eqtype_unfold] for types whose sharing predicate is (equivalent to)
      the default one: the equivalence of the sharing predicates is derived. *)
  Lemma eqtype_unfold_default {𝔄 𝔅} E L f g `{!Isoₛ f g} (ty : type 𝔄) (ty' : type 𝔅) :
    (∀κ x d g tid, ty.(ty_shr) κ x d g tid ⊣⊢ default_shr ty.(ty_gho_own) κ x d g tid) →
    (∀κ x d g tid, ty'.(ty_shr) κ x d g tid ⊣⊢ default_shr ty'.(ty_gho_own) κ x d g tid) →
    (llctx_interp L -∗ □ (elctx_interp E -∗
      ty_lft ty ≡ₗ ty_lft ty' ∗
      (□ ∀x d g tid, ty.(ty_gho_own) x d g tid ↔ ty'.(ty_gho_own) (f ~~$ₛ x) d g tid) ∗
      (□ ∀x d g tid, ty.(ty_gho_pers) x d g tid ↔ ty'.(ty_gho_pers) (f ~~$ₛ x) d g tid))) →
    eqtype E L ty ty' f g.
  Proof.
    move=> Def Def' Eqt. apply (eqtype_unfold E L f g). iIntros "L".
    iDestruct (Eqt with "L") as "#Eqt". iIntros "!> #E".
    iDestruct ("Eqt" with "E") as "($ & #EqOwn & $)". iFrame "EqOwn".
    iIntros "!>" (κ x d g' tid). rewrite Def Def' /default_shr. iSplit.
    - iIntros "Shr". iDestruct "Shr" as (d0 g0) "[% Guard]". iExists d0, g0.
      iSplit; [done|]. iApply (guards_transitive_left with "Guard"). leaf_by_sep.
      iIntros "Own". iDestruct ("EqOwn" with "Own") as "$". iIntros "Own".
      by iApply "EqOwn".
    - iIntros "Shr". iDestruct "Shr" as (d0 g0) "[% Guard]". iExists d0, g0.
      iSplit; [done|]. iApply (guards_transitive_left with "Guard"). leaf_by_sep.
      iIntros "Own". iDestruct ("EqOwn" with "Own") as "$". iIntros "Own".
      by iApply "EqOwn".
  Qed.

  Lemma eqtype_id_unfold {𝔄} E L (ty ty': type 𝔄) :
    (llctx_interp L -∗ □ (elctx_interp E -∗
      ty_lft ty ≡ₗ ty_lft ty' ∗
      (□ ∀vπ d g tid, ty.(ty_gho_own) vπ d g tid ↔ ty'.(ty_gho_own) vπ d g tid) ∗
      (□ ∀vπ d g tid, ty.(ty_gho_pers) vπ d g tid ↔ ty'.(ty_gho_pers) vπ d g tid) ∗
      (□ ∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ↔ ty'.(ty_shr) κ vπ d g tid))) ↔
    eqtype E L ty ty' idₛ idₛ.
  Proof. split.
    + intros X. apply (eqtype_unfold E L idₛ idₛ).
        - iIntros "L". iDestruct (X with "L") as "#Q".
          iModIntro. iIntros "E". iDestruct ("Q" with "E") as "[C [D [E F]]]".
          iFrame.
    + intros X. rewrite <- (eqtype_unfold E L idₛ idₛ) in X. apply X.
  Qed.

  Global Instance type_incl_ne {𝔄 𝔅} n :
    Proper (dist n ==> dist n ==> (=) ==> dist n) (type_incl (𝔄:=𝔄) (𝔅:=𝔅)).
  Proof.
    rewrite /type_incl.
    move=> ??[->_ EqvOwn EqvOwnPers EqvShr]??[->_ EqvOwn' EqvOwnPers' EqvShr']??->.
    repeat (first [apply EqvOwn|apply EqvOwn'|apply EqvOwnPers|apply EqvOwnPers'|
      apply EqvShr|apply EqvShr'|f_equiv]).
  Qed.

  Global Instance type_incl_persistent {𝔄 𝔅} (ty : type 𝔄) (ty' : type 𝔅) f :
    Persistent (type_incl ty ty' f) := _.

  (** For types with the default sharing predicate, the inclusion of the sharing
      predicates follows from that of the ownership predicates. *)
  Lemma type_incl_default {𝔄 𝔅} (ty : type 𝔄) (ty' : type 𝔅) f :
    ty_shr_is_default ty → ty_shr_is_default ty' → syn_bincl f →
    ((ty_lft ty' ⊑ ty_lft ty) ∗
      (□ ∀x d g tid, ty.(ty_gho_own) x d g tid -∗ ty'.(ty_gho_own) (f ~~$ₛ x) d g tid
                    ∗ (ty'.(ty_gho_own) (f ~~$ₛ x) d g tid -∗ ty.(ty_gho_own) x d g tid)) ∗
      (□ ∀x d g tid, ty.(ty_gho_pers) x d g tid -∗ ty'.(ty_gho_pers) (f ~~$ₛ x) d g tid)) -∗
    type_incl ty ty' f.
  Proof.
    iIntros (Def Def' Hb) "($ & #InOwn & $)". iSplit; [done|]. iSplit; [done|].
    iIntros "!>" (κ x d g tid). rewrite !Def Def'.
    iDestruct (default_shr_incl with "InOwn") as "#InShr". iApply "InShr".
  Qed.

  Lemma type_incl_shr_default {𝔄 𝔅} (ty : type 𝔄) (ty' : type 𝔅) f :
    ty_shr_is_default ty → ty_shr_is_default ty' →
    □ (∀x d g tid, ty.(ty_gho_own) x d g tid -∗ ty'.(ty_gho_own) (f ~~$ₛ x) d g tid
                    ∗ (ty'.(ty_gho_own) (f ~~$ₛ x) d g tid -∗ ty.(ty_gho_own) x d g tid)) -∗
    □ (∀κ x d g tid, ty.(ty_shr) κ x d g tid -∗ ty'.(ty_shr) κ (f ~~$ₛ x) d g tid).
  Proof.
    iIntros (Def Def') "#In". setoid_rewrite Def. setoid_rewrite Def'.
    by iApply default_shr_incl.
  Qed.

  Lemma type_incl_refl {𝔄} (ty: type 𝔄) : ⊢ type_incl ty ty idₛ.
  Proof.
    iIntros. iSplit; [iPureIntro; apply syn_bincl_id|].
    iSplit; [by iApply lft_incl_refl|].
      iSplit. { iModIntro. iIntros. iFrame. iIntros. done. }
      iSplit. { iModIntro. iIntros. iIntros. iFrame "#". }
      iModIntro. iIntros. iFrame "#".
  Qed.

  Lemma type_incl_trans {𝔄 𝔅 ℭ} f g (ty : type 𝔄) (ty' : type 𝔅) (ty'' : type ℭ) :
    type_incl ty ty' f -∗ type_incl ty' ty'' g -∗ type_incl ty ty'' (g ∘ₛ f).
  Proof.
    iIntros "A B".
    iDestruct "A" as "[%Hb [#InLft [#InOwn [#InOwnPers #InShr]]]]".
    iDestruct "B" as "[%Hb' [#InLft' [#InOwn' [#InOwnPers' #InShr']]]]".
    iSplit; [iPureIntro; by apply syn_bincl_compose|].
    iSplit; [|iSplit; [|iSplit]].
    - iApply llftl_incl_trans; [iApply "InLft'"|iApply "InLft"].
    - iIntros "!>*". iIntros "x".
      iDestruct ("InOwn" with "x") as "[y yx]".
      iDestruct ("InOwn'" with "y") as "[z zy]".
      iFrame "z". iIntros. iApply "yx". iApply "zy". done.
    - iModIntro. iIntros (x d g0 tid) "x".
        iDestruct ("InOwnPers" with "x") as "x".
        iDestruct ("InOwnPers'" with "x") as "x".
        iFrame "x".
    - iModIntro. iIntros (κ x d g0 tid) "x".
        iDestruct ("InShr" with "x") as "x".
        iDestruct ("InShr'" with "x") as "x".
        iFrame "x".
  Qed.

  Lemma equiv_subtype {𝔄} (ty ty': type 𝔄) E L : ty ≡ ty' → subtype E L ty ty' idₛ.
  Proof.
    move=> Eqv. iIntros "_!>_". iSplit; [done|].
    iSplit. { rewrite Eqv. iApply lft_incl_refl. }
    iSplit. { iIntros "!>*"; rewrite Eqv; iIntros "$". iIntros "x". done. }
    iSplit. { iIntros "!>*"; rewrite Eqv. iIntros. iFrame "#". }
    { iIntros "!>*"; rewrite Eqv. iIntros. iFrame "#". }
  Qed.

  Lemma equiv_eqtype {𝔄} (ty ty': type 𝔄) E L : ty ≡ ty' → eqtype E L ty ty' idₛ idₛ.
  Proof. by split; apply equiv_subtype. Qed.

  Lemma subtype_refl {E L 𝔄} (ty: type 𝔄) : subtype E L ty ty idₛ.
  Proof. by apply equiv_subtype. Qed.

  Lemma eqtype_refl {E L 𝔄} (ty: type 𝔄) : eqtype E L ty ty idₛ idₛ.
  Proof. split; apply subtype_refl. Qed.

  Lemma eqtype_symm {𝔄 𝔅} f g (ty: type 𝔄) (ty': type 𝔅) E L :
    eqtype E L ty ty' f g → eqtype E L ty' ty g f.
  Proof. move=> [??]. by split. Qed.

  Lemma subtype_trans {𝔄 𝔅 ℭ} ty ty' ty'' (f: 𝔄 →ₛ 𝔅) (g: 𝔅 →ₛ ℭ) E L :
    subtype E L ty ty' f → subtype E L ty' ty'' g → subtype E L ty ty'' (g ∘ₛ f).
  Proof.
    move=> Sub Sub'. iIntros "L". iDestruct (Sub with "L") as "#Incl".
    iDestruct (Sub' with "L") as "#Incl'". iIntros "!> #E".
    iApply type_incl_trans; by [iApply "Incl"|iApply "Incl'"].
  Qed.

  (** Every subtyping preserves the bytes ([syn_bincl], part of [type_incl]), so another
      subtyping may assume it (e.g. to equate sizes that depend on the syntactic types). *)
  Lemma subtype_bincl_elim {𝔄 𝔅 ℭ 𝔇} E L (ty1: type 𝔄) (ty1': type 𝔅) (f: 𝔄 →ₛ 𝔅)
      (ty: type ℭ) (ty': type 𝔇) (g: ℭ →ₛ 𝔇) :
    subtype E L ty1 ty1' f → (syn_bincl f → subtype E L ty ty' g) → subtype E L ty ty' g.
  Proof.
    move=> Sub Sub'. iIntros "L". iDestruct (Sub with "L") as "#Incl".
    iAssert (∀ _: syn_bincl f, □ (elctx_interp E -∗ type_incl ty ty' g))%I
      with "[L]" as "#Incl'"; [iIntros (Hb); by iApply (Sub' Hb with "L")|].
    iIntros "!> #E". iDestruct ("Incl" with "E") as "[%Hb _]". by iApply "Incl'".
  Qed.

  Lemma eqtype_trans {𝔄 𝔅 ℭ} ty ty' ty'' (f: 𝔄 →ₛ 𝔅) f' (g: 𝔅 →ₛ ℭ) g' E L :
    eqtype E L ty ty' f f' → eqtype E L ty' ty'' g g' →
    eqtype E L ty ty'' (g ∘ₛ f) (f' ∘ₛ g').
  Proof.
    move=> [Sub1 Sub1'] [??]. split; eapply subtype_trans;
    [apply Sub1| | |apply Sub1']; done.
  Qed.

  Lemma subtype_weaken {𝔄 𝔅} f (ty: type 𝔄) (ty': type 𝔅) E E' L L' :
    E ⊆+ E' → L ⊆+ L' → subtype E L ty ty' f → subtype E' L' ty ty' f.
  Proof.
    move=> ?? Sub. iIntros "L".
    iDestruct (Sub with "[L]") as "#Incl"; [by iApply big_sepL_submseteq|].
    iIntros "!> #E". iApply "Incl". by iApply big_sepL_submseteq.
  Qed.

  Lemma subtype_eq {𝔄 𝔅} f g (ty: type 𝔄) (ty': type 𝔅) E L :
    subtype E L ty ty' f → f = g → subtype E L ty ty' g.
  Proof. by move=> ? <-. Qed.

  Lemma eqtype_eq {𝔄 𝔅} f f' g g' (ty: type 𝔄) (ty': type 𝔅) E L :
    eqtype E L ty ty' f g → f = f' → g = g' → eqtype E L ty ty' f' g'.
  Proof. by move=> ? <-<-. Qed.

  Global Instance subtype_proper {𝔄 𝔅} E L :
    Proper (eqtype_id E L ==> eqtype_id E L ==> (=@{𝔄 →ₛ 𝔅}) ==> (↔)) (subtype E L).
  Proof.
    move=> ??[Sub1 Sub1']??[Sub2 Sub2']??->. split; move=> ?;
    eapply (subtype_trans _ _ _ idₛ _); [by apply Sub1'| |by apply Sub1|];
    eapply (subtype_trans _ _ _ _ idₛ); [|by apply Sub2| |by apply Sub2']; done.
  Qed.

  (** List *)

  Lemma subtypel_nil E L : subtypel E L +[] +[] -[].
  Proof. constructor. Qed.

  Lemma eqtypel_nil E L : eqtypel E L +[] +[] -[] -[].
  Proof. constructor. Qed.

  Lemma subtypel_cons {𝔄 𝔅 𝔄l 𝔅l} f fl (ty: type 𝔄) (ty': type 𝔅)
        (tyl : typel 𝔄l) (tyl' : typel 𝔅l) E L :
    subtype E L ty ty' f → subtypel E L tyl tyl' fl →
    subtypel E L (ty +:: tyl) (ty' +:: tyl') (f -:: fl).
  Proof. by constructor. Qed.

  Lemma eqtypel_cons {𝔄 𝔅 𝔄l 𝔅l} f g fl gl
        (ty: type 𝔄) (ty': type 𝔅) (tyl: typel 𝔄l) (tyl': typel 𝔅l) E L :
    eqtype E L ty ty' f g → eqtypel E L tyl tyl' fl gl →
    eqtypel E L (ty +:: tyl) (ty' +:: tyl') (f -:: fl) (g -:: gl).
  Proof. by constructor. Qed.

  Lemma eqtypel_subtypel {𝔄l 𝔅l} fl gl (tyl: typel 𝔄l) (tyl': typel 𝔅l) E L :
    eqtypel E L tyl tyl' fl gl →
    subtypel E L tyl tyl' fl ∧ subtypel E L tyl' tyl gl.
  Proof.
    elim; [split; by constructor|]=>/= > [??] _ [??]; split; by constructor.
  Qed.

  Lemma subtypel_llctx_lookup {𝔄l 𝔅l} (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl E L :
    subtypel E L tyl tyl' fl →
    llctx_interp L -∗ □ (elctx_interp E -∗ ∀i,
      type_incl (tyl +!! i) (tyl' +!! fin_renew_by_plist2 fl i) (fl -2!! i)).
  Proof.
    elim=> [|>Sub _ IH]. { iIntros "_!>_" (i). inv_fin i. }
    iIntros "L". iDestruct (Sub with "L") as "#Sub".
    iDestruct (IH with "L") as "#IH". iIntros "!> #E" (i).
    iSpecialize ("Sub" with "E"). iSpecialize ("IH" with "E"). by inv_fin i.
  Qed.

  (** Simple Type *)

  Lemma type_incl_simple_type {𝔄 𝔅} (f : 𝔄 →ₛ 𝔅) (st: simple_type 𝔄) (st': simple_type 𝔅):
    syn_bincl f →
    ty_lft st' ⊑ ty_lft st -∗
    (□ ∀x d g tid, st.(st_gho) x d g tid -∗ st'.(st_gho) (f ~~$ₛ x) d g tid) -∗
    type_incl st st' f.
  Proof.
    iIntros (Hb) "#InLft #InOwn".
    iAssert (□ ∀x d g tid, st.(st_gho) x d g tid -∗ st'.(st_gho) (f ~~$ₛ x) d g tid
      ∗ (st'.(st_gho) (f ~~$ₛ x) d g tid -∗ st.(st_gho) x d g tid))%I as "#InOwn'".
    { iModIntro. iIntros (x d g tid) "#Gho".
      iSplit.
        { iApply "InOwn". done. }
        { iIntros. iApply "Gho". } }
    iSplit; [done|]. iSplit; [done|].
    iSplit; [done|]. iSplit; [done|].
    iIntros "!>" (κ x d g tid) "[S #G]". iSplitL "S".
    - by iApply (default_shr_incl with "InOwn'").
    - iNext. by iApply "InOwn".
  Qed.

  Lemma subtype_simple_type {𝔄 𝔅} E L (f : 𝔄 →ₛ 𝔅) (st: simple_type 𝔄) (st': simple_type 𝔅) :
    syn_bincl f →
    (llctx_interp L -∗ □ (elctx_interp E -∗
      ty_lft st' ⊑ ty_lft st ∗
      (□ ∀x d g tid, st.(st_gho) x d g tid -∗ st'.(st_gho) (f ~~$ₛ x) d g tid))) →
    subtype E L st st' f.
  Proof.
    move=> Hb Sub. iIntros "L". iDestruct (Sub with "L") as "#Incl".
    iIntros "!> #E". iDestruct ("Incl" with "E") as "[??]".
    by iApply type_incl_simple_type.
  Qed.

  (** Plain Type *)
  
  Lemma type_incl_plain_type {𝔄 𝔅} (f : 𝔄 →ₛ 𝔅) (pt: plain_type 𝔄) (pt': plain_type 𝔅):
    syn_bincl f →
    ty_lft pt' ⊑ ty_lft pt -∗
    □ (∀v tid, pt.(pt_gho) v tid -∗ pt'.(pt_gho) (f ~~$ₛ v) tid
            ∗ (pt'.(pt_gho) (f ~~$ₛ v) tid -∗ pt.(pt_gho) v tid)
    ) -∗
    type_incl pt pt' f.
  Proof.
    iIntros (Hb) "#InLft #InOwn".
    do 2 (iSplit; [done|]).
      iSplit; [|iSplit].
    - iIntros "!>*/=". iIntros "gho".
      iDestruct ("InOwn" with "gho") as "[x y]". iFrame.
    - iModIntro. iIntros (x d g tid) "x". iDestruct ("InOwn" with "x") as "[x _]". iFrame "x".
    - iIntros "!>" (κ x d g tid) "[S #G]". iSplitL "S".
      + iApply (default_shr_incl with "[] S"). iIntros "!>*/=". iApply "InOwn".
      + iNext. iDestruct ("InOwn" with "G") as "[$ _]".
  Qed.

  Lemma subtype_plain_type {𝔄 𝔅} E L (f : 𝔄 →ₛ 𝔅) (pt: plain_type 𝔄) (pt': plain_type 𝔅) :
    syn_bincl f →
    (llctx_interp L -∗ □ (elctx_interp E -∗
      ty_lft pt' ⊑ ty_lft pt ∗
      (∀v tid, pt.(pt_gho) v tid -∗ pt'.(pt_gho) (f ~~$ₛ v) tid
          ∗ (pt'.(pt_gho) (f ~~$ₛ v) tid -∗ pt.(pt_gho) v tid)
      ))) →
    subtype E L pt pt' f.
  Proof.
    move=> Hb Sub. iIntros "L". iDestruct (Sub with "L") as "#Sub".
    iIntros "!> #E". iDestruct ("Sub" with "E") as "[??]".
    iApply type_incl_plain_type; trivial.
  Qed.

  (** Ghost Type *)

  Lemma type_incl_ghost_type {𝔄 𝔅} (f : 𝔄 →ₛ 𝔅) (gt: ghost_type 𝔄) (gt': ghost_type 𝔅):
    syn_bincl f →
    □ (∀v tid, gt.(gt_gho) v tid -∗ gt'.(gt_gho) (f ~~$ₛ v) tid
            ∗ (gt'.(gt_gho) (f ~~$ₛ v) tid -∗ gt.(gt_gho) v tid)) -∗
    type_incl gt gt' f.
  Proof.
    iIntros (Hb) "#InOwn". iSplit; [done|].
    do 1 (iSplit; try done).
    { simpl. by iApply lft_incl_static. }
    iAssert (□ ∀x d g tid, ty_gho_own gt x d g tid -∗ ty_gho_own gt' (f ~~$ₛ x) d g tid
      ∗ (ty_gho_own gt' (f ~~$ₛ x) d g tid -∗ ty_gho_own gt x d g tid))%I as "#InOwn'".
    { rewrite /ty_gho_own /ty_of_gt //=.
      iIntros "!> % % % % H".
      iDestruct ("InOwn" with "H") as "[H H']".
      iFrame. }
    iSplit; [done|]. iSplit; [done|].
    by iApply type_incl_shr_default.
  Qed.

  Lemma subtype_ghost_type {𝔄 𝔅} E L (f : 𝔄 →ₛ 𝔅) (gt: ghost_type 𝔄) (gt': ghost_type 𝔅) :
    syn_bincl f →
    (llctx_interp L -∗ □ (elctx_interp E -∗
    □ (∀v tid, gt.(gt_gho) v tid -∗ gt'.(gt_gho) (f ~~$ₛ v) tid ∗ (gt'.(gt_gho) (f ~~$ₛ v) tid -∗ gt.(gt_gho) v tid)))) →
    subtype E L gt gt' f.
  Proof.
    move=> Hb Sub. iIntros "L". iDestruct (Sub with "L") as "#Incl".
    iIntros "!> #E". iDestruct ("Incl" with "E") as "#H".
    by iApply type_incl_ghost_type.
  Qed.

  (** resolve *)

  Lemma resolve_subtype {𝔄 𝔅} E L (ty: type 𝔄) (ty': type 𝔅) f Φ :
    subtype E L ty ty' f → resolve E L ty' Φ → resolve E L ty (Φ ∘ ~~!ₛ f).
  Proof.
    iIntros (Sub Rslv) "* LFT LCNT PROPH UNIQ TIME E #L G ty".
    leaf_open "L" with "G" as "[L1 back]". { solve_ndisj. }
    iDestruct (Sub with "L1") as "#Sub".
    iMod ("back" with "L1") as "G".
    iDestruct ("Sub" with "E") as "#(_ & _ & #InOwn & _)".
    iDestruct ("InOwn" with "ty") as "[ty' _]".
    unfold "∘".
    by iApply (Rslv with "LFT LCNT PROPH UNIQ TIME E L G ty'").
  Qed.
End subtyping.

(** * Utility *)

Section type_util.
  Context `{!typeG Σ}.

  Definition by_succ (d: nat) (Φ: nat → iProp Σ) : iProp Σ :=
    match d with S d' => Φ d' | _ => False end.
  Lemma by_succ_ex d Φ : by_succ d Φ ⊣⊢ ∃d', ⌜d = S d'⌝ ∗ Φ d'.
  Proof.
    iSplit; [|by iIntros "[%[->$]]"]. iIntros. case d; [done|]=> d'.
    iExists d'. by iFrame.
  Qed.
  Global Instance by_succ_proper :
    Proper ((=) ==> pointwise_relation _ (⊣⊢) ==> (⊣⊢)) by_succ.
  Proof. move=> ??->?? Eq. rewrite !by_succ_ex. by setoid_rewrite Eq. Qed.
  Global Instance by_succ_ne n :
    Proper ((=) ==> pointwise_relation _ (dist n) ==> dist n) by_succ.
  Proof. move=> ??->?? Eq. rewrite !by_succ_ex. by setoid_rewrite Eq. Qed.
  Global Instance by_succ_mono :
    Proper ((=) ==> pointwise_relation _ (⊢) ==> (⊢)) by_succ.
  Proof. move=> ??->?? In. rewrite !by_succ_ex. by setoid_rewrite In. Qed.
  Global Instance by_succ_persistent d Φ :
    (∀d', Persistent (Φ d')) → Persistent (by_succ d Φ).
  Proof. case d; apply _. Qed.

End type_util.

Notation "[S( d' ) := d ] P" := (by_succ d (λ d', P)) (at level 200,
  right associativity, format "[S( d' )  :=  d ]  P") : bi_scope.


Global Hint Resolve ty_outlives_E_elctx_sat tyl_outlives_E_elctx_sat : lrust_typing.
Global Hint Resolve resolve'_post | 5 : lrust_typing.
Global Hint Resolve resolvel_nil resolve'_just
  subtype_refl eqtype_refl subtypel_nil eqtypel_nil : lrust_typing.
(* We use [Hint Extern] instead of [Hint Resolve] here, because
  [resolvel_cons], [subtypel_cons] and [eqtypel_cons]
  work with [apply] but not with [simple apply] *)
Global Hint Extern 0 (resolvel _ _ _ _) => apply resolvel_cons : lrust_typing.
Global Hint Extern 0 (subtypel _ _ _ _ _) => apply subtypel_cons : lrust_typing.
Global Hint Extern 0 (eqtypel _ _ _ _ _ _) => apply eqtypel_cons : lrust_typing.

Global Hint Opaque resolve resolve' subtype eqtype : lrust_typing.
