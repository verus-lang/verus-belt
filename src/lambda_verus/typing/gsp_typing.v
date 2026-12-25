From iris.proofmode Require Import proofmode.
From iris.algebra Require Import gmap.
From lrust.typing Require Import lft_contexts.
From lrust.typing Require Import type programs ghost tracked value_ctx own shr_bor uniq_bor uniq_util
  bytes_layout lifetime gcont.
From guarding Require Import guard tactics guard_later_pers.
From lrust.typing Require Import ra proph_protocol protocol gsp_protocol gsp_uniq.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Typing rules of storage protocols with guarded mutable borrows

The protocol resources of a [gsp] instance ([typing/gsp_protocol.v]) whose stored values are
ghost values of [tyC] have two types, at the values [(γ, p)]:
- [gsp_ty] ([typing/gsp_uniq.v]): the owned element, a share registered at a lifetime whose
  token is owned, or a claim of a lazy lend whose settled element is [p]. A claim can only be
  taken at a mask that contains [lazyE ∪ ↑gspNL], so the sharing predicate of [gsp_ty] (the
  default one) is not usable, and no rule takes [&shr gsp_ty];
- [gsp_sty] (_settled_): the owned element, or a share registered at an owned lifetime. Its
  sharing predicate at [κ] is a guard at [κ] of a registered share [gsp_reg γ i p0 α] of an
  element [p0 ⊒ p], with a guard of [@[α]]: [ty_share] registers the owned element at a
  fresh lifetime [α], or keeps the registration, and the borrow keeps the token of [α]; after
  [κ] the inheritance is the registered case.

The owned rules take and give [gsp_sty]; the rules over shared references take
[&shr gsp_sty]. A unique borrow of a stored component is lent from a unique borrow of
[gsp_ty] ([typed_gsp_borrow_mut(_with_shr)], for a constant map of the lender's element,
see [design_docs/sp-guarded-mutable-borrows.md], §17); afterwards the lender's element is a
claim, which [typed_gsp_settle] turns into [gsp_sty]. [typed_gsp_unsettle] goes back.

A unique borrow of a stored component can also be lent from an owned element of [gsp_sty],
with any map [upd] of the lender's element ([typed_gsp_lend_owned(_with_shr)],
[design_docs/gsp-ghost-bytes.md], §8). The element is consumed; the lender gets the claim
object [gsp_lent_ty], which [type_endlft_gen] unblocks ([unblock_tctx_gsp_lent]) into the
element at [upd v'], where [v'] is the final value of the new borrow. To lend from a unique
borrow of an element for a local lifetime, the element can be swapped out for the unit
element ([typed_gsp_unit]). *)

Implicit Type 𝔄 𝔅: syn_type.

Section gsp_sty.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Variable (tyC : ghost_type ℭ).

  (** The ownership of [gsp_sty] at [(γ, p)]. *)
  Definition gsp_sgho (γ : gname) (p : ~~𝔄) (tid : thread_id) : iProp Σ :=
    gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL ∗
    (gsp_own γ p ∨ ∃ i α, gsp_reg γ i p α ∗ @[α] ∗ ⌜α ≠ llft_empty⌝).

  (** The sharing predicate of [gsp_sty] at [(γ, p)]. *)
  Definition gsp_sshr (κ : lft) (γ : gname) (p : ~~𝔄) (tid : thread_id) (g : nat) : iProp Σ :=
    gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL ∗
    ∃ i α p0, ⌜vsp_incl p p0⌝ ∗ (@[κ] &&{↑NllftG; g + 1}&&> gsp_reg γ i p0 α) ∗
      (@[κ] &&{↑NllftG; g + 1}&&> @[α]).

  Global Instance gsp_sshr_persistent κ γ p tid g : Persistent (gsp_sshr κ γ p tid g).
  Proof. apply _. Qed.

  Program Definition gsp_sty : type (ghostₛ (positiveₛ * 𝔄)) := {|
    ty_lfts := [];
    ty_E := [];
    ty_gho_own x d g tid := let '(γ, p) := x in gsp_sgho γ p tid;
    ty_gho_res x d g tid := let '(γ, p) := x in gsp_sgho γ p tid;
    ty_gho_pers x d g tid := let '(γ, p) := x in gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid := let '(γ, p) := x in gsp_sshr κ γ p tid g;
  |}%I.
  Next Obligation. intros ????[γ p]???. iIntros "$". by iIntros "$". Qed.
  Next Obligation. intros ????[γ p]???. by iIntros "$". Qed.
  Next Obligation. intros [γ p] ???. apply _. Qed.
  Next Obligation. intros [γ p] ???. by iIntros "[$ _]". Qed.
  Next Obligation. intros ?[γ p]???. apply _. Qed.
  Next Obligation.
    intros κ κ' [γ p] n d g tid. iIntros "#Incl (#Sto & %i & %α & %p0 & %Hp & #G1 & #G2)".
    iFrame "Sto". iExists i, α, p0. iSplit; [done|].
    rewrite (_ : g + n + 1 = n + (g + 1)); [|lia].
    iSplit; by iApply (guards_transitive_additive with "Incl").
  Qed.
  Next Obligation.
    intros κ d g d' g' [γ p] tid ? Hg. iIntros "(#Sto & %i & %α & %p0 & %Hp & #G1 & #G2)".
    iFrame "Sto". iExists i, α, p0. iSplit; [done|].
    iSplit; iApply (lguards_weaken_later with "[]"); [|done| |done]; lia.
  Qed.
  Next Obligation.
    intros E κ [γ p] d g tid G HE HG. iIntros "#LFT _ #Sto #Gk G Bor".
    have ?: ↑Nllft ⊆ E by set_solver.
    iMod (llftl_bor_acc_guarded with "LFT Bor Gk G") as "[P Close]"; [done|].
    iAssert (|={E}=> ∃ i α, ⌜α ≠ llft_empty⌝ ∗ gsp_reg γ i p α ∗ @[α])%I with "[P]"
      as ">(%i & %α & %Hne & Reg & α)".
    { iDestruct "P" as "[_ [>Own|>(%i & %α & Reg & α & %Hne)]]".
      - iMod (llftl_begin' with "LFT") as (α) "[α %Hne]"; [done|].
        iMod (gsp_register _ _ _ _ _ _ α with "Sto Own") as (i) "Reg".
        { etrans; [|done]. rewrite /NllftUsr2 /Nllft. solve_ndisj. }
        iModIntro. iExists i, α. by iFrame.
      - iModIntro. iExists i, α. by iFrame. }
    iDestruct ("Close" $! (gsp_reg γ i p α ∗ @[α])%I with "[Reg α]") as "Cl".
    { iSplitR "Reg α"; [|iNext; iFrame].
      iNext. iIntros "Q !> !>". iDestruct "Q" as "[Reg α]". iFrame "Sto". iRight.
      iExists i, α. by iFrame. }
    iMod (fupd_mask_mono with "Cl") as "[Bor G]"; [done|].
    iMod (llftl_bor_guard with "LFT Bor") as "#Gq"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro.
    iFrame "G Sto". iExists i, α, p. iSplit.
    { iPureIntro. exists vsp_unit. apply vsp_op_unit. }
    iSplit; iApply (lguards_weaken_later _ _ _ 1); [lia| |lia|].
    - iApply (guards_weaken_rhs_sep_l with "Gq").
    - iApply (guards_weaken_rhs_sep_r with "Gq").
  Qed.
  Next Obligation. solve_guard_proph_nil. Qed.
  Next Obligation. intros [γ p] ???. by iIntros "$". Qed.
  Next Obligation. intros [γ p] ???. by iIntros "[$ _]". Qed.
  Next Obligation.
    intros E κ [γ p] d g tid G HE HG. iIntros "#LFT _ #Gk G [#Sto P]".
    have ?: ↑Nllft ⊆ E by set_solver.
    iAssert (|={E}=> ∃ i α, ⌜α ≠ llft_empty⌝ ∗ gsp_reg γ i p α ∗ @[α])%I with "[P]"
      as ">(%i & %α & %Hne & Reg & α)".
    { iDestruct "P" as "[Own|(%i & %α & Reg & α & %Hne)]".
      - iMod (llftl_begin' with "LFT") as (α) "[α %Hne]"; [done|].
        iMod (gsp_register _ _ _ _ _ _ α with "Sto Own") as (i) "Reg".
        { etrans; [|done]. rewrite /NllftUsr2 /Nllft. solve_ndisj. }
        iModIntro. iExists i, α. by iFrame.
      - iModIntro. iExists i, α. by iFrame. }
    iMod (llftl_borrow _ κ (gsp_reg γ i p α ∗ @[α])%I with "LFT [Reg α]") as "[Bor Inh]";
      [done|iNext; iFrame|].
    iMod (llftl_bor_guard with "LFT Bor") as "#Gq"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro.
    iFrame "G Sto". iSplitR.
    - iExists i, α, p. iSplit.
      { iPureIntro. exists vsp_unit. apply vsp_op_unit. }
      iSplit; iApply (lguards_weaken_later _ _ _ 1); [lia| |lia|].
      + iApply (guards_weaken_rhs_sep_l with "Gq").
      + iApply (guards_weaken_rhs_sep_r with "Gq").
    - iIntros "#†". iMod ("Inh" with "†") as "RA". iModIntro. iNext.
      iDestruct "RA" as "[Reg α]". iRight. iExists i, α. by iFrame.
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  Lemma gsp_sty_gho γ p d g tid : ty_gho_own gsp_sty (γ, p) d g tid ⊣⊢ gsp_sgho γ p tid.
  Proof. done. Qed.

  Lemma gsp_sty_shr κ γ p d g tid : ty_shr gsp_sty κ (γ, p) d g tid ⊣⊢ gsp_sshr κ γ p tid g.
  Proof. done. Qed.

  Lemma gsp_sgho_gho γ p tid : gsp_sgho γ p tid -∗ gsp_gho tyC γ p tid.
  Proof. iIntros "[$ [$|H]]". iRight. by iLeft. Qed.

  Lemma gsp_gho_sgho E γ p tid :
    lazyE ∪ ↑gspNL ⊆ E → gsp_gho tyC γ p tid ={E}=∗ gsp_sgho γ p tid.
  Proof. iIntros (?) "G". by iApply (gsp_gho_settle with "G"). Qed.

  Lemma gsp_sgho_own E γ p tid :
    lazyE ∪ ↑gspNL ⊆ E →
    llft_ctx -∗ gsp_sgho γ p tid -∗ £ 1 ={E}=∗
      gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL ∗ gsp_own γ p.
  Proof.
    iIntros (?) "#LFT G £". iApply (gsp_gho_settle_own with "LFT [G] £"); [done|].
    by iApply gsp_sgho_gho.
  Qed.
End gsp_sty.

Lemma gsp_mask_ok : lazyE ∪ ↑gspNL ⊆ ⊤ ∖ ↑advN.
Proof. destruct gspNL_advN. set_solver. Qed.

(** The masks of the operations of an instance [γ ∈ ↑NllftUsr2], at [⊤ ∖ ↑advN]. *)
Lemma gsp_mask_name (γ : gname) : γ ∈ (↑NllftUsr2 : coPset) → γ ∈ (⊤ ∖ ↑advN : coPset).
Proof.
  intros Hγ. have ?: (↑NllftUsr2 : coPset) ## ↑advN by rewrite /NllftUsr2 /advN; solve_ndisj.
  set_solver.
Qed.

Lemma gsp_mask_proph (γ : gname) :
  γ ∈ (↑NllftUsr2 : coPset) → ↑prophN ⊆ (⊤ ∖ ↑advN ∖ {[γ]} : coPset).
Proof.
  intros Hγ. have ?: (↑prophN : coPset) ## ↑NllftUsr2 by rewrite /prophN /NllftUsr2; solve_ndisj.
  have ?: (↑prophN : coPset) ## ↑advN by rewrite /prophN /advN; solve_ndisj.
  set_solver.
Qed.

Ltac gsp_solve_mask :=
  match goal with
  | H : _ ∈ _ ∧ _ |- _ => destruct H as [? _]
  | _ => idtac
  end;
  first [by apply gsp_mask_name | by apply gsp_mask_proph].

(** ** Typing rules *)
Section gsp_typing.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Hypothesis (𝔄_const : ∀ (x : ~~𝔄) π1 π2, @vπ 𝔄 x π1 = @vπ 𝔄 x π2).
  Variable (tyC : ghost_type ℭ).

  Local Notation gsty := (gsp_sty tyC).
  Local Notation gty := (gsp_ty 𝔄_const tyC).

  Local Lemma gsty_val_intro tid γ a d :
    ⧖d -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗ gsp_own γ a -∗
    tctx_elt_interp tid (MLitV (VTuple []) ◁ᵥ gsty) (γ, a).
  Proof. iIntros "⧖ Sto Own". iApply (ghost_val_intro _ gsty with "⧖"); [done|]. by iFrame. Qed.

  Local Lemma gsty_path_intro tid p γ a v d :
    eval_path p = Some (MLitV v) → gsty.(ty_val) (γ, a) = Some v →
    ⧖d -∗ gsp_sto γ (gsp_tyg tyC tid) lazyE gspNL -∗ gsp_own γ a -∗
    tctx_elt_interp tid (p ◁ᵥ gsty) (γ, a).
  Proof.
    iIntros (Hp Hv) "⧖ Sto Own". iApply (val_path_intro _ _ gsty with "⧖"); [done|done|].
    by iFrame.
  Qed.

  (** The ownership of a shared reference to [gsty], at a zero-sized referent. *)
  Local Lemma gsty_shr_intro tid κ l γ p d :
    ptr_valid l → ⧖(S d) -∗ gsp_sshr tyC κ γ p tid (S d) -∗
    tctx_elt_interp tid (MLitV (VPtr l) ◁ᵥ &shr{κ} gsty) (l, (γ, p)).
  Proof.
    iIntros (Hl) "⧖ #Shr". rewrite tctx_val_val. iExists (S d). iFrame "⧖".
    iSplit; [iPureIntro; by eapply syn_val_at_thin_ptr_valid|]. rewrite /= /by_succ.
    iSplit; [iPureIntro; by rewrite ty_vvalid_sized /ty_bsize -ty_mty_eq|].
    iSplit; [iApply (vptr_ok_zst gsty); [by rewrite /ty_align -ty_mty_eq|done]|].
    iSplit.
    { iApply shr_ty_own_zst; [done|by rewrite /ty_bsize -ty_mty_eq|by rewrite /ty_align -ty_mty_eq|done]. }
    done.
  Qed.

  Notation "GSP_Alloc: p s" := GhostOp (at level 102, p,s at level 1): expr_scope.

  Lemma typed_gsp_alloc (k : K) (p s : path) (tyA : type 𝔄) E L I :
    typed_instr E L I +[p ◁ᵥ ghost_ty tyA; s ◁ᵥ tracked_ty tyC] (GSP_Alloc: p s)
      (λ v, +[v ◁ᵥ gsty])
      (λ post '-[a; c], λ mask π, vsp_rel a {[ k := c ]} π ∧ ∀ γ, post -[(γ, a)] mask π).
  Proof.
    iIntros (tid post mask iκs [a [c []]]) "_ _ _ _ _ _ $ $ (p & s & _) #Obs".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ _]".
    iDestruct (tctx_val_elim with "s") as (vs Hs w' d' [-> Hw']) "[_ HghoC]".
    iMod (gsp_alloc ⊤ lazyE gspNL a {[ k := c ]} (gsp_tyg tyC tid) with "[] [HghoC]")
      as (γ) "[Sto Own]"; [apply (proj1 gspNL_disj)|apply (proj2 gspNL_disj)| | |].
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    { by rewrite big_sepM_singleton. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, a)].
    iSplitL; [iSplit; [|done]|iApply (proph_obs_impl with "Obs"); by intros π [_ ?]].
    iApply (gsty_val_intro with "⧖ Sto Own").
  Qed.

  Notation "GSP_Join: a b" := GhostOp (at level 102, a,b at level 1): expr_scope.

  Lemma typed_gsp_join (p1 p2 : path) E L I :
    typed_instr E L I +[p1 ◁ᵥ gsty; p2 ◁ᵥ gsty] (GSP_Join: p1 p2) (λ v, +[v ◁ᵥ gsty])
      (λ post '-[(γ1, a1); (γ2, a2)], λ mask π,
        γ1 = γ2 ∧ post -[(γ1, vsp_op a1 a2)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ1 a1] [[γ2 a2] []]]) "#LFT _ #TIME #PROPH _ _ $ $ (p1 & p2 & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(%π & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖ G1]".
    iDestruct (tctx_val_elim with "p2") as (vp2 Hp2 w2 d2 [-> Hw2]) "[_ G2]".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + 1) with "£") as "[£1 £2]"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G1 £1") as "[#Sto Own1]"; [apply gsp_mask_ok|].
    iMod (gsp_sgho_own with "LFT G2 £2") as "[_ Own2]"; [apply gsp_mask_ok|].
    iAssert (gsp_own γ1 (vsp_op a1 a2)) with "[Own1 Own2]" as "Own".
    { rewrite gsp_own_op. iFrame. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ1, vsp_op a1 a2)].
    iSplitL; [iSplit; [by iApply (gsty_val_intro with "⧖ Sto Own")|done]|].
    iApply (proph_obs_impl with "Obs"). by intros π' [_ ?].
  Qed.

  Notation "GSP_Split: p p1 p2" := GhostOp (at level 102, p, p1, p2 at level 1): expr_scope.

  (** Splitting: [self] keeps the first part, the result is the second part. *)
  Lemma typed_gsp_split (self p1 p2 : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[self ◁ᵥ gsty; p1 ◁ᵥ ghost_ty ty; p2 ◁ᵥ ghost_ty ty]
      (GSP_Split: self p1 p2) (λ v, +[self ◁ᵥ gsty; v ◁ᵥ gsty])
      (λ post '-[(γ, x); x1; x2], λ mask π,
        x = vsp_op x1 x2 ∧ post -[(γ, x1); (γ, x2)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ x] [x1 [x2 []]]]) "#LFT _ #TIME #PROPH _ _ $ $ (p & _ & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(%π & -> & _)"; [done|].
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ G]". inv_ptr_val Hw.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G £") as "[#Sto Own]"; [apply gsp_mask_ok|].
    rewrite gsp_own_op. iDestruct "Own" as "[Own1 Own2]".
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, x1); (γ, x2)].
    iSplitL; [|iApply (proph_obs_impl with "Obs"); by intros π' [_ ?]].
    iSplitL "Own1"; [|iSplit; [by iApply (gsty_val_intro with "⧖ Sto Own2")|done]].
    by iApply (gsty_path_intro with "⧖ Sto Own1").
  Qed.

  Notation "GSP_Exchange: p1 p2 p3 p4" := GhostOp (at level 102, p1,p2,p3,p4 at level 1): expr_scope.

  (** Exchanging: [p1] holds the new protocol element, the result is the new stored
      value. *)
  Lemma typed_gsp_exchange (k : K) (p1 p2 p3 p4 : path) (tyA : type 𝔄) E L I :
    typed_instr E L I
      +[p1 ◁ᵥ gsty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty tyA; p4 ◁ᵥ ghost_ty tyC]
      (GSP_Exchange: p1 p2 p3 p4) (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
      (λ post '-[(γ, p); s; new_p; new_s], λ mask π,
        vsp_exchanges p {[ k := s ]} new_p {[ k := new_s ]} π ∧
        post -[(γ, new_p); new_s] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ p] [s [new_p [new_s []]]]])
      "#LFT _ #TIME #PROPH _ _ $ $ (Hp & Hs & _ & _ & _) #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]". inv_ptr_val Hw.
    iDestruct (tctx_val_elim with "Hs") as (vs Hs w' d' [-> Hw']) "[_ HghoC]".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G £") as "[#Sto Own]"; [apply gsp_mask_ok|].
    iPoseProof "Sto" as "(%Hγ & _)".
    iMod (gsp_exchange p new_p {[ k := s ]} {[ k := new_s ]} γ _ _ _ (⊤ ∖ ↑advN)
      with "PROPH Sto [] Own [HghoC]") as "(Own & HghoC)"; [gsp_solve_mask..| | |].
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    { iNext. by rewrite big_sepM_singleton. }
    iApply wp_ghost_op. iIntros "!> !>". rewrite big_sepM_singleton.
    iExists -[(γ, new_p); new_s].
    iSplitL; [|iApply (proph_obs_impl with "Obs"); by intros π' [_ ?]].
    iSplitL "Own"; [|iSplit; [by iApply (tracked_val_intro with "⧖ HghoC")|done]].
    by iApply (gsty_path_intro with "⧖ Sto Own").
  Qed.

  Notation "GSP_Deposit: p1 p2 p3" := GhostOp (at level 102, p1,p2,p3 at level 1): expr_scope.

  Lemma typed_gsp_deposit (k : K) (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
    typed_instr E L I +[p1 ◁ᵥ gsty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty tyA]
      (GSP_Deposit: p1 p2 p3) (λ v, +[v ◁ᵥ gsty])
      (λ post '-[(γ, p); s; new_p], λ mask π,
        vsp_deposits p {[ k := s ]} new_p π ∧ post -[(γ, new_p)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ p] [s [new_p []]]])
      "#LFT _ #TIME #PROPH _ _ $ $ (Hp & Hs & _ & _) #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]".
    iDestruct (tctx_val_elim with "Hs") as (vs Hs w' d' [-> Hw']) "[_ HghoC]".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G £") as "[#Sto Own]"; [apply gsp_mask_ok|].
    iPoseProof "Sto" as "(%Hγ & _)".
    iMod (gsp_deposit p new_p {[ k := s ]} γ _ _ _ (⊤ ∖ ↑advN)
      with "PROPH Sto [] Own [HghoC]") as "Own"; [gsp_solve_mask..| | |].
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    { iNext. by rewrite big_sepM_singleton. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, new_p)].
    iSplitL; [iSplit; [by iApply (gsty_val_intro with "⧖ Sto Own")|done]|].
    iApply (proph_obs_impl with "Obs"). by intros π' [_ ?].
  Qed.

  Notation "GSP_Withdraw: p1 p2 p3" := GhostOp (at level 102, p1,p2,p3 at level 1): expr_scope.

  Lemma typed_gsp_withdraw (k : K) (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
    typed_instr E L I +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
      (GSP_Withdraw: p1 p2 p3) (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
      (λ post '-[(γ, p); new_p; new_s], λ mask π,
        vsp_withdraws p new_p {[ k := new_s ]} π ∧ post -[(γ, new_p); new_s] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ p] [new_p [new_s []]]])
      "#LFT _ #TIME #PROPH _ _ $ $ (Hp & _ & _ & _) #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]". inv_ptr_val Hw.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G £") as "[#Sto Own]"; [apply gsp_mask_ok|].
    iPoseProof "Sto" as "(%Hγ & _)".
    iMod (gsp_withdraw p new_p {[ k := new_s ]} γ _ _ _ (⊤ ∖ ↑advN)
      with "PROPH Sto [] Own") as "[Own HghoC]"; [gsp_solve_mask..| |].
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    iApply wp_ghost_op. iIntros "!> !>". rewrite big_sepM_singleton.
    iExists -[(γ, new_p); new_s].
    iSplitL; [|iApply (proph_obs_impl with "Obs"); by intros π' [_ ?]].
    iSplitL "Own"; [|iSplit; [by iApply (tracked_val_intro with "⧖ HghoC")|done]].
    by iApply (gsty_path_intro with "⧖ Sto Own").
  Qed.

  Notation "GSP_Update: p1 p2" := GhostOp (at level 102, p1,p2 at level 1): expr_scope.

  Lemma typed_gsp_update (p1 p2 : path) (tyA : type 𝔄) E L I :
    typed_instr E L I +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyA] (GSP_Update: p1 p2)
      (λ v, +[v ◁ᵥ gsty])
      (λ post '-[(γ, p); new_p], λ mask π, vsp_updates p new_p π ∧ post -[(γ, new_p)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ p] [new_p []]]) "#LFT _ #TIME #PROPH _ _ $ $ (Hp & _ & _) #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G £") as "[#Sto Own]"; [apply gsp_mask_ok|].
    iPoseProof "Sto" as "(%Hγ & _)".
    iMod (gsp_update p new_p γ _ _ _ (⊤ ∖ ↑advN) with "PROPH Sto [] Own") as "Own";
      [gsp_solve_mask..| |].
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, new_p)].
    iSplitL; [iSplit; [by iApply (gsty_val_intro with "⧖ Sto Own")|done]|].
    iApply (proph_obs_impl with "Obs"). by intros π' [_ ?].
  Qed.

  Notation "GSP_ExchangeNonDet: p1 p2 p3" := GhostOp (at level 102, p1,p2,p3 at level 1): expr_scope.

  (** A nondeterministic exchange of one stored value for another; the choice function
      [fsel] is a parameter of the rule, as in [typed_sp_exchange_nondeterministic]. *)
  Lemma typed_gsp_exchange_nondeterministic (k : K)
      (fsel : ~~𝔄 → gmap K (~~ℭ) → ~~𝔄 * gmap K (~~ℭ) * gmap K (~~ℭ))
      (p1 p2 p3 : path) (ty : type (funₛ (𝔄 * ℭ) Propₛ)) E L I :
    typed_instr E L I +[p1 ◁ᵥ gsty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty ty]
      (GSP_ExchangeNonDet: p1 p2 p3) (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
      (λ post '-[(γ, p); s; new_pss], λ mask π,
        vsp_exchanges_nondeterministic p {[ k := s ]}
          (λ new_p new_b, ∃ new_s, new_b = {[ k := new_s ]} ∧ new_pss (new_p, new_s)) fsel π ∧
        ∀ new_p new_s, new_pss (new_p, new_s) → post -[(γ, new_p); new_s] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ p] [s [new_pss []]]])
      "#LFT _ #TIME #PROPH _ _ $ $ (Hp & Hs & _ & _) #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]". inv_ptr_val Hw.
    iDestruct (tctx_val_elim with "Hs") as (vs Hs w' d' [-> Hw']) "[_ HghoC]".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G £") as "[#Sto Own]"; [apply gsp_mask_ok|].
    iPoseProof "Sto" as "(%Hγ & _)".
    iMod (gsp_exchange_nondeterministic p {[ k := s ]}
      (λ new_p new_b, ∃ new_s, new_b = {[ k := new_s ]} ∧ new_pss (new_p, new_s))
      fsel γ _ _ _ (⊤ ∖ ↑advN) with "PROPH Sto [] Own [HghoC]")
      as "(%new_p & %new_b & %Hin & Own & HghoC)"; [gsp_solve_mask..| | |].
    { iApply (proph_obs_impl with "Obs"). intros π [Hex _]. exact Hex. }
    { iNext. by rewrite big_sepM_singleton. }
    destruct Hin as (new_s & -> & Hin).
    iApply wp_ghost_op. iIntros "!> !>". rewrite big_sepM_singleton.
    iExists -[(γ, new_p); new_s].
    iSplitL; last first.
    { iApply (proph_obs_impl with "Obs"). intros π' (_ & Hpost). by apply Hpost. }
    iSplitL "Own"; [|iSplit; [by iApply (tracked_val_intro with "⧖ HghoC")|done]].
    by iApply (gsty_path_intro with "⧖ Sto Own").
  Qed.

  Notation "GSP_WithdrawNonDet: p1 p2" := GhostOp (at level 102, p1,p2 at level 1): expr_scope.

  (** A nondeterministic withdrawal of a stored value at [k] (e.g. an owner that does not
      know the value it moves). *)
  Lemma typed_gsp_withdraw_nondeterministic (k : K)
      (fsel : ~~𝔄 → gmap K (~~ℭ) → ~~𝔄 * gmap K (~~ℭ) * gmap K (~~ℭ))
      (p1 p2 : path) (ty : type (funₛ (𝔄 * ℭ) Propₛ)) E L I :
    typed_instr E L I +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty ty]
      (GSP_WithdrawNonDet: p1 p2) (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
      (λ post '-[(γ, p); new_pss], λ mask π,
        vsp_exchanges_nondeterministic p ∅
          (λ new_p new_b, ∃ new_s, new_b = {[ k := new_s ]} ∧ new_pss (new_p, new_s)) fsel π ∧
        ∀ new_p new_s, new_pss (new_p, new_s) → post -[(γ, new_p); new_s] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ p] [new_pss []]])
      "#LFT _ #TIME #PROPH _ _ $ $ (Hp & _ & _) #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]". inv_ptr_val Hw.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (gsp_sgho_own with "LFT G £") as "[#Sto Own]"; [apply gsp_mask_ok|].
    iPoseProof "Sto" as "(%Hγ & _)".
    iMod (gsp_exchange_nondeterministic p ∅
      (λ new_p new_b, ∃ new_s, new_b = {[ k := new_s ]} ∧ new_pss (new_p, new_s))
      fsel γ _ _ _ (⊤ ∖ ↑advN) with "PROPH Sto [] Own []")
      as "(%new_p & %new_b & %Hin & Own & HghoC)"; [gsp_solve_mask..| | |].
    { iApply (proph_obs_impl with "Obs"). intros π [Hex _]. exact Hex. }
    { iNext. by rewrite big_sepM_empty. }
    destruct Hin as (new_s & -> & Hin).
    iApply wp_ghost_op. iIntros "!> !>". rewrite big_sepM_singleton.
    iExists -[(γ, new_p); new_s].
    iSplitL; last first.
    { iApply (proph_obs_impl with "Obs"). intros π' (_ & Hpost). by apply Hpost. }
    iSplitL "Own"; [|iSplit; [by iApply (tracked_val_intro with "⧖ HghoC")|done]].
    by iApply (gsty_path_intro with "⧖ Sto Own").
  Qed.

  Notation "GSP_Settle: p" := GhostOp (at level 102, p at level 1): expr_scope.

  (** Settling: a claim (of the restored lender of a lend) is taken. *)
  Lemma typed_gsp_settle (p : path) E L I :
    typed_instr E L I +[p ◁ᵥ gty] (GSP_Settle: p) (λ v, +[v ◁ᵥ gsty])
      (λ post '-[x], λ mask π, post -[x] mask π).
  Proof using All.
    iIntros (tid post mask iκs [[γ a] []]) "_ _ _ _ _ _ $ $ (Hp & _) Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]".
    rewrite gsp_ty_gho.
    iMod (gsp_gho_sgho with "G") as "G"; [destruct gspNL_advN; set_solver|].
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, a)]. iFrame "Obs". iSplit; [|done].
    iApply (ghost_val_intro _ gsty with "⧖"); [done|]. done.
  Qed.

  Notation "GSP_Unsettle: p" := GhostOp (at level 102, p at level 1): expr_scope.

  Lemma typed_gsp_unsettle (p : path) E L I :
    typed_instr E L I +[p ◁ᵥ gsty] (GSP_Unsettle: p) (λ v, +[v ◁ᵥ gty])
      (λ post '-[x], λ mask π, post -[x] mask π).
  Proof using All.
    iIntros (tid post mask iκs [[γ a] []]) "_ _ _ _ _ _ $ $ (Hp & _) Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#⧖ G]".
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, a)]. iFrame "Obs". iSplit; [|done].
    iApply (ghost_val_intro _ gty with "⧖"); [done|]. rewrite gsp_ty_gho.
    by iApply gsp_sgho_gho.
  Qed.

  Notation "GSP_Guard: p1 p2" := (GhostRet [p1])%E (at level 102, p1,p2 at level 1): expr_scope.

  Lemma typed_gsp_guard (k : K) (p1 p2 : path) E L I κ :
    typed_instr E L I +[p1 ◁ᵥ &shr{κ} gsty; p2 ◁ᵥ ghost_ty tyC] (GSP_Guard: p1 p2)
      (λ v, +[v ◁ᵥ &shr{κ} (tracked_ty tyC)])
      (λ post '-[(l, (γ, p)); s], λ mask π, vsp_guards p {[ k := s ]} π ∧ post -[(l, s)] mask π).
  Proof using All.
    iIntros (tid post mask iκs [[l [γ p]] [s []]]) "#LFT _ #TIME #PROPH _ _ $ $ (p1 & _ & _) #Obs".
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d [-> Hw1]) "[#⧖ #Own]". inv_ptr_val Hw1.
    destruct d as [|d]; [done|].
    iDestruct "Own" as "(_ & _ & _ & (#Sto & %i & %α & %p0 & %Hp0 & #Gr & _))".
    iPoseProof "Sto" as "(%Hγ & _)". destruct Hγ as [Hγ _].
    iApply wp_fupd. wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (? ->).
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "_ #⧖S".
    wp_rec.
    have ? : (↑NllftUsr2 : coPset) ⊆ ↑NllftG by rewrite /NllftUsr2; solve_ndisj.
    have ? := prophN_sub_NllftG.
    iPoseProof (gsp_guard_reg i p0 α {[ k := s ]} γ ({[ γ ]} ∪ ↑prophN) with "PROPH Sto [Obs]")
      as "Hguard'"; [set_solver|set_solver| |].
    { iApply (proph_obs_impl with "Obs"). intros π [Hg _]. by eapply vsp_guards_mono. }
    iPoseProof (guards_later_absorb_1 with "Hguard'") as "#Hguard''".
    iPoseProof (guards_weaken_mask _ (↑NllftG) with "Hguard''") as "Hguard"; [set_solver|].
    iDestruct (guards_transitive_additive with "Gr Hguard") as "Hshr1".
    iModIntro. iExists -[(l, s)]. iSplitL; [iSplit; [|done]|].
    - iApply (ghost_shr_intro _ _ (tracked_ty tyC) with "⧖S");
        [by eapply ptr_valid_range_valid|by rewrite /ty_bsize -ty_mty_eq|by rewrite /ty_align -ty_mty_eq|done|done|].
      iApply (lguards_weaken_later with "[Hshr1]"); [|by rewrite big_sepM_singleton]. lia.
    - iApply (proph_obs_impl with "Obs"). by intros π' [_ ?].
  Qed.

  Notation "GSP_Weaken: p1 p2" := (GhostRet [p1])%E (at level 102, p1, p2 at level 1): expr_scope.

  Lemma typed_gsp_weaken κ (p1 p2 : path) (tyA : type 𝔄) E L I :
    typed_instr E L I +[p1 ◁ᵥ &shr{κ} gsty; p2 ◁ᵥ ghost_ty tyA] (GSP_Weaken: p1 p2)
      (λ v, +[v ◁ᵥ &shr{κ} gsty])
      (λ post '-[(l1, (γ, x1)); x2], λ mask π, vsp_incl x2 x1 ∧ post -[(l1, (γ, x2))] mask π).
  Proof.
    iIntros (tid post mask iκs [[l1 [γ x1]] [x2 []]]) "_ _ #TIME #PROPH _ _ $ $ (p1 & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & [%q <-] & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d [-> Hw1]) "[#⧖ #Own]". inv_ptr_val Hw1.
    destruct d as [|d]; [done|].
    iDestruct "Own" as "(%Hv & _ & _ & (#Sto & %i & %α & %p0 & [%q' %Hp0] & #Gr & #Gα))".
    wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "_ _".
    wp_rec. iExists -[(l1, (γ, x2))]. iSplitL.
    - iSplit; [|done]. iApply (gsty_shr_intro with "⧖"); [by eapply ptr_valid_range_valid|].
      iFrame "Sto". iExists i, α, p0. iFrame "Gr Gα". iPureIntro. exists (vsp_op q q').
      by rewrite vsp_associative.
    - iApply (proph_obs_impl with "Obs"). by intros π' [_ ?].
  Qed.

  Notation "GSP_BorrowMutWithShr: p0 p1 p2 p3" := (GhostRet [p1])%E
    (at level 102, p0,p1,p2,p3 at level 1): expr_scope.

  (** A unique borrow of the component at [k], out of a shared reference to the protocol
      element [ps] and a unique borrow of the lender's element [pm] (at [κ] both), given the
      lending law [vsp_lends ps pm k s (λ _, pm')] with a constant map of the lender's
      element: the final value of the lender's borrow is [(γ, pm')]. *)
  Lemma typed_gsp_borrow_mut_with_shr (k : K) κ (p0 p1 p2 p3 : path) (tyA : type 𝔄) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[p0 ◁ᵥ &shr{κ} gsty; p1 ◁ᵥ &uniq{κ} gty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
      (GSP_BorrowMutWithShr: p0 p1 p2 p3) (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
      (λ post '-[(_, (γ', ps)); bor; pm'; s], λ mask π,
        let '(_, (γ, pm), _, _, _, _) := bor in γ = γ' ∧
        vsp_lends ps pm k s (λ _, pm') π ∧
        ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
          uniq_bor_future bor π = (γ, pm') →
          uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
  Proof using All.
    iIntros (Alv tid post mask iκs
      [[l' [γ' ps]] [[[[[[l [γ pm]] ξi] d] g] ξidx] [pm' [s []]]]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p0 & p1 & _ & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(%π & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp Hp w D [-> Hw]) "[#⧖ Uniq]".
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor in Hw as [-> Hl].
    iDestruct "Uniq" as "(#Incl & %Hvv & _ & [%Hle1 %Hle2] & Body)".
    iDestruct (tctx_val_elim with "p0") as (vp' Hp' w' d' [-> Hw']) "[#⧖' #Own']".
    destruct d' as [|d']; [done|].
    iDestruct "Own'" as "(_ & _ & _ & (_ & %i & %α & %pr & %Hpr & #Gr & #Gα))".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖'"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (7 + (S d' + 1) + (S d' + 1)) with "£") as "[[£ £n] £m]";
      [rewrite /advance_credits; nia|].
    wp_rec.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (gsp_lend_uniq 𝔄_const tyC γ i pr α pm pm' k s ξi d g ξidx κ tid l ⊤ _
      (S d' + 1) (S d' + 1) with "LFT PROPH UNIQ [] Gr Gα Gκ H1 £ £n £m Body")
      as (ζi ζidx) "(#Obs2 & Body & H1)"; [set_solver| |].
    { iApply (proph_obs_impl with "Obs"). intros π' (_ & Hl' & _). by eapply vsp_lends_mono. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[(l, s, ζi, d, g, ζidx)]. iSplitR "Obs"; last first.
    { iCombine "Obs Obs2" as "Obs3". iApply (proph_obs_impl with "Obs3").
      intros π' [(_ & _ & Hpost) Ho]. apply Hpost; [done| |done].
      by rewrite /uniq_bor_future /= Ho. }
    iSplit; [|done]. rewrite tctx_val_val. iExists D. iFrame "⧖".
    iSplit. { iPureIntro. rewrite -ty_val_eq.
      by apply (proj2 (syn_val_uniq_bor (𝔄:=trackedₛ ℭ) l s ζi d g ζidx _)). }
    iFrame "Incl Body". iEval (rewrite vptr_ok_Sized).
    iSplit; [iPureIntro; by rewrite !ty_vvalid_sized_syn in Hvv |- *|].
    iSplit; [iPureIntro; rewrite /syn_align /=; apply thin_ptr_aligned_1|iPureIntro; lia].
  Qed.

  Notation "GSP_BorrowMut: p1 p2 p3" := (GhostRet [p1])%E
    (at level 102, p1,p2,p3 at level 1): expr_scope.

  (** A unique borrow of the component at [k], out of a unique borrow of the lender's
      element [pm] alone. *)
  Lemma typed_gsp_borrow_mut (k : K) κ (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I +[p1 ◁ᵥ &uniq{κ} gty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
      (GSP_BorrowMut: p1 p2 p3) (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
      (λ post '-[bor; pm'; s], λ mask π,
        let '(_, (γ, pm), _, _, _, _) := bor in
        vsp_lends vsp_unit pm k s (λ _, pm') π ∧
        ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
          uniq_bor_future bor π = (γ, pm') →
          uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
  Proof using All.
    iIntros (Alv tid post mask iκs [[[[[[l [γ pm]] ξi] d] g] ξidx] [pm' [s []]]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p1 & _ & _) #Obs".
    iDestruct (tctx_val_elim with "p1") as (vp Hp w D [-> Hw]) "[#⧖ Uniq]".
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor in Hw as [-> Hl].
    iDestruct "Uniq" as "(#Incl & %Hvv & _ & [%Hle1 %Hle2] & Body)".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 7 with "£") as "£"; [rewrite /advance_credits; nia|].
    wp_rec.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (gsp_lend_uniq_unit 𝔄_const tyC γ pm pm' k s ξi d g ξidx κ tid l ⊤ _
      with "LFT PROPH UNIQ [] Gκ H1 £ Body") as (ζi ζidx) "(#Obs2 & Body & H1)";
      [set_solver| |].
    { iApply (proph_obs_impl with "Obs"). by intros π' [? _]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[(l, s, ζi, d, g, ζidx)]. iSplitR "Obs"; last first.
    { iCombine "Obs Obs2" as "Obs3". iApply (proph_obs_impl with "Obs3").
      intros π' [(_ & Hpost) Ho]. apply Hpost; [done| |done].
      by rewrite /uniq_bor_future /= Ho. }
    iSplit; [|done]. rewrite tctx_val_val. iExists D. iFrame "⧖".
    iSplit. { iPureIntro. rewrite -ty_val_eq.
      by apply (proj2 (syn_val_uniq_bor (𝔄:=trackedₛ ℭ) l s ζi d g ζidx _)). }
    iFrame "Incl Body". iEval (rewrite vptr_ok_Sized).
    iSplit; [iPureIntro; by rewrite !ty_vvalid_sized_syn in Hvv |- *|].
    iSplit; [iPureIntro; rewrite /syn_align /=; apply thin_ptr_aligned_1|iPureIntro; lia].
  Qed.
End gsp_typing.

(** ** Lends from owned elements *)

(** The location of the unique borrows lent from owned elements without a shared element:
    the component is zero-sized, so any valid location serves. *)
Definition gsp_dangling : thin_ptr := (1%positive, 1%Z).

Lemma gsp_dangling_valid : ptr_valid_range gsp_dangling 0.
Proof.
  rewrite /ptr_valid_range /int_modulus /=. split; [lia|].
  apply (Z.lt_le_trans _ 256); [lia|]. rewrite -{1}(Z.pow_1_r 256).
  apply Z.pow_le_mono_r; [lia|]. have := PTR_SIZE_pos. lia.
Qed.

Section gsp_lent_ty.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Variable (tyC : ghost_type ℭ).

  (** The claim object of a lend of [k] at [κ] from an owned element, with the map [upd] of
      the lender's element, at the value [(γ, ζi)]: the instance and the prophecy variable of
      the new borrow ([gsp_lent_own], [typing/gsp_uniq.v]). After [κ], it is unblocked into
      the lender's element at [upd v'], where [v'] is the final value of the new borrow
      ([unblock_tctx_gsp_lent]). *)
  Program Definition gsp_lent_ty (k : K) (upd : ~~ℭ → ~~𝔄) (κ : lft) :
      type (ghostₛ (positiveₛ * positiveₛ)) :=
    ty_of_gt ({|
      gt_gho v tid := let '(γ, ζi) := v in gsp_lent_own tyC γ k upd κ ζi tid;
    |}%I : ghost_type (ghostₛ (positiveₛ * positiveₛ))).
  Next Obligation. by intros ??? [??] ??. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. solve_gt_check_triv. Qed.

  Lemma gsp_lent_ty_gho k upd κ γ ζi d g tid :
    ty_gho_own (gsp_lent_ty k upd κ) (γ, ζi) d g tid ⊣⊢ gsp_lent_own tyC γ k upd κ ζi tid.
  Proof. done. Qed.
End gsp_lent_ty.

Section gsp_lent_typing.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type} {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)} `{!gspG Σ K (~~ℭ) (~~𝔄)}.
  Variable (tyC : ghost_type ℭ).

  Local Notation gsty := (gsp_sty tyC).

  (** The ownership of a fresh unique borrow of a zero-sized component, at depth [S (S d)]. *)
  Local Lemma uniq_trk_val_intro tid v l (s : ~~ (trackedₛ ℭ)) ζi ζidx κ d :
    v = MLitV (VPtr l) → ptr_valid_range l 0 → ⧖(S d + 1) -∗
    uniq_body (tracked_ty tyC) s ζi (S d) (S d) ζidx κ tid l -∗
    tctx_elt_interp tid (v ◁ᵥ &uniq{κ} (tracked_ty tyC)) (l, s, ζi, S d, S d, ζidx).
  Proof.
    iIntros (-> Hl) "#⧖ Body". rewrite tctx_val_val. iExists (S (S d)).
    rewrite (_ : S (S d) = S d + 1); [|lia]. iFrame "⧖".
    iSplit. { iPureIntro. rewrite -ty_val_eq.
      by apply (proj2 (syn_val_uniq_bor (𝔄:=trackedₛ ℭ) l s ζi _ _ ζidx _)). }
    iSplit; [iApply lft_incl_static|]. iFrame "Body". iEval (rewrite vptr_ok_Sized).
    iSplit; [iPureIntro; by rewrite ty_vvalid_sized_syn|].
    iSplit; [iPureIntro; rewrite /syn_align /=; apply thin_ptr_aligned_1|iPureIntro; lia].
  Qed.

  Local Lemma lend_time_credits (d : nat) :
    £ (advance_credits (S d)) -∗ £ 8 ∗ £ (S d + 1) ∗ £ (S d + 1).
  Proof.
    iIntros "£". rewrite -!lc_split. iApply (lc_weaken with "£"). rewrite /advance_credits. nia.
  Qed.

  Notation "GSP_LendOwnedWithShr: p0 p1 p2" := (GhostRet [p0])%E
    (at level 102, p0,p1,p2 at level 1): expr_scope.

  (** A unique borrow of the component at [k], lent at [κ] out of a shared reference to the
      protocol element [ps] and the owned lender's element [pm], given the lending law
      [vsp_lends ps pm k s upd] with any map [upd] of the lender's element. The new borrow is
      at the location of the shared reference; [p1] becomes the claim object of the lend,
      whose value records the prophecy variable of the new borrow. *)
  Lemma typed_gsp_lend_owned_with_shr (k : K) (upd : ~~ℭ → ~~𝔄) κ (p0 p1 p2 : path) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I +[p0 ◁ᵥ &shr{κ} gsty; p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyC]
      (GSP_LendOwnedWithShr: p0 p1 p2)
      (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC); p1 ◁ᵥ gsp_lent_ty tyC k upd κ])
      (λ post '-[(l, (γ', ps)); (γ, pm); s], λ mask π,
        γ = γ' ∧ vsp_lends ps pm k s upd π ∧
        ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
          uniq_bor_thin_ptr bor' = l → post -[bor'; (γ, uniq_bor_ξi bor')] mask π).
  Proof using All.
    iIntros (Alv tid post mask iκs [[l [γ' ps]] [[γ pm] [s []]]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p0 & p1 & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(%π & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p0") as (vp0 Hp0 w0 d0 [-> Hw0]) "[#⧖0 #Own0]".
    inv_ptr_val Hw0. destruct d0 as [|d0]; [done|].
    iDestruct "Own0" as "(%Hv & _ & _ & (_ & %i & %α & %pr & %Hpr & #Gr & #Gα))".
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 G1]".
    inv_ptr_val Hw1.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p0. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt2 with "TIME"); [done|]. iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 1 with "⧗") as "[⧗ ⧗']".
    wp_rec.
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖0") as "[#⧖ £]";
      [solve_ndisj|].
    iDestruct (lend_time_credits with "£") as "(£ & £n & £m)".
    iDestruct (lc_split 1 7 with "£") as "[£1 £]".
    iMod (gsp_sgho_own with "LFT G1 £1") as "[#Sto Own]"; [set_solver|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (gsp_lend_owned tyC γ i pr α pm upd k s (S d0) (S d0) κ tid l ⊤ _
      (S d0 + 1) (S d0 + 1) with "LFT PROPH UNIQ Sto [] Gr Gα Gκ H1 [] ⧗' £ £n £m Own")
      as (ζi ζidx) "(Body & Lent & H1)"; [set_solver| | |].
    { iApply (proph_obs_impl with "Obs"). intros π' (_ & Hl' & _). by eapply vsp_lends_mono. }
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[(l, s, ζi, S d0, S d0, ζidx); (γ, ζi)].
    iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π' (_ & _ & Hpost). by apply Hpost. }
    iSplitL "Body".
    { iApply (uniq_trk_val_intro with "⧖ Body"); [done|]. by rewrite ty_vvalid_sized_syn in Hv. }
    iSplit; [|done].
    iApply (val_path_intro _ _ (gsp_lent_ty tyC k upd κ) with "⧖1 [Lent]"); [done|done|].
    by rewrite gsp_lent_ty_gho.
  Qed.

  Notation "GSP_LendOwned: p1 p2" := (GhostRet [ #(VPtr gsp_dangling) ])%E
    (at level 102, p1,p2 at level 1): expr_scope.

  (** A unique borrow of the component at [k], lent at [κ] out of the owned lender's
      element [pm] alone (at the location [gsp_dangling]). *)
  Lemma typed_gsp_lend_owned (k : K) (upd : ~~ℭ → ~~𝔄) κ (p1 p2 : path) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyC] (GSP_LendOwned: p1 p2)
      (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC); p1 ◁ᵥ gsp_lent_ty tyC k upd κ])
      (λ post '-[(γ, pm); s], λ mask π,
        vsp_lends vsp_unit pm k s upd π ∧
        ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
          post -[bor'; (γ, uniq_bor_ξi bor')] mask π).
  Proof using All.
    iIntros (Alv tid post mask iκs [[γ pm] [s []]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p1 & _ & _) #Obs".
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 G1]".
    inv_ptr_val Hw1.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt2 with "TIME"); [done|]. iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 1 with "⧗") as "[⧗ ⧗']".
    wp_rec.
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖1") as "[#⧖ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken 8 with "£") as "£"; [rewrite /advance_credits; nia|].
    iDestruct (lc_split 1 7 with "£") as "[£1 £]".
    iMod (gsp_sgho_own with "LFT G1 £1") as "[#Sto Own]"; [set_solver|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (gsp_lend_owned_unit tyC γ pm upd k s d1 d1 κ tid gsp_dangling ⊤ _
      with "LFT PROPH UNIQ Sto [] Gκ H1 [] ⧗' £ Own")
      as (ζi ζidx) "(Body & Lent & H1)"; [set_solver| | |].
    { iApply (proph_obs_impl with "Obs"). by intros π' [? _]. }
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[(gsp_dangling, s, ζi, d1, d1, ζidx); (γ, ζi)].
    iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π' (_ & Hpost). by apply Hpost. }
    iSplitL "Body".
    { rewrite tctx_val_val. iExists (S d1). rewrite (_ : S d1 = d1 + 1); [|lia].
      iFrame "⧖". iSplit. { iPureIntro. rewrite -ty_val_eq.
        apply (proj2 (syn_val_uniq_bor (𝔄:=trackedₛ ℭ) gsp_dangling s ζi _ _ ζidx _)).
        split; [done|apply gsp_dangling_valid]. }
      iSplit; [iApply lft_incl_static|]. iFrame "Body". iEval (rewrite vptr_ok_Sized).
      iSplit; [iPureIntro; rewrite ty_vvalid_sized_syn; apply gsp_dangling_valid|].
      iSplit; [iPureIntro; rewrite /syn_align /=; apply thin_ptr_aligned_1|iPureIntro; lia]. }
    iSplit; [|done].
    iApply (val_path_intro _ _ (gsp_lent_ty tyC k upd κ) with "⧖1 [Lent]"); [done|done|].
    by rewrite gsp_lent_ty_gho.
  Qed.

  (** The relation between the value [(γ, ζi)] of a claim object and the lender's element
      [(γ', p')] it is unblocked into: the same instance, and [p'] is [upd v'] for the final
      value [v'] of the new borrow [ζi]. *)
  Definition gsp_lent_rel (upd : ~~ℭ → ~~𝔄) (π : proph_asn)
      (x : ~~ (ghostₛ (positiveₛ * positiveₛ))) (x' : ~~ (ghostₛ (positiveₛ * 𝔄))) : Prop :=
    x'.1 = x.1 ∧ ∃ v' : ~~ℭ, x'.2 = upd v' ∧
      @vπ (trackedₛ ℭ) v' π = (π (uniq_prvar (v' : ~~ (trackedₛ ℭ)) x.2)).1.

  (** After [κ], the claim object of a lend at [κ] is the lender's element at the map of
      the final value of the new borrow. *)
  Lemma unblock_tctx_gsp_lent {𝔄l 𝔄l'} (k : K) (upd : ~~ℭ → ~~𝔄) κ (p : path)
      (T : tctx 𝔄l) (T' : tctx 𝔄l') E L f :
    unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ᵥ gsp_lent_ty tyC k upd κ +:: T) (p ◁ᵥ gsty +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), gsp_lent_rel upd π x x' ∧ f π xl xl').
  Proof.
    iIntros (Un G tid [[γ ζi] xl] ?) "#LFT LCNT TIME #PROPH UNIQ E L G #†κ /=[t T]".
    iDestruct (tctx_val_elim with "t") as (vp Hp w d [-> Hw]) "[#⧖ Lent]". inv_ptr_val Hw.
    rewrite gsp_lent_ty_gho.
    iMod (gsp_lent_unblock tyC with "PROPH †κ Lent") as (v') "(#Sto & Own & #Obs)";
      [set_solver|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E L G †κ T") as (d' xl') "[⧖' Upd]".
    iModIntro. iExists d', ((γ, upd v') -:: xl'). iFrame "⧖'".
    iApply (step_fupdN_wand with "Upd"). iIntros "!> >($ & $ & Obs') !>".
    iSplitR "Obs'".
    { iApply (val_path_intro _ _ gsty with "⧖"); [done|done|]. iFrame "Sto". by iLeft. }
    iCombine "Obs Obs'" as "O". iApply (proph_obs_impl with "O"). intros π [? ?].
    split; [|done]. split; [done|]. by exists v'.
  Qed.

  Notation "GSP_Unit: p" := GhostOp (at level 102, p at level 1): expr_scope.

  (** The unit element of an instance, out of a shared reference to any of its elements. *)
  Lemma typed_gsp_unit κ (p : path) E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} gsty] (GSP_Unit: p)
      (λ v, +[p ◁ᵥ &shr{κ} gsty; v ◁ᵥ gsty])
      (λ post '-[(l, (γ, a))], λ mask π, post -[(l, (γ, a)); (γ, vsp_unit)] mask π).
  Proof.
    iIntros (tid post mask iκs [[l [γ a]] []]) "_ _ _ _ _ _ $ $ (p & _) Obs".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ #Own]".
    iAssert (tctx_elt_interp tid (p ◁ᵥ &shr{κ} gsty) (l, (γ, a))) as "P".
    { by iApply (val_path_intro with "⧖ Own"). }
    inv_ptr_val Hw. destruct d as [|d]; [done|].
    iDestruct "Own" as "(_ & _ & _ & (#Sto & _))".
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(l, (γ, a)); (γ, vsp_unit)].
    iFrame "Obs P". iSplit; [|done].
    iApply (ghost_val_intro _ gsty with "⧖"); [done|]. iFrame "Sto".
    iLeft. by iApply gsp_own_unit.
  Qed.
End gsp_lent_typing.
