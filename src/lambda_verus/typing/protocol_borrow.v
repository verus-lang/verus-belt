From iris.proofmode Require Import proofmode.
From iris.algebra Require Import gmap.
From lrust.typing Require Import lft_contexts.
From lrust.typing Require Import type programs ghost tracked value_ctx own shr_bor uniq_bor uniq_util
  bytes_layout.
From guarding Require Import guard tactics guard_later_pers.
From lrust.typing Require Import ra proph_protocol protocol.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Unique borrows of stored components of a storage protocol

[typed_sp_borrow_mut] turns a unique borrow [&uniq{κ}] of a protocol element [p] into a
unique borrow [&uniq{κ}] of the component [s] stored at a key [k]. The borrow of [p] is
replaced by the new borrow ([uniq_body_transform_dep]):
- at the start, [s] is withdrawn from the protocol, and the element becomes [lent]
  ([vsp_withdraws p lent {[k := s]}]);
- when the new borrow comes back with a final value [s'], [s'] is deposited, and the
  element becomes [upd s'] ([vsp_deposits lent {[k := s']} (upd s')]): the final value of
  the old borrow is [(γ, upd s')].

The element [lent] records in the protocol that [k] is lent: since [k] is not in the store
while it is lent, a guard or a withdrawal of [k] can be refuted by the relation of the
protocol. The map [upd] need not be injective; [updπ] is [upd] on the prophetic values of
the stored type (the commutation premise).

[typed_sp_borrow_mut_with_shr] also takes a shared reference to a protocol element [p_s],
used as an extra guard for the withdrawal only (the deposit law holds without [p_s]). *)

Implicit Type 𝔄 𝔅: syn_type.

Section StorageProtocol_borrow.
  Context `{!typeG Σ}.
  Context {𝔄 ℭ : syn_type}.
  Context {K : Type} `{Countable K}.
  Context `{SP: !VerusSP K (~~ℭ) (~~𝔄)}.
  Context `{G𝔄: !inG Σ (authUR (vra_carUR (vsp_vra K (~~ℭ) (~~𝔄))))}.
  Hypothesis (𝔄_const  : ∀ (x : ~~𝔄) π1 π2 , @vπ 𝔄 x π1 = @vπ 𝔄 x π2).
  Variable (tyC : ghost_type ℭ).

  Local Notation srty := (storage_resource_ty 𝔄_const tyC).

  (** The bytes of a zero-sized value of alignment 1. *)
  Local Lemma rbytes_zst {𝔅} `{!Sized 𝔅} (ty: type 𝔅) x l :
    ty_bsize ty = 0 → ty_align ty = 1 → is_Some (ty.(ty_val) x) → ⊢ rbytes ty x l.
  Proof. intros. rewrite rbytes_sized /cbytes bytes_own_zst_true //. Qed.

  Local Lemma rbytes_tracked c l : ⊢ rbytes (tracked_ty tyC) c l.
  Proof.
    apply rbytes_zst; [by rewrite /ty_bsize -ty_mty_eq|by rewrite /ty_align -ty_mty_eq|by eexists].
  Qed.

  Local Lemma vbytes_frz_sr x l : ⊢ vbytes_frz srty l x [].
  Proof.
    iApply (vbytes_own_zst srty _ x); [by rewrite ty_vsize_sized /ty_bsize -ty_mty_eq|].
    iApply (rbytes_zst srty x l); [by rewrite /ty_bsize -ty_mty_eq|by rewrite /ty_align -ty_mty_eq|by eexists].
  Qed.

  (** Replacing the body of a unique borrow of a protocol element [(γ, p)] by the body of a
      unique borrow of the stored component [s], given the withdrawal [step] (which may use
      a guard for [κ]) and the deposit law for the final values. *)
  Local Lemma sp_borrow_body (k : K) (upd : ~~ℭ → ~~𝔄) (updπ : ℭ → ~~𝔄)
      γ (p lent : ~~𝔄) (s : ~~ℭ) d g ξi ξidx κ tid l E G :
    (∀ v π, upd v = updπ (vπ v π)) →
    Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ κ ⊑ ty_lft srty -∗
    ⟨π, ∀ s', vsp_deposits lent {[k := s']} (upd s') π⟩ -∗
    (∀ G', ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗
      ⌜{[γ]} ⊆ (↑NllftG ∖ ↑prophN : coPset)⌝ -∗ sp_sto γ (λ _ c, tyC.(gt_gho) c tid) -∗
      sp_own γ p ={E}=∗ G' ∗ sp_own γ lent ∗ ▷ tyC.(gt_gho) s tid) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £1 -∗
    uniq_body srty (γ, p) ξi d g ξidx κ tid l ={E}=∗ ∃ ζi ζidx,
      ⟨π, (π (uniq_prvar ((γ, p) : ~~ (ghostₛ (positiveₛ * 𝔄))) ξi)).1 =
        (γ, updπ ((π (uniq_prvar (s : ~~ (trackedₛ ℭ)) ζi)).1))⟩ ∗
      uniq_body (tracked_ty tyC) s ζi d g ζidx κ tid l ∗ G.
  Proof.
    iIntros (Hupd ? HE) "#LFT #PROPH #UNIQ #Incl #Obs step #Gκ G £ Body".
    set fv := λ y : ~~ (trackedₛ ℭ), ((γ, upd y) : ~~ (ghostₛ (positiveₛ * 𝔄))).
    set fp := λ c : (trackedₛ ℭ), ((γ, updπ c) : (ghostₛ (positiveₛ * 𝔄))).
    iMod (uniq_body_transform_dep srty (tracked_ty tyC) (γ, p) s d g ξi ξidx κ tid l l E G
      fv fp (λ _, []) (λ d g, (d, g)) (λ w' w, ⌜w = w'⌝)%I
      with "LFT PROPH UNIQ [] [step £] Gκ G Body") as (ζi ζidx) "(#Obs2 & _ & Body & G)";
      [done|by intros ????|iApply guards_refl| |].
    { iIntros (G' ?) "#G'κ G' P".
      iMod (uniq_payload_force with "[] G' £ P") as "(G' & #⧖' & Gho & _)";
        [rewrite /lazyE; solve_ndisj| |].
      { iApply (guards_transitive with "G'κ Incl"). }
      iDestruct "Gho" as "(%Hγ & #Hsto & Hown)".
      iMod ("step" with "[//] G'κ G' [//] Hsto Hown") as "($ & Hown & HghoC)".
      iModIntro. iSplitL "HghoC".
      { iApply (uniq_payload_intro_later (tracked_ty tyC) tid l s d g). iNext. iFrame "⧖' HghoC".
        iApply rbytes_tracked. }
      iSplitR; [by iIntros (??) "$"|]. iSplitR.
      - iIntros (w' fbs') "(%y & %Hy & _ & _)". iModIntro. iExists w'. iSplitL; [|done].
        iExists (γ, p). iSplit; [iPureIntro; by rewrite -Hy|]. iSplit; [done|].
        iApply vbytes_frz_sr.
      - iIntros (y1 d1 g1 w' w Hy1 _) "-> Gho". simpl.
        have ? : ↑NllftG ⊆ lazyE by rewrite /lazyE; solve_ndisj.
        have ? : ↑prophN ⊆ lazyE by rewrite /lazyE; solve_ndisj.
        iMod (sp_deposit lent (upd y1) {[k := y1]} γ _ lazyE with "PROPH Hsto [] Hown [Gho]")
          as "Hown"; [set_solver|set_solver| | |].
        { iApply (proph_obs_impl with "Obs"). by intros π Hd. }
        { iNext. by rewrite big_sepM_singleton. }
        iModIntro. iSplit; [iPureIntro; by rewrite -Hy1|].
        iSplit; [iPureIntro; intros π; by rewrite /fv /fp /= (Hupd y1 π)|].
        iSplit; [iPureIntro; exists (λ _, vπ y1 inhabitant); intros π; apply (gt_const _ tyC)|].
        by iFrame "Hsto Hown". }
    iModIntro. iExists ζi, ζidx. iFrame "Body G". done.
  Qed.

  Notation "SP_BorrowMut: p1 p2 p3" := (GhostRet [p1])%E
    (at level 102, p1,p2,p3 at level 1): expr_scope.

  Lemma typed_sp_borrow_mut (k : K) (upd : ~~ℭ → ~~𝔄) (updπ : ℭ → ~~𝔄) κ (p1 p2 p3 : path)
      (tyA : type 𝔄) E L I :
    (∀ v π, upd v = updπ (vπ v π)) → lctx_lft_alive E L κ →
    typed_instr E L I +[p1 ◁ᵥ &uniq{κ} srty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
      (SP_BorrowMut: p1 p2 p3) (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
      (λ post '-[bor; lent; s], λ mask π, let '(_, (γ, p), _, _, _, _) := bor in
        vsp_withdraws p lent {[k := s]} π ∧ (∀ s', vsp_deposits lent {[k := s']} (upd s') π) ∧
        ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
          uniq_bor_future bor π = (γ, updπ (uniq_bor_future bor' π)) →
          uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
  Proof.
    iIntros (Hupd Alv tid post mask iκs [[[[[[l [γ p]] ξi] d] g] ξidx] [lent [s []]]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p1 & _ & _) #Obs".
    iDestruct (tctx_val_elim with "p1") as (vp Hp w D [-> Hw]) "[#⧖ Uniq]".
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor in Hw as [-> Hl].
    iDestruct "Uniq" as "(#Incl & %Hvv & _ & [%Hle1 %Hle2] & Body)".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    wp_rec.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (sp_borrow_body k upd updπ γ p lent s d g ξi ξidx κ tid l ⊤ _ Hupd
      with "LFT PROPH UNIQ Incl [] [] Gκ H1 £ Body") as (ζi ζidx) "(#Obs2 & Body & H1)";
      [solve_ndisj| | |].
    { iApply (proph_obs_impl with "Obs"). by intros π (_ & ? & _). }
    { iIntros (G' ?) "_ $ %Hγ #Hsto Hown".
      iMod (sp_withdraw p lent {[k := s]} γ _ ⊤ with "PROPH Hsto [] Hown")
        as "[$ Hgho]"; [set_solver|set_solver| |].
      { iApply (proph_obs_impl with "Obs"). by intros π (? & _ & _). }
      iModIntro. by rewrite big_sepM_singleton. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[(l, s, ζi, d, g, ζidx)]. iSplitR "Obs"; last first.
    { iCombine "Obs Obs2" as "Obs3". iApply (proph_obs_impl with "Obs3").
      intros π [(_ & _ & Hpost) Ho]. apply Hpost; [done| |done]. by rewrite /uniq_bor_future /= Ho. }
    iSplit; [|done]. rewrite tctx_val_val. iExists D. iFrame "⧖".
    iSplit. { iPureIntro. rewrite -ty_val_eq. by apply (proj2 (syn_val_uniq_bor (𝔄:=trackedₛ ℭ) l s ζi d g ζidx _)). }
    iFrame "Incl Body". iEval (rewrite vptr_ok_Sized).
    iSplit; [iPureIntro; by rewrite !ty_vvalid_sized_syn in Hvv |- *|].
    iSplit; [iPureIntro; rewrite /syn_align /=; apply thin_ptr_aligned_1|iPureIntro; lia].
  Qed.

  Notation "SP_BorrowMutWithShr: p1 p2 p3 p4" := (GhostRet [p1])%E
    (at level 102, p1,p2,p3,p4 at level 1): expr_scope.

  Lemma typed_sp_borrow_mut_with_shr (k : K) (upd : ~~ℭ → ~~𝔄) (updπ : ℭ → ~~𝔄) κ
      (p1 p2 p3 p4 : path) (tyA : type 𝔄) E L I :
    (∀ v π, upd v = updπ (vπ v π)) → lctx_lft_alive E L κ →
    typed_instr E L I
      +[p1 ◁ᵥ &uniq{κ} srty; p2 ◁ᵥ &shr{κ} srty; p3 ◁ᵥ ghost_ty tyA; p4 ◁ᵥ ghost_ty tyC]
      (SP_BorrowMutWithShr: p1 p2 p3 p4) (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
      (λ post '-[bor; (_, (γ', p')); lent; s], λ mask π,
        let '(_, (γ, p), _, _, _, _) := bor in γ = γ' ∧
        vsp_exchanges (vsp_op p p') ∅ (vsp_op lent p') {[k := s]} π ∧
        (∀ s', vsp_deposits lent {[k := s']} (upd s') π) ∧
        ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
          uniq_bor_future bor π = (γ, updπ (uniq_bor_future bor' π)) →
          uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
  Proof.
    iIntros (Hupd Alv tid post mask iκs
      [[[[[[l [γ p]] ξi] d] g] ξidx] [[l' [γ' p']] [lent [s []]]]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p1 & p2 & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(%π & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp Hp w D [-> Hw]) "[#⧖ Uniq]".
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor in Hw as [-> Hl].
    iDestruct "Uniq" as "(#Incl & %Hvv & _ & [%Hle1 %Hle2] & Body)".
    iDestruct (tctx_val_elim with "p2") as (vp' Hp' w' d' [-> Hw']) "[#⧖' #Own']".
    destruct d' as [|d']; [done|].
    iDestruct (ghost_shr_elim _ _ srty with "Own'") as "#Shr"; [done|]. iSimpl in "Shr".
    iDestruct (guards_weaken_rhs_sep_r with "Shr") as "Shr1".
    iDestruct (guards_weaken_rhs_sep_r with "Shr1") as "#Shr2".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖'"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + (S d' + 1)) with "£") as "[£ £s]"; [rewrite /advance_credits; nia|].
    wp_rec.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (sp_borrow_body k upd updπ γ p lent s d g ξi ξidx κ tid l ⊤ _ Hupd
      with "LFT PROPH UNIQ Incl [] [£s] Gκ H1 £ Body") as (ζi ζidx) "(#Obs2 & Body & H1)";
      [solve_ndisj| | |].
    { iApply (proph_obs_impl with "Obs"). by intros π' (_ & _ & ? & _). }
    { iIntros (G' ?) "#G'κ G' %Hγ #Hsto Hown".
      iDestruct (guards_transitive_right with "G'κ Shr2") as "Shr3".
      iMod (sp_exchange_with_extra_guard_with_later p lent p' ∅ {[k := s]} γ _ _
        ⊤ (↑NllftG) _ ltac:(set_solver) ltac:(set_solver) ltac:(set_solver) ltac:(set_solver)
        with "PROPH Hsto Shr3 [] G' Hown []") as "J".
      { iApply (proph_obs_impl with "Obs"). by intros π' (_ & ? & _). }
      { iNext. by rewrite big_sepM_empty. }
      iMod (lc_fupd_elim_laterN with "£s J") as ">($ & $ & Hgho)".
      iModIntro. by rewrite big_sepM_singleton. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[(l, s, ζi, d, g, ζidx)]. iSplitR "Obs"; last first.
    { iCombine "Obs Obs2" as "Obs3". iApply (proph_obs_impl with "Obs3").
      intros π' [(_ & _ & _ & Hpost) Ho]. apply Hpost; [done| |done].
      by rewrite /uniq_bor_future /= Ho. }
    iSplit; [|done]. rewrite tctx_val_val. iExists D. iFrame "⧖".
    iSplit. { iPureIntro. rewrite -ty_val_eq.
      by apply (proj2 (syn_val_uniq_bor (𝔄:=trackedₛ ℭ) l s ζi d g ζidx _)). }
    iFrame "Incl Body". iEval (rewrite vptr_ok_Sized).
    iSplit; [iPureIntro; by rewrite !ty_vvalid_sized_syn in Hvv |- *|].
    iSplit; [iPureIntro; rewrite /syn_align /=; apply thin_ptr_aligned_1|iPureIntro; lia].
  Qed.
End StorageProtocol_borrow.
