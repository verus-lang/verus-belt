(** * Two-phase borrows

The two-phase borrow of a place ([design_docs/two-phase-borrows.md]): the leaf [OfTy ty] at
the hole of [K] is borrowed at [α] (as [type_borrow_place_instr]: the borrow [b1], whose
inheritance stays at the hole), and the body of [b1] is at once borrowed at [κ' ⊑ α] and
shared ([uniq_body_share_tok], a lifetime-logic reborrow of [b1]). The new value is the
reservation [&rsv{α, κ'} ty] ([reserved_uniq.v]), the hole becomes reserved-blocked,
[RsvBlocked ty α κ']: both keep the shared view of the current value at [κ'] (they can be
read in the first phase). When [κ'] ends, the reservation becomes [&uniq{α} ty]
([unblock_tctx_reserved_uniq]) and the place [UniqBlocked ty α]
([unblock_tctx_vplace_rsv_deep]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own reserved_uniq.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit freeable_util place_shr place_resolve place_puniq pctx_tree pctx_retype.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section two_phase.
  Context `{!typeG Σ}.

  (** ** Creation *)

  (** A sized leaf, not the whole referent of a unique borrow (as [borrow_wp_owned]), with no
      valid sibling of the hole's field in the unions of its byte region ([PctxUExcl K]).
      The body of [b1] is assembled and shared in the continuation of the closer, where the
      token of its prophecy variable is borrowed. *)
  Lemma type_two_phase_borrow_vplace_owned {𝔅 𝔄} `{!Sized 𝔅} E L I p α κ' (K: pctx 𝔅 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (ty: type 𝔅) :
    pctx_uend K = None →
    lctx_lft_alive E L (pctx_alft K ⊓ κ') → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_incl E L κ' α → elctx_sat E L (ty_outlives_E ty α) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (&ᵘ (pctx_vexpr K p))
      (λ w, +[w ◁ᵥ &rsv{α, κ'} ty; p ◁ₗ pctx_plug K (RsvBlocked ty α κ')])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
        uniq_bor_current m1 = pctx_get K x.1 →
        post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    intros Hu Alv Inclα Inclκ' Out tid post mask iκs [x []].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    destruct x as [x₀ ζm].
    rewrite /tctx_elt_interp /borrow_uniq.
    iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed. by eapply eval_path_closed. }
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#Incl".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Inclκ' with "L E") as "#Inclκ'".
    iAssert (κ' ⊑ ty_lft ty)%I as "#Inclκ'ty".
    { iApply (llftl_incl_trans with "Inclκ' Incl"). }
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* Two steps, for credits and cumulative time receipts. *)
    wp_bind (Seq Skip Skip). wp_bind Skip. iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [set_solver|].
    iIntros "£ #⧖S". wp_let. iModIntro. wp_let. iApply wp_fupd.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖S"); [set_solver|].
    iIntros "⧗". wp_let. iModIntro. wp_let.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_alft K])%I as "#Hu".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ'])%I as "#Hκ'".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_intersect_incl_r. }
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 1) + (D + 2)) with "£")
      as "[[£a [£k £c]] £s]"; [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_xbacc K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [done|solve_ndisj|solve_pmeta|solve_lshape| |].
    { intros _ _. split; [done|]. left. split; [by apply sized|done]. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (lc_weaken (dh + 2) with "£s") as "£s"; [lia|].
    have Hm := pctx_hmode_le K 0. have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    iEval (rewrite (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite /pctx_vbcloser_gen) in "Cl".
    set mh := pctx_hmode K 0.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    have Hv : ty_vvalid ty lK y by rewrite ty_vvalid_sized ty_bsize_eq.
    iEval (simpl) in "H". iDestruct "H" as (bπ Htπ ? fbs -> Hb) "[Pt1 Gho1]".
    iDestruct (bytes_frz_length with "Pt1") as %Hfl.
    (* The address of the hole. *)
    iApply wp_fupd. wp_bind (pctx_vexpr K p).
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs ⊤ K (lty_size (OfTy ty)) G' x₀ bss p True%I with "[G'] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* The new borrow. *)
    iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    (* The bytes of the referent: a witness of the constraint of the new variable. *)
    iDestruct (bytes_frz_pbrel with "Pt1") as %Hpb.
    have Hinh := cbrel_inh_pbrel y fbs Hpb.
    iMod (ghost_var_alloc (lstate_triv y)) as (γζ) "[Ghζ Ghζ']".
    iMod (proph_loan_intro (uniq_cell_tyi y) ⊤ (uniq_cell y dh gh γζ) with "PROPH UNIQ")
      as (ζi) "Loan"; [by apply pc_cstr_uniq_inh|solve_ndisj|].
    iDestruct (proph_loan_constr with "Loan") as "[Loan #Cζ]".
    set ζ := uniq_prvar y ζi.
    rewrite proph_loan_unfold. iDestruct "Loan" as (wζ0) "[ζVo ζPc]".
    iDestruct (uniq_proph_tok with "ζVo ζPc") as "(ζVo & ζtok & ToζPc)".
    iDestruct (cumulative_time_receipt_mono (1 + (mh + S (pctx_vne K)) + 1) with "⧗") as "⧗";
      [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗ ⧗r]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗u ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗k ⧗e]".
    iMod ("Cl" $! (RsvBlocked ty α κ') (inl (PlaceGhost y ζi)) dh gh D [ζ] 1%Qp
      (fractional.half γh ∗ ∃ idx1, rsv_view κ' ty lK y ζi dh gh tid ∗
        ([†κ'] ={lazyB}=∗ uniq_body ty y ζi dh gh idx1 α tid lK))%I
      None (λ π, BT (PlaceGhostB y ζi π) (Some <$> fbs)) with "[//] [//] [//] [%] [%] [//] [//] [%] [%] [%] [//] [] ⧖ G' P [ζtok] [ζVo ToζPc Ghζ Ghζ' Pt1 Gho1 £c £s ⧗k ⧗u H2]")
      as "(Own & H1 & H2 & %idx1 & #RV & Inh2)".
    { intros ζl _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. set_solver. }
    { solve_pmeta. }
    { lia. }
    { rewrite (pctx_kind_owned K) //; split; [|by left].
      split; [left; apply hole_kcond_proph; [done|intros π; by rewrite Htπ /= Hb length_place_ghostb ?Hfl; [|exact sized]]|].
      apply hole_rpin_create; [intros; by rewrite prfn_bmask_inl|].
      intros π. rewrite bt_marks_BT; [by rewrite Htπ /= Hb|].
      by rewrite length_fmap length_place_ghostb ?Hfl; [|exact sized]. }
    { intros _. by right. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { by rewrite big_sepL_singleton. }
    { iIntros "ζtok". rewrite big_sepL_singleton.
      iDestruct ("ToζPc" with "ζtok") as "ζPc".
      iMod (proph_loan_borrow_gen_pc ⊤ α ζ (uniq_cell y dh gh γζ)
        (uniq_cellπ y fbs dh gh γζ) (uniq_gbody α ty (syn_pmeta y) tid lK)
        with "LFT UNIQ [] [ζVo ζPc] [Ghζ' Pt1 Gho1]") as (idx1) "(Tok1 & #Bor1 & Back1)";
        [solve_ndisj|iApply proph_obs_true=> π; by apply pc_cstr_cellπ
        |by rewrite proph_loan_unfold; iFrame| |].
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Ghζ'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. iFrame "Gho1".
        iSplitR "Pt1"; [|by rewrite vbytes_frz_sized].
        iApply (persistent_time_receipt_mono with "⧖"). lia. }
      (* The body of [b1], shared at [κ']. *)
      iAssert (uniq_body ty y ζi dh gh idx1 α tid lK) with "[Tok1 Ghζ ⧗u]" as "Body1".
      { iExists α, γζ. iFrame "∗#". iApply guards_refl. }
      iMod (uniq_body_share_tok ⊤ ty y ζi dh gh idx1 α κ' tid lK (fractional.half γh)
        with "LFT Inclκ' Inclκ'ty Hκ' H2 £s Body1")
        as "($ & #Pt & #Shr & #Pers & #TG & Inh2)"; [apply lazyE_subseteq; solve_ndisj|done|].
      iModIntro. iSplitR "Inh2"; last first.
      { iExists idx1. iFrame "Inh2". rewrite /rsv_view. by iFrame "Pt Shr TG". }
      rewrite (pctx_kind_owned K) // /hole_bown /= /rsv_bleaf /=. iExists (PlaceGhostB y ζi), fbs. iSplitR; [done|].
      iSplitL; last first.
      { rewrite /rsv_lview /=. by iFrame "Pt Shr". }
      iSplitR; [by iApply (uniq_constr_brelb with "Cζ")|].
      iSplitR; [iPureIntro; split; [apply place_ghost_bdep|exact sized]|].
      iSplitR; [iPureIntro; intros π; by apply length_place_ghostb, sized|].
      iSplitR; [iPureIntro; apply place_ghost_bpin|].
      iIntros "#†α".
      iMod (fupd_mask_mono with "(Back1 †α)") as "Lender"; [rewrite /lazyB; solve_ndisj|].
      iMod (lc_fupd_elim_later with "£c Lender") as (c wπc) "[Pc Body]".
      iDestruct (proph_ctrl_cstr_agree with "Cζ Pc") as "(Pc & %Eqc & _)".
      apply pc_cstr_inj in Eqc.
      iMod (uniq_lender_unblock with "LFT PROPH †α [Pc Body]") as (fv fbs') "[B Upd]".
      { iExists c, wπc. by iFrame. }
      iModIntro. iExists fv, fbs'. iSplitL "B"; [by iApply rfbytes_at_fbytes_at|].
      iApply (guarded_upd_mono with "[⧗k] Upd").
      iIntros "(%x & %d1 & %g1 & %Hx & Eqz & #⧖1 & Gho)".
      iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖1") as "#⧖1'";
        [rewrite /lazyE; solve_ndisj|].
      iModIntro. iExists d1, g1.
      iSplit; [iApply (persistent_time_receipt_mono with "⧖1'"); lia|].
      iExists x. by iFrame "Eqz Gho". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[(lK, y, ζi, dh, gh, idx1); (x₀, (pctx_vpath K, ζi) :: ζm)].
    iFrame "L I". iSplit; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ. }
    iSplitL "Inh2".
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|by eapply syn_val_uniq_bor_valid].
      iFrame "⧖ Inh2 RV". iSplit; [iApply "Incl"|]. iSplit; [done|]. iSplit; [done|].
      iPureIntro. lia. }
    iSplit; [|done]. iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p ⧗e ⧗r]"); [by apply (lty_wf_plug_leaf K (OfTy ty))|..].
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗e]") as "⧗".
      iDestruct (cumulative_time_receipt_sep with "[$⧗ $⧗r]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /=.
      destruct (pctx_vne K); lia. }
    by rewrite pctx_vrfn_blk_cons /= decide_True.
  Qed.

  (** The whole referent of the innermost unique borrow, of any type (as
      [borrow_wp_uniq]): [b1] is the reborrow of the referent of the enclosing body, whose
      prophecy variable is reserved on that of [b1] ([uniq_body_lift_reborrow]) before [b1] is
      shared, in the continuation of the closer. *)
  Lemma type_two_phase_borrow_vplace_uniq_fat {𝔅 𝔄} E L I p α κ' κ (K: pctx 𝔅 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔅) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_alft K ⊓ α ⊓ κ') → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_incl E L κ' α → elctx_sat E L (ty_outlives_E ty α) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (&ᵘ (pctx_vptr K p))
      (λ w, +[w ◁ᵥ &rsv{α, κ'} ty; p ◁ₗ pctx_plug K (RsvBlocked ty α κ')])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
        uniq_bor_current m1 = pctx_get K x.1 →
        post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    intros Hu Alv Inclα Inclκ' Out tid post mask iκs [x []].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    destruct x as [x₀ ζm].
    rewrite /tctx_elt_interp /borrow_uniq.
    iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vptr K p).
    { apply pctx_vptr_closed. by eapply eval_path_closed. }
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#Incl".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Inclκ' with "L E") as "#Inclκ'".
    iAssert (κ' ⊑ ty_lft ty)%I as "#Inclκ'ty".
    { iApply (llftl_incl_trans with "Inclκ' Incl"). }
    iDestruct (Alv with "LCNT L E") as "#Alv".
    have Hκ := pctx_uend_ulfts K κ Hu.
    (* Two steps, for credits and cumulative time receipts. *)
    wp_bind (Seq Skip Skip). wp_bind Skip. iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [set_solver|].
    iIntros "£ #⧖S". wp_let. iModIntro. wp_let. iApply wp_fupd.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖S"); [set_solver|].
    iIntros "⧗". wp_let. iModIntro. wp_let.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_alft K])%I as "#Hu".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ'])%I as "#Hκ'".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_intersect_incl_r. }
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (1 + 1) + (D + 2)) with "£")
      as "[[£a [£c1 £c2]] £s]"; [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & _) & H & P & #UI & Cl)";
      [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (lc_weaken (dh + 2) with "£s") as "£s"; [lia|].
    iEval (rewrite (pctx_kind_uniq K κ) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite ltype_own_gcp_uniq) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    set ξi := pctx_hξi K x₀.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_uend_valid K κ with "P") as %HlK; [done|].
    iDestruct (pctx_vbptrs_uend_vsized K κ with "P") as %Hvs; [done|].
    iDestruct "H" as (? idx -> [_ Hpmv]) "Body".
    have Hv: ty_vvalid ty lK y by apply ty_vvalid_intro_vbsize.
    (* The pointer to the hole. *)
    iApply wp_fupd. wp_bind (pctx_vptr K p).
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vfbptrs ⊤ K κ (lty_size (OfTy ty)) G' x₀ bss p True%I with "[G'] P"); [solve_ndisj|done|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* The reborrow [b1], and the token of its prophecy variable. *)
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    iDestruct (cumulative_time_receipt_mono (1 + S (pctx_vne K) + 1) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗ ⧗r]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗u ⧗e]".
    iAssert (α ⊑ κ)%I as "#Iακ".
    { iApply (llftl_incl_trans with "Inclα"). iApply pctx_blft_incl; [apply pctx_no_shr_holds|done]. }
    iAssert (⧖(S dh `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (uniq_body_lift_reborrow κ ξi α ty y dh gh tid lK (fractional.half γh)
      with "LFT PROPH UNIQ Hα Iακ Incl ⧖h H2 £c1 £c2 [Body]")
      as (ζi γζ) "(#Obsζ & Ghζ & ζtok & Lift)".
    { iExists y, idx. by iFrame "Body". }
    set ζ := uniq_prvar y ζi.
    iMod ("Cl" $! (RsvBlocked ty α κ') (inl (PlaceGhost y ζi)) dh gh D [ζ] 1%Qp
      (∃ idx1, fractional.half γh ∗ rsv_view κ' ty lK y ζi dh gh tid ∗
        ([†κ'] ={lazyB}=∗ uniq_body ty y ζi dh gh idx1 α tid lK))%I
      None tπh with "[//] [//] [//] [%] [%] [//] [//] [%] [%] [%] [] [] ⧖ G' P [ζtok] [Lift Ghζ ⧗u £s]")
      as "(Own & H1 & %idx1 & H2 & #RV & Inh2)".
    { intros ζl _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. set_solver. }
    { solve_pmeta. }
    { lia. }
    { done. }
    { intros Hx. by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx. }
    { iApply (proph_obs_impl with "Obsζ")=> π Hπ. rewrite !prfn_den_inl /=.
      by rewrite sem_pmeta_vπ. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { by rewrite big_sepL_singleton. }
    { iIntros "ζtok". rewrite big_sepL_singleton.
      iMod ("Lift" with "ζtok") as "(Hole & H2 & %idx1 & Tok1 & #Bor1)".
      (* The body of [b1], shared at [κ']: the variable of the borrow is reserved on its
         variable already. *)
      iAssert (uniq_body ty y ζi dh gh idx1 α tid lK) with "[Ghζ Tok1 ⧗u]" as "Body1".
      { iExists α, γζ. iFrame "∗#". iApply guards_refl. }
      iMod (uniq_body_share_tok ⊤ ty y ζi dh gh idx1 α κ' tid lK (fractional.half γh)
        with "LFT Inclκ' Inclκ'ty Hκ' H2 £s Body1")
        as "(H2 & #Pt & #Shr & #Pers & #TG & Inh)"; [apply lazyE_subseteq; solve_ndisj|done|].
      iModIntro. iSplitL "Hole".
      { rewrite ltype_own_gcp_uniq ltype_own_uniq_iv /=. iSplitL "Hole"; [iExact "Hole"|].
        rewrite /rsv_lview /=. by iFrame "Pt Shr". }
      iExists idx1. iFrame "H2 Inh". rewrite /rsv_view. by iFrame "Pt Shr TG". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[(lK, y, ζi, dh, gh, idx1); (x₀, (pctx_vpath K, ζi) :: ζm)].
    iFrame "L I". iSplit; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ. }
    iSplitL "Inh2".
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq. apply syn_val_uniq_bor_gen. split; [done|].
        have := ptr_val_vvalid ty lK y Hv. rewrite /ptr_val.
        case_decide; [|done]. case_match; [done|]. case_decide; [|done]. naive_solver. }
      iFrame "⧖ Inh2 RV". iSplit; [iApply "Incl"|]. iSplit; [done|]. iSplit; [done|].
      iPureIntro. lia. }
    iSplit; [|done]. iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p ⧗e ⧗r]"); [by apply (lty_wf_plug_leaf K (OfTy ty))|..].
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗e]") as "⧗".
      iDestruct (cumulative_time_receipt_sep with "[$⧗ $⧗r]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /=.
      destruct (pctx_vne K); lia. }
    by rewrite pctx_vrfn_blk_cons /= decide_True.
  Qed.

  (** A leaf at a fat position on a tail path below the last pointer step (as
      [borrow_wp_fat]), with [PctxUExcl K]. *)
  Lemma type_two_phase_borrow_vplace_fat_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      `{!PctxUExcl K} α κ' (ty: type 𝔅) :
    pctx_ltail K = true → syn_kind 𝔅 = MKLen →
    lctx_lft_alive E L (pctx_alft K ⊓ κ') → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_incl E L κ' α → elctx_sat E L (ty_outlives_E ty α) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)]
      (&ᵘ (pctx_vptr K p))
      (λ w, +[w ◁ᵥ &rsv{α, κ'} ty; p ◁ₗ pctx_plug K (RsvBlocked ty α κ')])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
        uniq_bor_current m1 = pctx_get K x.1 →
        post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    intros Ht Hk Alv Inclα Inclκ' Out tid post mask iκs [x []].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    destruct x as [x₀ ζm].
    rewrite /tctx_elt_interp /borrow_uniq.
    iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] p by eapply eval_path_closed.
    have ?: Closed [] (pctx_vptr K p) by apply pctx_vptr_closed.
    have Hfat := pctx_ltail_vfat K Ht.
    have Hu := pctx_ltail_uend K Ht.
    set y := pctx_get K x₀.
    iDestruct (vroot_own_vrmeta_valid K with "Own") as %Hpmv; [solve_hnsl|done|solve_pmeta|].
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#Incl".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Inclκ' with "L E") as "#Inclκ'".
    iAssert (κ' ⊑ ty_lft ty)%I as "#Inclκ'ty".
    { iApply (llftl_incl_trans with "Inclκ' Incl"). }
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* Two steps, for credits and cumulative time receipts. *)
    wp_bind (Seq Skip Skip). wp_bind Skip. iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [set_solver|].
    iIntros "£ #⧖S". wp_let. iModIntro. wp_let. iApply wp_fupd.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖S"); [set_solver|].
    iIntros "⧗". wp_let. iModIntro. wp_let.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_alft K])%I as "#Hu".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ'])%I as "#Hκ'".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_intersect_incl_r. }
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 1) + (D + 2)) with "£")
      as "[[£a [£k £c]] £s]"; [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & _) & H & P & #UI & Cl)";
      [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (lc_weaken (dh + 2) with "£s") as "£s"; [lia|].
    have Hm := pctx_hmode_le K 0.
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    iEval (rewrite /pctx_vbacc_res Hfat (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite /pctx_vbcloser_gen Hfat (pctx_kind_owned K) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    set mh := pctx_hmode K 0.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_ltail_valid K with "P") as %[HlK Hpmy]; [done|done|].
    iEval (simpl) in "H". iDestruct "H" as (bπ Htπ ? fbs -> ? Hb) "[Pt1 Gho1]".
    iDestruct (vbytes_frz_vsize with "Pt1") as %Hsz.
    iDestruct (vbytes_frz_length with "Pt1") as %Hfl.
    have Hv: ty_vvalid ty lK y by apply fat_vvalid.
    (* The fat pointer to the hole. *)
    iApply wp_fupd. wp_bind (pctx_vptr K p).
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vlfbptrs ⊤ K (lty_size (OfTy ty)) x₀ bss p G' with "G' P");
        [solve_ndisj|done|done|by eapply pctx_mok_of_wf|done]. }
    iIntros (w) "(-> & G' & P)".
    (* The new borrow. *)
    iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    (* The bytes of the referent: a witness of the constraint of the new variable. *)
    iDestruct (vbytes_frz_pbrel with "Pt1") as %Hpb.
    have Hinh := cbrel_inh_pbrel y fbs Hpb.
    iMod (ghost_var_alloc (lstate_triv y)) as (γζ) "[Ghζ Ghζ']".
    iMod (proph_loan_intro (uniq_cell_tyi y) ⊤ (uniq_cell y dh gh γζ) with "PROPH UNIQ")
      as (ζi) "Loan"; [by apply pc_cstr_uniq_inh|solve_ndisj|].
    iDestruct (proph_loan_constr with "Loan") as "[Loan #Cζ]".
    set ζ := uniq_prvar y ζi.
    rewrite proph_loan_unfold. iDestruct "Loan" as (wζ0) "[ζVo ζPc]".
    iDestruct (uniq_proph_tok with "ζVo ζPc") as "(ζVo & ζtok & ToζPc)".
    iDestruct (cumulative_time_receipt_mono (1 + (mh + S (pctx_vne K)) + 1) with "⧗") as "⧗";
      [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗ ⧗r]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗u ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗k ⧗e]".
    iMod ("Cl" $! (RsvBlocked ty α κ') (inl (PlaceGhost y ζi)) dh gh D [ζ] 1%Qp
      (fractional.half γh ∗ ∃ idx1, rsv_view κ' ty lK y ζi dh gh tid ∗
        ([†κ'] ={lazyB}=∗ uniq_body ty y ζi dh gh idx1 α tid lK))%I
      None (λ π, BT (PlaceGhostB y ζi π) (Some <$> fbs)) with "[//] [//] [//] [%] [%] [//] [//] [%] [%] [%] [] [] ⧖ G' P [ζtok] [ζVo ToζPc Ghζ Ghζ' Pt1 Gho1 £c £s ⧗k ⧗u H2]")
      as "(Own & H1 & H2 & %idx1 & #RV & Inh2)".
    { intros ζl _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. set_solver. }
    { solve_pmeta. }
    { simpl in *. lia. }
    { split; [|by left]. split; [left; apply hole_kcond_proph; [done|intros π; by rewrite Htπ /= Hb length_place_ghostb_v Hfl Hsz]|].
      apply hole_rpin_create; [intros; by rewrite prfn_bmask_inl|].
      intros π. rewrite bt_marks_BT; [by rewrite Htπ /= Hb|].
      by rewrite length_fmap length_place_ghostb_v Hfl Hsz. }
    { intros Hx. by rewrite (pctx_ltail_xseen K Ht) in Hx. }
    { iDestruct (proph_constr_obs with "Cζ") as "Oζ".
      iApply (proph_obs_impl with "Oζ")=> π Hπ. rewrite !prfn_den_inl /= sem_pmeta_vπ.
      exact (proj1 Hπ). }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { by rewrite big_sepL_singleton. }
    { iIntros "ζtok". rewrite big_sepL_singleton.
      iDestruct ("ToζPc" with "ζtok") as "ζPc".
      iMod (proph_loan_borrow_gen_pc ⊤ α ζ (uniq_cell y dh gh γζ)
        (uniq_cellπ y fbs dh gh γζ) (uniq_gbody α ty (syn_pmeta y) tid lK)
        with "LFT UNIQ [] [ζVo ζPc] [Ghζ' Pt1 Gho1]") as (idx1) "(Tok1 & #Bor1 & Back1)";
        [solve_ndisj|iApply proph_obs_true=> π; by apply pc_cstr_cellπ
        |by rewrite proph_loan_unfold; iFrame| |].
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Ghζ'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. iFrame "Gho1 Pt1".
        iApply (persistent_time_receipt_mono with "⧖"). lia. }
      (* The body of [b1], shared at [κ']. *)
      iAssert (uniq_body ty y ζi dh gh idx1 α tid lK) with "[Tok1 Ghζ ⧗u]" as "Body1".
      { iExists α, γζ. iFrame "∗#". iApply guards_refl. }
      iMod (uniq_body_share_tok ⊤ ty y ζi dh gh idx1 α κ' tid lK (fractional.half γh)
        with "LFT Inclκ' Inclκ'ty Hκ' H2 £s Body1")
        as "($ & #Pt & #Shr & #Pers & #TG & Inh2)"; [apply lazyE_subseteq; solve_ndisj|done|].
      iModIntro. iSplitR "Inh2"; last first.
      { iExists idx1. iFrame "Inh2". rewrite /rsv_view. by iFrame "Pt Shr TG". }
      rewrite /= /rsv_bleaf /=. iExists (PlaceGhostB y ζi), fbs. iSplitR; [done|]. iSplitL; last first.
      { rewrite /rsv_lview /=. by iFrame "Pt Shr". }
      iSplitR; [by iApply (uniq_constr_brelb with "Cζ")|].
      iSplitR; [iPureIntro; apply place_ghost_bdep|].
      iSplitR; [iPureIntro; intros π; by rewrite length_place_ghostb_v|].
      iSplitR; [iPureIntro; apply place_ghost_bpin|].
      iSplitR. { iDestruct (proph_constr_obs with "Cζ") as "Oζ".
        iApply (proph_obs_impl with "Oζ")=> π [Hπ _]. exact Hπ. }
      iIntros "#†α".
      iMod (fupd_mask_mono with "(Back1 †α)") as "Lender"; [rewrite /lazyB; solve_ndisj|].
      iMod (lc_fupd_elim_later with "£c Lender") as (c wπc) "[Pc Body]".
      iDestruct (proph_ctrl_cstr_agree with "Cζ Pc") as "(Pc & %Eqc & _)".
      apply pc_cstr_inj in Eqc.
      iMod (uniq_lender_unblock with "LFT PROPH †α [Pc Body]") as (fv fbs') "[B Upd]".
      { iExists c, wπc. by iFrame. }
      iModIntro. iExists fv, fbs'. iFrame "B".
      iApply (guarded_upd_mono with "[⧗k] Upd").
      iIntros "(%x & %d1 & %g1 & %Hx & Eqz & #⧖1 & Gho)".
      iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖1") as "#⧖1'";
        [rewrite /lazyE; solve_ndisj|].
      iModIntro. iExists d1, g1.
      iSplit; [iApply (persistent_time_receipt_mono with "⧖1'"); lia|].
      iExists x. by iFrame "Eqz Gho". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[(lK, y, ζi, dh, gh, idx1); (x₀, (pctx_vpath K, ζi) :: ζm)].
    iFrame "L I". iSplit; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ. }
    iSplitL "Inh2".
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq. apply syn_val_uniq_bor_gen. split; [done|].
        have := ptr_val_vvalid ty lK y Hv. rewrite /ptr_val.
        case_decide; [|done]. case_match; [done|]. case_decide; [|done]. naive_solver. }
      iFrame "⧖ Inh2 RV". iSplit; [iApply "Incl"|]. iSplit; [done|]. iSplit; [done|].
      iPureIntro. lia. }
    iSplit; [|done]. iExists _. iSplit; [done|].
    iApply (vplace_own_close K (RsvBlocked ty α κ') with "⧖ [⧗p ⧗e ⧗r]"); [by apply (lty_wf_plug_leaf K (OfTy ty))|..].
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗e]") as "⧗".
      iDestruct (cumulative_time_receipt_sep with "[$⧗ $⧗r]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /= ?lty_num_receipts_plug /=.
      destruct (pctx_vne K); lia. }
    rewrite pctx_vrfn_blk_cons /= decide_True; [|done]. iExact "Own".
  Qed.

  (** The two-phase borrow, at every position of [type_borrow_place_instr] ([pctx_uniq_bor_ok]): the
      same program and the same specification, with a reservation at [κ' ⊑ α] (alive) and a
      reserved-blocked place. *)
  Lemma type_two_phase_borrow_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} α κ' (ty: type 𝔅) :
    pctx_uniq_bor_ok K →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_incl E L κ' α →
    lctx_lft_alive E L (pctx_alft K ⊓ pctx_balv K α ⊓ κ') →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (&ᵘ (pctx_vptr K p))
      (λ w, +[w ◁ᵥ &rsv{α, κ'} ty; p ◁ₗ pctx_plug K (RsvBlocked ty α κ')])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
        uniq_bor_current m1 = pctx_get K x.1 →
        post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    intros Hok Out Incl Inclκ' Alv. rewrite /pctx_balv in Alv.
    have ? : PctxUExcl K by apply pctx_uniq_bor_ok_uexcl.
    apply pctx_uniq_bor_ok_spec in Hok.
    have Alv' : pctx_uend K = None → lctx_lft_alive E L (pctx_alft K ⊓ κ').
    { intros Hn. rewrite Hn in Alv. eapply lctx_lft_alive_incl; [exact Alv|].
      apply lctx_lft_incl_intersect.
      - by apply lctx_lft_incl_intersect_l, lctx_lft_incl_intersect_l, lctx_lft_incl_refl.
      - by apply lctx_lft_incl_intersect_r, lctx_lft_incl_refl. }
    destruct (syn_sized 𝔅) eqn:Hs.
    - have ?: Sized 𝔅 by rewrite /Sized Hs.
      destruct (pctx_uend K) as [κ|] eqn:Hu.
      + try rewrite Hu in Alv.
        by apply (type_two_phase_borrow_vplace_uniq_fat _ _ _ _ α κ' κ K).
      + rewrite pctx_vptr_sized. apply (type_two_phase_borrow_vplace_owned _ _ _ _ α κ' K); auto.
    - destruct Hok as [Hok|[[κ Hu]|[Hk Ht]]]; [done| |].
      + try rewrite Hu in Alv.
        by apply (type_two_phase_borrow_vplace_uniq_fat E L I p α κ' κ K ty).
      + apply (type_two_phase_borrow_vplace_fat_instr E L I p K α κ' ty); try done.
        apply Alv'. by apply pctx_ltail_uend.
  Qed.

  (** ** The end of the first phase: the place side

      A reserved-blocked leaf is a blocked leaf next to a persistent view: forgetting the view
      gives the blocked leaf, at any position and in either mode. *)
  Lemma rsv_blocked_weaken_vown v k {𝔄} (ty: type 𝔄) α κ' r d g tid l :
    ltype_vown v k (RsvBlocked ty α κ') r d g tid l ⊢ ltype_vown v k (UniqBlocked ty α) r d g tid l.
  Proof.
    destruct r as [lr|]; [|by destruct v, k].
    destruct v, k; rewrite /ltype_vown /= /gleaf_own /leaf_own /rleaf_owned_s /leaf_owned_s
      /leaf_uniq /leaf_owned /=; by iIntros "[$ _]".
  Qed.

  (** The tree of the blocked leaf has the bytes of the tree of the reserved leaf, without the
      kid of its current bytes. *)
  Lemma rsv_blocked_weaken_hbown {iv: bool} bk v k {𝔄} (ty: type 𝔄) α κ' r tπ d g tid l :
    hole_bown bk false v iv (RsvBlocked ty α κ') k (lty_pat (RsvBlocked ty α κ')) r tπ d g tid l ⊢
    ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)⌝ ∗
      ⌜∀ π, bt_marks (tπ' π) = replicate (length (bt_bytes (tπ' π))) None⌝ ∗
      hole_bown bk false v iv (UniqBlocked ty α) k (lty_pat (UniqBlocked ty α)) r tπ' d g tid l.
  Proof.
    destruct k; last first.
    { iIntros "H". iExists (λ π, bt_leaf (bt_bytes (tπ π))). iSplit; [done|].
      iSplit; [iPureIntro; intros π; by rewrite bt_marks_leaf|]. by iApply rsv_blocked_weaken_vown. }
    destruct r as [lr|]; [|by destruct v; iIntros "(% & % & _ & [])"].
    destruct v; rewrite /hole_bown /= /rsv_bleaf /bleaf /rleaf_bown /leaf_bownb /=;
      iIntros "(%bπ & %cur & %Ht & [B _])"; iExists (λ π, bt_leaf (bπ π));
      (iSplit; [iPureIntro; intros π; by rewrite Ht|]);
      (iSplit; [iPureIntro; intros π; by rewrite bt_marks_leaf|]); iExists bπ; by iFrame.
  Qed.

  (** When [κ'] ends, the reserved-blocked leaf at the hole of [K] becomes [UniqBlocked ty α], at
      the same refinement (the current value as witness, the final value of [b1] in the
      blocking map). The pattern of the hole changes (with the same blocked lifetimes): the
      enclosing bodies are opened, with the credits of the extra receipt of the reserved leaf
      ([lty_num_receipts]). *)
  Lemma unblock_tctx_vplace_rsv_deep {𝔅 𝔄 𝔄l 𝔄l'} p α κ' (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (ty: type 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    lctx_lft_alive E L (pctx_alft K) → lctx_lft_incl E L α (pctx_blft K) →
    unblock_tctx E L κ' T T' f →
    unblock_tctx E L κ' (p ◁ₗ pctx_plug K (RsvBlocked ty α κ') +:: T)
      (p ◁ₗ pctx_plug K (UniqBlocked ty α) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (Alv Inclα Un G tid [x xl] ?)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ' /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    rewrite (lty_vnrc_plug K (RsvBlocked ty α κ')) /=.
    rewrite (_: ∀ a e, a + S (e + match e with 0 => 0 | S _ => 1 end) =
      (a + S e) + match e with 0 => 0 | S _ => 1 end); [|intros a []; lia].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iDestruct (Inclα with "L1 E") as "#Inclα".
    iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †κ' T") as (dT xl') "[#⧖T ToT']".
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_alft K])%I as "#Hu".
     { iApply (guards_transitive with "GhT Lα"). }
    (* The credits for the access: none below no unique borrow, otherwise from the receipt. *)
    iAssert (|={⊤}=> £(pctx_vacc_cred K D))%I with "[⧗]" as ">£a".
    { destruct (pctx_vne K) as [|ne'] eqn:Hne.
      - rewrite /pctx_vacc_cred (pctx_vne_ulfts K Hne). iApply lc_zero.
      - iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖0") as "[_ £]";
          [solve_ndisj|].
        iModIntro. iApply (lc_weaken with "£"). have := pctx_vacc_cred_le K D.
        rewrite /advance_credits. nia. }
    iMod (vroot_bacc_gen K (RsvBlocked ty α κ') with "LFT PROPH UNIQ Hu GP £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite /pctx_vbcloser_gen) in "Cl".
    iDestruct (rsv_blocked_weaken_hbown with "Hb") as (tπh' Htb Htm) "Hb".
    iMod ("Cl" $! (UniqBlocked ty α) (lty_rfn (UniqBlocked ty α) (pctx_get K x₀) ζm (pctx_vpath K))
      dh gh D [] 1%Qp True%I None tπh'
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [] [] ⧖0 G' P [] [Hb]") as "(Own & GP & _)".
    { intros ??. by rewrite app_nil_r. }
    { done. }
    { done. }
    { lia. }
    { destruct (pctx_kind K (Owned 0) x₀); [split; [split; [right; split; [done|]; split; [done|done]|by apply hole_rpin_nomarks]|right; split; [done|split; done]]|done]. }
    { by intros _. }
    { by iApply proph_obs_true. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. iExact "Hb". }
    iModIntro. iExists dT, ((x₀, ζm) -:: xl'). iSplitR; [done|].
    iApply (step_fupd_wand with "ToT'"). iIntros "ToT'".
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iFrame "T'". iSplitR "Obs'".
    { iExists _. iSplit; [done|].
      iApply (vplace_own_close with "⧖0 [⧗r]");
        [by apply (lty_wf_plug_leaf K (RsvBlocked ty α κ'))| |done].
      rewrite (lty_vnrc_plug K (UniqBlocked ty α)) /=. iExact "⧗r". }
    iApply (proph_obs_impl with "Obs'")=> π Hf. by split.
  Qed.

  Lemma unblock_tctx_oplace_rsv_deep {𝔅 𝔄 𝔄l 𝔄l'} p n α κ' (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      (ty: type 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    lctx_lft_alive E L (pctx_alft K) → lctx_lft_incl E L α (pctx_blft K) →
    unblock_tctx E L κ' T T' f →
    unblock_tctx E L κ' (p ◁ₗown{n} pctx_plug K (RsvBlocked ty α κ') +:: T)
      (p ◁ₗown{n} pctx_plug K (UniqBlocked ty α) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof. intros. by apply (unblock_tctx_vplace_rsv_deep _ _ _ (POwn n K)). Qed.

End two_phase.
