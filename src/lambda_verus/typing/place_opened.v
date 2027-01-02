(** * Opened places below unique borrows ([design_docs/opened-lty-nested-plan.md])

  A subplace [lt] inside the referent of a unique borrow (or its whole referent, a leaf of any
  type) is opened ([type_open_vplace_instr]): it becomes [OpenedLty lt (lty_fold lt) κo κl],
  whose node holds the open tokens [κl] that keep [κo] alive ([lctx_lft_alive_count], the
  counts of the lifetime context go up, [L ⇝ L']); [κo] is included in every enclosing borrow
  lifetime ([pctx_blft K]). Inside, the contents are at an owned position for the lenders (a
  moved-out leaf may be there). Closing ([type_close_vplace_instr]) gives the tokens back
  ([llctx_release]).

  Both are conversions of the hole of the generic kind ([type_change_vplace_ctx_instr]: as
  [type_change_vplace_instr], with resources [Rin] taken from the lifetime context and [Rout]
  given back to it). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own place_puniq.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx place_deep
  place_write gmb_cells.
From lrust.typing Require Import pctx_tree.
From lrust.lifetime Require Import lifetime_full guarded_bor.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section opened.
  Context `{!typeG Σ}.

  (** A conversion of the hole consuming [Rin] and producing [Rout] (at byte trees and at the
      hole's backend [bkh], as [vplace_conv], with a token for [pctx_ulft K lt] only). *)
  Definition vplace_conv_r {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (f: ~~𝔅 → ~~𝔅 → Prop)
      (Rin Rout: iProp Σ) : Prop :=
    hole_xok K lt lt' f ∧
    ∀ (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Timeless G → lazyE ∪ ↑timeN ⊆ E →
      pctx_dlev K ≤ D → dh < D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt]) -∗ G -∗ Rin -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ∃ y' ζl' (q: Qp) tπh', ⌜f (pctx_get K x) y'⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' y' ζm (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' y' ζm (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' y' ζm (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' y' ζm (pctx_vpath K)) tπh' dh gh tid lh ∗ G ∗ Rout).

  (** As [type_change_vplace_instr], changing the lifetime context: [L ⊢ L1 ∗ Rin] before,
      [L1 ∗ Rout ⊢ L'] after; the blocked lifetimes of the new pattern are those of the old
      one or are included in all enclosing borrow lifetimes ([lty_blk_ok]). *)
  Lemma type_change_vplace_ctx_instr {𝔅 𝔄} E L L1 L' I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) f (Rin Rout: iProp Σ) :
    (⊢ lcnt_ctx -∗ elctx_interp E -∗ llctx_interp L -∗ llctx_interp L1 ∗ Rin) →
    (⊢ llctx_interp L1 -∗ Rout -∗ llctx_interp L') →
    lctx_lft_alive E L1 (pctx_lft K) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L1 K lt lt' →
    pctx_hnsl K → lty_wf_to (pctx_pos K) lt lt' → (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    vplace_conv_r K lt lt' f Rin Rout →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) L' I
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], λ mask π, ∀ x', x'.2 = x.2 → pctx_in K x.1 →
        (∃ y', f (pctx_get K x.1) y' ∧ x'.1 = pctx_set K x.1 y') → post -[x'] mask π).
  Proof. 
    intros HLin HLout Alv Hf Hsz Hnrc Hp Hh Hto Hfm [Hxo Hconv] tid post mask iκs [x []].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    destruct x as [x₀ ζm].
    iDestruct "T" as (v Hpv) "T". rewrite vplace_own_open.
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have Hs : lty_hok K lt' by apply lty_hok_hole_of_wf, Hto, lty_wf_plug.
    have Hok : lty_pmok lt by apply (lty_pmok_of_wf K lt Hwf).
    have Hok' : lty_pmok lt' by apply (lty_pmok_of_wf_to K lt lt' Hwf Hto).
    iDestruct (HLin with "LCNT E L") as "[L Rin]".
    iAssert (pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt'))%I as "#Mix".
    { iApply (pat_mix_of_blk_ok with "L E"); [apply pctx_no_shr_holds|done]. }
    (* Two steps, for credits and cumulative time receipts. *)
    wp_bind Skip. iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [set_solver|].
    iIntros "£ #⧖S". wp_let. iModIntro. wp_let. iApply wp_fupd.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖S"); [set_solver|].
    iIntros "⧗". wp_let.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 1)) with "£") as "[£a £c]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & #Wf) & H & P & #UI & Cl)";
      [solve_hnsl|done|solve_ndisj|by apply lty_rfn_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (cumulative_time_receipt_mono (D + 2) with "⧗") as "⧗"; [lia|].
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hhv.
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_ulft K lt])%I as "#Hul".
    { iApply (guards_transitive with "Hu"). by iApply pctx_ulft_uincl. }
    iDestruct (hole_bown_topin with "H") as %Htop.
    iMod (Hconv x₀ ζm dh gh D tid _ tπh bkh (fractional.half γh) with "LFT PROPH UNIQ TIME Wf Hul H2 Rin ⧖ £c ⧗ H")
      as (y' ζl' q tπh' Hfy) "(#Hsm & %Hrsv & %Hhok & toks & VS)"; [solve_ndisj|lia|lia|done|exact Hhv|].
    iMod ("Cl" $! lt' (lty_rfn lt' y' ζm (pctx_vpath K)) dh gh D ζl' q
      (fractional.half γh ∗ Rout)%I None tπh' with "[//] [//] [//] [//] [%] [%] [//] [%] [//] [%] Hsm [] ⧖ G' P toks [VS]")
      as "(Own & H1 & H2 & Rout)".
    { rewrite !lty_rfn_pmeta //. by apply Hfm. }
    { apply lty_rok_rfn. }
    { lia. }
    { by eapply hole_xok_rxok_seen. }
    { by iRight. }
    { iIntros "toks". iMod ("VS" with "toks") as "($ & $ & $)". done. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iDestruct (HLout with "L Rout") as "L".
    iModIntro. iExists -[(pctx_set K x₀ y', ζm)], mask. iFrame "L I". iSplit; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. apply Hπ; [done..|]. by eexists. }
    iSplit; [|done]. iExists _. iSplit; [done|].
    iApply (vplace_own_close _ _ _ _ _ _ _ (lty_wf_plug_to K lt lt' Hto Hf Hwf) with "⧖ [⧗p]");
      [iApply (cumulative_time_receipt_mono with "⧗p"); by apply lty_vnrc_plug_le|].
    by rewrite pctx_get_set // pctx_vrfn_set.
  Qed.

  Lemma typed_ctx_instr_tr_impl {𝔄l 𝔅l} E L L' I I' (T: tctx 𝔄l) e (T': val → tctx 𝔅l) tr tr' :
    (∀ post xl mask π, tr' post xl mask π → tr post xl mask π) →
    typed_ctx_instr E L I T e L' I' T' tr → typed_ctx_instr E L I T e L' I' T' tr'.
  Proof.
    iIntros (Himp Hty tid post mask iκs xl) "LFT LCNT TIME PROPH UNIQ E L I T Obs".
    iApply (Hty with "LFT LCNT TIME PROPH UNIQ E L I T"). iApply (proph_obs_impl with "Obs").
    intros π. apply Himp.
  Qed.


  (** ** Opening and closing the whole referent ([design_docs/opened-lty-nested-plan.md], §2.5)

      The leaf body of the borrow becomes a compound body whose node is the opened node, at the
      same (unstructured) refinement: the tokens are stored in the body; its leaf view is
      vacuous ([opened_leaf_contents]). The type may be unsized (the node is at a fat
      position). *)
  Lemma cpd_open_uniq {𝔄} (ty: type 𝔄) κ ξi κo κl x d g tid l E G :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ κo ⊑ κ -∗
    lft_open κo κl -∗ lft_open κo κl -∗
    ltype_own (Uniq κ ξi) (OfTy ty) (inl (PlaceIn x)) d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) (OpenedLty (OfTy ty) ty κo κl) (inl (PlaceIn x)) d g tid l ∗ G.
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk G #Inclo Tk Tk' H".
    rewrite /ltype_own /=.
    iDestruct "H" as (x' idx -> [Hpm Hpv]) "(%κp & %γ & #Incl & (Gh & Tok) & ⧗ & #Bor)".
    iMod (ghost_var_alloc (lstate_triv (𝔄:=unitₛ) ())) as (γf) "Tf".
    set node := opened_bnode true (ltype_obown true false true false (OfTy ty) 0).
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x ξi) (uniq_cell x d g γ) idx
      (uniq_gbody κp ty (syn_pmeta x) tid l) (cpd_gbody κp γf ty (syn_pmeta x) node tid l)
      with "LFT UNIQ Gk Tok Bor G") as (wπ) "[Body Close]"; [solve_ndisj|].
    iMod (uniq_gbody_triv_open_at with "Gh Body") as "(%Hw & %fbs & %Hb & Gh & Gh' & Pl)".
    iMod (ghost_var_update_halves (lstate_t (PatOpened κo κl PatLeaf) (inl (PlaceIn x)) (λ _, bt_leaf fbs))
      with "Gh Gh'") as "[Gh Gh']".
    iDestruct "Pl" as "[>Pt U]".
    iAssert ⌜thin_ptr_aligned l (ty_align ty)⌝%I as %Hal;
      [iDestruct "Pt" as "[%Hal _]"; iPureIntro; by eapply ty_align_vmty_aligned|].
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    iAssert (pat_ok κp (PatOpened κo κl PatLeaf))%I as "#Ok".
    { rewrite /pat_ok /=. iSplit; [|done]. iApply (llftl_incl_trans with "Inclo Incl"). }
    iSpecialize ("Close" $! (uniq_cell x d g γ) (λ π, (vπ x π, (wπ π).2))).
    iMod (fupd_mask_mono with "(Close [] [Gh' Pt U Tk] [])") as (idx') "(Tok & #Bor' & G)";
      [solve_ndisj| | | |].
    { iApply uniq_pc_upd; [done|]. iApply proph_obs_true=> π /=.
      rewrite sem_pmeta_vπ Hb. split; [done|apply Hpb]. }
    { iNext. iLeft. rewrite cpd_body_cell.
      iExists (PatOpened κo κl PatLeaf), (inl (PlaceIn x)), (λ _, bt_leaf fbs).
      iFrame "Gh' Ok". iSplit; [iPureIntro; intros π; by rewrite /= Hb|].
      iSplit; [iPureIntro; intros π; by rewrite prfn_den_in|].
      iSplit; [iPureIntro; by eapply prfn_bok_in|].
      iSplit.
      - iApply (guarded_upd_mono with "[Pt Tk] U"). iIntros "[$ Gho] !>".
        iExists (λ _, bt_leaf fbs). iSplit; [iPureIntro; apply bt_agree_refl|]. iFrame "Tk".
        iExists (λ _, fbs). iSplit; [done|]. iExists x, fbs. by iFrame.
      - iApply (opened_leaf_contents with "Ok Tk []"). iApply proph_obs_true=> π.
        rewrite prfn_den_in. apply Hpb. }
    { iIntros "!>" (c2 w2) "Q". iModIntro. iNext.
      iDestruct "Q" as "[Q|[_ $]]". by iApply cpd_body_leaf. }
    iMod (proph_idx_bor_gen_reserve E κ _ _ idx' [] 1%Qp with "LFT PROPH UNIQ Gk G [] Tok Bor'")
      as "(Tok & _ & $)"; [solve_ndisj|done|].
    iDestruct (cpd_state_const with "Gh") as "Gh".
    iModIntro. iSplitR "Tk'"; [|by rewrite utok_false /otoks /=; iFrame].
    iExists x, κp, γ, γf, idx', []. iFrame "∗#".
    iSplit; [iPureIntro; apply prfn_rsv_in|].
    iSplit; [iPureIntro; split_and!; [by rewrite prfn_pmeta_inl|done|done]|].
    iApply prfn_mobs_in.
  Qed.

  (** Closing: the leaf body of the borrow at the value of the contents, and the tokens. *)
  Lemma cpd_close_uniq {𝔄} (ty: type 𝔄) κ ξi κo κl x d g tid l E G :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ £1 -∗
    ltype_own (Uniq κ ξi) (OpenedLty (OfTy ty) ty κo κl) (inl (PlaceIn x)) d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) (OfTy ty) (inl (PlaceIn x)) d g tid l ∗ lft_open κo κl ∗
      lft_open κo κl ∗ G.
  Proof.
    iIntros (? HE) "#LFT #PROPH #UNIQ #Gk #Gty G £ H".
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { etrans; [|done]. rewrite /lazyE. set_solver. }
    rewrite /ltype_own /=. iDestruct "H" as "[H Tk']".
    rewrite utok_false /otoks /=. iDestruct "Tk'" as "[Tk' _]".
    iDestruct "H" as (x₀ κp γ γf idx ζl) "(#Incl & _ & %Hm & _ & Tok & [%tπ0 [Gh _]] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gk G Tok Bor") as "[Tok G]";
      [solve_ndisj|].
    have ?: Inhabited (~~𝔄) := populate x₀.
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]"; [solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Ghh Gk") as "#Gh2".
    iDestruct (guards_transitive with "Ghh Gty") as "#Hty".
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ) idx
      _ (uniq_gbody κp ty (syn_pmeta x₀) tid l)
      with "LFT UNIQ Gh2 Tok Bor H1") as (wπ) "[Body Close]"; [solve_ndisj|].
    iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (r1) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (t1) "(_ & _ & _ & _ & >Gh' & C)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & ->)%lstate_t_inj.
    iMod (lc_fupd_elim_later with "£ C") as "C".
    iDestruct (cpd_contents_guarded with "C") as "C".
    iMod (guarded_upd_run with "Hty H2 C") as "(H2 & #⧖ & %t1' & _ & N)"; [done|].
    iDestruct "N" as "[Tk (%bπl & _ & %x' & %fbs & -> & _ & %Hb & Pt & Gho)]".
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    have Hpm : syn_pmeta x = syn_pmeta x₀ by destruct Hm as [<- _]; rewrite prfn_pmeta_inl.
    iMod (ghost_var_update_halves (lstate_triv x) with "Gh Gh'") as "[Gh Gh']".
    iSpecialize ("Close" $! (uniq_cell x d g γ) (uniq_cellπ x fbs d g γ)).
    iMod (fupd_mask_mono with "(Close [] [Gh' Gho Pt] [Tf])") as (idx') "(Tok & #Bor' & H1)";
      [solve_ndisj|by iApply uniq_pc_upd_cellπ| | |].
    { rewrite -Hpm. iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Gh'"); [by intros|by intros|].
      iNext. iFrame "Pt". iApply guarded_upd_intro. by iFrame. }
    { iIntros "!>" (c2 w2) "P". iModIntro. iNext. iRight. iFrame. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iFrame "Tk Tk'". iExists x, idx'. iSplit; [done|].
    iSplit; [iPureIntro; split; [done|]; rewrite Hpm; by destruct Hm as (_ & ? & _)|].
    iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗ [Bor']").
    - rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x₀). iFrame.
    - by rewrite /uniq_persγ Hpm (uniq_idx_bor_gen_retarget _ _ x₀).
  Qed.

  (** ** Opening *)

  Lemma vplace_conv_open {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) κo κl :
    pctx_uend K = None →
    vplace_conv_r K lt (OpenedLty lt (lty_fold lt) κo κl) (=) (lft_open κo κl ∗ lft_open κo κl) True.
  Proof.
    intros Hu. split; [by intros ? ? ?? ?? -> _|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ??????) "_ _ _ _ _ _ G Tok _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
    iSplit; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ?; by rewrite app_nil_r|].
    iSplit; [iPureIntro; split; [apply hole_cond_same|apply hole_ucond_same]|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G". rewrite /= /opened_bnode. iFrame "Tok H".
  Qed.

  (** The whole referent (of any type, also unsized): [cpd_open_uniq]. *)
  Lemma vplace_conv_open_uniq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ (ty: type 𝔅) κo κl :
    pctx_uend K = Some κ →
    vplace_conv_r K (OfTy ty) (OpenedLty (OfTy ty) ty κo κl) (=)
      ((lft_open κo κl ∗ lft_open κo κl) ∗ κo ⊑ κ) True.
  Proof.
    intros Hu. split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ?? _ _ _ ?) "LFT PROPH UNIQ _ _ #Gk G [[Tok Tok'] #Incl] _ _ _ H".
    rewrite (pctx_kind_uniq K κ) //. cbn [hole_bown hole_ok]. rewrite !ltype_own_gcp_uniq.
    iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gκ".
    { iApply (guards_transitive with "Gk").
      by iApply pctx_ulft_uend. }
    iMod (cpd_open_uniq with "LFT PROPH UNIQ Gκ G Incl Tok Tok' H") as "[H G]";
      [first [done|apply _|solve_ndisj|set_solver]..|].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
    iSplit; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ?; by rewrite app_nil_r|]. iSplit; [done|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G H".
  Qed.

  (** Opening the subplace [lt] at the hole of [K], inside the referent of a unique borrow: the
      tokens of [κl], issued by the lifetime context ([L ⇝ L']), keep [κo] alive; [κo] is
      included in every enclosing borrow lifetime ([pctx_blft K]). At the whole referent of the
      innermost unique borrow ([pctx_uend K = Some κ]), [lt] is a leaf [OfTy ty] ([ty] may be
      unsized): the borrow becomes a compound body whose node holds the tokens. The value does
      not change. *)
  Lemma type_open_vplace_instr {𝔅 𝔄} E L L' I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) κo κl :
    match pctx_uend K with Some _ => lty_ofty lt = true | None => True end → pctx_hnsl K →
    lctx_lft_alive_count E L κo κl L' → lctx_lft_incl E L' κo (pctx_blft K) →
    lctx_lft_alive E L' (pctx_lft K) →
    lty_wf_to (pctx_pos K) lt (OpenedLty lt (lty_fold lt) κo κl) →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) L' I
      (const +[p ◁ₗ pctx_plug K (OpenedLty lt (lty_fold lt) κo κl)]) (λ post '-[x], post -[x]).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu; intros Hl Hh Hc Hi Alv Hto; last first.
    { eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L' L' I p K lt _ (=));
        [exact Hc|by iIntros "$ _"|exact Alv|done|done|done| |exact Hh|exact Hto|
         by intros ?? ->|by apply vplace_conv_open]].
      2: { rewrite /lty_blk_ok /=. constructor; [by right|]. apply Forall_forall=> α Hα.
           destruct (decide (α = κo)) as [->|Hne]; [by right|]. left. split; [done|].
           intros [?|?]%elem_of_cons; [done|done]. }
      intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
      by rewrite pctx_set_get. }
    destruct (lty_ofty_case lt) as [[ty ->]|Hf]; [|by rewrite Hf in Hl].
    change (lty_fold (OfTy ty)) with ty in *.
    eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L' L' I p K (OfTy ty) _ (=)
      ((lft_open κo κl ∗ lft_open κo κl) ∗ κo ⊑ κ) True%I);
      [|by iIntros "$ _"|exact Alv|done|done|done| |exact Hh|exact Hto|
       by intros ?? ->|by apply vplace_conv_open_uniq]].
    3: { apply lty_blk_ok_incl. simpl. constructor; [exact Hi|constructor]. }
    2: { iIntros "LCNT #E L". iDestruct (Hc with "LCNT E L") as "(L & $ & $)".
      iDestruct (Hi with "L") as "#Hi". iFrame "L". iApply (llftl_incl_trans with "[]");
      [by iApply ("Hi" with "E")|].
      iApply pctx_blft_incl; [apply pctx_no_shr_holds|by apply pctx_uend_ulfts]. }
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
    by rewrite pctx_set_get.
  Qed.

  (** ** Closing *)

  Lemma vplace_conv_close {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) ty κo κl :
    pctx_uend K = None →
    vplace_conv_r K (OpenedLty lt ty κo κl) lt (=) True (open_toks κl ∗ open_toks κl).
  Proof.
    intros Hu. split; [by intros ? ? ?? ?? -> _|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ??????) "_ _ _ _ _ _ G _ _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
    iSplit; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ?; by rewrite app_nil_r|].
    iSplit; [iPureIntro; split; [apply hole_cond_same|apply hole_ucond_same]|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G". iDestruct "H" as "[Tk $]".
    iDestruct (lft_open_m_false with "Tk") as "[[$ _] [$ _]]".
  Qed.

  Lemma vplace_conv_close_uniq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ (ty: type 𝔅) κo κl :
    pctx_uend K = Some κ →
    vplace_conv_r K (OpenedLty (OfTy ty) ty κo κl) (OfTy ty) (=) True (open_toks κl ∗ open_toks κl).
  Proof.
    intros Hu. split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ?? _ _ _ ?) "LFT PROPH UNIQ _ _ #Gk G _ _ £ _ H".
    rewrite (pctx_kind_uniq K κ) //. cbn [hole_bown hole_ok]. rewrite !ltype_own_gcp_uniq.
    iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gκ".
    { iApply (guards_transitive with "Gk").
      by iApply pctx_ulft_uend. }
    iAssert (G &&{↑NllftG}&&> @[ty_lft ty])%I as "#Gty".
    { iApply (guards_transitive with "Gk"). by iApply pctx_ulft_uend_fold. }
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    iMod (cpd_close_uniq with "LFT PROPH UNIQ Gκ Gty G £ H") as "(H & [Tk _] & [Tk' _] & G)";
      [first [done|apply _|solve_ndisj|set_solver]..|].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
    iSplit; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ?; by rewrite app_nil_r|]. iSplit; [done|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G H Tk Tk'".
  Qed.

  (** Closing the opened subplace [OpenedLty lt ty κo κl] to [lt], of folded type [ty]: the
      tokens go back to the lifetime context ([llctx_release]). Blocked leaves in [lt] become
      blocked leaves of the enclosing body. At the whole referent of the innermost unique
      borrow, [lt] is a leaf [OfTy ty]. *)
  Lemma type_close_vplace_instr {𝔅 𝔄} E L L' I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) ty κo κl :
    match pctx_uend K with Some _ => lty_ofty lt = true | None => True end → pctx_hnsl K →
    lty_fold lt = ty → llctx_release L κl L' →
    lctx_lft_alive E L (pctx_lft K) →
    lty_wf_to (pctx_pos K) (OpenedLty lt ty κo κl) lt →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (OpenedLty lt ty κo κl)] (Seq Skip Skip) L' I
      (const +[p ◁ₗ pctx_plug K lt]) (λ post '-[x], post -[x]).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu; intros Hl Hh Hf Hr Alv Hto; last first.
    { eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L L' I p K _ lt (=) True%I
        (open_toks κl ∗ open_toks κl));
        [iIntros "_ _ L"; by iFrame|iIntros "L [T T']"; iApply (llctx_release_sound _ _ _ Hr with "L T T'")|exact Alv|done|done|done|
         apply lty_blk_ok_same=> /=; set_solver|exact Hh|exact Hto|by intros ?? ->|by apply vplace_conv_close]].
      intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
      by rewrite pctx_set_get. }
    destruct (lty_ofty_case lt) as [[ty' ->]|Hf']; [|by rewrite Hf' in Hl].
    change (lty_fold (OfTy ty')) with ty' in Hf. subst ty'.
    eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L L' I p K _ (OfTy ty) (=)
      True%I (open_toks κl ∗ open_toks κl));
      [iIntros "_ _ L"; by iFrame|iIntros "L [T T']"; iApply (llctx_release_sound _ _ _ Hr with "L T T'")|exact Alv|done|done|done|
       apply lty_blk_ok_same=> /=; set_solver|exact Hh|exact Hto|by intros ?? ->|by eapply vplace_conv_close_uniq]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
    by rewrite pctx_set_get.
  Qed.

  (** ** Changing the contents of an opened node

      The folded type of an opened node is its own ([lty_fold (OpenedLty _ ty _ _) = ty]): its
      contents may be converted to contents of another folded type (of the same model type and
      size), e.g. a moved-out leaf of [ty] to one of [ty'] ([opened_conv_moved]), which a value of
      [ty'] can then be written into. Closing needs contents of folded type [ty] again. *)
  Definition opened_conv {𝔅} (lt lt': lty 𝔅) : Prop :=
    (∀ y ζm q, lty_rfn lt' y ζm q = lty_rfn lt y ζm q) ∧ (∀ m r, slty_vexcl m lt' r = slty_vexcl m lt r) ∧
    ∀ bk (v iv: bool) m r tπ d g tid l, (v → bk = []) →
      bk_wf bk -∗ ltype_obownb bk false false v iv lt m (lty_pat lt) r tπ d g tid l -∗
      |={lazyE}=> ltype_obownb bk false false v iv lt' m (lty_pat lt') r tπ d g tid l.

  Lemma opened_conv_moved {𝔅} (ty ty': type 𝔅) : opened_conv (Moved ty) (Moved ty').
  Proof.
    split; [done|]. split; [done|]. iIntros (bk v iv m r tπ d g tid l _) "_ H !>". rewrite /= /moved_bleafb.
    by rewrite !ty_bsize_eq !ty_align_eq.
  Qed.

  Lemma vplace_conv_opened {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) ty κo κl :
    pctx_uend K = None → opened_conv lt lt' →
    vplace_conv_r K (OpenedLty lt ty κo κl) (OpenedLty lt' ty κo κl) (=) True True.
  Proof.
    intros Hu (Hr & Hx & Hc). split; [intros _ _ y y' ζm q -> _; cbn [slty_vexcl lty_rfn]; by rewrite Hr Hx|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ?? Hvf ?) "_ _ _ _ #Wf _ G _ _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown]. rewrite /= /opened_bnode. iDestruct "H" as "[Tok H]".
    iDestruct (Hc with "Wf H") as "H"; [done|]. iMod (fupd_mask_mono with "H") as "H"; [set_solver|].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
    iSplit; [iApply proph_obs_true=> π; by rewrite Hr|].
    iSplit; [iPureIntro; intros ?; rewrite Hr; by rewrite app_nil_r|].
    iSplit; [iPureIntro; rewrite Hr; split; [apply hole_cond_same|apply hole_ucond_same]|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G Tok". by rewrite Hr.
  Qed.

  Lemma type_change_opened_vplace_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) ty κo κl :
    pctx_uend K = None → pctx_hnsl K → opened_conv lt lt' →
    lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K (OpenedLty lt ty κo κl) (OpenedLty lt' ty κo κl) →
    lctx_lft_alive E L (pctx_lft K) →
    lty_wf_to (pctx_pos K) (OpenedLty lt ty κo κl) (OpenedLty lt' ty κo κl) →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (OpenedLty lt ty κo κl)] (Seq Skip Skip) L I
      (const +[p ◁ₗ pctx_plug K (OpenedLty lt' ty κo κl)]) (λ post '-[x], post -[x]).
  Proof.
    intros Hu Hh Hc Hsz Hn Hb Alv Hto.
    eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L L I p K _ _ (=) True%I True%I);
      [iIntros "_ _ $"|by iIntros "$ _"|exact Alv|done|done|done|exact Hb|exact Hh|exact Hto|
       by intros ?? ->|by apply vplace_conv_opened]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
    by rewrite pctx_set_get.
  Qed.

  (** A moved-out leaf in an opened node retyped to a moved-out leaf of another type of the same
      model type ([opened_conv_moved]), which a value of [ty'] can then be written into. *)
  Lemma type_opened_retype_moved_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (ty ty' ty0: type 𝔅) κo κl :
    pctx_uend K = None → pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    lty_wf_to (pctx_pos K) (OpenedLty (Moved ty) ty0 κo κl) (OpenedLty (Moved ty') ty0 κo κl) →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (OpenedLty (Moved ty) ty0 κo κl)] (Seq Skip Skip) L I
      (const +[p ◁ₗ pctx_plug K (OpenedLty (Moved ty') ty0 κo κl)]) (λ post '-[x], post -[x]).
  Proof.
    intros Hu Hh Alv Hto.
    apply (type_change_opened_vplace_instr _ _ _ p K (Moved ty) (Moved ty') ty0 κo κl);
      [done|done|apply opened_conv_moved|done|done| |done|done].
    by apply lty_blk_ok_same.
  Qed.
End opened.
