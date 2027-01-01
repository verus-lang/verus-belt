(** * Enums at any variant below unique borrows

  The rules of [place_sum_any.v] for places rooted at a value ([p ◁ₗ pctx_plug K _], with
  unique borrows on the path, [PctxNoShr K]): the hole of [K] is an enum strictly inside the
  referent of the innermost unique borrow ([Owned] mode, a conversion of its byte tree), or that
  whole referent ([Uniq] mode, a switch of the body of the borrow,
  [vplace_conv_uniq_fhole_pre]). The conversions keep the byte tree and the refinement of the
  hole ([vplace_conv_node_same]); they open the borrows on the path, in two program steps
  ([Seq Skip Skip]).
  - [type_sum_sumany_vplace_instr]: the join of a sum place at variant [i] into an enum at any
    variant whose component [i] is its payload (the other components block only lifetimes that
    the payload blocks); [type_sum_sumany_vplace_skips_instr]: the same with [k] more steps that
    pay for more receipts, the other components blocking lifetimes included in [pctx_blft K];
  - [type_sumany_sum_vplace_instr]: an enum at any variant is the sum place at the variant known
    to the specification; [type_sumany_vplace_elim]: the case on the variant of the value (no
    discriminant read), the continuation typed at every variant;
  - [type_fold_vplace_sumany_instr]: the fold of an enum at any variant whose components are
    the leaves of the variants;
  - [type_case_vplace_sumany_deep]: the case on the discriminant of an enum at any variant
    ([GetDiscr], also for owned places, at [POwn n K]): different code at every
    variant. It needs no [Skip]: the credits come from the first step of the address, the
    discriminant is read while the borrows on the path (and, in [Uniq] mode, the body of the
    innermost one) are open ([wp_get_discr_hole_sumany]);
  - [type_case_vplace_sum_deep]: the case on the discriminant of a sum place at a known variant
    [i] (as left by a join whose signatures fix the variant): only branch [i] is typed, at the
    same place ([wp_get_discr_hole_sum]).
  The unblocking of leaves in the components is that of the sum places after the case
  ([type_sumany_vplace_elim], then [unblock_tctx_vplace_deep] at the payload). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace place_own place_sum place_sum_any.
From lrust.typing Require Import type_context programs lft_contexts uniq_util bytes_layout value_ctx
  pctx_acc place_ghost place_puniq place_deep place_fat place_res_view pctx_xacc lty_forget sum.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section sum_any_deep.
  Context `{!typeG Σ}.

  (** * Conversions of the hole that keep its byte tree and its refinement *)

  (** A conversion of a sized compound hole whose node, at the values that satisfy [P], is
      converted at the same byte tree and the same refinement, in both modes. *)
  Lemma vplace_conv_node_same_bmix {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} κx (lt lt': lty 𝔅) P :
    lty_is_cpd lt → lty_is_cpd lt' → lty_fold lt' = lty_fold lt → lty_pmok lt → lty_pmok lt' →
    hole_xok K lt lt' →
    (∀ bk v iv m y ζm q tπ d g tid l, P y →
      ltype_obownb bk false false v iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ⊢
      ⌜lty_rfn lt' y ζm q = lty_rfn lt y ζm q⌝ ∗
      ltype_obownb bk false false v iv lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ d g tid l) →
    lty_wf_at (pctx_pos K) lt' → vplace_conv_bmix K κx lt lt' P (=).
  Proof.
    intros Hc Hc' Hf HX HX' Hx Hn Hwf. destruct (pctx_uend K) as [κ|] eqn:Hu.
    - apply (vplace_conv_uniq_fhole_bmix K κx false); [by eexists|done|done| |done|done|done| |].
      + exact (lty_hok_uend K κ _ Hu (lty_hok_hole_of_wf K _ Hwf)).
      + intros. by rewrite !sem_pmeta_sized.
      + intros iv m y ζm q tπ d g tid l HP _. iIntros "H".
        iDestruct (Hn with "H") as (Hr) "H"; [done|]. iSplit; [iPureIntro; by rewrite Hr|].
        iExists tπ. iFrame "H". iPureIntro. rewrite Hr.
        apply hole_keep_bytes; [done|done|by apply hole_rpin_same_marks].
    - split; [done|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E HP _ ?????) "_ _ _ _ _ _ _ G _ _ _ H".
      rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      iDestruct (Hn with "H") as (Hr) "H"; [done|].
      iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
      iSplitR; [iApply prfn_sem_sized; apply sized|].
      iSplit; [iPureIntro; intros ζl; by rewrite Hr app_nil_r|].
      iSplit; [iPureIntro; rewrite Hr; apply hole_ok_same|].
      iSplitR; [done|]. iIntros "_ !>". by iFrame.
  Qed.

  Lemma vplace_conv_node_same {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} κx (lt lt': lty 𝔅) P :
    lty_is_cpd lt → lty_is_cpd lt' → lty_fold lt' = lty_fold lt → lty_pmok lt → lty_pmok lt' →
    pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) → hole_xok K lt lt' →
    (∀ bk v iv m y ζm q tπ d g tid l, P y →
      ltype_obownb bk false false v iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ⊢
      ⌜lty_rfn lt' y ζm q = lty_rfn lt y ζm q⌝ ∗
      ltype_obownb bk false false v iv lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ d g tid l) →
    lty_wf_at (pctx_pos K) lt' → vplace_conv_pre K κx lt lt' P (=).
  Proof.
    intros Hc Hc' Hf HX HX' Hp Hx Hn Hwf. apply vplace_conv_pre_of_bmix; [done|].
    by apply (vplace_conv_node_same_bmix K).
  Qed.

  (** The pattern of a sum place at variant [j] whose payload is the component [j] of an enum at
      any variant is part of the pattern of the enum. *)
  Lemma sumany_sum_pat_sub {EL 𝔄l} (tyl: typel 𝔄l) (lts: hlist lty 𝔄l) j :
    pat_blk_lfts (lty_pat (SumLty EL tyl j (lts +!! j))) ⊆ pat_blk_lfts (lty_pat (SumAnyLty EL lts)) ∧
    pat_okeys (lty_pat (SumLty EL tyl j (lts +!! j))) ⊆ pat_okeys (lty_pat (SumAnyLty EL lts)).
  Proof.
    have Hj : lty_pat (lts +!! j) ∈ hcmap (λ _ lt, lty_pat lt) lts.
    { apply elem_of_list_lookup_2 with (fin_to_nat j). by rewrite hcmap_lookup. }
    cbn [lty_pat]. change (pat_blk_lfts (PatSum ?x)) with (pat_blk_lfts x).
    change (pat_okeys (PatSum ?x)) with (pat_okeys x).
    rewrite pat_blk_lfts_struct pat_okeys_struct. split; intros α Hα; apply elem_of_list_In, in_concat;
      eexists; (split; [apply elem_of_list_In, elem_of_list_fmap; by eexists|by apply elem_of_list_In]).
  Qed.

  (** The join: a sum place at variant [i] is an enum at any variant whose component [i] is its
      payload. *)
  Lemma vplace_conv_sum_sumany {EL 𝔄l 𝔄} (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K} κx
      (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) :
    sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
    (pctx_xseen K → lty_excl (lts +!! i) = []) →
    lty_wf_at (pctx_pos K) (SumAnyLty EL lts) →
    vplace_conv_bmix K κx (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) (λ _, True) (=).
  Proof.
    intros Hf Hx Hwf. destruct (lty_wfg_sumany_inv _ _ Hwf) as (_ & _ & _ & _ & Hc).
    apply (vplace_conv_node_same_bmix K); [done|done|by rewrite /= Hf|done|done| | |done].
    - intros Hs. apply lty_xexcl_ext=> ?. cbn [slty_excl]. by rewrite Hx.
    - intros bk v iv m y ζm q tπ d g tid l _. rewrite lty_rfn_sum. case_match eqn:Ha; last first.
      { cbn [ltype_obownb]. rewrite /sum_bnodeb /prfn_dummy. by iIntros "[]". }
      apply psum_proj_Some in Ha. rewrite Ha lty_rfn_sumany_pinj. iIntros "H". iSplit; [done|].
      rewrite (sumany_sum_obown _ _ _ _ _ tyl) (pat_nth_sumany (EL:=EL)). iFrame "H".
      iPureIntro. apply Hc.
  Qed.

  (** The converse at the variant [j] of the value. *)
  Lemma vplace_conv_sumany_sum {EL 𝔄l 𝔄} (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K} κx
      (lts: hlist lty 𝔄l) j :
    (pctx_xseen K → lty_excl (lts +!! j) = []) →
    lty_wf_at (pctx_pos K) (SumLty EL (sumany_tyl lts) j (lts +!! j)) →
    vplace_conv_pre K κx (SumAnyLty EL lts) (SumLty EL (sumany_tyl lts) j (lts +!! j))
      (λ y, ∃ a, y = pinj j a) (=).
  Proof.
    intros Hx Hwf. apply (vplace_conv_node_same K);
      [done|done|by rewrite lty_fold_sumany_sum|done|done|apply sumany_sum_pat_sub| | |done].
    - intros Hs. apply lty_xexcl_ext=> ?. cbn [slty_excl]. by rewrite Hx.
    - intros bk v iv m y ζm q tπ d g tid l [a ->]. rewrite lty_rfn_sumany_pinj lty_rfn_sum_in.
      iIntros "H". iSplit; [done|].
      rewrite (sumany_sum_obown _ _ _ _ _ (sumany_tyl lts)) (pat_nth_sumany (EL:=EL)).
      by iDestruct "H" as "[_ $]".
  Qed.

  Lemma lty_fold_sumany_ofty {EL 𝔄l} (tyl: typel 𝔄l) :
    lty_fold (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) = enum_ty EL tyl.
  Proof. by rewrite /= hmap_ofty_fold. Qed.

  Lemma lty_num_receipts_sumany_ofty {EL 𝔄l} (tyl: typel 𝔄l) e mm :
    lty_num_receipts (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) e mm = 0.
  Proof.
    cbn [lty_num_receipts]. induction tyl as [|??? tyl IH]; [done|].
    cbn [hmap hcmap foldr]. rewrite IH. done.
  Qed.

  (** The fold of an enum at any variant whose components are the leaves of the variants (both
      modes): at the variant of the value, as [vplace_conv_sum_fold]. *)
  Lemma vplace_conv_sumany_fold {EL 𝔄l 𝔄} (K: pctx (enumₛ EL 𝔄l) 𝔄) κx (tyl: typel 𝔄l) :
    vplace_conv K κx (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) (OfTy (enum_ty EL tyl)) (=).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - apply vplace_conv_of_uniq; [by eexists|].
      apply vplace_uconv_sized. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ £ _ H".
      iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
      iModIntro. iExists (pctx_get K x), [], 1%Qp. iSplit; [done|]. iSplit.
      { iPureIntro. intros ??. apply prfn_rsv_in. }
      iSplitR; [done|]. iIntros "_".
      rewrite (pctx_kind_uniq K κ) //. rewrite -(lty_fold_sumany_ofty tyl).
      iApply (cpd_fold_uniq (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) with "LFT PROPH UNIQ [] [] G £ H");
        [done|done| |set_solver| |].
      + iIntros (x₀ bπ d' g' _) "N". rewrite lty_fold_sumany_ofty.
        destruct (pinj_cases (pctx_get K x)) as (j & a & Hy). rewrite Hy lty_rfn_sumany_pinj.
        iEval (rewrite (sumany_sum_obown _ _ _ _ _ tyl) (pat_nth_sumany (EL:=EL))) in "N".
        iDestruct "N" as "[_ N]". rewrite hmap_hlookup /= /sum_bnodeb psum_proj_pinj /=.
        iDestruct "N" as (b1 b2 bπ' _) "[R N]".
        iDestruct "N" as (bπl _ x' fp -> _) "[Pt Gho]".
        iModIntro. iExists ((inr <$> b1) ++ fp ++ (inr <$> b2)).
        rewrite vbytes_frz_sized enum_gho_own_pinj (bytes_frz_sum_exact _ j (tyl +!! j)).
        iFrame "Gho". iExists b1, b2, fp. by iFrame.
      + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend.
      + iApply (guards_transitive with "Gk").
        iApply llftl_incl_trans; [by iApply pctx_ulft_uend_fold_l|]. rewrite lty_fold_sumany_ofty. iApply guards_refl.
    - apply vplace_conv_sized; [by intros _|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???).
      rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      destruct (pinj_cases (pctx_get K x)) as (j & a & Hy). rewrite Hy lty_rfn_sumany_pinj.
      rewrite (sumany_sum_obown _ _ _ _ _ tyl) (pat_nth_sumany (EL:=EL)) hmap_hlookup.
      rewrite -(lty_rfn_sum_in tyl j). iIntros "_ _ _ _ _ _ G _ _ _ [_ H]".
      iDestruct (sum_ofty_bown_rfn with "H") as (fbs Hb _) "H".
      iModIntro. iExists (pinj j a), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Hb| |apply hole_rpin_leaf].
        intros n' π. rewrite prfn_bmask_inl lty_rfn_sum psum_proj_pinj /prfn_sum. cbn [prfn_bmask].
        by rewrite psum_at_offset_pinj /bmask_at prfn_bmask_inl list_inserts_replicate_none. }
      iSplitR; [done|]. iIntros "_ !>". by iFrame.
  Qed.

  (** Reading the discriminant of a sum place at variant [j] at a backend [bk]: from the rest of the bytes of the variant through the guard of
      the backend if no read of the discriminator overlaps the payload, else with the bytes of
      the payload, which owns them ([ltype_obownb_peek]). The node does not change. *)
  Lemma wp_get_discr_bown_sum E bk o iv m {EL 𝔄l} (tyl: typel 𝔄l) j (lt: lty (𝔄l !!ₗ j)) r' tπ
      d g tid l Φ :
    ↑naN ⊆ E → discr_rest EL 𝔄l j ∨ lty_forget lt →
    bk_wf bk -∗
    ltype_obownb bk o false false iv (SumLty EL tyl j lt) m (lty_pat (SumLty EL tyl j lt))
      (prfn_sum (EL:=EL) j r') tπ d g tid l -∗
    (ltype_obownb bk o false false iv (SumLty EL tyl j lt) m (lty_pat (SumLty EL tyl j lt))
      (prfn_sum (EL:=EL) j r') tπ d g tid l -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (HE Hd) "#BK H HΦ". iApply wp_fupd.
    iEval (rewrite ltype_obown_sum_pinj) in "H".
    iDestruct "H" as (b1 b2 tπ' Ht) "[R C]".
    iDestruct (enum_rest_atb_pure with "R") as %[Hr Hal].
    have HN : ↑bkN ⊆ (↑naN : coPset) by trans (↑NllftG : coPset); [rewrite /bkN; solve_ndisj|done].
    destruct Hd as [Hrest|Hfg].
    - iAssert (enum_rest_atb bk EL 𝔄l j l b1 b2 &&{↑naN}&&>
        l ↦b b1 ∗ (l +ₗ (enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) ↦b b2)%I as "#Gd".
      { iApply (guards_weaken_rhs_wand with "[]").
        - iApply (enum_rest_atb_grd with "BK"); [done|by destruct Hr as (? & _)|iApply guards_refl].
        - iIntros "!> (H1 & H2 & %Hr1 & %Ha1 & #Wt)". iFrame "H1 H2". iIntros "[H1 H2]". by iFrame "∗ #". }
      iDestruct (enum_rest_atb_wit with "R") as "#Wt".
      iApply (wp_get_discr_rest with "Wt Gd R"); [done|done|done|done|]. iIntros "R".
      iModIntro. iApply "HΦ". rewrite ltype_obown_sum_pinj. iExists b1, b2, tπ'. by iFrame.
    - iMod (ltype_obownb_peek lt E with "BK C") as (fbs [Hlf Hrd]) "[P Wp]";
        [set_solver|done|simpl; by apply lty_pat_tok|].
      iDestruct (enum_rest_xr with "[$R $P]") as (Hl) "[B W']"; [done|].
      iApply (wp_get_discr_bkfbytes with "BK B"); [done|done| |].
      { rewrite !fmap_app !fb_erase_inr. apply (enum_rest_discr EL 𝔄l j); [done|by rewrite length_fmap|].
        apply enum_reads_def_payload; [by destruct Hr as (? & _)|exact Hrd]. }
      iIntros "B". iDestruct ("W'" with "B") as "[R P]". iMod ("Wp" with "BK P") as "C".
      iModIntro. iApply "HΦ". rewrite ltype_obown_sum_pinj. iExists b1, b2, tπ'. by iFrame.
  Qed.

  (** Reading the discriminant of an enum at any variant at the hole of [K], at the variant [j]
      of its value: the hole becomes the sum place at variant [j] whose payload is the
      component [j], at the same byte tree and refinement. In [Owned] mode the node at the
      backend of the hole is read ([wp_get_discr_bown_sum]). In [Uniq] mode (the whole referent
      of the innermost borrow) the body of the borrow is switched as in
      [vplace_conv_uniq_fhole_pre], the node being read between the run of the body and its
      close (the borrow stays open across the read). *)
  Lemma wp_get_discr_hole_sumany {EL 𝔄l 𝔄} (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K} κx
      (lts: hlist lty 𝔄l) j a x ζm dh gh tid lh tπh bkh (G: iProp Σ) E Φ :
    pctx_get K x = pinj j a → discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j) →
    lty_wf_at (pctx_pos K) (SumAnyLty EL lts) →
    lty_wf_at (pctx_pos K) (SumLty EL (sumany_tyl lts) j (lts +!! j)) →
    Timeless G → lazyE ∪ ↑naN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bkh -∗
    (G &&{↑NllftG}&&> @[pctx_ulft K (SumAnyLty EL lts) ⊓ κx]) -∗
    G -∗ £1 -∗
    hole_bown bkh false false (pctx_hinv K false) (SumAnyLty EL lts) (pctx_kind K (Owned 0) x)
      (lty_pat (SumAnyLty EL lts)) (lty_rfn (SumAnyLty EL lts) (pctx_get K x) ζm (pctx_vpath K))
      tπh dh gh tid lh -∗
    (hole_bown bkh false false (pctx_hinv K false) (SumLty EL (sumany_tyl lts) j (lts +!! j))
      (pctx_kind K (Owned 0) x) (lty_pat (SumLty EL (sumany_tyl lts) j (lts +!! j)))
      (lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pctx_get K x) ζm (pctx_vpath K))
      tπh dh gh tid lh -∗ G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr lh)) @ E {{ Φ }}.
  Proof.
    intros Hy Hd Hwf Hwf' ? HE. iIntros "#LFT #PROPH #UNIQ #BK #Gk G £ Hl HΦ".
    have ?: ↑naN ⊆ E by set_solver.
    have Hr : lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pinj j a) ζm (pctx_vpath K) = lty_rfn (SumAnyLty EL lts) (pinj j a) ζm (pctx_vpath K).
    { by rewrite lty_rfn_sumany_pinj lty_rfn_sum_in. }
    have Hpat : lty_pat (SumLty EL (sumany_tyl lts) j (lts +!! j)) = PatSum (pat_nth (pat_sum (lty_pat (SumAnyLty EL lts))) j).
    { by rewrite pat_nth_sumany. }
    rewrite Hy. destruct (pctx_uend K) as [κ|] eqn:Hu.
    - (* [Uniq] mode: the whole referent of the innermost borrow. *)
      have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
      have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
      have Hf' : lty_fold (SumLty EL (sumany_tyl lts) j (lts +!! j)) = lty_fold (SumAnyLty EL lts) by apply lty_fold_sumany_sum.
      have Hr' : lty_uok URoot (SumLty EL (sumany_tyl lts) j (lts +!! j))
        by exact (lty_hok_uend K κ _ Hu (lty_hok_hole_of_wf K _ Hwf')).
      have HX' : lty_pmok (SumLty EL (sumany_tyl lts) j (lts +!! j)) by eapply lty_wfg_pmok; [|exact Hwf']; by apply pctx_gpos_view.
      have Hpm : ∀ y ζm q, prfn_pmeta (lty_rfn (SumAnyLty EL lts) y ζm q) = syn_pmeta y.
      { intros. apply lty_rfn_pmeta. eapply lty_wfg_pmok; [|exact Hwf]. by apply pctx_gpos_view. }
      have Hpm' : ∀ y ζm q, prfn_pmeta (lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) y ζm q) = syn_pmeta y.
      { intros. by apply lty_rfn_pmeta. }
      rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown].
      rewrite (ltype_own_uniq_cpd (SumAnyLty EL lts)) //. iDestruct "Hl" as "[[_ C] U]".
      iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
        as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
      iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
      { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
        iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend. }
      iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold (SumAnyLty EL lts))])%I as "#Hty".
      { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
        by iApply pctx_ulft_uend_fold_l. }
      iMod (cpd_rebody κ _ (lty_fold (SumAnyLty EL lts)) (lty_pat (SumAnyLty EL lts)) _ (ltype_obown true false true false (SumLty EL (sumany_tyl lts) j (lts +!! j)) 0)
        with "LFT PROPH UNIQ Hκ H1 C") as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)";
        [done|].
      iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
      iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
      (* The node with the outer tokens of its opened nodes, at variant [j]. *)
      rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
      iEval (rewrite lty_rfn_sumany_pinj (sumany_sum_obown _ _ _ _ _ (sumany_tyl lts))) in "N".
      iDestruct "N" as "[_ N]". rewrite -Hpat.
      iEval (rewrite ltype_obownb_unfat; [|by intros]) in "N".
      iApply wp_fupd.
      iApply (wp_get_discr_bown_sum with "[] N"); [done|done|by iApply bk_wf_nil|].
      iIntros "N".
      iEval (rewrite -(ltype_obownb_unfat [] _ true); [|by intros]) in "N".
      iEval (rewrite -(lty_rfn_sum_in (sumany_tyl lts))) in "N".
      iDestruct (ltype_obown_split with "N") as "[N U]".
      iAssert ⟨π, sem_pmeta (prfn_den (lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pinj j a) ζm (pctx_vpath K)) π) =
        sem_pmeta (prfn_den (lty_rfn (SumAnyLty EL lts) (pinj j a) ζm (pctx_vpath K)) π)⟩%I as "#Hsm".
      { iApply proph_obs_true=> π. by rewrite Hr. }
      iDestruct (prfn_mobs_change with "Hsm Mo") as "#Mo'"; [by rewrite Hpm Hpm'|].
      iMod (ltype_bown_obs_keep (SumLty EL (sumany_tyl lts) j (lts +!! j)) URoot true with "Mo' N") as "(#Ob & %Hbd & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|].
      iAssert (▷ pat_ok κp (lty_pat (SumLty EL (sumany_tyl lts) j (lts +!! j))))%I as "#Ok'".
      { iNext. iApply (pat_ok_sub with "Ok"). apply sumany_sum_pat_sub. }
      iMod ("Close" $! (lty_pat (SumLty EL (sumany_tyl lts) j (lts +!! j))) (lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pinj j a) ζm (pctx_vpath K)) tπ0 dh gh
        with "[%] [%] [] Ob [//] Ok' [N]") as "[C' H1]".
      { intros ζl. by rewrite Hr. }
      { by rewrite Hpm Hpm'. }
      { iApply "Hsm". }
      { iNext. rewrite -Hf'. iApply (cpd_contents_eager_fat with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
        right. split; [done|]. rewrite Hf'. eapply cpd_meta_change; [|done]. by rewrite Hpm Hpm'. }
      iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
      iModIntro. iApply ("HΦ" with "[C' U] G").
      rewrite (ltype_own_uniq_cpd (SumLty EL (sumany_tyl lts) j (lts +!! j))) // Hf' utok_false. iFrame "C' U".
    - (* [Owned] mode: the node at the backend of the hole. *)
      rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      iEval (rewrite lty_rfn_sumany_pinj (sumany_sum_obown _ _ _ _ _ (sumany_tyl lts))) in "Hl".
      iDestruct "Hl" as "[_ Hl]". rewrite -Hpat.
      iApply (wp_get_discr_bown_sum with "BK Hl"); [done|done|].
      iIntros "Hl". rewrite lty_rfn_sum_in. iApply ("HΦ" with "Hl G").
  Qed.

  (** * The rules *)

  (** The join of the paths that opened different variants: a sum place at variant [i] becomes
      an enum at any variant whose component [i] is its payload; the other components are any
      places of the folded types of the variants. Their blocked lifetimes are blocked by the
      payload or included in [pctx_blft K] ([lty_blk_ok]); [k] steps pay for the receipts that
      the place gains. *)
  Lemma type_sum_sumany_vplace_skips_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) k
      `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! i)])} :
    lctx_lft_alive E L (pctx_lft K) →
    sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
    lty_wf_to (pctx_pos K) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
    lty_vnrc (pctx_plug K (SumAnyLty EL lts)) ≤ lty_vnrc (pctx_plug K (SumLty EL tyl i (lts +!! i))) + k →
    lty_blk_ok E L K (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SumLty EL tyl i (lts +!! i))] (skips k (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SumAnyLty EL lts)]) (λ post '-[x], post -[x]).
  Proof.
    intros Alv Hf Hto Hnrc Hp.
    have Hfo : lty_fold (SumAnyLty EL lts) = lty_fold (SumLty EL tyl i (lts +!! i)) by rewrite /= Hf.
    apply typed_instr_of_ghost_skips.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_bmix_gen _ _ _ K static _ _ (λ _, True) (=));
      [by apply lctx_lft_alive_static_r|done|by rewrite !lty_size_fold Hfo|done|done|
       by apply pctx_hnsl_nslice|done|by intros ?? ->|]].
    - intros post [[x₀ ζm] []] mask π Hπ. split; [done|].
      intros [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst. by rewrite pctx_set_get.
    - intros Hwf. apply (vplace_conv_sum_sumany K); [done|by apply pctx_no_excl_blocked_under_union_one|done].
  Qed.

  (** The same with the receipts of the payload and only lifetimes that the payload blocks. *)
  Lemma type_sum_sumany_vplace_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! i)])} :
    lctx_lft_alive E L (pctx_lft K) →
    sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
    lty_wf_to (pctx_pos K) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
    lty_num_receipts (SumAnyLty EL lts) = lty_num_receipts (lts +!! i) →
    pat_blk_lfts (lty_pat (SumAnyLty EL lts)) ⊆ pat_blk_lfts (lty_pat (lts +!! i)) →
    pat_okeys (lty_pat (SumAnyLty EL lts)) ⊆ pat_okeys (lty_pat (lts +!! i)) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SumLty EL tyl i (lts +!! i))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SumAnyLty EL lts)]) (λ post '-[x], post -[x]).
  Proof.
    intros Alv Hf Hto Hnrc Hp Ho.
    apply (type_sum_sumany_vplace_skips_instr _ _ _ _ K tyl i lts 0); [done..| |].
    - rewrite Nat.add_0_r (lty_vnrc_plug_eq K (SumLty EL tyl i (lts +!! i))) //.
    - by apply lty_blk_ok_same.
  Qed.

  (** The variant known to the specification: an enum at any variant is the sum place at that
      variant (without reading its discriminant). *)
  Lemma type_sumany_sum_vplace_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lts: hlist lty 𝔄l) j `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! j)])} :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SumAnyLty EL lts)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))])
      (λ post '-[x], λ mask π, (∃ a, pctx_get K x.1 = pinj j a) ∧ post -[x] mask π).
  Proof.
    intros Alv. apply typed_instr_of_ghost2.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_pre_gen _ _ _ K static _ _ (λ y, ∃ a, y = pinj j a) (=));
      [by apply lctx_lft_alive_static_r|by rewrite lty_fold_sumany_sum|by rewrite !lty_size_fold lty_fold_sumany_sum|
       intros e mm; apply (lty_num_receipts_sumany_ge (EL:=EL))|apply lty_blk_ok_same; [eapply proj1|eapply proj2]; apply sumany_sum_pat_sub|
       by apply pctx_hnsl_nslice|apply lty_wf_to_sumany_sum|by intros ?? ->|]].
    - intros post [[x₀ ζm] []] mask π [Hj Hπ]. split; [done|].
      intros [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst. by rewrite pctx_set_get.
    - intros Hwf. apply (vplace_conv_sumany_sum K); [by apply pctx_no_excl_blocked_under_union_one|done].
  Qed.

  (** The case on the variant of the value of an enum at any variant (a ghost step, no
      discriminant read): the continuation is typed with the sum place at every variant. *)
  Lemma type_sumany_vplace_elim {EL 𝔄l 𝔄 𝔄l' ℭ} E L I (C: cctx ℭ) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (lts: hlist lty 𝔄l)
      `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts)} (T: tctx 𝔄l') e trs :
    Closed [] e →
    lctx_lft_alive E L (pctx_lft K) →
    (∀ j, typed_body E L I C (p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j)) +:: T) e
      (trs j)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug K (SumAnyLty EL lts) +:: T) (Seq Skip Skip;; e)
      (λ post '(x -:: xl), let 'xinj j _ := to_xsum (pctx_get K x.1) in trs j post (x -:: xl)).
  Proof.
    iIntros (He Alv) "e". iIntros (tid [x xl] mask post iκs) "LFT LCNT TIME PROPH UNIQ E L I C T Obs".
    destruct (to_xsum (pctx_get K x.1)) as [j a] eqn:Ej.
    have Hy : pctx_get K x.1 = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K x.1)) Ej. }
    have ? : PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! j)]).
    { rewrite /PctxNoExclBlockedUnderUnion. destruct (pctx_xseen K) eqn:Hxs; [|done]. simpl.
      rewrite (pctx_no_excl_blocked_under_union_hcmap K lts j); [done|by rewrite Hxs]. }
    iApply (type_let' +[_] (const +[p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))]) _
      (trs j) T I C BAnon (Seq Skip Skip) e E L with "[e] LFT LCNT TIME PROPH UNIQ E L I C T [Obs]").
    - by apply type_sumany_sum_vplace_instr.
    - iIntros (v). iApply "e".
    - iApply (proph_obs_impl with "Obs")=> π /=. intros Hπ. split; [by exists a|].
      by destruct x.
  Qed.

  (** The fold: an enum at any variant whose components are the leaves of the variants is the
      leaf of the enum. *)
  Lemma type_fold_vplace_sumany_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (tyl: typel 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (enum_ty EL tyl))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _ (=))].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - by apply lctx_lft_alive_static_r.
    - by rewrite lty_fold_sumany_ofty.
    - by rewrite !lty_size_fold lty_fold_sumany_ofty.
    - apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm. by rewrite lty_num_receipts_sumany_ofty.
    - done.
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s. apply lty_wfg_fold_ofty; [by intros []|done].
    - by intros ?? ->.
    - apply vplace_conv_sumany_fold.
  Qed.
  (** The case on the discriminant of an enum at any variant (below any number of unique
      borrows, in both modes of the hole): the program continues with the branch [i] of the
      variant of the value, with the sum place at variant [i] whose payload is the component
      [i]. The discriminant is read from the rest of the bytes of the variant, or with the bytes
      of the payload ([sumany_discr]); the first step (the address) gives the credits. *)
  Lemma type_case_vplace_sumany_deep {EL 𝔄l 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (lts: hlist lty 𝔄l)
      `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts)} (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' → sumany_discr EL lts →
    lctx_lft_alive E L (pctx_lft K) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) i (lts +!! i)) +:: T) (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug K (SumAnyLty EL lts) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr K p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    move=> -> Hd Alv. iIntros "el".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C /=[Tp T] #Obs".
    destruct x as [x₀ ζm].
    rewrite /tctx_elt_interp.
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)". have Hdl := pctx_vroot_dlev K.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    destruct (to_xsum (pctx_get K x₀)) as [j a] eqn:Hj.
    have Hy: pctx_get K x₀ = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K x₀)) Hj. }
    have Hto : lty_wf_to (pctx_pos K) (SumAnyLty EL lts) (SumLty EL (sumany_tyl lts) j (lts +!! j)).
    { apply lty_wf_to_sumany_sum. }
    have Hwfa := lty_wf_plug K _ Hwf.
    have Hwf' : lty_wf (pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))).
    { apply (lty_wf_plug_to K (SumAnyLty EL lts)); [done|apply lty_fold_sumany_sum|done]. }
    have Hwfa' := lty_wf_plug K _ Hwf'.
    have Hx : pctx_xseen K → lty_excl (lts +!! j) = [] by apply pctx_no_excl_blocked_under_union_hcmap.
    have Hr : ∀ q, lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pinj j a) ζm q =
      lty_rfn (SumAnyLty EL lts) (pinj j a) ζm q.
    { intros q. by rewrite lty_rfn_sumany_pinj lty_rfn_sum_in. }
    have Hpm0 : prfn_pmeta (lty_rfn (SumAnyLty EL lts) (pctx_get K x₀) ζm (pctx_vpath K)) =
      syn_pmeta (pctx_get K x₀) by apply lty_rfn_pmeta, (lty_pmok_of_wf K _ Hwf).
    have Hlsh0 := lty_rfn_lshape (SumAnyLty EL lts) (pctx_get K x₀) ζm (pctx_vpath K).
    iDestruct (lctx_lft_alive_static_r _ _ _ Alv with "LCNT L E") as "#Alv".
    wp_bind (GetDiscr _ (pctx_vexpr K p))%E.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "£ #⧖S". iApply wp_fupd.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hα0 & #Halfback)"; [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hα0"). iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "[£a £1]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc K (SumAnyLty EL lts) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(%Hvf & _ & #BK) & H & P & #UI & Cl)";
      [done|solve_ndisj|exact Hpm0|exact Hlsh0|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (guards_ulft_uincl with "UI Hα0") as "#Hα".
    (* The address of the hole. *)
    wp_bind (pctx_vexpr K p).
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs _ K (lty_size (SumAnyLty EL lts)) G' x₀ bss p True%I with "[G'] P");
        [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iApply (wp_get_discr_hole_sumany K static lts j a x₀ ζm dh gh tid _ tπh bkh (fractional.half γh)
      with "LFT PROPH UNIQ BK Hα H2 £1 H"); [done|by apply Hd|done|done|solve_ndisj|].
    iIntros "H H2".
    iMod ("Cl" $! (SumLty EL (sumany_tyl lts) j (lts +!! j))
      (lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pctx_get K x₀) ζm (pctx_vpath K))
      dh gh D [] 1%Qp (fractional.half γh) None tπh
      with "[%] [%] [%] [%] [%] [%] [%] [%] [%] [%] [] [] ⧖ G' P [] [H H2]") as "(Own & H1 & H2)".
    { by apply lty_hok_hole_of_wf. }
    { apply lty_fold_sumany_sum. }
    { by rewrite !lty_size_fold lty_fold_sumany_sum. }
    { intros ζl. by rewrite Hy Hr app_nil_r. }
    { by rewrite Hy Hr. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { lia. }
    { rewrite Hy Hr. apply hole_ok_same. }
    { intros Hs. apply lty_xexcl_ext=> ?. cbn [slty_excl]. by rewrite Hx. }
    { iApply proph_obs_true=> π. by rewrite Hy Hr. }
    { iLeft. iPureIntro. apply sumany_sum_pat_sub. }
    { done. }
    { iIntros "_ !>". iFrame. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|]. iModIntro.
    wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
    iDestruct (big_sepN_lookup _ _ j with "el") as "el".
    iApply ("el" $! _ ((x₀, ζm) -:: xl)
      with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
    { iApply proph_obs_impl; [|done]=>/= ?. by rewrite Hj. }
    iFrame "T". iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p]"); [done| |iExact "Own"].
    iApply (cumulative_time_receipt_mono with "⧗p"). rewrite !lty_vnrc_plug.
    have := lty_num_receipts_sumany_ge (EL:=EL) lts j (pctx_vne K) (pctx_vnmm K). simpl. lia.
  Qed.

  (** * Sum places at a known variant *)

  (** Reading the discriminant of a sum place at variant [j] at the hole of [K]: the hole does
      not change. In [Owned] mode the node at the backend of the hole is read
      ([wp_get_discr_bown_sum]); in [Uniq] mode (the whole referent of the innermost borrow)
      the body of the borrow is opened around the read and closed at the same node. *)
  Lemma wp_get_discr_hole_sum {EL 𝔄l 𝔄} (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K} κx
      (tyl: typel 𝔄l) j (lt: lty (𝔄l !!ₗ j)) x ζm dh gh tid lh tπh bkh (G: iProp Σ) E Φ :
    discr_rest EL 𝔄l j ∨ lty_forget lt →
    lty_wf_at (pctx_pos K) (SumLty EL tyl j lt) →
    Timeless G → lazyE ∪ ↑naN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bkh -∗
    (G &&{↑NllftG}&&> @[pctx_ulft K (SumLty EL tyl j lt) ⊓ κx]) -∗
    G -∗ £1 -∗
    hole_bown bkh false false (pctx_hinv K false) (SumLty EL tyl j lt) (pctx_kind K (Owned 0) x)
      (lty_pat (SumLty EL tyl j lt)) (lty_rfn (SumLty EL tyl j lt) (pctx_get K x) ζm (pctx_vpath K))
      tπh dh gh tid lh -∗
    (hole_bown bkh false false (pctx_hinv K false) (SumLty EL tyl j lt) (pctx_kind K (Owned 0) x)
      (lty_pat (SumLty EL tyl j lt)) (lty_rfn (SumLty EL tyl j lt) (pctx_get K x) ζm (pctx_vpath K))
      tπh dh gh tid lh -∗ G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr lh)) @ E {{ Φ }}.
  Proof.
    intros Hd Hwf ? HE. iIntros "#LFT #PROPH #UNIQ #BK #Gk G £ Hl HΦ".
    have ?: ↑naN ⊆ E by set_solver.
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - (* [Uniq] mode: the whole referent of the innermost borrow. *)
      have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
      have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
      have Hr' : lty_uok URoot (SumLty EL tyl j lt)
        by exact (lty_hok_uend K κ _ Hu (lty_hok_hole_of_wf K _ Hwf)).
      rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown].
      rewrite (ltype_own_uniq_cpd (SumLty EL tyl j lt)) //. iDestruct "Hl" as "[[%Hfeq C] U]".
      iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
        as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
      iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
      { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
        iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend. }
      iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold (SumLty EL tyl j lt))])%I as "#Hty".
      { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
        by iApply pctx_ulft_uend_fold_l. }
      iMod (cpd_rebody κ _ (lty_fold (SumLty EL tyl j lt)) (lty_pat (SumLty EL tyl j lt)) _
        (ltype_obown true false true false (SumLty EL tyl j lt) 0)
        with "LFT PROPH UNIQ Hκ H1 C") as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)";
        [done|].
      iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
      iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
      rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
      iEval (rewrite ltype_obownb_unfat; [|by intros]) in "N".
      (* The node is at the variant [j]. *)
      destruct (psum_proj j (pctx_get K x)) as [a|] eqn:Hj; last first.
      { iEval (rewrite lty_rfn_sum Hj /prfn_dummy /=) in "N". by iDestruct "N" as "[]". }
      apply psum_proj_Some in Hj. iEval (rewrite Hj lty_rfn_sum_in) in "N".
      iApply wp_fupd.
      iApply (wp_get_discr_bown_sum with "[] N"); [done|done|by iApply bk_wf_nil|].
      iIntros "N".
      iEval (rewrite -(ltype_obownb_unfat [] _ true); [|by intros]) in "N".
      iEval (rewrite -(lty_rfn_sum_in tyl) -Hj) in "N".
      iDestruct (ltype_obown_split with "N") as "[N U]".
      iMod (ltype_bown_obs_keep (SumLty EL tyl j lt) URoot true with "Mo N") as "(#Ob & %Hbd & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|].
      iMod ("Close" $! (lty_pat (SumLty EL tyl j lt)) (lty_rfn (SumLty EL tyl j lt) (pctx_get K x) ζm (pctx_vpath K)) tπ0 dh gh
        with "[%] [%] [] Ob [//] Ok [N]") as "[C' H1]".
      { done. }
      { done. }
      { by iApply proph_obs_true. }
      { iNext. iApply (cpd_contents_eager_fat with "LFT PROPH UNIQ Ok ⧖' Ob N"); [done|].
        right. by split. }
      iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
      iModIntro. iApply ("HΦ" with "[C' U] G"). by iFrame.
    - (* [Owned] mode: the node at the backend of the hole. *)
      rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      destruct (psum_proj j (pctx_get K x)) as [a|] eqn:Hj; last first.
      { iEval (rewrite lty_rfn_sum Hj /prfn_dummy /=) in "Hl". by iDestruct "Hl" as "[]". }
      apply psum_proj_Some in Hj. rewrite Hj lty_rfn_sum_in.
      iApply (wp_get_discr_bown_sum with "BK Hl"); [done|done|].
      iIntros "Hl". iApply ("HΦ" with "Hl G").
  Qed.

  (** The case on the discriminant of a sum place at a known variant [i] (below any number of
      unique borrows, in both modes of the hole): only branch [i] is typed, at the same
      context. The discriminant is read from the rest of the bytes of the variant, or with the
      bytes of the payload if it owns them (as [sumany_discr] at [i]); the first step (the
      address) gives the credits. *)
  Lemma type_case_vplace_sum_deep {EL 𝔄l 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (lt: lty (𝔄l !!ₗ i))
      (T: tctx 𝔅l) el el' tr :
    IntoPlistc el el' → discr_rest EL 𝔄l i ∨ lty_forget lt →
    lctx_lft_alive E L (pctx_lft K) →
    typed_body E L I C (p ◁ₗ pctx_plug K (SumLty EL tyl i lt) +:: T) (el' -!! i) tr -∗
    typed_body E L I C (p ◁ₗ pctx_plug K (SumLty EL tyl i lt) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr K p)) of el) tr.
  Proof.
    move=> -> Hd Alv. iIntros "e".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C /=[Tp T] #Obs".
    destruct x as [x₀ ζm].
    rewrite /tctx_elt_interp.
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)". have Hdl := pctx_vroot_dlev K.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    have Hwfa := lty_wf_plug K _ Hwf.
    have Hpm0 : prfn_pmeta (lty_rfn (SumLty EL tyl i lt) (pctx_get K x₀) ζm (pctx_vpath K)) =
      syn_pmeta (pctx_get K x₀) by apply lty_rfn_pmeta, (lty_pmok_of_wf K _ Hwf).
    have Hlsh0 := lty_rfn_lshape (SumLty EL tyl i lt) (pctx_get K x₀) ζm (pctx_vpath K).
    iDestruct (lctx_lft_alive_static_r _ _ _ Alv with "LCNT L E") as "#Alv".
    wp_bind (GetDiscr _ (pctx_vexpr K p))%E.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "£ #⧖S". iApply wp_fupd.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hα0 & #Halfback)"; [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hα0"). iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "[£a £1]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc K (SumLty EL tyl i lt) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(%Hvf & _ & #BK) & H & P & #UI & Cl)";
      [done|solve_ndisj|exact Hpm0|exact Hlsh0|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (guards_ulft_uincl with "UI Hα0") as "#Hα".
    (* The address of the hole. *)
    wp_bind (pctx_vexpr K p).
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs _ K (lty_size (SumLty EL tyl i lt)) G' x₀ bss p True%I with "[G'] P");
        [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iApply (wp_get_discr_hole_sum K static tyl i lt x₀ ζm dh gh tid _ tπh bkh (fractional.half γh)
      with "LFT PROPH UNIQ BK Hα H2 £1 H"); [done|done|solve_ndisj|].
    iIntros "H H2".
    iMod ("Cl" $! (SumLty EL tyl i lt)
      (lty_rfn (SumLty EL tyl i lt) (pctx_get K x₀) ζm (pctx_vpath K))
      dh gh D [] 1%Qp (fractional.half γh) None tπh
      with "[%] [%] [%] [%] [%] [%] [%] [%] [%] [%] [] [] ⧖ G' P [] [H H2]") as "(Own & H1 & H2)".
    { by apply lty_hok_hole_of_wf. }
    { done. }
    { done. }
    { intros ζl. by rewrite app_nil_r. }
    { done. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { lia. }
    { apply hole_ok_same. }
    { done. }
    { by iApply proph_obs_true. }
    { iLeft. iPureIntro. by split. }
    { done. }
    { iIntros "_ !>". iFrame. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|]. iModIntro.
    wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
    iApply ("e" $! _ ((x₀, ζm) -:: xl) with "LFT LCNT TIME PROPH UNIQ E L I C [-] Obs").
    iFrame "T". iExists _. iSplit; [done|].
    by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.
End sum_any_deep.
