(** * Unique borrows inside the elements of a uniform slice place: the share-absorb

When the whole referent of the unique borrow at a position [Kf] of one element is shared at [α]
(the element is [pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)]), the other elements get the
same shared-blocked referent: the body of each of their borrows is shared at [α]
([uniq_body_lift_share]) at its current value, and the shared view is dropped. The share of each
body takes later credits, paid by the packages minted by the [Skip]s of the rule ([max_usize] of
them). After [α], the column is unblocked at once at the same value
([unblock_tctx_vplace_slice_ushr]). The same holds in [Owned] mode, for the slice in a box
([type_vplace_slice_uniq_share_absorb_own_instr], [unblock_tctx_vplace_slice_ushr_own]). See [design_docs/slice-unfold-d8-design.md], §4.2 (m2). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From guarding.lib Require Import fractional.
From lrust.typing Require Export slice_uniq_absorb.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_ghost place_slice_uniq place_puniq uniq_bor slice_absorb_place place_share
  slice_share_place slice_uniq_unblock.
Set Default Proof Using "Type".

Section slice_uniq_share.
  Context `{!typeG Σ}.

  (** The node of a unique borrow at [β] whose whole referent is an unblocked leaf at its current
      value, to the shared-blocked referent at [α ⊑ β], in [Owned m] mode ([£m] for the laters of
      the body). *)
  Lemma uniq_node_share {iv: bool} bk m {𝔄} (ty: type 𝔄) α β l' y ξi tπ d g tid l E G :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[α]) -∗ α ⊑ β -∗ α ⊑ ty_lft ty -∗
    ⧖(d `max` g) -∗ G -∗ £(m + (1 + d)) -∗
    ltype_obownb bk true false false iv (UniqLty (OfTy ty) β) m (lty_pat (UniqLty (OfTy ty) β))
      (inr (l', inl (PlaceIn y), ξi)) tπ d g tid l ={E}=∗
    ltype_obownb bk true false false iv (UniqLty (ShrBlocked (OfTy ty) α) β) m
      (lty_pat (UniqLty (ShrBlocked (OfTy ty) α) β)) (inr (l', inl (PlaceIn y), ξi)) tπ d g tid l ∗ G.
  Proof.
    iIntros (? HE) "#LFT #PROPH #UNIQ #Gα #Iαβ #Iαt #⧖ G £ H".
    cbn [ltype_obownb lty_pat lty_fold]. rewrite /uniq_bnodeb /uown_t /=.
    iDestruct "H" as (tπ') "(Pt & %Vv & Vp & ⧗ & TIME & T & In)".
    iDestruct (lc_split m (1 + d) with "£") as "[£m £]".
    iMod (lc_fupd_elim_laterN with "£m In") as "(#Ity & %d' & %g' & %Hle & [L Hc])".
    iDestruct (lc_split 1 d with "£") as "[£1 £d]".
    iDestruct (lc_weaken (d' + 1) with "£d") as "£d"; [lia|].
    have Vv' : ty_vvalid ty l' y. { move: Vv. by rewrite prfn_wit_inl. }
    iMod (uniq_body_lift_share E β ξi α ty y d' g' tid l' G _ HE Vv'
      with "LFT PROPH UNIQ Gα Iαβ Iαt [] G £1 £d L") as "[L $]".
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iModIntro. iExists tπ'. iFrame "Pt Vp ⧗ TIME T". iSplit; [done|]. iNext. iFrame "Ity".
    iExists d', g'. by iFrame.
  Qed.

  (** ** The refinement and the receipts *)

  Lemma lty_rfn_ushare {𝔄 𝔅} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β px xs ζm q :
    lty_rfn (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) xs ζm q =
    lty_rfn (SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty) β)) px
      (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) xs ζm q.
  Proof.
    have := lty_rfn_share_absorb (pctx_app Kf (PUniq β PHole)) ty α px xs ζm q.
    by rewrite !pctx_plug_app.
  Qed.

  Lemma lty_num_receipts_ushare {𝔄 𝔇} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β px e mm :
    pctx_fields Kf →
    lty_num_receipts (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) e mm ≤
    lty_num_receipts (SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty) β)) px
      (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) e mm.
  Proof.
    intros HK. cbn [lty_num_receipts].
    have H1 := lty_ncol_plug_fields_eq Kf (UniqLty (ShrBlocked (OfTy ty) α) β) (UniqLty (OfTy ty) β)
      e mm HK.
    have H2 := lty_num_receipts_plug_fields_ge Kf (UniqLty (ShrBlocked (OfTy ty) α) β) e mm HK.
    simpl in H1, H2. lia.
  Qed.

  (** ** The node: the focused slice place to the uniform one *)

  Lemma slice_uniq_share_bconv {iv: bool} {o 𝔄 𝔅} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β px b m
      ζm ys q tπ d g tid l E G :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_fields Kf → lty_colok b lt' = true → Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[α]) -∗ α ⊑ β -∗ α ⊑ ty_lft ty -∗
    ⧖(d `max` g) -∗ ([∗ list] _ ∈ ys, £(m + (1 + d))) -∗ G -∗
    ltype_obownb [] o false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l ={E}=∗
    ltype_obownb [] o false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
      (lty_rfn (SliceLty lt') ys ζm q) tπ d g tid l ∗ G.
  Proof.
    intros lt lt' HK Hc ? HE. rewrite (lty_rfn_ushare Kf ty α β px ys ζm q).
    subst lt lt'. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth.
    iIntros "#LFT #PROPH #UNIQ #Gα #Iαβ #Iαt #⧖ £s G (_ & %tπs & %Ht & B)".
    iMod (big_sepL2_upd_thread with "[] £s B G") as "[B $]"; [by rewrite length_imap| |].
    2:{ iModIntro. iExists tπs. by iFrame. }
    iIntros "!>" (j e tπ' He _) "£ H G".
    rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
    destruct (decide (j = px_len px 0)) as [->|Hj].
    { iModIntro. iFrame "G". destruct o; [done|by rewrite (ltype_obownb_colok_o [] false false b)]. }
    rewrite !lty_rfn_plug !lty_pat_plug /=.
    iApply (obown_plug_fields_upd Kf [] m _ _ _ _ _ _ y ζm _ _ d g tid _ E (£(m + (1 + d)) ∗ G)%I G
      with "[] [£ G] H"); [done| |by iFrame].
    iIntros (iv' tπ'' l'') "[£ G] H".
    by iApply (uniq_node_share [] m with "LFT PROPH UNIQ Gα Iαβ Iαt ⧖ G £ H").
  Qed.

  (** ** The share-absorb at the whole referent of a unique borrow *)

  Lemma vplace_conv_slice_uniq_share_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β px c' :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_uend K = Some κ → pctx_fields Kf → lty_colok false lt' = true →
    max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True α (α ⊑ β ∗ α ⊑ ty_lft ty) c'.
  Proof.
    intros lt lt' Hu HK Hc Hc'.
    split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #[Iαβ Iαt] #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Huok := lty_hok_uend K κ _ Hu Huk.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty lt px lt'. set X' := SliceLty lt'.
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X' /lt /lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_ushare.
    cbv beta. rewrite Hr.
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] _]".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold X)])%I as "#Gk'".
    { iApply (guards_transitive with "Gk").
      iApply llftl_incl_glb; (iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]);
        [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    have ?: lazyE ⊆ E by set_solver.
    have ?: ↑timeN ⊆ E by set_solver.
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_split with "£") as "[£D £1]".
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    have Hlen : length ys ≤ c'.
    { have := max_usize_slice_len ys (Hpmv (or_introl (mk_is_Some _ _ Hu))). lia. }
    iDestruct (pkg_split_list ys c' (2 + D) Hlen with "⧗x") as "Ps".
    iAssert (|={E}=> [∗ list] _ ∈ ys, £(1 + dh))%I with "[Ps]" as ">£s".
    { iApply big_sepL_fupd. iApply (big_sepL_impl with "Ps"). iIntros "!>" (j y _) "P".
      iMod (pkg_credits with "TIME P ⧖D") as "[£ _]"; [done|]. iModIntro.
      iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    iAssert (⧖(dh `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖D"). lia. }
    iMod (slice_uniq_share_bconv (o:=true) Kf ty α β px false 0 ζm ys q tπ0 dh gh tid lh E
      (fractional.half γh) with "LFT PROPH UNIQ Hα Iαβ Iαt ⧖h £s H2 N") as "[N H2]"; [done..|].
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ζl; by rewrite app_nil_r|]. iSplit; [done|].
    iSplitR; [done|]. iIntros "_".
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X ys ζm q) dh gh []
      1%Qp (fractional.half γh) with "[%] [%] [] [] [N H2]") as "(C' & H1 & H2)".
    { intros ζl. by rewrite app_nil_r. }
    { done. }
    { by iApply proph_obs_true. }
    { done. }
    { iIntros "_".
      iAssert (prfn_mobs (lty_rfn X ys ζm q)) as "#Mo'"; [done|].
      rewrite -Hr.
      iMod (ltype_bown_obs_keep X' URoot false with "[] N") as "(#Ob & %Hbd & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|by rewrite Hr|].
      iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
      { iNext. iApply (pat_ok_sub with "Ok"). apply pat_blk_absorb. }
      iModIntro. iExists tπ0. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iFrame "H2". iNext. iEval (rewrite -Hf).
      iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf Hr. exact Hcm. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iFrame "G". iSplitL; [|by iApply proph_obs_true].
    rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'". iFrame "C'".
    iSplit; [iPureIntro; by apply lty_feq_ufeq, (lty_uok_feq _ URoot)|]. iApply utok_slice_nil.
  Qed.

  (** The share-absorb at the whole referent of a unique borrow of a slice: the other elements get
      the shared-blocked referent of the unique borrow (at [β]) at the position [Kf] of the focused
      element, shared at [α]. One package per element pays the later credits of the share of its
      referent ([max_usize] of them). *)
  Lemma ghost_vplace_slice_uniq_share_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_fields Kf → lty_colok false lt = true →
    is_Some (pctx_uend K) → elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L α → lctx_lft_incl E L α β →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[]
      (0 + max_usize + 2) (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HK Hc [κ Hu] Out Alv Alvα Incl.
    have Hc' : lty_colok false lt' = true by apply (lty_colok_plug_fields Kf false (UniqLty (OfTy ty) β)).
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmWIPX E L p K (SliceAtLty lt px lt')
      (SliceLty lt') +[] +[] -[] (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _, True) (λ _ _ _, True) True 0 α (α ⊑ β ∗ α ⊑ ty_lft ty)%I max_usize)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ [] _ _. by destruct a.
    - iIntros "L E". iDestruct (Incl with "L E") as "#I". iDestruct (Out with "L E") as "#Out".
      iModIntro. iFrame "I". by iApply elctx_interp_ty_outlives_E.
    - exact Alv.
    - exact Alvα.
    - rewrite /lt /lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_ushare.
    - apply lty_blk_ok_absorb.
    - by apply (pctx_hnsl_uend K κ).
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - done.
    - by iIntros.
    - by apply (vplace_conv_slice_uniq_share_absorb K κ).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_uniq_share_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_fields Kf → lty_colok false lt = true →
    is_Some (pctx_uend K) → elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L α → lctx_lft_incl E L α β →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost_skips. by apply ghost_vplace_slice_uniq_share_absorb. Qed.

  (** In [Owned] mode at the end of the allocation ([pctx_ltail K], e.g. the slice in a box): the
      node at the hole; one package per element pays the later credits of the share of its
      referent and the laters of the body of its borrow. *)
  Lemma vplace_conv_slice_uniq_share_absorb_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β px c' :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_ltail K = true → pctx_fields Kf → lty_colok false lt' = true →
    max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True α (α ⊑ β ∗ α ⊑ ty_lft ty) c'.
  Proof.
    intros lt lt' Htl HK Hc Hc'.
    split; [intros Hx; by rewrite (pctx_ltail_xseen K Htl) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE Hdl [Hdh Hgh] Hvf Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #[Iαβ Iαt] #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Hu := pctx_ltail_uend K Htl.
    have Hvt : pctx_vfat K = true by apply pctx_ltail_vfat.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty lt px lt'. set X' := SliceLty lt'.
    set m := pctx_hmode K 0.
    have Hm : m ≤ D by have := pctx_hmode_le K 0; lia.
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_ushare.
    cbv beta.
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok]. rewrite Hvt. rewrite Hvt in Hvf.
    rewrite (Hvf I).
    rewrite (ltype_bown_nonleaf false X) // (ltype_bown_nonleaf false X') //.
    have ?: lazyE ⊆ E by set_solver.
    have ?: ↑timeN ⊆ E by set_solver.
    iAssert (G &&{↑NllftG}&&> @[α])%I as "#Gα".
    { iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r. }
    have Hlen : length ys ≤ c'.
    { have := max_usize_slice_len ys (Hpmv (or_intror Htl)). lia. }
    iDestruct (pkg_split_list ys c' (2 + D) Hlen with "⧗x") as "Ps".
    iAssert (|={E}=> [∗ list] _ ∈ ys, £(m + (1 + dh)))%I with "[Ps]" as ">£s".
    { iApply big_sepL_fupd. iApply (big_sepL_impl with "Ps"). iIntros "!>" (j y _) "P".
      iMod (pkg_credits with "TIME P ⧖D") as "[£ _]"; [done|]. iModIntro.
      iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    iAssert (⧖(dh `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖D"). lia. }
    rewrite Hr.
    iMod (slice_uniq_share_bconv Kf ty α β px false m ζm ys q tπh dh gh tid lh E G
      with "LFT PROPH UNIQ Gα Iαβ Iαt ⧖h £s G H") as "[N G]"; [done..|].
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ζl Hrs; by rewrite app_nil_r|].
    iSplit; [iPureIntro; split; [apply hole_cond_same|left; by apply pctx_ltail_uexcl]|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". iSplitL "N"; [by rewrite -Hr|].
    by iApply proph_obs_true.
  Qed.

  Lemma ghost_vplace_slice_uniq_share_absorb_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_fields Kf → lty_colok false lt = true → pctx_hnsl K → pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L α → lctx_lft_incl E L α β →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[]
      (0 + max_usize + 2) (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HK Hc Hh Htl Out Alv Alvα Incl.
    have Hc' : lty_colok false lt' = true by apply (lty_colok_plug_fields Kf false (UniqLty (OfTy ty) β)).
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmWIPX E L p K (SliceAtLty lt px lt')
      (SliceLty lt') +[] +[] -[] (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _, True) (λ _ _ _, True) True 0 α (α ⊑ β ∗ α ⊑ ty_lft ty)%I max_usize)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ [] _ _. by destruct a.
    - iIntros "L E". iDestruct (Incl with "L E") as "#I". iDestruct (Out with "L E") as "#Out".
      iModIntro. iFrame "I". by iApply elctx_interp_ty_outlives_E.
    - exact Alv.
    - exact Alvα.
    - rewrite /lt /lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_ushare.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - done.
    - by iIntros.
    - by apply vplace_conv_slice_uniq_share_absorb_own.
    - by iIntros.
  Qed.

  (** The share-absorb through the unique borrows of a column in [Owned] mode (the slice in a
      box): as [type_vplace_slice_uniq_share_absorb_instr], at [pctx_ltail K]. *)
  Lemma type_vplace_slice_uniq_share_absorb_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_fields Kf → lty_colok false lt = true → pctx_hnsl K → pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L α → lctx_lft_incl E L α β →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost_skips. by apply ghost_vplace_slice_uniq_share_absorb_own. Qed.

  (** ** The column unblock

      After [α], the column [SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))] is
      unblocked at once, to [SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))] at the same value: the
      borrow of every element is opened at [β] and its shared-blocked body folded back by the
      inheritance of the share. The borrows of all the elements are opened at once, so that one
      later credit strips the laters of all their bodies ([gopen]). *)

  (** The opening form of [cpd_own_unblock_fold_gen]: the body of the borrow opened behind one
      later. *)
  Lemma cpd_own_unblock_fold_open {𝔄} (ty: type 𝔄)
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (Φ: proph btree → ~~𝔄 → nat → nat → iProp Σ) κ κ' ξi p r tπ d g tid l :
    (∀ tπ' x₀ G, Timeless G → cpd_meta ty r x₀ l →
      ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
        (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ pat_ok κ p -∗ [†κ] -∗ G -∗
        ⧖(S d `max` g) -∗ node p r tπ' d g tid l ={lazyE}=∗
          G ∗ ∃ x d' g', Φ tπ' x d' g' ∗ ⌜syn_pmeta x = syn_pmeta x₀⌝ ∗
            ⧖(S d' `max` g') ∗ rbytes ty x l ∗ ty.(ty_gho_own) x d' g' tid) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ κ' ⊑ ty_lft ty -∗ pat_ok κ p -∗ [†κ] -∗
    cpd_own_t κ' ξi ty p node r tπ d g tid l -∗
    gopen lazyE @[κ'] (λ G0, G0 ∗ ∃ tπ' x d' g' idx, ⌜bt_agree tπ tπ'⌝ ∗ Φ tπ' x d' g' ∗
      ⌜syn_pmeta x = prfn_pmeta r⌝ ∗ ⧖(S d' `max` g') ∗ uniq_body ty x ξi d' g' idx κ' tid l)%I.
  Proof.
    intros Hfold. iIntros "#LFT #PROPH #UNIQ #Iκ #Ok #†κ Own" (G ?) "#Gκ' G".
    iAssert (G &&{↑NllftG}&&> @[ty_lft ty])%I as "#Gty". { by iApply (guards_transitive with "Gκ'"). }
    iDestruct "Own" as (x₀ κp γ γf idx ζl) "(#Incl & _ & %Hcm & _ & Tok & [Gh %Hdep0] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gκ' G Tok Bor") as "[Tok G]";
      [rewrite /lazyE; solve_ndisj|].
    iMod (frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]"; [rewrite /lazyE; solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Ghh Gκ'") as "#Hκ'".
    iDestruct (guards_transitive with "Ghh Gty") as "#Hty".
    have ?: Inhabited (~~𝔄) := populate x₀.
    iMod (proph_idx_bor_gen_acc_rebody_guarded lazyE κ' (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ)
      idx _ (uniq_gbody κp ty (syn_pmeta x₀) tid l) with "LFT UNIQ Hκ' Tok Bor H1") as (wπ) "[Body Close]";
      [rewrite /lazyE; solve_ndisj|].
    iModIntro. iExists _. iFrame "Body". iIntros "Body".
    iDestruct "Body" as "[Body|[Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iDestruct "Body" as (p1 r1 t1) "(_ & _ & _ & _ & Gh' & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    iDestruct (cpd_contents_guarded with "Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖1 & (%t1' & %Hag & N))"; [done|].
    iMod (Hfold _ x₀ with "LFT PROPH UNIQ Hty Ok †κ H2 ⧖1 N")
      as "[H2 (%x & %d2 & %g2 & Eqz & %Hpm & #⧖2 & Pt & Gho)]"; [done|].
    iMod (ghost_var_update_halves (lstate_triv x) with "Gh Gh'") as "[Gh Gh']".
    iMod (uniq_gbody_triv_close_ex κp ty γ tid l x d2 g2 d2 g2 γ with "Gh' [Pt Gho]")
      as (fbs Hfbs) "Body".
    { iNext. iApply (uniq_payload_intro with "[] Gho Pt").
      iApply (persistent_time_receipt_mono with "⧖2"). lia. }
    iSpecialize ("Close" $! (uniq_cell x d2 g2 γ) (uniq_cellπ x fbs d2 g2 γ)).
    iMod (fupd_mask_mono with "(Close [] [Body] [Tf])") as (idx') "(Tok & #Bor' & H1)";
      [rewrite /lazyE; solve_ndisj|by iApply uniq_pc_upd_cellπ| | |].
    { by rewrite -Hpm. }
    { iIntros "!>" (c2 w2) "P". iModIntro. iNext. iRight. iFrame. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [rewrite /lazyE; solve_ndisj|].
    iModIntro. iExists t1', x, d2, g2, idx'. iFrame "Eqz". iSplit; [done|].
    iSplit; [iPureIntro; destruct Hcm as [-> _]; done|].
    iSplit; [iApply (persistent_time_receipt_mono with "⧖2"); lia|].
    iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗ [Bor']").
    - rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x₀). iFrame.
    - by rewrite /uniq_persγ Hpm (uniq_idx_bor_gen_retarget _ _ x₀).
  Qed.

  (** The opening form of [shr_blocked_uniq_unblock]. *)
  Lemma shr_blocked_uniq_unblock_open {𝔄} κ ξi (ty: type 𝔄) α lr d g tid l :
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ κ ⊑ ty_lft ty -∗ [†α] -∗
    shr_blocked_uniq κ ξi ty α lr d g tid l -∗
    gopen lazyE @[κ] (λ G0, G0 ∗ ofty_uniq κ ξi ty lr d g tid l)%I.
  Proof.
    iIntros "#LFT #PROPH #UNIQ #Iκ #†α U".
    destruct lr as [y|x0 f fb]; [|done]. rewrite /shr_blocked_uniq. iDestruct "U" as "[_ U]".
    iDestruct (cpd_own_meta with "U") as "[%Hm U]". destruct Hm as (x₀ & Hm0 & Hpv & _).
    iDestruct (cpd_own_ex with "U") as (tπ) "U".
    iDestruct (cpd_own_unblock_fold_open ty (leaf_cnode ty) (λ _ x d' g', ⌜x = y ∧ d' = d ∧ g' = g⌝)%I
      α κ ξi (PatShrBlocked α PatLeaf) (inl (PlaceIn y)) tπ d g tid l
      with "LFT PROPH UNIQ Iκ [] †α U") as "O".
    { iIntros (tπ' x₁ G' ? [Hm1 _]) "_ _ _ _ _ †α G' #⧖ N".
      iDestruct "N" as (bπ Ht x' fbs) "(%Hx & _ & %Hb & _ & _ & _ & Inh)".
      simpl in Hx. subst x'.
      iMod (fupd_mask_mono with "(Inh †α)") as "[Pt Gho]"; [apply lazyB_lazyE|].
      iModIntro. iFrame "G'". iExists y, d, g. iSplit; [done|].
      iSplit; [by rewrite prfn_pmeta_inl in Hm1|]. iFrame "⧖ Gho". by iApply vbytes_frz_own. }
    { rewrite /pat_ok /=. iSplit; [iApply guards_refl|done]. }
    iApply (gopen_mono with "[] O").
    iIntros (G0) "[$ (%t & %x & %d' & %g' & %idx & _ & [-> [-> ->]] & %Hpm & _ & Body)] !>".
    rewrite /ofty_uniq. iExists y, idx. iFrame "Body".
    iPureIntro. split; [done|]. split; [by rewrite Hpm prfn_pmeta_inl|]. by rewrite Hpm Hm0.
  Qed.

  (** [lgopen m E P Z]: an opening ([gopen]) available once [m] laters are stripped (the body of
      a node in [Owned m] mode). Openings are combined, so that [£m] strips the laters of all of
      them. *)
  Definition lgopen (m: nat) (E: coPset) (P: iProp Σ) (Z: iProp Σ → iProp Σ) : iProp Σ :=
    ∃ A: iProp Σ, ▷^m A ∗ (A -∗ gopen E P Z).

  Lemma lgopen_mono m E P (Z Z': iProp Σ → iProp Σ) :
    (∀ G0, Z G0 ={E}=∗ Z' G0) -∗ lgopen m E P Z -∗ lgopen m E P Z'.
  Proof.
    iIntros "W (%A & A & O)". iExists A. iFrame "A". iIntros "A".
    iApply (gopen_mono with "W"). by iApply "O".
  Qed.

  Lemma lgopen_intro m E P (Z: iProp Σ → iProp Σ) : gopen E P Z -∗ lgopen m E P Z.
  Proof. iIntros "O". iExists True%I. iSplit; [by iApply bi.laterN_intro|]. by iIntros "_". Qed.

  Lemma lgopen_sep m E P (Z1 Z2: iProp Σ → iProp Σ) :
    ↑NllftG ⊆ E →
    lgopen m E P Z1 -∗ lgopen m E P Z2 -∗
    lgopen m E P (λ G0, ∃ G1 G2, Z1 G1 ∗ Z2 G2 ∗ (G1 -∗ G2 ={E}=∗ G0))%I.
  Proof.
    iIntros (HE) "(%A1 & A1 & O1) (%A2 & A2 & O2)". iExists (A1 ∗ A2)%I.
    iSplitL "A1 A2"; [iNext; iFrame|]. iIntros "[A1 A2]".
    iApply (gopen_sep with "(O1 A1) (O2 A2)"). done.
  Qed.

  Lemma lgopen_run m E E' P Z G :
    Timeless G → E ⊆ E' →
    (G &&{↑NllftG}&&> P) -∗ G -∗ £m -∗ £1 -∗ lgopen m E P Z ={E'}=∗ Z G.
  Proof.
    iIntros (? HE) "#Gd G £m £ (%A & A & O)". iMod (lc_fupd_elim_laterN with "£m A") as "A".
    iApply (gopen_run with "Gd G £ (O A)"); done.
  Qed.

  (** The node of [UniqLty (ShrBlocked (OfTy ty) α) β] in [Owned m] mode once [α] has ended, at
      the same byte tree. *)
  Lemma uniq_node_shr_unblock_open {iv: bool} bk m {𝔄} (ty: type 𝔄) α β (v: ~~(uniq_borₛ 𝔄)) ζm q
      tπ d g tid l :
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗
    ltype_obownb bk true false false iv (UniqLty (ShrBlocked (OfTy ty) α) β) m
      (lty_pat (UniqLty (ShrBlocked (OfTy ty) α) β)) (lty_rfn (UniqLty (ShrBlocked (OfTy ty) α) β) v ζm q)
      tπ d g tid l -∗
    lgopen m lazyE @[β] (λ G0, G0 ∗ ltype_obownb bk true false false iv (UniqLty (OfTy ty) β) m
      (lty_pat (UniqLty (OfTy ty) β)) (lty_rfn (UniqLty (OfTy ty) β) v ζm q) tπ d g tid l)%I.
  Proof.
    iIntros "#LFT #PROPH #UNIQ #†α H".
    cbn [ltype_obownb lty_pat lty_fold lty_rfn]. rewrite /uniq_bnodeb /uown_t /=.
    iDestruct "H" as (tπ') "(Pt & %Vv & Vp & ⧗ & TIME & T & In)".
    iExists _. iFrame "In". iIntros "(#Ity & %d' & %g' & %Hle & [L Hc])".
    iDestruct (shr_blocked_uniq_unblock_open β (uniq_bor_ξi v) ty α (PlaceIn (uniq_bor_current v)) d' g' tid
      (uniq_bor_thin_ptr v) with "LFT PROPH UNIQ Ity †α [L]") as "O".
    { rewrite /shr_blocked_uniq. iExact "L". }
    iApply (gopen_mono with "[Pt Vp ⧗ TIME T Hc] O").
    iIntros (G0) "[$ L] !>". iExists tπ'. iFrame "Pt Vp ⧗ TIME T". iSplit; [done|].
    iNext. iFrame "Ity". iExists d', g'. by iFrame.
  Qed.

  (** An opening at a position [Ke] of an element (struct fields), at the same byte tree and
      depths. *)
  Lemma obown_plug_fields_lgopen {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      P tπ d g tid l :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, ltype_obownb bk true false false iv X m p r tπ d g tid l -∗
      lgopen m lazyE P (λ G0, G0 ∗ ltype_obownb bk true false false iv X' m p' r' tπ d g tid l)) -∗
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    lgopen m lazyE P (λ G0, G0 ∗ ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p')
      (pctx_rfn Ke x ζm q r') tπ d g tid l).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', x, q, tπ, l, HK |- *; simpl in HK; try done.
    { iIntros "HX". iApply "HX". }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "HX (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & Pd)".
    iDestruct (IH with "HX K") as "O"; [done|].
    iApply (lgopen_mono with "[B A Pd] O").
    iIntros (G0) "[$ K] !>". rewrite (ltype_obown_gstruct_field bk). iExists tπsb, tπk, tπsa, bs.
    iSplit; [iPureIntro; exact Ht|]. by iFrame.
  Qed.

  (** The unblock of the borrow at a position [Kf] of an element (struct fields). *)
  Lemma elem_uniq_shr_unblock_open {iv: bool} bk m {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β y
      ζm q tπ d g tid l :
    pctx_fields Kf →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗
    ltype_obownb bk true false false iv (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)) m
      (lty_pat (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)))
      (lty_rfn (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)) y ζm q) tπ d g tid l -∗
    lgopen m lazyE @[β] (λ G0, G0 ∗ ltype_obownb bk true false false iv
      (pctx_plug Kf (UniqLty (OfTy ty) β)) m (lty_pat (pctx_plug Kf (UniqLty (OfTy ty) β)))
      (lty_rfn (pctx_plug Kf (UniqLty (OfTy ty) β)) y ζm q) tπ d g tid l)%I.
  Proof.
    iIntros (HK) "#LFT #PROPH #UNIQ #†α H". rewrite !lty_rfn_plug !lty_pat_plug.
    iApply (obown_plug_fields_lgopen Kf bk m _ (UniqLty (OfTy ty) β) _ (lty_pat (UniqLty (OfTy ty) β)) _
      (lty_rfn (UniqLty (OfTy ty) β) (pctx_get Kf y) ζm (pctx_path Kf q)) y ζm q with "[] H"); [done|].
    iIntros (iv' tπ' l') "H". by iApply (uniq_node_shr_unblock_open with "LFT PROPH UNIQ †α H").
  Qed.

  (** The elements at the offsets [k + j]. *)
  Lemma elems_uniq_shr_unblock_open {iv: bool} bk m {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β
      ζm q k (ys: list (~~𝔄)) tπs d g tid (l: thin_ptr) (sz: nat) :
    pctx_fields Kf →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb bk true false false iv
      (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)) m
      (lty_pat (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)))
      (lty_rfn (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)) y ζm (fcode (k + j) ++ q))
      tπ d g tid (l +ₗ ((k + j) * sz)%nat)) -∗
    lgopen m lazyE @[β] (λ G0, G0 ∗ [∗ list] j ↦ y; tπ ∈ ys; tπs,
      ltype_obownb bk true false false iv (pctx_plug Kf (UniqLty (OfTy ty) β)) m
        (lty_pat (pctx_plug Kf (UniqLty (OfTy ty) β)))
        (lty_rfn (pctx_plug Kf (UniqLty (OfTy ty) β)) y ζm (fcode (k + j) ++ q))
        tπ d g tid (l +ₗ ((k + j) * sz)%nat))%I.
  Proof.
    intros HK. revert k tπs. induction ys as [|y ys IH]; intros k tπs; iIntros "#LFT #PROPH #UNIQ #†α H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iApply lgopen_intro. iApply gopen_intro.
      iIntros (G0) "G0 !>". by iFrame "G0".
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r.
      iDestruct (elem_uniq_shr_unblock_open with "LFT PROPH UNIQ †α H1") as "O1"; [done|].
      iDestruct (IH (S k) with "LFT PROPH UNIQ †α [H]") as "O2".
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iDestruct (lgopen_sep with "O1 O2") as "O"; [apply lazyE_NllftG|].
      iApply (lgopen_mono with "[] O").
      iIntros (G0) "(%G1 & %G2 & [G1 H1] & [G2 H2] & Back)".
      iMod ("Back" with "G1 G2") as "$". iModIntro.
      rewrite big_sepL2_cons Nat.add_0_r. iFrame "H1".
      iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". by rewrite Nat.add_succ_r.
  Qed.

  Lemma slice_uniq_shr_unblock_bown {iv: bool} {o v} bk m {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α
      β ζm (ys: list (~~𝔄)) q tπ d g tid l :
    pctx_fields Kf →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗
    ltype_obownb bk o false v iv (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) m
      (lty_pat (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))))
      (lty_rfn (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) ys ζm q) tπ d g tid l -∗
    lgopen m lazyE @[β] (λ G0, G0 ∗ ltype_obownb bk o false v iv
      (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) m (lty_pat (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))))
      (lty_rfn (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) ys ζm q) tπ d g tid l)%I.
  Proof.
    iIntros (HK) "#LFT #PROPH #UNIQ #†α H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    iDestruct (elems_uniq_shr_unblock_open bk m Kf ty α β ζm q 0 ys tπs d g tid l (syn_bsize 𝔄)
      with "LFT PROPH UNIQ †α [H]") as "O"; [done|..].
    { iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H". iExact "H". }
    iApply (lgopen_mono with "[] O"). iIntros (G0) "[$ H] !>".
    iExists tπs. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H". iExact "H".
  Qed.

  Lemma lty_wfg_slice_ushr_unblock s {𝔄 𝔇} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β :
    pctx_fields Kf →
    lty_wfg s (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) →
    lty_wfg s (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))).
  Proof.
    intros HK. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
    split_and!; try done.
    - change (UniqLty (OfTy ty) β) with (pctx_plug (PUniq β PHole) (OfTy ty)).
      change (UniqLty (ShrBlocked (OfTy ty) α) β) with (pctx_plug (PUniq β PHole) (ShrBlocked (OfTy ty) α)) in Hw.
      rewrite -pctx_plug_app. rewrite -pctx_plug_app in Hw.
      eapply (lty_wfg_plug_change _ _ (ShrBlocked (OfTy ty) α)); [done|exact Hw|].
      eapply (lty_wfg_leaf _ (ShrBlocked (OfTy ty) α)); [done|done|]. by eapply lty_wfg_plug.
    - eapply lty_colok_plug_fields; [done| |exact Hc]. done.
  Qed.

  Lemma lty_rfn_slice_ushr_unblock {𝔄 𝔇} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β ys ζm q :
    lty_rfn (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) ys ζm q =
    lty_rfn (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) ys ζm q.
  Proof. cbn [lty_rfn]. f_equal. apply imap_ext=> j y _. by rewrite !lty_rfn_plug. Qed.

  (** The column unblock at the whole referent of a unique borrow of a slice: after [α], the
      referent of the unique borrow (at [β]) at the position [Kf] of every element is given back
      by the inheritance of its share, at the same value. *)
  Lemma unblock_tctx_vplace_slice_ushr {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Kf → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L β → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (HKf Hh [κu Hu] Alv0 Alvβ Un G tid [x xl] ?)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set lt := SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)).
    set lt' := SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β)).
    have ? := pctx_fields_noshr Kf HKf.
    have Alv := lctx_lft_alive_intersect _ _ _ _ Alv0 Alvβ.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_ushr_unblock _ Kf ty α β); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hr : ∀ ys q, lty_rfn lt' ys ζm q = lty_rfn lt ys ζm q.
    { intros ys q. apply lty_rfn_slice_ushr_unblock. }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + 1.
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Kf (UniqLty (ShrBlocked (OfTy ty) α) β) (UniqLty (OfTy ty) β)
        (pctx_vne K) (pctx_vnmm K) HKf.
      simpl. intros Hn0. rewrite !Nat.add_1_r /= in Hn0. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1 + 1) with "£") as "[£a £g]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[β])%I as "#Hβ".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have -> : bkh = [] by apply Hvf; rewrite /pctx_uvfat Hu.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm.
    iDestruct (slice_uniq_shr_unblock_bown [] 0 Kf ty α β ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKf
      with "LFT PROPH UNIQ †α Hb") as "O".
    iMod lc_zero as "£0".
    iMod (lgopen_run with "Hβ H2 £0 £g O") as "[H2 Hb]"; [solve_ndisj|].
    iMod ("Cl" $! lt' (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) dh gh D tπ
      with "[%] [//] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. by rewrite Hr. }
    { by rewrite Hr. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { by intros _. }
    { iApply proph_obs_true=> π. by rewrite Hr. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Kf (lty_pat (UniqLty (OfTy ty) β))) //
        (pat_okeys_plug Kf (lty_pat (UniqLty (ShrBlocked (OfTy ty) α) β))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    { by rewrite Hcm Hr. }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((x₀, ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ D with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      iExact "Own". }
    iApply (proph_obs_impl with "Obs'")=> π Hf /=. by split.
  Qed.

  (** The column unblock of [unblock_tctx_vplace_slice_ushr] in [Owned] mode, at the whole pointee
      of a box (also the tail of a struct there, or a split part: [pctx_box_tail K]): the bodies
      of the elements' borrows are under the [mh] laters of the mode, stripped at once by one
      [£mh] ([lgopen]); the byte tree does not change. *)
  Lemma unblock_tctx_vplace_slice_ushr_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Kf → pctx_hnsl K → pctx_box_tail K = true →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L β → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (HKf Hh Hbw Alv0 Alvβ Un G tid [x xl] ?)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_box_tail_uend K Hbw.
    set lt := SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)).
    set lt' := SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β)).
    have ? := pctx_fields_noshr Kf HKf.
    have Alv := lctx_lft_alive_intersect _ _ _ _ Alv0 Alvβ.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_ushr_unblock _ Kf ty α β); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hr : ∀ ys q, lty_rfn lt' ys ζm q = lty_rfn lt ys ζm q.
    { intros ys q. apply lty_rfn_slice_ushr_unblock. }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + 1.
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Kf (UniqLty (ShrBlocked (OfTy ty) α) β) (UniqLty (OfTy ty) β)
        (pctx_vne K) (pctx_vnmm K) HKf.
      simpl. intros Hn0. rewrite !Nat.add_1_r /= in Hn0. lia. }
    set mh := pctx_hmode K 0.
    have Hmd : mh ≤ pctx_dlev K by have := pctx_hmode_le K 0; lia.
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    have Hvc := pctx_vacc_cred_le K D.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (advance_credits D - pctx_vacc_cred K D)) with "£")
      as "[£a £r]"; [rewrite /advance_credits; lia|].
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[β])%I as "#Hβ".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_xbacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [done|done|solve_ndisj|exact Hpm|solve_lshape|..].
    { intros _ Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (lc_weaken (mh + 1) with "£r") as "[£m £g]"; [rewrite /advance_credits; nia|].
    iEval (rewrite (pctx_kind_owned K) //) in "Hb".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    iEval (cbn [hole_bown]) in "Hb".
    iDestruct (slice_uniq_shr_unblock_bown [] mh Kf ty α β ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKf
      with "LFT PROPH UNIQ †α Hb") as "O".
    iMod (lgopen_run with "Hβ H2 £m £g O") as "[H2 Hb]"; [solve_ndisj|].
    iMod ("Cl" $! lt' (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) dh gh D [] 1%Qp True%I None tπh
      with "[%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [] G' P [] [Hb]") as "(Own & H1 & _)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. by rewrite app_nil_r Hr. }
    { by rewrite Hr. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { lia. }
    { rewrite Hr. split; [apply hole_cond_same|left; by apply pctx_box_tail_uexcl]. }
    { intros Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    { iApply proph_obs_true=> π. by rewrite Hr. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Kf (lty_pat (UniqLty (OfTy ty) β))) //
        (pat_okeys_plug Kf (lty_pat (UniqLty (ShrBlocked (OfTy ty) α) β))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown]. iExact "Hb". }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((x₀, ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ D with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      iExact "Own". }
    iApply (proph_obs_impl with "Obs'")=> π Hf /=. by split.
  Qed.

End slice_uniq_share.
