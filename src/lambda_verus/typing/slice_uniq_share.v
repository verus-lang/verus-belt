(** * Unique borrows inside the elements of a uniform slice place: the share-absorb

When the whole referent of the unique borrow at a position [Kf] of one element is shared at [α]
(the element is [pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β)]), the other elements get the
same shared-blocked referent: the body of each of their borrows is shared at [α]
([uniq_body_lift_share]) at its current value, and the shared view is dropped. The share of each
body takes later credits, paid by the packages minted by the [Skip]s of the rule ([max_usize] of
them). See [design_docs/slice-unfold-d8-design.md], §4.2 (m2). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From guarding.lib Require Import fractional.
From lrust.typing Require Export slice_uniq_absorb.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_ghost place_slice_uniq place_puniq uniq_bor slice_absorb_place place_share
  slice_share_place.
Set Default Proof Using "Type".

Section slice_uniq_share.
  Context `{!typeG Σ}.

  (** The node of a unique borrow at [β] whose whole referent is an unblocked leaf at its current
      value, to the shared-blocked referent at [α ⊑ β]. *)
  Lemma uniq_node_share {iv: bool} {𝔄} (ty: type 𝔄) α β l' y ξi tπ d g tid l E G :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[α]) -∗ α ⊑ β -∗ α ⊑ ty_lft ty -∗
    ⧖(d `max` g) -∗ G -∗ £(1 + d) -∗
    ltype_obownb [] true false false iv (UniqLty (OfTy ty) β) 0 (lty_pat (UniqLty (OfTy ty) β))
      (inr (l', inl (PlaceIn y), ξi)) tπ d g tid l ={E}=∗
    ltype_obownb [] true false false iv (UniqLty (ShrBlocked (OfTy ty) α) β) 0
      (lty_pat (UniqLty (ShrBlocked (OfTy ty) α) β)) (inr (l', inl (PlaceIn y), ξi)) tπ d g tid l ∗ G.
  Proof.
    iIntros (? HE) "#LFT #PROPH #UNIQ #Gα #Iαβ #Iαt #⧖ G £ H".
    cbn [ltype_obownb lty_pat lty_fold]. rewrite /uniq_bnodeb /uown_t /=.
    iDestruct "H" as (tπ') "(Pt & %Vv & Vp & ⧗ & TIME & T & #Ity & %d' & %g' & %Hle & [L Hc])".
    iDestruct (lc_split 1 d with "£") as "[£1 £d]".
    iDestruct (lc_weaken (d' + 1) with "£d") as "£d"; [lia|].
    have Vv' : ty_vvalid ty l' y. { move: Vv. by rewrite prfn_wit_inl. }
    iMod (uniq_body_lift_share E β ξi α ty y d' g' tid l' G _ HE Vv'
      with "LFT PROPH UNIQ Gα Iαβ Iαt [] G £1 £d L") as "[L $]".
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iModIntro. iExists tπ'. iFrame "Pt Vp ⧗ TIME T Ity". iSplit; [done|]. iExists d', g'.
    by iFrame.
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

  Lemma slice_uniq_share_bconv {iv: bool} {o 𝔄 𝔅} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β px b
      ζm ys q tπ d g tid l E G :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_fields Kf → lty_colok b lt' = true → Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[α]) -∗ α ⊑ β -∗ α ⊑ ty_lft ty -∗
    ⧖(d `max` g) -∗ ([∗ list] _ ∈ ys, £(1 + d)) -∗ G -∗
    ltype_obownb [] o false false iv (SliceAtLty lt px lt') 0 (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l ={E}=∗
    ltype_obownb [] o false false iv (SliceLty lt') 0 (lty_pat (SliceLty lt'))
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
    iApply (obown_plug_fields_upd Kf [] 0 _ _ _ _ _ _ y ζm _ _ d g tid _ E (£(1 + d) ∗ G)%I G
      with "[] [£ G] H"); [done| |by iFrame].
    iIntros (iv' tπ'' l'') "[£ G] H".
    by iApply (uniq_node_share with "LFT PROPH UNIQ Gα Iαβ Iαt ⧖ G £ H").
  Qed.

  (** ** The share-absorb at the whole referent of a unique borrow *)

  Lemma vplace_conv_slice_uniq_share_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β px c' :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_uend K = Some κ → pctx_fields Kf → lty_colok false lt' = true →
    max_usize ≤ c' → 0 < syn_bsize 𝔄 →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True α (α ⊑ β ∗ α ⊑ ty_lft ty) c'.
  Proof.
    intros lt lt' Hu HK Hc Hc' Hsz.
    split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl)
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
    { have := max_usize_len lh (length ys) (syn_bsize 𝔄) Hsz Hvl. lia. }
    iDestruct (pkg_split_list ys c' (2 + D) Hlen with "⧗x") as "Ps".
    iAssert (|={E}=> [∗ list] _ ∈ ys, £(1 + dh))%I with "[Ps]" as ">£s".
    { iApply big_sepL_fupd. iApply (big_sepL_impl with "Ps"). iIntros "!>" (j y _) "P".
      iMod (pkg_credits with "TIME P ⧖D") as "[£ _]"; [done|]. iModIntro.
      iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    iAssert (⧖(dh `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖D"). lia. }
    iMod (slice_uniq_share_bconv (o:=true) Kf ty α β px false ζm ys q tπ0 dh gh tid lh E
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
      referent ([max_usize] of them, the elements not zero-sized). *)
  Lemma ghost_vplace_slice_uniq_share_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
    pctx_fields Kf → lty_colok false lt = true →
    is_Some (pctx_uend K) → elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L α → lctx_lft_incl E L α β → 0 < syn_bsize 𝔄 →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[]
      (0 + max_usize + 2) (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HK Hc [κ Hu] Out Alv Alvα Incl Hsz.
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
    lctx_lft_alive E L α → lctx_lft_incl E L α β → 0 < syn_bsize 𝔄 →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost_skips. by apply ghost_vplace_slice_uniq_share_absorb. Qed.

End slice_uniq_share.
