(** * Enums inside the elements of uniform slice places

The enums at a position [Ke] of every element of a uniform slice place (reached by struct fields,
[pctx_fields Ke]) are lifted at once to enums at any variant, [SliceLty (pctx_plug Ke (OfTy
(enum_ty EL tyl)))] to [SliceLty (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)))],
and folded back, with the value unchanged: the column form of [tctx_oplace_ofty_sumany] and of
[vplace_conv_sumany_fold]. Each element keeps its byte tree: the tree of the leaf of an enum is
the leaf of its bytes, and so is the tree of the sum node at the variant of the value with the
leaf of the payload ([bt_mid_leaf]). An enum at any variant is not well formed in a view, so the
lift is stated outside views ([PctxNoShr K]), as [type_sum_sumany_vplace_instr].

A column inside the payload of a variant [j] of the enums (at the position [Kc] of the payload) is
blocked by the absorb at a component ([type_vplace_slice_absorb_sumany_instr]) or frozen
([type_vplace_slice_freeze_sumany_instr]): the elements at variant [j] get a blocked leaf from
which nothing was lent, those at another variant are unchanged. See
[design_docs/slice-unfold-d8-design.md], §5. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_absorb_dep_box.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  place_own place_view place_sum place_sum_any place_sum_any_deep.
Set Default Proof Using "Type".

Section slice_enum_place.
  Context `{!typeG Σ}.

  (** ** The enum of one element *)

  Lemma bt_mid_leaf b1 fp b2 : bt_mid b1 (bt_leaf fp) b2 = bt_leaf (b1 ++ fp ++ b2).
  Proof. rewrite /bt_mid bt_marks_leaf /bt_leaf /= !length_app -!replicate_add. done. Qed.

  (** The leaf of an enum is the enum at any variant whose components are the leaves of the
      variants, at the same tree. *)
  Lemma ofty_sumany_obown {iv: bool} {o} bk m {EL 𝔄l} (tyl: typel 𝔄l) x ζm q tπ d g tid l :
    ltype_obownb bk o false false iv (OfTy (enum_ty EL tyl)) m (lty_pat (OfTy (enum_ty EL tyl)))
      (inl (PlaceIn x)) tπ d g tid l ⊢
    ltype_obownb bk o false false iv (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) m
      (lty_pat (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)))
      (lty_rfn (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) x ζm q) tπ d g tid l.
  Proof.
    destruct (pinj_cases x) as (j & a & ->). rewrite lty_rfn_sumany_pinj ltype_obown_sumany_pinj.
    rewrite pat_nth_sumany hmap_hlookup.
    iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb).
    iIntros "(%bπ & %Ht & %x' & %fbs & %Hx & %Hb & B & G)". simpl in Hx. subst x'.
    rewrite (bkfrz_sum _ _ j (tyl +!! j)) enum_gho_own_pinj.
    iDestruct "B" as (b1 b2 fp ->) "[Rest B]".
    iExists b1, b2, (λ _, bt_leaf fp). iSplit.
    { iPureIntro. intros π. by rewrite Ht Hb bt_mid_leaf. }
    iFrame "Rest". iSplit; [done|].
    cbn [ltype_obownb lty_pat lty_rfn]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb.
    iExists (λ _, fp). iSplit; [done|]. iExists a, fp. iFrame. done.
  Qed.

  (** And back. *)
  Lemma sumany_ofty_obown {iv: bool} {o} bk m {EL 𝔄l} (tyl: typel 𝔄l) x ζm q tπ d g tid l :
    ltype_obownb bk o false false iv (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) m
      (lty_pat (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)))
      (lty_rfn (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) x ζm q) tπ d g tid l ⊢
    ltype_obownb bk o false false iv (OfTy (enum_ty EL tyl)) m (lty_pat (OfTy (enum_ty EL tyl)))
      (inl (PlaceIn x)) tπ d g tid l.
  Proof.
    destruct (pinj_cases x) as (j & a & ->). rewrite lty_rfn_sumany_pinj ltype_obown_sumany_pinj.
    rewrite pat_nth_sumany hmap_hlookup.
    iIntros "(%b1 & %b2 & %tπ' & %Ht & Rest & _ & H)".
    iEval (cbn [ltype_obownb lty_pat lty_rfn]; rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb) in "H".
    iDestruct "H" as (bπ Ht' x' fp Hx Hb) "[B G]". simpl in Hx. subst x'.
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb.
    iExists (λ _, (inr <$> b1) ++ fp ++ (inr <$> b2)). iSplit.
    { iPureIntro. intros π. by rewrite Ht Ht' Hb bt_mid_leaf. }
    iExists (pinj j a), _. iSplit; [done|]. iSplit; [done|].
    rewrite (bkfrz_sum _ _ j (tyl +!! j)) enum_gho_own_pinj. iFrame "G". iExists b1, b2, fp. by iFrame.
  Qed.

  Lemma rfn_conv_ofty_sumany {EL 𝔄l} (tyl: typel 𝔄l) x ζm q :
    rfn_conv (𝔄:=enumₛ EL 𝔄l) (inl (PlaceIn x)) (lty_rfn (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) x ζm q).
  Proof.
    destruct (pinj_cases x) as (j & a & ->). rewrite lty_rfn_sumany_pinj hmap_hlookup. split_and!.
    - done.
    - intros π. rewrite prfn_den_sum. cbn [lty_rfn]. rewrite !prfn_den_in.
      simpl. by rewrite psum_map1_pinj.
    - intros ζl _. rewrite prfn_rsv_sum. apply prfn_rsv_in.
    - intros n π. rewrite -(lty_rfn_sum_in (EL:=EL) tyl j (OfTy (tyl +!! j))) prfn_bmask_sum_ofty.
      by rewrite prfn_bmask_inl.
  Qed.

  Lemma rfn_conv_sumany_ofty {EL 𝔄l} (tyl: typel 𝔄l) x ζm q :
    rfn_conv (𝔄:=enumₛ EL 𝔄l) (lty_rfn (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) x ζm q) (inl (PlaceIn x)).
  Proof.
    destruct (rfn_conv_ofty_sumany tyl x ζm q) as (Hm & Hd & _ & Hb). split_and!.
    - done.
    - intros π. by rewrite Hd.
    - intros ζl _. apply prfn_rsv_in.
    - intros n π. by rewrite Hb.
  Qed.

  Lemma pat_blk_sumany_ofty {EL 𝔄l} (tyl: typel 𝔄l) :
    pat_blk_lfts (lty_pat (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))) = [].
  Proof. induction tyl as [|??? tyl IH]; [done|]. exact IH. Qed.

  Lemma lty_colok_sumany_ofty b {EL 𝔄l} (tyl: typel 𝔄l) :
    lty_colok b (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) = true.
  Proof.
    cbn [lty_colok]. apply andb_true_iff. split.
    - induction tyl as [|??? tyl IH]; [done|]. exact IH.
    - apply bool_decide_eq_true. induction tyl as [|??? tyl IH]; [simpl; lia|]. exact IH.
  Qed.

  Lemma lty_xexcl_sumany_ofty {EL 𝔄l} (tyl: typel 𝔄l) :
    lty_xexcl (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) = λ _, [].
  Proof.
    apply functional_extensionality=> m.
    apply (lty_colok_sexcl false); [apply lty_colok_sumany_ofty|apply pat_blk_sumany_ofty].
  Qed.

  Lemma lty_ncol_sumany_ofty {EL 𝔄l} (tyl: typel 𝔄l) e mm :
    lty_ncol (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) e mm = 0.
  Proof. cbn [lty_ncol]. induction tyl as [|??? tyl IH]; [done|]. exact IH. Qed.

  (** ** Element conversions outside views

      The positions of the elements of a slice place outside views, and of their fields. *)
  Definition elem_wpos (s: wpos) : Prop :=
    wp_view s = false ∧ wp_res s = false ∧ (wp_uk s = UIn ∨ wp_uk s = UNone).

  Lemma elem_wpos_child s : wp_view s = false → elem_wpos (wpos_child s (uk_in (wp_uk s))).
  Proof. intros Hv. split_and!; [done|done|]. simpl. destruct (wp_uk s); auto. Qed.

  Lemma elem_wpos_plug_fields {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) s :
    pctx_fields Ke → elem_wpos s → elem_wpos (pctx_gpos Ke s).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in s, HK |- *; simpl in HK; try done.
    apply andb_True in HK as [_ HK]. intros (Hv & Hr & Hk). cbn [pctx_gpos]. apply IH; [done|].
    split_and!; [done|done|]. simpl. destruct Hk as [-> | ->]; auto.
  Qed.

  (** [elem_conv_noview lte lte']: as [elem_conv], with the well-formedness of the new element
      at the positions of elements outside views only, and without the facts of views
      ([lty_vin]). *)
  Definition elem_conv_noview {𝔄} (lte lte': lty 𝔄) : Prop :=
    lty_fold lte' = lty_fold lte ∧
    pat_blk_lfts (lty_pat lte) = [] ∧ pat_blk_lfts (lty_pat lte') = [] ∧
    (lty_colok false lte = true → lty_colok false lte' = true) ∧
    (∀ e mm, lty_ncol lte' e mm ≤ lty_ncol lte e mm) ∧
    (∀ s, elem_wpos s → lty_wfg s lte → lty_wfg s lte') ∧
    (∀ x ζm q, rfn_conv (lty_rfn lte x ζm q) (lty_rfn lte' x ζm q)) ∧
    (∀ (iv: bool) bk m x ζm q tπ d g tid l,
      ltype_obownb bk true false false iv lte m (lty_pat lte) (lty_rfn lte x ζm q) tπ d g tid l ⊢
      ltype_obownb bk true false false iv lte' m (lty_pat lte') (lty_rfn lte' x ζm q) tπ d g tid l) ∧
    lty_xexcl lte' = lty_xexcl lte.

  Lemma elem_conv_noview_plug {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X X': lty 𝔅) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke X)) = [] →
    elem_conv_noview X X' → elem_conv_noview (pctx_plug Ke X) (pctx_plug Ke X').
  Proof.
    intros HK Hp (Hf & HpX & HpX' & Hc & Hn & Hw & Hr & Ho & Hxe). split_and!.
    - by apply lty_fold_plug_eq'.
    - done.
    - rewrite lty_pat_plug. rewrite lty_pat_plug in Hp.
      destruct (pat_blk_lfts (pctx_pat Ke (lty_pat X'))) as [|α ?] eqn:E; [done|].
      have Hα : α ∈ pat_blk_lfts (pctx_pat Ke (lty_pat X')) by rewrite E; left.
      destruct (pat_blk_lfts_plug Ke (lty_pat X) (lty_pat X') α Hα) as [H|H];
        [rewrite HpX' in H|rewrite Hp in H]; by apply not_elem_of_nil in H.
    - by apply lty_colok_plug_fields.
    - by apply lty_ncol_plug_fields.
    - intros s Hs H. apply (lty_wfg_plug_change Ke s X X'); [done|exact H|].
      apply Hw; [by apply elem_wpos_plug_fields|]. apply lty_wfg_plug, H.
    - intros y ζm q. rewrite !lty_rfn_plug. by apply rfn_conv_pctx_fields.
    - iIntros (iv bk m y ζm q tπ d g tid l). rewrite !lty_rfn_plug !lty_pat_plug.
      apply obown_plug_fields; [done|]. intros. apply Ho.
    - by rewrite !lty_xexcl_plug Hxe.
  Qed.

  Lemma elem_conv_noview_xexcl {𝔄} (lte lte': lty 𝔄) :
    elem_conv_noview lte lte' → lty_xexcl (SliceLty lte') = lty_xexcl (SliceLty lte).
  Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & H). by apply lty_xexcl_slice_eq. Qed.

  Lemma elem_conv_noview_vxeq {𝔄} (lte lte': lty 𝔄) :
    elem_conv_noview lte lte' → lty_vxeq (SliceLty lte) (SliceLty lte').
  Proof.
    intros Hc. have Hx := elem_conv_noview_xexcl lte lte' Hc. destruct Hc as (_ & Hp & Hp' & Hc & _).
    by apply lty_vxeq_slice_elem.
  Qed.

  Lemma elem_conv_noview_hole_xok {𝔄 𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) (lte lte': lty 𝔄) R :
    elem_conv_noview lte lte' → hole_xok K (SliceLty lte) (SliceLty lte') R.
  Proof. intros (_ & Hp & Hp' & Hc & _). by apply hole_xok_slice_elem. Qed.

  Lemma elem_conv_noview_ofty_sumany {EL 𝔄l} `{!TCForall Sized 𝔄l} (tyl: typel 𝔄l) :
    elem_conv_noview (OfTy (enum_ty EL tyl)) (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)).
  Proof.
    split_and!.
    - by rewrite /= hmap_ofty_fold.
    - done.
    - apply pat_blk_sumany_ofty.
    - intros _. apply lty_colok_sumany_ofty.
    - intros e mm. rewrite lty_ncol_sumany_ofty. lia.
    - intros s (Hv & Hr & Hk) (Hp & _). cbn [lty_wfg].
      rewrite foldr_and_hcmap HForall_hlookup_iff /lty_wknode Hr Hv.
      split_and!; [destruct (wp_part s); [exact Hp|done]|done|by destruct Hk as [-> | ->]|done|].
      intros j. rewrite hmap_hlookup. split_and!; [apply _| |by intros ?].
      simpl. split_and!; [done|done| |done]. destruct (wp_uk s); simpl; done.
    - intros x ζm q. apply rfn_conv_ofty_sumany.
    - iIntros (iv bk m x ζm q tπ d g tid l). by iApply ofty_sumany_obown.
    - by rewrite lty_xexcl_sumany_ofty.
  Qed.

  Lemma elem_conv_sumany_fold {EL 𝔄l} (tyl: typel 𝔄l) :
    elem_conv (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)) (OfTy (enum_ty EL tyl)).
  Proof.
    split_and!.
    - by rewrite /= hmap_ofty_fold.
    - apply pat_blk_sumany_ofty.
    - done.
    - done.
    - intros e mm. simpl. lia.
    - intros s Hw. apply (lty_wfg_fold_ofty _ (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))); [by intros []|done|done].
    - done.
    - intros x ζm q. apply rfn_conv_sumany_ofty.
    - iIntros (iv bk m x ζm q tπ d g tid l). by iApply sumany_ofty_obown.
    - by rewrite lty_xexcl_sumany_ofty.
  Qed.

  (** ** The slice place of converted elements *)

  Lemma rfn_conv_slice_elem_noview {𝔄} (lte lte': lty 𝔄) xs ζm q :
    elem_conv_noview lte lte' → rfn_conv (lty_rfn (SliceLty lte) xs ζm q) (lty_rfn (SliceLty lte') xs ζm q).
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & Hc & _). rewrite !lty_rfn_slice_irrel //.
    apply (rfn_conv_slice_fmap (λ x, lty_rfn lte x ζm []) (λ x, lty_rfn lte' x ζm [])). intros x. apply Hc.
  Qed.

  Lemma lty_wfg_slice_elem_noview s {𝔄} (lte lte': lty 𝔄) :
    elem_conv_noview lte lte' → wp_view s = false → lty_wfg s (SliceLty lte) → lty_wfg s (SliceLty lte').
  Proof.
    intros (_ & _ & _ & Hc & _ & Hw & _) Hv (Hp & Hr & Hu & Hs & Hwe & Hco).
    split_and!; [done|done| |done|by apply Hw; [apply elem_wpos_child|]|by apply Hc].
    rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
  Qed.

  Lemma slice_elem_noview_obown {iv: bool} {o bk 𝔄} (lte lte': lty 𝔄) m ys ζm q tπ d g tid l :
    elem_conv_noview lte lte' →
    ltype_obownb bk o false false iv (SliceLty lte) m (lty_pat (SliceLty lte))
      (lty_rfn (SliceLty lte) ys ζm q) tπ d g tid l ⊢
    ltype_obownb bk o false false iv (SliceLty lte') m (lty_pat (SliceLty lte'))
      (lty_rfn (SliceLty lte') ys ζm q) tπ d g tid l.
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & _ & Ho & _).
    rewrite !ltype_obown_slice_elem //. iDestruct 1 as (tπs Ht) "B". iExists tπs. iSplit; [done|].
    iApply (big_sepL2_mono with "B"). iIntros (j x tπ' _ _) "H". by iApply Ho.
  Qed.

  Lemma slice_elem_noview_bconv v m {𝔄} (lte lte': lty 𝔄) :
    elem_conv_noview lte lte' → hole_bconv v m (SliceLty lte) (SliceLty lte') (=).
  Proof.
    intros Hc. apply hole_bconv_nonleaf; [done|done|].
    iIntros (bk iv ys ζm q tπ d g tid l _) "_ H !>". iExists ys, tπ. iSplit; [done|]. iSplit.
    { iPureIntro. apply hole_keep_bytes; [done| |apply hole_rpin_same].
      intros n π. destruct (rfn_conv_slice_elem_noview lte lte' ys ζm q Hc) as (_ & _ & _ & Hm). apply Hm. }
    by iApply slice_elem_noview_obown.
  Qed.

  (** ** The rules for element conversions outside views *)

  Lemma tctx_oplace_slice_elem_noview {𝔅 𝔄} E L p n (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K}
      (lte lte': lty 𝔅) :
    elem_conv_noview lte lte' → pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty lte)] +[p ◁ₗown{n} pctx_plug K (SliceLty lte')]
      (λ post '-[x], post -[x]).
  Proof.
    intros Hc Hh. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _).
    destruct (pctx_pos_oplace n K) as (Hv & _).
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [by intros|rewrite /lty_wf_to /lty_wf_at; by apply lty_wfg_slice_elem_noview|by rewrite /= Hf|done|
       intros e mm; cbn [lty_num_receipts]; apply Hn|(first [by eapply elem_conv_noview_hole_xok | by eapply elem_conv_noview_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_conv_noview_xexcl])|].
    by apply slice_elem_noview_bconv.
  Qed.

  Lemma ghost_vplace_slice_elem_noview {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_conv_noview lte lte' → pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty lte)) +[] (pctx_plug K (SliceLty lte')) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hc Hh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & Hp' & _ & Hn & _).
    have Hv : wp_view (pctx_pos K) = false by apply pctx_gpos_view.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfn E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by rewrite /= Hf.
    - intros e mm. cbn [lty_num_receipts]. apply Hn.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp'.
    - done.
    - intros _ _. rewrite /lty_wf_to /lty_wf_at. by apply lty_wfg_slice_elem_noview.
    - intros. by apply rfn_conv_slice_elem_noview.
    - by iIntros.
    - apply (vhole_conv_concats_rfn K PHole _ _ (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= Hf|apply pat_blk_slice_elem, Hp'|(first [by eapply elem_conv_noview_hole_xok | by eapply elem_conv_noview_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_conv_noview_xexcl])| |].
      + intros. by apply rfn_conv_slice_elem_noview.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l _) "H !>". iSplit; [done|].
        by iApply slice_elem_noview_obown.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_elem_noview_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx (sliceₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_conv_noview lte lte' → pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty lte)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lte')]) (λ post '-[x], post -[x]).
  Proof. intros Hc Hh Alv. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_elem_noview. Qed.

  (** ** The rules *)

  (** The enums at [Ke] of every element lifted to enums at any variant: in [Owned] mode, and
      outside views. *)
  Lemma tctx_oplace_slice_ofty_sumany_at {𝔇l 𝔅 𝔄} `{!TCForall Sized 𝔇l} E L p n EL
      (Ke: pctx (enumₛ EL 𝔇l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔇l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (enum_ty EL tyl)))) = [] → pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl))))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))))]
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Hh. apply (tctx_oplace_slice_elem_noview _ _ _ _ K); [|done].
    apply elem_conv_noview_plug; [done|done|apply elem_conv_noview_ofty_sumany].
  Qed.

  Lemma type_vplace_slice_ofty_sumany_at_instr {𝔇l 𝔅 𝔄} `{!TCForall Sized 𝔇l} `{!Sized 𝔅} E L I p EL
      (Ke: pctx (enumₛ EL 𝔇l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔇l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (enum_ty EL tyl)))) = [] → pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl))))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Hh Alv. apply (type_vplace_slice_elem_noview_instr _ _ _ _ K); [|done..].
    apply elem_conv_noview_plug; [done|done|apply elem_conv_noview_ofty_sumany].
  Qed.

  (** The enums at any variant at [Ke] of every element, whose components are the leaves of the
      variants, folded back: in [Owned] mode, and at any hole. *)
  Lemma tctx_oplace_slice_sumany_fold_at {𝔇l 𝔅 𝔄} E L p n EL (Ke: pctx (enumₛ EL 𝔇l) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔇l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)))) = [] →
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl))))]
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Hh. apply (tctx_oplace_slice_elem_conv _ _ _ _ K); [|done].
    apply elem_conv_plug; [done|done|apply elem_conv_sumany_fold].
  Qed.

  Lemma type_vplace_slice_sumany_fold_at_instr {𝔇l 𝔅 𝔄} `{!Sized 𝔅} E L I p EL (Ke: pctx (enumₛ EL 𝔇l) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔇l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)))) = [] →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Hh Alv. apply (type_vplace_slice_elem_conv_instr _ _ _ _ K); [|done..].
    apply elem_conv_plug; [done|done|apply elem_conv_sumany_fold].
  Qed.

  (** ** The absorb at a component of an enum at any variant

      The element place type [pctx_plug Ke (SumAnyLty EL lts)] whose component [j] is
      [pctx_plug Kc (OfTy ty)]: the focused element, whose position [Kc] in the payload of
      variant [j] has been borrowed, has [lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty
      κ))]; the other elements at variant [j] get a blocked leaf from which nothing was lent at
      [Kc], those at another variant are unchanged. The payloads of all variants are at the path
      [false :: q] of the enum, so the path of the column in the element [j'] is
      [pctx_path Kc (false :: pctx_path Ke (fcode j' ++ q))]. *)

  Lemma hlookup_hlist_set_ne {A} {F: A → Type} {Xl} (xl: hlist F Xl) j i y :
    i ≠ j → hlist_set xl j y +!! i = xl +!! i.
  Proof.
    revert i. induction xl as [|X Xl x xl IH]; inv_fin j; [|intros j]; intros y i; inv_fin i;
      [|intros i| |intros i]; simpl; try done.
    intros Hne. apply IH. intros ->. by apply Hne.
  Qed.

  Lemma hsum_hlist_set {A} {F: A → Type} (f: ∀ X, F X → nat) {Xl} (xl: hlist F Xl) j y :
    hsum f (hlist_set xl j y) + f _ (xl +!! j) = hsum f xl + f _ y.
  Proof.
    induction xl as [|X Xl x xl IH]; inv_fin j.
    - intros y. simpl. change (f ((X :: Xl) !!ₗ 0%fin) x) with (f X x). lia.
    - intros j y. simpl. rewrite -!Nat.add_assoc. f_equal. apply IH.
  Qed.

  (** The refinement of a place without blocked leaves does not depend on the blocking map. *)
  Lemma lty_rfn_map_irrel {𝔄} (lt: lty 𝔄) x ζm ζm' q :
    pat_blk_lfts (lty_pat lt) = [] → lty_rfn lt x ζm q = lty_rfn lt x ζm' q.
  Proof.
    revert x q.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty κ|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt κ IH|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|
      𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|
      𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros x q Hp; cbn [lty_pat] in Hp; simpl; try done.
    - by rewrite (IH _ (false :: q)).
    - by rewrite (IH _ (false :: q)).
    - rewrite pat_blk_lfts_struct in Hp. f_equal. change (plist (~~) 𝔄l) in x. clear L. generalize 0%nat.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'] in x, Hp |- *; intros j; [done|].
      simpl in Hp. apply app_eq_nil in Hp as [Hp1 Hp2]. simpl.
      rewrite (Hlt _ (fcode j ++ q)) //. f_equal. by apply IH'.
    - destruct (psum_proj i x); [|done]. by rewrite (IH _ (false :: q)).
    - by rewrite (IH _ (false :: q)).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. f_equal. apply imap_ext=> j y _. by apply IHe.
    - destruct n as [|n]; [done|]. rewrite pat_blk_lfts_struct /= in Hp. apply app_eq_nil in Hp as [Hp _].
      do 2 f_equal. apply imap_ext=> j y _. by apply IH.
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. apply app_eq_nil in Hp as [Hp1 Hp2].
      by rewrite (IH1 _ (fcode 0 ++ q)) // (IH2 _ (fcode 1 ++ q)).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. by rewrite (IH _ (fcode 0 ++ q)).
    - change (pat_blk_lfts (PatSum ?p)) with (pat_blk_lfts p) in Hp. rewrite pat_blk_lfts_struct in Hp.
      case_decide; [|done]. do 2 f_equal. destruct x as [c xs]. simpl. clear tyl H. generalize 0%nat.
      induction IH as [|𝔅 𝔅l ol lts Hlt _ IH'] in xs, Hp |- *; intros j; [done|].
      simpl in Hp. apply app_eq_nil in Hp as [Hp1 Hp2]. simpl. f_equal; [|by apply IH'].
      destruct ol as [lt|]; [|done]. destruct (phd xs); [|done]. by rewrite (Hlt lt eq_refl _ (fcode j ++ q)).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. by rewrite (IHa _ (fcode 0 ++ q)).
    - change (pat_blk_lfts (PatSum ?p)) with (pat_blk_lfts p) in Hp. rewrite pat_blk_lfts_struct in Hp.
      have Hall : HForall (λ _ lt, ∀ x q, lty_rfn lt x ζm q = lty_rfn lt x ζm' q) ltss.
      { clear x. induction IHs as [|𝔅 𝔅l lt lts Hlt _ IH'] in Hp |- *; [constructor|].
        simpl in Hp. apply app_eq_nil in Hp as [Hp1 Hp2].
        constructor; [intros; by apply Hlt|by apply IH']. }
      destruct (to_xsum x) as [j y]. rewrite !hmap_hlookup. f_equal. by apply (HForall_hlookup _ _ j Hall).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. apply app_eq_nil in Hp as [Hp1 Hp2].
      f_equal. apply imap_ext=> j y _. case_decide; [by apply IHX|by apply IHS].
  Qed.


  Lemma lty_colok_plug_cpos_hole {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) b (X: lty 𝔅) :
    pctx_cpos Ke → lty_colok b (pctx_plug Ke X) = true → ∃ b', lty_colok b' X = true.
  Proof.
    intros HK. revert b. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b' n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      intros b; simpl in HK; try done.
    - intros H. by exists b.
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_colok].
      rewrite !hcmap_app /= !forallb_app /= !andb_true_iff. intros (_ & _ & H & _). by eapply IH.
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_colok]. intros H. by eapply IH.
  Qed.

  Section sumany_col.
    Context {𝔇 𝔅l} (EL: enum_layout) (lts: hlist lty 𝔅l) (j: fin (length 𝔅l))
      (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) (κ: lft).

    Local Notation lts' := (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))).

    Lemma lty_fold_sumany_col :
      lts +!! j = pctx_plug Kc (OfTy ty) → lty_fold (SumAnyLty EL lts') = lty_fold (SumAnyLty EL lts).
    Proof.
      intros Hj. cbn [lty_fold]. f_equal. rewrite hmap_hlist_set.
      rewrite (lty_fold_plug_eq' Kc (UniqBlocked ty κ) (OfTy ty)) // -Hj.
      have E : lty_fold (lts +!! j) = hmap (λ _ lt, lty_fold lt) lts +!! j by rewrite hmap_hlookup.
      rewrite E. apply hlist_set_hlookup.
    Qed.

    Lemma lty_rfn_sumany_col x ζm q :
      syn_pindep 𝔇 = true → lts +!! j = pctx_plug Kc (OfTy ty) →
      blk_lookup_opt ζm (pctx_path Kc (false :: q)) = None →
      lty_rfn (SumAnyLty EL lts') x ζm q = lty_rfn (SumAnyLty EL lts) x ζm q.
    Proof.
      intros Hi Hj Hn. destruct (pinj_cases x) as (i & a & ->). rewrite !lty_rfn_sumany_pinj. f_equal.
      destruct (decide (i = j)) as [->|Hij].
      - rewrite hlookup_hlist_set Hj. by apply lty_rfn_phantom_none.
      - by rewrite hlookup_hlist_set_ne.
    Qed.

    (** One element at its variant: at [j] the leaf at [Kc] is blocked, from what the element
        owns; at another variant the element is unchanged. *)
    Lemma sumany_col_phantom {iv: bool} `{!Sized 𝔇} m x ζm q tπ d g tid l :
      pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) → lty_colok false (SumAnyLty EL lts') = true →
      ⧖((m + S d) `max` g) -∗
      ltype_obownb [] true false false iv (SumAnyLty EL lts) m (lty_pat (SumAnyLty EL lts))
        (lty_rfn (SumAnyLty EL lts) x ζm q) tπ d g tid l -∗
      ltype_obownb [] true false false iv (SumAnyLty EL lts') m (lty_pat (SumAnyLty EL lts'))
        (lty_rfn (SumAnyLty EL lts) x ζm q) tπ d g tid l.
    Proof.
      intros HK Hj Hc. destruct (pinj_cases x) as (i & a & ->). rewrite lty_rfn_sumany_pinj.
      rewrite !ltype_obown_sumany_pinj !pat_nth_sumany.
      iIntros "#⧖ (%b1 & %b2 & %tπ' & %Ht & R & %Ho & H)". iExists b1, b2, tπ'. iFrame "R". iSplit; [done|].
      destruct (decide (i = j)) as [->|Hij]; last first.
      { rewrite hlookup_hlist_set_ne //. by iFrame. }
      rewrite hlookup_hlist_set. iSplit.
      { iPureIntro. cbn [lty_colok] in Hc. apply andb_true_iff in Hc as [Hc _].
        have Hcj := forallb_hcmap_hlookup (λ _ lt, lty_colok false lt) lts' j Hc. cbv beta in Hcj.
        rewrite hlookup_hlist_set in Hcj. apply (lty_colok_no_open false _ Hcj). }
      iEval (rewrite Hj) in "H". iEval (rewrite Hj). rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
      by iApply (obown_plug_cpos_phantom with "⧖ H").
    Qed.
  End sumany_col.

  Section sumany_absorb.
    Context {𝔄 𝔇 𝔅l} (EL: enum_layout) (Ke: pctx (enumₛ EL 𝔅l) 𝔄) (lts: hlist lty 𝔅l)
      (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) (κ: lft).

    Local Notation lts' := (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))).
    Local Notation ltS := (pctx_plug Ke (SumAnyLty EL lts)).
    Local Notation ltS' := (pctx_plug Ke (SumAnyLty EL lts')).
    (** The path of the column relative to the element. *)
    Local Notation rc := (pctx_path Kc (false :: pctx_path Ke [])).

    Lemma sumany_col_path q j' :
      pctx_path Kc (false :: pctx_path Ke (fcode j' ++ q)) = rc ++ fcode j' ++ q.
    Proof.
      rewrite (pctx_path_app Kc (false :: _)) (pctx_path_app Kc (false :: pctx_path Ke [])).
      rewrite (pctx_path_app Ke (fcode j' ++ q)) -!app_assoc. done.
    Qed.

    Lemma lty_rfn_absorb_sumany px xs ζm q :
      syn_pindep 𝔇 = true → lts +!! j = pctx_plug Kc (OfTy ty) →
      (∀ p, col_path rc q (Some (px_len px 0)) p → blk_lookup_opt ζm p = None) →
      lty_rfn (SliceLty ltS') xs ζm q = lty_rfn (SliceAtLty ltS px ltS') xs ζm q.
    Proof.
      intros Hi Hj Hn. cbn [lty_rfn]. f_equal. apply imap_ext=> j' x _. case_decide as Hj'; [done|].
      rewrite !lty_rfn_plug. f_equal. apply lty_rfn_sumany_col; [done|done|].
      apply Hn. exists j'. split; [congruence|]. apply sumany_col_path.
    Qed.

    Lemma lty_rfn_absorb_sumany_filter px xs ζm q :
      lts +!! j = pctx_plug Kc (OfTy ty) → (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) →
      lty_rfn (SliceAtLty ltS px ltS') xs (blk_col_filter rc q (Some (px_len px 0)) ζm) q =
      lty_rfn (SliceAtLty ltS px ltS') xs ζm q.
    Proof.
      intros Hj Hpi. cbn [lty_rfn]. f_equal. apply imap_ext=> j' x _. case_decide as Hj'.
      - subst j'. apply lty_rfn_blk_irrel=> r. apply blk_lookup_opt_col_filter_in.
        intros (j'' & Hj'' & Heq). apply (fcode_suffix_ne r rc q (px_len px 0) j''); [|done].
        intros ?. apply Hj''. congruence.
      - rewrite !lty_rfn_plug.
        set q' := pctx_path Ke (fcode j' ++ q).
        have Hin : lty_rfn (SumAnyLty EL lts) (pctx_get Ke x) (blk_col_filter rc q (Some (px_len px 0)) ζm) q' =
          lty_rfn (SumAnyLty EL lts) (pctx_get Ke x) ζm q'.
        { destruct (pinj_cases (pctx_get Ke x)) as (i & a & ->). rewrite !lty_rfn_sumany_pinj. f_equal.
          destruct (decide (i = j)) as [->|Hij]; [|by apply lty_rfn_map_irrel, Hpi].
          rewrite Hj !lty_rfn_plug. cbn [lty_rfn].
          apply pctx_rfn_blk_irrel=> t Ht. apply blk_lookup_opt_col_filter_in.
          intros (j'' & Hj'' & Heq). destruct (decide (j'' = j')) as [->|Hne].
          - apply (Ht []). rewrite /= Heq /q'. symmetry. apply sumany_col_path.
          - apply (fcode_suffix_ne (t ++ false :: pctx_path Ke []) rc q j' j''); [done|].
            rewrite -Heq /q' (pctx_path_app Ke (fcode j' ++ q)) -!app_assoc. done. }
        rewrite Hin. apply pctx_rfn_blk_irrel=> t Ht. apply blk_lookup_opt_col_filter_in.
        intros (j'' & Hj'' & Heq). destruct (decide (j'' = j')) as [->|Hne].
        + apply (Ht (pctx_path Kc [] ++ [false])). rewrite Heq.
          rewrite (pctx_path_app Kc (false :: pctx_path Ke [])) (pctx_path_app Ke (fcode j' ++ q)) -!app_assoc. done.
        + by apply (fcode_suffix_ne t rc q j' j'').
    Qed.

    Lemma lty_vrfn_absorb_sumany_filter {𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxVRoot K} px y ζm :
      lts +!! j = pctx_plug Kc (OfTy ty) → (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) →
      lty_vrfn (pctx_plug K (SliceAtLty ltS px ltS')) y
        (blk_col_filter rc (pctx_vpath K) (Some (px_len px 0)) ζm) =
      lty_vrfn (pctx_plug K (SliceAtLty ltS px ltS')) y ζm.
    Proof.
      intros Hj Hpi. rewrite !lty_vrfn_plug lty_rfn_absorb_sumany_filter //. apply (pctx_vrfn_blk_irrel K)=> t Ht.
      apply blk_lookup_opt_col_filter_in. intros (j' & _ & ->). apply (Ht (rc ++ fcode j')).
      by rewrite -!app_assoc.
    Qed.

    Lemma slice_absorb_sumany_bconv {iv: bool} `{!Sized 𝔇} px b m ζm ys q tπ d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → syn_pindep 𝔇 = true → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true → lty_colok b ltS' = true →
      (∀ p, col_path rc q (Some (px_len px 0)) p → blk_lookup_opt ζm p = None) →
      ⧖((m + S d) `max` g) -∗
      ltype_obownb [] false false false iv (SliceAtLty ltS px ltS') m (lty_pat (SliceAtLty ltS px ltS'))
        (lty_rfn (SliceAtLty ltS px ltS') ys ζm q) tπ d g tid l -∗
      ltype_obownb [] false false false iv (SliceLty ltS') m (lty_pat (SliceLty ltS'))
        (lty_rfn (SliceLty ltS') ys ζm q) tπ d g tid l.
    Proof.
      intros HK HKc Hi Hj Hcs Hc Hn. rewrite (lty_rfn_absorb_sumany px ys ζm q Hi Hj Hn).
      cbn [ltype_obownb lty_pat lty_rfn].
      rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
      iIntros "#⧖ (_ & %tπs & %Ht & B)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_impl with "B"). iIntros "!>" (j' e tπ' He _) "H".
      rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
      destruct (decide (j' = px_len px 0)); [by rewrite (ltype_obownb_colok_o [] false false b)|].
      rewrite !lty_rfn_plug !lty_pat_plug.
      iApply (obown_plug_cpos_wand with "[] H"); [done|].
      iIntros (iv' m' d' tπ'' l' Heq) "H". iApply (sumany_col_phantom with "[] H"); [done|done|done|].
      by rewrite (_: m' + S d' = m + S d); [|lia].
    Qed.

    Lemma lty_num_receipts_absorb_sumany px e mm :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_num_receipts (SliceLty ltS') e mm ≤ lty_num_receipts (SliceAtLty ltS px ltS') e mm.
    Proof.
      intros HK HKc Hj. cbn [lty_num_receipts].
      have H1 := lty_ncol_plug_cpos_eq Ke (SumAnyLty EL lts') (SumAnyLty EL lts) e mm HK.
      have H2 := lty_num_receipts_plug_cpos_ge Ke (SumAnyLty EL lts') e mm HK.
      have H3 := lty_num_receipts_sumany_ge (EL:=EL) lts' j (pctx_ne Ke e mm) (pctx_nmm Ke e mm).
      rewrite hlookup_hlist_set in H3.
      have H4 := lty_num_receipts_plug_cpos_ge Kc (UniqBlocked ty κ) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) HKc.
      have H5 : lty_ncol (SumAnyLty EL lts') (pctx_ne Ke e mm) (pctx_nmm Ke e mm) +
          lty_ncol (pctx_plug Kc (OfTy ty)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) =
        lty_ncol (SumAnyLty EL lts) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) +
          lty_ncol (pctx_plug Kc (UniqBlocked ty κ)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm).
      { rewrite -Hj. cbn [lty_ncol].
        exact (hsum_hlist_set (λ _ lt, lty_ncol lt (pctx_ne Ke e mm) (pctx_nmm Ke e mm)) lts j
          (pctx_plug Kc (UniqBlocked ty κ))). }
      have H6 := lty_ncol_plug_cpos_eq Kc (UniqBlocked ty κ) (OfTy ty) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) HKc.
      cbn [lty_ncol] in H6. cbn [lty_num_receipts] in H4.
      lia.
    Qed.
  End sumany_absorb.

  (** The absorb at a component of an enum at any variant (the column [Kc] of the payload of
      variant [j] at [Ke]), at a slice-typed hole, as [type_vplace_slice_absorb_instr]: the other
      elements at variant [j] get a blocked leaf from which nothing was lent at [Kc], the other
      elements are unchanged, and the blocking map loses its entries at the paths of the column
      in the other elements. At most one variant of the uniform enum holds blocked leaves
      ([lty_colok] of the result). *)
  Lemma ghost_vplace_slice_absorb_sumany {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → syn_pindep 𝔇 = true →
    lts +!! j = pctx_plug Kc (OfTy ty) → lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
    (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Kc (false :: pctx_path Ke []))
        (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof.
    intros lt lt' HK HKc Hi Hj -> Hpi Hc Hh Hfat Alv. subst lt lt'.
    have Hcs : lty_colok false (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))) = true.
    { destruct (lty_colok_plug_cpos_hole Ke false _ HK Hc) as [[|] Hb]; exact Hb. }
    set rc := pctx_path Kc (false :: pctx_path Ke []). set k := px_len px 0.
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _ (pctx_plug K (SliceAtLty _ px _)) _
      +[] +[] +[] 0 2);
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (pctx_vpath K) (Some k)))|
       apply (vplace_ghost_change_hole_rfnm E L p K (SliceAtLty _ px _) (SliceLty _) +[] +[] -[]
         (λ _, True) (λ _ ζm q _, ∀ p, col_path rc q (Some k) p → blk_lookup_opt ζm p = None) True 0)]].
    - intros post [a []] mask π Hpost. simpl. split; [|by intros _].
      intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
    - intros y ζm. by apply lty_vrfn_absorb_sumany_filter.
    - exact Alv.
    - cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by apply lty_fold_sumany_col.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_absorb_sumany.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - intros xl y ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_absorb_sumany.
    - by iIntros.
    - split.
      + intros κ' Hu. apply uniq_hole_conv_slice_rfnm; [done|done| |apply pat_blk_absorb| |].
        * cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by apply lty_fold_sumany_col.
        * intros xl xs ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_absorb_sumany.
        * iIntros (xl _ E' ζm ys q tπ d g tid l Hn) "#⧖ H !>". iSplit; [done|].
          by iApply (slice_absorb_sumany_bconv EL Ke lts j Kc ty κ px false 0 with "⧖ H").
      + intros Hu.
        have Hv : pctx_vfat K = true.
        { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
        have Hx : pctx_xseen K = false.
        { rename select (PctxVRoot K) into HR. destruct (pctx_xseen K) eqn:Hs; [|done]. exfalso.
          destruct K; try (exfalso; exact HR); simpl in Hv, Hs; try done.
          all: try destruct (pctx_holeb _); try done.
          all: have := pctx_xseen_hfat_gen _ true (Is_true_eq_left _ Hs); congruence. }
        split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l Hbk Hn _ _) "#⧖ H !>".
        have -> : bk = [] by apply Hbk; rewrite Hv.
        iSplit; [done|]. by iApply (slice_absorb_sumany_bconv EL Ke lts j Kc ty κ px false m with "⧖ H").
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_absorb_sumany_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → syn_pindep 𝔇 = true →
    lts +!! j = pctx_plug Kc (OfTy ty) → lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
    (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Kc (false :: pctx_path Ke []))
        (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_absorb_sumany. Qed.
  (** ** The column freeze at a component of an enum at any variant *)

  Lemma pat_blk_lfts_plug_cpos {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) p α :
    pctx_cpos Ke → α ∈ pat_blk_lfts p → α ∈ pat_blk_lfts (pctx_pat Ke p).
  Proof.
    intros HK Hα.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in HK |- *; simpl in HK; try done.
    - apply andb_True in HK as [_ HK]. cbn [pctx_pat].
      rewrite pat_blk_lfts_struct fmap_app concat_app /= !elem_of_app. right; left. by apply IH.
    - apply andb_True in HK as [_ HK]. cbn [pctx_pat pat_blk_lfts]. by apply IH.
  Qed.

  Section sumany_freeze.
    Context {𝔄 𝔇 𝔅l} (EL: enum_layout) (Ke: pctx (enumₛ EL 𝔅l) 𝔄) (lts: hlist lty 𝔅l)
      (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) (κ: lft).

    Local Notation lts' := (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))).
    Local Notation ltS := (pctx_plug Ke (SumAnyLty EL lts)).
    Local Notation ltS' := (pctx_plug Ke (SumAnyLty EL lts')).
    Local Notation rc := (pctx_path Kc (false :: pctx_path Ke [])).

    Lemma lty_rfn_freeze_sumany xs ζm q :
      syn_pindep 𝔇 = true → lts +!! j = pctx_plug Kc (OfTy ty) →
      (∀ p, col_path rc q None p → blk_lookup_opt ζm p = None) →
      lty_rfn (SliceLty ltS') xs ζm q = lty_rfn (SliceLty ltS) xs ζm q.
    Proof.
      intros Hi Hj Hn. cbn [lty_rfn]. f_equal. apply imap_ext=> j' x _.
      rewrite !lty_rfn_plug. f_equal. apply lty_rfn_sumany_col; [done|done|].
      apply Hn. exists j'. split; [done|]. apply sumany_col_path.
    Qed.

    Lemma lty_rfn_freeze_sumany_filter xs ζm q :
      lts +!! j = pctx_plug Kc (OfTy ty) → (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) →
      lty_rfn (SliceLty ltS) xs (blk_col_filter rc q None ζm) q = lty_rfn (SliceLty ltS) xs ζm q.
    Proof.
      intros Hj Hpi. cbn [lty_rfn]. f_equal. apply imap_ext=> j' x _.
      rewrite !lty_rfn_plug.
      set q' := pctx_path Ke (fcode j' ++ q).
      have Hin : lty_rfn (SumAnyLty EL lts) (pctx_get Ke x) (blk_col_filter rc q None ζm) q' =
        lty_rfn (SumAnyLty EL lts) (pctx_get Ke x) ζm q'.
      { destruct (pinj_cases (pctx_get Ke x)) as (i & a & ->). rewrite !lty_rfn_sumany_pinj. f_equal.
        destruct (decide (i = j)) as [->|Hij]; [|by apply lty_rfn_map_irrel, Hpi].
        rewrite Hj !lty_rfn_plug. cbn [lty_rfn].
        apply pctx_rfn_blk_irrel=> t Ht. apply blk_lookup_opt_col_filter_in.
        intros (j'' & _ & Heq). destruct (decide (j'' = j')) as [->|Hne].
        - apply (Ht []). rewrite /= Heq /q'. symmetry. apply sumany_col_path.
        - apply (fcode_suffix_ne (t ++ false :: pctx_path Ke []) rc q j' j''); [done|].
          rewrite -Heq /q' (pctx_path_app Ke (fcode j' ++ q)) -!app_assoc. done. }
      rewrite Hin. apply pctx_rfn_blk_irrel=> t Ht. apply blk_lookup_opt_col_filter_in.
      intros (j'' & _ & Heq). destruct (decide (j'' = j')) as [->|Hne].
      + apply (Ht (pctx_path Kc [] ++ [false])). rewrite Heq.
        rewrite (pctx_path_app Kc (false :: pctx_path Ke [])) (pctx_path_app Ke (fcode j' ++ q)) -!app_assoc. done.
      + by apply (fcode_suffix_ne t rc q j' j'').
    Qed.

    Lemma lty_vrfn_freeze_sumany_filter {𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxVRoot K} y ζm :
      lts +!! j = pctx_plug Kc (OfTy ty) → (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) →
      lty_vrfn (pctx_plug K (SliceLty ltS)) y (blk_col_filter rc (pctx_vpath K) None ζm) =
      lty_vrfn (pctx_plug K (SliceLty ltS)) y ζm.
    Proof.
      intros Hj Hpi. rewrite !lty_vrfn_plug lty_rfn_freeze_sumany_filter //. apply (pctx_vrfn_blk_irrel K)=> t Ht.
      apply blk_lookup_opt_col_filter_in. intros (j' & _ & ->). apply (Ht (rc ++ fcode j')).
      by rewrite -!app_assoc.
    Qed.

    Lemma slice_freeze_sumany_bconv {iv: bool} `{!Sized 𝔇} m ζm ys q tπ d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → syn_pindep 𝔇 = true → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true →
      (∀ p, col_path rc q None p → blk_lookup_opt ζm p = None) →
      ⧖((m + S d) `max` g) -∗
      ltype_obownb [] false false false iv (SliceLty ltS) m (lty_pat (SliceLty ltS))
        (lty_rfn (SliceLty ltS) ys ζm q) tπ d g tid l -∗
      ltype_obownb [] false false false iv (SliceLty ltS') m (lty_pat (SliceLty ltS'))
        (lty_rfn (SliceLty ltS') ys ζm q) tπ d g tid l.
    Proof.
      intros HK HKc Hi Hj Hcs Hn. rewrite (lty_rfn_freeze_sumany ys ζm q Hi Hj Hn).
      cbn [ltype_obownb lty_pat lty_rfn].
      rewrite /slice_bnode /elems_bnode /pat_nth /=.
      iIntros "#⧖ (%tπs & %Ht & B)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_impl with "B"). iIntros "!>" (j' e tπ' He _) "H".
      rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
      rewrite !lty_rfn_plug !lty_pat_plug.
      iApply (obown_plug_cpos_wand with "[] H"); [done|].
      iIntros (iv' m' d' tπ'' l' Heq) "H". iApply (sumany_col_phantom with "[] H"); [done|done|done|].
      by rewrite (_: m' + S d' = m + S d); [|lia].
    Qed.

    Lemma lty_wfg_sumany_col s :
      lts +!! j = pctx_plug Kc (OfTy ty) → lty_colok false (SumAnyLty EL lts') = true →
      lty_wfg s (SumAnyLty EL lts) → lty_wfg s (SumAnyLty EL lts').
    Proof.
      intros Hj Hc. cbn [lty_wfg]. intros (Hp & Hr & Hk & Hv & Hw).
      split; [exact Hp|]. split; [exact Hr|]. split; [exact Hk|]. split; [done|].
      apply foldr_and_hcmap, HForall_hlookup_iff=> i.
      have Hi := HForall_hlookup _ _ i (proj1 (foldr_and_hcmap _ _) Hw). cbv beta in Hi |- *.
      destruct (decide (i = j)) as [->|Hij]; [|by rewrite hlookup_hlist_set_ne].
      rewrite hlookup_hlist_set. rewrite Hj in Hi. destruct Hi as (Hs & Hwi & _).
      split_and!; [done| |].
      - eapply (lty_wfg_plug_change Kc _ (OfTy ty)); [done|exact Hwi|].
        eapply (lty_wfg_leaf _ (OfTy ty)); [done|done|]. by eapply lty_wfg_plug.
      - cbn [lty_colok] in Hc. apply andb_true_iff in Hc as [Hc _].
        have Hcj := forallb_hcmap_hlookup (λ _ lt, lty_colok false lt) lts' j Hc. cbv beta in Hcj.
        rewrite hlookup_hlist_set in Hcj. apply (lty_colok_no_open false _ Hcj).
    Qed.

    Lemma lty_wfg_slice_freeze_sumany s :
      pctx_cpos Ke → lts +!! j = pctx_plug Kc (OfTy ty) → lty_colok false ltS' = true →
      lty_wfg s (SliceLty ltS) → lty_wfg s (SliceLty ltS').
    Proof.
      intros HK Hj Hc'. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
      have Hcs : lty_colok false (SumAnyLty EL lts') = true.
      { destruct (lty_colok_plug_cpos_hole Ke false _ HK Hc') as [[|] Hb]; exact Hb. }
      split_and!; try done.
      eapply (lty_wfg_plug_change Ke _ (SumAnyLty EL lts)); [|exact Hw|].
      - by apply lty_fold_sumany_col.
      - apply lty_wfg_sumany_col; [done|done|]. by eapply lty_wfg_plug.
    Qed.

    Lemma pat_blk_lfts_sumany_col α :
      lts +!! j = pctx_plug Kc (OfTy ty) →
      α ∈ pat_blk_lfts (lty_pat (SumAnyLty EL lts')) →
      α = κ ∨ α ∈ pat_blk_lfts (lty_pat (SumAnyLty EL lts)).
    Proof.
      intros Hj. cbn [lty_pat]. change (pat_blk_lfts (PatSum ?x)) with (pat_blk_lfts x).
      rewrite !pat_blk_lfts_struct hcmap_hlist_set.
      have Hl : hcmap (λ _ lt, lty_pat lt) lts =
        <[fin_to_nat j := lty_pat (lts +!! j)]> (hcmap (λ _ lt, lty_pat lt) lts).
      { symmetry. apply list_insert_id. apply hcmap_lookup. }
      intros Hα.
      destruct (elem_of_concat_insert _ _ _ _ (lty_pat (lts +!! j)) _ Hα) as [Hα'|Hα'];
        [|right; by rewrite Hl].
      rewrite lty_pat_plug in Hα'.
      destruct (pat_blk_lfts_plug Kc (lty_pat (OfTy ty)) (lty_pat (UniqBlocked ty κ)) α Hα') as [Hκ|Hold].
      - left. cbn in Hκ. set_solver.
      - right. rewrite Hl. apply elem_of_concat_insert_at; [rewrite length_hcmap; apply fin_to_nat_lt|].
        by rewrite Hj lty_pat_plug.
    Qed.
    Lemma pat_okeys_sumany_col α :
      pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      α ∈ pat_okeys (lty_pat (SumAnyLty EL lts')) → α ∈ pat_okeys (lty_pat (SumAnyLty EL lts)).
    Proof.
      intros HKc Hj. cbn [lty_pat]. change (pat_okeys (PatSum ?x)) with (pat_okeys x).
      rewrite !pat_okeys_struct hcmap_hlist_set.
      have Hl : hcmap (λ _ lt, lty_pat lt) lts =
        <[fin_to_nat j := lty_pat (lts +!! j)]> (hcmap (λ _ lt, lty_pat lt) lts).
      { symmetry. apply list_insert_id. apply hcmap_lookup. }
      intros Hα.
      destruct (elem_of_concat_insert _ _ _ _ (lty_pat (lts +!! j)) _ Hα) as [Hα'|Hα'];
        [|by rewrite Hl].
      rewrite Hl. apply elem_of_concat_insert_at; [rewrite length_hcmap; apply fin_to_nat_lt|].
      rewrite Hj !lty_pat_plug. rewrite lty_pat_plug in Hα'.
      rewrite (pat_okeys_plug Kc) in Hα'; [|exact (pctx_cpos_noshr Kc HKc)].
      rewrite (pat_okeys_plug Kc); [|exact (pctx_cpos_noshr Kc HKc)].
      simpl in Hα' |- *. done.
    Qed.
  End sumany_freeze.

  (** The column freeze (E10) at a component of an enum at any variant: every element at variant
      [j] gets a blocked leaf at [κ] from which nothing was lent at the position [Kc] of its
      payload, the elements at another variant are unchanged, and the blocking map loses its
      entries at the paths of the column. As [type_vplace_slice_freeze_instr]; the other
      components have no blocked leaves, and at most one variant of the uniform enum holds
      blocked leaves ([lty_colok] of the result). *)
  Lemma ghost_vplace_slice_freeze_sumany {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → syn_pindep 𝔇 = true →
    lts +!! j = pctx_plug Kc (OfTy ty) → lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
    (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_incl E L κ (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty lt)) +[] (pctx_plug K (SliceLty lt')) +[]
      (S (pctx_vne K) + 2)
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Kc (false :: pctx_path Ke []))
        (pctx_vpath K) None a.2)]).
  Proof.
    intros lt lt' HK HKc Hi Hj -> Hpi Hc Hh Hfat Hincl Alv. subst lt lt'.
    have Hcs : lty_colok false (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))) = true.
    { destruct (lty_colok_plug_cpos_hole Ke false _ HK Hc) as [[|] Hb]; exact Hb. }
    set rc := pctx_path Kc (false :: pctx_path Ke []).
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _ (pctx_plug K (SliceLty _)) _
      +[] +[] +[] 0 (S (pctx_vne K) + 2));
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (pctx_vpath K) None))|
       apply (vplace_ghost_change_hole_rfnmI E L p K (SliceLty _) (SliceLty _) +[] +[] -[]
         (λ _, True) (λ _ ζm q _, ∀ p, col_path rc q None p → blk_lookup_opt ζm p = None) True
         (S (pctx_vne K)))]].
    - intros post [a []] mask π Hpost. simpl. split; [|by intros _].
      intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
    - intros y ζm. by apply (lty_vrfn_freeze_sumany_filter EL Ke lts j Kc ty).
    - exact Alv.
    - cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by apply lty_fold_sumany_col.
    - cbn [lty_num_receipts].
      set e := pctx_vne K. set mm := pctx_vnmm K.
      have H1 := lty_ncol_plug_cpos_eq Ke (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))))
        (SumAnyLty EL lts) e mm HK.
      have H5 : lty_ncol (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))))
          (pctx_ne Ke e mm) (pctx_nmm Ke e mm) + lty_ncol (pctx_plug Kc (OfTy ty)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) =
        lty_ncol (SumAnyLty EL lts) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) +
          lty_ncol (pctx_plug Kc (UniqBlocked ty κ)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm).
      { rewrite -Hj. cbn [lty_ncol].
        exact (hsum_hlist_set (λ _ lt, lty_ncol lt (pctx_ne Ke e mm) (pctx_nmm Ke e mm)) lts j
          (pctx_plug Kc (UniqBlocked ty κ))). }
      have H6 := lty_ncol_plug_cpos_eq Kc (UniqBlocked ty κ) (OfTy ty) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) HKc.
      simpl in H6. rewrite !(pctx_cpos_ne Kc _ _ HKc) in H6. rewrite !(pctx_cpos_ne Ke _ _ HK) in H1 H5 H6.
      lia.
    - apply Forall_forall=> α Hα. cbn [lty_pat] in Hα |- *.
      rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug in Hα |- *.
      have Hok : α ∈ pat_okeys (pctx_pat Ke (lty_pat (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))))) →
        α ∈ pat_okeys (pctx_pat Ke (lty_pat (SumAnyLty EL lts))).
      { rewrite !(pat_okeys_plug Ke); [|exact (pctx_cpos_noshr Ke HK)..].
        rewrite !elem_of_app. intros [?|Ho]; [by left|right].
        by apply (pat_okeys_sumany_col EL lts j Kc ty κ). }
      destruct (pat_blk_lfts_plug Ke (lty_pat (SumAnyLty EL lts)) _ α Hα) as [Hnew|Hold].
      + destruct (pat_blk_lfts_sumany_col EL lts j Kc ty κ α Hj Hnew) as [->|Hnew'].
        * right. exact Hincl.
        * left. split; [by apply pat_blk_lfts_plug_cpos|exact Hok].
      + left. split; [exact Hold|exact Hok].
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_freeze_sumany.
    - intros xl y ζm q _ Hn. apply rfn_conv_eq. by rewrite lty_rfn_freeze_sumany.
    - by iIntros.
    - split.
      + intros κ' Hu. apply uniq_hole_conv_slice_rfnmFI; [done|done| | |].
        * cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by apply lty_fold_sumany_col.
        * intros xl xs ζm q _ Hn. apply rfn_conv_eq. by rewrite lty_rfn_freeze_sumany.
        * iIntros (xl _ E' ζm ys q tπ d g tid l _ _ Hn) "#⧖ H !>". iSplit; [done|].
          by iApply (slice_freeze_sumany_bconv EL Ke lts j Kc ty κ 0 with "⧖ H").
      + intros Hu.
        have Hv : pctx_vfat K = true.
        { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
        have Hx : pctx_xseen K = false.
        { rename select (PctxVRoot K) into HR. destruct (pctx_xseen K) eqn:Hs; [|done]. exfalso.
          destruct K; try (exfalso; exact HR); simpl in Hv, Hs; try done.
          all: try destruct (pctx_holeb _); try done.
          all: have := pctx_xseen_hfat_gen _ true (Is_true_eq_left _ Hs); congruence. }
        split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l Hbk Hn _ _) "#⧖ H !>".
        have -> : bk = [] by apply Hbk; rewrite Hv.
        iSplit; [done|]. by iApply (slice_freeze_sumany_bconv EL Ke lts j Kc ty κ m with "⧖ H").
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_freeze_sumany_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → syn_pindep 𝔇 = true →
    lts +!! j = pctx_plug Kc (OfTy ty) → lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
    (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_incl E L κ (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty lt)] (skips (S (pctx_vne K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Kc (false :: pctx_path Ke []))
        (pctx_vpath K) None a.2)]).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_freeze_sumany. Qed.
End slice_enum_place.
