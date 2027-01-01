(** * Focus on an element of a uniform slice place

The element [k] of a uniform slice place [SliceLty lte] is focused at a run-time index
([VariableLength pi], from a value [pi ◁ᵥ int_ty usize]) or at a constant one ([ConstLength k]):
the slice place [SliceAtLty lte px lte], of the same refinement (the elements are at the same
paths, [lty_rfn_sliceat_same]), whose element [px_len px 0] is the hole of [PSliceAt]. The
precondition is [k < length]. Unfocus is the converse, without a precondition. The elements
have no blocked leaves and no receipts ([pat_blk_lfts], [lty_ncol]). The rules are at a
slice-typed hole of any context [K] that is not a part of a slice place ([pctx_hnsl K]), at the
hole of concatenation steps [Ks]: in [Uniq κ] mode at the whole referent of a unique borrow, in
[Owned] mode otherwise, and below a shared reference as a change of the view; and at the slice
place of an array ([AsSliceLty n ty (pctx_plug Ks (SliceLty lte))]) at any hole. See
[design_docs/slice-unfold-design.md], §3.4 rules 1 and 2. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_proj_cases slice_own_place place_view.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree.
Set Default Proof Using "Type".

Section slice_focus_place.
  Context `{!typeG Σ}.

  (** ** The focused slice place of the elements of a uniform slice place *)

  Lemma lty_rfn_sliceat_same {𝔄} (lt: lty 𝔄) px xs ζm q :
    lty_rfn (SliceAtLty lt px lt) xs ζm q = lty_rfn (SliceLty lt) xs ζm q.
  Proof. cbn [lty_rfn]. f_equal. apply imap_ext=> j x _. by case_decide. Qed.

  Lemma pat_blk_sliceat_elem {𝔄} (lt: lty 𝔄) px :
    pat_blk_lfts (lty_pat lt) = [] → pat_blk_lfts (lty_pat (SliceAtLty lt px lt)) = [].
  Proof. intros Hp. cbn [lty_pat]. by rewrite pat_blk_lfts_struct /= Hp. Qed.

  Lemma lty_excl_sliceat_elem b {𝔄} (lt: lty 𝔄) px :
    lty_colok b lt = true → pat_blk_lfts (lty_pat lt) = [] →
    lty_xexcl (SliceAtLty lt px lt) = lty_xexcl (SliceLty lt).
  Proof.
    intros Hc Hp. have Hx := lty_colok_excl b lt Hc Hp.
    apply lty_xexcl_ext=> [[n|]]; cbn [slty_excl]; rewrite Hx //=.
    induction (seq 0 n) as [|j js IH]; [done|]. simpl. by case_decide.
  Qed.

  Lemma lty_xexcl_slice_of_nil {𝔄} (lt: lty 𝔄) : lty_excl lt = [] → lty_xexcl (SliceLty lt) = λ _, [].
  Proof.
    intros Hx. apply functional_extensionality. intros [n|]; rewrite /lty_xexcl; cbn [slty_excl]; [|done].
    rewrite Hx. induction (seq 0 n) as [|j js IH]; [done|]. by rewrite /= IH.
  Qed.

  (** The exclusive bytes of the focus and the unfocus of a uniform slice place whose elements
      have none. *)
  Lemma lty_vxeq_sliceat_focus b {𝔄} (lt: lty 𝔄) px :
    lty_colok b lt = true → pat_blk_lfts (lty_pat lt) = [] → lty_vxeq (SliceLty lt) (SliceAtLty lt px lt).
  Proof.
    intros Hc Hp. have Hx := lty_xexcl_slice_of_nil lt (lty_colok_excl b lt Hc Hp).
    apply lty_vxeq_of_xnil; [done|]. by rewrite (lty_excl_sliceat_elem b).
  Qed.

  Lemma lty_vxeq_sliceat_unfocus b {𝔄} (lt: lty 𝔄) px :
    lty_colok b lt = true → pat_blk_lfts (lty_pat lt) = [] → lty_vxeq (SliceAtLty lt px lt) (SliceLty lt).
  Proof.
    intros Hc Hp. have Hx := lty_xexcl_slice_of_nil lt (lty_colok_excl b lt Hc Hp).
    apply lty_vxeq_of_xnil; [|done]. by rewrite (lty_excl_sliceat_elem b).
  Qed.

  Lemma lty_num_receipts_sliceat_elem {𝔄} (lt: lty 𝔄) px :
    (∀ e mm, lty_ncol lt e mm = 0) →
    lty_num_receipts (SliceAtLty lt px lt) = lty_num_receipts (SliceLty lt).
  Proof.
    intros Hn. fun_ext=> e. fun_ext=> mm. cbn [lty_num_receipts].
    have := lty_num_receipts_le_ncol lt e mm. rewrite Hn. lia.
  Qed.

  Lemma lty_wfg_slice_focus s {𝔄} (lt: lty 𝔄) px :
    px_end px = false → px_closed px → wp_meta s = true →
    lty_wfg s (SliceLty lt) → lty_wfg s (SliceAtLty lt px lt).
  Proof.
    intros He Hc Hm. destruct s as [r v pt rs k op mt]; simpl in Hm; subst mt; destruct v, pt, rs, k; simpl; rewrite ?He;
      naive_solver.
  Qed.
  Lemma lty_wfg_slice_unfocus s {𝔄} (lt: lty 𝔄) px :
    lty_wfg s (SliceAtLty lt px lt) → lty_wfg s (SliceLty lt).
  Proof. destruct s as [r v pt rs k op mt]; destruct v, pt, rs, k; simpl; naive_solver. Qed.

  Lemma lty_vin_slice_focus {𝔄} (lt: lty 𝔄) px ys :
    px_ok px → px_len px 0 < length ys → lty_vin (SliceLty lt) ys → lty_vin (SliceAtLty lt px lt) ys.
  Proof.
    intros ?? H. split_and!; [done|done|done|]. intros j x Hx. cbn [lty_vin] in H. rewrite Forall_lookup in H.
    case_decide; by eapply H.
  Qed.
  Lemma lty_vin_slice_unfocus {𝔄} (lt: lty 𝔄) px ys :
    lty_vin (SliceAtLty lt px lt) ys → lty_vin (SliceLty lt) ys.
  Proof.
    intros (_ & _ & _ & H). cbn [lty_vin]. apply Forall_lookup=> j x Hx. specialize (H j x Hx). by case_decide.
  Qed.

  Lemma slice_focus_bconv {iv: bool} {bk 𝔄} (lt: lty 𝔄) b px m E ζm ys q tπ d g tid l :
    lty_colok b lt = true → px_ok px ∧ px_len px 0 < length ys →
    ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (SliceAtLty lt px lt) m
      (lty_pat (SliceAtLty lt px lt)) (lty_rfn (SliceAtLty lt px lt) ys ζm q) tπ d g tid l.
  Proof.
    intros Hc [Hok Hk]. rewrite lty_rfn_sliceat_same. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "(%tπs & %Ht & B) !>". iSplit; [done|]. rewrite length_imap. iSplit; [done|].
    iExists tπs. iSplit; [done|]. iApply (big_sepL2_mono with "B"). iIntros (j e tπ' _ _) "H".
    destruct (decide (j = px_len px 0)); [|done]. by rewrite (ltype_obownb_colok_o bk false false b).
  Qed.

  Lemma slice_unfocus_bconv {iv: bool} {bk 𝔄} (lt: lty 𝔄) b px m E ζm ys q tπ d g tid l :
    lty_colok b lt = true →
    ltype_obownb bk false false false iv (SliceAtLty lt px lt) m (lty_pat (SliceAtLty lt px lt))
      (lty_rfn (SliceAtLty lt px lt) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l.
  Proof.
    intros Hc. rewrite lty_rfn_sliceat_same. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "(_ & %tπs & %Ht & B) !>". iSplit; [done|]. iExists tπs. iSplit; [done|].
    iApply (big_sepL2_mono with "B"). iIntros (j e tπ' _ _) "H".
    destruct (decide (j = px_len px 0)); [|done]. by rewrite (ltype_obownb_colok_o bk false false b).
  Qed.

  (** ** Focus and unfocus at a slice-typed hole *)

  Lemma ghost_vplace_slice_focus_path {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[] 2
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hc Hb Hn Hh HKs Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y xl, Z.to_nat (phd xl) < length (pctx_get Ks y)) True)].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. by apply lty_num_receipts_sliceat_elem.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_sliceat_elem].
    - done.
    - intros xl [Hok _]. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|exact (px_ok_closed _ Hok)|by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_sliceat_same.
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) < length ys));
        [done|done|done|done|by apply pat_blk_sliceat_elem|by apply (lty_vxeq_sliceat_focus false)| |].
      + intros. by apply lty_rfn_sliceat_same.
      + intros xl [Hok Hl] ? ? E' ? ζm ys q tπ d g tid l Hy. apply (slice_focus_bconv _ false); [done|].
        split; [done|]. by rewrite Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_focus_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hc Hb Hn Hh HKs Hmt Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y xl, Z.to_nat (phd xl) < length (pctx_get Ks y)) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_focus_path.
    - intros _. split_and!.
      + exact Alv.
      + by apply lty_fold_plug_eq'.
      + apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. by apply lty_num_receipts_sliceat_elem.
      + intros xl [Hok _]. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
        eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
        apply lty_wfg_slice_focus; [done|exact (px_ok_closed _ Hok)|by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
      + iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
        apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
        by rewrite /px_len Hpv.
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks).
        split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        destruct Hq as [Hok Hl]. apply lty_vin_slice_focus; [done|by rewrite Hl|done].
      + by iIntros.
      + intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
  Qed.

  Lemma ghost_vplace_slice_focus_const {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (ConstLength k) lte) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, k < length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hb Hn Hh HKs Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, k < length (pctx_get Ks y)) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. by apply lty_num_receipts_sliceat_elem.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_sliceat_elem].
    - done.
    - intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|done|by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (_: plist (~~) []), k < length ys));
        [done|done|done|done|by apply pat_blk_sliceat_elem|by apply (lty_vxeq_sliceat_focus false)| |].
      + intros. by apply lty_rfn_sliceat_same.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_focus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_focus_const_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (ConstLength k) lte) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k < length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hb Hn Hh HKs Hmt Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, k < length (pctx_get Ks y)) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_focus_const.
    - intros _. split_and!.
      + exact Alv.
      + by apply lty_fold_plug_eq'.
      + apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. by apply lty_num_receipts_sliceat_elem.
      + intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
        eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
        apply lty_wfg_slice_focus; [done|done|by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
      + by iIntros.
      + intros xl y _ HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks).
        split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        by apply lty_vin_slice_focus.
      + by iIntros.
      + intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
  Qed.

  Lemma ghost_vplace_slice_unfocus {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px :
    let lt := pctx_plug Ks (SliceAtLty lte px lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2 (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hc Hb Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_plug_le=> e mm /=. lia.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
      apply lty_wfg_slice_unfocus.
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (_: plist (~~) []), True));
        [done|done|done|done|by apply pat_blk_slice_elem|by apply (lty_vxeq_sliceat_unfocus false)| |].
      + intros. by rewrite lty_rfn_sliceat_same.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (slice_unfocus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_unfocus_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px :
    let lt := pctx_plug Ks (SliceAtLty lte px lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hc Hb Hh HKs Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_unfocus.
    - intros _. split_and!.
      + exact Alv.
      + by apply lty_fold_plug_eq'.
      + apply lty_num_receipts_plug_le=> e mm /=. lia.
      + intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
        apply lty_wfg_slice_unfocus.
      + by iIntros.
      + intros xl y _ _ Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks).
        split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        by eapply lty_vin_slice_unfocus.
      + by iIntros.
      + intros post [a []] mask π Hpost. split; [done|]. by intros _.
  Qed.

  (** ** Focus and unfocus at the slice place of an array *)

  Lemma ghost_vplace_asslice_focus_path {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte)) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[] 2
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hc Hb Hn HKs Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y xl, Z.to_nat (phd xl) < length (pctx_get Ks (array_to_list y))) True)].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm.
      by rewrite lty_num_receipts_sliceat_elem.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_sliceat_elem].
    - by apply pctx_hnsl_nslice.
    - intros xl [Hok _]. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change (PAsSlice n ty Ks) _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|exact (px_ok_closed _ Hok)|by rewrite /= pctx_concats_meta|exact (lty_wfg_plug (PAsSlice n ty Ks) _ _ Hw)].
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_sliceat_same.
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_asslice n K ty Ks _ _ _
        (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) < length ys));
        [done|done|done|done|by apply pat_blk_sliceat_elem|by apply (lty_vxeq_sliceat_focus false)| |].
      + intros. by apply lty_rfn_sliceat_same.
      + intros xl [Hok Hl] ? ? E' ? ζm ys q tπ d g tid l Hy. apply (slice_focus_bconv _ false); [done|].
        split; [done|]. by rewrite Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_focus_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte)) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hc Hb Hn HKs Hmt Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y xl, Z.to_nat (phd xl) < length (pctx_get Ks (array_to_list y))) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_focus_path.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm.
        by rewrite lty_num_receipts_sliceat_elem.
      + intros xl [Hok _]. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
        eapply (lty_wfg_plug_change (PAsSlice n ty Ks) _ (SliceLty lte)); [done|exact Hw|].
        apply lty_wfg_slice_focus; [done|exact (px_ok_closed _ Hok)|by rewrite /= pctx_concats_meta|exact (lty_wfg_plug (PAsSlice n ty Ks) _ _ Hw)].
      + iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
        apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
        by rewrite /px_len Hpv.
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        destruct Hq as [Hok Hl]. apply lty_vin_slice_focus; [done|by rewrite Hl|done].
      + by iIntros.
      + intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
  Qed.

  Lemma ghost_vplace_asslice_focus_const {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceAtLty lte (ConstLength k) lte)) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π,
        k < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hb Hn HKs Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, k < length (pctx_get Ks (array_to_list y))) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm.
      by rewrite lty_num_receipts_sliceat_elem.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_sliceat_elem].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change (PAsSlice n ty Ks) _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|done|by rewrite /= pctx_concats_meta|exact (lty_wfg_plug (PAsSlice n ty Ks) _ _ Hw)].
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ ys (_: plist (~~) []), k < length ys));
        [done|done|done|done|by apply pat_blk_sliceat_elem|by apply (lty_vxeq_sliceat_focus false)| |].
      + intros. by apply lty_rfn_sliceat_same.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_focus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_focus_const_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceAtLty lte (ConstLength k) lte)) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        k < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hb Hn HKs Hmt Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, k < length (pctx_get Ks (array_to_list y))) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_focus_const.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm.
        by rewrite lty_num_receipts_sliceat_elem.
      + intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
        eapply (lty_wfg_plug_change (PAsSlice n ty Ks) _ (SliceLty lte)); [done|exact Hw|].
        apply lty_wfg_slice_focus; [done|done|by rewrite /= pctx_concats_meta|exact (lty_wfg_plug (PAsSlice n ty Ks) _ _ Hw)].
      + by iIntros.
      + intros xl y _ HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        by apply lty_vin_slice_focus.
      + by iIntros.
      + intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
  Qed.

  Lemma ghost_vplace_asslice_unfocus {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) px :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceAtLty lte px lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2 (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hc Hb HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - apply (lty_num_receipts_plug_le (PAsSlice n ty Ks))=> e mm /=. lia.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|].
      intros s'. apply lty_wfg_slice_unfocus.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|by apply pat_blk_slice_elem|by apply (lty_vxeq_sliceat_unfocus false)| |].
      + intros. by rewrite lty_rfn_sliceat_same.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (slice_unfocus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_unfocus_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) px :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceAtLty lte px lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hc Hb HKs Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_unfocus.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + apply (lty_num_receipts_plug_le (PAsSlice n ty Ks))=> e mm /=. lia.
      + intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|].
        intros s'. apply lty_wfg_slice_unfocus.
      + by iIntros.
      + intros xl y _ _ Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        by eapply lty_vin_slice_unfocus.
      + by iIntros.
      + intros post [a []] mask π Hpost. split; [done|]. by intros _.
  Qed.
End slice_focus_place.
