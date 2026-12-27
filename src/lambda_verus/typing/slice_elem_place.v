(** * Element-wise conversions of uniform slice places at any hole

The elements of a uniform slice place [SliceLty (OfTy (struct_ty L tyl))] are unfolded into the
structs of their fields, [SliceLty (StructLty L (hmap OfTy tyl))], and folded back, at a
slice-typed hole of any context [K] that is not a part of a slice place ([pctx_hnsl K]): in
[Uniq κ] mode at the whole referent of a unique borrow ([uniq_hole_conv_slice_rfn]), in
[Owned] mode otherwise ([concats_bconv]), and below a shared reference as a change of the view
([type_change_vplace_view]). The refinement of the slice place changes (from the values of
the elements to the refinements of their fields) for one of the same metadata, denotation and
masks ([rfn_conv]). See [design_docs/slice-unfold-design.md], §3.4 rule 5. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_proj_cases slice_own_place place_view.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug.
Set Default Proof Using "Type".

Section slice_elem_place.
  Context `{!typeG Σ}.

  (** ** Refinements *)

  Lemma rfn_conv_slice_fmap {𝔅} (f f': ~~𝔅 → prfn 𝔅) (xs: list (~~𝔅)) :
    (∀ x, rfn_conv (f x) (f' x)) →
    rfn_conv (𝔄:=sliceₛ 𝔅) (inr (f <$> xs)) (inr (f' <$> xs)).
  Proof.
    intros H. split_and!.
    - by rewrite !prfn_pmeta_slice !length_fmap.
    - intros π. cbn [prfn_den]. rewrite -!list_fmap_compose. apply list_fmap_ext=> j x _.
      destruct (H x) as (_ & Hd & _). apply Hd.
    - intros ζl Hf. cbn [prfn_rsv] in Hf |- *. apply Forall_fmap. apply Forall_fmap in Hf.
      eapply Forall_impl; [exact Hf|]. intros x Hx. destruct (H x) as (_ & _ & Hr & _). by apply Hr.
    - intros n π. cbn [prfn_bmask]. f_equal. rewrite !imap_fmap. apply imap_ext=> j x _.
      destruct (H x) as (_ & _ & _ & Hm). by rewrite /= Hm.
  Qed.

  Lemma rfn_conv_in_fields {𝔄l} L (x: ~~(structₛ L 𝔄l)) :
    rfn_conv (inl (PlaceIn x)) (prfn_fields_in L x).
  Proof.
    split_and!.
    - done.
    - intros π. by rewrite prfn_den_fields_in prfn_den_in.
    - intros ζl _. apply prfn_rsv_fields_in.
    - intros n π. by rewrite prfn_bmask_fields_in prfn_bmask_inl.
  Qed.

  Lemma rfn_conv_fields_in {𝔄l} L (x: ~~(structₛ L 𝔄l)) :
    rfn_conv (prfn_fields_in L x) (inl (PlaceIn x)).
  Proof.
    split_and!.
    - done.
    - intros π. by rewrite prfn_den_fields_in prfn_den_in.
    - intros ζl _. apply prfn_rsv_in.
    - intros n π. by rewrite prfn_bmask_fields_in prfn_bmask_inl.
  Qed.

  Lemma lty_rfn_slice_struct_fields {𝔄l} L (tyl: typel 𝔄l) xs ζm q :
    lty_rfn (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) xs ζm q =
      inr ((λ x, prfn_fields_in L x) <$> xs).
  Proof.
    rewrite lty_rfn_slice_irrel; [|apply pat_blk_lfts_ofty_fields]. f_equal.
    apply list_fmap_ext=> j x _. apply lty_rfn_struct_ofty.
  Qed.

  Lemma rfn_conv_slice_struct_unfold {𝔄l} L (tyl: typel 𝔄l) xs ζm q :
    rfn_conv (lty_rfn (SliceLty (OfTy (struct_ty L tyl))) xs ζm q)
      (lty_rfn (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) xs ζm q).
  Proof.
    rewrite lty_rfn_slice_ofty lty_rfn_slice_struct_fields.
    apply (rfn_conv_slice_fmap (𝔅:=structₛ L 𝔄l) (λ x, inl (PlaceIn x)) (λ x, prfn_fields_in L x)).
    apply rfn_conv_in_fields.
  Qed.

  Lemma rfn_conv_slice_struct_fold {𝔄l} L (tyl: typel 𝔄l) xs ζm q :
    rfn_conv (lty_rfn (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) xs ζm q)
      (lty_rfn (SliceLty (OfTy (struct_ty L tyl))) xs ζm q).
  Proof.
    rewrite lty_rfn_slice_ofty lty_rfn_slice_struct_fields.
    apply (rfn_conv_slice_fmap (𝔅:=structₛ L 𝔄l) (λ x, prfn_fields_in L x) (λ x, inl (PlaceIn x))).
    apply rfn_conv_fields_in.
  Qed.

  (** ** The rules *)

  Lemma ghost_vplace_slice_unfold_struct {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L p Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))) +[]
      (pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hh Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfn E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by rewrite /= lty_fold_ofty_fields.
    - intros e mm. cbn [lty_num_receipts]. rewrite lty_ncol_struct_ofty. simpl. lia.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, pat_blk_lfts_ofty_fields.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. apply lty_wfg_slice_unfold_struct. by apply TCForall_Forall.
    - intros. apply rfn_conv_slice_struct_unfold.
    - by iIntros.
    - apply (vhole_conv_concats_rfn K PHole _ _ (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= lty_fold_ofty_fields|apply pat_blk_slice_elem, pat_blk_lfts_ofty_fields|done| |].
      + intros. apply rfn_conv_slice_struct_unfold.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l _) "H !>". iSplit; [done|].
        by iApply slice_struct_unfold_obown.
    - by iIntros.
  Qed.

  Lemma ghost_vplace_slice_fold_struct {𝔄l 𝔄} E L p Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))) +[]
      (pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hh Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfn E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by rewrite /= lty_fold_ofty_fields.
    - intros e mm. cbn [lty_num_receipts]. rewrite lty_ncol_struct_ofty. simpl. lia.
    - by apply lty_blk_ok_nil.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. apply lty_wfg_slice_fold_struct.
    - intros. apply rfn_conv_slice_struct_fold.
    - by iIntros.
    - apply (vhole_conv_concats_rfn K PHole _ _ (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= lty_fold_ofty_fields|done|done| |].
      + intros. apply rfn_conv_slice_struct_fold.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l _) "H !>". iSplit; [done|].
        by iApply slice_struct_fold_obown.
    - by iIntros.
  Qed.

  (** The elements of a slice place at a slice-typed hole of any context that is not a part
      of a slice place: unfolded into the structs of their fields, and back. *)
  Lemma type_vplace_slice_unfold_struct_instr {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hh Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_unfold_struct.
    - intros _. split_and!.
      + exact Alv.
      + by rewrite /= lty_fold_ofty_fields.
      + intros e mm. cbn [lty_num_receipts]. rewrite lty_ncol_struct_ofty. simpl. lia.
      + apply lty_wf_to_all=> s. apply lty_wfg_slice_unfold_struct. by apply TCForall_Forall.
      + intros y _ _. apply Forall_forall=> x _. apply ltys_vin_ofty.
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.

  Lemma type_vplace_slice_fold_struct_instr {𝔄l 𝔄} E L I p Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hh Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_fold_struct.
    - intros _. split_and!.
      + exact Alv.
      + by rewrite /= lty_fold_ofty_fields.
      + intros e mm. cbn [lty_num_receipts]. rewrite lty_ncol_struct_ofty. simpl. lia.
      + apply lty_wf_to_all=> s. apply lty_wfg_slice_fold_struct.
      + intros y _ _. done.
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.

  (** ** The slice place of an array *)

  Lemma rfn_conv_parray_set {𝔄} n (base: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔄))
      (es es': list (prfn 𝔄)) :
    length es = n → rfn_conv (𝔄:=sliceₛ 𝔄) (inr es) (inr es') →
    rfn_conv (𝔄:=arrayₛ n 𝔄) (inr (parray_set n base es)) (inr (parray_set n base es')).
  Proof.
    intros Hl (Hpm & Hd & Hr & Hm).
    have Hl' : length es' = n.
    { rewrite !prfn_pmeta_slice in Hpm. injection Hpm. lia. }
    split_and!.
    - done.
    - intros π. cbn [prfn_den]. rewrite pmap_parray_set; [|exact Hl']. rewrite pmap_parray_set; [|exact Hl].
      f_equal. exact (Hd π).
    - intros ζl. rewrite !prfn_rsv_asslice //. apply Hr.
    - intros m π. rewrite !prfn_bmask_array //. exact (Hm m π).
  Qed.

  Lemma rfn_conv_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (X X': lty (sliceₛ 𝔄)) y ζm q :
    lty_sshape X → lty_sshape X' →
    rfn_conv (lty_rfn X (array_to_list y) ζm (fcode 0 ++ q))
      (lty_rfn X' (array_to_list y) ζm (fcode 0 ++ q)) →
    rfn_conv (lty_rfn (AsSliceLty n ty X) y ζm q) (lty_rfn (AsSliceLty n ty X') y ζm q).
  Proof.
    intros HX HX' Hc. cbn [lty_rfn]. apply rfn_conv_parray_set.
    - by rewrite length_lty_rfn_sshape // length_array_to_list.
    - by rewrite -!lty_rfn_sshape.
  Qed.

  Lemma ghost_vplace_asslice_unfold_struct {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L p n `{!ArrayLen n} Lay
      (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))) +[]
      (pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfn E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, (lty_num_receipts_asslice_concats n _ PHole). intros e mm.
      cbn [lty_num_receipts]. by rewrite lty_ncol_struct_ofty.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n (struct_ty Lay tyl) PHole)); [done|].
      apply pat_blk_slice_elem, pat_blk_lfts_ofty_fields.
    - by apply pctx_hnsl_nslice.
    - intros _ _. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n (struct_ty Lay tyl) PHole));
        [by rewrite /= lty_fold_ofty_fields|]. intros s'. apply lty_wfg_slice_unfold_struct. by apply TCForall_Forall.
    - intros. apply rfn_conv_asslice; [done|done|]. apply rfn_conv_slice_struct_unfold.
    - by iIntros.
    - apply (vhole_conv_asslice_rfn n K _ PHole _ _ (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= lty_fold_ofty_fields|apply pat_blk_slice_elem, pat_blk_lfts_ofty_fields|done| |].
      + intros. apply rfn_conv_asslice; [done|done|]. apply rfn_conv_slice_struct_unfold.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l _) "H !>". iSplit; [done|].
        by iApply slice_struct_unfold_obown.
    - by iIntros.
  Qed.

  Lemma ghost_vplace_asslice_fold_struct {𝔄l 𝔄} E L p n `{!ArrayLen n} Lay
      (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))) +[]
      (pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfn E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, (lty_num_receipts_asslice_concats n _ PHole). intros e mm.
      cbn [lty_num_receipts]. by rewrite lty_ncol_struct_ofty.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n (struct_ty Lay tyl) PHole)); [done|done].
    - by apply pctx_hnsl_nslice.
    - intros _ _. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n (struct_ty Lay tyl) PHole));
        [by rewrite /= lty_fold_ofty_fields|]. intros s'. apply lty_wfg_slice_fold_struct.
    - intros. apply rfn_conv_asslice; [done|done|]. apply rfn_conv_slice_struct_fold.
    - by iIntros.
    - apply (vhole_conv_asslice_rfn n K _ PHole _ _ (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= lty_fold_ofty_fields|done|done| |].
      + intros. apply rfn_conv_asslice; [done|done|]. apply rfn_conv_slice_struct_fold.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l _) "H !>". iSplit; [done|].
        by iApply slice_struct_fold_obown.
    - by iIntros.
  Qed.

  (** The elements of the slice place of an array at any hole: unfolded into the structs of
      their fields, and back. *)
  Lemma type_vplace_asslice_unfold_struct_instr {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p n `{!ArrayLen n} Lay
      (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I
      +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl)
        (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_unfold_struct.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + apply lty_num_receipts_le_of_eq, (lty_num_receipts_asslice_concats n _ PHole). intros e mm.
        cbn [lty_num_receipts]. by rewrite lty_ncol_struct_ofty.
      + apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n (struct_ty Lay tyl) PHole));
          [by rewrite /= lty_fold_ofty_fields|]. intros s'. apply lty_wfg_slice_unfold_struct. by apply TCForall_Forall.
      + intros y Hy _. apply (lty_vin_plug (PAsSlice n (struct_ty Lay tyl) PHole)) in Hy as (Hk & _ & Hfe).
        apply (lty_vin_plug (PAsSlice n (struct_ty Lay tyl) PHole)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n (struct_ty Lay tyl) PHole)); [exact Hfe|by rewrite /= lty_fold_ofty_fields]].
        apply Forall_forall=> x _. apply ltys_vin_ofty.
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.

  Lemma type_vplace_asslice_fold_struct_instr {𝔄l 𝔄} E L I p n `{!ArrayLen n} Lay
      (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I
      +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl)
        (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_fold_struct.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + apply lty_num_receipts_le_of_eq, (lty_num_receipts_asslice_concats n _ PHole). intros e mm.
        cbn [lty_num_receipts]. by rewrite lty_ncol_struct_ofty.
      + apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n (struct_ty Lay tyl) PHole));
          [by rewrite /= lty_fold_ofty_fields|]. intros s'. apply lty_wfg_slice_fold_struct.
      + intros y Hy _. apply (lty_vin_plug (PAsSlice n (struct_ty Lay tyl) PHole)) in Hy as (Hk & _ & Hfe).
        apply (lty_vin_plug (PAsSlice n (struct_ty Lay tyl) PHole)).
        split_and!; [done|done|erewrite (pctx_feq_fold (PAsSlice n (struct_ty Lay tyl) PHole)); [exact Hfe|by rewrite /= lty_fold_ofty_fields]].
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.
End slice_elem_place.
