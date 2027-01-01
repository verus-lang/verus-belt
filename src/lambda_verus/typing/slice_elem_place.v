(** * Element-wise conversions of uniform slice places at any hole

The elements of a uniform slice place [SliceLty lte] are converted to [SliceLty lte'], element
by element, by an element conversion [elem_conv lte lte']: each element at the same tree, for a
refinement that can replace the old one ([rfn_conv]: the same metadata, denotation and masks),
without blocked leaves (so the refinements do not depend on the paths of the elements). The
instances: the elements unfolded into the structs of their fields,
[SliceLty (OfTy (struct_ty L tyl))] to [SliceLty (StructLty L (hmap OfTy tyl))], and folded
back, at any position inside the element reached by struct fields ([pctx_fields Ke]: the element
[pctx_plug Ke (OfTy (struct_ty L tyl))]). The conversions are at a slice-typed hole of any
context [K] that is not a part of a slice place ([pctx_hnsl K]): in [Uniq κ] mode at the whole
referent of a unique borrow ([uniq_hole_conv_slice_rfn]), in [Owned] mode otherwise
([concats_bconv]), and below a shared reference as a change of the view
([type_change_vplace_view]); and at the slice place of an array at any hole. See
[design_docs/slice-unfold-design.md], §3.4 rule 5. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_proj_cases slice_own_place place_view.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree.
Set Default Proof Using "Type".

Section slice_elem_place.
  Context `{!typeG Σ}.

  (** The positions inside an element of a uniform slice place reached by the fields of structs
      without an unsized tail. *)
  Fixpoint pctx_fields {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ u _ K _ => negb u && pctx_fields K
    | _ => false
    end.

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

  (** The refinement at a struct field changed for one that can replace it. *)
  Lemma rfn_conv_pctx_fields {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) :
    pctx_fields Ke → rfn_conv r r' → rfn_conv (pctx_rfn Ke x ζm q r) (pctx_rfn Ke x ζm q r').
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, q, r, r', HK |- *; simpl in HK; try done.
    apply andb_True in HK as [Hu HK]. destruct u; [done|]. intros Hc.
    destruct (IH (phd (psepr x)) (fcode (length 𝔄lb) ++ q) r r' HK Hc) as (Hpm & Hd & Hr & Hm).
    cbn [pctx_rfn]. split_and!.
    - done.
    - intros π. cbn [prfn_den]. rewrite !pmap_app /=. by rewrite Hd.
    - intros ζl. rewrite !prfn_rsv_struct !pforall_app /=. intros (? & ? & ?). split_and!; [done| |done].
      by apply Hr.
    - intros n π. cbn [prfn_bmask]. f_equal. f_equal.
      rewrite !pmap_app /= !plist_to_list_app_cons /fslot. by rewrite Hm.
  Qed.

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

  (** ** Element conversions

      [elem_conv lte lte']: every element of place type [lte] converted to [lte'], at the same
      tree and at a refinement that can replace the old one ([rfn_conv]), for elements without
      blocked leaves; with the facts of the slice place [SliceLty lte'] (folded type, column
      fact [lty_colok], receipts [lty_ncol], well-formedness, validity). *)
  Definition elem_conv {𝔄} (lte lte': lty 𝔄) : Prop :=
    lty_fold lte' = lty_fold lte ∧
    pat_blk_lfts (lty_pat lte) = [] ∧ pat_blk_lfts (lty_pat lte') = [] ∧
    (lty_colok false lte = true → lty_colok false lte' = true) ∧
    (∀ e mm, lty_ncol lte' e mm ≤ lty_ncol lte e mm) ∧
    (∀ s, lty_wfg s lte → lty_wfg s lte') ∧
    (∀ x, lty_vin lte x → lty_vin lte' x) ∧
    (∀ x ζm q, rfn_conv (lty_rfn lte x ζm q) (lty_rfn lte' x ζm q)) ∧
    (∀ (iv: bool) bk m x ζm q tπ d g tid l,
      ltype_obownb bk true false false iv lte m (lty_pat lte) (lty_rfn lte x ζm q) tπ d g tid l ⊢
      ltype_obownb bk true false false iv lte' m (lty_pat lte') (lty_rfn lte' x ζm q) tπ d g tid l) ∧
    lty_xexcl lte' = lty_xexcl lte.

  (** An element unfolded into the struct of its fields, and back. *)
  Lemma elem_conv_struct_unfold {𝔄l} `{!TCForall Sized 𝔄l} L (tyl: typel 𝔄l) :
    elem_conv (OfTy (struct_ty L tyl)) (StructLty L (hmap (λ _ ty, OfTy ty) tyl)).
  Proof.
    split_and!.
    - by rewrite /= lty_fold_ofty_fields.
    - done.
    - apply pat_blk_lfts_ofty_fields.
    - intros _. apply lty_colok_struct_ofty.
    - intros e mm. rewrite lty_ncol_struct_ofty. lia.
    - intros s. apply lty_wfg_unfold_struct; [by apply TCForall_Forall|apply lty_ileafb_hmap_ofty].
    - intros x _. apply ltys_vin_ofty.
    - intros x ζm q. rewrite lty_rfn_struct_ofty. apply rfn_conv_in_fields.
    - iIntros (iv bk m x ζm q tπ d g tid l) "H". rewrite lty_rfn_struct_ofty.
      iDestruct "H" as (bπ Ht' x' fb ->) "[%Hb B]".
      have -> : tπ = λ _, bt_leaf fb. { fun_ext=> π. by rewrite Ht' Hb. }
      iApply struct_ofty_frz_bown. iFrame.
    - rewrite ?lty_xexcl_struct_ofty; xexcl_solve.
  Qed.

  Lemma elem_conv_struct_fold {𝔄l} L (tyl: typel 𝔄l) :
    elem_conv (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) (OfTy (struct_ty L tyl)).
  Proof.
    split_and!.
    - by rewrite /= lty_fold_ofty_fields.
    - apply pat_blk_lfts_ofty_fields.
    - done.
    - done.
    - intros e mm. simpl. lia.
    - intros s Hw. apply (lty_wfg_fold_ofty _ (StructLty L (hmap (λ _ ty, OfTy ty) tyl))); [by intros []|done|done].
    - done.
    - intros x ζm q. rewrite lty_rfn_struct_ofty. apply rfn_conv_fields_in.
    - iIntros (iv bk m x ζm q tπ d g tid l) "H". rewrite lty_rfn_struct_ofty.
      iDestruct (struct_bown_ofty_frz with "H") as (fb Ht') "[B G]".
      iExists (λ _, fb). iSplit; [done|]. iExists x, fb. by iFrame.
    - rewrite ?lty_xexcl_struct_ofty; xexcl_solve.
  Qed.

  (** An element conversion at a position inside the element reached by struct fields. *)
  Lemma lty_colok_plug_fields {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) b (X X': lty 𝔅) :
    pctx_fields Ke → (lty_colok b X = true → lty_colok b X' = true) →
    lty_colok b (pctx_plug Ke X) = true → lty_colok b (pctx_plug Ke X') = true.
  Proof.
    intros HK HX. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK; try done; try by apply HX.
    apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_colok].
    rewrite !hcmap_app /= !forallb_app /= !andb_true_iff.
    intros (? & ? & ? & ?). split_and!; [done|done|by eapply IH|done].
  Qed.

  Lemma lty_ncol_plug_fields {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X X': lty 𝔅) :
    pctx_fields Ke → (∀ e mm, lty_ncol X' e mm ≤ lty_ncol X e mm) →
    ∀ e mm, lty_ncol (pctx_plug Ke X') e mm ≤ lty_ncol (pctx_plug Ke X) e mm.
  Proof.
    intros HK HX. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK; try done; try by apply HX.
    apply andb_True in HK as [_ HK]. intros e mm. cbn [pctx_plug lty_ncol].
    rewrite !hsum_app /=. have Hle : lty_ncol (pctx_plug K X') e mm ≤ lty_ncol (pctx_plug K X) e mm by eapply IH. lia.
  Qed.

  Lemma obown_plug_fields {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      tπ d g tid l :
    pctx_fields Ke →
    (∀ (iv: bool) bk m tπ d g tid l,
      ltype_obownb bk true false false iv X m p r tπ d g tid l ⊢
      ltype_obownb bk true false false iv X' m p' r' tπ d g tid l) →
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l ⊢
    ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p') (pctx_rfn Ke x ζm q r')
      tπ d g tid l.
  Proof.
    intros HK HX. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in bk, iv, m, X, X', p, p', r, r', HX, x, q, tπ, d, l, HK |- *; simpl in HK; try done; try by apply HX.
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "(%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
    iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|].
    iSplitL "B"; [iExact "B"|]. iSplitL "K"; [iApply (IH with "K"); done|]. iSplitL "A"; [iExact "A"|]. iExact "P".
  Qed.

  Lemma elem_conv_plug {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X X': lty 𝔅) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke X)) = [] →
    elem_conv X X' → elem_conv (pctx_plug Ke X) (pctx_plug Ke X').
  Proof.
    intros HK Hp (Hf & HpX & HpX' & Hc & Hn & Hw & Hv & Hr & Ho & Hxe). split_and!.
    - by apply lty_fold_plug_eq'.
    - done.
    - rewrite lty_pat_plug. rewrite lty_pat_plug in Hp.
      destruct (pat_blk_lfts (pctx_pat Ke (lty_pat X'))) as [|α ?] eqn:E; [done|].
      have Hα : α ∈ pat_blk_lfts (pctx_pat Ke (lty_pat X')) by rewrite E; left.
      destruct (pat_blk_lfts_plug Ke (lty_pat X) (lty_pat X') α Hα) as [H|H];
        [rewrite HpX' in H|rewrite Hp in H]; by apply not_elem_of_nil in H.
    - by apply lty_colok_plug_fields.
    - by apply lty_ncol_plug_fields.
    - intros s H. apply (lty_wfg_plug_change Ke s X X'); [done|exact H|]. apply Hw, lty_wfg_plug, H.
    - intros y. apply lty_vin_plug_change; [done|apply Hv].
    - intros y ζm q. rewrite !lty_rfn_plug. by apply rfn_conv_pctx_fields.
    - iIntros (iv bk m y ζm q tπ d g tid l). rewrite !lty_rfn_plug !lty_pat_plug.
      apply obown_plug_fields; [done|]. intros. apply Ho.
    - by rewrite !lty_xexcl_plug Hxe.
  Qed.

  Lemma elem_conv_xexcl {𝔄} (lte lte': lty 𝔄) :
    elem_conv lte lte' → lty_xexcl (SliceLty lte') = lty_xexcl (SliceLty lte).
  Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & H). by apply lty_xexcl_slice_eq. Qed.

  Lemma elem_conv_vxeq {𝔄} (lte lte': lty 𝔄) :
    elem_conv lte lte' → lty_vxeq (SliceLty lte) (SliceLty lte').
  Proof.
    intros Hc. have Hx := elem_conv_xexcl lte lte' Hc. destruct Hc as (_ & Hp & Hp' & Hc & _).
    by apply lty_vxeq_slice_elem.
  Qed.

  Lemma elem_conv_hole_xok {𝔄 𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) (lte lte': lty 𝔄) R :
    elem_conv lte lte' → hole_xok K (SliceLty lte) (SliceLty lte') R.
  Proof. intros (_ & Hp & Hp' & Hc & _). by apply hole_xok_slice_elem. Qed.

  (** ** The slice place of converted elements *)

  Lemma rfn_conv_slice_elem {𝔄} (lte lte': lty 𝔄) xs ζm q :
    elem_conv lte lte' → rfn_conv (lty_rfn (SliceLty lte) xs ζm q) (lty_rfn (SliceLty lte') xs ζm q).
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & _ & Hc & _). rewrite !lty_rfn_slice_irrel //.
    apply (rfn_conv_slice_fmap (λ x, lty_rfn lte x ζm []) (λ x, lty_rfn lte' x ζm [])). intros x. apply Hc.
  Qed.

  Lemma lty_wfg_slice_elem_conv s {𝔄} (lte lte': lty 𝔄) :
    elem_conv lte lte' → lty_wfg s (SliceLty lte) → lty_wfg s (SliceLty lte').
  Proof.
    intros (_ & _ & _ & Hc & _ & Hw & _) (Hp & Hr & Hu & Hs & Hwe & Hco).
    split_and!; [done|done| |done|by apply Hw|by apply Hc].
    rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
  Qed.

  Lemma slice_elem_conv_obown {iv: bool} {o bk 𝔄} (lte lte': lty 𝔄) m ys ζm q tπ d g tid l :
    elem_conv lte lte' →
    ltype_obownb bk o false false iv (SliceLty lte) m (lty_pat (SliceLty lte))
      (lty_rfn (SliceLty lte) ys ζm q) tπ d g tid l ⊢
    ltype_obownb bk o false false iv (SliceLty lte') m (lty_pat (SliceLty lte'))
      (lty_rfn (SliceLty lte') ys ζm q) tπ d g tid l.
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & _ & _ & Ho & _).
    rewrite !ltype_obown_slice_elem //. iDestruct 1 as (tπs Ht) "B". iExists tπs. iSplit; [done|].
    iApply (big_sepL2_mono with "B"). iIntros (j x tπ' _ _) "H". by iApply Ho.
  Qed.

  Lemma slice_elem_conv_bconv v m {𝔄} (lte lte': lty 𝔄) :
    elem_conv lte lte' → hole_bconv v m (SliceLty lte) (SliceLty lte') (=).
  Proof.
    intros Hc. apply hole_bconv_nonleaf; [done|done|].
    iIntros (bk iv ys ζm q tπ d g tid l _) "_ H !>". iExists ys, tπ. iSplit; [done|]. iSplit.
    { iPureIntro. apply hole_keep_bytes; [done| |apply hole_rpin_same].
      intros n π. destruct (rfn_conv_slice_elem lte lte' ys ζm q Hc) as (_ & _ & _ & Hm). apply Hm. }
    by iApply slice_elem_conv_obown.
  Qed.

  (** ** The rules for any element conversion *)

  Lemma tctx_oplace_slice_elem_conv {𝔅 𝔄} E L p n (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K}
      (lte lte': lty 𝔅) :
    elem_conv lte lte' → pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty lte)] +[p ◁ₗown{n} pctx_plug K (SliceLty lte')]
      (λ post '-[x], post -[x]).
  Proof.
    intros Hc Hh. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _).
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [by intros|apply lty_wf_to_all=> s; by apply lty_wfg_slice_elem_conv|by rewrite /= Hf|done|
       intros e mm; cbn [lty_num_receipts]; apply Hn|(first [by eapply elem_conv_hole_xok | by eapply elem_conv_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_conv_xexcl])|].
    by apply slice_elem_conv_bconv.
  Qed.

  Lemma ghost_vplace_slice_elem_conv {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_conv lte lte' → pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty lte)) +[] (pctx_plug K (SliceLty lte')) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hc Hh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & Hp' & _ & Hn & _).
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfn E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by rewrite /= Hf.
    - intros e mm. cbn [lty_num_receipts]. apply Hn.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp'.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_elem_conv.
    - intros. by apply rfn_conv_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats_rfn K PHole _ _ (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= Hf|apply pat_blk_slice_elem, Hp'|(first [by eapply elem_conv_hole_xok | by eapply elem_conv_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_conv_xexcl])| |].
      + intros. by apply rfn_conv_slice_elem.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l _) "H !>". iSplit; [done|].
        by iApply slice_elem_conv_obown.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_elem_conv_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx (sliceₛ 𝔅) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_conv lte lte' → pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty lte)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lte')]) (λ post '-[x], post -[x]).
  Proof.
    intros Hc Hh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _ & Hv & _).
    apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_elem_conv.
    - intros _. split_and!.
      + exact Alv.
      + by rewrite /= Hf.
      + intros e mm. cbn [lty_num_receipts]. apply Hn.
      + apply lty_wf_to_all=> s. by apply lty_wfg_slice_elem_conv.
      + intros y Hy _. eapply Forall_impl; [exact Hy|]. exact Hv.
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.

  Lemma ghost_vplace_asslice_elem_conv {𝔅 𝔄} E L p n `{!ArrayLen n} (ty: type 𝔅)
      (K: pctx (arrayₛ n 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_conv lte lte' → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (AsSliceLty n ty (SliceLty lte))) +[]
      (pctx_plug K (AsSliceLty n ty (SliceLty lte'))) +[] 2 (λ post '-[x], post -[x]).
  Proof.
    intros Hc Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & Hp' & _ & Hn & _).
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfn E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - intros e mm. cbn [lty_num_receipts]. apply Hn.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty PHole)); [done|]. apply pat_blk_slice_elem, Hp'.
    - by apply pctx_hnsl_nslice.
    - intros _ _. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty PHole));
        [by rewrite /= Hf|]. intros s'. by apply lty_wfg_slice_elem_conv.
    - intros. apply rfn_conv_asslice; [done|done|]. by apply rfn_conv_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice_rfn n K _ PHole _ _ (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= Hf|apply pat_blk_slice_elem, Hp'|(first [by eapply elem_conv_hole_xok | by eapply elem_conv_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_conv_xexcl])| |].
      + intros. apply rfn_conv_asslice; [done|done|]. by apply rfn_conv_slice_elem.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l _) "H !>". iSplit; [done|].
        by iApply slice_elem_conv_obown.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_elem_conv_instr {𝔅 𝔄} E L I p n `{!ArrayLen n} (ty: type 𝔅)
      (K: pctx (arrayₛ n 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_conv lte lte' → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty lte))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty lte'))]) (λ post '-[x], post -[x]).
  Proof.
    intros Hc Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _ & Hv & _).
    apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_elem_conv.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + intros e mm. cbn [lty_num_receipts]. apply Hn.
      + apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty PHole));
          [by rewrite /= Hf|]. intros s'. by apply lty_wfg_slice_elem_conv.
      + intros y Hy _. apply (lty_vin_plug (PAsSlice n ty PHole)) in Hy as (Hk & Hy & Hfe).
        apply (lty_vin_plug (PAsSlice n ty PHole)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty PHole)); [exact Hfe|by rewrite /= Hf]].
        eapply Forall_impl; [exact Hy|]. exact Hv.
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.

  (** ** Struct unfold and fold of the elements, at a position inside the element

      The position [Ke] inside the element is reached by struct fields ([pctx_fields Ke]); the
      element has no blocked leaves. At [Ke = PHole]: the elements themselves. *)

  Lemma elem_conv_struct_unfold_at {𝔄l 𝔅} `{!TCForall Sized 𝔄l} Lay (Ke: pctx (structₛ Lay 𝔄l) 𝔅)
      (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (struct_ty Lay tyl)))) = [] →
    elem_conv (pctx_plug Ke (OfTy (struct_ty Lay tyl)))
      (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))).
  Proof. intros HK Hp. apply elem_conv_plug; [done|done|apply elem_conv_struct_unfold]. Qed.

  Lemma elem_conv_struct_fold_at {𝔄l 𝔅} Lay (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))) = [] →
    elem_conv (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))
      (pctx_plug Ke (OfTy (struct_ty Lay tyl))).
  Proof. intros HK Hp. apply elem_conv_plug; [done|done|apply elem_conv_struct_fold]. Qed.

  (** At a slice-typed hole of an owned place that is not a part of a slice place. *)
  Lemma tctx_unfold_oplace_slice_struct_at {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} E L p n Lay
      (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (struct_ty Lay tyl)))) = [] →
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl))))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))]
      (λ post '-[x], post -[x]).
  Proof. intros HK Hp Hh. apply (tctx_oplace_slice_elem_conv _ _ _ _ K); [by apply elem_conv_struct_unfold_at|done]. Qed.

  Lemma tctx_fold_oplace_slice_struct_at {𝔄l 𝔅 𝔄} E L p n Lay
      (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))) = [] →
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl))))]
      (λ post '-[x], post -[x]).
  Proof. intros HK Hp Hh. apply (tctx_oplace_slice_elem_conv _ _ _ _ K); [by apply elem_conv_struct_fold_at|done]. Qed.

  Lemma tctx_unfold_oplace_slice_struct {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L p n Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
      (λ post '-[x], post -[x]).
  Proof. apply (tctx_unfold_oplace_slice_struct_at _ _ _ _ _ PHole); done. Qed.

  Lemma tctx_fold_oplace_slice_struct {𝔄l 𝔄} E L p n Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))]
      (λ post '-[x], post -[x]).
  Proof. apply (tctx_fold_oplace_slice_struct_at _ _ _ _ _ PHole); first [done|apply pat_blk_lfts_ofty_fields]. Qed.

  (** At a slice-typed hole of any context that is not a part of a slice place. *)
  Lemma type_vplace_slice_unfold_struct_at_instr {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I p Lay
      (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (struct_ty Lay tyl)))) = [] →
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))])
      (λ post '-[x], post -[x]).
  Proof. intros HK Hp. apply (type_vplace_slice_elem_conv_instr _ _ _ _ K). by apply elem_conv_struct_unfold_at. Qed.

  Lemma type_vplace_slice_fold_struct_at_instr {𝔄l 𝔅 𝔄} `{!Sized 𝔅} E L I p Lay
      (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))) = [] →
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I
      +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl))))])
      (λ post '-[x], post -[x]).
  Proof. intros HK Hp. apply (type_vplace_slice_elem_conv_instr _ _ _ _ K). by apply elem_conv_struct_fold_at. Qed.

  Lemma type_vplace_slice_unfold_struct_instr {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))])
      (λ post '-[x], post -[x]).
  Proof. apply (type_vplace_slice_unfold_struct_at_instr _ _ _ _ _ PHole); done. Qed.

  Lemma type_vplace_slice_fold_struct_instr {𝔄l 𝔄} E L I p Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))])
      (λ post '-[x], post -[x]).
  Proof. apply (type_vplace_slice_fold_struct_at_instr _ _ _ _ _ PHole); first [done|apply pat_blk_lfts_ofty_fields]. Qed.

  (** At the slice place of an array at any hole. *)
  Lemma type_vplace_asslice_unfold_struct_at_instr {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} E L I p n
      `{!ArrayLen n} Lay (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (ty: type 𝔅) (K: pctx (arrayₛ n 𝔅) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (struct_ty Lay tyl)))) = [] →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I
      +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl)))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n ty
        (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))))])
      (λ post '-[x], post -[x]).
  Proof. intros HK Hp. apply (type_vplace_asslice_elem_conv_instr _ _ _ _ _ ty K). by apply elem_conv_struct_unfold_at. Qed.

  Lemma type_vplace_asslice_fold_struct_at_instr {𝔄l 𝔅 𝔄} E L I p n `{!ArrayLen n} Lay
      (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (ty: type 𝔅) (K: pctx (arrayₛ n 𝔅) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))) = [] →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I
      +[p ◁ₗ pctx_plug K (AsSliceLty n ty
        (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl)))))])
      (λ post '-[x], post -[x]).
  Proof. intros HK Hp. apply (type_vplace_asslice_elem_conv_instr _ _ _ _ _ ty K). by apply elem_conv_struct_fold_at. Qed.

  Lemma type_vplace_asslice_unfold_struct_instr {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p n `{!ArrayLen n} Lay
      (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I
      +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl)
        (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))])
      (λ post '-[x], post -[x]).
  Proof. apply (type_vplace_asslice_unfold_struct_at_instr _ _ _ _ _ _ PHole); done. Qed.

  Lemma type_vplace_asslice_fold_struct_instr {𝔄l 𝔄} E L I p n `{!ArrayLen n} Lay
      (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I
      +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl)
        (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))])
      (λ post '-[x], post -[x]).
  Proof. apply (type_vplace_asslice_fold_struct_at_instr _ _ _ _ _ _ PHole); first [done|apply pat_blk_lfts_ofty_fields]. Qed.
End slice_elem_place.
