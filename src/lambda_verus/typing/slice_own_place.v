(** * Boxes of slices as places

  A box of a slice [p ◁ᵥ own_ty n (slice_ty ty)] is a place rooted at an owned location whose
  pointee is the slice place of its elements, [p ◁ₗown{n} SliceLty (OfTy ty)]
  ([tctx_own_slice_to_oplace], [tctx_oplace_slice_to_own]). The root owned pointer of a place
  may be fat ([vroot_own], [oplace_own]): its facts and its block are those of [own_ty n] at
  the value of the pointee ([oroot_ok], [oroot_fr]: the range of the elements, the length in
  range, the alignment, and the block of the size of the slice).

  The slice place at the root is split and joined by the rules at a slice-typed hole
  ([type_vplace_slice_split_path_instr] and the following rules of [place_proj_cases.v], rules
  2–5 of [design_docs/layout-meta-and-slices.md], §8.5, here at [K = POwn n PHole] with a
  context [Ks] of parts of split slices). The generic place rules then reach an element at a runtime
  index [i] at the hole of [POwn n (PConcatR _ (PConcatL (PElem _ PHole) _ _) _)], whose
  address ([pctx_vexpr]) is [UnOp ThinPtrOp p +ₗ i * #sz] ([slice_elem p i sz]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace place_own place_slice slice.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout bytes_exact value_ctx int freeable_util pctx_tree bmask_plug.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The context of the element at the runtime index [vi] of the slice place at the root of a box. *)
Notation oslice_elem_ctx n ty w vi := (POwn n (PConcatR (SliceLty (OfTy ty))
  (PConcatL (PElem w PHole) (SliceLty (OfTy ty)) (ConstLength 1)) (VariableLength (of_val vi)))).

Section slice_own_place.
  Context `{!typeG Σ}.

  (** * Values and places *)

  Lemma slice_ty_vsize_vbsize {𝔄} `{!Sized 𝔄} (ty: type 𝔄) xs :
    ty_vsize (slice_ty ty) xs = syn_vbsize (𝔄:=sliceₛ 𝔄) xs.
  Proof. by rewrite slice_ty_vsize ty_bsize_eq. Qed.

  (** The facts of the root of a box of a slice are those of [own_ty]. *)
  Lemma oroot_ok_slice {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l (xs: ~~(sliceₛ 𝔄)) :
    oroot_ok l xs ↔ ty_vvalid (slice_ty ty) l xs ∧ thin_ptr_aligned l (syn_align 𝔄).
  Proof.
    rewrite (oroot_ok_vvalid (slice_ty ty)); [|apply slice_ty_vsize_vbsize].
    rewrite ty_vmty_align; [|by apply syn_kind_nodyn].
    rewrite ty_align_eq syn_align_slice. split.
    - intros [? [Hs|(_ & ?)]]; [by apply syn_sized_slice in Hs|done].
    - intros [??]. split; [done|]. by right.
  Qed.

  Lemma oroot_fr_slice {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) (xs: ~~(sliceₛ 𝔄)) l :
    oroot_fr n xs l ⊣⊢
      freeable_sz (own_blk n (slice_ty ty) xs) (ty_vsize (slice_ty ty) xs) (own_al (slice_ty ty) xs) l.
  Proof.
    rewrite (oroot_fr_own_blk n (slice_ty ty)); [|apply slice_ty_vsize_vbsize].
    by rewrite /pm_vtable_own /= bi.later_emp bi.sep_emp.
  Qed.

  (** * Conversions at a fat hole and at the node of a box

      ([design_docs/nested-box-slice-places.md], §3.4.) A conversion of a hole at a
      fat position in [Owned] mode ([fhole_conv]) gets the facts of the hole ([fhole_ok]): its
      metadata is valid and, at the whole pointee of a box ([al]), an unsized pointee is
      aligned. The node of a box has these facts ([oroot_ok] in [own_node]), so a conversion
      of a hole on a tail path [K2] of its pointee is a conversion of the node
      ([ownptr_fat_conv]). The owned rules (here and in [place_fat.v]) and the value-rooted
      conversion of the node ([vplace_conv_own_fat], [place_fat.v]) use the same instances. *)

  Definition fhole_ok {𝔅} (al: bool) (y: ~~𝔅) (l: thin_ptr) : Prop :=
    pm_valid (syn_pmeta y) ∧ (al = true → syn_sized 𝔅 = false → thin_ptr_aligned l (syn_align 𝔅)).

  (** A conversion of a hole at a fat position in [Owned] mode, at its byte tree and at the same
      value, that keeps the recorded bytes and masks ([hole_keep]); the new refinement depends on what
      the old one depends on. *)
  Definition fhole_conv {𝔅} (al: bool) (lt lt': lty 𝔅) : Prop :=
    (∀ y ζm q ζl, prfn_rsv (lty_rfn lt y ζm q) ζl → prfn_rsv (lty_rfn lt' y ζm q) ζl) ∧
    ∀ iv m y ζm q tπ d g tid l, fhole_ok al y l →
      ltype_obown false false true iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ⊢
      ∃ tπ', ⌜hole_keep (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q) tπ tπ'⌝ ∗
        ltype_obown false false true iv lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ' d g tid l.

  (** A conversion without the alignment of the hole is one with it. *)
  Lemma fhole_conv_mono {𝔅} al (lt lt': lty 𝔅) : fhole_conv false lt lt' → fhole_conv al lt lt'.
  Proof.
    intros [Hr Hc]. split; [done|]. intros iv m y ζm q tπ d g tid l [Hv _].
    apply Hc. split; [done|]. intros ?. discriminate.
  Qed.

  Lemma pctx_fat_in_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_fat K b = true → pctx_in_region K.
  Proof.
    induction K; simpl; try done; intros H; apply IHK; try done.
    by apply andb_prop in H as [_ ?].
  Qed.


  Lemma ltype_bown_grfn_pmeta {iv: bool} {ob 𝔄} (lt: lty 𝔄) c v m p x ζm q tπ d g tid l :
    ltype_obown ob c v iv lt m p (lty_rfn lt x ζm q) tπ d g tid l -∗
    ⌜prfn_pmeta (lty_rfn lt x ζm q) = syn_pmeta x⌝.
  Proof. iIntros "H". iApply ltype_own_grfn_pmeta. by iApply ltype_bown_own. Qed.


  (** A tail path below no unique borrow is well-formed. *)
  Lemma pctx_fat_swf {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_fat K true = true → PctxSwf K.
  Proof.
    rewrite /PctxSwf. induction K; simpl; try done.
    destruct u, la; simpl; rewrite ?andb_false_r; try done. intros H. by destruct (IHK H).
  Qed.

  Lemma pctx_holeb_thin_ptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_holeb K = true → pctx_thin_ptr K n x l = l ∧ syn_align 𝔅 = syn_align 𝔄.
  Proof. by destruct K. Qed.

  (** The facts of the node of a box give the facts of a hole on a tail path of its pointee. *)
  Lemma oroot_okm_fhole_ok {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_fat K true = true → oroot_okm 𝔄 l (syn_pmeta x) →
    fhole_ok (pctx_holeb K) (pctx_get K x) (pctx_thin_ptr K n x l).
  Proof.
    intros Hf Hok. rewrite -oroot_ok_m in Hok. split.
    - rewrite (pctx_fat_pmeta K true) //. by eapply oroot_ok_pm_valid.
    - intros Hb Hs. destruct (pctx_holeb_thin_ptr K n x l Hb) as [-> ->].
      destruct (pctx_fat_true K true Hf) as [_ Hs']. rewrite Hs' in Hs.
      destruct Hok as [_ [Hs''|(_ & _ & ? & _)]]; [by rewrite Hs in Hs''|by eapply lm_vmty_aligned].
  Qed.

  (** The node lemma: a conversion of a hole on a tail path [K2] of the pointee of a box is a
      conversion of the box at its byte tree, with the same bytes (those of the pointer). The
      pointee is opened and closed through the frame of [POwn n K2] ([pctx_gclose_frame]),
      which keeps the pin of the pointee. *)
  Lemma ownptr_fat_conv {iv: bool} {𝔄 ℭ} bk m n (K2: pctx 𝔄 ℭ) `{!PctxOwnedPath K2} (lt lt': lty 𝔄) l' bs x ζm q
      tπ d g tid l :
    pctx_fat K2 true = true → fhole_conv (pctx_holeb K2) lt lt' →
    ltype_obownb bk false false false iv (OwnPtrLty n (pctx_plug K2 lt)) m (lty_pat (OwnPtrLty n (pctx_plug K2 lt)))
      (lty_rfn (OwnPtrLty n (pctx_plug K2 lt)) ((l', bs), x) ζm q) tπ d g tid l ⊢
    ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)⌝ ∗
      ltype_obownb bk false false false iv (OwnPtrLty n (pctx_plug K2 lt')) m
        (lty_pat (OwnPtrLty n (pctx_plug K2 lt')))
        (lty_rfn (OwnPtrLty n (pctx_plug K2 lt')) ((l', bs), x) ζm q) tπ' d g tid l.
  Proof.
    intros Hf [_ Hc]. have HS : PctxSwf K2 by apply pctx_fat_swf.
    have Hreg : pctx_in_region K2 by apply (pctx_fat_in_region K2 true).
    have HKn : PctxNoRef K2 by apply pctx_in_region_noref.
    have Hsw : pctx_swf K2 by apply pctx_swf_c.
    have Htm : pctx_tpmok K2 by apply pctx_tpmok_c.
    have HW : PctxSwf (POwn n K2) by split.
    have HKn' : PctxNoRef (POwn n K2) by done.
    change (OwnPtrLty n (pctx_plug K2 ?X)) with (pctx_plug (POwn n K2) X).
    rewrite !lty_pat_plug !lty_rfn_plug. cbn [pctx_get].
    iIntros "Own". cbn [pctx_get fst snd].
    set r := lty_rfn lt (pctx_get K2 x) ζm (pctx_path (POwn n K2) q).
    cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /own_bnodeb.
    iDestruct "Own" as "(%tπ' & Pt & %Hok & #Vp & %Hd & Fr0 & %Hpin & %Hpin2 & Kid)".
    iDestruct (bi.persistent_entails_r _ ⌜prfn_pmeta r = syn_pmeta (pctx_get K2 x)⌝%I with "Kid")
      as "[Kid %Hpm]"; [iIntros "K"; iApply (ltype_own_gplug_pmeta K2); iApply (ltype_bown_own with "K")|].
    have Hpmr : prfn_pmeta (pctx_rfn K2 x ζm (false :: q) r) = pctx_rpmeta K2 x (prfn_pmeta r)
      by apply pctx_rfn_rpmeta.
    have Hpmy : prfn_pmeta (pctx_rfn K2 x ζm (false :: q) r) = syn_pmeta x
      by apply pctx_rfn_pmeta_get.
    have Hly : ptr_valid_range l' (syn_vbsize x).
    { destruct Hok as [Hv _]. by rewrite pctx_rfn_vbsize in Hv. }
    iDestruct (ltype_bown_len with "Kid") as %Hlk; [by rewrite pctx_rfn_vbsize|].
    rewrite pctx_rfn_vbsize // in Hlk.
    have Hbs : length bs = syn_vbsize x.
    { by rewrite -(Hlk inhabitant) Hpin prfn_breg_length. }
    iDestruct (ltype_obown_gplug_open with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [solve_lshape|done|done|].
    iDestruct (pctx_obgownb_hfat with "Fr") as %Hbkh. rewrite (pctx_fat_hfat K2 true Hf) in Hbkh.
    have ? : bkh = [] by destruct (Hbkh I) as [?|[? _]]. subst bkh.
    iDestruct (pctx_obgownb_in with "Fr") as %Hin.
    iDestruct (pctx_obgownb_umsep with "Fr") as %Hms.
    have Hmp : pctx_mplug K2 x ζm (false :: q) r (prfn_pmeta r) (length bs) tπh.
    { intros Hreg' π r'' Hr''. destruct (pctx_hfits_valid K2 x ζm (false :: q) l' Hreg' Hin Hsw Htm Hly)
        as (Hf' & Hb & Hs).
      rewrite -Hpm in Hf' Hs. rewrite (prfn_bmask_plug K2 x ζm (false :: q) r r'') //.
      by rewrite Hlh Hbs Hs. }
    have Hokm := proj1 (oroot_ok_m _ _) Hok.
    change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r) in Hokm. rewrite Hpmr in Hokm.
    iEval (rewrite oroot_fr_m; change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r); rewrite Hpmr) in "Fr0".
    rewrite (pctx_fat_hfat K2 true Hf).
    iDestruct (Hc with "H") as (tπh') "[%Hcd H]".
    { apply oroot_okm_fhole_ok; [done|]. by rewrite -Hpmr Hpmy in Hokm. }
    iDestruct (ltype_bown_grfn_pmeta with "H") as %Hpm'.
    iAssert (pctx_obgownb bk false false iv (POwn n K2) (lty_size lt) (prfn_pmeta r) m (l', bs, x) ζm q r tπh
      (lty_excl lt) [] tπ d g tid l)
      with "[Pt Fr0 Fr]" as "Fr".
    { cbn [pctx_obgownb fst snd]. iExists tπ'. rewrite -Hpmr.
      iAssert (vptr_okm ℭ l' (prfn_pmeta (pctx_rfn K2 x ζm (false :: q) r))) as "#Vp'"; [iExact "Vp"|].
      iFrame "Pt Fr0 Fr Vp'". iPureIntro. split_and!; [by rewrite Hpmr|done|done|done|done]. }
    iDestruct (pctx_gclose_frame (POwn n K2) bk false false lt lt' m (lty_pat lt') r
      (lty_rfn lt' (pctx_get K2 x) ζm (pctx_path (POwn n K2) q)) (l', bs, x) ζm q
      tπh tπh' (lty_excl lt) [] tπ d g (pctx_depth K2 (pred d)) g d g tid l None with "Fr [H]") as (tπ'') "[%Hb Own]";
      [solve_lshape|by rewrite Hpm' Hpm|first [done|by rewrite -Hpm]|done|exact (hole_keep_cond _ _ _ _ Hcd)|
       exact (hole_keep_ucond _ _ _ _ _ Hcd)| |done|done|done|done| |].
    { intros Hx. exfalso. have := pctx_xseen_hfat_gen K2 true Hx. by rewrite (pctx_fat_hfat K2 true Hf). }
    { cbn [pctx_hfat pctx_mode pctx_depth pctx_thin_ptr fst snd]. rewrite ?(pctx_fat_hfat K2 true Hf). iExact "H". }
    iExists tπ''. iSplit; [iPureIntro; by apply (pctx_rbytes_noreg (POwn n K2) (l', bs, x) tπh' tπ tπ'' eq_refl)|].
    iEval (cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb pctx_xset fst snd]) in "Own".
    iExact "Own".
  Qed.


  (** The tree of a box node, and that of a slice place of leaves, have no marks. *)
  Lemma ownptr_bown_nomarks {iv: bool} {o bk} v n {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    ltype_obownb bk o false v iv (OwnPtrLty n lt) m p r tπ d g tid l ⊢
    ⌜∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None⌝.
  Proof.
    cbn [ltype_obownb]. rewrite /own_bnodeb. destruct r as [|[[l' bs] r']]; [by iIntros "[]"|].
    iIntros "(%tπ' & (%bs0 & %Ht & _) & _)". iPureIntro. intros π. by rewrite Ht bt_marks_leaf.
  Qed.

  Lemma bt_concat_nomarks ts :
    Forall (λ t, bt_marks t = replicate (length (bt_bytes t)) None) ts →
    bt_marks (bt_concat ts) = replicate (length (bt_bytes (bt_concat ts))) None.
  Proof.
    rewrite bt_marks_concat /=. induction 1 as [|t ts Ht _ IH]; [done|].
    by rewrite /= Ht IH length_app replicate_add.
  Qed.

  Lemma slice_bown_nomarks {iv: bool} {o} v {𝔄} (ty: type 𝔄) m p r tπ d g tid l :
    ltype_obown o false v iv (SliceLty (OfTy ty)) m p r tπ d g tid l ⊢
    ⌜∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None⌝.
  Proof.
    cbn [ltype_obownb]. rewrite /slice_bnode. destruct r as [|es]; [by iIntros "[]"|].
    iIntros "(%tπs & %Htπ & H)". rewrite /elems_bnode.
    iAssert ([∗ list] j ↦ e; tπ' ∈ es; tπs, ⌜∀ π, ∃ fb, tπ' π = bt_leaf fb⌝)%I with "[H]" as "H".
    { iApply (big_sepL2_mono with "H"). iIntros (j e tπ' _ _) "(%bπ & %Ht & _)".
      iPureIntro. intros π. by exists (bπ π). }
    iDestruct (big_sepL2_length with "H") as %Hlen.
    iDestruct (big_sepL2_pure_1 with "H") as %Hall. iPureIntro. intros π.
    rewrite Htπ /elems_tree. apply bt_concat_nomarks. apply Forall_lookup=> j t Hj.
    apply list_lookup_fmap_inv in Hj as (tπ' & -> & Hj).
    destruct (lookup_lt_is_Some_2 es j) as [e He].
    { rewrite Hlen. by eapply lookup_lt_Some. }
    destruct (Hall j e tπ' He Hj π) as [fb ->]. by rewrite bt_marks_leaf.
  Qed.

  (** The box node keeps the bytes of its pointer and has no prophetic positions. *)
  Lemma ownptr_fat_hole_cond {𝔄 ℭ} n (K2: pctx 𝔄 ℭ) (lt lt': lty 𝔄) l' bs x ζm q tπ tπ' :
    (∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)) →
    (∀ π, bt_marks (tπ' π) = replicate (length (bt_bytes (tπ' π))) None) →
    hole_keep (lty_rfn (OwnPtrLty n (pctx_plug K2 lt)) ((l', bs), x) ζm q)
      (lty_rfn (OwnPtrLty n (pctx_plug K2 lt')) ((l', bs), x) ζm q) tπ tπ'.
  Proof. intros Hb Hm. apply hole_keep_bytes; [done|done|by apply hole_rpin_nomarks]. Qed.

  (** The node of a box, as a conversion at a (sized) hole. *)
  Lemma fhole_conv_own_fat {𝔄 ℭ} al n (K2: pctx 𝔄 ℭ) `{!PctxOwnedPath K2} (lt lt': lty 𝔄) :
    pctx_fat K2 true = true → fhole_conv (pctx_holeb K2) lt lt' →
    fhole_conv al (OwnPtrLty n (pctx_plug K2 lt)) (OwnPtrLty n (pctx_plug K2 lt')).
  Proof.
    intros Hf Hc. have HS : PctxSwf K2 by apply pctx_fat_swf. split.
    - intros [[l' bs] x] ζm q ζl. simpl. rewrite !lty_rfn_plug.
      apply pctx_rfn_rsv_mono; [by destruct HS|eapply rshape_ok_fit, lty_rfn_lshape|done|].
      apply (proj1 Hc).
    - iIntros (iv m [[l' bs] x] ζm q tπ d g tid l _) "H".
      rewrite !(ltype_bown_nonleaf false (OwnPtrLty _ _)) //.
      iDestruct (ownptr_fat_conv with "H") as (tπ') "[%Hb H]"; [done|done|].
      iDestruct (ownptr_bown_nomarks with "H") as %Hm.
      iExists tπ'. iFrame "H". iPureIntro. by apply ownptr_fat_hole_cond.
  Qed.

  (** The slice instances: at the whole pointee of a box, the leaf of a slice is the slice place
      of its elements, and back (the alignment of the elements from the node), at the same
      bytes. *)
  Lemma ltype_bown_slice_elems {iv: bool} {o 𝔄} (ty: type 𝔄) m xs ζm q bπ d g tid l :
    ltype_obown o false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty))) (lty_rfn (SliceLty (OfTy ty)) xs ζm q)
      bπ d g tid l ⊣⊢
    ∃ bπs, ⌜∀ π, bπ π = elems_tree bπs π⌝ ∗
      [∗ list] j ↦ x; bπ' ∈ xs; bπs,
        bleaf (leaf_bown false m ty PatLeaf) (inl (PlaceIn x)) bπ' d g tid
          (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof. rewrite lty_rfn_slice_ofty /= /slice_bnode /elems_bnode. by setoid_rewrite big_sepL2_fmap_l. Qed.


  Lemma slice_ofty_bown_gen {iv: bool} {o 𝔄} `{!Sized 𝔄} m (ty: type 𝔄) xs ζm q fbs d g tid l :
    ArrayLen (length xs) →
    ▷^m ty_gho_own (slice_ty ty) xs d g tid ∗ vbytes_frz (slice_ty ty) l xs fbs ⊢
    ltype_obown o false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) xs ζm q) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    intros ?. rewrite ltype_bown_slice_elems vbytes_frz_slice_elems.
    iIntros "[Gho (%fbss & -> & Bs & _)]". rewrite /= big_sepL_laterN.
    iExists ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss). iSplit.
    { iPureIntro. intros π.
      by rewrite /elems_tree -list_fmap_compose (list_fmap_ext _ bt_leaf) // bt_concat_leaves. }
    iDestruct (big_sepL2_sep_sepL_l with "[$Gho $Bs]") as "H".
    rewrite big_sepL2_fmap_r. iApply (big_sepL2_mono with "H").
    iIntros (j x fb _ _) "[G B]". iExists (λ _, fb). iSplit; [done|].
    iExists x, fb. iFrame. by iPureIntro.
  Qed.


  Lemma slice_bown_ofty_gen {iv: bool} {o 𝔄} `{!Sized 𝔄} m (ty: type 𝔄) xs ζm q tπ d g tid l :
    ArrayLen (length xs) → thin_ptr_aligned l (syn_align 𝔄) →
    ltype_obown o false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) xs ζm q) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗
      ▷^m ty_gho_own (slice_ty ty) xs d g tid ∗ vbytes_frz (slice_ty ty) l xs fbs.
  Proof.
    intros ? Hal. rewrite ltype_bown_slice_elems. iIntros "(%bπs & %Htπ & H)".
    iDestruct (big_sepL2_length with "H") as %Hlen.
    iAssert ([∗ list] j ↦ x; bπ' ∈ xs; bπs, ⌜∀ π, bt_bytes (bπ' π) = bt_bytes (bπ' inhabitant)⌝ ∗
      (▷^m ty_gho_own ty x d g tid ∗
        bytes_frz ty (l +ₗ (j * syn_bsize 𝔄)%nat) x (bt_bytes (bπ' inhabitant))))%I
      with "[H]" as "H".
    { iApply (big_sepL2_mono with "H").
      iIntros (j x bπ' _ _) "(%bπl & %Ht & %x' & %fb & -> & %Hb & B & G)".
      rewrite (Ht inhabitant) /= (Hb inhabitant). iFrame. iPureIntro. intros π. by rewrite !Ht !Hb. }
    rewrite big_sepL2_sep. iDestruct "H" as "[P H]".
    iDestruct (big_sepL2_pure_1 with "P") as %Hall.
    iExists (concat ((λ bπ', bt_bytes (bπ' inhabitant)) <$> bπs)). iSplit.
    { iPureIntro. intros π. rewrite Htπ /elems_tree /bt_concat /= -list_fmap_compose. f_equal.
      apply list_fmap_ext=> j bπ' Hj /=.
      destruct (lookup_lt_is_Some_2 xs j) as [x Hx]; [rewrite Hlen; by eapply lookup_lt_Some|].
      by apply (Hall j x bπ'). }
    rewrite vbytes_frz_slice_elems.
    iDestruct (big_sepL2_fmap_r (λ bπ', bt_bytes (bπ' inhabitant)) (λ j x fb, ▷^m ty_gho_own ty x d g tid ∗
      bytes_frz ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb)%I with "H") as "H".
    rewrite big_sepL2_sep_sepL_l. iDestruct "H" as "[Gho B]". rewrite /= big_sepL_laterN. iFrame "Gho".
    iExists _. iSplit; [done|]. iFrame "B". by iApply struct_pad_array.
  Qed.


  Lemma prfn_bmask_slice_in {𝔄} (ty: type 𝔄) xs ζm q n π :
    prfn_bmask (lty_rfn (SliceLty (OfTy ty)) xs ζm q) n π = replicate n None.
  Proof.
    rewrite lty_rfn_slice_ofty. cbn. apply fill_fields_none. apply Forall_lookup=> j e. rewrite list_lookup_imap.
    rewrite list_lookup_fmap.
    intros (r & Hr & ->)%fmap_Some. apply fmap_Some in Hr as (x & _ & ->). simpl. by rewrite prfn_bmask_inl /= length_replicate.
  Qed.


  (** A box of a slice is the place of the slice of its elements. *)
  Lemma tctx_own_slice_to_oplace {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ᵥ own_ty n (slice_ty ty)] +[p ◁ₗown{n} SliceLty (OfTy ty)]
      (λ post '-[a], post -[(a, [])]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[[l bs0] xs] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w D [-> Hw]) "(⧖ & Own)".
    rewrite -ty_val_eq in Hw. apply syn_val_box_gen in Hw as (-> & _ & _).
    destruct D as [|d]; [done|]. iEval (rewrite /=) in "Own".
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & Gho)".
    have ? := slice_ty_vvalid_len _ _ _ Hv.
    iDestruct (vbytes_frz_slice_elems with "Bytes") as (fbss Hc) "(Bs & Pad)".
    iDestruct "Pad" as "[Pad %Hal]".
    iAssert (vbytes_frz (slice_ty ty) l xs bs0) with "[Bs Pad]" as "Bytes".
    { iApply vbytes_frz_slice_elems. iExists fbss. by iFrame. }
    rewrite syn_align_array in Hal.
    iMod cumulative_time_receipt_0 as "⧗".
    iModIntro. iExists -[(((l, bs0), xs), [])]. iFrame "Obs". iSplit; [|done].
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|].
    iExists (S d), d, (S d). iFrame "⧖ ⧗".
    iSplit; [done|]. iSplit; [iPureIntro; by apply (oroot_ok_slice ty)|].
    iSplit; [iExact "Vp"|].
    iSplit; [iPureIntro; lia|]. rewrite (oroot_fr_slice n ty). iFrame "Free".
    iExists (λ _, bt_leaf bs0).
    iSplit; [iPureIntro; intros π; by rewrite /prfn_breg prfn_bmask_slice_in bover_none|].
    iSplit; [iPureIntro; intros π; rewrite bt_marks_leaf; apply bmark_ok_none|].
    iApply (slice_ofty_bown_gen (iv:=false) (o:=false) 1 ty xs [] [] with "[$Gho $Bytes]").
  Qed.

  (** The place of the slice of the elements of a box is the box of the slice. *)
  Lemma tctx_oplace_slice_to_own {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{n} SliceLty (OfTy ty)] +[p ◁ᵥ own_ty n (slice_ty ty)]
      (λ post '-[x], post -[x.1]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[[[l bs0] xs] ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp _ D d g) "(⧖ & _ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    rewrite (oroot_ok_slice ty) in Hvr. destruct Hvr as [Hv Hal].
    have ? := slice_ty_vvalid_len _ _ _ Hv.
    iDestruct "Own" as (tπ Hpin _) "Own".
    rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //.
    iDestruct (slice_bown_ofty_gen with "Own") as (fbs Hb) "[Gho Bytes]"; [done|].
    have -> : fbs = bs0.
    { set π := @inhabitant _ proph_asn_inhabited.
      by rewrite -(Hb π) Hpin /prfn_breg prfn_bmask_slice_in bover_none. }
    iModIntro. iExists -[(((l, bs0), xs) : ~~ (boxₛ (sliceₛ 𝔄)))]. iFrame "Obs". iSplit; [|done].
    iApply (tctx_val_intro tid p (own_ty n (slice_ty ty)) (((l, bs0), xs) : ~~ (boxₛ (sliceₛ 𝔄))) _ D with "⧖ [-]");
      [done|rewrite -ty_val_eq /=; by apply (ptr_val_vvalid (slice_ty ty))|].
    destruct D as [|D]; [lia|]. rewrite /=. iEval (rewrite (oroot_fr_slice n ty)) in "Fr".
    iFrame "Bytes Fr Vp". iSplit; [done|]. iNext.
    iDestruct (ty_gho_own_depth_mono (slice_ty ty) d g D (S D) with "Gho") as "[$ _]"; lia.
  Qed.
  Lemma fhole_conv_slice_unfold {𝔄} `{!Sized 𝔄} al (ty: type 𝔄) :
    fhole_conv al (OfTy (slice_ty ty)) (SliceLty (OfTy ty)).
  Proof.
    split; [intros; rewrite ?lty_rfn_slice_ofty; apply Forall_fmap, Forall_forall=> ?? /=; apply prfn_rsv_in|].
    iIntros (iv m xs ζm q tπ d g tid l [Hpv _]) "H".
    have ? : ArrayLen (length xs) by apply array_len_of_range.
    rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //.
    iDestruct "H" as (bπ Ht x fbs -> _ Hb) "[B Gho]".
    iExists (λ _, bt_leaf fbs). iSplit.
    { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Ht Hb| |apply hole_rpin_leaf].
      intros n' π. by rewrite prfn_bmask_slice_in. }
    iApply slice_ofty_bown_gen. iFrame.
  Qed.


  Lemma fhole_conv_slice_fold {𝔄} `{!Sized 𝔄} (ty: type 𝔄) :
    fhole_conv true (SliceLty (OfTy ty)) (OfTy (slice_ty ty)).
  Proof.
    split; [intros; apply prfn_rsv_in|].
    iIntros (iv m xs ζm q tπ d g tid l [Hpv Hal]) "H".
    have ? : ArrayLen (length xs) by apply array_len_of_range.
    have Hal' : thin_ptr_aligned l (syn_align 𝔄).
    { rewrite -syn_align_slice. apply Hal; [done|].
      destruct (syn_sized (sliceₛ 𝔄)) eqn:E; [|done]. exfalso. apply (syn_sized_slice 𝔄). by rewrite E. }
    rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //.
    iDestruct (slice_bown_ofty_gen with "H") as (fbs Hb) "[Gho B]"; [done|].
    iExists (λ _, bt_leaf fbs). iSplit.
    { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Hb| |apply hole_rpin_leaf].
      intros n' π. by rewrite prfn_bmask_slice_in. }
    iExists (λ _, fbs). iSplit; [done|]. iExists xs, fbs. iFrame. iSplit; [done|]. iSplit; [done|]. by iPureIntro.
  Qed.


  (** * Boxes of slices inside places

      The node of an owned pointer in memory is fat ([own_node]): a box of a slice inside a
      place (a field, an element, the pointee of a box) is the slice place of its elements, and
      back, at any depth (the root facts of the node give the alignment and the length of the
      slice). *)
  Lemma ownptr_slice_unfold_bconv {𝔄} `{!Sized 𝔄} v m n (ty: type 𝔄) :
    hole_bconv v m (OwnPtrLty n (OfTy (slice_ty ty))) (OwnPtrLty n (SliceLty (OfTy ty))) (=).
  Proof.
    iIntros (bk iv [[l' bs] xs] ζm q tπ d g tid l Hv) "_ H !>". iExists ((l', bs), xs).
    rewrite !ltype_obownb_unfat //.
    iDestruct (ownptr_fat_conv bk m n PHole (OfTy (slice_ty ty)) (SliceLty (OfTy ty)) with "H") as (tπ') "[%Hb H]";
      [done|apply fhole_conv_slice_unfold|].
    iDestruct (ownptr_bown_nomarks with "H") as %Hm.
    iExists tπ'. iFrame "H". iPureIntro. split; [done|]. by apply (ownptr_fat_hole_cond n PHole).
  Qed.

  Lemma ownptr_slice_fold_bconv {𝔄} `{!Sized 𝔄} v m n (ty: type 𝔄) :
    hole_bconv v m (OwnPtrLty n (SliceLty (OfTy ty))) (OwnPtrLty n (OfTy (slice_ty ty))) (=).
  Proof.
    iIntros (bk iv [[l' bs] xs] ζm q tπ d g tid l Hv) "_ H !>". iExists ((l', bs), xs).
    rewrite !ltype_obownb_unfat //.
    iDestruct (ownptr_fat_conv bk m n PHole (SliceLty (OfTy ty)) (OfTy (slice_ty ty)) with "H") as (tπ') "[%Hb H]";
      [done|apply fhole_conv_slice_fold|].
    iDestruct (ownptr_bown_nomarks with "H") as %Hm.
    iExists tπ'. iFrame "H". iPureIntro. split; [done|]. by apply (ownptr_fat_hole_cond n PHole).
  Qed.

  Lemma lty_wfg_own_slice s {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) (T: type (sliceₛ 𝔄)) :
    lty_wfg s (OwnPtrLty n (OfTy T)) → lty_wfg s (OwnPtrLty n (SliceLty (OfTy ty))).
  Proof.
    intros (Hp & Hr & Hu & _). split_and!; [done|done|done|]. rewrite /=.
    split_and!; [done|done| |exact sized|slice_ofty_wf..]. try unfold lty_wknode in *; destruct (wp_uk s); simpl; try done; exact sized.
  Qed.

  Lemma lty_wfg_own_slice_fold s {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) (T: type (sliceₛ 𝔄)) :
    lty_wfg s (OwnPtrLty n (SliceLty (OfTy ty))) → lty_wfg s (OwnPtrLty n (OfTy T)).
  Proof.
    intros (Hp & Hr & Hu & _). split_and!; [done|done|done|]. rewrite /=.
    split_and!; [done|done| |done]. by try unfold lty_wknode in *; destruct (wp_uk s).
  Qed.

  (** The same at the hole. *)
  Lemma lty_wf_to_slice_unfold s {𝔄} `{!Sized 𝔄} (ty: type 𝔄) (T: type (sliceₛ 𝔄)) :
    wp_res s = false → wp_uk s = UNone ∨ wp_uk s = URoot → lty_wf_to s (OfTy T) (SliceLty (OfTy ty)).
  Proof.
    rewrite /lty_wf_to /lty_wf_at. intros Hr Hk (Hp & _ & Hu & _).
    split_and!; [by destruct (wp_part s)|by rewrite Hr| |exact sized|slice_ofty_wf..].
    unfold lty_wknode. destruct Hk as [->| ->]; simpl; [done|exact sized].
  Qed.

  Lemma lty_wf_to_slice_fold s {𝔄} (ty: type 𝔄) (T: type (sliceₛ 𝔄)) :
    wp_part s = false → wp_uk s = UNone ∨ wp_uk s = URoot → lty_wf_to s (SliceLty (OfTy ty)) (OfTy T).
  Proof.
    rewrite /lty_wf_to /lty_wf_at. intros Hp Hk (_ & Hr & Hu & _).
    split_and!; [by rewrite Hp|by destruct (wp_res s); [right|]| |done].
    unfold lty_wknode. by destruct Hk as [->| ->].
  Qed.

  (** A box of a slice at the hole of an owned place, unfolded to the slice place of its
      elements, and back. *)
  Lemma tctx_oplace_own_slice_unfold {𝔄 ℭ} `{!Sized 𝔄} E L p n' (K: pctx (boxₛ (sliceₛ 𝔄)) ℭ)
      `{!PctxOwnedPath K} n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy (slice_ty ty)))]
      +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (SliceLty (OfTy ty)))] (λ post '-[x], post -[x]).
  Proof.
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [intros []|apply lty_wf_to_all=> s; apply (lty_wfg_own_slice s n ty)|done|done|done|done|].
    apply ownptr_slice_unfold_bconv.
  Qed.

  Lemma tctx_oplace_own_slice_fold {𝔄 ℭ} `{!Sized 𝔄} E L p n' (K: pctx (boxₛ (sliceₛ 𝔄)) ℭ)
      `{!PctxOwnedPath K} n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (SliceLty (OfTy ty)))]
      +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy (slice_ty ty)))] (λ post '-[x], post -[x]).
  Proof.
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [intros []|apply lty_wf_to_all=> s; apply (lty_wfg_own_slice_fold s n ty)|done|done|done|done|].
    apply ownptr_slice_fold_bconv.
  Qed.

  (** ** The elements of a slice place unfolded into the structs of their fields, and back

      The tree of an element is the leaf of its bytes, for the leaf of the struct and for the
      struct of its fields ([struct_ofty_frz_bown], [struct_bown_ofty_frz]): the tree of the
      slice place does not change. *)
  Lemma lty_colok_struct_ofty b {𝔄l} L (tyl: typel 𝔄l) :
    lty_colok b (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) = true.
  Proof. cbn [lty_colok]. rewrite orb_true_r /=. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. exact IH. Qed.

  Lemma lty_ncol_struct_ofty {𝔄l} L (tyl: typel 𝔄l) e mm :
    lty_ncol (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) e mm = 0.
  Proof. cbn [lty_ncol]. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. exact IH. Qed.

  Lemma slice_bmask_none {𝔅} (es: list (prfn 𝔅)) n π :
    Forall (λ e, ∀ n π, prfn_bmask e n π = replicate n None) es →
    prfn_bmask (𝔄:=sliceₛ 𝔅) (inr es) n π = replicate n None.
  Proof.
    intros H. cbn [prfn_bmask]. apply fill_fields_none. apply Forall_lookup=> j e.
    rewrite list_lookup_imap. intros (r & Hr & ->)%fmap_Some. simpl.
    by rewrite (Forall_lookup_1 _ _ _ _ H Hr) length_replicate.
  Qed.

  Lemma prfn_bmask_slice_fields_in {𝔄l} L (tyl: typel 𝔄l) xs ζm q n π :
    prfn_bmask (lty_rfn (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) xs ζm q) n π =
      replicate n None.
  Proof.
    rewrite lty_rfn_slice_irrel; [|apply pat_blk_lfts_ofty_fields]. apply slice_bmask_none.
    apply Forall_fmap, Forall_forall=> x _. rewrite /compose. intros n' π'.
    by rewrite lty_rfn_struct_ofty prfn_bmask_fields_in.
  Qed.

  (** A conversion of a place that is not a fat leaf, at any validity flag. *)
  Lemma hole_bconv_nonleaf v m {𝔅} (lt lt': lty 𝔅) f :
    lty_fatb lt = false → lty_fatb lt' = false → hole_bconv false m lt lt' f → hole_bconv v m lt lt' f.
  Proof.
    intros Hn Hn' Hc. iIntros (bk iv y ζm q tπ d g tid l Hv) "BK H".
    destruct v; [|by iApply (Hc with "BK H")].
    rewrite (ltype_bown_nonleaf false lt) // (ltype_bown_nonleaf false lt') //.
    iApply (Hc with "BK H"). by intros [].
  Qed.

  (** The elements of a slice place unfolded into the structs of their fields, and back, at
      the same tree. *)
  Lemma slice_struct_unfold_obown {iv: bool} {o bk} m {𝔄l} L (tyl: typel 𝔄l) ys ζm q tπ d g tid l :
    ltype_obownb bk o false false iv (SliceLty (OfTy (struct_ty L tyl))) m
      (lty_pat (SliceLty (OfTy (struct_ty L tyl))))
      (lty_rfn (SliceLty (OfTy (struct_ty L tyl))) ys ζm q) tπ d g tid l ⊢
    ltype_obownb bk o false false iv (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) m
      (lty_pat (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))))
      (lty_rfn (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) ys ζm q) tπ d g tid l.
  Proof.
    rewrite ltype_obown_slice ltype_obown_slice_elem; [|apply pat_blk_lfts_ofty_fields].
    iDestruct 1 as (tπs Ht) "B". iExists tπs. iSplit; [done|].
    iApply (big_sepL2_mono with "B"). iIntros (j x tπ' _ _) "(%bπ & %Ht' & %x' & %fb & -> & %Hb & B)".
    rewrite lty_rfn_struct_ofty.
    have -> : tπ' = λ _, bt_leaf fb. { fun_ext=> π. by rewrite Ht' Hb. }
    iApply struct_ofty_frz_bown. iFrame.
  Qed.

  Lemma slice_struct_fold_obown {iv: bool} {o bk} m {𝔄l} L (tyl: typel 𝔄l) ys ζm q tπ d g tid l :
    ltype_obownb bk o false false iv (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) m
      (lty_pat (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))))
      (lty_rfn (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) ys ζm q) tπ d g tid l ⊢
    ltype_obownb bk o false false iv (SliceLty (OfTy (struct_ty L tyl))) m
      (lty_pat (SliceLty (OfTy (struct_ty L tyl))))
      (lty_rfn (SliceLty (OfTy (struct_ty L tyl))) ys ζm q) tπ d g tid l.
  Proof.
    rewrite ltype_obown_slice ltype_obown_slice_elem; [|apply pat_blk_lfts_ofty_fields].
    iDestruct 1 as (tπs Ht) "B". iExists tπs. iSplit; [done|].
    iApply (big_sepL2_mono with "B"). iIntros (j x tπ' _ _) "H".
    rewrite lty_rfn_struct_ofty. iDestruct (struct_bown_ofty_frz with "H") as (fb Ht') "[B G]".
    iExists (λ _, fb). iSplit; [done|]. iExists x, fb. by iFrame.
  Qed.

  Lemma slice_struct_unfold_bconv v m {𝔄l} L (tyl: typel 𝔄l) :
    hole_bconv v m (SliceLty (OfTy (struct_ty L tyl)))
      (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) (=).
  Proof.
    apply hole_bconv_nonleaf; [done|done|].
    iIntros (bk iv ys ζm q tπ d g tid l _) "_ H !>". iExists ys, tπ. iSplit; [done|]. iSplit.
    { iPureIntro. apply hole_keep_bytes; [done| |apply hole_rpin_same].
      intros n π. by rewrite prfn_bmask_slice_fields_in prfn_bmask_slice_in. }
    by iApply slice_struct_unfold_obown.
  Qed.

  Lemma slice_struct_fold_bconv v m {𝔄l} L (tyl: typel 𝔄l) :
    hole_bconv v m (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl)))
      (SliceLty (OfTy (struct_ty L tyl))) (=).
  Proof.
    apply hole_bconv_nonleaf; [done|done|].
    iIntros (bk iv ys ζm q tπ d g tid l _) "_ H !>". iExists ys, tπ. iSplit; [done|]. iSplit.
    { iPureIntro. apply hole_keep_bytes; [done| |apply hole_rpin_same].
      intros n π. by rewrite prfn_bmask_slice_fields_in prfn_bmask_slice_in. }
    by iApply slice_struct_fold_obown.
  Qed.

  Lemma lty_wfg_slice_unfold_struct s {𝔄l} L (tyl: typel 𝔄l) :
    Forall Sized 𝔄l →
    lty_wfg s (SliceLty (OfTy (struct_ty L tyl))) →
    lty_wfg s (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))).
  Proof.
    intros Hz (Hp & Hr & Hu & Hs & Hw & _). split_and!; [done|done| |done| |by apply lty_colok_struct_ofty].
    - rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
    - apply (lty_wfg_unfold_struct _ _ (struct_ty L tyl)); [done|apply lty_ileafb_hmap_ofty|done].
  Qed.

  Lemma lty_wfg_slice_fold_struct s {𝔄l} L (tyl: typel 𝔄l) :
    lty_wfg s (SliceLty (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) →
    lty_wfg s (SliceLty (OfTy (struct_ty L tyl))).
  Proof.
    intros (Hp & Hr & Hu & Hs & Hw & _). split_and!; [done|done| |done| |done].
    - rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
    - apply (lty_wfg_fold_ofty _ (StructLty L (hmap (λ _ ty, OfTy ty) tyl))); [by intros []|done|done].
  Qed.

  (** The rules, at a slice-typed hole of an owned place that is not a part of a slice place. *)
  Lemma tctx_unfold_oplace_slice_struct {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L p n Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
      (λ post '-[x], post -[x]).
  Proof.
    intros Hh. apply (tctx_oplace_change_bhole _ _ _ _ K);
      [by intros|apply lty_wf_to_all=> s; apply lty_wfg_slice_unfold_struct; by apply TCForall_Forall|
       by rewrite /= lty_fold_ofty_fields|done|intros e mm; cbn [lty_num_receipts]; rewrite lty_ncol_struct_ofty; simpl; lia|done|].
    apply slice_struct_unfold_bconv.
  Qed.

  Lemma tctx_fold_oplace_slice_struct {𝔄l 𝔄} E L p n Lay
      (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
      +[p ◁ₗown{n} pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))]
      (λ post '-[x], post -[x]).
  Proof.
    intros Hh. apply (tctx_oplace_change_bhole _ _ _ _ K);
      [by intros|apply lty_wf_to_all=> s; apply lty_wfg_slice_fold_struct|
       by rewrite /= lty_fold_ofty_fields|done|intros e mm; cbn [lty_num_receipts]; rewrite lty_ncol_struct_ofty; simpl; lia|done|].
    apply slice_struct_fold_bconv.
  Qed.
End slice_own_place.
