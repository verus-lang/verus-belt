(** * The absorb through union fields of the elements of a uniform slice place

A unique borrow of a position [Ke] of an element, where [Ke] goes through struct fields and the
fields of unfolded unions ([pctx_ucpos Ke]), is absorbed as at the column positions of
[slice_absorb_place.v]: the other elements get a blocked leaf from which nothing was lent at
[Ke]. In each other element, the leaf at [Ke] is inside the counting storage of its unions; the
blocked leaf holds its bytes exclusively, so each element's storage gives them up (the exclusive
exchange [pctx_obgownb_xexch] of the access through a union field, element by element). See
[design_docs/slice-unfold-d8-design.md], §6.1. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_union_col slice_absorb_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  place_own place_view place_slice slice_uniq_place slice_elem_place place_union_node pctx_xacc
  slice_enum_place lty_forget.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_union_absorb.
  Context `{!typeG Σ}.

  (** The positions of an element reached by struct fields and union fields. *)
  Fixpoint pctx_ucpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ u _ K _ => negb u && pctx_ucpos K
    | PUnionF _ _ _ _ _ K => pctx_ucpos K
    | _ => false
    end.

  Lemma pctx_ucpos_mode {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m : pctx_ucpos Ke → pctx_mode Ke m = m.
  Proof.
    induction Ke; simpl; try done; intros H; try (apply andb_True in H as [_ H]); by apply IHKe.
  Qed.

  Lemma pctx_ucpos_depth {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) d : pctx_ucpos Ke → pctx_depth Ke d = d.
  Proof.
    induction Ke; simpl; try done; intros H; try (apply andb_True in H as [_ H]); by apply IHKe.
  Qed.

  Lemma pctx_ucpos_region {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_ucpos Ke → pctx_in_region Ke.
  Proof.
    induction Ke; simpl; try done; intros H; try (apply andb_True in H as [_ H]); by apply IHKe.
  Qed.

  Lemma pctx_ucpos_nend {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_ucpos Ke → pctx_nend Ke.
  Proof.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l0 EL tyl0 i0 w0 K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w0 K IH|𝔅 𝔄s na Hn ty0 K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w0 K IH];
      simpl; try done.
    all: intros H; try (apply andb_True in H as [Hu H]; destruct u; [done|]; split; [simpl; by intros []|]);
      by apply IH.
  Qed.

  Lemma pctx_ucpos_swf {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_ucpos Ke → PctxSwf Ke.
  Proof.
    intros HK. split.
    - induction Ke; simpl in HK |- *; try done; try (apply andb_True in HK as [_ HK]); by apply IHKe.
    - induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l0 EL tyl0 i0 w0 K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w0 K IH|𝔅 𝔄s na Hn ty0 K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w0 K IH];
        simpl in HK |- *; try done.
      all: first [apply andb_True in HK as [Hu HK]; destruct u; [done|]; split; [done|]; by apply IH
                 |split; [by apply pctx_ucpos_nend|by apply IH]].
  Qed.

  Lemma pctx_ucpos_hfat {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_ucpos Ke → pctx_hfat Ke false = false.
  Proof.
    induction Ke; simpl; try done; intros H; try (apply andb_True in H as [_ H]);
      rewrite ?andb_false_r; by apply IHKe.
  Qed.

  Lemma lty_ncol_plug_ucpos_eq {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X Y: lty 𝔅) e mm :
    pctx_ucpos Ke →
    lty_ncol (pctx_plug Ke X) e mm + lty_ncol Y e mm = lty_ncol (pctx_plug Ke Y) e mm + lty_ncol X e mm.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l0 EL tyl0 i0 w0 K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w0 K IH|𝔅 𝔄s na Hn ty0 K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w0 K IH];
      simpl in HK; try done; try (simpl; lia).
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_ncol]. rewrite !hsum_app /=. have := IH X Y HK. lia.
    - cbn [pctx_plug lty_ncol].
      have H1 := hsum_hlist_set (λ _ ol, match ol with Some lt => lty_ncol lt e mm | None => 0 end) os i
        (Some (pctx_plug K X)).
      have H2 := hsum_hlist_set (λ _ ol, match ol with Some lt => lty_ncol lt e mm | None => 0 end) os i
        (Some (pctx_plug K Y)).
      cbv beta in H1, H2. have := IH X Y HK. lia.
  Qed.

  Lemma hsum_hlookup_le {A} {F: A → Type} (f: ∀ X, F X → nat) {Xl} (xl: hlist F Xl) j :
    f _ (xl +!! j) ≤ hsum f xl.
  Proof.
    induction xl as [|X Xl x xl IH]; inv_fin j.
    - simpl. change (f ((X :: Xl) !!ₗ 0%fin) x) with (f X x). lia.
    - intros j. simpl. etrans; [apply (IH j)|]. lia.
  Qed.

  Lemma lty_num_receipts_plug_ucpos_ge {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X: lty 𝔅) e mm :
    pctx_ucpos Ke → lty_num_receipts X e mm ≤ lty_num_receipts (pctx_plug Ke X) e mm.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l0 EL tyl0 i0 w0 K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w0 K IH|𝔅 𝔄s na Hn ty0 K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w0 K IH];
      simpl in HK; try done; try (simpl; lia).
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_num_receipts]. rewrite !hsum_app /=.
      have := IH X HK. lia.
    - cbn [pctx_plug lty_num_receipts].
      have H1 := hsum_hlist_set (λ _ ol, match ol with Some lt => lty_num_receipts lt e mm | None => 0 end) os i
        (Some (pctx_plug K X)).
      have H2 := hsum_hlookup_le (λ _ ol, match ol with Some lt => lty_num_receipts lt e mm | None => 0 end) os i.
      cbv beta in H1, H2. have := IH X HK. lia.
  Qed.

  Lemma lty_num_receipts_absorb_ucpos {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px e mm :
    pctx_ucpos Ke →
    lty_num_receipts (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) e mm ≤
    lty_num_receipts (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ))) e mm.
  Proof.
    intros HK. cbn [lty_num_receipts].
    have H1 := lty_ncol_plug_ucpos_eq Ke (UniqBlocked ty κ) (OfTy ty) e mm HK.
    have H2 := lty_num_receipts_plug_ucpos_ge Ke (UniqBlocked ty κ) e mm HK.
    simpl in H1, H2. lia.
  Qed.

  (** ** The blocked leaf of an element *)

  (** The bytes of a leaf, at any backend. *)
  Lemma ofty_leaf_rebk {iv: bool} {𝔄} bk bk' m (ty: type 𝔄) (y: ~~𝔄) tπ d g tid l :
    ltype_obownb bk true false false iv (OfTy ty) m PatLeaf (inl (PlaceIn y)) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ bkfbytes bk l fbs ∗
      (bkfbytes bk' l fbs -∗ ltype_obownb bk' true false false iv (OfTy ty) m PatLeaf (inl (PlaceIn y)) tπ d g tid l).
  Proof.
    cbn [ltype_obownb]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb.
    iIntros "(%bπ & %Ht & %x' & %fbs & %Hx & %Hb & B & G)". simpl in Hx. subst x'.
    rewrite bkfrz_b bytes_frz_b_g. iDestruct "B" as "[Bs Fz]".
    iExists fbs. iSplit; [iPureIntro; intros π; by rewrite Ht Hb|]. iFrame "Bs".
    iIntros "Bs". iExists bπ. iSplit; [done|]. iExists y, fbs. iSplit; [done|]. iSplit; [done|].
    rewrite bkfrz_b bytes_frz_b_g. iFrame.
  Qed.

  (** An element whose position [Ke] (through unions, at no exclusive bytes of the hole) is a
      leaf gets the blocked leaf there: the bytes of the leaf leave the storage of its unions for
      the backend [[]] of the element. *)
  Lemma obown_ucpos_phantom {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) `{!PctxSwf Ke} `{!PctxUExcl Ke}
      m (ty: type 𝔇) α x ζm q tπ d g tid l E :
    pctx_ucpos Ke → ↑bkN ⊆ E → ptr_valid_range l (syn_vbsize x) →
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l ={E}=∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty α))) (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x))))
      tπ d g tid l.
  Proof.
    iIntros (HK HE Hvl) "#⧖ H".
    have ? : PctxNoRef Ke by apply pctx_in_region_noref, pctx_ucpos_region.
    have Hpm : prfn_pmeta (𝔄:=𝔇) (inl (PlaceIn (pctx_get Ke x))) = syn_pmeta (pctx_get Ke x).
    { by apply prfn_pmeta_syn_sized. }
    iDestruct (ltype_obown_gplug_open Ke [] false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπ d g tid l with "H") as (tπh bkh) "(Hh & Fr & %Hlen)";
      [done|done|done|].
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat].
    iDestruct (ofty_leaf_rebk bkh [] with "Hh") as (fbs Hfb) "[Bs Cl]".
    have Hlf : ∀ π, length (bt_bytes (tπh π)) = length fbs. { intros π. by rewrite Hfb. }
    iMod (pctx_obgownb_xexch Ke E [] (lty_size (OfTy ty)) (prfn_pmeta (𝔄:=𝔇) (inl (PlaceIn (pctx_get Ke x))))
      with "[] Fr Bs") as (_) "[Fr Bs]";
      [done|by apply pctx_ucpos_region|by apply pctx_tpmok_c|done|done|iApply bk_wf_nil|].
    iDestruct ("Cl" with "Bs") as "Hh".
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    iDestruct (ofty_phantom_bown _ ty α with "⧖ Hh") as "Hh".
    iModIntro.
    have Hfl : length fbs = syn_bsize 𝔇.
    { rewrite -(Hlf inhabitant) (Hlen inhabitant). by apply syn_vbsize_sized, sized. }
    iApply (ltype_obown_gplug_close Ke [] false (UniqBlocked ty α) m (lty_pat (UniqBlocked ty α))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπh bkh tπ d g tid l with "[Hh Fr]"); [done|done|].
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat]. rewrite /lty_vxexcl. cbn [slty_vexcl lty_size]. rewrite -Hfl. iFrame.
  Qed.

  (** ** The node: the focused slice place to the uniform one *)

  Lemma big_sepL2_impl_upd {A B} E (Φ Ψ: nat → A → B → iProp Σ) (l1: list A) (l2: list B) :
    ([∗ list] k ↦ a; b ∈ l1; l2, Φ k a b) -∗
    □ (∀ k a b, ⌜l1 !! k = Some a⌝ → ⌜l2 !! k = Some b⌝ → Φ k a b ={E}=∗ Ψ k a b) ={E}=∗
    [∗ list] k ↦ a; b ∈ l1; l2, Ψ k a b.
  Proof.
    iIntros "H #W". iApply big_sepL2_fupd. iApply (big_sepL2_impl with "H").
    iIntros "!>" (k a b ??) "H". by iApply "W".
  Qed.

  Lemma slice_absorb_ubconv {iv: bool} {𝔄 𝔅} `{!Sized 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) `{!PctxSwf Ke} `{!PctxUExcl Ke}
      (ty: type 𝔅) α px m ζm ys q tπ d g tid l E :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_ucpos Ke → syn_pindep 𝔅 = true → lty_colok false lt' = true → ↑bkN ⊆ E →
    ptr_valid_range l (syn_vbsize ys) →
    (∀ p, col_path (pctx_path Ke []) q (Some (px_len px 0)) p → blk_lookup_opt ζm p = None) →
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l ={E}=∗
    ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
      (lty_rfn (SliceLty lt') ys ζm q) tπ d g tid l.
  Proof.
    intros lt lt' HK Hi Hc HE Hvl Hn. rewrite (lty_rfn_absorb Ke ty α px ys ζm q Hi Hn).
    subst lt lt'. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "#⧖ (_ & %tπs & %Ht & B)".
    iMod (big_sepL2_impl_upd with "B []") as "B"; last first.
    { iModIntro. iExists tπs. iSplit; [done|]. iExact "B". }
    iIntros "!>" (j e tπ' He _) "H".
    rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
    destruct (decide (j = px_len px 0)); [iModIntro; by rewrite (ltype_obownb_colok_o [] false false false)|].
    rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
    iApply (obown_ucpos_phantom with "⧖ H"); [done|done|].
    rewrite syn_vbsize_sized; [|apply sized].
    apply (ptr_valid_range_shift _ (length ys * syn_bsize 𝔄)); [exact Hvl|].
    apply lookup_lt_Some in Hy. have := Nat.mul_le_mono_r (S j) (length ys) (syn_bsize 𝔄) Hy. simpl. lia.
  Qed.

  (** ** The rule

      At the whole referent of a unique borrow of a slice (in [Uniq] mode), or in [Owned] mode
      along the tail path of the root ([pctx_ltail K], e.g. the pointee of [Box<[T]>] below a
      unique borrow): in both cases the elements are at the backend [[]]. *)
  Lemma ghost_vplace_slice_absorb_union {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄)
      `{!PctxUExcl Ke} (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_ucpos Ke → syn_pindep 𝔇 = true → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof.
    intros lt lt' HK Hi Hc' Hh Hfat Alv. have ? := pctx_ucpos_swf Ke HK.
    set rc := pctx_path Ke []. set k := px_len px 0.
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _ (pctx_plug K (SliceAtLty lt px lt')) _
      +[] +[] +[] 0 2);
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (pctx_vpath K) (Some k)))|
       apply (vplace_ghost_change_hole_rfnm E L p K (SliceAtLty lt px lt') (SliceLty lt') +[] +[] -[]
         (λ _, True) (λ _ ζm q _, ∀ p, col_path rc q (Some k) p → blk_lookup_opt ζm p = None) True 0)]].
    - intros post [a []] mask π Hpost. simpl. split; [|by intros _].
      intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
    - intros y ζm. exact (lty_vrfn_absorb_filter K Ke ty κ px y ζm).
    - exact Alv.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_absorb_ucpos.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - intros xl y ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_absorb.
    - by iIntros.
    - split.
      + intros κ' Hu. apply uniq_hole_convmFI_sub; [apply pat_blk_absorb|].
        apply (uniq_hole_conv_slice_rfnmFI κ' _ _ (λ _ _ ζm, ζm)); [done|done| | |].
        * cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
        * intros xl xs ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_absorb.
        * iIntros (xl _ E' ζm ys q tπ d g tid l HE' Hvl Hn) "#⧖ H".
          iMod (slice_absorb_ubconv Ke ty κ px 0 with "⧖ H") as "H";
            [done|done|done|trans lazyE; [apply bkN_lazyE|done]|done|done|].
          by iFrame.
      + intros Hu.
        have Hv : pctx_vfat K = true.
        { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
        have Hx : pctx_xseen K = false.
        { rename select (PctxVRoot K) into HR. destruct (pctx_xseen K) eqn:Hs; [|done]. exfalso.
          destruct K; try (exfalso; exact HR); simpl in Hv, Hs; try done.
          all: try destruct (pctx_holeb _); try done.
          all: have := pctx_xseen_hfat_gen _ true (Is_true_eq_left _ Hs); congruence. }
        split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l Hbk Hn HE' Hvl) "#⧖ H".
        have -> : bk = [] by apply Hbk; rewrite Hv.
        iMod (slice_absorb_ubconv Ke ty κ px m with "⧖ H") as "H";
          [done|done|done|trans lazyE; [apply bkN_lazyE|done]|done|done|].
        by iFrame.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_absorb_union_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄)
      `{!PctxUExcl Ke} (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_ucpos Ke → syn_pindep 𝔇 = true → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_absorb_union. Qed.
End slice_union_absorb.
