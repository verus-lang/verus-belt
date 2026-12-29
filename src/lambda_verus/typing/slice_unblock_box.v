(** * Column unblock through boxes inside the elements of a uniform slice place

The column unblock of [slice_unblock_place.v] at a column position [Ke] reached by fields of
structs and the pointees of boxes of sized types ([pctx_cpos]): after [κ], the blocked leaf of
every element is given back. Below a box, the box records the bytes of its pointee in its value;
the unblock writes the bytes given back by the inheritance of the leaf into the records of the
boxes above it ([pctx_wset]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_box_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pctx_acc slice_unblock_place
  slice_unblock_own.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_unblock_box.
  Context `{!typeG Σ}.

  (** ** Column positions *)

  (** The column positions, also through the payloads of sums at one variant ([PSum] steps):
      the positions of the leaves of the elements at a given variant of an enum inside them
      (an internal predicate; the column rules name such a position by the context to the
      enum, the variant and the context inside its payload, [slice_enum_unblock.v]). *)
  Fixpoint pctx_cposs {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ u _ K _ => negb u && pctx_cposs K
    | @GPOwn _ _ _ 𝔄' b _ K => negb b && syn_sized 𝔄' && pctx_cposs K
    | PSum _ _ _ _ K => pctx_cposs K
    | _ => false
    end.

  Lemma pctx_cpos_cposs {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cpos Ke → pctx_cposs Ke.
  Proof.
    induction Ke; simpl; try done; intros H; apply andb_True in H as [H1 H2];
      apply andb_True; (split; [done|by apply IHKe]).
  Qed.

  Lemma pctx_cposs_noref {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cposs Ke → PctxNoRef Ke.
  Proof.
    rewrite /PctxNoRef. induction Ke; simpl; try done; intros H;
      try (apply andb_True in H as [_ H]); by apply IHKe.
  Qed.

  Lemma pctx_cpos_noref {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cpos Ke → PctxNoRef Ke.
  Proof. intros. by apply pctx_cposs_noref, pctx_cpos_cposs. Qed.

  Lemma pctx_cposs_uexcl {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cposs Ke → PctxUExcl Ke.
  Proof.
    rewrite /PctxUExcl. induction Ke; simpl; try done; intros H;
      try (apply andb_True in H as [_ H]); by apply IHKe.
  Qed.

  Lemma pctx_cpos_uexcl {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cpos Ke → PctxUExcl Ke.
  Proof. intros. by apply pctx_cposs_uexcl, pctx_cpos_cposs. Qed.

  Lemma pctx_cpos_in {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x : pctx_cpos Ke → pctx_in Ke x.
  Proof.
    induction Ke in x |- *; simpl; try done; intros H; apply andb_True in H as [_ H]; by apply IHKe.
  Qed.

  Lemma pctx_cposs_swf_c {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cposs Ke → PctxSwf Ke.
  Proof.
    intros HK. split.
    - induction Ke; simpl in HK |- *; try done; try (apply andb_True in HK as [_ HK]); by apply IHKe.
    - induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH|𝔅 𝔄l EL tyl i w K IH| | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
        simpl in HK |- *; try done.
      + apply andb_True in HK as [Hu HK]. destruct u; [done|]. split; [done|]. by apply IH.
      + apply andb_True in HK as [_ HK]. by apply IH.
      + by apply IH.
  Qed.

  Lemma pctx_cpos_swf_c {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cpos Ke → PctxSwf Ke.
  Proof. intros. by apply pctx_cposs_swf_c, pctx_cpos_cposs. Qed.

  Lemma pctx_cposs_frame_bk {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) o v iv n pm m x ζm q r tπh Xh bkh tπ d g tid l :
    pctx_cposs Ke →
    pctx_obgownb [] o v iv Ke n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ ⌜bkh = []⌝.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH|𝔅 𝔄l EL tyl i w K IH| | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in v, iv, m, x, q, tπ, d, l, r, tπh, HK |- *; simpl in HK; try done.
    - iIntros "[_ $]".
    - apply andb_True in HK as [_ HK]. iIntros "(% & % & % & % & _ & _ & _ & K & _)". by iApply IH.
    - apply andb_True in HK as [_ HK]. iIntros "(% & _ & _ & _ & _ & _ & _ & _ & _ & K)". by iApply IH.
    - cbn [pctx_obgownb]. destruct (psum_proj i x); [|by iIntros "[]"].
      iIntros "(% & % & % & _ & _ & K)". by iApply IH.
  Qed.

  Lemma pctx_cpos_frame_bk {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) o v iv n pm m x ζm q r tπh Xh bkh tπ d g tid l :
    pctx_cpos Ke →
    pctx_obgownb [] o v iv Ke n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ ⌜bkh = []⌝.
  Proof. intros. by apply pctx_cposs_frame_bk, pctx_cpos_cposs. Qed.

  Lemma pctx_cposs_frame_xh {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk o v iv n pm m x ζm q r tπh Xh Xh' bkh tπ d g tid l :
    pctx_cposs Ke →
    pctx_obgownb bk o v iv Ke n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    pctx_obgownb bk o v iv Ke n pm m x ζm q r tπh Xh' bkh tπ d g tid l.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH|𝔅 𝔄l EL tyl i w K IH| | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in bk, v, iv, m, x, q, tπ, d, l, r, tπh, HK |- *; simpl in HK; try done.
    - apply andb_True in HK as [_ HK].
      iIntros "(%tπsb & %tπk & %tπsa & %bs & H1 & H2 & Fb & K & Fa & P)".
      iExists tπsb, tπk, tπsa, bs. iFrame "H1 H2 Fb Fa P". by iApply IH.
    - apply andb_True in HK as [_ HK].
      iIntros "(%tπ' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & K)".
      iExists tπ'. iFrame "H1 H2 H3 H4 H5 H6 H7 H8". by iApply IH.
    - cbn [pctx_obgownb]. destruct (psum_proj i x); [|done].
      iIntros "(%b1 & %b2 & %tπ' & H1 & H2 & K)". iExists b1, b2, tπ'. iFrame "H1 H2". by iApply IH.
  Qed.

  Lemma pctx_cpos_frame_xh {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk o v iv n pm m x ζm q r tπh Xh Xh' bkh tπ d g tid l :
    pctx_cpos Ke →
    pctx_obgownb bk o v iv Ke n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    pctx_obgownb bk o v iv Ke n pm m x ζm q r tπh Xh' bkh tπ d g tid l.
  Proof. intros. by apply pctx_cposs_frame_xh, pctx_cpos_cposs. Qed.

  Lemma pctx_cpos_rsv_bset {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x o fb ζm q r ζl :
    pctx_cpos Ke →
    prfn_rsv (pctx_rfn Ke (pctx_bset Ke x o fb) ζm q r) ζl ↔ prfn_rsv (pctx_rfn Ke x ζm q r) ζl.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, q, r, HK |- *; simpl in HK; try done.
    - apply andb_True in HK as [_ HK]. cbn [pctx_rfn pctx_bset].
      rewrite papp_sepl papp_sepr. rewrite !prfn_rsv_struct !pforall_app /=.
      rewrite (IH _ _ _ HK). done.
    - apply andb_True in HK as [_ HK]. cbn [pctx_rfn pctx_bset]. simpl. by apply IH.
  Qed.

  (** ** One element *)

  (** The inheritance of the blocked leaf at the column position [Ke] of an element gives back
      its bytes [fbs] and, at the lifetime of [ty], the leaf at a value [x']; the bytes [fbs] are
      written into the records of the boxes above the leaf ([pctx_bset]). Below a box
      ([pctx_in_region Ke = false]) the bytes and the marks of the tree of the element do not
      change. *)
  Lemma elem_col_unblock_cposs_gen {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      y ζm q lr tπ d g tid l :
    pctx_cposs Ke → ptr_valid_range l (syn_bsize 𝔄) → prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ x' fbs d1 g1 tπ', ⧖((m + S d1) `max` g1) ∗
      ▷ ((λ π, place_rfn_den lr π) :== (λ π, vπ x' π)) ∗
      ⌜pctx_in_region Ke = false → ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π) ∧
        bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q (inl (PlaceIn x')))
        tπ' (d `max` d1) (g `max` g1) tid l).
  Proof.
    intros HK Hl Hsh. have ? := pctx_cposs_noref Ke HK. have ? := pctx_cposs_swf_c Ke HK.
    iIntros "#† N".
    have Hpmx : prfn_pmeta (inl lr) = syn_pmeta (pctx_get Ke y).
    { apply prfn_pmeta_syn_sized. apply sized. }
    have Hly : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    iDestruct (ltype_obown_gplug_open Ke [] false (UniqBlocked ty κ) m (lty_pat (UniqBlocked ty κ)) (inl lr)
      y ζm q tπ d g tid l Hsh Hpmx Hly with "N") as (tπh bkh) "(H & Fr & %Hlh)".
    iDestruct (bi.persistent_entails_r _ _ (pctx_cposs_frame_bk Ke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HK)
      with "Fr") as "[Fr ->]".
    iEval (rewrite (ltype_obownb_unfat (𝔄:=𝔇) [] false (pctx_hfat Ke false)); [|done]) in "H".
    iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb) in "H".
    iDestruct "H" as (bπ Htπh) "(_ & _ & %Hbl & %Hpin & Inh)".
    iMod (fupd_mask_mono with "(Inh †)") as (fv fbs) "[B U]"; [done|].
    iModIntro. iApply (guarded_upd_mono with "[B Fr] U").
    iIntros "(%d1 & %g1 & #⧖' & %x' & %Hfv & Eqz & Gho) !>".
    iDestruct (fbytes_at_rfbytes_at ty x' with "B") as "B".
    rewrite (rfbytes_at_vbytes_frz _ _ _ x') //. iDestruct "B" as "[%Hpm1 Pt1]".
    iDestruct (vbytes_frz_length with "Pt1") as %Hlfb.
    iDestruct (vbytes_frz_vsize with "Pt1") as %Hvs.
    have Hlf : length fbs = syn_bsize 𝔇.
    { rewrite Hlfb Hvs syn_vbsize_sized //; try apply sized. }
    set k := pctx_mode Ke 0.
    iDestruct (pctx_obgown_depth_mono Ke _ _ _ _ _ _ _ _ _ _ _ _ d g (d `max` (d1 + k)) (g `max` g1)
      with "Fr") as "Fr"; [lia|lia|].
    have Hpm' : prfn_pmeta (inl (PlaceIn x')) = prfn_pmeta (inl lr).
    { apply prfn_pmeta_eq_sized. apply sized. }
    iDestruct (pctx_obgown_change Ke [] _ (prfn_pmeta (inl lr)) m y ζm q
      (inl lr) (inl (PlaceIn x')) tπh (λ _, bt_leaf fbs) _ [] tπ _ _ tid l (Some fbs)
      eq_refl Hpm' Hpmx with "Fr") as (tπ') "(Fr & %Hb & %Hmk)".
    { split; [|apply hole_rpin_leaf]. left. intros π. rewrite /= prfn_breg_in. split; [done|].
      rewrite Hlh syn_vbsize_sized //; try apply sized. }
    { left. by apply pctx_cposs_uexcl. }
    iExists x', fbs, (d1 + k), g1, tπ'.
    iSplit.
    { iApply (persistent_time_receipt_mono with "⧖'"). rewrite /k (pctx_mode_add Ke m). lia. }
    iSplitL "Eqz".
    { iDestruct (place_rfn_brel_eqz with "Eqz") as "Eqz". iNext.
      iDestruct (proph_eqz_fst_const with "Eqz") as "Eqz". iExact "Eqz". }
    iSplit.
    { iPureIntro. intros Hr π. rewrite (Hb π) (Hmk π) Hr. done. }
    iDestruct (pctx_cposs_frame_xh Ke _ _ _ _ _ _ _ _ _ _ _ _ _ (lty_excl (OfTy ty)) with "Fr") as "Fr";
      [done|].
    have Hsh' : prfn_lshape (OfTy ty) (inl (PlaceIn x')) by solve_lshape.
    have Hpmx' : prfn_pmeta (inl (PlaceIn x')) = syn_pmeta (pctx_get Ke (pctx_xset Ke y (Some fbs))).
    { rewrite /pctx_xset pctx_get_bset Hpm'. exact Hpmx. }
    rewrite /pctx_xset.
    iApply (ltype_obown_gplug_close Ke [] false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn x')) (pctx_bset Ke y 0 fbs) ζm q (λ _, bt_leaf fbs) [] tπ' _ _ tid l Hsh' Hpmx').
    rewrite Hpm'. iSplitR "Fr"; [|iExact "Fr"].
    rewrite (ltype_obownb_unfat (𝔄:=𝔇) [] false (pctx_hfat Ke false)); [|done].
    rewrite (pctx_thin_ptr_xset Ke _ y (Some fbs) l).
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb /bkfrz.
    iExists (λ _, fbs). iSplit; [done|]. iExists x', fbs. iSplit; [done|]. iSplit; [done|].
    rewrite vbytes_frz_sized. iFrame "Pt1".
    iApply (bi.laterN_mono with "Gho"). iIntros "G".
    iDestruct (ty_gho_own_depth_mono _ _ _ (pctx_depth Ke (d `max` (d1 + k))) (g `max` g1) with "G")
      as "[$ _]"; [rewrite (pctx_depth_sub Ke); lia|lia].
  Qed.

  Lemma elem_col_unblock_cpos_gen {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      y ζm q lr tπ d g tid l :
    pctx_cpos Ke → ptr_valid_range l (syn_bsize 𝔄) → prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ x' fbs d1 g1 tπ', ⧖((m + S d1) `max` g1) ∗
      ▷ ((λ π, place_rfn_den lr π) :== (λ π, vπ x' π)) ∗
      ⌜pctx_in_region Ke = false → ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π) ∧
        bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q (inl (PlaceIn x')))
        tπ' (d `max` d1) (g `max` g1) tid l).
  Proof. intros HK. apply elem_col_unblock_cposs_gen, pctx_cpos_cposs, HK. Qed.

  Lemma elem_col_unblock_cpos {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      y ζm q lr tπ d g tid l :
    pctx_cpos Ke → ptr_valid_range l (syn_bsize 𝔄) → prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ x' fbs d' g' tπ', ⌜d ≤ d' ∧ g ≤ g'⌝ ∗ ⧖((m + S d') `max` g') ∗
      ▷ ((λ π, place_rfn_den lr π) :== (λ π, vπ x' π)) ∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q (inl (PlaceIn x')))
        tπ' d' g' tid l).
  Proof.
    intros HK Hl Hsh. iIntros "#† #⧖ N".
    iMod (elem_col_unblock_cpos_gen with "† N") as "U"; [done..|].
    iModIntro. iApply (guarded_upd_mono with "[] U").
    iIntros "(%x' & %fbs & %d1 & %g1 & %tπ' & #⧖' & Eqz & _ & H) !>".
    iExists x', fbs, (d `max` d1), (g `max` g1), tπ'. iFrame "Eqz H".
    iSplit; [iPureIntro; lia|]. iCombine "⧖ ⧖'" as "⧖2".
    iApply (persistent_time_receipt_mono with "⧖2"). lia.
  Qed.

  Lemma pctx_cpos_wset {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) y x' fbs ζm q r :
    pctx_cpos Ke →
    pctx_get Ke (pctx_wset Ke y x' fbs) = x' ∧
    pctx_rfn Ke (pctx_wset Ke y x' fbs) ζm q r = pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q r.
  Proof.
    intros HK. have ? := pctx_cpos_noshr Ke HK. rewrite /pctx_wset.
    rewrite pctx_bset_set; [|by apply pctx_cpos_in|apply syn_pmeta_eq_sized].
    split; [rewrite pctx_get_set //; by apply pctx_cpos_in|]. rewrite pctx_rfn_set //. by apply pctx_cpos_in.
  Qed.

  (** ** The elements and the node *)

  Local Notation brfn Ke y ζm q j := (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))).

  (** The elements at the offsets [k + j]; the element [j] becomes [pctx_wset Ke y z.1 z.2]: its
      leaf at the value [z.1], the bytes [z.2] written into the boxes above it. *)
  Lemma elems_col_unblock_cpos {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      ζm q k (ys: list (~~𝔄)) tπs d g tid l :
    pctx_cpos Ke →
    (∀ j, j < length ys → ptr_valid_range (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄)) →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ)))
      (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (brfn Ke y ζm q (k + j))))
      tπ d g tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (~~𝔇 * list fbyte)) d' g' tπs',
      ⌜length zs = length ys ∧ d ≤ d' ∧ g ≤ g'⌝ ∗ ⧖((m + S d') `max` g') ∗
      ▷ ([∗ list] j ↦ y; z ∈ ys; zs,
        (λ π, place_rfn_den (brfn Ke y ζm q (k + j)) π) :== (λ π, vπ z.1 π)) ∗
      [∗ list] j ↦ y; tπ ∈ zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs; tπs',
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty)))
        (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (PlaceIn (pctx_get Ke y))))
        tπ d' g' tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)).
  Proof.
    intros HK. revert k tπs. induction ys as [|y ys IH]; intros k tπs Hv; iIntros "#† #⧖ H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro.
      iApply guarded_upd_intro. iModIntro. iExists [], d, g, []. iFrame "⧖".
      iSplit; [done|]. iSplit; [by iIntros "!>"|done].
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r.
      iMod (elem_col_unblock_cpos with "† ⧖ H1") as "U1"; [done| |solve_lshape|].
      { have H0 := Hv 0. rewrite Nat.add_0_r in H0. apply H0. simpl. lia. }
      iMod (IH (S k) with "† ⧖ [H]") as "U2".
      { intros j Hj. replace (S k + j) with (k + S j) by lia. apply Hv. simpl. lia. }
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iModIntro. iDestruct (guarded_upd_sep with "U1 U2") as "U".
      iApply (guarded_upd_mono with "[] U").
      iIntros "[(%x1 & %fb1 & %d1 & %g1 & %tπ1 & %Hd1 & #⧖1 & Eqz1 & H1)
        (%zs & %d2 & %g2 & %tπs2 & %Hd2 & #⧖2 & Eqz2 & H2)] !>".
      iExists ((x1, fb1) :: zs), (d1 `max` d2), (g1 `max` g2), (tπ1 :: tπs2).
      iSplit; [iPureIntro; simpl; lia|]. iCombine "⧖1 ⧖2" as "⧖3".
      iSplit; [iApply (persistent_time_receipt_mono with "⧖3"); lia|].
      iSplitL "Eqz1 Eqz2".
      { iNext. rewrite big_sepL2_cons Nat.add_0_r. iFrame "Eqz1".
        iApply (big_sepL2_mono with "Eqz2"). intros j y' x' _ _. by rewrite Nat.add_succ_r. }
      cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
      + destruct (pctx_cpos_wset Ke y x1 fb1 ζm (fcode k ++ q) (inl (PlaceIn x1)) HK) as [Hg Hr].
        simpl. rewrite Hg Hr.
        iApply (ltype_bown_owned_depth_mono with "H1"); lia.
      + iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". rewrite Nat.add_succ_r.
        iApply (ltype_bown_owned_depth_mono with "H"); lia.
  Qed.

  (** The node: the uniform slice place with the blocked column to the one with the column
      unblocked, at the values [pctx_wset Ke y z.1 z.2] of the elements. *)
  Lemma slice_col_unblock_bown_cpos {iv: bool} {o v} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m
      (ty: type 𝔇) κ ζm (ys: list (~~𝔄)) q tπ d g tid l :
    pctx_cpos Ke → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) m
      (lty_pat (SliceLty (pctx_plug Ke (UniqBlocked ty κ))))
      (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) tπ d g tid l ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (~~𝔇 * list fbyte)) d' g' tπ',
      ⌜length zs = length ys ∧ d ≤ d' ∧ g ≤ g'⌝ ∗ ⧖((m + S d') `max` g') ∗
      ▷ ([∗ list] j ↦ y; z ∈ ys; zs,
        (λ π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π) :==
        (λ π, vπ z.1 π)) ∗
      ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
        (lty_pat (SliceLty (pctx_plug Ke (OfTy ty))))
        (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) (zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs) ζm q)
        tπ' d' g' tid l).
  Proof.
    iIntros (HK Hl) "#† #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    have Hv : ∀ j, j < length ys → ptr_valid_range (l +ₗ ((0 + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
    { intros j Hj. apply (ptr_valid_range_shift _ _ _ _ Hl). simpl. nia. }
    iMod (elems_col_unblock_cpos Ke m ty κ ζm q 0 ys tπs with "† ⧖ [H]") as "U"; [done|exact Hv| |].
    { iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
      rewrite lty_rfn_plug lty_pat_plug. iExact "H". }
    iModIntro. iApply (guarded_upd_mono with "[] U").
    iIntros "(%zs & %d' & %g' & %tπs' & %Hl' & ⧖' & Eqz & H) !>".
    iExists zs, d', g', (elems_tree tπs'). iFrame "⧖' Eqz". iSplit; [done|].
    iExists tπs'. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
    rewrite lty_rfn_plug lty_pat_plug. iExact "H".
  Qed.

  (** ** The ghost ownership of the unblocked leaves *)

  Lemma obown_plug_cposs_gho {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) x w ζm q tπ d g tid l :
    pctx_cposs Ke →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn w))) tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ▷^(pctx_mode Ke m) ty.(ty_gho_own) w (pctx_depth Ke d) g tid ∗
    (▷^(pctx_mode Ke m) ty.(ty_gho_own) w (pctx_depth Ke d) g tid -∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
        (pctx_rfn Ke x ζm q (inl (PlaceIn w))) tπ d g tid l).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH|𝔅 𝔄l EL tyl i w' K IH| | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, m, d, x, q, tπ, l, HK, ty, w |- *; simpl in HK; try done.
    - cbn [pctx_mode pctx_depth pctx_plug pctx_pat pctx_rfn]. iIntros "H".
      iDestruct (ofty_gho_split with "H") as "[G Cl]". iSplit; [iPureIntro; lia|]. iFrame.
    - apply andb_True in HK as [Hu HK]. destruct u; [done|].
      cbn [pctx_plug pctx_pat pctx_rfn pctx_mode pctx_depth]. rewrite (ltype_obown_gstruct_field []).
      iIntros "(%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
      iDestruct (IH with "K") as "($ & $ & Cl)"; [done|]. iIntros "G". iExists tπsb, tπk, tπsa, bs.
      iSplit; [done|]. iFrame "B A P". by iApply "Cl".
    - apply andb_True in HK as [Hb HK]. apply andb_True in Hb as [Hb Hs]. destruct b; [done|].
      have HS : Sized 𝔄' := Hs.
      cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb pctx_mode pctx_depth]. rewrite /own_bnodeb.
      iIntros "(%tπ' & Pt & Ok & Vp & %Hd & Fr & %Hbr & %Hm & K)".
      rewrite (ltype_obownb_unfat (𝔄:=𝔄') [] _ true); [|done].
      iDestruct (IH with "K") as "(%Hk & G & Cl)"; [done|].
      iSplit. { iPureIntro. rewrite (pctx_mode_add K (0 + 1)). lia. }
      iFrame "G". iIntros "G". iExists tπ'. iFrame "Pt Ok Vp Fr". iSplit; [done|]. iSplit; [done|].
      iSplit; [done|]. rewrite (ltype_obownb_unfat (𝔄:=𝔄') [] _ true); [|done]. by iApply "Cl".
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_mode pctx_depth].
      destruct (psum_proj i x) as [y|]; last first.
      { cbn [ltype_obownb]. rewrite /sum_bnodeb /prfn_dummy. by iIntros "[]". }
      rewrite ltype_obown_sum_pinj. iIntros "(%b1 & %b2 & %tπ' & %Ht & R & K)".
      iDestruct (IH with "K") as "($ & $ & Cl)"; [done|]. iIntros "G". iExists b1, b2, tπ'.
      iSplit; [done|]. iFrame "R". by iApply "Cl".
  Qed.

  Lemma obown_plug_cpos_gho {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) x w ζm q tπ d g tid l :
    pctx_cpos Ke →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn w))) tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ▷^(pctx_mode Ke m) ty.(ty_gho_own) w (pctx_depth Ke d) g tid ∗
    (▷^(pctx_mode Ke m) ty.(ty_gho_own) w (pctx_depth Ke d) g tid -∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
        (pctx_rfn Ke x ζm q (inl (PlaceIn w))) tπ d g tid l).
  Proof. intros HK. apply obown_plug_cposs_gho, pctx_cpos_cposs, HK. Qed.

  (** The uniform slice place with the column [Ke] unblocked gives the ghost ownership of the
      leaves of the column, at the mode and depth of the leaves, and takes it back. *)
  Lemma slice_ofty_gho_split_cpos {iv: bool} {o v} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) ζm
      (zs: list (~~𝔄)) q tπ d g tid l :
    pctx_cpos Ke →
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
      (lty_pat (SliceLty (pctx_plug Ke (OfTy ty)))) (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) zs ζm q)
      tπ d g tid l -∗
    ⌜zs = [] ∨ pctx_mode Ke 0 ≤ d⌝ ∗
    ([∗ list] z ∈ zs, ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke z) (pctx_depth Ke d) g tid) ∗
    (([∗ list] z ∈ zs, ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke z) (pctx_depth Ke d) g tid) -∗
      ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
        (lty_pat (SliceLty (pctx_plug Ke (OfTy ty)))) (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) zs ζm q)
        tπ d g tid l).
  Proof.
    iIntros (HK) "H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    set G := λ z, (▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke z) (pctx_depth Ke d) g tid)%I.
    iAssert ([∗ list] j ↦ z; tπj ∈ zs; tπs, ⌜pctx_mode Ke 0 ≤ d⌝ ∗ G z ∗ (G z -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (lty_pat (pctx_plug Ke (OfTy ty)))
          (lty_rfn (pctx_plug Ke (OfTy ty)) z ζm (fcode j ++ q)) tπj d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)))%I
      with "[H]" as "H".
    { iApply (big_sepL2_impl with "H"). iIntros "!>" (j z tπj _ _) "H".
      rewrite lty_rfn_plug lty_pat_plug. cbn [lty_rfn].
      by iApply (obown_plug_cpos_gho with "H"). }
    iDestruct (big_sepL2_sep with "H") as "[Hp H]".
    iDestruct (big_sepL2_sep with "H") as "[Gs Cls]".
    iSplit.
    { destruct zs as [|z0 zs0]; [by iLeft|]. iRight.
      iDestruct (big_sepL2_cons_inv_l with "Hp") as (? ? ?) "[$ _]". }
    iDestruct (big_sepL2_length with "Gs") as %Hlt.
    iEval (rewrite big_sepL2_const_sepL_l) in "Gs". iDestruct "Gs" as "[_ $]". iIntros "Gs".
    iExists tπs. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ z; tπj ∈ zs; tπs, G z)%I with "[Gs]" as "Gs".
    { rewrite big_sepL2_const_sepL_l. by iFrame. }
    iDestruct (big_sepL2_sep with "[$Gs $Cls]") as "B".
    iApply (big_sepL2_impl with "B"). iIntros "!>" (j z tπj _ _) "[G Cl]". by iApply "Cl".
  Qed.

  Lemma lty_wfg_slice_col_unblock_cpos s {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ :
    pctx_cpos Ke →
    lty_wfg s (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) → lty_wfg s (SliceLty (pctx_plug Ke (OfTy ty))).
  Proof.
    intros HK. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
    split_and!; try done.
    - eapply (lty_wfg_plug_change Ke _ (UniqBlocked ty κ)); [done|exact Hw|]. eapply (lty_wfg_leaf _ (UniqBlocked ty κ)); [done|done|].
      by eapply lty_wfg_plug.
    - eapply lty_colok_plug_cpos; [done| |exact Hc]. by intros ? ?.
  Qed.

  Lemma fmap_get_zip_wset {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ys: list (~~𝔄)) (zs: list (~~𝔇 * list fbyte)) :
    pctx_cpos Ke → length zs = length ys →
    pctx_get Ke <$> zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs = fst <$> zs.
  Proof.
    intros HK. revert zs. induction ys as [|y ys IH]; intros [|z zs] Hl; simpl in *; try done; try lia.
    destruct (pctx_cpos_wset Ke y z.1 z.2 [] [] (inl (PlaceIn z.1)) HK) as [-> _]. f_equal. apply IH. lia.
  Qed.

  (** ** The rule *)

  (** The column unblock at the whole referent of a unique borrow of a slice, at a column position
      [Ke] reached by fields of structs and the pointees of boxes ([pctx_cpos]): after [κ], the
      column [Ke] of every element is given back; the leaf of each element at the denotation of
      the refinement of its blocked leaf, as [unblock_tctx_vplace_slice_col], and some bytes
      written into the records of the boxes above the leaf ([pctx_wset]). *)
  Lemma unblock_tctx_vplace_slice_col_cpos {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_cpos Ke → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K x.1 (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x.1) zs) ∧
          ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
            vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hh [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set lt := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set lt' := SliceLty (pctx_plug Ke (OfTy ty)).
    have ? := pctx_cpos_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_col_unblock_cpos _ Ke ty κ); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_cpos_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      rewrite pctx_cpos_ne //. simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    iDestruct (cumulative_time_receipt_sep 1 (pctx_vne K) with "⧗") as "[⧗1 ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1 + 1) with "£") as "[£a £e]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    have Hdl: pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hhm : pctx_hmode K 0 = 0 by apply (pctx_hmode_uend K κu).
    have Hdl1 : 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †κ T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have -> : bkh = [] by apply Hvf; rewrite /place_read.pctx_cfat Hu.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm.
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length (pctx_get K x₀) * syn_bsize 𝔄)
      by exact Hvl.
    iDestruct (slice_col_unblock_bown_cpos Ke 0 ty κ ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKe Hvl'
      with "†κ [] Hb") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U") as "(H2 & %zs & %d' & %g' & %tπ' & (%Hl & %Hd' & %Hg') & #⧖1 & Eqz & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* One receipt of the batch for the credits of the share and of the laters of the boxes, the
       others for the depth. *)
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (pctx_vne K - 1)) with "⧗e") as "⧗e"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗e") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    set ys' := zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x₀) zs.
    set dd := pctx_depth Ke d'. set kb := pctx_mode Ke 0.
    have Hdd : dd ≤ d' by rewrite /dd (pctx_depth_sub Ke); lia.
    iDestruct (slice_ofty_gho_split_cpos Ke 0 ty ζm ys' with "Hb") as "(%Hk & Gs & Hb)"; [done|].
    iDestruct (lc_weaken ((dd + dd * (g' + 2) + (0 + (dd + 1) * (g' + 1)) + 1 + 1) + (kb `min` d'))
      with "£s") as "[£s £k]"; [rewrite /advance_credits; nia|].
    iAssert (|={⊤}=> [∗ list] z ∈ ys', ty.(ty_gho_own) (pctx_get Ke z) dd g' tid)%I
      with "[Gs £k]" as ">Gs".
    { destruct Hk as [He|Hk].
      - iModIntro. rewrite He. done.
      - rewrite Nat.min_l; [|exact Hk]. iEval (rewrite -big_sepL_laterN) in "Gs".
        iApply (lc_fupd_elim_laterN with "£k Gs"). }
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) dd g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, pctx_get K x₀ !! j = Some y → zs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ pctx_vpath K))) π = vπ z.1 π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 (pctx_get K x₀) zs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ pctx_vpath K))) π)
        (λ z π, vπ z.1 π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_wset // big_sepL_fmap. done. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_mono with "Gs"). iIntros (? ? ?) "G". by iApply bi.laterN_intro. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (pctx_vne K + (0 + S d') `max` g').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm (pctx_vpath K)) d' g' Dn tπ'
      with "[%] [//] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      destruct (pctx_cpos_wset Ke y z.1 z.2 ζm (fcode j ++ pctx_vpath K) (inl (PlaceIn z.1)) HKe) as [Hg Hrw].
      rewrite Hg Hrw pctx_cpos_rsv_bset //.
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_swf_c, pctx_cpos_swf_c| |done|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ pctx_vpath K)))). }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { by intros _. }
    { iApply proph_obs_true=> π. rewrite !lty_rfn_sem_sshape //. rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { by rewrite Hcm. }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K x₀ ys', ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      rewrite pctx_get_set // pctx_vrfn_set //. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Ho Hf] /=.
    split; [done|]. split; [|done]. exists zs. split; [done|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.


  (** ** In [Owned] mode, below a box

  At a column position below a box ([pctx_in_region Ke = false]), the bytes of the leaf are in the
  region of that box: the bytes, the marks and the masks of every element do not change, so the
  access to the slice is closed without writing bytes. *)

  Lemma pctx_cpos_bmask_bset {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) y o fb ζm q (r r': prfn 𝔅) n π :
    pctx_cpos Ke → pctx_in_region Ke = false →
    prfn_bmask (pctx_rfn Ke (pctx_bset Ke y o fb) ζm q r') n π = prfn_bmask (pctx_rfn Ke y ζm q r) n π.
  Proof.
    intros HK Hr. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in y, q, n, r, r', HK, Hr |- *; simpl in HK, Hr; try done.
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_rfn pctx_bset prfn_bmask]. rewrite /struct_goffsets papp_sepl papp_sepr /=.
    rewrite !pmap_app /= /fslot. erewrite (IH _ _ _ _ _ HK Hr). done.
  Qed.

  Lemma slice_bmask_col_cpos {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ ζm q (ys: list (~~𝔄))
      (zs: list (~~𝔇 * list fbyte)) n π :
    pctx_cpos Ke → pctx_in_region Ke = false → length zs = length ys →
    prfn_bmask (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) (zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs) ζm q) n π =
      prfn_bmask (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) n π.
  Proof.
    intros HK Hr Hl. cbn [lty_rfn]. rewrite !prfn_bmask_slice /smask. f_equal.
    apply list_eq=> j. rewrite !list_lookup_imap lookup_zip_with.
    destruct (ys !! j) as [y|] eqn:Hy; simpl; [|done].
    destruct (zs !! j) as [z|] eqn:Hz; simpl.
    - f_equal. f_equal. rewrite !lty_rfn_plug. cbn [lty_rfn].
      destruct (pctx_cpos_wset Ke y z.1 z.2 ζm (fcode j ++ q) (inl (PlaceIn z.1)) HK) as [Hg Hw].
      rewrite Hg Hw. apply pctx_cpos_bmask_bset; done.
    - exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hy. lia.
  Qed.

  Lemma elems_tree_same (tπs tπs': list (proph btree)) :
    length tπs' = length tπs →
    (∀ j tπ tπ', tπs !! j = Some tπ → tπs' !! j = Some tπ' → ∀ π,
      bt_bytes (tπ' π) = bt_bytes (tπ π) ∧ bt_marks (tπ' π) = bt_marks (tπ π)) →
    ∀ π, bt_bytes (elems_tree tπs' π) = bt_bytes (elems_tree tπs π) ∧
      bt_marks (elems_tree tπs' π) = bt_marks (elems_tree tπs π).
  Proof.
    intros Hl H π. rewrite !bt_bytes_elems_tree !bt_marks_elems_tree.
    revert tπs' Hl H. induction tπs as [|t ts IH]; intros [|t' ts'] Hl H; simpl in *; try done; try lia.
    destruct (H 0 t t' eq_refl eq_refl π) as [H1 H2].
    destruct (IH ts' ltac:(lia) (λ j, H (S j))) as [H3 H4]. rewrite H1 H2 H3 H4. done.
  Qed.

  Local Notation brfn' Ke y ζm q j := (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))).

  Lemma elems_col_unblock_cpos_own {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      ζm q k (ys: list (~~𝔄)) tπs d g R tid l :
    pctx_cpos Ke → pctx_in_region Ke = false →
    (∀ j, j < length ys → ptr_valid_range (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄)) →
    [†κ] -∗ ⧖R -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ)))
      (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (brfn' Ke y ζm q (k + j))))
      tπ d g tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (~~𝔇 * list fbyte)) d' g' tπs' R',
      ⌜length zs = length ys ∧ length tπs' = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧
        (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R'⌝ ∗ ⧖R' ∗
      ▷ ([∗ list] j ↦ y; z ∈ ys; zs,
        (λ π, place_rfn_den (brfn' Ke y ζm q (k + j)) π) :== (λ π, vπ z.1 π)) ∗
      ⌜∀ j tπ tπ', tπs !! j = Some tπ → tπs' !! j = Some tπ' → ∀ π,
        bt_bytes (tπ' π) = bt_bytes (tπ π) ∧ bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
      [∗ list] j ↦ y; tπ ∈ zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs; tπs',
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty)))
        (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (PlaceIn (pctx_get Ke y))))
        tπ d' g' tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)).
  Proof.
    intros HK Hreg. revert k tπs. induction ys as [|y ys IH]; intros k tπs Hv; iIntros "#† #⧖ H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro.
      iApply guarded_upd_intro. iModIntro. iExists [], d, g, [], R. iFrame "⧖".
      iSplit; [iPureIntro; simpl; lia|]. iSplit; [by iIntros "!>"|]. iSplit; [iPureIntro; by intros ????|done].
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r.
      iMod (elem_col_unblock_cpos_gen with "† H1") as "U1"; [done| |solve_lshape|].
      { have H0 := Hv 0. rewrite Nat.add_0_r in H0. apply H0. simpl. lia. }
      iMod (IH (S k) with "† ⧖ [H]") as "U2".
      { intros j Hj. replace (S k + j) with (k + S j) by lia. apply Hv. simpl. lia. }
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iModIntro. iDestruct (guarded_upd_sep with "U1 U2") as "U".
      iApply (guarded_upd_mono with "[] U").
      iIntros "[(%x1 & %fb1 & %d1 & %g1 & %tπ1 & #⧖1 & Eqz1 & %Ht1 & H1)
        (%zs & %d2 & %g2 & %tπs2 & %R2 & %Hd2 & #⧖2 & Eqz2 & %Ht2 & H2)] !>".
      iExists ((x1, fb1) :: zs), ((d `max` d1) `max` d2), ((g `max` g1) `max` g2), (tπ1 :: tπs2),
        (((m + S d1) `max` g1) `max` R2).
      iSplit; [iPureIntro; simpl; lia|]. iCombine "⧖1 ⧖2" as "$".
      iSplitL "Eqz1 Eqz2".
      { iNext. rewrite big_sepL2_cons Nat.add_0_r. iFrame "Eqz1".
        iApply (big_sepL2_mono with "Eqz2"). intros j y' x' _ _. by rewrite Nat.add_succ_r. }
      iSplit.
      { iPureIntro. intros [|j] tπ' tπ'' Htπ Htπ'; simpl in Htπ, Htπ'.
        - injection Htπ as <-. injection Htπ' as <-. exact (Ht1 Hreg).
        - exact (Ht2 j tπ' tπ'' Htπ Htπ'). }
      cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
      + destruct (pctx_cpos_wset Ke y x1 fb1 ζm (fcode k ++ q) (inl (PlaceIn x1)) HK) as [Hg Hr].
        simpl. rewrite Hg Hr.
        iApply (ltype_bown_owned_depth_mono with "H1"); lia.
      + iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". rewrite Nat.add_succ_r.
        iApply (ltype_bown_owned_depth_mono with "H"); lia.
  Qed.

  Lemma slice_col_unblock_cpos_own {iv: bool} {o v} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m
      (ty: type 𝔇) κ ζm (ys: list (~~𝔄)) q tπ d g R tid l :
    pctx_cpos Ke → pctx_in_region Ke = false → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    [†κ] -∗ ⧖R -∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) m
      (lty_pat (SliceLty (pctx_plug Ke (UniqBlocked ty κ))))
      (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) tπ d g tid l ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (~~𝔇 * list fbyte)) d' g' tπ' R',
      ⌜length zs = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧ (d' ≤ d ∨ m + S d' ≤ R') ∧
        g' ≤ g `max` R'⌝ ∗ ⧖R' ∗
      ▷ ([∗ list] j ↦ y; z ∈ ys; zs,
        (λ π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π) :==
        (λ π, vπ z.1 π)) ∗
      ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π) ∧ bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
      ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
        (lty_pat (SliceLty (pctx_plug Ke (OfTy ty))))
        (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) (zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs) ζm q)
        tπ' d' g' tid l).
  Proof.
    iIntros (HK Hreg Hl) "#† #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    iDestruct (big_sepL2_length with "H") as %Hlt.
    have Hv : ∀ j, j < length ys → ptr_valid_range (l +ₗ ((0 + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
    { intros j Hj. apply (ptr_valid_range_shift _ _ _ _ Hl). simpl. nia. }
    iMod (elems_col_unblock_cpos_own Ke m ty κ ζm q 0 ys tπs with "† ⧖ [H]") as "U"; [done|done|exact Hv| |].
    { iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
      rewrite lty_rfn_plug lty_pat_plug. iExact "H". }
    iModIntro. iApply (guarded_upd_mono with "[] U").
    iIntros "(%zs & %d' & %g' & %tπs' & %R' & (%Hl' & %Hlt' & %Hd) & ⧖' & Eqz & %Hts & H) !>".
    iExists zs, d', g', (elems_tree tπs'), R'. iFrame "⧖' Eqz". iSplit; [done|]. iSplit.
    { iPureIntro. intros π. rewrite Ht. apply elems_tree_same; [lia|done]. }
    iExists tπs'. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
    rewrite lty_rfn_plug lty_pat_plug. iExact "H".
  Qed.

  (** The column unblock in [Owned] mode at a column position below a box ([pctx_cpos Ke],
      [pctx_in_region Ke = false]; e.g. [*b[i].0] for [b: Box<[(Box<u64>, u64)]>]), at a slice
      reached from the root by any steps without a unique borrow after the last pointer
      ([pctx_ltail K]): as [unblock_tctx_vplace_slice_col_cpos]; the bytes of the slice do not
      change (those of the leaves are in the regions of the boxes). *)
  Lemma unblock_tctx_vplace_slice_col_cpos_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_cpos Ke → pctx_in_region Ke = false → pctx_hnsl K → pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K x.1 (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x.1) zs) ∧
          ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
            vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hreg Hh Hlt Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_ltail_uend K Hlt.
    set lt := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set lt' := SliceLty (pctx_plug Ke (OfTy ty)).
    have ? := pctx_cpos_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_col_unblock_cpos _ Ke ty κ); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_cpos_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      rewrite pctx_cpos_ne //. simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    have Hhn': pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    set mh := pctx_hmode K 0. set ne := pctx_vne K.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †κ T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    (* The credits for the access: none below no unique borrow, otherwise from one receipt. *)
    iAssert (|={⊤}=> £(pctx_vacc_cred K D) ∗ ⧗1 ∗ ⧗(ne - 1))%I with "[⧗]" as ">(£a & ⧗b & ⧗e)".
    { destruct ne as [|ne'] eqn:Hne.
      - rewrite /pctx_vacc_cred (pctx_vne_ulfts K Hne). iMod lc_zero as "$". iFrame "⧗".
        iMod cumulative_time_receipt_0 as "$". done.
      - iDestruct (cumulative_time_receipt_sep 1 (S ne') with "⧗") as "[⧗a ⧗]".
        iDestruct (cumulative_time_receipt_sep 1 ne' with "⧗") as "[$ ⧗e]".
        iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖0") as "[_ £]";
          [solve_ndisj|].
        iModIntro. iSplitL "£".
        + iApply (lc_weaken with "£"). have := pctx_vacc_cred_le K D.
          rewrite /advance_credits. nia.
        + iApply (cumulative_time_receipt_mono with "⧗e"). lia. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_xbacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [done|done|solve_ndisj|exact Hpm|solve_lshape|..].
    { intros _ Hx. by rewrite (pctx_ltail_xseen K Hlt) in Hx. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "Hb".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    set ys := pctx_get K x₀. set q := pctx_vpath K.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length ys * syn_bsize 𝔄) by exact Hvl.
    have Hmd : mh ≤ pctx_dlev K by have := pctx_hmode_le K 0; lia.
    iEval (cbn [hole_bown]) in "Hb".
    iDestruct (slice_col_unblock_cpos_own Ke mh ty κ ζm ys q tπh dh gh D tid _ HKe Hreg Hvl' with "†κ ⧖0 Hb")
      as "U".
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U")
      as "(H2 & %zs & %d' & %g' & %tπ' & %R' & (%Hl & %Hd' & %Hg' & %HR & %Hdd & %Hgg) & #⧖1 & Eqz & %Hsame & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    (* One receipt for the credits of the laters and of the share, the others for the depth. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]"; [solve_ndisj|].
    set ys' := zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs.
    set dd := pctx_depth Ke d'. set kb := pctx_mode Ke 0.
    have Hdd' : dd ≤ d' by rewrite /dd (pctx_depth_sub Ke); lia.
    iDestruct (lc_weaken ((mh + (kb `min` d')) + 1 + (dd + dd * (g' + 2) + (0 + (dd + 1) * (g' + 1)) + 1 + 1))
      with "£") as "[[£m £e] £s]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    iDestruct (slice_ofty_gho_split_cpos Ke mh ty ζm ys' with "Hb") as "(%Hk & Gs & Hb)"; [done|].
    iAssert (|={⊤}=> [∗ list] z ∈ ys', ty.(ty_gho_own) (pctx_get Ke z) dd g' tid)%I
      with "[Gs £m]" as ">Gs".
    { destruct Hk as [He|Hk].
      - iModIntro. rewrite He. done.
      - rewrite Nat.min_l; [|exact Hk]. rewrite (pctx_mode_add Ke mh) -/kb.
        iEval (rewrite -big_sepL_laterN) in "Gs". iApply (lc_fupd_elim_laterN with "£m Gs"). }
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) dd g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, ys !! j = Some y → zs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π = vπ z.1 π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 ys zs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π)
        (λ z π, vπ z.1 π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_wset // big_sepL_fmap. done. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_mono with "Gs"). iIntros (? ? ?) "G". by iApply bi.laterN_intro. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (ne - 1 + S R').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm q) d' g' Dn [] 1%Qp True%I None tπ'
      with "[%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [] [Hb]") as "(Own & H1 & _)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      destruct (pctx_cpos_wset Ke y z.1 z.2 ζm (fcode j ++ pctx_vpath K) (inl (PlaceIn z.1)) HKe) as [Hg Hrw].
      rewrite Hg Hrw pctx_cpos_rsv_bset //.
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_swf_c, pctx_cpos_swf_c| |first [done|intros ? ?; set_solver]|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ pctx_vpath K)))). }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { split; [|left; by apply pctx_ltail_uexcl]. split.
      - right. split; [done|]. split.
        + intros π. by destruct (Hsame π).
        + intros π. subst lt lt'. by apply slice_bmask_col_cpos.
      - intros π. rewrite /hole_rpin_at (proj2 (Hsame π)). apply rmarks_keep_refl. }
    { intros Hx. by rewrite (pctx_ltail_xseen K Hlt) in Hx. }
    { iApply proph_obs_true=> π. rewrite !lty_rfn_sem_sshape //. rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown]. iExact "Hb". }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K x₀ ys', ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      rewrite pctx_get_set // pctx_vrfn_set //. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Ho Hf] /=.
    split; [done|]. split; [|done]. exists zs. split; [done|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.

End slice_unblock_box.
