(** * Column unblock through enums at any variant in [Owned] mode

The column unblock of [slice_enum_unblock.v] (a column inside the payload of the variant [j] of
the enums at a column position [Ke] of every element, [SumAnyLty]) for a uniform slice place that
is the whole pointee of a box, the unsized tail of a struct there, or a part of a split slice
place there ([pctx_box_tail]), as [unblock_tctx_vplace_slice_col_own] does for the fields of
structs. The position of the column, [Ke], then [PSum j], then [Kc], is reached by the fields of
structs ([pctx_fields Ke], [pctx_fields Kc]). The bytes recorded for the slice in the box get the
final bytes of the blocked leaf of every element at variant [j] at its column; the other elements
keep their bytes ([vplace_scol_finb]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_enum_unblock.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pctx_acc place_own slice_unblock_place
  slice_unblock_own slice_unblock_box place_sum place_sum_any slice_union_unblock_own slice_absorb_dep_own.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_enum_unblock_own.
  Context `{!typeG Σ}.

  (** ** One element: the leaf at a column position in the region of the element *)

  Lemma pctx_cposs_umsep {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q : pctx_cposs K → pctx_umsep K x ζm q.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH|𝔅 𝔄l EL tyl i w K IH| | | | | | | | | | |]
      in x, q |- *; simpl; try done; intros H; try (apply andb_True in H as [_ H]); by apply IH.
  Qed.

  (** The inheritance of the blocked leaf at a column position [Ke] through the fields of structs
      and the payloads of sums, without a box ([pctx_in_region Ke]), gives back its bytes [fbs]
      and, at the lifetime of [ty], the leaf at a value [x']; the tree of the element changes at
      the leaf only, to [fbs]. The old bytes of the leaf are [bπ] (pinned by a prophetic
      refinement), and the denotation of the refinement and [bπ] are those of [x'] and [fbs]. *)
  Lemma elem_col_unblock_cposs_own {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      y ζm q lr tπ d g tid l :
    pctx_cposs Ke → pctx_in_region Ke = true → ptr_valid_range l (syn_bsize 𝔄) →
    prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    ∃ bπ: proph (list fbyte), ⌜place_rfn_bpin lr bπ⌝ ∗
      ⌜∀ π, list_inserts (pctx_hole_offset Ke y) (bπ π) (bt_bytes (tπ π)) = bt_bytes (tπ π) ∧
        length (bπ π) = syn_bsize 𝔇 ∧ length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ x' fbs d1 g1 tπ', ⧖((m + S d1) `max` g1) ∗
        ▷ ((λ π, (place_rfn_den lr π, bπ π)) :== (λ π, (vπ x' π, fbs))) ∗
        ⌜length fbs = syn_bsize 𝔇 ∧ ∀ π,
          bt_bytes (tπ' π) = list_inserts (pctx_hole_offset Ke y) fbs (bt_bytes (tπ π)) ∧
          bt_marks (tπ' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
            (bt_marks (tπ π))⌝ ∗
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
          (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q (inl (PlaceIn x')))
          tπ' (d `max` d1) (g `max` g1) tid l).
  Proof.
    intros HK Hreg Hl Hsh. have ? := pctx_cposs_noref Ke HK. have ? := pctx_cposs_swf_c Ke HK.
    iIntros "#† N".
    have Hlv : ptr_valid_range l (syn_vbsize (prfn_wit (pctx_rfn Ke y ζm q (inl lr)))).
    { rewrite syn_vbsize_sized //; try apply sized. }
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_len (iv:=iv) (o:=true) (bk:=[]) false false
      (pctx_plug Ke (UniqBlocked ty κ)) m _ (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l Hlv) with "N")
      as "[N %Hlen0]".
    have Hpmx : prfn_pmeta (inl lr) = syn_pmeta (pctx_get Ke y).
    { apply prfn_pmeta_syn_sized. apply sized. }
    have Hly : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    iDestruct (ltype_obown_gplug_open Ke [] false (UniqBlocked ty κ) m (lty_pat (UniqBlocked ty κ)) (inl lr)
      y ζm q tπ d g tid l Hsh Hpmx Hly with "N") as (tπh bkh) "(H & Fr & %Hlh)".
    iDestruct (bi.persistent_entails_r _ _ (pctx_cposs_frame_bk Ke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HK)
      with "Fr") as "[Fr ->]".
    iDestruct (pctx_obgown_self Ke with "[%] Fr") as %Hself; [exact Hpmx|].
    iEval (rewrite (ltype_obownb_unfat (𝔄:=𝔇) [] false (pctx_hfat Ke false)); [|done]) in "H".
    iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb) in "H".
    iDestruct "H" as (bπ Htπh) "(_ & _ & %Hbl & %Hpin & Inh)".
    iMod (fupd_mask_mono with "(Inh †)") as (fv fbs) "[B U]"; [done|].
    iModIntro. iExists bπ. iSplit; [done|]. iSplit.
    { iPureIntro. intros π. destruct (Hself (Is_true_true_2 _ Hreg) π) as [_ Hs]. rewrite Htπh /= in Hs.
      split_and!; [done|done|]. rewrite Hlen0 syn_vbsize_sized //; try apply sized. }
    iApply (guarded_upd_mono with "[B Fr] U").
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
    iSplitL "Eqz"; [by iApply place_rfn_brel_eqz|].
    iSplit.
    { iPureIntro. split; [done|]. intros π. rewrite (Hb π) (Hmk π) Hreg.
      by rewrite bt_marks_leaf Hlf pctx_rmk_none. }
    iDestruct (pctx_cposs_frame_xh Ke _ _ _ _ _ _ _ _ _ _ _ _ _ (lty_xexcl (OfTy ty)) with "Fr") as "Fr";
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

  Lemma pctx_fields_region_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_fields K1 → pctx_in_region (pctx_app K1 K2) = pctx_in_region K2.
  Proof.
    induction K1; simpl; try done; intros H; try (apply andb_True in H as [_ H]); by apply IHK1.
  Qed.

  (** The mask of an element whose leaf at a column position [Ke] through the fields of structs
      and the payloads of sums, without a box, has the refinement [lr]: the mask of [lr] at its
      offset in the mask of the element with an unblocked leaf. *)
  Lemma elem_bmask_leaf_cposs {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) y ζm q (lr: place_rfn 𝔇) l π :
    pctx_cposs Ke → pctx_in_region Ke = true → pctx_in Ke y → ptr_valid_range l (syn_bsize 𝔄) →
    prfn_bmask (pctx_rfn Ke y ζm q (inl lr)) (syn_bsize 𝔄) π =
      list_inserts (pctx_hole_offset Ke y) (place_rfn_bmask lr (syn_bsize 𝔇) π)
        (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π).
  Proof.
    intros HK Hreg0 Hin Hl.
    have Hl' : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    have Hreg : pctx_in_region Ke by rewrite Hreg0.
    have [Hsw Htp] := pctx_cposs_swf_c Ke HK.
    destruct (pctx_hfits_valid Ke y ζm q l Hreg Hin Hsw Htp Hl') as (Hf & Hb & Hs).
    have Hpm : prfn_pmeta (inl (PlaceIn (pctx_get Ke y))) = syn_pmeta (pctx_get Ke y).
    { apply (prfn_pmeta_inl (PlaceIn (pctx_get Ke y))). }
    have Hpm' : prfn_pmeta (inl lr) = prfn_pmeta (inl (PlaceIn (pctx_get Ke y))).
    { apply prfn_pmeta_eq_sized. apply sized. }
    rewrite -Hpm in Hf Hs.
    rewrite (prfn_bmask_plug Ke y ζm q _ _ (syn_bsize 𝔄) π Hreg Hin Hsw Htp Hf Hpm' Hpm
      (pctx_cposs_umsep Ke y ζm q HK)).
    rewrite (syn_vbsize_sized y) in Hs Hb; [|apply sized..].
    rewrite (syn_vbsize_sized (pctx_get Ke y)) in Hs Hb; [|apply sized..].
    rewrite Hs prfn_bmask_inl. done.
  Qed.

  Section sumany_own.
    Context {𝔄 𝔇 𝔅l} (EL: enum_layout) (Ke: pctx (enumₛ EL 𝔅l) 𝔄) (lts: hlist lty 𝔅l)
      (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) (κ: lft).

    Local Notation lts' := (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))).
    Local Notation ltS := (pctx_plug Ke (SumAnyLty EL lts)).
    Local Notation ltS' := (pctx_plug Ke (SumAnyLty EL lts')).
    Local Notation Kf w := (pctx_app Ke (PSum EL (sumany_tyl lts) j w Kc)).
    Local Notation wsetf := (sumany_col_wset EL Ke (sumany_tyl lts) j Kc).
    Local Notation brfn ζm q a := (blk_rfn (pctx_get Kc a) ζm (pctx_path Kc (false :: pctx_path Ke q))).
    (** The final value and the old bytes of the blocked leaf of an element, if at variant [j],
        and the value and the bytes given back. *)
    Local Notation SF c ζm q y := (λ π, (λ a, (place_rfn_den (brfn ζm q a) π, c π)) <$>
      psum_proj j (pctx_get Ke y)).
    Local Notation SV z := (λ π, (λ z': ~~𝔇 * list fbyte, (vπ z'.1 π, z'.2)) <$> z).
    Local Notation zfb z := (default [] (snd <$> (z: option (~~𝔇 * list fbyte)))).

    (** The offset of the leaf at [Kc] of the payload of an element at variant [j]. *)
    Definition sumany_col_off (y: ~~𝔄) : nat :=
      match psum_proj j (pctx_get Ke y) with
      | Some a => pctx_hole_offset (Kf a) y
      | None => 0
      end.

    Lemma pctx_fields_kf a : pctx_fields Ke → pctx_fields Kc →
      pctx_cposs (Kf a) ∧ pctx_in_region (Kf a) = true.
    Proof.
      intros HK HKc. rewrite pctx_cposs_app /= pctx_fields_region_app //=. split.
      - apply andb_True. split; by apply pctx_cpos_cposs, pctx_fields_cpos.
      - by apply pctx_fields_region.
    Qed.

    (** ** One element *)

    Lemma elem_col_unblock_sumany_own {iv: bool} `{!Sized 𝔄} `{!Sized 𝔇} m y ζm q tπ d g R tid l :
      pctx_fields Ke → pctx_fields Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true → ptr_valid_range l (syn_bsize 𝔄) →
      [†κ] -∗ ⧖R -∗
      ltype_obownb [] true false false iv ltS' m (lty_pat ltS') (lty_rfn ltS' y ζm q) tπ d g tid l ={lazyB}=∗
      ∃ c: proph (list fbyte), ⌜∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝ ∗
        ⌜∀ a, psum_proj j (pctx_get Ke y) = Some a → place_rfn_bpin (brfn ζm q a) c ∧ ∀ π,
          list_inserts (pctx_hole_offset (Kf a) y) (c π) (bt_bytes (tπ π)) = bt_bytes (tπ π) ∧
          length (c π) = syn_bsize 𝔇⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ (z: option (~~𝔇 * list fbyte)) d' g' R' tπ',
        ⌜d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧ (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R' ∧
          (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))⌝ ∗ ⧖R' ∗
        ▷ (SF c ζm q y :== SV z) ∗
        ⌜(∀ z', z = Some z' → length z'.2 = syn_bsize 𝔇) ∧ ∀ π,
          bt_bytes (tπ' π) = list_inserts (sumany_col_off y) (zfb z) (bt_bytes (tπ π)) ∧
          bt_marks (tπ' π) = list_inserts (sumany_col_off y) (replicate (length (zfb z)) None)
            (bt_marks (tπ π))⌝ ∗
        ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS (wsetf y z) ζm q) tπ' d' g' tid l).
    Proof.
      intros HK HKc Hj Hc Hl. iIntros "#† #⧖ H".
      have HKp := pctx_fields_cpos Ke HK. have HKcp := pctx_fields_cpos Kc HKc.
      have Hlv : ptr_valid_range l (syn_vbsize (prfn_wit (lty_rfn ltS' y ζm q))).
      { rewrite syn_vbsize_sized //; try apply sized. }
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_len (iv:=iv) (o:=true) (bk:=[]) false false
        ltS' m _ (lty_rfn ltS' y ζm q) tπ d g tid l Hlv) with "H") as "[H %Hlen0]".
      have Hlen : ∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔄.
      { intros π. rewrite Hlen0 syn_vbsize_sized //; try apply sized. }
      rewrite /sumany_col_off.
      destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; last first.
      { iModIntro. iExists (λ _, []). iSplit; [done|]. iSplit; [by iPureIntro; intros ? [=]|].
        iApply guarded_upd_intro. iModIntro. iExists None, d, g, R, tπ. iFrame "⧖".
        iSplit; [iPureIntro; split_and!; [lia|lia|lia|lia|lia|split; intros [? [=]]]|].
        iSplitR; [iNext; rewrite ?Ea; iApply proph_eqz_refl|].
        iSplit; [iPureIntro; split; [by intros ? [=]|done]|].
        rewrite /sumany_col_wset. cbn beta iota.
        by rewrite (obown_sumany_set_other EL Ke j m lts (pctx_plug Kc (UniqBlocked ty κ)) y ζm q tπ d g tid l HKp Ea). }
      have Hcu := colok_comp_ub EL lts j Kc ty κ Hc. have Hco := colok_comp_ofty EL lts j Kc ty κ HKcp Hc.
      iEval (rewrite (obown_sumany_at EL Ke lts j Kc m lts' (UniqBlocked ty κ) a y a ζm q tπ d g tid l HKp
        ltac:(by rewrite hlookup_hlist_set) Ea (lty_colok_no_open _ _ Hcu))) in "H".
      iEval (cbn [lty_rfn]) in "H".
      destruct (pctx_fields_kf a HK HKc) as [HKf HKr].
      iMod (elem_col_unblock_cposs_own (Kf a) m ty κ y ζm q with "† H") as (bπ Hpin Hs) "U";
        [done|done|done|solve_lshape|].
      iModIntro. iExists bπ. iSplit; [done|]. iSplit.
      { iPureIntro. intros a' [= <-]. split; [done|]. intros π. by destruct (Hs π) as (? & ? & _). }
      iApply (guarded_upd_mono with "[] U").
      iIntros "(%x' & %fbs & %d1 & %g1 & %tπ' & #⧖' & Eqz & %Ht & H) !>".
      iExists (Some (x', fbs)), (d `max` d1), (g `max` g1), (R `max` ((m + S d1) `max` g1)), tπ'.
      iSplit. { iPureIntro. split_and!; [lia|lia|lia|lia|lia|]. split; intros _; by eexists. }
      iSplit. { by iCombine "⧖ ⧖'" as "⧖2". }
      iSplitL "Eqz".
      { iNext. iDestruct (proph_eqz_constr (λ a, Some a) (default (vπ x' inhabitant, fbs)) with "Eqz") as "Eqz";
          [done|]. iExact "Eqz". }
      iSplit.
      { iPureIntro. destruct Ht as [Hlf Ht]. split; [by intros ? [= <-]|]. simpl. rewrite Hlf. exact Ht. }
      destruct (sumany_col_wset_some EL Ke lts j Kc y a (x', fbs) ζm q (inl (PlaceIn x')) HKp HKcp Ea)
        as (b & Eb & Hb & Hrf).
      rewrite (obown_sumany_at EL Ke lts j Kc m lts (OfTy ty) a _ b ζm q _ _ _ tid l HKp Hj Eb (lty_colok_no_open _ _ Hco)).
      cbn [lty_rfn]. rewrite Hb Hrf /=.
      iApply (ltype_bown_owned_depth_mono with "H"); lia.
    Qed.

    (** ** The elements and the node *)

    (** The elements at the offsets [k + i]; [cs !!! i] are the old bytes of the leaf of the
        element [i] (if at variant [j]). *)
    Lemma elems_col_unblock_sumany_own {iv: bool} `{!Sized 𝔄} `{!Sized 𝔇} m ζm q k (ys: list (~~𝔄)) tπs d g
        R tid l :
      pctx_fields Ke → pctx_fields Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true →
      (∀ i, i < length ys → ptr_valid_range (l +ₗ ((k + i) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄)) →
      [†κ] -∗ ⧖R -∗
      ([∗ list] i ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv ltS' m (lty_pat ltS')
        (lty_rfn ltS' y ζm (fcode (k + i) ++ q)) tπ d g tid (l +ₗ ((k + i) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
      ∃ cs: list (proph (list fbyte)), ⌜length cs = length ys ∧ length tπs = length ys⌝ ∗
        ⌜∀ i y tπ c, ys !! i = Some y → tπs !! i = Some tπ → cs !! i = Some c →
          (∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔄) ∧
          ∀ a, psum_proj j (pctx_get Ke y) = Some a → place_rfn_bpin (brfn ζm (fcode (k + i) ++ q) a) c ∧
            ∀ π, list_inserts (pctx_hole_offset (Kf a) y) (c π) (bt_bytes (tπ π)) = bt_bytes (tπ π) ∧
              length (c π) = syn_bsize 𝔇⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (option (~~𝔇 * list fbyte))) d' g' R' tπs',
        ⌜length zs = length ys ∧ length tπs' = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧
          (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R' ∧
          ∀ i y z, ys !! i = Some y → zs !! i = Some z → (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))⌝ ∗
        ⧖R' ∗
        ▷ ([∗ list] i ↦ y; z ∈ ys; zs, SF (cs !!! i) ζm (fcode (k + i) ++ q) y :== SV z) ∗
        ⌜∀ i y z tπ tπ', ys !! i = Some y → zs !! i = Some z → tπs !! i = Some tπ → tπs' !! i = Some tπ' →
          (∀ z', z = Some z' → length z'.2 = syn_bsize 𝔇) ∧ ∀ π,
          bt_bytes (tπ' π) = list_inserts (sumany_col_off y) (zfb z) (bt_bytes (tπ π)) ∧
          bt_marks (tπ' π) = list_inserts (sumany_col_off y) (replicate (length (zfb z)) None)
            (bt_marks (tπ π))⌝ ∗
        [∗ list] i ↦ y; tπ ∈ zip_with wsetf ys zs; tπs',
          ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS y ζm (fcode (k + i) ++ q))
            tπ d' g' tid (l +ₗ ((k + i) * syn_bsize 𝔄)%nat)).
    Proof.
      intros HK HKc Hj Hc. revert k tπs. induction ys as [|y ys IH]; intros k tπs Hv; iIntros "#† #⧖ H".
      - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro. iExists [].
        iSplit; [done|]. iSplit; [iPureIntro; by intros ????|].
        iApply guarded_upd_intro. iModIntro. iExists [], d, g, R, []. iFrame "⧖".
        iSplit; [iPureIntro; split_and!; [done|done|done|done|done|lia|lia|]; by intros ?? ? []|].
        iSplit; [by iIntros "!>"|]. iSplit; [iPureIntro; by intros ??????|done].
      - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
        rewrite Nat.add_0_r.
        iMod (elem_col_unblock_sumany_own with "† ⧖ H1") as (c1 Hl1 Hc1) "U1"; [done..| |].
        { have H0 := Hv 0. rewrite Nat.add_0_r in H0. apply H0. simpl. lia. }
        iMod (IH (S k) with "† ⧖ [H]") as (cs [Hcl Htl] Hcs) "U2".
        { intros i Hi. replace (S k + i) with (k + S i) by lia. apply Hv. simpl. lia. }
        { iApply (big_sepL2_mono with "H"). intros i y' tπ' _ _. by rewrite Nat.add_succ_r. }
        iModIntro. iExists (c1 :: cs). iSplit; [iPureIntro; simpl; lia|].
        iSplit.
        { iPureIntro. intros [|i] y' tπ' c Hy Htπ Hc'; simpl in Hy, Htπ, Hc'.
          - injection Hy as <-. injection Htπ as <-. injection Hc' as <-. rewrite Nat.add_0_r. by split.
          - replace (k + S i) with (S k + i) by lia. by apply (Hcs i y' tπ' c). }
        iDestruct (guarded_upd_sep with "U1 U2") as "U".
        iApply (guarded_upd_mono with "[] U").
        iIntros "[(%z1 & %d1 & %g1 & %R1 & %tπ1 & %Hd1 & #⧖1 & Eqz1 & %Ht1 & H1)
          (%zs & %d2 & %g2 & %R2 & %tπs2 & %Hd2 & #⧖2 & Eqz2 & %Ht2 & H2)] !>".
        iExists (z1 :: zs), (d1 `max` d2), (g1 `max` g2), (R1 `max` R2), (tπ1 :: tπs2).
        iSplit.
        { iPureIntro. destruct Hd1 as (? & ? & ? & ? & ? & Hz1). destruct Hd2 as (? & ? & ? & ? & ? & ? & ? & Hzs).
          split_and!; [simpl; lia|simpl; lia|lia|lia|lia|lia|lia|].
          intros [|i] y' z' Hy' Hz'; simpl in Hy', Hz'; [by simplify_eq|]. by apply (Hzs i). }
        iCombine "⧖1 ⧖2" as "⧖3".
        iSplit; [done|].
        iSplitL "Eqz1 Eqz2".
        { iNext. rewrite big_sepL2_cons Nat.add_0_r. iFrame "Eqz1".
          iApply (big_sepL2_mono with "Eqz2"). intros i y' x' _ _. by rewrite Nat.add_succ_r. }
        iSplit.
        { iPureIntro. intros [|i] y' z tπ' tπ'' Hy Hz Htπ Htπ'; simpl in Hy, Hz, Htπ, Htπ'.
          - injection Hy as <-. injection Hz as <-. injection Htπ as <-. injection Htπ' as <-. exact Ht1.
          - exact (Ht2 i y' z tπ' tπ'' Hy Hz Htπ Htπ'). }
        cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
        + iApply (ltype_bown_owned_depth_mono with "H1"); lia.
        + iApply (big_sepL2_mono with "H2"). iIntros (i y' tπ' _ _) "H". rewrite Nat.add_succ_r.
          iApply (ltype_bown_owned_depth_mono with "H"); lia.
    Qed.

    (** The node: the old trees of the elements [tπs] and the new ones [tπs']. *)
    Lemma slice_col_unblock_sumany_own {iv: bool} {o v} `{!Sized 𝔄} `{!Sized 𝔇} m ζm (ys: list (~~𝔄)) q
        tπ d g R tid l :
      pctx_fields Ke → pctx_fields Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true → ptr_valid_range l (length ys * syn_bsize 𝔄) →
      [†κ] -∗ ⧖R -∗
      ltype_obownb [] o false v iv (SliceLty ltS') m (lty_pat (SliceLty ltS'))
        (lty_rfn (SliceLty ltS') ys ζm q) tπ d g tid l ={lazyB}=∗
      ∃ (cs: list (proph (list fbyte))) tπs, ⌜length cs = length ys ∧ length tπs = length ys⌝ ∗
        ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
        ⌜∀ i y tπi c, ys !! i = Some y → tπs !! i = Some tπi → cs !! i = Some c →
          (∀ π, length (bt_bytes (tπi π)) = syn_bsize 𝔄) ∧
          ∀ a, psum_proj j (pctx_get Ke y) = Some a → place_rfn_bpin (brfn ζm (fcode i ++ q) a) c ∧
            ∀ π, list_inserts (pctx_hole_offset (Kf a) y) (c π) (bt_bytes (tπi π)) = bt_bytes (tπi π) ∧
              length (c π) = syn_bsize 𝔇⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (option (~~𝔇 * list fbyte))) d' g' R' tπs',
        ⌜length zs = length ys ∧ length tπs' = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧
          (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R' ∧
          ∀ i y z, ys !! i = Some y → zs !! i = Some z → (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))⌝ ∗
        ⧖R' ∗
        ▷ ([∗ list] i ↦ y; z ∈ ys; zs, SF (cs !!! i) ζm (fcode i ++ q) y :== SV z) ∗
        ⌜∀ i y z tπi tπi', ys !! i = Some y → zs !! i = Some z → tπs !! i = Some tπi → tπs' !! i = Some tπi' →
          (∀ z', z = Some z' → length z'.2 = syn_bsize 𝔇) ∧ ∀ π,
          bt_bytes (tπi' π) = list_inserts (sumany_col_off y) (zfb z) (bt_bytes (tπi π)) ∧
          bt_marks (tπi' π) = list_inserts (sumany_col_off y) (replicate (length (zfb z)) None)
            (bt_marks (tπi π))⌝ ∗
        ltype_obownb [] o false v iv (SliceLty ltS) m (lty_pat (SliceLty ltS))
          (lty_rfn (SliceLty ltS) (zip_with wsetf ys zs) ζm q) (elems_tree tπs') d' g' tid l).
    Proof.
      iIntros (HK HKc Hj Hc Hl) "#† #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
      rewrite /slice_bnode /elems_bnode /pat_nth /=.
      iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
      have Hv : ∀ i, i < length ys → ptr_valid_range (l +ₗ ((0 + i) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { intros i Hi. apply (ptr_valid_range_shift _ _ _ _ Hl). simpl. nia. }
      iMod (elems_col_unblock_sumany_own m ζm q 0 ys tπs with "† ⧖ H") as (cs Hcl Hcs) "U"; [done..|].
      iModIntro. iExists cs, tπs. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
      iApply (guarded_upd_mono with "[] U").
      iIntros "(%zs & %d' & %g' & %R' & %tπs' & %Hl' & ⧖' & Eqz & %Hts & H) !>".
      iExists zs, d', g', R', tπs'. iFrame "⧖' Eqz". iSplit; [done|]. iSplit; [done|].
      iExists tπs'. iSplit; [done|]. rewrite big_sepL2_imap_l'. iExact "H".
    Qed.

    (** ** Masks *)

    (** The mask of the blocked leaf of an element at variant [j], and the mask of the element
        with an unblocked leaf there; at another variant, nothing and the mask of the element. *)
    Definition sumany_col_lo ζm q (y: ~~𝔄) π : list (option fbyte) :=
      match psum_proj j (pctx_get Ke y) with
      | Some a => place_rfn_bmask (brfn ζm q a) (syn_bsize 𝔇) π
      | None => []
      end.
    Definition sumany_col_m0 ζm q (y: ~~𝔄) π : list (option fbyte) :=
      match psum_proj j (pctx_get Ke y) with
      | Some a => prfn_bmask (pctx_rfn (Kf a) y ζm q (inl (PlaceIn (pctx_get Kc a)))) (syn_bsize 𝔄) π
      | None => prfn_bmask (lty_rfn ltS' y ζm q) (syn_bsize 𝔄) π
      end.

    Lemma pctx_get_kf y a : psum_proj j (pctx_get Ke y) = Some a → pctx_get (Kf a) y = pctx_get Kc a.
    Proof. intros Ea. rewrite pctx_get_app /=. rewrite /psum_proj_or Ea. done. Qed.

    Lemma pctx_in_kf y a : pctx_fields Ke → pctx_fields Kc → psum_proj j (pctx_get Ke y) = Some a →
      pctx_in (Kf a) y.
    Proof.
      intros HK HKc Ea. apply pctx_cpos_in_app; [by apply pctx_fields_cpos|]. simpl. rewrite Ea.
      by apply pctx_cpos_in, pctx_fields_cpos.
    Qed.

    Lemma elem_bmask_sumany_old `{!Sized 𝔄} `{!Sized 𝔇} y ζm q π l :
      pctx_fields Ke → pctx_fields Kc → ptr_valid_range l (syn_bsize 𝔄) →
      length (sumany_col_m0 ζm q y π) = syn_bsize 𝔄 ∧
      prfn_bmask (lty_rfn ltS' y ζm q) (syn_bsize 𝔄) π =
        list_inserts (sumany_col_off y) (sumany_col_lo ζm q y π) (sumany_col_m0 ζm q y π).
    Proof.
      intros HK HKc Hl. rewrite /sumany_col_off /sumany_col_lo /sumany_col_m0.
      destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; [|split; [apply length_prfn_bmask|done]].
      split; [apply length_prfn_bmask|].
      rewrite (lty_rfn_sumany_at EL Ke lts j Kc lts' (UniqBlocked ty κ) a y a ζm q (hlookup_hlist_set _ _ _) Ea).
      cbn [lty_rfn]. destruct (pctx_fields_kf a HK HKc) as [HKf HKr].
      rewrite (elem_bmask_leaf_cposs (Kf a) y ζm q _ l π HKf HKr (pctx_in_kf y a HK HKc Ea) Hl).
      by rewrite (pctx_get_kf y a Ea).
    Qed.

    Lemma elem_bmask_sumany_new `{!Sized 𝔄} `{!Sized 𝔇} y z ζm q π l :
      pctx_fields Ke → pctx_fields Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y))) →
      (∀ z', z = Some z' → length z'.2 = syn_bsize 𝔇) → ptr_valid_range l (syn_bsize 𝔄) →
      prfn_bmask (lty_rfn ltS (wsetf y z) ζm q) (syn_bsize 𝔄) π =
        list_inserts (sumany_col_off y) (replicate (length (zfb z)) None) (sumany_col_m0 ζm q y π).
    Proof.
      intros HK HKc Hj Hz Hlz Hl. have HKp := pctx_fields_cpos Ke HK. have HKcp := pctx_fields_cpos Kc HKc.
      rewrite /sumany_col_off /sumany_col_m0.
      destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; last first.
      { destruct z; [by destruct (proj1 Hz)|]. rewrite /sumany_col_wset /=.
        destruct (pinj_cases (pctx_get Ke y)) as (i & b & Hy).
        destruct (decide (i = j)) as [->|Hij]; [by rewrite Hy psum_proj_pinj in Ea|].
        rewrite !lty_rfn_plug Hy !lty_rfn_sumany_pinj hlookup_hlist_set_ne //. }
      destruct z as [z'|]; [|by destruct (proj2 Hz)].
      destruct (sumany_col_wset_some EL Ke lts j Kc y a z' ζm q (inl (PlaceIn z'.1)) HKp HKcp Ea)
        as (b & Eb & Hb & Hrf).
      rewrite (lty_rfn_sumany_at EL Ke lts j Kc lts (OfTy ty) a _ b ζm q Hj Eb). cbn [lty_rfn]. rewrite Hb Hrf.
      destruct (pctx_fields_kf a HK HKc) as [HKf HKr].
      rewrite (proj1 (pctx_rfn_bset (Kf a) y 0 z'.2 ζm q _ (pctx_swf_c _ (pctx_cposs_swf_c _ HKf)))).
      rewrite (elem_bmask_leaf_cposs (Kf a) y ζm q (PlaceIn z'.1) l π HKf HKr (pctx_in_kf y a HK HKc Ea) Hl).
      rewrite (pctx_get_kf y a Ea) /= (Hlz z' eq_refl). done.
    Qed.

  End sumany_own.
  (** ** The rule *)

  (** The final bytes of a slice place in a box whose column at the position [Kc] of the payload
      of the variant [j] of the enums at [Ke] is unblocked: the bytes recorded for it in the box
      ([pctx_bget]), with the final bytes of the blocked leaf of every element at variant [j]
      written at its column (those of its borrow; nothing is written for an element from which
      nothing was lent, or at another variant, whose bytes do not change). *)
  Definition vplace_sumany_col_finb {𝔄 𝔅 𝔇 𝔅l} (K: pctx (sliceₛ 𝔄) 𝔅) EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (tyl: typel 𝔅l) (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (x: ~~ (vplaceₛ 𝔅))
      : proph (list fbyte) := λ π,
    let fb := default [] (pctx_bget K (length (pctx_get K x.1) * syn_bsize 𝔄) x.1) in
    concat (imap (λ i y,
      let c := list_slice (i * syn_bsize 𝔄) (syn_bsize 𝔄) fb in
      match psum_proj j (pctx_get Ke y) with
      | Some a =>
          match blk_rfn (pctx_get Kc a) x.2 (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K))) with
          | PlaceIn _ => c
          | PlaceProph _ _ fbp => list_inserts (pctx_hole_offset (pctx_app Ke (PSum EL tyl j a Kc)) y) (fbp π) c
          end
      | None => c
      end) (pctx_get K x.1)).

  Lemma big_sepL_omap_dep_pair {𝔇 B} (zs: list (option (~~𝔇 * B))) ζL :
    ([∗ list] w ∈ omap id zs, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ w.1 π = wπ π⟩) -∗
    [∗ list] z ∈ zs, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, ((λ z', (vπ z'.1 π, z'.2)) <$> z) = wπ π⟩.
  Proof.
    induction zs as [|[z|] zs IH]; simpl; [by iIntros|..].
    - iIntros "[(%wπ & %Hd & O) H]". iSplitL "O".
      + iExists ((λ v, Some (v, z.2)) ∘ wπ). iSplit; [iPureIntro; by apply proph_dep_constr|].
        iApply (proph_obs_impl with "O")=> π /= ->. done.
      + by iApply IH.
    - iIntros "H". iSplitR; [|by iApply IH]. iExists (λ _, None).
      iSplit; [iPureIntro; by intros ???|]. by iApply proph_obs_true.
  Qed.

  (** The column unblock at the position [Kc] of the payload of the variant [j] of the enums at a
      column position [Ke] of the elements (both reached by the fields of structs), at the whole
      pointee of a box, the unsized tail of a struct there, or a part of a split slice place there
      ([pctx_box_tail], below any steps): after [κ], every element at variant [j] gets the leaf at
      [Kc] back, as in [unblock_tctx_vplace_slice_col_sumany], and the bytes recorded for the slice
      in the box get the final bytes of the column ([vplace_sumany_col_finb]). *)
  Lemma unblock_tctx_vplace_slice_col_sumany_own {𝔄 𝔅 𝔇 𝔅l 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Ke → pctx_fields Kc →
    lts +!! j = pctx_plug Kc (OfTy ty) → lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
    pctx_hnsl K → pctx_box_tail K = true →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts'))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs: list (option (~~𝔇 * list fbyte)), length zs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_sumany_col_finb K EL Ke (sumany_tyl lts) j Kc x π))
            (zip_with (sumany_col_wset EL Ke (sumany_tyl lts) j Kc) (pctx_get K x.1) zs) ∧
          ∀ i y a, pctx_get K x.1 !! i = Some y → psum_proj j (pctx_get Ke y) = Some a →
            ∃ z, zs !! i = Some (Some z) ∧
              vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Kc a) x.2
                (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K)))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe HKc Hj -> Hh Hbw Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_box_tail_uend K Hbw.
    set lt := SliceLty (pctx_plug Ke (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))))).
    set lt' := SliceLty (pctx_plug Ke (SumAnyLty EL lts)).
    have HKp := pctx_fields_cpos Ke HKe. have HKcp := pctx_fields_cpos Kc HKc.
    have ? := pctx_cpos_noshr Ke HKp.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hc : lty_colok false (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))) = true.
    { have Hws := lty_wf_plug K lt Hwf. rewrite /lty_wf_at in Hws. subst lt. cbn [lty_wfg] in Hws.
      destruct Hws as (_ & _ & _ & _ & _ & Hc).
      destruct (lty_colok_plug_cpos_hole Ke false _ HKp Hc) as [[|] Hb]; exact Hb. }
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. symmetry. by apply lty_fold_sumany_col. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_col_unblock_sumany EL Ke lts j Kc ty κ); [done|done|done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { subst lt lt'. rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_unblock_sumany EL Ke lts j Kc ty κ (pctx_vne K) (pctx_vnmm K) HKp HKcp Hj. lia. }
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
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [done|done|solve_ndisj|exact Hpm|solve_lshape|..].
    { intros _ Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "Hb".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    set ys := pctx_get K x₀. set q := pctx_vpath K.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length ys * syn_bsize 𝔄) by exact Hvl.
    have Hmd : mh ≤ pctx_dlev K by have := pctx_hmode_le K 0; lia.
    iEval (cbn [hole_bown]) in "Hb".
    iDestruct (slice_col_unblock_sumany_own EL Ke lts j Kc ty κ mh ζm ys q tπh dh gh D tid _ HKe HKc Hj Hc Hvl'
      with "†κ ⧖0 Hb") as "U".
    iMod (fupd_mask_mono with "U") as (cs tπs [Hcl Hlt] Ht Hcs) "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U")
      as "(H2 & %zs & %d' & %g' & %R' & %tπs' & (%Hl & %Hlt' & %Hd' & %Hg' & %HR & %Hdd & %Hgg & %Hcons) & #⧖1 & Eqz & %Hts & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    (* One receipt for the credits of the laters and of the share, the others for the depth. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]"; [solve_ndisj|].
    iDestruct (lc_weaken (mh + 1 + (d' + d' * (g' + 2) + (0 + (d' + 1) * (g' + 1)) + 1 + 1)) with "£")
      as "[[£m £e] £s]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    set ys' := zip_with (sumany_col_wset EL Ke (sumany_tyl lts) j Kc) ys zs.
    have Hly' : length ys' = length ys by rewrite /ys' length_zip_with Hl Nat.min_id.
    iDestruct (slice_sumany_gho_split EL Ke lts j Kc ty κ mh ζm ys zs with "Hb") as "(_ & Gs & Hb)"; [done..|].
    iEval (rewrite (pctx_fields_mode Ke mh HKe) (pctx_fields_mode Kc mh HKc) (pctx_fields_depth Ke d' HKe)
      (pctx_fields_depth Kc d' HKc)) in "Gs Hb".
    iEval (rewrite -big_sepL_laterN) in "Gs". iMod (lc_fupd_elim_laterN with "£m Gs") as "Gs".
    set Fj := λ (i: nat) (y: ~~𝔄) (π: proph_asn), (λ a, (place_rfn_den (blk_rfn (pctx_get Kc a) ζm
      (pctx_path Kc (false :: pctx_path Ke (fcode i ++ q)))) π, (cs !!! i) π)) <$> psum_proj j (pctx_get Ke y).
    set Vj := λ (i: nat) (z: option (~~𝔇 * list fbyte)) (π: proph_asn), (λ z': ~~𝔇 * list fbyte, (vπ z'.1 π, z'.2)) <$> z.
    iMod (share_guarded_list_c ty ⊤ (omap id zs) fst d' g' tid (fractional.half γ2)
      (⟨π, ∀ i y z, ys !! i = Some y → zs !! i = Some z → Fj i y π = Vj i z π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded_i ⊤ (↑NllftG) n G0 ys zs Fj Vj with "Gt £ Eqz [Ws] G0");
        [apply prophN_sub_NllftG|solve_ndisj|].
      by iApply big_sepL_omap_dep_pair. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_mono with "Gs"). iIntros (? ? ?) "G". by iApply bi.laterN_intro. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (ne - 1 + S R').
    iCombine "⧖0 ⧖2" as "⧖D".
    (* The bytes recorded for the slice in the box, and the new ones. *)
    destruct (pctx_box_tail_bget K (length ys * syn_bsize 𝔄) x₀ Hbw) as [F HF].
    have Hlen : ∀ i tπi, tπs !! i = Some tπi → ∀ π, length (bt_bytes (tπi π)) = syn_bsize 𝔄.
    { intros i tπi Hti π. have [y Hy] : is_Some (ys !! i) by apply lookup_lt_is_Some_2; rewrite -Hlt; eapply lookup_lt_Some.
      have [c Hc'] : is_Some (cs !! i) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      by destruct (Hcs i y tπi c Hy Hti Hc') as [? _]. }
    have Hnt : ∀ π, length (bt_bytes (tπh π)) = length ys * syn_bsize 𝔄.
    { intros π. rewrite Ht bt_bytes_elems_tree (length_concat_const (syn_bsize 𝔄)); [by rewrite length_fmap Hlt|].
      apply Forall_lookup=> i B. rewrite list_lookup_fmap. destruct (tπs !! i) as [tπi|] eqn:Hti; [|done].
      intros [= <-]. by apply (Hlen i tπi). }
    have Hbr : ∀ π, bt_bytes (tπh π) = prfn_breg (lty_rfn lt ys ζm q) F π ∧ bmark_ok (bt_marks (tπh π)) F.
    { intros π. destruct (proj2 Hagr _ F π (Hnt π) HF) as [H1 H2]. split; [done|].
      by rewrite (pctx_box_tail_bmk K _ Hbw) in H2. }
    have Hlj : ∀ i, i < length ys → ptr_valid_range (pctx_vloc K (lty_size lt) x₀ +ₗ (i * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
    { intros i Hi. apply (ptr_valid_range_shift _ _ _ _ Hvl'). nia. }
    set Fb := λ i, match zs !! i with Some (Some z) => z.2 | _ => [] end.
    have HFb : ∀ i z, zs !! i = Some z → Fb i = default [] (snd <$> z).
    { intros i z Hz. rewrite /Fb Hz. by destruct z. }
    set fb := concat (imap (λ i y, list_inserts (sumany_col_off EL Ke lts j Kc y) (Fb i)
      (list_slice (i * syn_bsize 𝔄) (syn_bsize 𝔄) F)) ys).
    have Hnew : ∀ π, bt_bytes (elems_tree tπs' π) = prfn_breg (lty_rfn lt' ys' ζm q) fb π ∧
        length fb = length (bt_bytes (tπh π)) ∧ bmark_ok (bt_marks (elems_tree tπs' π)) fb ∧
        ∀ i y tπi, ys !! i = Some y → tπs !! i = Some tπi →
          bt_bytes (tπi π) = bover (prfn_bmask (lty_rfn (pctx_plug Ke (SumAnyLty EL
            (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))))) y ζm (fcode i ++ q)) (syn_bsize 𝔄) π)
            (list_slice (i * syn_bsize 𝔄) (syn_bsize 𝔄) F).
    { intros π. refine (col_unblock_bytes_at _ _ ζm q ys ys' (λ _ y, sumany_col_off EL Ke lts j Kc y) Fb
        (λ i y, sumany_col_lo EL Ke j Kc ζm (fcode i ++ q) y π)
        (λ i y, sumany_col_m0 EL Ke lts j Kc ty κ ζm (fcode i ++ q) y π) tπs tπs' tπh F π Hlt Hlt' Hly' Ht
        Hlen _ _ _ (proj1 (Hbr π)) (proj2 (Hbr π))).
      - intros i y tπi tπi' Hy Hti Hti'.
        have [z Hz] : is_Some (zs !! i) by apply lookup_lt_is_Some_2; rewrite Hl; eapply lookup_lt_Some.
        destruct (Hts i y z tπi tπi' Hy Hz Hti Hti') as [Hlz Htr].
        rewrite (HFb i z Hz). split; [|exact Htr].
        have Hcz := Hcons i y z Hy Hz. rewrite /sumany_col_lo.
        destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea.
        + destruct z as [z'|]; [|by destruct (proj2 Hcz)]. by rewrite /= (Hlz z' eq_refl) length_place_rfn_bmask.
        + destruct z; [by destruct (proj1 Hcz)|]. done.
      - intros i y Hy. exact (elem_bmask_sumany_old EL Ke lts j Kc ty κ y ζm (fcode i ++ q) π _ HKe HKc
          (Hlj i (lookup_lt_Some _ _ _ Hy))).
      - intros i y y' Hy Hy'. rewrite /ys' lookup_zip_with Hy /= in Hy'.
        destruct (zs !! i) as [z|] eqn:Hz; [|done]. injection Hy' as <-.
        have Hi : i < length ys by eapply lookup_lt_Some.
        have [tπi Hti] : is_Some (tπs !! i) by apply lookup_lt_is_Some_2; rewrite Hlt.
        have [tπi' Hti'] : is_Some (tπs' !! i) by apply lookup_lt_is_Some_2; rewrite Hlt'.
        rewrite (HFb i z Hz).
        exact (elem_bmask_sumany_new EL Ke lts j Kc ty κ y z ζm (fcode i ++ q) π _ HKe HKc Hj (Hcons i y z Hy Hz)
          (proj1 (Hts i y z tπi tπi' Hy Hz Hti Hti')) (Hlj i Hi)). }
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm q) d' g' Dn [] 1%Qp True%I (Some fb) (elems_tree tπs')
      with "[%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [] [Hb]") as "(Own & H1 & _)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 i r' Hi.
      rewrite list_lookup_imap in Hi. apply fmap_Some in Hi as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 i (lty_rfn (pctx_plug Ke (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))))
        y ζm (fcode i ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl). rewrite app_nil_r in Hr |- *.
      apply (prfn_rsv_unblock_sumany EL Ke lts j Kc ty κ); [done|done|done|by apply (Hcons i)|done]. }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= Hly' //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { split; [|left; by apply pctx_box_tail_uexcl]. split.
      - left. intros π. destruct (Hnew π) as (H1 & H2 & _). by split.
      - intros π. by destruct (Hnew π) as (_ & _ & H3 & _). }
    { intros Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    { iApply proph_obs_true=> π. rewrite !lty_rfn_sem_sshape //. rewrite /ys' Hly' //. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; by apply (pat_blk_lfts_sumany_unblock EL lts j Kc ty κ)|].
      rewrite (pat_okeys_plug Ke (lty_pat (SumAnyLty EL lts))) //
        (pat_okeys_plug Ke (lty_pat (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))))) //.
      intros α. rewrite !elem_of_app. intros [?|Hα]; [by left|right].
      by apply (pat_okeys_sumany_unblock EL lts j Kc ty κ). }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown]. iExact "Hb". }
    have Hin' := pctx_in_bset K x₀ 0 fb Hin.
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K (pctx_xset K x₀ (Some fb)) ys', ζm) -:: xl').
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
    split; [done|]. split; [|done]. exists zs. split; [done|]. split.
    - f_equal. rewrite /pctx_xset. f_equal. rewrite /vplace_sumany_col_finb /= -/ys HF /=. rewrite /fb.
      f_equal. apply imap_ext=> i y Hy.
      change (false :: replicate i true ++ pctx_vpath K) with (fcode i ++ q).
      have Hi : i < length ys by eapply lookup_lt_Some.
      have [z Hz] : is_Some (zs !! i) by apply lookup_lt_is_Some_2; rewrite Hl; exact Hi.
      have [tπi Hti] : is_Some (tπs !! i) by apply lookup_lt_is_Some_2; rewrite Hlt; exact Hi.
      have [c Hc'] : is_Some (cs !! i) by apply lookup_lt_is_Some_2; rewrite Hcl; exact Hi.
      destruct (Hcs i y tπi c Hy Hti Hc') as [_ Hca].
      have Hoi := Ho i y z Hy Hz. have Hcz := Hcons i y z Hy Hz.
      rewrite (HFb i z Hz) /sumany_col_off.
      destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; last first.
      { destruct z; [by destruct (proj1 Hcz)|]. done. }
      destruct z as [z'|]; [|by destruct (proj2 Hcz)].
      destruct (Hca a eq_refl) as [Hpin Hc2].
      rewrite /Fj /Vj Ea (list_lookup_total_correct _ _ _ Hc') in Hoi. injection Hoi as Hoi1 Hoi2.
      destruct (Hc2 π) as [Hself Hlc]. change (default [] (snd <$> Some z')) with z'.2.
      destruct (blk_rfn (pctx_get Kc a) ζm (pctx_path Kc (false :: pctx_path Ke (fcode i ++ q)))) as [y0|x0 f0 fb0] eqn:Hr.
      + (* Nothing was lent from the leaf: its bytes do not change. *)
        rewrite -Hoi2.
        destruct (elem_bmask_sumany_old EL Ke lts j Kc ty κ y ζm (fcode i ++ q) π _ HKe HKc (Hlj i Hi)) as [HM0 Hm].
        rewrite /sumany_col_off /sumany_col_lo Ea in Hm. cbn beta iota in Hm. rewrite Hr in Hm.
        destruct (Hnew π) as (_ & _ & _ & Hsl). specialize (Hsl i y tπi Hy Hti). rewrite Hm in Hsl.
        rewrite Hsl in Hself.
        have Hid : list_inserts (pctx_hole_offset (pctx_app Ke (PSum EL (sumany_tyl lts) j a Kc)) y) (c π)
            (list_slice (i * syn_bsize 𝔄) (syn_bsize 𝔄) F) = list_slice (i * syn_bsize 𝔄) (syn_bsize 𝔄) F.
        { apply (inserts_self_none _ _ (sumany_col_m0 EL Ke lts j Kc ty κ ζm (fcode i ++ q) y π)).
          { have Hlf : i * syn_bsize 𝔄 + syn_bsize 𝔄 ≤ length F.
            { destruct (Hbr π) as [Hb1 _]. rewrite -(prfn_breg_length (lty_rfn lt ys ζm q) F π) -Hb1 Hnt. nia. }
            by rewrite HM0 length_list_slice_le. }
          rewrite Hlc. exact Hself. }
        by rewrite Hid.
      + try rewrite Hr in Hpin. by rewrite -Hoi2 (Hpin π).
    - intros i y a Hy Ha.
      destruct (zs !! i) as [z|] eqn:Hz; last first.
      { exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hy. lia. }
      have Hcz := Hcons i y z Hy Hz. rewrite Ha in Hcz.
      destruct z as [z'|]; [|by destruct (proj2 Hcz)].
      exists z'. split; [done|]. have := Ho i y (Some z') Hy Hz. rewrite /Fj /Vj Ha /=.
      intros [= H1 _]. by rewrite H1.
  Qed.
End slice_enum_unblock_own.
