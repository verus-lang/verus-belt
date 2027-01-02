(** * Column unblock through union fields inside the elements of a uniform slice place

The column unblock of [slice_unblock_box.v] at a column position [Ke] reached by the fields of
structs and the fields of unfolded unions ([pctx_ucpos]; the column blocked by
[type_vplace_slice_absorb_union_instr]): after [κ], the blocked leaf of every element is given
back. The blocked leaf held the bytes of the leaf exclusively; the bytes given back by the
inheritance of the leaf return to the counting storage of the unions above it (the reverse
exchange [pctx_obgownb_xret]), and they are written into the bytes of those unions in the value
of the element ([pctx_wset]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_union_absorb slice_unblock_box.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pctx_acc place_own slice_unblock_place
  slice_unblock_own pctx_xacc slice_enum_unblock lty_forget.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_union_unblock.
  Context `{!typeG Σ}.

  (** ** Positions through union fields *)

  Lemma pctx_ucpos_noshr {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_ucpos Ke → PctxNoShr Ke.
  Proof.
    intros HK. rewrite /PctxNoShr.
    induction Ke; simpl in HK |- *; try done; try (apply andb_True in HK as [_ HK]); by apply IHKe.
  Qed.

  Lemma pctx_ucpos_noref {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_ucpos Ke → PctxNoRef Ke.
  Proof. intros HK. apply pctx_in_region_noref, pctx_ucpos_region, HK. Qed.

  Lemma lty_colok_plug_ucpos {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) b (X X': lty 𝔅) :
    pctx_ucpos Ke → (∀ b, lty_colok b X = true → lty_colok b X' = true) →
    lty_colok b (pctx_plug Ke X) = true → lty_colok b (pctx_plug Ke X') = true.
  Proof.
    intros HK HX. revert b. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' bo n' K IH|𝔅 𝔄l0 EL tyl0 i0 w0 K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w0 K IH|𝔅 𝔄s na Hn ty0 K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w0 K IH];
      intros b; simpl in HK; try done; try by apply HX.
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_colok].
      rewrite !hcmap_app /= !forallb_app /= !andb_true_iff.
      intros (? & ? & ? & ?). split_and!; [done|done|by eapply IH|done].
    - cbn [pctx_plug lty_colok]. rewrite !hcmap_hlist_set.
      apply forallb_insert_mono. by apply IH.
  Qed.

  Lemma pctx_ucpos_wset {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) y x' fbs ζm q r :
    pctx_ucpos Ke → pctx_in Ke y →
    pctx_get Ke (pctx_wset Ke y x' fbs) = x' ∧
    pctx_rfn Ke (pctx_wset Ke y x' fbs) ζm q r = pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q r.
  Proof.
    intros HK Hin. have ? := pctx_ucpos_noshr Ke HK. rewrite /pctx_wset.
    rewrite pctx_bset_set; [|done|apply syn_pmeta_eq_sized].
    split; [rewrite pctx_get_set //; by apply pctx_in_bset|].
    rewrite pctx_rfn_set //. by apply pctx_in_bset.
  Qed.

  Lemma fmap_get_zip_wset_ucpos {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ys: list (~~𝔄))
      (zs: list (~~𝔇 * list fbyte)) :
    pctx_ucpos Ke → Forall (pctx_in Ke) ys → length zs = length ys →
    pctx_get Ke <$> zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs = fst <$> zs.
  Proof.
    intros HK. revert zs. induction ys as [|y ys IH]; intros [|z zs] Hin Hl; simpl in *; try done; try lia.
    apply Forall_cons in Hin as [Hy Hin].
    destruct (pctx_ucpos_wset Ke y z.1 z.2 [] [] (inl (PlaceIn z.1)) HK Hy) as [-> _]. f_equal. apply IH; [done|lia].
  Qed.

  Lemma lty_wfg_slice_col_unblock_ucpos s {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ :
    pctx_ucpos Ke →
    lty_wfg s (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) → lty_wfg s (SliceLty (pctx_plug Ke (OfTy ty))).
  Proof.
    intros HK. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
    split_and!; try done.
    - eapply (lty_wfg_plug_change Ke _ (UniqBlocked ty κ)); [done|exact Hw|]. eapply (lty_wfg_leaf _ (UniqBlocked ty κ)); [done|done|].
      by eapply lty_wfg_plug.
    - eapply lty_colok_plug_ucpos; [done| |exact Hc]. by intros ? ?.
  Qed.

  (** ** One element *)

  Lemma ofty_gho_split_bk {iv: bool} {𝔅} bk m (ty: type 𝔅) x tπ d g tid l :
    ltype_obownb bk true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l -∗
    ▷^m ty.(ty_gho_own) x d g tid ∗ (▷^m ty.(ty_gho_own) x d g tid -∗
      ltype_obownb bk true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l).
  Proof.
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb.
    iIntros "(%bπ & %Ht & %x' & %fbs & %Hx & %Hb & B & G)". simpl in Hx. subst x'.
    iFrame "G". iIntros "G". iExists bπ. iSplit; [done|]. iExists x, fbs. by iFrame.
  Qed.

  (** The inheritance of the blocked leaf at the position [Ke] of an element (through union
      fields) gives back its bytes [fbs] and, at the lifetime of [ty], the leaf at a value [x']; the
      bytes return to the storages of the unions above the leaf, and they are written into the
      bytes of those unions in the value ([pctx_bset]). *)
  Lemma elem_col_unblock_ucpos {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
      m (ty: type 𝔇) κ y ζm q lr tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (syn_bsize 𝔄) → prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    ⌜pctx_in Ke y⌝ ∗
    guarded_upd lazyE @[ty_lft ty] (∃ x' fbs d1 g1 tπ', ⧖((m + S d1) `max` g1) ∗
      ▷ ((λ π, place_rfn_den lr π) :== (λ π, vπ x' π)) ∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q (inl (PlaceIn x')))
        tπ' (d `max` d1) (g `max` g1) tid l).
  Proof.
    intros HK Hl Hsh. have ? := pctx_ucpos_noref Ke HK. have ? := pctx_ucpos_swf Ke HK.
    iIntros "#† N".
    have Hpmx : prfn_pmeta (inl lr) = syn_pmeta (pctx_get Ke y).
    { apply prfn_pmeta_syn_sized. apply sized. }
    have Hly : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    iDestruct (ltype_obown_gplug_open Ke [] false (UniqBlocked ty κ) m (lty_pat (UniqBlocked ty κ)) (inl lr)
      y ζm q tπ d g tid l Hsh Hpmx Hly with "N") as (tπh bkh) "(H & Fr & %Hlh)".
    iDestruct (pctx_obgownb_in with "Fr") as %Hin.
    iEval (rewrite (ltype_obownb_unfat (𝔄:=𝔇) bkh false (pctx_hfat Ke false)); [|by rewrite pctx_ucpos_hfat]) in "H".
    iEval (rewrite (ltype_obownb_xleaf bkh []); [|done]) in "H".
    iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb) in "H".
    iDestruct "H" as (bπ Htπh) "(_ & _ & %Hbl & %Hpin & Inh)".
    iMod (fupd_mask_mono with "(Inh †)") as (fv fbs) "[B U]"; [done|].
    iModIntro. iSplit; [done|]. iApply (guarded_upd_mono with "[B Fr] U").
    iIntros "(%d1 & %g1 & #⧖' & %x' & %Hfv & Eqz & Gho)".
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
      (inl lr) (inl (PlaceIn x')) tπh (λ _, bt_leaf fbs) _ bkh tπ _ _ tid l (Some fbs)
      eq_refl Hpm' Hpmx with "Fr") as (tπ') "(Fr & _ & _)".
    { split; [|apply hole_rpin_leaf]. left. intros π. rewrite /= prfn_breg_in. split; [done|].
      rewrite Hlh syn_vbsize_sized //; try apply sized. }
    { by left. }
    have Hpmx' : prfn_pmeta (inl (PlaceIn x')) = syn_pmeta (pctx_get Ke (pctx_bset Ke y 0 fbs)).
    { rewrite pctx_get_bset Hpm'. exact Hpmx. }
    have Hpmx'' : prfn_pmeta (inl lr) = syn_pmeta (pctx_get Ke (pctx_bset Ke y 0 fbs)).
    { rewrite pctx_get_bset. exact Hpmx. }
    iEval (rewrite /pctx_xset) in "Fr".
    (* the new leaf at [[]] *)
    iAssert (ltype_obownb [] true false false (pctx_hinv Ke iv) (OfTy ty) (pctx_mode Ke m) (lty_pat (OfTy ty))
      (inl (PlaceIn x')) (λ _, bt_leaf fbs) (pctx_depth Ke (d `max` (d1 + k))) (g `max` g1) tid
      (pctx_thin_ptr Ke (lty_size (OfTy ty)) (pctx_bset Ke y 0 fbs) l))%I with "[Pt1 Gho]" as "Hh".
    { rewrite (pctx_thin_ptr_xset Ke _ y (Some fbs) l).
      cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb /bkfrz.
      iExists (λ _, fbs). iSplit; [done|]. iExists x', fbs. iSplit; [done|]. iSplit; [done|].
      rewrite vbytes_frz_sized. iFrame "Pt1".
      iApply (bi.laterN_mono with "Gho"). iIntros "G".
      iDestruct (ty_gho_own_depth_mono _ _ _ (pctx_depth Ke (d `max` (d1 + k))) (g `max` g1) with "G")
        as "[$ _]"; [rewrite (pctx_depth_sub Ke); lia|lia]. }
    iDestruct (ofty_leaf_rebk [] bkh with "Hh") as (fbs0 Hfb0) "[Bs Cl]".
    have Hf0 : fbs0 = fbs.
    { have H0 := f_equal bt_bytes (Hfb0 inhabitant : bt_leaf fbs = bt_leaf fbs0). simpl in H0. symmetry. apply H0. apply _. }
    subst fbs0.
    (* the bytes back to the storages of the unions *)
    have Hx : ∀ r, lty_vxexcl (UniqBlocked ty κ) r = λ _, seq 0 (length fbs).
    { intros r. apply functional_extensionality=> ?. by rewrite /lty_vxexcl /= Hlf. }
    iEval (rewrite Hx) in "Fr".
    iDestruct (pctx_obgownb_xfree with "Fr") as %Hxf;
      [by apply pctx_ucpos_region|by apply pctx_tpmok_c|exact Hpmx''|done|].
    iMod (pctx_obgownb_xret Ke lazyE [] with "[] Fr Bs") as "[Fr Bs]";
      [apply bkN_lazyE|by apply pctx_ucpos_region|by apply pctx_tpmok_c|done|exact Hpmx''|iApply bk_wf_nil|].
    iDestruct ("Cl" with "Bs") as "Hh". iModIntro.
    iExists x', fbs, (d1 + k), g1, tπ'.
    iSplit.
    { iApply (persistent_time_receipt_mono with "⧖'"). rewrite /k (pctx_mode_add Ke m). lia. }
    iSplitL "Eqz".
    { iDestruct (place_rfn_brel_eqz with "Eqz") as "Eqz". iNext.
      iDestruct (proph_eqz_fst_const with "Eqz") as "Eqz". iExact "Eqz". }
    have Hsh' : prfn_lshape (OfTy ty) (inl (PlaceIn x')) by solve_lshape.
    iApply (ltype_obown_gplug_close Ke [] false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn x')) (pctx_bset Ke y 0 fbs) ζm q (λ _, bt_leaf fbs) bkh tπ' _ _ tid l Hsh' Hpmx').
    rewrite Hpm'. iSplitR "Fr"; [|iExact "Fr"].
    rewrite (ltype_obownb_unfat (𝔄:=𝔇) bkh false (pctx_hfat Ke false)); [|by rewrite pctx_ucpos_hfat].
    iExact "Hh".
  Qed.

  Lemma elem_col_unblock_ucpos_d {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
      m (ty: type 𝔇) κ y ζm q lr tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (syn_bsize 𝔄) → prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    ⌜pctx_in Ke y⌝ ∗
    guarded_upd lazyE @[ty_lft ty] (∃ x' fbs d' g' tπ', ⌜d ≤ d' ∧ g ≤ g'⌝ ∗ ⧖((m + S d') `max` g') ∗
      ▷ ((λ π, place_rfn_den lr π) :== (λ π, vπ x' π)) ∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke (pctx_bset Ke y 0 fbs) ζm q (inl (PlaceIn x')))
        tπ' d' g' tid l).
  Proof.
    intros HK Hl Hsh. iIntros "#† #⧖ N".
    iMod (elem_col_unblock_ucpos with "† N") as "[$ U]"; [done..|].
    iModIntro. iApply (guarded_upd_mono with "[] U").
    iIntros "(%x' & %fbs & %d1 & %g1 & %tπ' & #⧖' & Eqz & H) !>".
    iExists x', fbs, (d `max` d1), (g `max` g1), tπ'. iFrame "Eqz H".
    iSplit; [iPureIntro; lia|]. iCombine "⧖ ⧖'" as "⧖2".
    iApply (persistent_time_receipt_mono with "⧖2"). lia.
  Qed.

  (** ** The elements and the node *)

  Local Notation brfn Ke y ζm q j := (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))).

  Lemma elems_col_unblock_ucpos {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
      m (ty: type 𝔇) κ ζm q k (ys: list (~~𝔄)) tπs d g tid l :
    pctx_ucpos Ke →
    (∀ j, j < length ys → ptr_valid_range (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄)) →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ)))
      (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (brfn Ke y ζm q (k + j))))
      tπ d g tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
    ⌜Forall (pctx_in Ke) ys⌝ ∗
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
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro. iSplit; [done|].
      iApply guarded_upd_intro. iModIntro. iExists [], d, g, []. iFrame "⧖".
      iSplit; [done|]. iSplit; [by iIntros "!>"|done].
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r.
      iMod (elem_col_unblock_ucpos_d with "† ⧖ H1") as "[%Hin1 U1]"; [done| |solve_lshape|].
      { have H0 := Hv 0. rewrite Nat.add_0_r in H0. apply H0. simpl. lia. }
      iMod (IH (S k) with "† ⧖ [H]") as "[%Hin2 U2]".
      { intros j Hj. replace (S k + j) with (k + S j) by lia. apply Hv. simpl. lia. }
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iModIntro. iSplit; [iPureIntro; by constructor|].
      iDestruct (guarded_upd_sep with "U1 U2") as "U".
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
      + destruct (pctx_ucpos_wset Ke y x1 fb1 ζm (fcode k ++ q) (inl (PlaceIn x1)) HK Hin1) as [Hg Hr].
        simpl. rewrite Hg Hr.
        iApply (ltype_bown_owned_depth_mono with "H1"); lia.
      + iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". rewrite Nat.add_succ_r.
        iApply (ltype_bown_owned_depth_mono with "H"); lia.
  Qed.

  Lemma slice_col_unblock_bown_ucpos {iv: bool} {o v} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄)
      `{!PctxUExcl Ke} m (ty: type 𝔇) κ ζm (ys: list (~~𝔄)) q tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) m
      (lty_pat (SliceLty (pctx_plug Ke (UniqBlocked ty κ))))
      (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) tπ d g tid l ={lazyB}=∗
    ⌜Forall (pctx_in Ke) ys⌝ ∗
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
    iMod (elems_col_unblock_ucpos Ke m ty κ ζm q 0 ys tπs with "† ⧖ [H]") as "[$ U]"; [done|exact Hv| |].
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

  Lemma obown_plug_ucpos_gho {iv: bool} {𝔅 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) x ζm q tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (syn_vbsize x) →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l -∗
    ▷^m ty.(ty_gho_own) (pctx_get Ke x) d g tid ∗
    (▷^m ty.(ty_gho_own) (pctx_get Ke x) d g tid -∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
        (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l).
  Proof.
    intros HK Hl. have ? := pctx_ucpos_noref Ke HK. have ? := pctx_ucpos_swf Ke HK.
    have Hpm : prfn_pmeta (𝔄:=𝔅) (inl (PlaceIn (pctx_get Ke x))) = syn_pmeta (pctx_get Ke x).
    { by apply prfn_pmeta_syn_sized. }
    have Hsh : prfn_lshape (OfTy ty) (inl (PlaceIn (pctx_get Ke x))) by solve_lshape.
    iIntros "H".
    iDestruct (ltype_obown_gplug_open Ke [] false (OfTy ty) m (lty_pat (OfTy ty)) _ x ζm q tπ d g tid l
      Hsh Hpm Hl with "H") as (tπh bkh) "(Hh & Fr & _)".
    iEval (rewrite (ltype_obownb_unfat (𝔄:=𝔅) bkh false (pctx_hfat Ke false)); [|by rewrite pctx_ucpos_hfat];
      rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK)) in "Hh".
    iDestruct (ofty_gho_split_bk with "Hh") as "[$ Cl]". iIntros "G".
    iApply (ltype_obown_gplug_close Ke [] false (OfTy ty) m (lty_pat (OfTy ty)) _ x ζm q tπh bkh tπ d g tid l
      Hsh Hpm with "[Cl G Fr]").
    rewrite (ltype_obownb_unfat (𝔄:=𝔅) bkh false (pctx_hfat Ke false)); [|by rewrite pctx_ucpos_hfat].
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK). iFrame "Fr". by iApply "Cl".
  Qed.

  Lemma slice_ofty_gho_split_ucpos {iv: bool} {o v} {𝔅 𝔄} `{!Sized 𝔅} `{!Sized 𝔄} (Ke: pctx 𝔅 𝔄) m
      (ty: type 𝔅) ζm (zs: list (~~𝔄)) q tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (length zs * syn_bsize 𝔄) →
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
      (lty_pat (SliceLty (pctx_plug Ke (OfTy ty)))) (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) zs ζm q)
      tπ d g tid l -∗
    ([∗ list] z ∈ zs, ▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid) ∗
    (([∗ list] z ∈ zs, ▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid) -∗
      ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
        (lty_pat (SliceLty (pctx_plug Ke (OfTy ty)))) (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) zs ζm q)
        tπ d g tid l).
  Proof.
    iIntros (HK Hl) "H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    set G := λ z, (▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid)%I.
    iAssert ([∗ list] j ↦ z; tπj ∈ zs; tπs, G z ∗ (G z -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (lty_pat (pctx_plug Ke (OfTy ty)))
          (lty_rfn (pctx_plug Ke (OfTy ty)) z ζm (fcode j ++ q)) tπj d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)))%I
      with "[H]" as "H".
    { iApply (big_sepL2_impl with "H"). iIntros "!>" (j z tπj Hz _) "H".
      rewrite lty_rfn_plug lty_pat_plug. cbn [lty_rfn].
      iApply (obown_plug_ucpos_gho with "H"); [done|].
      rewrite syn_vbsize_sized; [|apply sized].
      apply (ptr_valid_range_shift _ (length zs * syn_bsize 𝔄)); [exact Hl|].
      apply lookup_lt_Some in Hz. have := Nat.mul_le_mono_r (S j) (length zs) (syn_bsize 𝔄) Hz. simpl. lia. }
    iDestruct (big_sepL2_sep with "H") as "[Gs Cls]".
    iDestruct (big_sepL2_length with "Gs") as %Hlt.
    iEval (rewrite big_sepL2_const_sepL_l) in "Gs". iDestruct "Gs" as "[_ $]". iIntros "Gs".
    iExists tπs. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ z; tπj ∈ zs; tπs, G z)%I with "[Gs]" as "Gs".
    { rewrite big_sepL2_const_sepL_l. by iFrame. }
    iDestruct (big_sepL2_sep with "[$Gs $Cls]") as "B".
    iApply (big_sepL2_impl with "B"). iIntros "!>" (j z tπj _ _) "[G Cl]". by iApply "Cl".
  Qed.

  (** ** The rule *)


  (** The column unblock at the whole referent of a unique borrow of a slice, at a column position
      [Ke] reached by fields of structs and the fields of unfolded unions ([pctx_ucpos]) without
      valid overlapping siblings ([PctxUExcl Ke]): after [κ], the column [Ke] of every element is
      given back; the leaf of each element at the denotation of the refinement of its blocked
      leaf, as [unblock_tctx_vplace_slice_col], and some bytes written into the bytes of the
      unions above the leaf ([pctx_wset]). *)
  Lemma unblock_tctx_vplace_slice_col_union {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke} (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_ucpos Ke → pctx_hnsl K → is_Some (pctx_uend K) →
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
    have ? := pctx_ucpos_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_col_unblock_ucpos _ Ke ty κ); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_ucpos_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      simpl. lia. }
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
    have -> : bkh = [] by apply Hvf; rewrite /pctx_uvfat Hu.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm.
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length (pctx_get K x₀) * syn_bsize 𝔄)
      by exact Hvl.
    iDestruct (slice_col_unblock_bown_ucpos Ke 0 ty κ ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKe Hvl'
      with "†κ [] Hb") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "[%Hins U]"; [solve_ndisj|].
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
    set dd := d'.
    have Hvl2 : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length ys' * syn_bsize 𝔄).
    { by rewrite /ys' length_zip_with Hl Nat.min_id. }
    iDestruct (slice_ofty_gho_split_ucpos Ke 0 ty ζm ys' with "Hb") as "(Gs & Hb)"; [done|exact Hvl2|].
    iDestruct (lc_weaken (dd + dd * (g' + 2) + (0 + (dd + 1) * (g' + 1)) + 1 + 1)
      with "£s") as "£s"; [rewrite /advance_credits; nia|].
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) dd g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, pctx_get K x₀ !! j = Some y → zs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ pctx_vpath K))) π = vπ z.1 π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 (pctx_get K x₀) zs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ pctx_vpath K))) π)
        (λ z π, vπ z.1 π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_wset_ucpos // big_sepL_fmap. done. }
    iDestruct ("Hb" with "Gs") as "Hb".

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
      have Hin0 : pctx_in Ke y by exact (Forall_lookup_1 _ _ _ _ Hins Hy).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      destruct (pctx_ucpos_wset Ke y z.1 z.2 ζm (fcode j ++ pctx_vpath K) (inl (PlaceIn z.1)) HKe Hin0) as [Hg Hrw].
      rewrite Hg Hrw. apply pctx_rfn_rsv_bset; [by apply pctx_swf_c, pctx_ucpos_swf|done|].
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_swf_c, pctx_ucpos_swf| |done|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ pctx_vpath K)))). }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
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


End slice_union_unblock.
