(** * Column unblock through union fields in [Owned] mode

The column unblock of [slice_union_unblock.v] (a column position [Ke] reached by the fields of
structs and the fields of unfolded unions, [pctx_ucpos]) for a uniform slice place that is the
whole pointee of a box, the unsized tail of a struct there, or a part of a split slice place there
([pctx_box_tail]), as [unblock_tctx_vplace_slice_col_own] does for the fields of structs. The
bytes given back by the inheritance of the blocked leaf of every element return to the counting
storages of the unions above the leaf and are written into the bytes of those unions in the value
of the element ([pctx_wset]); the bytes recorded for the slice in the box get them at the column of
every element ([vplace_col_finb]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_union_unblock.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pctx_acc place_own slice_unblock_place
  slice_unblock_own pctx_xacc slice_enum_unblock lty_forget slice_union_absorb.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_union_unblock_own.
  Context `{!typeG Σ}.

  Lemma pctx_rmk_none {𝔅 𝔄} (K: pctx 𝔅 𝔄) n : pctx_rmk K (replicate n None) = replicate n None.
  Proof. induction K; simpl; rewrite ?length_replicate //. Qed.

  (** ** One element *)

  (** The inheritance of the blocked leaf at the position [Ke] of an element (through union
      fields) gives back its bytes [fbs] and, at the lifetime of [ty], the leaf at a value [x'];
      the bytes return to the storages of the unions above the leaf and are written into the
      bytes of those unions in the value ([pctx_bset]); the tree of the element changes at the
      leaf only, to [fbs]. The old bytes of the leaf are [bπ] (pinned by a prophetic refinement),
      and the denotation of the refinement and [bπ] are those of [x'] and [fbs]. *)
  Lemma elem_col_unblock_ucpos_own {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
      m (ty: type 𝔇) κ y ζm q lr tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (syn_bsize 𝔄) → prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    ∃ bπ: proph (list fbyte), ⌜pctx_in Ke y ∧ pctx_umsep Ke y ζm q⌝ ∗ ⌜place_rfn_bpin lr bπ⌝ ∗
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
    intros HK Hl Hsh. have ? := pctx_ucpos_noref Ke HK. have ? := pctx_ucpos_swf Ke HK.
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
    iDestruct (pctx_obgownb_in with "Fr") as %Hin.
    iDestruct (bi.persistent_entails_r _ _ (pctx_obgownb_umsep Ke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      with "Fr") as "[Fr %Hms]".
    iDestruct (pctx_obgown_self Ke with "[%] Fr") as %Hself; [exact Hpmx|].
    iEval (rewrite (ltype_obownb_unfat (𝔄:=𝔇) bkh false (pctx_hfat Ke false)); [|by rewrite pctx_ucpos_hfat]) in "H".
    iEval (rewrite (ltype_obownb_xleaf bkh []); [|done]) in "H".
    iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb) in "H".
    iDestruct "H" as (bπ Htπh) "(_ & _ & %Hbl & %Hpin & Inh)".
    iMod (fupd_mask_mono with "(Inh †)") as (fv fbs) "[B U]"; [done|].
    have Hreg := pctx_ucpos_region Ke HK.
    iModIntro. iExists bπ. iSplit; [done|]. iSplit; [done|]. iSplit.
    { iPureIntro. intros π. destruct (Hself Hreg π) as [_ Hs]. rewrite Htπh /= in Hs. split_and!; [done|done|].
      rewrite Hlen0 syn_vbsize_sized //; try apply sized. }
    iApply (guarded_upd_mono with "[B Fr] U").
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
      eq_refl Hpm' Hpmx with "Fr") as (tπ') "(Fr & %Hb & %Hmk)".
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
      [done|by apply pctx_tpmok_c|exact Hpmx''|done|].
    iMod (pctx_obgownb_xret Ke lazyE [] with "[] Fr Bs") as "[Fr Bs]";
      [apply bkN_lazyE|done|by apply pctx_tpmok_c|done|exact Hpmx''|iApply bk_wf_nil|].
    iDestruct ("Cl" with "Bs") as "Hh". iModIntro.
    iExists x', fbs, (d1 + k), g1, tπ'.
    iSplit.
    { iApply (persistent_time_receipt_mono with "⧖'"). rewrite /k (pctx_mode_add Ke m). lia. }
    iSplitL "Eqz"; [by iApply place_rfn_brel_eqz|].
    iSplit.
    { iPureIntro. split; [done|]. intros π. rewrite (Hb π) (Hmk π) (Is_true_true_1 _ Hreg).
      by rewrite bt_marks_leaf Hlf pctx_rmk_none. }
    have Hsh' : prfn_lshape (OfTy ty) (inl (PlaceIn x')) by solve_lshape.
    iApply (ltype_obown_gplug_close Ke [] false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn x')) (pctx_bset Ke y 0 fbs) ζm q (λ _, bt_leaf fbs) bkh tπ' _ _ tid l Hsh' Hpmx').
    rewrite Hpm'. iSplitR "Fr"; [|iExact "Fr"].
    rewrite (ltype_obownb_unfat (𝔄:=𝔇) bkh false (pctx_hfat Ke false)); [|by rewrite pctx_ucpos_hfat].
    iExact "Hh".
  Qed.

  (** ** The elements and the node *)

  Local Notation brfn Ke y ζm q j := (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))).

  (** The elements at the offsets [k + j]; [cs !!! j] are the old bytes of the leaf of the
      element [j], [(zs !!! j).2] the bytes its inheritance gave back. *)
  Lemma elems_col_unblock_ucpos_own {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
      m (ty: type 𝔇) κ ζm q k (ys: list (~~𝔄)) tπs d g R tid l :
    pctx_ucpos Ke →
    (∀ j, j < length ys → ptr_valid_range (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄)) →
    [†κ] -∗ ⧖R -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ)))
      (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (brfn Ke y ζm q (k + j))))
      tπ d g tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
    ∃ cs: list (proph (list fbyte)), ⌜length cs = length ys⌝ ∗
      ⌜Forall (pctx_in Ke) ys ∧ ∀ j y, ys !! j = Some y → pctx_umsep Ke y ζm (fcode (k + j) ++ q)⌝ ∗
      ⌜∀ j y tπ c, ys !! j = Some y → tπs !! j = Some tπ → cs !! j = Some c →
        place_rfn_bpin (brfn Ke y ζm q (k + j)) c ∧
        ∀ π, list_inserts (pctx_hole_offset Ke y) (c π) (bt_bytes (tπ π)) = bt_bytes (tπ π) ∧
          length (c π) = syn_bsize 𝔇 ∧ length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (~~𝔇 * list fbyte)) d' g' tπs' R',
        ⌜length zs = length ys ∧ length tπs' = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧
          (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R'⌝ ∗ ⧖R' ∗
        ▷ ([∗ list] j ↦ y; z ∈ ys; zs,
          (λ π, (place_rfn_den (brfn Ke y ζm q (k + j)) π, (cs !!! j) π)) :==
          (λ π, (vπ z.1 π, z.2))) ∗
        ⌜∀ j y z tπ tπ', ys !! j = Some y → zs !! j = Some z → tπs !! j = Some tπ → tπs' !! j = Some tπ' →
          length z.2 = syn_bsize 𝔇 ∧ ∀ π,
          bt_bytes (tπ' π) = list_inserts (pctx_hole_offset Ke y) z.2 (bt_bytes (tπ π)) ∧
          bt_marks (tπ' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
            (bt_marks (tπ π))⌝ ∗
        [∗ list] j ↦ y; tπ ∈ zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs; tπs',
          ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
          (pctx_pat Ke (lty_pat (OfTy ty)))
          (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (PlaceIn (pctx_get Ke y))))
          tπ d' g' tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)).
  Proof.
    intros HK. revert k tπs. induction ys as [|y ys IH]; intros k tπs Hv; iIntros "#† #⧖ H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro. iExists []. iSplit; [done|].
      iSplit; [iPureIntro; split; [done|by intros ??]|].
      iSplit; [iPureIntro; by intros ????|].
      iApply guarded_upd_intro. iModIntro. iExists [], d, g, [], R. iFrame "⧖".
      iSplit; [iPureIntro; simpl; lia|]. iSplit; [by iIntros "!>"|]. iSplit; [iPureIntro; by intros ??????|done].
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r.
      iMod (elem_col_unblock_ucpos_own with "† H1") as (bπ [Hin1 Hms1] Hpin Hs) "U1";
        [done|by move: (Hv 0 ltac:(simpl; lia)); rewrite Nat.add_0_r|exact (lty_rfn_lshape (UniqBlocked _ _) _ _ _)|].
      iMod (IH (S k) with "† ⧖ [H]") as (cs Hcl [Hin2 Hms2] Hcs) "U2".
      { intros j Hj. replace (S k + j) with (k + S j) by lia. apply Hv. simpl. lia. }
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iModIntro. iExists (bπ :: cs). iSplit; [iPureIntro; simpl; lia|].
      iSplit.
      { iPureIntro. split; [by constructor|]. intros [|j] y' Hy; simpl in Hy.
        - injection Hy as <-. by rewrite Nat.add_0_r.
        - replace (k + S j) with (S k + j) by lia. by apply Hms2. }
      iSplit.
      { iPureIntro. intros [|j] y' tπ' c Hy Htπ Hc; simpl in Hy, Htπ, Hc.
        - injection Hy as <-. injection Htπ as <-. injection Hc as <-. rewrite Nat.add_0_r. by split.
        - replace (k + S j) with (S k + j) by lia. by apply (Hcs j y' tπ' c). }
      iDestruct (guarded_upd_sep with "U1 U2") as "U".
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
      { iPureIntro. intros [|j] y' z tπ' tπ'' Hy Hz Htπ Htπ'; simpl in Hy, Hz, Htπ, Htπ'.
        - injection Hy as <-. injection Hz as <-. injection Htπ as <-. injection Htπ' as <-. exact Ht1.
        - exact (Ht2 j y' z tπ' tπ'' Hy Hz Htπ Htπ'). }
      cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
      + destruct (pctx_ucpos_wset Ke y x1 fb1 ζm (fcode k ++ q) (inl (PlaceIn x1)) HK Hin1) as [Hg Hr].
        simpl. rewrite Hg Hr.
        iApply (ltype_bown_owned_depth_mono with "H1"); lia.
      + iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". rewrite Nat.add_succ_r.
        iApply (ltype_bown_owned_depth_mono with "H"); lia.
  Qed.

  (** The node: the old trees of the elements [tπs] and the new ones [tπs']. *)
  Lemma slice_col_unblock_own_ucpos {iv: bool} {o v} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄)
      `{!PctxUExcl Ke} m (ty: type 𝔇) κ ζm (ys: list (~~𝔄)) q tπ d g R tid l :
    pctx_ucpos Ke → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    [†κ] -∗ ⧖R -∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) m
      (lty_pat (SliceLty (pctx_plug Ke (UniqBlocked ty κ))))
      (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) tπ d g tid l ={lazyB}=∗
    ∃ (cs: list (proph (list fbyte))) tπs, ⌜length cs = length ys ∧ length tπs = length ys⌝ ∗
      ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
      ⌜Forall (pctx_in Ke) ys ∧ ∀ j y, ys !! j = Some y → pctx_umsep Ke y ζm (fcode j ++ q)⌝ ∗
      ⌜∀ j y tπj c, ys !! j = Some y → tπs !! j = Some tπj → cs !! j = Some c →
        place_rfn_bpin (brfn Ke y ζm q j) c ∧
        ∀ π, list_inserts (pctx_hole_offset Ke y) (c π) (bt_bytes (tπj π)) = bt_bytes (tπj π) ∧
          length (c π) = syn_bsize 𝔇 ∧ length (bt_bytes (tπj π)) = syn_bsize 𝔄⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (~~𝔇 * list fbyte)) d' g' tπs' R',
        ⌜length zs = length ys ∧ length tπs' = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧
          (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R'⌝ ∗ ⧖R' ∗
        ▷ ([∗ list] j ↦ y; z ∈ ys; zs,
          (λ π, (place_rfn_den (brfn Ke y ζm q j) π, (cs !!! j) π)) :==
          (λ π, (vπ z.1 π, z.2))) ∗
        ⌜∀ j y z tπj tπj', ys !! j = Some y → zs !! j = Some z → tπs !! j = Some tπj → tπs' !! j = Some tπj' →
          length z.2 = syn_bsize 𝔇 ∧ ∀ π,
          bt_bytes (tπj' π) = list_inserts (pctx_hole_offset Ke y) z.2 (bt_bytes (tπj π)) ∧
          bt_marks (tπj' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
            (bt_marks (tπj π))⌝ ∗
        ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
          (lty_pat (SliceLty (pctx_plug Ke (OfTy ty))))
          (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) (zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs) ζm q)
          (elems_tree tπs') d' g' tid l).
  Proof.
    iIntros (HK Hl) "#† #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    iDestruct (big_sepL2_length with "H") as %Hlt.
    have Hv : ∀ j, j < length ys → ptr_valid_range (l +ₗ ((0 + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
    { intros j Hj. apply (ptr_valid_range_shift _ _ _ _ Hl). simpl. nia. }
    iMod (elems_col_unblock_ucpos_own Ke m ty κ ζm q 0 ys tπs with "† ⧖ [H]") as (cs Hcl Hms Hcs) "U";
      [done|exact Hv|..].
    { iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
      rewrite lty_rfn_plug lty_pat_plug. iExact "H". }
    iModIntro. iExists cs, tπs. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    iApply (guarded_upd_mono with "[] U").
    iIntros "(%zs & %d' & %g' & %tπs' & %R' & %Hl' & ⧖' & Eqz & %Hts & H) !>".
    iExists zs, d', g', tπs', R'. iFrame "⧖' Eqz". iSplit; [done|]. iSplit; [done|].
    iExists tπs'. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
    rewrite lty_rfn_plug lty_pat_plug. iExact "H".
  Qed.

  (** ** Masks *)

  (** The mask of an element whose leaf at [Ke] (through union fields) has the refinement [lr]:
      the mask of [lr] at its offset in the mask of the element with an unblocked leaf. *)
  Lemma elem_bmask_leaf_ucpos {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) y ζm q (lr: place_rfn 𝔇) l π :
    pctx_ucpos Ke → pctx_in Ke y → pctx_umsep Ke y ζm q → ptr_valid_range l (syn_bsize 𝔄) →
    prfn_bmask (pctx_rfn Ke y ζm q (inl lr)) (syn_bsize 𝔄) π =
      list_inserts (pctx_hole_offset Ke y) (place_rfn_bmask lr (syn_bsize 𝔇) π)
        (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π) ∧
    pctx_hole_offset Ke y + syn_bsize 𝔇 ≤ syn_bsize 𝔄.
  Proof.
    intros HK Hin Hms Hl.
    have Hl' : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    have Hreg := pctx_ucpos_region Ke HK.
    have Hsw := pctx_swf_c Ke (pctx_ucpos_swf Ke HK). have Htp := pctx_tpmok_c Ke (pctx_ucpos_swf Ke HK).
    destruct (pctx_hfits_valid Ke y ζm q l Hreg Hin Hsw Htp Hl') as (Hf & Hb & Hs).
    have Hpm : prfn_pmeta (inl (PlaceIn (pctx_get Ke y))) = syn_pmeta (pctx_get Ke y).
    { apply (prfn_pmeta_inl (PlaceIn (pctx_get Ke y))). }
    have Hpm' : prfn_pmeta (inl lr) = prfn_pmeta (inl (PlaceIn (pctx_get Ke y))).
    { apply prfn_pmeta_eq_sized. apply sized. }
    rewrite -Hpm in Hf Hs.
    rewrite (prfn_bmask_plug Ke y ζm q _ _ (syn_bsize 𝔄) π Hreg Hin Hsw Htp Hf Hpm' Hpm Hms).
    rewrite (syn_vbsize_sized y) in Hs Hb; [|apply sized..].
    rewrite (syn_vbsize_sized (pctx_get Ke y)) in Hs Hb; [|apply sized..].
    rewrite Hs prfn_bmask_inl. done.
  Qed.

  (** The mask of a new element: that of the old element with an unblocked leaf. *)
  Lemma elem_bmask_wset_ucpos {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) y (z: ~~𝔇 * list fbyte) ζm q l π :
    pctx_ucpos Ke → pctx_in Ke y → pctx_umsep Ke y ζm q → ptr_valid_range l (syn_bsize 𝔄) →
    prfn_bmask (pctx_rfn Ke (pctx_wset Ke y z.1 z.2) ζm q (inl (PlaceIn (pctx_get Ke (pctx_wset Ke y z.1 z.2)))))
      (syn_bsize 𝔄) π =
      list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
        (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π).
  Proof.
    intros HK Hin Hms Hl.
    destruct (pctx_ucpos_wset Ke y z.1 z.2 ζm q (inl (PlaceIn z.1)) HK Hin) as [Hg Hw].
    rewrite Hg Hw. rewrite (proj1 (pctx_rfn_bset Ke y 0 z.2 ζm q _ (pctx_swf_c Ke (pctx_ucpos_swf Ke HK)))).
    exact (proj1 (elem_bmask_leaf_ucpos Ke y ζm q (PlaceIn z.1) l π HK Hin Hms Hl)).
  Qed.

  (** ** The rule *)

  (** The column unblock at a column position [Ke] reached by the fields of structs and the fields
      of unfolded unions ([pctx_ucpos]) without valid overlapping siblings ([PctxUExcl Ke]), at the
      whole pointee of a box, the unsized tail of a struct there, or a part of a split slice place
      there ([pctx_box_tail], below any steps): after [κ], the column [Ke] of every element is given
      back, as in [unblock_tctx_vplace_slice_col_union], and the bytes recorded for the slice in the
      box get the final bytes of the column ([vplace_col_finb]). *)
  Lemma unblock_tctx_vplace_slice_col_union_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke} (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_ucpos Ke → pctx_hnsl K → pctx_box_tail K = true →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_col_finb K Ke x π))
            (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x.1) zs) ∧
          ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
            vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hh Hbw Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_box_tail_uend K Hbw.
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
    iDestruct (slice_col_unblock_own_ucpos Ke mh ty κ ζm ys q tπh dh gh D tid _ HKe Hvl' with "†κ ⧖0 Hb") as "U".
    iMod (fupd_mask_mono with "U") as (cs tπs [Hcl Hlt] Ht [Hins Hms] Hcs) "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U")
      as "(H2 & %zs & %d' & %g' & %tπs' & %R' & (%Hl & %Hlt' & %Hd' & %Hg' & %HR & %Hdd & %Hgg) & #⧖1 & Eqz & %Hts & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    (* One receipt for the credits of the laters and of the share, the others for the depth. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]"; [solve_ndisj|].
    iDestruct (lc_weaken (mh + 1 + (d' + d' * (g' + 2) + (0 + (d' + 1) * (g' + 1)) + 1 + 1)) with "£")
      as "[[£m £e] £s]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    set ys' := zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs.
    have Hly' : length ys' = length ys by rewrite /ys' length_zip_with Hl Nat.min_id.
    have Hvl2 : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length ys' * syn_bsize 𝔄) by rewrite Hly'.
    iDestruct (slice_ofty_gho_split_ucpos Ke mh ty ζm ys' with "Hb") as "[Gs Hb]"; [done|exact Hvl2|].
    iEval (rewrite -big_sepL_laterN) in "Gs". iMod (lc_fupd_elim_laterN with "£m Gs") as "Gs".
    set Fj := λ (j: nat) (y: ~~𝔄) (π: proph_asn),
      (place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π, (cs !!! j) π).
    set Vj := λ (j: nat) (z: ~~𝔇 * list fbyte) (π: proph_asn), (vπ z.1 π, z.2).
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) d' g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, ys !! j = Some y → zs !! j = Some z → Fj j y π = Vj j z π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded_i ⊤ (↑NllftG) n G0 ys zs Fj Vj with "Gt £ Eqz [Ws] G0");
        [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_wset_ucpos // big_sepL_fmap. iApply (big_sepL_impl with "Ws").
      iIntros "!>" (j z _) "(%wπ & %Hd & Ow)". iExists (λ π, (wπ π, z.2)). iSplit.
      - iPureIntro. intros π π' Heq. simpl. by rewrite (Hd π π' Heq).
      - iApply (proph_obs_impl with "Ow")=> π Hπ. by rewrite /Vj Hπ. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_impl with "Gs"). iIntros "!>" (j z _) "G". by iApply bi.laterN_intro. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (ne - 1 + S R').
    iCombine "⧖0 ⧖2" as "⧖D".
    (* The bytes recorded for the slice in the box, and the new ones. *)
    destruct (pctx_box_tail_bget K (length ys * syn_bsize 𝔄) x₀ Hbw) as [F HF].
    have Hlen : ∀ j tπj, tπs !! j = Some tπj → ∀ π, length (bt_bytes (tπj π)) = syn_bsize 𝔄.
    { intros j tπj Htj π. have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2; rewrite -Hlt; eapply lookup_lt_Some.
      have [c Hc] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      by destruct (Hcs j y tπj c Hy Htj Hc) as [_ Hc']; destruct (Hc' π) as (_ & _ & ?). }
    have Hnt : ∀ π, length (bt_bytes (tπh π)) = length ys * syn_bsize 𝔄.
    { intros π. rewrite Ht bt_bytes_elems_tree (length_concat_const (syn_bsize 𝔄)); [by rewrite length_fmap Hlt|].
      apply Forall_lookup=> j B. rewrite list_lookup_fmap. destruct (tπs !! j) as [tπj|] eqn:Htj; [|done].
      intros [= <-]. by apply (Hlen j tπj). }
    have Hbr : ∀ π, bt_bytes (tπh π) = prfn_breg (lty_rfn lt ys ζm q) F π ∧ bmark_ok (bt_marks (tπh π)) F.
    { intros π. destruct (proj2 Hagr _ F π (Hnt π) HF) as [H1 H2]. split; [done|].
      by rewrite (pctx_box_tail_bmk K _ Hbw) in H2. }
    have HFbs : ∀ (j: nat) (z: ~~𝔇 * list fbyte), zs !! j = Some z → default [] (snd <$> zs !! j) = z.2.
    { intros j z Hz. by rewrite Hz. }
    have Hlj : ∀ j, j < length ys → ptr_valid_range (pctx_vloc K (lty_size lt) x₀ +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
    { intros j Hj. apply (ptr_valid_range_shift _ _ _ _ Hvl'). nia. }
    set fb := concat (imap (λ j y, list_inserts (pctx_hole_offset Ke y) (default [] (snd <$> zs !! j))
      (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F)) ys).
    have Hnew : ∀ π, bt_bytes (elems_tree tπs' π) = prfn_breg (lty_rfn lt' ys' ζm q) fb π ∧
        length fb = length (bt_bytes (tπh π)) ∧ bmark_ok (bt_marks (elems_tree tπs' π)) fb ∧
        ∀ j y tπj, ys !! j = Some y → tπs !! j = Some tπj →
          bt_bytes (tπj π) = bover (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q)
            (inl (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))))) (syn_bsize 𝔄) π)
            (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F).
    { intros π. refine (col_unblock_bytes_gen Ke ty κ ζm q ys ys' (λ j, default [] (snd <$> zs !! j)) tπs tπs' tπh F π Hlt Hlt' Hly' Ht
        Hlen _ _ _ (proj1 (Hbr π)) (proj2 (Hbr π))).
      - intros j y tπj tπj' Hy Htj Htj'.
        have [z Hz] : is_Some (zs !! j) by apply lookup_lt_is_Some_2; rewrite Hl; eapply lookup_lt_Some.
        rewrite (HFbs j z Hz). exact (Hts j y z tπj tπj' Hy Hz Htj Htj').
      - intros j y Hy. apply (elem_bmask_leaf_ucpos Ke y ζm (fcode j ++ q) _ _ π HKe
          (Forall_lookup_1 _ _ _ _ Hins Hy) (Hms j y Hy) (Hlj j (lookup_lt_Some _ _ _ Hy))).
      - intros j y y' Hy Hy'. rewrite /ys' lookup_zip_with Hy /= in Hy'.
        destruct (zs !! j) as [z|] eqn:Hz; [|done]. injection Hy' as <-.
        exact (elem_bmask_wset_ucpos Ke y z ζm (fcode j ++ q) _ π HKe
          (Forall_lookup_1 _ _ _ _ Hins Hy) (Hms j y Hy) (Hlj j (lookup_lt_Some _ _ _ Hy))). }
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm q) d' g' Dn [] 1%Qp True%I (Some fb) (elems_tree tπs')
      with "[%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [] [Hb]") as "(Own & H1 & _)".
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
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_swf_c, pctx_ucpos_swf| |intros ζ Hζ; set_solver|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ pctx_vpath K)))). }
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
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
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
    - f_equal. rewrite /pctx_xset. f_equal. rewrite /vplace_col_finb /= -/ys HF /=. rewrite /fb.
      f_equal. apply imap_ext=> j y Hy.
      change (false :: replicate j true ++ pctx_vpath K) with (fcode j ++ q).
      have Hj : j < length ys by eapply lookup_lt_Some.
      have [z Hz] : is_Some (zs !! j) by apply lookup_lt_is_Some_2; rewrite Hl; exact Hj.
      have [tπj Htj] : is_Some (tπs !! j) by apply lookup_lt_is_Some_2; rewrite Hlt; exact Hj.
      have [c Hc] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; exact Hj.
      rewrite (HFbs j z Hz).
      destruct (Hcs j y tπj c Hy Htj Hc) as [Hpin Hc'].
      have Hoj := Ho j y z Hy Hz. rewrite /Fj /Vj (list_lookup_total_correct _ _ _ Hc) in Hoj.
      injection Hoj as Hoj1 Hoj2.
      destruct (Hc' π) as (Hself & Hlc & Hlt0).
      destruct (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) as [y0|x0 f0 fb0] eqn:Hr.
      + (* Nothing was lent from the leaf: its bytes do not change. *)
        rewrite -Hoj2.
        destruct (elem_bmask_leaf_ucpos Ke y ζm (fcode j ++ q) (PlaceIn y0) _ π HKe
          (Forall_lookup_1 _ _ _ _ Hins Hy) (Hms j y Hy) (Hlj j Hj)) as [Hm _].
        destruct (Hnew π) as (_ & _ & _ & Hsl). specialize (Hsl j y tπj Hy Htj). rewrite Hr Hm /= in Hsl.
        rewrite Hsl in Hself.
        have Hid : list_inserts (pctx_hole_offset Ke y) (c π) (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F) =
          list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F.
        { apply (inserts_self_none _ _ (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y))))
            (syn_bsize 𝔄) π)).
          { have Hlf : j * syn_bsize 𝔄 + syn_bsize 𝔄 ≤ length F.
            { destruct (Hbr π) as [Hb1 _]. rewrite -(prfn_breg_length (lty_rfn lt ys ζm q) F π) -Hb1 Hnt. nia. }
            by rewrite length_prfn_bmask length_list_slice_le. }
          rewrite Hlc. exact Hself. }
        by rewrite Hid.
      + try rewrite Hr in Hpin. by rewrite -Hoj2 (Hpin π).
    - intros j y z Hy Hz. have Hoj := Ho j y z Hy Hz. rewrite /Fj /Vj in Hoj. by injection Hoj as ? _.
  Qed.
End slice_union_unblock_own.
