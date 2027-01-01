(** * Column unblock: a blocked column of a uniform slice place is given back

After [κ], the column [Ke] of the elements of [SliceLty (pctx_plug Ke (UniqBlocked ty κ))]
(blocked by [type_vplace_slice_absorb_instr]) is unblocked at once: the inheritance of the
blocked leaf of every element is fired, which gives back its bytes and, at the lifetime of
[ty], its value and ghost state; the element of a real lender gets its final value, the
other elements the value of their refinement. The equalizers of the leaves give observations
with the tokens of the dependencies of the new values, from a share of all leaves at a fresh
lifetime ([share_guarded_list]). See [design_docs/slice-unfold-design.md], §3.4 rule 6. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_absorb_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  place_read place_puniq uniq_cmra.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_unblock_place.
  Context `{!typeG Σ}.

  (** ** The elements *)

  (** The inheritance of the blocked leaf at the position [Ke] of an element gives back the
      leaf at a value [x'], at depths not below the old ones; the denotation of the refinement
      of the blocked leaf is the value of [x'] (a [▷] equalizer). *)
  Lemma elem_col_unblock {iv: bool} {𝔅 𝔄} `{Hs: !Sized 𝔅} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) κ x ζm q lr
      tπ d g tid l :
    pctx_fields Ke →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke x ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ x' d' g' tπ', ⌜d ≤ d' ∧ g ≤ g'⌝ ∗ ⧖((m + S d') `max` g') ∗
      ▷ ((λ π, place_rfn_den lr π) :== (λ π, vπ x' π)) ∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke x ζm q (inl (PlaceIn x'))) tπ' d' g' tid l).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, x, q, tπ, l, HK, ty, lr, Hs |- *; simpl in HK; try done.
    - iIntros "#† #⧖ H". cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb lty_pat].
      rewrite /bleaf /leaf_bownb. iDestruct "H" as (bπ _) "(_ & _ & _ & _ & Inh)".
      iMod (fupd_mask_mono with "(Inh †)") as (fv fbs) "[B U]"; [done|].
      iModIntro. iApply (guarded_upd_mono with "[B] U").
      iIntros "(%d' & %g' & #⧖' & %x' & %Hfv & Eqz & Gho) !>".
      iExists x', (d `max` d'), (g `max` g'), (λ _, bt_leaf fbs).
      iSplit; [iPureIntro; lia|]. iCombine "⧖ ⧖'" as "⧖2". iSplit.
      { iApply (persistent_time_receipt_mono with "⧖2"). lia. }
      iSplitL "Eqz".
      { iDestruct (place_rfn_brel_eqz with "Eqz") as "Eqz". iNext.
        iDestruct (proph_eqz_fst_const with "Eqz") as "Eqz". iExact "Eqz". }
      rewrite /ofty_rel_bb /ofty_owned_atb /bkfrz. iExists (λ _, fbs). iSplit; [done|].
      iExists x', fbs. iSplit; [done|]. iSplit; [done|].
      iDestruct (fbytes_at_rfbytes_at ty x' with "B") as "B".
      rewrite (rfbytes_at_vbytes_frz _ _ _ x') // vbytes_frz_sized. iDestruct "B" as "[_ $]".
      iApply (bi.laterN_mono with "Gho"). iIntros "G".
      iDestruct (ty_gho_own_depth_mono _ _ _ (d `max` d') (g `max` g') with "G") as "[$ _]"; lia.
    - apply andb_True in HK as [Hu HK]. destruct u; [done|].
      iIntros "#† #⧖ H". cbn [pctx_plug pctx_pat pctx_rfn]. rewrite (ltype_obown_gstruct_field []).
      iDestruct "H" as (tπsb tπk tπsa bs Ht) "(B & K & A & P)".
      iMod (IH with "† ⧖ K") as "U"; [done|]. iModIntro.
      iApply (guarded_upd_mono with "[B A P] U").
      iIntros "(%x' & %d' & %g' & %tπk' & [%Hd %Hg] & ⧖' & Eqz & K) !>".
      iExists x', d', g', _. iFrame "⧖' Eqz". iSplit; [done|].
      rewrite (ltype_obown_gstruct_field []). iExists tπsb, tπk', tπsa, bs.
      iSplit; [iPureIntro; intros π; reflexivity|].
      iFrame "K P". iSplitL "B"; [by iApply (fields_obown_depth_mono with "B")|].
      by iApply (fields_ogbown_depth_mono with "A").
  Qed.

  Lemma pctx_fields_in {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x : pctx_fields Ke → pctx_in Ke x.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, HK |- *; simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_swf {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → pctx_swf Ke.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  (** The elements at the offsets [k + j]. *)
  Lemma elems_col_unblock {iv: bool} {𝔅 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) κ ζm q k
      (ys: list (~~𝔄)) tπs d g tid l :
    pctx_fields Ke →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ)))
      (pctx_rfn Ke y ζm (fcode (k + j) ++ q)
        (inl (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode (k + j) ++ q)))))
      tπ d g tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ xs d' g' tπs', ⌜length xs = length ys ∧ d ≤ d' ∧ g ≤ g'⌝ ∗
      ⧖((m + S d') `max` g') ∗
      ▷ ([∗ list] j ↦ y; x ∈ ys; xs,
        (λ π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode (k + j) ++ q))) π) :==
        (λ π, vπ x π)) ∗
      [∗ list] j ↦ y; tπ ∈ zip_with (pctx_set Ke) ys xs; tπs',
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
        (pctx_pat Ke (lty_pat (OfTy ty)))
        (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (PlaceIn (pctx_get Ke y))))
        tπ d' g' tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)).
  Proof.
    intros HK. have ? := pctx_fields_noshr Ke HK.
    revert k tπs. induction ys as [|y ys IH]; intros k tπs; iIntros "#† #⧖ H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro.
      iApply guarded_upd_intro. iModIntro. iExists [], d, g, []. iFrame "⧖".
      iSplit; [done|]. iSplit; [by iIntros "!>"|done].
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r.
      iMod (elem_col_unblock with "† ⧖ H1") as "U1"; [done|].
      iMod (IH (S k) with "† ⧖ [H]") as "U2".
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iModIntro. iDestruct (guarded_upd_sep with "U1 U2") as "U".
      iApply (guarded_upd_mono with "[] U").
      iIntros "[(%x1 & %d1 & %g1 & %tπ1 & %Hd1 & #⧖1 & Eqz1 & H1)
        (%xs & %d2 & %g2 & %tπs2 & %Hd2 & #⧖2 & Eqz2 & H2)] !>".
      iExists (x1 :: xs), (d1 `max` d2), (g1 `max` g2), (tπ1 :: tπs2).
      iSplit; [iPureIntro; simpl; lia|]. iCombine "⧖1 ⧖2" as "⧖3".
      iSplit; [iApply (persistent_time_receipt_mono with "⧖3"); lia|].
      iSplitL "Eqz1 Eqz2".
      { iNext. rewrite big_sepL2_cons Nat.add_0_r. iFrame "Eqz1".
        iApply (big_sepL2_mono with "Eqz2"). intros j y' x' _ _. by rewrite Nat.add_succ_r. }
      cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
      + rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
        iApply (ltype_bown_owned_depth_mono with "H1"); lia.
      + iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". rewrite Nat.add_succ_r.
        iApply (ltype_bown_owned_depth_mono with "H"); lia.
  Qed.

  (** The node: the uniform slice place with the blocked column to the one with the column
      unblocked, at the values [pctx_set Ke y x] of the elements. *)
  Lemma slice_col_unblock_bown {iv: bool} {o v} {𝔅 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) κ ζm
      (ys: list (~~𝔄)) q tπ d g tid l :
    pctx_fields Ke →
    [†κ] -∗ ⧖((m + S d) `max` g) -∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) m
      (lty_pat (SliceLty (pctx_plug Ke (UniqBlocked ty κ))))
      (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) tπ d g tid l ={lazyB}=∗
    guarded_upd lazyE @[ty_lft ty] (∃ xs d' g' tπ', ⌜length xs = length ys ∧ d ≤ d' ∧ g ≤ g'⌝ ∗
      ⧖((m + S d') `max` g') ∗
      ▷ ([∗ list] j ↦ y; x ∈ ys; xs,
        (λ π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π) :==
        (λ π, vπ x π)) ∗
      ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
        (lty_pat (SliceLty (pctx_plug Ke (OfTy ty))))
        (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) (zip_with (pctx_set Ke) ys xs) ζm q) tπ' d' g' tid l).
  Proof.
    iIntros (HK) "#† #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    iMod (elems_col_unblock Ke m ty κ ζm q 0 ys tπs with "† ⧖ [H]") as "U"; [done| |].
    { iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
      rewrite lty_rfn_plug lty_pat_plug. iExact "H". }
    iModIntro. iApply (guarded_upd_mono with "[] U").
    iIntros "(%xs & %d' & %g' & %tπs' & %Hl & ⧖' & Eqz & H) !>".
    iExists xs, d', g', (elems_tree tπs'). iFrame "⧖' Eqz". iSplit; [done|].
    iExists tπs'. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
    rewrite lty_rfn_plug lty_pat_plug. iExact "H".
  Qed.
  (** ** The ghost ownership of the unblocked leaves *)

  Lemma ofty_gho_split {iv: bool} {𝔅} m (ty: type 𝔅) x tπ d g tid l :
    ltype_obownb [] true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l -∗
    ▷^m ty.(ty_gho_own) x d g tid ∗ (▷^m ty.(ty_gho_own) x d g tid -∗
      ltype_obownb [] true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l).
  Proof.
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb /bkfrz.
    iIntros "(%bπ & %Ht & %x' & %fbs & %Hx & %Hb & B & G)". simpl in Hx. subst x'.
    iFrame "G". iIntros "G". iExists bπ. iSplit; [done|]. iExists x, fbs. by iFrame.
  Qed.

  Lemma obown_plug_fields_gho {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) x w ζm q tπ d g tid l :
    pctx_fields Ke →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn w))) tπ d g tid l -∗
    ▷^m ty.(ty_gho_own) w d g tid ∗ (▷^m ty.(ty_gho_own) w d g tid -∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
        (pctx_rfn Ke x ζm q (inl (PlaceIn w))) tπ d g tid l).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, x, q, tπ, l, HK, ty, w |- *; simpl in HK; try done.
    { iApply ofty_gho_split. }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite (ltype_obown_gstruct_field []).
    iIntros "(%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
    iDestruct (IH with "K") as "[$ Cl]"; [done|]. iIntros "G". iExists tπsb, tπk, tπsa, bs.
    iSplit; [done|]. iFrame "B A P". by iApply "Cl".
  Qed.

  (** The uniform slice place with the column [Ke] unblocked gives the ghost ownership of the
      leaves of the column, and takes it back. *)
  Lemma slice_ofty_gho_split {iv: bool} {o v} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) ζm
      (zs: list (~~𝔄)) q tπ d g tid l :
    pctx_fields Ke →
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
      (lty_pat (SliceLty (pctx_plug Ke (OfTy ty)))) (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) zs ζm q)
      tπ d g tid l -∗
    ([∗ list] z ∈ zs, ▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid) ∗
    (([∗ list] z ∈ zs, ▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid) -∗
      ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
        (lty_pat (SliceLty (pctx_plug Ke (OfTy ty)))) (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) zs ζm q)
        tπ d g tid l).
  Proof.
    iIntros (HK) "H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ z; tπj ∈ zs; tπs, ▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid ∗
      (▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (lty_pat (pctx_plug Ke (OfTy ty)))
          (lty_rfn (pctx_plug Ke (OfTy ty)) z ζm (fcode j ++ q)) tπj d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)))%I
      with "[H]" as "H".
    { iApply (big_sepL2_impl with "H"). iIntros "!>" (j z tπj _ _) "H".
      rewrite lty_rfn_plug lty_pat_plug. cbn [lty_rfn].
      by iApply (obown_plug_fields_gho with "H"). }
    iDestruct (big_sepL2_sep with "H") as "[Gs Cls]".
    iDestruct (big_sepL2_length with "Gs") as %Hlt.
    rewrite big_sepL2_const_sepL_l. iDestruct "Gs" as "[_ $]". iIntros "Gs".
    iExists tπs. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ z; tπj ∈ zs; tπs, ▷^m ty.(ty_gho_own) (pctx_get Ke z) d g tid)%I
      with "[Gs]" as "Gs".
    { rewrite big_sepL2_const_sepL_l. by iFrame. }
    iDestruct (big_sepL2_sep with "[$Gs $Cls]") as "B".
    iApply (big_sepL2_impl with "B"). iIntros "!>" (j z tπj _ _) "[G Cl]". by iApply "Cl".
  Qed.

  Lemma fmap_get_zip_set {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (ys: list (~~𝔄)) (xs: list (~~𝔅)) :
    pctx_fields Ke → length xs = length ys → pctx_get Ke <$> zip_with (pctx_set Ke) ys xs = xs.
  Proof.
    intros HK. revert xs. induction ys as [|y ys IH]; intros [|x xs] Hl; simpl in *; try done; try lia.
    rewrite pctx_get_set; [|by apply pctx_fields_in]. f_equal. apply IH. lia.
  Qed.

  (** ** Observations from the equalizers of a column *)

  Local Lemma proph_dep_incl {A} (vπ: proph A) ζl ζl' :
    vπ ./ ζl → (∀ζ, ζ ∈ ζl → ζ ∈ ζl') → vπ ./ ζl'.
  Proof. move=> Dep Incl ?? Eqv. apply Dep=> ??. by apply Eqv, Incl. Qed.

  (** The guarded prophecies of a list of values, at one list of variables. *)
  Lemma proph_grd_list {X A} R n (ws: list X) (vπ: X → proph A) :
    ([∗ list] w ∈ ws, proph_grd R n (vπ w)) -∗
    ∃ ζL, (∀ ζ, ⌜ζ ∈ ζL⌝ -∗ R &&{↑NllftG; n}&&> 1:[ζ]) ∗
      [∗ list] w ∈ ws, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ w π = wπ π⟩.
  Proof.
    iIntros "L". iInduction ws as [|w ws] "IH".
    { iExists []. iSplit; [|done]. iIntros (ζ Hζ). by apply elem_of_nil in Hζ. }
    iDestruct "L" as "[(%wπ & %ζl & %Hd & #Obs & #Gs) L]".
    iDestruct ("IH" with "L") as (ζL) "[#GL L]".
    iExists (ζl ++ ζL). iSplit.
    - iIntros (ζ Hζ). apply elem_of_app in Hζ as [Hζ|Hζ]; [|by iApply "GL"].
      by iApply (big_sepL_elem_of with "Gs").
    - iSplitR.
      + iExists wπ. iFrame "Obs". iPureIntro. eapply proph_dep_incl; [done|]. set_solver.
      + iApply (big_sepL_mono with "L"). iIntros (j w' _) "(%wπ' & %Hd' & Obs')".
        iExists wπ'. iFrame "Obs'". iPureIntro. eapply proph_dep_incl; [done|]. set_solver.
  Qed.

  (** The ghost ownership of a list of leaves is borrowed at a fresh lifetime [β0 ⊓ ty_lft ty] and
      shared in parallel; the prophecies of the values give guarded tokens of their dependencies,
      behind one guard, for a consumer that produces [Φ]; [β0] ends and the inheritance gives the
      ownership back. All within one batch of later credits, independent of the length. *)
  Lemma share_guarded_list_c {𝔇 W} (ty: type 𝔇) E (ws: list W) (xv: W → ~~𝔇) d g tid G (Φ: iProp Σ) :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ £ (d + d * (g + 2) + (0 + (d + 1) * (g + 1)) + 1 + 1) -∗
    ([∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid) -∗
    (∀ G' n ζL, (G' &&{↑NllftG; n}&&> 1:+[ζL]) -∗ £ n -∗
      ([∗ list] w ∈ ws, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ (xv w) π = wπ π⟩) -∗ G' ={E}=∗ Φ ∗ G') -∗
    |={E}=> G ∗ Φ ∗ [∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid.
  Proof.
    iIntros (HE ?) "#LFT #Gt G £ Gho Use".
    iDestruct (lc_split with "£") as "[£ £i]". iDestruct (lc_split with "£") as "[£ £e]".
    iDestruct (lc_split with "£") as "[£ £r]". iDestruct (lc_split with "£") as "[£s £p]".
    iMod (llftl_begin with "LFT") as (β0) "[β0 #End]"; [solve_ndisj|].
    set β := β0 ⊓ ty_lft ty.
    iAssert ([∗ list] w ∈ ws, ty.(ty_gho_pers) (xv w) d g tid)%I as "#Pers".
    { iApply (big_sepL_impl with "Gho"). iIntros "!>" (j w _) "H". by iApply ty_gho_pers_impl. }
    iMod (llftl_borrow _ β ([∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid) with "LFT [Gho]")
      as "[Bor Inh]"; [solve_ndisj|by iNext|].
    iAssert ((G ∗ @[β0]) &&{↑NllftG}&&> @[β])%I as "#Gβ".
    { iApply guards_llft_glb.
      - iApply guards_weaken_sep_r.
      - iApply (guards_transitive with "[] Gt"). iApply guards_weaken_sep_l. }
    iAssert (β ⊑ ty_lft ty)%I as "#Incl"; [iApply llftl_intersect_incl_r|].
    iAssert ([∗ list] x ∈ xv <$> ws, ty.(ty_gho_pers) x d g tid)%I as "#Pers'".
    { iEval (rewrite big_sepL_fmap). iApply (big_sepL_impl with "Pers"). by iIntros "!>" (j w _) "$". }
    iEval (rewrite -(big_sepL_fmap xv (λ _ x, ty.(ty_gho_own) x d g tid))) in "Bor".
    iMod (big_sepL_share ty E β (xv <$> ws) d g tid (G ∗ @[β0])%I
      with "LFT Incl Pers' Gβ [$G $β0] Bor") as "Upd"; [done|].
    iMod (lc_step_fupdN_elim_later with "£s Upd") as ">[[G β0] #Shr]".
    iEval (rewrite big_sepL_fmap) in "Shr".
    iAssert ([∗ list] w ∈ ws, ▷^(d * (g + 2)) (((G ∗ @[β0]) &&{↑NllftG; 0}&&> @[β]) -∗
      proph_grd (G ∗ @[β0]) (0 + (d + 1) * (g + 1)) (vπ (xv w))))%I as "Grd".
    { iApply (big_sepL_impl with "Shr"). iIntros "!>" (j w _) "S".
      iApply (ty_shr_guard_proph _ _ _ 0 _ _ _ (G ∗ @[β0])%I with "LFT Incl S"). }
    iEval (rewrite -big_sepL_laterN) in "Grd". iMod (lc_fupd_elim_laterN with "£p Grd") as "Grd1".
    iAssert ([∗ list] w ∈ ws, proph_grd (G ∗ @[β0]) (0 + (d + 1) * (g + 1)) (vπ (xv w)))%I
      as "#Grd'".
    { iApply (big_sepL_impl with "Grd1"). iIntros "!>" (j w _) "H". by iApply "H". }
    iDestruct (proph_grd_list with "Grd'") as (ζL) "[#GL #Ws]".
    iDestruct (combine_guard_proph_vars with "GL") as "#GLc".
    iMod ("Use" $! (G ∗ @[β0])%I with "GLc £r [] [$G $β0]") as "[Φ [G β0]]".
    { iApply (big_sepL_impl with "Ws"). iIntros "!>" (j w _) "(%wπ & %Hdep & Ow)".
      iExists wπ. iFrame "Ow". iPureIntro. by apply indep_remove_dupes. }
    iMod (fupd_mask_subseteq (↑Nllft)) as "Cl"; [solve_ndisj|].
    iMod (lc_step_fupd_elim_later with "£e (End β0)") as "†β0".
    iMod ("Inh" with "[†β0]") as "Gho"; [iApply llftl_end_inter; by iLeft|].
    iMod (lc_fupd_elim_later with "£i Gho") as "Gho". iMod "Cl" as "_".
    iModIntro. iFrame.
  Qed.

  Lemma share_guarded_list {𝔇 W} (ty: type 𝔇) E (ws: list W) (xv: W → ~~𝔇) d g tid G D (Φ: iProp Σ) :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G → d ≤ D → g ≤ D →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ £ (advance_credits D) -∗
    ([∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid) -∗
    (∀ G' n ζL, (G' &&{↑NllftG; n}&&> 1:+[ζL]) -∗ £ n -∗
      ([∗ list] w ∈ ws, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ (xv w) π = wπ π⟩) -∗ G' ={E}=∗ Φ ∗ G') -∗
    |={E}=> G ∗ Φ ∗ [∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid.
  Proof.
    iIntros (HE ? Hd Hg) "#LFT #Gt G £". iApply (share_guarded_list_c with "LFT Gt G [£]"); try done.
    iApply (lc_weaken with "£"). rewrite /advance_credits. nia.
  Qed.

  (** A list of equalizers as one equalizer of lists. *)
  Lemma proph_eqzs_list {X Y A} (ys: list X) (xs: list Y) (F: nat → X → proph A)
      (vx: Y → proph A) :
    ([∗ list] j ↦ y; x ∈ ys; xs, F j y :== vx x) -∗
    (λ π, imap (λ j y, F j y π) ys) :== (λ π, (λ x, vx x π) <$> xs).
  Proof.
    iInduction ys as [|y ys] "IH" forall (F xs); iIntros "H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iApply proph_eqz_refl.
    - iDestruct (big_sepL2_cons_inv_l with "H") as (x xs' ->) "[E1 H]".
      iDestruct ("IH" $! (λ j, F (S j)) with "H") as "E2".
      iApply (proph_eqz_combine2 _ _ _ _ _ _ (λ l, hd (vx x inhabitant) l) tail with "E1 E2"); [done|done|].
      intros π H1 H2. rewrite imap_cons /= H1. f_equal. exact H2.
  Qed.

  Lemma proph_obs_dep_list {Y A} (xs: list Y) (vx: Y → proph A) ζl :
    ([∗ list] x ∈ xs, ∃ wπ, ⌜wπ ./ ζl⌝ ∗ ⟨π, vx x π = wπ π⟩) -∗
    ∃ wπ: proph (list A), ⌜wπ ./ ζl⌝ ∗ ⟨π, (λ x, vx x π) <$> xs = wπ π⟩.
  Proof.
    iInduction xs as [|x xs] "IH"; iIntros "L".
    - iExists (λ _, []). iSplit; [iPureIntro; by intros ???|]. by iApply proph_obs_true.
    - iDestruct "L" as "[(%wπ & %Hd & O1) L]". iDestruct ("IH" with "L") as (wπl Hdl) "O2".
      iExists (λ π, wπ π :: wπl π). iSplit.
      + iPureIntro. intros π π' Heq. simpl. by rewrite (Hd π π' Heq) (Hdl π π' Heq).
      + iCombine "O1 O2" as "O". iApply (proph_obs_impl with "O")=> π [H1 H2]. by rewrite fmap_cons H1 H2.
  Qed.

  (** A list of equalizers is used at one opening of a guard of the tokens of the dependencies
      of their right sides. *)
  Lemma proph_eqzs_use_guarded {X Y A} E Fm n G (ys: list X) (xs: list Y)
      (F: nat → X → proph A) (vx: Y → proph A) ζl q :
    ↑prophN ⊆ Fm → Fm ⊆ E →
    (G &&{Fm; n}&&> q:+[ζl]) -∗ £ n -∗
    ([∗ list] j ↦ y; x ∈ ys; xs, F j y :== vx x) -∗
    ([∗ list] x ∈ xs, ∃ wπ, ⌜wπ ./ ζl⌝ ∗ ⟨π, vx x π = wπ π⟩) -∗
    G ={E}=∗ ⟨π, ∀ j y x, ys !! j = Some y → xs !! j = Some x → F j y π = vx x π⟩ ∗ G.
  Proof.
    iIntros (??) "#Gt £ H W G".
    iDestruct (proph_eqzs_list with "H") as "Eqz".
    iDestruct (proph_obs_dep_list with "W") as (wπ Hd) "Ow".
    iMod (proph_eqz_use_guarded_obs with "Ow Gt £ Eqz G") as "[O $]"; [done..|].
    iModIntro. iApply (proph_obs_impl with "O")=> π Hπ j y x Hy Hx.
    have Hj : imap (λ j y, F j y π) ys !! j = ((λ x, vx x π) <$> xs) !! j by rewrite Hπ.
    rewrite list_lookup_imap list_lookup_fmap Hy Hx in Hj. by injection Hj.
  Qed.

  Lemma lty_wfg_slice_col_unblock s {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ :
    pctx_fields Ke →
    lty_wfg s (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) → lty_wfg s (SliceLty (pctx_plug Ke (OfTy ty))).
  Proof.
    intros HK. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
    split_and!; try done.
    - eapply (lty_wfg_plug_change Ke _ (UniqBlocked ty κ)); [done|exact Hw|]. eapply (lty_wfg_leaf _ (UniqBlocked ty κ)); [done|done|].
      by eapply lty_wfg_plug.
    - eapply lty_colok_plug_fields; [done| |exact Hc]. done.
  Qed.

  Lemma pctx_hmode_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ m : pctx_uend K = Some κ → pctx_hmode K m = 0.
  Proof.
    induction K in m |- *; simpl; intros H; try done; try by eapply IHK.
    destruct K; try done; apply IHK; exact H.
  Qed.

  (** ** The rule *)

  (** The column unblock at the whole referent of a unique borrow of a slice: after [κ], the
      column [Ke] of every element is given back; each element at the denotation of the
      refinement of its blocked leaf ([place_rfn_den] of [blk_rfn]): the final value of a real
      lender, the value of the variable of the other elements (their current value, or the
      value a variable of [col_entries] was resolved to). The equalizers of the leaves become
      observations with the tokens of the dependencies of their values, from a share of all
      leaves at a fresh lifetime ([share_guarded_list]). *)
  Lemma unblock_tctx_vplace_slice_col {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Ke → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ xs, length xs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K x.1 (zip_with (pctx_set Ke) (pctx_get K x.1) xs) ∧
          ∀ j y z, pctx_get K x.1 !! j = Some y → xs !! j = Some z →
            vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hh [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set lt := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set lt' := SliceLty (pctx_plug Ke (OfTy ty)).
    have ? := pctx_fields_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_col_unblock _ Ke ty κ); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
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
    iDestruct (slice_col_unblock_bown Ke 0 ty κ ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKe
      with "†κ [] Hb") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U") as "(H2 & %xs & %d' & %g' & %tπ' & (%Hl & %Hd' & %Hg') & #⧖1 & Eqz & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* One receipt of the batch for the credits of the share, the others for the depth. *)
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (pctx_vne K - 1)) with "⧗e") as "⧗e"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗e") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    set ys' := zip_with (pctx_set Ke) (pctx_get K x₀) xs.
    iDestruct (slice_ofty_gho_split Ke 0 ty ζm ys' with "Hb") as "[Gs Hb]"; [done|].
    iMod (share_guarded_list ty ⊤ ys' (pctx_get Ke) d' g' tid (fractional.half γ2) ((0 + S d') `max` g')
      (⟨π, ∀ j y z, pctx_get K x₀ !! j = Some y → xs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ pctx_vpath K))) π = vπ z π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj|lia|lia| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 (pctx_get K x₀) xs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ pctx_vpath K))) π)
        (λ z π, vπ z π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      by rewrite fmap_get_zip_set. }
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
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_fields_swf| |done|intros _; apply prfn_rsv_in].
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
    split; [done|]. split; [|done]. exists xs. split; [done|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.
  (** The column unblock at the slice place of an array that is the whole referent of a unique
      borrow ([&mut [T; n]]), as [unblock_tctx_vplace_slice_col]; the element paths are below
      [fcode 0] of the array. *)
  Lemma unblock_tctx_vplace_asslice_col {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Ke → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
      (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ xs, length xs = n ∧
          x'.1 = pctx_set K x.1 (parray_set n (pctx_get K x.1)
            (zip_with (pctx_set Ke) (array_to_list (pctx_get K x.1)) xs)) ∧
          ∀ j y z, array_to_list (pctx_get K x.1) !! j = Some y → xs !! j = Some z →
            vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
              (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set Sl := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set Sl' := SliceLty (pctx_plug Ke (OfTy ty)).
    set lt := AsSliceLty n aty Sl. set lt' := AsSliceLty n aty Sl'.
    have ? := pctx_fields_noshr Ke HKe.
    have Hh : pctx_hnsl K by apply pctx_hnsl_nslice.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have HfoldS : lty_fold Sl' = lty_fold Sl.
    { subst Sl Sl'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hfold : lty_fold lt' = lty_fold lt by done.
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_concats_conv (PAsSlice n aty PHole) Sl Sl'); [exact HfoldS| |exact (lty_wf_plug K lt Hwf)].
      intros s. by apply (lty_wfg_slice_col_unblock _ Ke ty κ). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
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
    have Hcf : pctx_uvfat K = true by rewrite /pctx_uvfat Hu.
    have -> : bkh = [] by apply Hvf; rewrite Hcf.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm Hcf (ltype_bown_nonleaf false lt) //.
    set v0 := pctx_get K x₀. set q := pctx_vpath K. set ys := array_to_list v0.
    iEval (rewrite /lt ltype_obown_asslice_sshape //) in "Hb". iDestruct "Hb" as "[Hb Pad]".
    iDestruct (slice_col_unblock_bown Ke 0 ty κ ζm ys (fcode 0 ++ q) _ dh gh tid _ HKe
      with "†κ [] Hb") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U") as "(H2 & %xs & %d' & %g' & %tπ' & (%Hl & %Hd' & %Hg') & #⧖1 & Eqz & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* One receipt of the batch for the credits of the share, the others for the depth. *)
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (pctx_vne K - 1)) with "⧗e") as "⧗e"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗e") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    set ys' := zip_with (pctx_set Ke) ys xs.
    iDestruct (slice_ofty_gho_split Ke 0 ty ζm ys' with "Hb") as "[Gs Hb]"; [done|].
    iMod (share_guarded_list ty ⊤ ys' (pctx_get Ke) d' g' tid (fractional.half γ2) ((0 + S d') `max` g')
      (⟨π, ∀ j y z, ys !! j = Some y → xs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ fcode 0 ++ q))) π = vπ z π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj|lia|lia| |].
    { iIntros (G0 n' ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n' G0 ys xs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ fcode 0 ++ q))) π)
        (λ z π, vπ z π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      by rewrite fmap_get_zip_set. }
    iDestruct ("Hb" with "Gs") as "Hb".
    have Hlys : length ys = n by apply length_array_to_list.
    have Hly' : length ys' = n by rewrite /ys' length_zip_with Hl Nat.min_id.
    set v0' := parray_set n v0 ys'.
    have Hv0' : array_to_list v0' = ys' by rewrite array_to_list_parray parray_to_list_set.
    iCombine "Hb Pad" as "Hb".
    iEval (rewrite -Hv0' -(ltype_obown_asslice_sshape n aty Sl') // -/lt') in "Hb".
    iEval (rewrite -(ltype_bown_nonleaf false lt') //) in "Hb".
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (pctx_vne K + (0 + S d') `max` g').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' v0' ζm q) d' g' Dn tπ'
      with "[%] [//] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn]. rewrite !prfn_rsv_asslice; last first.
      { by rewrite length_imap. } { by rewrite length_imap Hv0'. }
      rewrite Hv0'. subst Sl Sl'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ fcode 0 ++ q)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_fields_swf| |done|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ fcode 0 ++ q)))). }
    { rewrite !lty_rfn_pmeta //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
    { iApply proph_obs_true=> π. done. }
    { iLeft. iPureIntro. subst lt lt' Sl Sl'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { rewrite ?Hcm ?Hcf. iExact "Hb". }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K x₀ v0', ζm) -:: xl').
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
    split; [done|]. split; [|done]. exists xs. split; [lia|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.
End slice_unblock_place.
