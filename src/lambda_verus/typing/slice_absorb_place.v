(** * Absorb: a column of a uniform slice place becomes blocked

The focused element [k] of [SliceAtLty lt px lt'], whose position [Ke] has been borrowed
([lt = pctx_plug Ke (OfTy ty)], [lt' = pctx_plug Ke (UniqBlocked ty κ)], [pctx_cpos Ke]), is
absorbed into the uniform slice place [SliceLty lt']: the other elements get a blocked leaf
from which nothing was lent (refined by its current value; its inheritance gives back what the
element owns, [uniq_blocked_owned_b_intro]), and the blocking map loses its entries at the
paths of the column in the other elements ([blk_col_filter]). See
[design_docs/slice-unfold-design.md], §3.1 and §3.4 rule 3.

An element of a slice place whose elements have blocked leaves or receipts is focused and
unfocused by [type_vplace_slice_focus_blk_path_instr], [type_vplace_slice_focus_blk_const_instr]
and [type_vplace_slice_unfocus_blk_instr]: the focused copy holds the receipts of an element,
minted by the [Skip]s of the focus.

The column freeze ([type_vplace_slice_freeze_instr]) blocks the position [Ke] of every element
of a uniform slice place at a lifetime [κ] without a lender (the absorb without a focused
element), so that control-flow paths that blocked different columns reach one place type. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_focus_place slice_elem_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree.
Set Default Proof Using "Type".

Section slice_absorb_place.
  Context `{!typeG Σ}.

  (** ** Positions of a column

      The positions inside an element of a uniform slice place reached by the fields of structs
      without an unsized tail and the pointees of boxes of sized types. *)
  Fixpoint pctx_cpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ u _ K _ => negb u && pctx_cpos K
    | @GPOwn _ _ _ 𝔄' b _ K => negb b && syn_sized 𝔄' && pctx_cpos K
    | _ => false
    end.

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

  Lemma pctx_fields_cpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_fields K → pctx_cpos K.
  Proof. induction K; simpl; try done. intros [? ?]%andb_True. apply andb_True. auto. Qed.

  Lemma pctx_cpos_noshr {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_cpos Ke → PctxNoShr Ke.
  Proof.
    intros HK. rewrite /PctxNoShr.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    - apply andb_True in HK as [_ HK]. by apply IH.
    - apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma lty_colok_plug_cpos {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) b (X X': lty 𝔅) :
    pctx_cpos Ke → (∀ b, lty_colok b X = true → lty_colok b X' = true) →
    lty_colok b (pctx_plug Ke X) = true → lty_colok b (pctx_plug Ke X') = true.
  Proof.
    intros HK HX. revert b. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b' n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      intros b; simpl in HK; try done; try by apply HX.
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_colok].
      rewrite !hcmap_app /= !forallb_app /= !andb_true_iff.
      intros (? & ? & ? & ?). split_and!; [done|done|by eapply IH|done].
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_colok]. by apply IH.
  Qed.

  Lemma lty_ncol_plug_cpos_eq {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X Y: lty 𝔅) e mm :
    pctx_cpos Ke →
    lty_ncol (pctx_plug Ke X) e mm + lty_ncol Y (pctx_ne Ke e mm) (pctx_nmm Ke e mm) =
      lty_ncol (pctx_plug Ke Y) e mm + lty_ncol X (pctx_ne Ke e mm) (pctx_nmm Ke e mm).
  Proof.
    intros HK. revert e mm. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      intros e mm; simpl in HK; try done; try (simpl; lia).
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_ncol pctx_ne pctx_nmm]. rewrite !hsum_app /=.
      have := IH X Y HK e mm. lia.
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_ncol pctx_ne pctx_nmm]. exact (IH X Y HK e (S mm)).
  Qed.
  (** ** Refinements *)

  (** The path of the position [rc] in the element [j] is a path of the column, except in the
      element [k] if [ko = Some k]. *)
  Lemma col_path_elem rc q ko j : col_path rc q ko (rc ++ fcode j ++ q) ↔ ko ≠ Some j.
  Proof.
    split; [|intros H; by exists j].
    intros (j' & Hj' & Heq). apply app_inv_head, app_inv_tail in Heq.
    have Hl := f_equal length Heq. rewrite /fcode /= !length_replicate in Hl. by injection Hl as ->.
  Qed.

  (** The filter does not change the refinement of the focused slice place: the other elements
      have an unblocked leaf at the column. *)
  Lemma lty_rfn_absorb_filter {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ px xs ζm q :
    lty_rfn (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ))) xs
      (blk_col_filter (pctx_path Ke []) q (Some (px_len px 0)) ζm) q =
    lty_rfn (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ))) xs ζm q.
  Proof.
    cbn [lty_rfn]. f_equal. apply imap_ext=> j x _. case_decide as Hj.
    - subst j. apply lty_rfn_blk_irrel=> r. apply blk_lookup_opt_col_filter_in.
      intros (j' & Hj' & Heq). apply (fcode_suffix_ne r (pctx_path Ke []) q (px_len px 0) j'); [|done].
      intros ?. apply Hj'. congruence.
    - rewrite !lty_rfn_plug. cbn [lty_rfn].
      apply pctx_rfn_blk_irrel=> t Ht. apply blk_lookup_opt_col_filter_in.
      intros (j' & Hj' & Heq). destruct (decide (j' = j)) as [->|Hne].
      + apply (Ht []). by rewrite /= Heq (pctx_path_app Ke (fcode j ++ q)).
      + by apply (fcode_suffix_ne t (pctx_path Ke []) q j j'); [lia|].
  Qed.

  (** A blocked leaf without an entry, of a type whose values do not depend on prophecies, is
      refined by its current value, as the unblocked leaf. *)
  Lemma lty_rfn_phantom_none {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ x ζm q :
    syn_pindep 𝔅 = true → blk_lookup_opt ζm (pctx_path Ke q) = None →
    lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) x ζm q = lty_rfn (pctx_plug Ke (OfTy ty)) x ζm q.
  Proof. intros Hi Hn. rewrite !lty_rfn_plug. cbn [lty_rfn]. by rewrite /blk_rfn Hn Hi. Qed.

  Lemma lty_rfn_absorb {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ px xs ζm q :
    syn_pindep 𝔅 = true →
    (∀ p, col_path (pctx_path Ke []) q (Some (px_len px 0)) p → blk_lookup_opt ζm p = None) →
    lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) xs ζm q =
    lty_rfn (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ))) xs ζm q.
  Proof.
    intros Hi Hn. cbn [lty_rfn]. f_equal. apply imap_ext=> j x _. case_decide as Hj; [done|].
    apply lty_rfn_phantom_none; [done|]. apply Hn. exists j. split; [congruence|].
    by rewrite (pctx_path_app Ke (fcode j ++ q)).
  Qed.

  (** ** Blocked leaves from which nothing was lent *)

  Lemma ofty_phantom_bown {iv: bool} {𝔅} `{!Sized 𝔅} m (ty: type 𝔅) α x tπ d g tid l :
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l -∗
    ltype_obownb [] true false false iv (UniqBlocked ty α) m (lty_pat (UniqBlocked ty α))
      (inl (PlaceIn x)) tπ d g tid l.
  Proof.
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb /bkfrz.
    iIntros "#⧖ (%bπ & %Ht & %x' & %fbs & %Hx & %Hb & B & G)". simpl in Hx. subst x'.
    iExists bπ. iSplit; [done|]. rewrite (_: bπ = λ _, fbs); [|by fun_ext].
    by iApply (uniq_blocked_owned_b_intro with "⧖ B G").
  Qed.

  Lemma obown_plug_cpos_wand {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (m: nat) (X X': lty 𝔅) p p' r x ζm q
      tπ (d g: nat) tid l :
    pctx_cpos Ke →
    (∀ (iv: bool) (m' d': nat) tπ l, ⌜(m' + d' = m + d)%nat⌝ -∗ ltype_obownb [] true false false iv X m' p r tπ d' g tid l -∗
      ltype_obownb [] true false false iv X' m' p' r tπ d' g tid l) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    ltype_obownb [] true false false iv (pctx_plug Ke X') m (pctx_pat Ke p') (pctx_rfn Ke x ζm q r)
      tπ d g tid l.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, m, d, X, X', p, p', r, x, q, tπ, l, HK |- *; simpl in HK; try done.
    - iIntros "HX". iApply "HX". done.
    - apply andb_True in HK as [Hu HK]. destruct u; [done|].
      cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field []).
      iIntros "HX (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
      iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|].
      iSplitL "B"; [iExact "B"|]. iSplitL "HX K"; [by iApply (IH with "HX K")|]. iSplitL "A"; [iExact "A"|].
      iExact "P".
    - apply andb_True in HK as [Hb HK]. apply andb_True in Hb as [Hb Hs]. destruct b; [done|].
      have HS : Sized 𝔄' := Hs.
      cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /own_bnodeb.
      iIntros "HX (%tπ' & Pt & Ok & Vp & %Hd & Fr & %Hbr & %Hm & K)".
      iExists tπ'. iFrame "Pt Ok Vp Fr". iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
      rewrite !(ltype_obownb_unfat (𝔄:=𝔄') []) //.
      iApply (IH with "[HX] K"); [done|]. iIntros (iv' m' d' tπ'' l'' Heq). iApply "HX". iPureIntro. lia.
  Qed.

  Lemma obown_plug_cpos_phantom {iv: bool} {𝔅 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) α
      x ζm q tπ d g tid l :
    pctx_cpos Ke →
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty α))) (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x))))
      tπ d g tid l.
  Proof.
    iIntros (HK) "#⧖". iApply (obown_plug_cpos_wand with "[]"); [done|].
    iIntros (iv' m' d' tπ' l' Heq) "H". iApply (ofty_phantom_bown with "[] H").
    by rewrite (_: m' + S d' = m + S d); [|lia].
  Qed.

  (** ** The node: the focused slice place to the uniform one *)

  Lemma slice_absorb_bconv {iv: bool} {𝔄 𝔅} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α px b m ζm ys q
      tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_cpos Ke → syn_pindep 𝔅 = true → lty_colok b lt' = true →
    (∀ p, col_path (pctx_path Ke []) q (Some (px_len px 0)) p → blk_lookup_opt ζm p = None) →
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l -∗
    ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
      (lty_rfn (SliceLty lt') ys ζm q) tπ d g tid l.
  Proof.
    intros lt lt' HK Hi Hc Hn. rewrite (lty_rfn_absorb Ke ty α px ys ζm q Hi Hn).
    subst lt lt'. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "#⧖ (_ & %tπs & %Ht & B)". iExists tπs. iSplit; [done|].
    iApply (big_sepL2_impl with "B"). iIntros "!>" (j e tπ' He _) "H".
    rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
    destruct (decide (j = px_len px 0)); [by rewrite (ltype_obownb_colok_o [] false false b)|].
    rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
    by iApply (obown_plug_cpos_phantom with "⧖ H").
  Qed.

  (** ** The blocking map of the place *)

  (** A change of the blocking map of a place for one at which its refinement is the same. *)
  Lemma vplace_ghost_blk_map {𝔄 𝔄l} E L p (lt: lty 𝔄) (T: tctx 𝔄l) (F: blk_map → blk_map) :
    (∀ y ζm, lty_vrfn lt y (F ζm) = lty_vrfn lt y ζm) →
    vplace_ghost E L p lt T lt T 0 (λ post '(x -:: xl), post ((x.1, F x.2) -:: xl)).
  Proof.
    iIntros (Hr tid post mask x xl D v Hp) "_ _ _ _ _ _ L _ P T Obs !>".
    iExists (x.1, F x.2), xl. iFrame "L T". iSplitL "P".
    - rewrite /vplace_at /= Hr. iExact "P".
    - iApply (proph_obs_impl with "Obs")=> π /= H. exact H.
  Qed.

  Lemma lty_vrfn_absorb_filter {𝔄 𝔅 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ px y ζm :
    let X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ)) in
    lty_vrfn (pctx_plug K X) y (blk_col_filter (pctx_path Ke []) (pctx_vpath K) (Some (px_len px 0)) ζm) =
    lty_vrfn (pctx_plug K X) y ζm.
  Proof.
    intros X. rewrite !lty_vrfn_plug /X lty_rfn_absorb_filter. apply (pctx_vrfn_blk_irrel K)=> t Ht.
    apply blk_lookup_opt_col_filter_in. intros (j & _ & ->). apply (Ht (pctx_path Ke [] ++ fcode j)).
    by rewrite -!app_assoc.
  Qed.

  (** ** Facts of the absorb *)

  Lemma lty_ncol_plug_fields_eq {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X Y: lty 𝔅) e mm :
    pctx_fields Ke →
    lty_ncol (pctx_plug Ke X) e mm + lty_ncol Y e mm = lty_ncol (pctx_plug Ke Y) e mm + lty_ncol X e mm.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK; try done; try (simpl; lia).
    apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_ncol]. rewrite !hsum_app /=. have := IH X Y HK. lia.
  Qed.

  Lemma lty_num_receipts_plug_fields_ge {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X: lty 𝔅) e mm :
    pctx_fields Ke → lty_num_receipts X e mm ≤ lty_num_receipts (pctx_plug Ke X) e mm.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK; try done; try (simpl; lia).
    apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_num_receipts]. rewrite !hsum_app /=.
    have := IH X HK. lia.
  Qed.

  Lemma lty_num_receipts_absorb {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px e mm :
    pctx_fields Ke →
    lty_num_receipts (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) e mm ≤
    lty_num_receipts (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ))) e mm.
  Proof.
    intros HK. cbn [lty_num_receipts].
    have H1 := lty_ncol_plug_fields_eq Ke (UniqBlocked ty κ) (OfTy ty) e mm HK.
    have H2 := lty_num_receipts_plug_fields_ge Ke (UniqBlocked ty κ) e mm HK.
    simpl in H1, H2. lia.
  Qed.

  Lemma lty_num_receipts_plug_cpos_ge {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X: lty 𝔅) e mm :
    pctx_cpos Ke → lty_num_receipts X (pctx_ne Ke e mm) (pctx_nmm Ke e mm) ≤ lty_num_receipts (pctx_plug Ke X) e mm.
  Proof.
    intros HK. revert e mm. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      intros e mm; simpl in HK; try done; try (simpl; lia).
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_num_receipts pctx_ne pctx_nmm]. rewrite !hsum_app /=.
      have := IH X HK e mm. lia.
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_num_receipts pctx_ne pctx_nmm]. exact (IH X HK e (S mm)).
  Qed.

  Lemma pctx_cpos_ne {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) e mm : pctx_cpos Ke → pctx_ne Ke e mm = e.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in e, mm, HK |- *; simpl in HK |- *; try done.
    - apply andb_True in HK as [_ HK]. by apply IH.
    - apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma lty_num_receipts_absorb_cpos {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px e mm :
    pctx_cpos Ke →
    lty_num_receipts (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) e mm ≤
    lty_num_receipts (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ))) e mm.
  Proof.
    intros HK. cbn [lty_num_receipts].
    have H1 := lty_ncol_plug_cpos_eq Ke (UniqBlocked ty κ) (OfTy ty) e mm HK.
    have H2 := lty_num_receipts_plug_cpos_ge Ke (UniqBlocked ty κ) e mm HK.
    simpl in H1, H2. lia.
  Qed.

  Lemma lty_blk_ok_absorb E L {𝔄 𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) (lt lt': lty 𝔄) px :
    lty_blk_ok E L K (SliceAtLty lt px lt') (SliceLty lt').
  Proof.
    apply Forall_forall=> α Hα. left. cbn [lty_pat] in Hα |- *.
    rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r in Hα |- *. set_solver.
  Qed.

  Lemma lty_wfg_slice_absorb s {𝔄} (lt lt': lty 𝔄) px :
    lty_colok false lt' = true → lty_wfg s (SliceAtLty lt px lt') → lty_wfg s (SliceLty lt').
  Proof. intros Hc. destruct s as [r v pt rs k op mt]; destruct v, pt, rs, k; simpl; naive_solver. Qed.

  Lemma pat_blk_absorb {𝔄} (lt lt': lty 𝔄) px :
    pat_blk_lfts (lty_pat (SliceLty lt')) ⊆ pat_blk_lfts (lty_pat (SliceAtLty lt px lt')).
  Proof. cbn [lty_pat]. rewrite !pat_blk_lfts_struct /= !app_nil_r. set_solver. Qed.

  (** ** The rule *)

  (** The absorb at a slice-typed hole (the referent of a unique borrow of a slice, the pointee
      of a box of a slice): the other elements get a blocked leaf from which nothing was lent
      at the borrowed position [Ke] of the focused element, and the blocking map loses its
      entries at that position in the other elements. The leaf type does not depend on
      prophecies ([syn_pindep]). Below a shared reference no leaf is blocked (a borrow needs
      [PctxNoShr]), so the rule is stated below no shared reference. *)
  Lemma ghost_vplace_slice_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → syn_pindep 𝔇 = true → lty_colok false lt = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof.
    intros lt lt' HK Hi Hc Hh Hfat Alv.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_cpos.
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
    - rewrite Nat.add_0_r. by apply lty_num_receipts_absorb_cpos.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - intros xl y ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_absorb.
    - by iIntros.
    - split.
      + intros κ' Hu. apply uniq_hole_conv_slice_rfnm; [done|done| |apply pat_blk_absorb| |].
        * cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
        * intros xl xs ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_absorb.
        * iIntros (xl _ E' ζm ys q tπ d g tid l Hn) "#⧖ H !>". iSplit; [done|].
          by iApply (slice_absorb_bconv Ke ty κ px false 0 with "⧖ H").
      + intros Hu.
        have Hv : pctx_vfat K = true.
        { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
        have Hx : pctx_xseen K = false.
        { rename select (PctxVRoot K) into HR. destruct (pctx_xseen K) eqn:Hs; [|done]. exfalso.
          destruct K; try (exfalso; exact HR); simpl in Hv, Hs; try done.
          all: try destruct (pctx_holeb _); try done.
          all: have := pctx_xseen_hfat_gen _ true (Is_true_eq_left _ Hs); congruence. }
        split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l Hbk Hn _ _) "#⧖ H !>".
        have -> : bk = [] by apply Hbk; rewrite Hv.
        iSplit; [done|]. by iApply (slice_absorb_bconv Ke ty κ px false m with "⧖ H").
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → syn_pindep 𝔇 = true → lty_colok false lt = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_absorb. Qed.

  (** ** Focus and unfocus in a slice place with blocked columns *)

  Lemma pctx_concats_ne {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) e mm :
    pctx_concats Ks → pctx_ne Ks e mm = e ∧ pctx_nmm Ks e mm = mm.
  Proof. intros HS. induction Ks; simpl in HS |- *; try done; destruct HS as [_ HS]; auto. Qed.

  (** The focused copy of the element holds the receipts of an element. *)
  Lemma lty_num_receipts_focus_concats {𝔄} (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px e mm :
    pctx_concats Ks →
    lty_num_receipts (pctx_plug Ks (SliceAtLty lte px lte)) e mm =
      lty_num_receipts (pctx_plug Ks (SliceLty lte)) e mm + lty_num_receipts lte e mm.
  Proof.
    intros HS. rewrite !lty_num_receipts_plug. destruct (pctx_concats_ne Ks e mm HS) as [-> ->].
    cbn [lty_num_receipts]. lia.
  Qed.

  Lemma lty_blk_ok_plug_sub E L {𝔅 ℭ 𝔄} (K: pctx ℭ 𝔄) (Ks: pctx 𝔅 ℭ) (X X': lty 𝔅) :
    pctx_no_shr Ks → pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) →
    pat_okeys (lty_pat X') ⊆ pat_okeys (lty_pat X) →
    lty_blk_ok E L K (pctx_plug Ks X) (pctx_plug Ks X').
  Proof.
    intros HKs Hp Ho. apply lty_blk_ok_same; rewrite !lty_pat_plug.
    - by apply pat_blk_lfts_plug_mono.
    - intros α. rewrite (pat_okeys_plug Ks (lty_pat X')) // (pat_okeys_plug Ks (lty_pat X)) //.
      rewrite !elem_of_app. intros [?|?]; [by left|right; by apply Ho].
  Qed.

  Lemma pat_sliceat_elem_sub {𝔄} (lt: lty 𝔄) px :
    pat_blk_lfts (lty_pat (SliceAtLty lt px lt)) ⊆ pat_blk_lfts (lty_pat (SliceLty lt)) ∧
    pat_okeys (lty_pat (SliceAtLty lt px lt)) ⊆ pat_okeys (lty_pat (SliceLty lt)).
  Proof. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r. set_solver. Qed.

  Lemma pat_slice_elem_sub {𝔄} (lt: lty 𝔄) px :
    pat_blk_lfts (lty_pat (SliceLty lt)) ⊆ pat_blk_lfts (lty_pat (SliceAtLty lt px lt)) ∧
    pat_okeys (lty_pat (SliceLty lt)) ⊆ pat_okeys (lty_pat (SliceAtLty lt px lt)).
  Proof. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r. set_solver. Qed.

  (** An unsized hole in [Owned] mode is at the tail of its allocation, where no union sees its
      exclusive bytes. *)
  Lemma pctx_xseen_slice_hole {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    is_Some (pctx_uend K) ∨ pctx_ltail K = true → pctx_uend K = None → pctx_xseen K = false.
  Proof. intros [[κ Hκ]|Ht] Hu; [by rewrite Hu in Hκ|by apply pctx_ltail_xseen]. Qed.

  (** The focus on an element of a uniform slice place whose elements have blocked leaves or
      receipts (columns blocked by [type_vplace_slice_absorb_instr]): as
      [type_vplace_slice_focus_path_instr], with the receipts of the focused copy minted by the
      [Skip]s of the rule. The elements have blocked leaves only below no shared reference. *)
  Lemma ghost_vplace_slice_focus_blk_path {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[]
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hc Hh HKs Hfat Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnm E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y _ _ xl, Z.to_nat (phd xl) < length (pctx_get Ks y)) True
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' lty_num_receipts_focus_concats //.
    - destruct (pat_sliceat_elem_sub lte (VariableLength pi)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros xl [Hok _]. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|exact (px_ok_closed _ Hok)|by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_sliceat_same.
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_concats_rfnm K Ks _ _ _ (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) < length ys));
        [done|done|done|done|apply pat_sliceat_elem_sub| | |].
      + intros Hu Hs. by rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs.
      + intros. apply rfn_conv_eq. by rewrite !lty_rfn_plug lty_rfn_sliceat_same.
      + intros xl [Hok Hl] ? ? E' ? ζm ys q tπ d g tid l Hy. apply (slice_focus_bconv _ false); [done|].
        split; [done|]. by rewrite Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_focus_blk_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
      (skips (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_focus_blk_path. Qed.

  Lemma ghost_vplace_slice_focus_blk_const {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (ConstLength k) lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, k < length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hh HKs Hfat Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnm E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _ _ _, k < length (pctx_get Ks y)) True (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' lty_num_receipts_focus_concats //.
    - destruct (pat_sliceat_elem_sub lte (ConstLength k)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|done|by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_concats_rfnm K Ks _ _ _ (λ ys (_: plist (~~) []), k < length ys));
        [done|done|done|done|apply pat_sliceat_elem_sub| | |].
      + intros Hu Hs. by rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs.
      + intros. apply rfn_conv_eq. by rewrite !lty_rfn_plug lty_rfn_sliceat_same.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_focus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_focus_blk_const_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (SliceAtLty lte (ConstLength k) lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k < length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_focus_blk_const. Qed.

  (** The unfocus of a uniform slice place whose elements have blocked leaves or receipts. *)
  Lemma ghost_vplace_slice_unfocus_blk {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px :
    let lt := pctx_plug Ks (SliceAtLty lte px lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2 (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hc Hh HKs Hfat Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnm E L p K lt lt' +[] +[] -[] (λ _, True)
        (λ _ _ _ _, True) True 0)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite Nat.add_0_r. apply (lty_num_receipts_plug_le Ks)=> e mm /=. lia.
    - destruct (pat_slice_elem_sub lte px).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
      apply lty_wfg_slice_unfocus.
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_concats_rfnm K Ks _ _ _ (λ ys (_: plist (~~) []), True));
        [done|done|done|done|apply pat_slice_elem_sub| | |].
      + intros Hu Hs. by rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs.
      + intros. apply rfn_conv_eq. by rewrite !lty_rfn_plug lty_rfn_sliceat_same.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (slice_unfocus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_unfocus_blk_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px :
    let lt := pctx_plug Ks (SliceAtLty lte px lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_unfocus_blk. Qed.

  (** ** The column freeze *)

  Lemma pctx_fields_noshr {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → PctxNoShr Ke.
  Proof.
    intros HK. rewrite /PctxNoShr.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.


  (** The refinement of a uniform slice place whose column [Ke] is unblocked does not depend on
      the entries of the blocking map at the paths of the column. *)
  Lemma lty_rfn_freeze_filter {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) xs ζm q :
    lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) xs (blk_col_filter (pctx_path Ke []) q None ζm) q =
    lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) xs ζm q.
  Proof.
    cbn [lty_rfn]. f_equal. apply imap_ext=> j x _.
    rewrite !lty_rfn_plug. cbn [lty_rfn].
    apply pctx_rfn_blk_irrel=> t Ht. apply blk_lookup_opt_col_filter_in.
    intros (j' & _ & Heq). destruct (decide (j' = j)) as [->|Hne].
    - apply (Ht []). by rewrite /= Heq (pctx_path_app Ke (fcode j ++ q)).
    - by apply (fcode_suffix_ne t (pctx_path Ke []) q j j'); [lia|].
  Qed.

  Lemma lty_vrfn_freeze_filter {𝔄 𝔅 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) y ζm :
    let X := SliceLty (pctx_plug Ke (OfTy ty)) in
    lty_vrfn (pctx_plug K X) y (blk_col_filter (pctx_path Ke []) (pctx_vpath K) None ζm) =
    lty_vrfn (pctx_plug K X) y ζm.
  Proof.
    intros X. rewrite !lty_vrfn_plug /X lty_rfn_freeze_filter. apply (pctx_vrfn_blk_irrel K)=> t Ht.
    apply blk_lookup_opt_col_filter_in. intros (j & _ & ->). apply (Ht (pctx_path Ke [] ++ fcode j)).
    by rewrite -!app_assoc.
  Qed.

  (** Without entries at the paths of the column, the column blocked at a type whose values do
      not depend on prophecies has the refinement of the unblocked one. *)
  Lemma lty_rfn_freeze {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ xs ζm q :
    syn_pindep 𝔅 = true →
    (∀ p, col_path (pctx_path Ke []) q None p → blk_lookup_opt ζm p = None) →
    lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) xs ζm q =
    lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) xs ζm q.
  Proof.
    intros Hi Hn. cbn [lty_rfn]. f_equal. apply imap_ext=> j x _.
    apply lty_rfn_phantom_none; [done|]. apply Hn. exists j. split; [done|].
    by rewrite (pctx_path_app Ke (fcode j ++ q)).
  Qed.

  (** The node: every element gets a blocked leaf from which nothing was lent at [Ke]. *)
  Lemma slice_freeze_bconv {iv: bool} {𝔄 𝔅} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α m ζm ys q
      tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_cpos Ke → syn_pindep 𝔅 = true →
    (∀ p, col_path (pctx_path Ke []) q None p → blk_lookup_opt ζm p = None) →
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l -∗
    ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
      (lty_rfn (SliceLty lt') ys ζm q) tπ d g tid l.
  Proof.
    intros lt lt' HK Hi Hn. rewrite (lty_rfn_freeze Ke ty α ys ζm q Hi Hn).
    subst lt lt'. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iIntros "#⧖ (%tπs & %Ht & B)". iExists tπs. iSplit; [done|].
    iApply (big_sepL2_impl with "B"). iIntros "!>" (j e tπ' He _) "H".
    rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
    rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
    by iApply (obown_plug_cpos_phantom with "⧖ H").
  Qed.

  Lemma lty_wfg_slice_freeze s {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) κ :
    pctx_cpos Ke → lty_colok false (pctx_plug Ke (UniqBlocked ty κ)) = true →
    lty_wfg s (SliceLty (pctx_plug Ke (OfTy ty))) → lty_wfg s (SliceLty (pctx_plug Ke (UniqBlocked ty κ))).
  Proof.
    intros HK Hc'. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
    split_and!; try done.
    eapply (lty_wfg_plug_change Ke _ (OfTy ty)); [done|exact Hw|].
    eapply (lty_wfg_leaf _ (OfTy ty)); [done|done|]. by eapply lty_wfg_plug.
  Qed.

  (** The column freeze (E10, [design_docs/slice-unfold-d8-design.md] §2.2): the absorb without
      a focused element. Every element of the uniform slice place gets a blocked leaf at [κ] from
      which nothing was lent at the position [Ke], and the blocking map loses its entries at the
      paths of the column. Two control-flow paths that blocked different columns of a slice
      place so reach one place type (each freezes the column the other blocked). As for a
      borrow, [κ] is included in the lifetimes of the enclosing borrows; the batch of receipts of
      the new column is minted by the [Skip]s of the rule. The leaf type does not depend on
      prophecies ([syn_pindep]). *)
  Lemma ghost_vplace_slice_freeze {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → syn_pindep 𝔇 = true → lty_colok false lt = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_incl E L κ (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty lt)) +[] (pctx_plug K (SliceLty lt')) +[]
      (S (pctx_vne K) + 2)
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) None a.2)]).
  Proof.
    intros lt lt' HK Hi Hc Hh Hfat Hincl Alv.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_cpos.
    set rc := pctx_path Ke [].
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _ (pctx_plug K (SliceLty lt)) _
      +[] +[] +[] 0 (S (pctx_vne K) + 2));
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (pctx_vpath K) None))|
       apply (vplace_ghost_change_hole_rfnmI E L p K (SliceLty lt) (SliceLty lt') +[] +[] -[]
         (λ _, True) (λ _ ζm q _, ∀ p, col_path rc q None p → blk_lookup_opt ζm p = None) True
         (S (pctx_vne K)))]].
    - intros post [a []] mask π Hpost. simpl. split; [|by intros _].
      intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
    - intros y ζm. exact (lty_vrfn_freeze_filter K Ke ty y ζm).
    - exact Alv.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - subst lt lt'. cbn [lty_num_receipts].
      have := lty_ncol_plug_cpos_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HK.
      simpl. rewrite (pctx_cpos_ne Ke _ _ HK). lia.
    - apply Forall_forall=> α Hα. subst lt lt'. cbn [lty_pat] in Hα |- *.
      rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug in Hα |- *.
      destruct (pat_blk_lfts_plug Ke (lty_pat (OfTy ty)) (lty_pat (UniqBlocked ty κ)) α Hα) as [Hκ|Hold].
      + right. have -> : α = κ by cbn in Hκ; set_solver. exact Hincl.
      + left. split; [exact Hold|].
        rewrite !(pat_okeys_plug Ke) //; exact (pctx_cpos_noshr Ke HK).
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_freeze.
    - intros xl y ζm q _ Hn. apply rfn_conv_eq. by rewrite lty_rfn_freeze.
    - by iIntros.
    - split.
      + intros κ' Hu. apply uniq_hole_conv_slice_rfnmFI; [done|done| | |].
        * cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
        * intros xl xs ζm q _ Hn. apply rfn_conv_eq. by rewrite lty_rfn_freeze.
        * iIntros (xl _ E' ζm ys q tπ d g tid l _ _ Hn) "#⧖ H !>". iSplit; [done|].
          by iApply (slice_freeze_bconv Ke ty κ 0 with "⧖ H").
      + intros Hu.
        have Hv : pctx_vfat K = true.
        { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
        have Hx : pctx_xseen K = false.
        { rename select (PctxVRoot K) into HR. destruct (pctx_xseen K) eqn:Hs; [|done]. exfalso.
          destruct K; try (exfalso; exact HR); simpl in Hv, Hs; try done.
          all: try destruct (pctx_holeb _); try done.
          all: have := pctx_xseen_hfat_gen _ true (Is_true_eq_left _ Hs); congruence. }
        split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l Hbk Hn _ _) "#⧖ H !>".
        have -> : bk = [] by apply Hbk; rewrite Hv.
        iSplit; [done|]. by iApply (slice_freeze_bconv Ke ty κ m with "⧖ H").
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_freeze_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → syn_pindep 𝔇 = true → lty_colok false lt = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_incl E L κ (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty lt)] (skips (S (pctx_vne K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) None a.2)]).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_freeze. Qed.

  (** ** The absorb at the slice place of an array *)

  Lemma lty_vrfn_asslice_absorb_filter {𝔄 𝔅 𝔇} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxVRoot K}
      (aty: type 𝔄) (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px y ζm :
    let X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ)) in
    lty_vrfn (pctx_plug K (AsSliceLty n aty X)) y
      (blk_col_filter (pctx_path Ke []) (fcode 0 ++ pctx_vpath K) (Some (px_len px 0)) ζm) =
    lty_vrfn (pctx_plug K (AsSliceLty n aty X)) y ζm.
  Proof.
    intros X. set ζm' := blk_col_filter _ _ _ ζm.
    have Hin : ∀ t, (∀ s, t ≠ s ++ fcode 0 ++ pctx_vpath K) → blk_lookup_opt ζm' t = blk_lookup_opt ζm t.
    { intros t Ht. apply blk_lookup_opt_col_filter_in. intros (j & _ & ->).
      apply (Ht (pctx_path Ke [] ++ fcode j)). by rewrite -!app_assoc. }
    rewrite !lty_vrfn_plug.
    rewrite (pctx_vrfn_blk_irrel K y ζm' ζm); last first.
    { intros t Ht. apply Hin. intros s ->. apply (Ht (s ++ fcode 0)). by rewrite -app_assoc. }
    f_equal.
    change (AsSliceLty n aty X) with (pctx_plug (PAsSlice n aty PHole) X). rewrite !lty_rfn_plug.
    cbn [pctx_path]. rewrite /X lty_rfn_absorb_filter.
    apply pctx_rfn_blk_irrel=> t Ht. apply Hin. simpl in Ht. exact Ht.
  Qed.

  Lemma lty_rfn_asslice_absorb {𝔄 𝔇} n `{!ArrayLen n} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px y ζm q :
    syn_pindep 𝔇 = true →
    (∀ p, col_path (pctx_path Ke []) (fcode 0 ++ q) (Some (px_len px 0)) p → blk_lookup_opt ζm p = None) →
    lty_rfn (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) y ζm q =
    lty_rfn (AsSliceLty n aty (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ)))) y ζm q.
  Proof.
    intros Hi Hn.
    change (AsSliceLty n aty ?X) with (pctx_plug (PAsSlice n aty PHole) X). rewrite !lty_rfn_plug.
    cbn [pctx_path pctx_get]. by rewrite (lty_rfn_absorb Ke ty κ px _ ζm (fcode 0 ++ q) Hi Hn).
  Qed.

  Lemma lty_blk_ok_asslice_absorb E L {𝔄 𝔅} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) (aty: type 𝔄)
      (lt lt': lty 𝔄) px :
    lty_blk_ok E L K (AsSliceLty n aty (SliceAtLty lt px lt')) (AsSliceLty n aty (SliceLty lt')).
  Proof.
    apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty PHole)); [done|apply pat_blk_absorb|].
    cbn [lty_pat]. rewrite !pat_okeys_struct /= !app_nil_r. set_solver.
  Qed.

  (** The absorb at the slice place [AsSliceLty n aty _] of an array (at the whole referent of a
      unique borrow of the array or at the tail of its allocation), as
      [ghost_vplace_slice_absorb]; the paths of the column are below [fcode 0] of the array. *)
  Lemma ghost_vplace_asslice_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔇} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → syn_pindep 𝔇 = true → lty_colok false lt = true →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (AsSliceLty n aty (SliceAtLty lt px lt'))) +[]
      (pctx_plug K (AsSliceLty n aty (SliceLty lt'))) +[] 2
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (fcode 0 ++ pctx_vpath K)
        (Some (px_len px 0)) a.2)]).
  Proof.
    intros lt lt' HK Hi Hc Hfat Alv.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_cpos.
    set rc := pctx_path Ke []. set k := px_len px 0.
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _
      (pctx_plug K (AsSliceLty n aty (SliceAtLty lt px lt'))) _ +[] +[] +[] 0 2);
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (fcode 0 ++ pctx_vpath K) (Some k)))|
       apply (vplace_ghost_change_hole_rfnmI E L p K (AsSliceLty n aty (SliceAtLty lt px lt'))
         (AsSliceLty n aty (SliceLty lt')) +[] +[] -[] (λ _, True)
         (λ _ ζm q _, ∀ p, col_path rc (fcode 0 ++ q) (Some k) p → blk_lookup_opt ζm p = None) True 0)]].
    - intros post [a []] mask π Hpost. simpl. split; [|by intros _].
      intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
    - intros y ζm. exact (lty_vrfn_asslice_absorb_filter n K aty Ke ty κ px y ζm).
    - exact Alv.
    - done.
    - rewrite Nat.add_0_r. by apply (lty_num_receipts_absorb_cpos Ke ty κ px).
    - apply lty_blk_ok_asslice_absorb.
    - by apply pctx_hnsl_nslice.
    - intros _ _. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty PHole)).
      { cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
      intros s'. by apply lty_wfg_slice_absorb.
    - intros xl y ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_asslice_absorb.
    - by iIntros.
    - split.
      + intros κ' Hu. apply uniq_hole_conv_asslice_rfnmFI; [done|done| | |].
        * cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
        * intros xl y ζm q _ Hn. apply rfn_conv_eq. by apply lty_rfn_asslice_absorb.
        * iIntros (xl _ E' ζm y q tπ d g tid l Hn) "#⧖ H !>". iSplit; [done|].
          by iApply (slice_absorb_bconv Ke ty κ px false 0 with "⧖ H").
      + intros Hu.
        have Hv : pctx_vfat K = true.
        { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
        have Hx := pctx_xseen_slice_hole K Hfat Hu.
        split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l Hbk Hn _ _) "#⧖ H".
        have -> : bk = [] by apply Hbk; rewrite Hv.
        rewrite !ltype_obown_asslice_sshape //. iDestruct "H" as "[H $]". iModIntro.
        try (iSplit; [done|]). by iApply (slice_absorb_bconv Ke ty κ px false m with "⧖ H").
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔇} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → syn_pindep 𝔇 = true → lty_colok false lt = true →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceAtLty lt px lt'))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty lt'))])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (fcode 0 ++ pctx_vpath K)
        (Some (px_len px 0)) a.2)]).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_asslice_absorb. Qed.

  (** ** Focus and unfocus at the slice place of an array with blocked columns *)

  (** A conversion of the sub-slice at the hole of [Ks] in the slice place of an array, that may
      block new lifetimes included in those of the enclosing borrows; in [Owned] mode at a fat
      position that no union sees. *)
  Lemma vhole_conv_asslice_rfnI {𝔅 𝔄 ℭl} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) (aty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' → lty_fold X' = lty_fold X →
    (pctx_uend K = None → pctx_vfat K = true ∧ pctx_xseen K = false) →
    (∀ xl y ζm q, Q xl → P (pctx_get Ks (array_to_list y)) xl →
      rfn_conv (lty_rfn (AsSliceLty n aty (pctx_plug Ks X)) y ζm q)
        (lty_rfn (AsSliceLty n aty (pctx_plug Ks X')) y ζm q)) →
    (∀ xl, Q xl → ∀ (iv: bool) E m ζm ys q tπ d g tid l, P ys xl →
      ltype_obownb [] false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb [] false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    vhole_convmFI K (AsSliceLty n aty (pctx_plug Ks X)) (AsSliceLty n aty (pctx_plug Ks X'))
      (λ _ _ ζm, ζm) Q (λ y _ _ xl, P (pctx_get Ks (array_to_list y)) xl) R.
  Proof.
    intros HKs HX HX' Hf Hpos Hr Hc. split.
    - intros κ _. apply uniq_hole_conv_asslice_rfnmFI;
        [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'|done|].
      iIntros (xl HQ E ζm y q tπ d g tid l HP) "_ H".
      iApply (concats_bconv Ks X X' (λ ys, P ys xl) R 0 E ζm HKs HX HX' with "H"); [|done].
      intros ys q' tπ' d' g' tid' l' HPy. exact (Hc xl HQ false E 0 ζm ys q' tπ' d' g' tid' l' HPy).
    - intros Hu. destruct (Hpos Hu) as [Hv Hx].
      split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
      iIntros (xl HQ bk E m ζm y q tπ d g tid l Hbk HP _ _) "_ H".
      have -> : bk = [] by apply Hbk; rewrite Hv.
      rewrite !ltype_obown_asslice_sshape; try by apply lty_sshape_concats.
      iDestruct "H" as "[H $]".
      iApply (concats_bconv Ks X X' (λ ys, P ys xl) R m E ζm HKs HX HX' with "H"); [|done].
      intros ys q' tπ' d' g' tid' l' HPy. exact (Hc xl HQ _ E m ζm ys q' tπ' d' g' tid' l' HPy).
  Qed.

  Lemma asslice_blk_pos {𝔅 𝔄} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxVRoot K} :
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    pctx_uend K = None → pctx_vfat K = true ∧ pctx_xseen K = false.
  Proof.
    intros Hfat Hu. split; [|by apply pctx_xseen_slice_hole].
    destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat].
  Qed.

  (** The focus on an element of the slice place of an array whose elements have blocked
      leaves or receipts, as [ghost_vplace_slice_focus_blk_path] (at the whole referent of a
      unique borrow of the array or at the tail of its allocation). *)
  Lemma ghost_vplace_asslice_focus_blk_path {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[]
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hc HKs Hfat Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmI E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y _ _ xl, Z.to_nat (phd xl) < length (pctx_get Ks (array_to_list y))) True
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite lty_num_receipts_focus_concats //.
    - destruct (pat_sliceat_elem_sub lte (VariableLength pi)).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros xl [Hok _]. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change (PAsSlice n aty Ks) _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|exact (px_ok_closed _ Hok)|by rewrite /= pctx_concats_meta|exact (lty_wfg_plug (PAsSlice n aty Ks) _ _ Hw)].
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_sliceat_same.
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_asslice_rfnI n K aty Ks _ _ _
        (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) < length ys));
        [done|done|done|done|by apply asslice_blk_pos| |].
      + intros. apply rfn_conv_eq. by rewrite !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_sliceat_same.
      + intros xl [Hok Hl] iv E' m ζm ys q tπ d g tid l Hy. apply (slice_focus_bconv _ false); [done|].
        split; [done|]. by rewrite Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_focus_blk_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
      (skips (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_asslice_focus_blk_path. Qed.

  (** The same at a constant index. *)
  Lemma ghost_vplace_asslice_focus_blk_const {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceAtLty lte (ConstLength k) lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π,
        k < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc HKs Hfat Hmt Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmI E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _ _ _, k < length (pctx_get Ks (array_to_list y))) True
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite lty_num_receipts_focus_concats //.
    - destruct (pat_sliceat_elem_sub lte (ConstLength k)).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change (PAsSlice n aty Ks) _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|done|by rewrite /= pctx_concats_meta|exact (lty_wfg_plug (PAsSlice n aty Ks) _ _ Hw)].
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_asslice_rfnI n K aty Ks _ _ _ (λ ys (_: plist (~~) []), k < length ys));
        [done|done|done|done|by apply asslice_blk_pos| |].
      + intros. apply rfn_conv_eq. by rewrite !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_sliceat_same.
      + intros xl _ iv E' m ζm ys q tπ d g tid l Hy. by apply (slice_focus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_focus_blk_const_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceAtLty lte (ConstLength k) lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos K) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        k < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_asslice_focus_blk_const. Qed.

  (** The unfocus at the slice place of an array whose elements have blocked leaves or receipts. *)
  Lemma ghost_vplace_asslice_unfocus_blk {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) px :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceAtLty lte px lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2 (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hc HKs Hfat Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmI E L p K lt lt' +[] +[] -[] (λ _, True)
        (λ _ _ _ _, True) True 0)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - rewrite Nat.add_0_r /lt /lt'. cbn [lty_num_receipts]. apply (lty_num_receipts_plug_le Ks)=> e mm /=. lia.
    - destruct (pat_slice_elem_sub lte px).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty Ks)); [done|].
      intros s'. apply lty_wfg_slice_unfocus.
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_asslice_rfnI n K aty Ks _ _ _ (λ ys (_: plist (~~) []), True));
        [done|done|done|done|by apply asslice_blk_pos| |].
      + intros. apply rfn_conv_eq. by rewrite !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_sliceat_same.
      + intros xl _ iv E' m ζm ys q tπ d g tid l _. by apply (slice_unfocus_bconv _ false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_unfocus_blk_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) px :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceAtLty lte px lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_unfocus_blk. Qed.
End slice_absorb_place.
