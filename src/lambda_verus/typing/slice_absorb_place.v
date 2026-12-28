(** * Absorb: a column of a uniform slice place becomes blocked

The focused element [k] of [SliceAtLty lt px lt'], whose position [Ke] has been borrowed
([lt = pctx_plug Ke (OfTy ty)], [lt' = pctx_plug Ke (UniqBlocked ty κ)], [pctx_fields Ke]), is
absorbed into the uniform slice place [SliceLty lt']: the other elements get a blocked leaf
from which nothing was lent (refined by its current value; its inheritance gives back what the
element owns, [uniq_blocked_owned_b_intro]), and the blocking map loses its entries at the
paths of the column in the other elements ([blk_col_filter]). See
[design_docs/slice-unfold-design.md], §3.1 and §3.4 rule 3. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_focus_place slice_elem_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree.
Set Default Proof Using "Type".

Section slice_absorb_place.
  Context `{!typeG Σ}.

  (** ** Refinements *)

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

  Lemma obown_plug_fields_wand {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      tπ d g tid l :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, ltype_obownb bk true false false iv X m p r tπ d g tid l -∗
      ltype_obownb bk true false false iv X' m p' r' tπ d g tid l) -∗
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p') (pctx_rfn Ke x ζm q r')
      tπ d g tid l.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', x, q, tπ, l, HK |- *; simpl in HK; try done.
    { iIntros "HX". iApply "HX". }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "HX (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
    iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|].
    iSplitL "B"; [iExact "B"|]. iSplitL "HX K"; [by iApply (IH with "HX K")|]. iSplitL "A"; [iExact "A"|].
    iExact "P".
  Qed.

  Lemma obown_plug_fields_phantom {iv: bool} {𝔅 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) m (ty: type 𝔅) α
      x ζm q tπ d g tid l :
    pctx_fields Ke →
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty α))) (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x))))
      tπ d g tid l.
  Proof.
    iIntros (HK) "#⧖". iApply (obown_plug_fields_wand with "[]"); [done|].
    iIntros (iv' tπ' l') "H". by iApply (ofty_phantom_bown with "⧖ H").
  Qed.

  (** ** The node: the focused slice place to the uniform one *)

  Lemma slice_absorb_bconv {iv: bool} {𝔄 𝔅} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α px b m ζm ys q
      tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_fields Ke → syn_pindep 𝔅 = true → lty_colok b lt' = true →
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
    by iApply (obown_plug_fields_phantom with "⧖ H").
  Qed.
End slice_absorb_place.
