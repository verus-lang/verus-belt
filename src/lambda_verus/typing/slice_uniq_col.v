(** * Unique borrows inside the elements of a uniform slice place: the column unfold and fold

The unique borrows at a position [Ke] of every element of a uniform slice place (reached by struct
fields, [pctx_fields Ke]) are unfolded at once, [SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty)))] to
[SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ'))], and folded back: the column forms of
[ghost_unfold_vplace_uniq] and [ghost_fold_vplace_uniq], at the whole referent of a unique borrow.
The node of each unfolded borrow holds its receipts [⧗2]: one package per element, minted by the
[Skip]s of the unfold ([max_usize] of them, as a slice of elements of a nonzero size has at most
[max_usize] elements). The refinement of the node of each element depends on the prophecy variable
of its borrow, so the enclosing borrow is reserved on the variables of all the elements: their
tokens are taken from the bodies of the elements' borrows at once ([tok_open_list]). The fold
changes the depths and the indices of the values of the borrows, per element ([fold_rel]). See
[design_docs/slice-unfold-d8-design.md], §4.1. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From guarding.lib Require Import fractional.
From lrust.typing Require Export slice_box_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_ghost place_slice_uniq place_puniq uniq_bor.
Set Default Proof Using "Type".

Section slice_uniq_col.
  Context `{!typeG Σ}.

  (** ** Accesses to tokens under a guard

      [tok_open E C P Z]: with any timeless [G'] that guards [P], the token [C] is taken; giving it
      back gives [Z] and [G']. *)
  Definition tok_open (E: coPset) (C P Z: iProp Σ) : iProp Σ :=
    ∀ G', ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> P) -∗ G' ={E}=∗ C ∗ (C ={E}=∗ Z ∗ G').

  Lemma tok_open_mono E C P Z Z' : (Z -∗ Z') -∗ tok_open E C P Z -∗ tok_open E C P Z'.
  Proof.
    iIntros "W T" (G' ?) "#Gd G'". iMod ("T" with "[//] Gd G'") as "[$ Cl]".
    iIntros "!> C". iMod ("Cl" with "C") as "[Z $]". by iApply "W".
  Qed.

  (** The tokens of a list of accesses at once: the guard [G] is split in halves, one for each
      access. *)
  Lemma tok_open_list {W} E (ws: list W) (C Z: nat → W → iProp Σ) P G :
    Timeless G → ↑NllftG ⊆ E →
    (G &&{↑NllftG}&&> P) -∗ G -∗ ([∗ list] j ↦ w ∈ ws, tok_open E (C j w) P (Z j w)) ={E}=∗
      ([∗ list] j ↦ w ∈ ws, C j w) ∗
      (([∗ list] j ↦ w ∈ ws, C j w) ={E}=∗ ([∗ list] j ↦ w ∈ ws, Z j w) ∗ G).
  Proof.
    intros HG HE. revert C Z G HG. induction ws as [|w ws IH]; intros C Z G HG.
    { iIntros "_ G _ !>". iSplit; [done|]. iIntros "_ !>". by iFrame. }
    iIntros "#Gd G Ts". cbn [big_opL]. iDestruct "Ts" as "[T Ts]".
    iMod (frac_split_guard_in_half NllftG G P with "G Gd") as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|].
    iMod ("T" with "[%] Gh H1") as "[$ Cl]"; [apply _|].
    iMod (IH (λ j, C (S j)) (λ j, Z (S j)) (fractional.half γh) with "Gh H2 Ts") as "[$ Cls]".
    iIntros "!> [Cw Cs]". iMod ("Cl" with "Cw") as "[$ H1]". iMod ("Cls" with "Cs") as "[$ H2]".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [done|]. done.
  Qed.

  (** ** One unique borrow

      The token of the prophecy variable of a borrow is taken from its body; given back, the leaf
      is unfolded into the node of the borrow, with the receipts [⧗2] of the node
      ([uniq_ofty_unfold_bown] at [Owned 0]). *)

  Lemma uniq_ofty_unfold_open {iv: bool} {𝔄} (ty: type 𝔄) κ' (v: ~~(uniq_borₛ 𝔄)) tπ d g tid l E :
    ↑Nllft ⊆ E →
    llft_ctx -∗ time_ctx -∗ ⧗2 -∗
    ltype_obownb [] false false false iv (OfTy (&uniq{κ'} ty)) 0 (lty_pat (OfTy (&uniq{κ'} ty)))
      (inl (PlaceIn v)) tπ d g tid l -∗
    tok_open E (1:[uniq_prvar (uniq_bor_current v) (uniq_bor_ξi v)]) @[κ']
      (ltype_obownb [] false false false iv (UniqLty (OfTy ty) κ') 0 (lty_pat (UniqLty (OfTy ty) κ'))
        (inr (uniq_bor_thin_ptr v, inl (PlaceIn (uniq_bor_current v)), uniq_bor_ξi v)) tπ d g tid l).
  Proof.
    iIntros (HE) "#LFT #TIME ⧗ H". destruct v as [[[[[l' y] ξi'] d1] g1] idx'].
    iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb) in "H".
    iDestruct "H" as (bπ Ht v fbs Hv Hb) "[Pt Gho]". simpl in Hv. subst v.
    iDestruct "Gho" as "(#Incl' & %Hvr1 & #Vp1 & %Hle1 & Body1)".
    iDestruct "Body1" as (κp' γ') "(#Inclp' & (Gh1 & Tok1) & ⧗1 & #Bor1)".
    iIntros (G' ?) "#Gd G'".
    iMod (proph_idx_bor_gen_tok_acc with "LFT Gd Tok1 Bor1 G'") as "[$ Back]"; [done|].
    iIntros "!> tok". iMod ("Back" with "tok") as "[Tok1 $]". iModIntro.
    iApply (uniq_ofty_unfold_bown [] 0 ty κ' l' y ξi' d1 g1 idx' tπ d g tid l Hvr1 with "TIME Vp1 ⧗").
    iExists bπ. iSplit; [done|]. iExists _, fbs. iSplit; [done|]. iSplit; [done|]. iFrame "Pt".
    iFrame "Incl' Vp1". iSplit; [done|]. iSplit; [done|].
    iExists κp', γ'. rewrite /uniq_bodyγ /uniq_tokγ. by iFrame "∗#".
  Qed.

  (** The unique borrow at a position [Ke] of an element (struct fields). *)
  Lemma obown_plug_fields_open {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      tπ d g tid l E C P :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, ltype_obownb bk true false false iv X m p r tπ d g tid l -∗
      tok_open E C P (ltype_obownb bk true false false iv X' m p' r' tπ d g tid l)) -∗
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    tok_open E C P (ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p')
      (pctx_rfn Ke x ζm q r') tπ d g tid l).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', x, q, tπ, l, HK |- *; simpl in HK; try done.
    { iIntros "HX". iApply "HX". }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "HX (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
    iDestruct (IH with "HX K") as "K"; [done|].
    iApply (tok_open_mono with "[B A P] K"). iIntros "K". rewrite (ltype_obown_gstruct_field bk).
    iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|]. by iFrame.
  Qed.

  (** The prophecy variable of the unique borrow at [Ke] of an element [x]. *)
  Definition elem_uprvar {𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (x: ~~𝔄) : proph_var :=
    uniq_prvar (uniq_bor_current (pctx_get Ke x)) (uniq_bor_ξi (pctx_get Ke x)).

  Lemma elem_uniq_unfold_open {iv: bool} {𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' x ζm
      tπ d g tid l E :
    pctx_fields Ke → ↑Nllft ⊆ E →
    llft_ctx -∗ time_ctx -∗ ⧗2 -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy (&uniq{κ'} ty))) 0
      (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) (lty_rfn (pctx_plug Ke (OfTy (&uniq{κ'} ty))) x ζm [])
      tπ d g tid l -∗
    tok_open E (1:[elem_uprvar Ke x]) @[κ']
      (ltype_obownb [] true false false iv (pctx_plug Ke (UniqLty (OfTy ty) κ')) 0
        (lty_pat (pctx_plug Ke (UniqLty (OfTy ty) κ'))) (lty_rfn (pctx_plug Ke (UniqLty (OfTy ty) κ')) x ζm [])
        tπ d g tid l).
  Proof.
    iIntros (HK HE) "#LFT #TIME ⧗". rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn lty_pat].
    iApply obown_plug_fields_open; [done|]. iIntros (iv' tπ' l') "H".
    iEval (rewrite -(ltype_obownb_colok_o [] false false false (OfTy (&uniq{κ'} ty))) //) in "H".
    iApply (tok_open_mono with "[]"); last first.
    { rewrite /elem_uprvar. iApply (uniq_ofty_unfold_open with "LFT TIME ⧗ H"). done. }
    iIntros "H". by rewrite (ltype_obownb_colok_o [] false false false (UniqLty (OfTy ty) κ')).
  Qed.

  (** ** The elements of a slice place *)

  Lemma pat_blk_plug_nil {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X X': lty 𝔅) :
    pat_blk_lfts (lty_pat X') = [] → pat_blk_lfts (lty_pat (pctx_plug Ke X)) = [] →
    pat_blk_lfts (lty_pat (pctx_plug Ke X')) = [].
  Proof.
    intros HpX' Hp. rewrite lty_pat_plug. rewrite lty_pat_plug in Hp.
    destruct (pat_blk_lfts (pctx_pat Ke (lty_pat X'))) as [|α ?] eqn:E; [done|].
    have Hα : α ∈ pat_blk_lfts (pctx_pat Ke (lty_pat X')) by rewrite E; left.
    destruct (pat_blk_lfts_plug Ke (lty_pat X) (lty_pat X') α Hα) as [H|H];
      [rewrite HpX' in H|rewrite Hp in H]; by apply not_elem_of_nil in H.
  Qed.

  (** The elements of the slice place, each with one access to the token of its borrow. *)
  Lemma slice_uniq_unfold_open {iv: bool} {o 𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' ys ζm q
      tπ d g tid l E :
    let lt := pctx_plug Ke (OfTy (&uniq{κ'} ty)) in
    let lt' := pctx_plug Ke (UniqLty (OfTy ty) κ') in
    pctx_fields Ke → ↑Nllft ⊆ E → pat_blk_lfts (lty_pat lt) = [] →
    llft_ctx -∗ time_ctx -∗ ([∗ list] _ ∈ ys, ⧗2) -∗
    ltype_obownb [] o false false iv (SliceLty lt) 0 (lty_pat (SliceLty lt)) (lty_rfn (SliceLty lt) ys ζm q)
      tπ d g tid l -∗
    ∃ tπs, ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗ ⌜length ys = length tπs⌝ ∗
      [∗ list] j ↦ w ∈ zip ys tπs, tok_open E (1:[elem_uprvar Ke w.1]) @[κ']
        (ltype_obownb [] true false false iv lt' 0 (lty_pat lt') (lty_rfn lt' w.1 ζm []) w.2 d g tid
          (l +ₗ (j * syn_bsize 𝔄)%nat)).
  Proof.
    intros lt lt' HK HE Hp. iIntros "#LFT #TIME Ps H".
    rewrite ltype_obown_slice_elem //. iDestruct "H" as (tπs Ht) "B".
    iDestruct (big_sepL2_length with "B") as %Hl.
    iExists tπs. iSplit; [done|]. iSplit; [done|].
    iAssert ([∗ list] j ↦ x; tπ' ∈ ys; tπs, ⧗2 ∗ ltype_obownb [] true false false iv lt 0 (lty_pat lt)
      (lty_rfn lt x ζm []) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[Ps B]" as "B".
    { iApply big_sepL2_sep. iFrame "B". rewrite big_sepL2_const_sepL_l. by iFrame. }
    rewrite big_sepL2_alt. iDestruct "B" as "[_ B]".
    iApply (big_sepL_impl with "B"). iIntros "!>" (j w _) "[⧗ H]".
    by iApply (elem_uniq_unfold_open with "LFT TIME ⧗ H").
  Qed.

  Lemma slice_uniq_close {iv: bool} {o 𝔅} (lt': lty 𝔅) ys ζm q tπs tπ d g tid l :
    pat_blk_lfts (lty_pat lt') = [] → (∀ π, tπ π = elems_tree tπs π) → length ys = length tπs →
    ([∗ list] j ↦ w ∈ zip ys tπs, ltype_obownb [] true false false iv lt' 0 (lty_pat lt')
      (lty_rfn lt' w.1 ζm []) w.2 d g tid (l +ₗ (j * syn_bsize 𝔅)%nat)) -∗
    ltype_obownb [] o false false iv (SliceLty lt') 0 (lty_pat (SliceLty lt')) (lty_rfn (SliceLty lt') ys ζm q)
      tπ d g tid l.
  Proof.
    iIntros (Hp Ht Hl) "B". rewrite ltype_obown_slice_elem //. iExists tπs. iSplit; [done|].
    rewrite big_sepL2_alt. by iFrame.
  Qed.

  (** The reservation of the new refinement. *)
  Lemma prfn_rsv_pctx_fields {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) ζl :
    pctx_fields Ke → prfn_rsv r' ζl →
    prfn_rsv (pctx_rfn Ke x ζm q r) ζl → prfn_rsv (pctx_rfn Ke x ζm q r') ζl.
  Proof.
    intros HK Hr'. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, q, r, r', HK, Hr' |- *; simpl in HK; try done.
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_rfn]. rewrite !prfn_rsv_struct !pforall_app /=. intros (? & ? & ?). split_and!; [done| |done].
    by eapply IH.
  Qed.

  Lemma prfn_rsv_slice_uniq_unfold {𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' ys ζm q ζl :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
    pat_blk_lfts (lty_pat (pctx_plug Ke (UniqLty (OfTy ty) κ'))) = [] →
    prfn_rsv (lty_rfn (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) ys ζm q) ζl →
    prfn_rsv (lty_rfn (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ'))) ys ζm q) (ζl ++ (elem_uprvar Ke <$> ys)).
  Proof.
    intros HK Hp Hp'. rewrite !lty_rfn_slice_irrel //. cbn [prfn_rsv].
    rewrite !Forall_fmap. intros Hf. apply Forall_forall=> x Hx.
    have Hx' := proj1 (Forall_forall _ _) Hf x Hx. rewrite /compose in Hx' |- *.
    rewrite !lty_rfn_plug. rewrite lty_rfn_plug in Hx'. cbn [lty_rfn] in Hx' |- *.
    apply (prfn_rsv_pctx_fields Ke x ζm [] (inl (PlaceIn (pctx_get Ke x)))); [done| |].
    - eapply prfn_rsv_weaken; [|apply (prfn_rsv_uniq_leaf _ _ _ ζl)].
      intros ζ. rewrite elem_of_app elem_of_list_singleton. intros [?| ->]; apply elem_of_app; [by left|right].
      apply elem_of_list_fmap. by exists x.
    - eapply prfn_rsv_weaken; [|exact Hx']. intros ζ ?. apply elem_of_app. by left.
  Qed.

  (** ** The column unfold *)

  Lemma utok_slice_nil {𝔄} (lt: lty 𝔄) p : ⊢ utok false (SliceLty lt) p.
  Proof. by rewrite /utok /= otoks_nil. Qed.

  (** At the whole referent of a unique borrow: the node in the compound body of the borrow,
      reserved on the variables of the elements' borrows. *)
  Lemma vplace_conv_slice_uniq_unfold {𝔄 𝔅 𝔇} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' c' :
    let lt := pctx_plug Ke (OfTy (&uniq{κ'} ty)) in
    let lt' := pctx_plug Ke (UniqLty (OfTy ty) κ') in
    pctx_uend K = Some κ → pctx_fields Ke → pat_blk_lfts (lty_pat lt) = [] →
    max_usize ≤ c' → 0 < syn_bsize 𝔄 →
    vplace_conv_genmWIPX K (SliceLty lt) (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True κ' True c'.
  Proof.
    intros lt lt' Hu HK Hp Hc' Hsz.
    have Hp' : pat_blk_lfts (lty_pat lt') = [] by apply (pat_blk_plug_nil Ke (OfTy (&uniq{κ'} ty))).
    subst lt lt'.
    split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl)
      "#LFT #PROPH #UNIQ _ _ #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Huok := lty_hok_uend K κ _ Hu Huk.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))).
    set X' := SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')).
    set ζl' := elem_uprvar Ke <$> ys.
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hrsv : ∀ ζl, prfn_rsv (lty_rfn X ys ζm q) ζl → prfn_rsv (lty_rfn X' ys ζm q) (ζl ++ ζl').
    { intros ζl. by apply prfn_rsv_slice_uniq_unfold. }
    have Hpm : prfn_pmeta (lty_rfn X' ys ζm q) = prfn_pmeta (lty_rfn X ys ζm q).
    { rewrite /X /X' !lty_rfn_slice_irrel // !prfn_pmeta_slice !length_fmap. done. }
    have Hsm : ∀ π, sem_pmeta (prfn_den (lty_rfn X' ys ζm q) π) = sem_pmeta (prfn_den (lty_rfn X ys ζm q) π).
    { intros π. rewrite /X /X' !lty_rfn_slice_irrel //. cbn [prfn_den]. by rewrite /= !length_fmap. }
    cbv beta.
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] _]".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold X)])%I as "#Gk'".
    { iApply (guards_transitive with "Gk").
      iApply llftl_incl_glb; (iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]);
        [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ'])%I as "#Hκ'".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_split with "£") as "[£D £1]".
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    have Hlen : length ys ≤ c'.
    { have := max_usize_len lh (length ys) (syn_bsize 𝔄) Hsz Hvl. lia. }
    iDestruct (pkg_split_list ys c' (2 + D) Hlen with "⧗x") as "Ps".
    iAssert ([∗ list] _ ∈ ys, ⧗2)%I with "[Ps]" as "Ps".
    { iApply (big_sepL_impl with "Ps"). iIntros "!>" (j y _) "P".
      iApply (cumulative_time_receipt_mono with "P"). lia. }
    iDestruct (slice_uniq_unfold_open Ke ty κ' ys ζm q tπ0 dh gh tid lh E with "LFT TIME Ps N")
      as (tπs Ht Hl) "Ts"; [done|done|done|].
    iMod (tok_open_list E (zip ys tπs) (λ _ w, 1:[elem_uprvar Ke w.1])%I
      (λ j w, ltype_obownb [] true false false false (pctx_plug Ke (UniqLty (OfTy ty) κ')) 0
        (lty_pat (pctx_plug Ke (UniqLty (OfTy ty) κ'))) (lty_rfn (pctx_plug Ke (UniqLty (OfTy ty) κ')) w.1 ζm [])
        w.2 dh gh tid (lh +ₗ (j * syn_bsize 𝔄)%nat))%I @[κ'] (fractional.half γh)
      with "Hκ' H2 Ts") as "[Toks Cls]"; [done|].
    have Hz : (λ w: ~~𝔄 * proph btree, elem_uprvar Ke w.1) <$> zip ys tπs = ζl'.
    { rewrite /ζl'. rewrite -{2}(fst_zip ys tπs); [|lia]. by rewrite -list_fmap_compose. }
    iAssert (1:+[ζl'])%I with "[Toks]" as "Toks".
    { rewrite -Hz big_sepL_fmap. iExact "Toks". }
    iModIntro. iSplit; [done|]. iExists (), ζl', 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iApply proph_obs_true=> π; apply Hsm|].
    iSplit; [iPureIntro; exact Hrsv|]. iSplit; [done|]. iFrame "Toks". iIntros "Toks".
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X' ys ζm q) dh gh ζl'
      1%Qp (fractional.half γh) with "[%] [%] [] Toks [Cls]") as "(C' & H1 & H2)".
    { exact Hrsv. }
    { exact Hpm. }
    { iApply proph_obs_true=> π. apply Hsm. }
    { iIntros "Toks". iMod ("Cls" with "[Toks]") as "[Zs $]".
      { rewrite -Hz big_sepL_fmap. iExact "Toks". }
      iDestruct (slice_uniq_close (o:=true) (pctx_plug Ke (UniqLty (OfTy ty) κ')) ys ζm q tπs tπ0 dh gh tid lh
        with "Zs") as "N"; [done|done|done|].
      iAssert (prfn_mobs (lty_rfn X' ys ζm q)) as "#Mo'".
      { rewrite /X' lty_rfn_slice_irrel //. iApply prfn_mobs_slice. }
      iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|].
      iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
      { iNext. rewrite /pat_ok /X' (pat_blk_slice_elem _ Hp'). done. }
      iModIntro. iExists tπ0. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iNext. iEval (rewrite -Hf). iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite Hpm|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iFrame "G". iSplitL; [|by iApply proph_obs_true].
    rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'". iFrame "C'".
    iSplit; [iPureIntro; by apply lty_feq_ufeq, (lty_uok_feq _ URoot)|]. iApply utok_slice_nil.
  Qed.

  Lemma lty_wfg_slice_uniq_unfold {𝔄 𝔇} s (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
    pctx_fields Ke →
    lty_wfg s (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) →
    lty_wfg s (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ'))).
  Proof.
    intros HK (Hp & Hr & Hu & Hs & Hwe & Hco).
    split_and!; [done|done| |done| |].
    - rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
    - apply (lty_wfg_plug_change Ke _ (OfTy (&uniq{κ'} ty))); [|exact Hwe|].
      + done.
      + apply (lty_wfg_unfold_uniq _ (&uniq{κ'} ty)); [done|]. apply (lty_wfg_plug Ke _ _ Hwe).
    - by apply (lty_colok_plug_fields Ke false (OfTy (&uniq{κ'} ty))).
  Qed.

  (** The unfold of the unique borrows at [Ke] of every element, at the whole referent of a unique
      borrow, with one package per element for the receipts of the nodes ([max_usize] of them,
      the elements not zero-sized). *)
  Lemma ghost_vplace_slice_uniq_unfold {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
    is_Some (pctx_uend K) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ' →
    0 < syn_bsize 𝔄 →
    vplace_ghost E L p (pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))) +[]
      (pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))) +[] (0 + max_usize + 2)
      (λ post '-[a], post -[a]).
  Proof.
    intros HK Hp [κ Hu] Alv Alvκ Hsz.
    have Hp' : pat_blk_lfts (lty_pat (pctx_plug Ke (UniqLty (OfTy ty) κ'))) = []
      by apply (pat_blk_plug_nil Ke (OfTy (&uniq{κ'} ty))).
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmWIPX E L p K
      (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))
      +[] +[] -[] (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _, True) (λ _ _ _, True) True 0 κ' True%I max_usize)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ [] _ _. by destruct a.
    - by iIntros.
    - exact Alv.
    - exact Alvκ.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. cbn [lty_num_receipts]. apply lty_ncol_plug_fields; [done|]. intros e mm. simpl. lia.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp'.
    - by apply (pctx_hnsl_uend K κ).
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_uniq_unfold.
    - done.
    - by iIntros.
    - by apply (vplace_conv_slice_uniq_unfold K κ).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_uniq_unfold_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
    is_Some (pctx_uend K) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ' →
    0 < syn_bsize 𝔄 →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))]
      (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))])
      (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost_skips. by apply ghost_vplace_slice_uniq_unfold. Qed.

  (** ** The column fold *)

  Lemma pctx_fields_noshr {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → PctxNoShr Ke.
  Proof.
    rewrite /PctxNoShr. induction Ke; simpl; try done. intros H. apply andb_True in H as [_ H]. by apply IHKe.
  Qed.

  (** As [uniq_ofty_fold_bown], at the tree of the node (that of its pointer). *)
  Lemma uniq_ofty_fold_bown_same {iv: bool} bk m {𝔄} (ty: type 𝔄) κ l' x ξi tπ d g tid l :
    ltype_obownb bk false false false iv (UniqLty (OfTy ty) κ) m (lty_pat (UniqLty (OfTy ty) κ))
      (inr (l', inl (PlaceIn x), ξi)) tπ d g tid l ⊢
    ⧗(2 + m) ∗ ∃ d' g' idx,
      ltype_obownb bk false false false iv (OfTy (&uniq{κ} ty)) m (lty_pat (OfTy (&uniq{κ} ty)))
        (inl (PlaceIn (𝔄:=uniq_borₛ 𝔄) (l', x, ξi, d', g', idx))) tπ d g tid l.
  Proof.
    have ?: Inhabited (~~𝔄) := populate x. have ?: Inhabited Idx := populate idx_dummy.
    rewrite /= /uniq_bnodeb /uown_t /= prfn_pmeta_inl /= prfn_wit_in.
    iIntros "(%tπ' & (%bs & %Htπ & Pt) & %Hvr & Vp & $ & _ & _ & H)".
    iDestruct "H" as "(Incl & %d' & %g' & Hle & [(%y & %idx & Hy & _ & Body) _])".
    iExists d', g', idx, (λ _, inr <$> bs). iSplit; [done|].
    iExists _, (inr <$> bs). iSplit; [done|]. iSplit; [done|].
    rewrite /ofty_owned_atb bkfrz_uniq_bor_gen. iSplitL "Pt"; [iExists bs; by iFrame|].
    iNext. iDestruct "Hy" as %->. by iFrame.
  Qed.

  Lemma obown_plug_fields_ex {iv: bool} {T 𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r
      (r': T → prfn 𝔅) x ζm q tπ d g tid l (A: iProp Σ) :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, ltype_obownb bk true false false iv X m p r tπ d g tid l -∗
      A ∗ ∃ t, ltype_obownb bk true false false iv X' m p' (r' t) tπ d g tid l) -∗
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    A ∗ ∃ t, ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p')
      (pctx_rfn Ke x ζm q (r' t)) tπ d g tid l.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', x, q, tπ, l, HK |- *; simpl in HK; try done.
    { iIntros "HX". iApply "HX". }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "HX (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
    iDestruct (IH with "HX K") as "[$ (%t & K)]"; [done|].
    iExists t. rewrite (ltype_obown_gstruct_field bk).
    iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|]. by iFrame.
  Qed.

  (** The new value of an element: the depths and the index of the value of its borrow at [Ke]
      changed. *)
  Definition fold_rel {𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (y y': ~~𝔄) : Prop :=
    ∃ d g idx, y' = pctx_set Ke y (uniq_bor_set_meta (pctx_get Ke y) d g idx).

  Lemma elem_uniq_fold {iv: bool} {𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' y ζm
      tπ d g tid l :
    pctx_fields Ke →
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqLty (OfTy ty) κ')) 0
      (lty_pat (pctx_plug Ke (UniqLty (OfTy ty) κ'))) (lty_rfn (pctx_plug Ke (UniqLty (OfTy ty) κ')) y ζm [])
      tπ d g tid l -∗
    ∃ y', ⌜fold_rel Ke y y'⌝ ∗
      ltype_obownb [] true false false iv (pctx_plug Ke (OfTy (&uniq{κ'} ty))) 0
        (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) (lty_rfn (pctx_plug Ke (OfTy (&uniq{κ'} ty))) y' ζm [])
        tπ d g tid l.
  Proof.
    iIntros (HK) "H". have ? := pctx_fields_noshr Ke HK.
    iEval (rewrite lty_rfn_plug lty_pat_plug; cbn [lty_rfn lty_pat]) in "H".
    iDestruct (obown_plug_fields_ex Ke [] 0 _ (OfTy (&uniq{κ'} ty)) _ PatLeaf _
      (λ t: nat * nat * Idx, inl (PlaceIn (uniq_bor_set_meta (pctx_get Ke y) t.1.1 t.1.2 t.2)))
      y ζm [] tπ d g tid l True%I with "[] H") as "[_ (%t & H)]"; [done| |].
    { iIntros (iv' tπ' l') "H".
      iEval (rewrite -(ltype_obownb_colok_o [] false false false (UniqLty (OfTy ty) κ')) //) in "H".
      destruct (pctx_get Ke y) as [[[[[lp z] ξi] d1] g1] idx1].
      cbn [uniq_bor_thin_ptr uniq_bor_current uniq_bor_ξi uniq_bor_set_meta fst snd].
      iDestruct (uniq_ofty_fold_bown_same with "H") as "[_ (%d' & %g' & %idx & H)]".
      iSplit; [done|]. iExists (d', g', idx).
      iEval (rewrite (ltype_obownb_colok_o (iv:=iv') [] false false false (OfTy (&uniq{κ'} ty))) //) in "H".
      iExact "H". }
    iExists (pctx_set Ke y (uniq_bor_set_meta (pctx_get Ke y) t.1.1 t.1.2 t.2)).
    iSplit; [iPureIntro; by exists t.1.1, t.1.2, t.2|].
    rewrite lty_rfn_plug lty_pat_plug. cbn [lty_rfn lty_pat].
    rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
    iExact "H".
  Qed.

  Lemma big_sepL2_exist_rel {A B} (R: A → A → Prop) (Φ: nat → A → B → iProp Σ) (l1: list A) (l2: list B) :
    ([∗ list] j ↦ a; b ∈ l1; l2, ∃ a', ⌜R a a'⌝ ∗ Φ j a' b) ⊢
    ∃ l1', ⌜Forall2 R l1 l1'⌝ ∗ [∗ list] j ↦ a; b ∈ l1'; l2, Φ j a b.
  Proof.
    revert Φ l2. induction l1 as [|a l1 IH]; intros Φ l2.
    - iIntros "H". iDestruct (big_sepL2_nil_inv_l with "H") as %->. iExists []. by iSplit.
    - iIntros "H". iDestruct (big_sepL2_cons_inv_l with "H") as (b l2' ->) "[(%a' & %Ha & H) Hs]".
      iDestruct (IH (λ j, Φ (S j)) with "Hs") as (l1' Hl) "Hs". iExists (a' :: l1').
      iSplit; [iPureIntro; by constructor|]. rewrite big_sepL2_cons. iFrame.
  Qed.

  Lemma slice_uniq_fold {iv: bool} {o 𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' ys ζm q
      tπ d g tid l :
    let lt := pctx_plug Ke (OfTy (&uniq{κ'} ty)) in
    let lt' := pctx_plug Ke (UniqLty (OfTy ty) κ') in
    pctx_fields Ke → pat_blk_lfts (lty_pat lt) = [] → pat_blk_lfts (lty_pat lt') = [] →
    ltype_obownb [] o false false iv (SliceLty lt') 0 (lty_pat (SliceLty lt')) (lty_rfn (SliceLty lt') ys ζm q)
      tπ d g tid l -∗
    ∃ ys', ⌜Forall2 (fold_rel Ke) ys ys'⌝ ∗
      ltype_obownb [] o false false iv (SliceLty lt) 0 (lty_pat (SliceLty lt)) (lty_rfn (SliceLty lt) ys' ζm q)
        tπ d g tid l.
  Proof.
    intros lt lt' HK Hp Hp'. rewrite ltype_obown_slice_elem //. iDestruct 1 as (tπs Ht) "B".
    iAssert ([∗ list] j ↦ y; tπ' ∈ ys; tπs, ∃ y', ⌜fold_rel Ke y y'⌝ ∗
      ltype_obownb [] true false false iv lt 0 (lty_pat lt) (lty_rfn lt y' ζm []) tπ' d g tid
        (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπ' _ _) "H". by iApply elem_uniq_fold. }
    iDestruct (big_sepL2_exist_rel with "B") as (ys' Hys) "B".
    iExists ys'. iSplit; [done|]. rewrite ltype_obown_slice_elem //. iExists tπs. by iSplit.
  Qed.

  Lemma prfn_rsv_slice_uniq_fold {𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' ys ys' ζm q ζl :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
    pat_blk_lfts (lty_pat (pctx_plug Ke (UniqLty (OfTy ty) κ'))) = [] →
    Forall2 (fold_rel Ke) ys ys' →
    prfn_rsv (lty_rfn (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ'))) ys ζm q) ζl →
    prfn_rsv (lty_rfn (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) ys' ζm q) ζl.
  Proof.
    intros HK Hp Hp' Hys. have ? := pctx_fields_noshr Ke HK.
    rewrite !lty_rfn_slice_irrel //. cbn [prfn_rsv]. rewrite !Forall_fmap.
    intros Hf. induction Hys as [|y y' ys ys' Hy _ IH]; [done|].
    apply Forall_cons in Hf as [Hf0 Hf]. constructor; [|by apply IH].
    rewrite /compose in Hf0 |- *. destruct Hy as (d0 & g0 & idx0 & ->).
    rewrite lty_rfn_plug. rewrite lty_rfn_plug in Hf0. cbn [lty_rfn] in Hf0 |- *.
    rewrite pctx_rfn_set; [|by apply pctx_fields_in].
    eapply prfn_rsv_pctx_fields; [done| |exact Hf0]. apply prfn_rsv_in.
  Qed.

  (** At the whole referent of a unique borrow: the node in the compound body of the borrow (its
      reservation is kept). *)
  Lemma vplace_conv_slice_uniq_fold {𝔄 𝔅 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) κ κx
      (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
    let lt := pctx_plug Ke (OfTy (&uniq{κ'} ty)) in
    let lt' := pctx_plug Ke (UniqLty (OfTy ty) κ') in
    pctx_uend K = Some κ → pctx_fields Ke → pat_blk_lfts (lty_pat lt) = [] →
    lty_hok K (SliceLty lt) →
    vplace_conv K κx (SliceLty lt') (SliceLty lt) (Forall2 (fold_rel Ke)).
  Proof.
    intros lt lt' Hu HK Hp Hhok.
    have Hp' : pat_blk_lfts (lty_pat lt') = [] by apply (pat_blk_plug_nil Ke (OfTy (&uniq{κ'} ty))).
    subst lt lt'.
    split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E _ ? HE ? Hdh ? Hvl)
      "#LFT #PROPH #UNIQ #TIME _ #Gk G #⧖D £ ⧗ H".
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')).
    set X' := SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))).
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[%Hfe C] _]".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold X)])%I as "#Gk'".
    { iApply (guards_transitive with "Gk").
      iApply llftl_incl_glb; (iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]);
        [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_weaken 1 with "£") as "£1"; [lia|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    iDestruct (slice_uniq_fold Ke ty κ' ys ζm q tπ0 dh gh tid lh with "N") as (ys' Hys) "N"; [done..|].
    have Hlen : length ys' = length ys by symmetry; apply (Forall2_length _ _ _ Hys).
    have Hrsv : ∀ ζl, prfn_rsv (lty_rfn X ys ζm q) ζl → prfn_rsv (lty_rfn X' ys' ζm q) (ζl ++ []).
    { intros ζl Hζ. rewrite app_nil_r. by eapply prfn_rsv_slice_uniq_fold. }
    have Hpm : prfn_pmeta (lty_rfn X' ys' ζm q) = prfn_pmeta (lty_rfn X ys ζm q).
    { rewrite /X /X' !lty_rfn_slice_irrel // !prfn_pmeta_slice !length_fmap. by rewrite Hlen. }
    have Hsm : ∀ π, sem_pmeta (prfn_den (lty_rfn X' ys' ζm q) π) = sem_pmeta (prfn_den (lty_rfn X ys ζm q) π).
    { intros π. rewrite /X /X' !lty_rfn_slice_irrel //. cbn [prfn_den]. by rewrite /= !length_fmap Hlen. }
    iAssert (prfn_mobs (lty_rfn X' ys' ζm q)) as "#Mo'".
    { rewrite /X' lty_rfn_slice_irrel //. iApply prfn_mobs_slice. }
    have Huok := lty_hok_uend K κ _ Hu Hhok.
    iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
    { iNext. rewrite /pat_ok /X' (pat_blk_slice_elem _ Hp). done. }
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X' ys' ζm q) dh gh []
      1%Qp emp%I with "[%] [%] [] [] [N]") as "(C' & H1 & _)".
    { exact Hrsv. }
    { exact Hpm. }
    { iApply proph_obs_true=> π. apply Hsm. }
    { done. }
    { iIntros "_ !>". iExists tπ0. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iSplitL; [|done]. iNext. iEval (rewrite -Hf).
      iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite Hpm|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iExists ys', [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iApply proph_obs_true=> π; apply Hsm|].
    iSplit; [iPureIntro; exact Hrsv|]. iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". iFrame "G".
    rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'". iFrame "C'".
    iSplit; [iPureIntro; by apply lty_feq_ufeq, (lty_uok_feq _ URoot)|]. iApply utok_slice_nil.
  Qed.

  Lemma lty_wfg_slice_uniq_fold {𝔄 𝔇} s (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
    pctx_fields Ke →
    lty_wfg s (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ'))) →
    lty_wfg s (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty)))).
  Proof.
    intros HK (Hp & Hr & Hu & Hs & Hwe & Hco).
    split_and!; [done|done| |done| |].
    - rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
    - apply (lty_wfg_plug_change Ke _ (UniqLty (OfTy ty) κ')); [|exact Hwe|].
      + done.
      + apply (lty_wfg_fold_ofty _ (UniqLty (OfTy ty) κ')); [by intros []|done|].
        apply (lty_wfg_plug Ke _ _ Hwe).
    - by apply (lty_colok_plug_fields Ke false (UniqLty (OfTy ty) κ')).
  Qed.

  (** The fold of the unique borrows at [Ke] of every element, at the whole referent of a unique
      borrow: the depths and the indices of the values of the borrows change ([fold_rel]). *)
  Lemma ghost_vplace_slice_uniq_fold {𝔄 𝔅 𝔇} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
    is_Some (pctx_uend K) → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))) +[]
      (pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))) +[] 2
      (λ post '-[x], λ mask π, ∀ ys', Forall2 (fold_rel Ke) (pctx_get K x.1) ys' →
        post -[(pctx_set K x.1 ys', x.2)] mask π).
  Proof.
    intros HK Hp [κ Hu] Alv.
    have Hp' : pat_blk_lfts (lty_pat (pctx_plug Ke (UniqLty (OfTy ty) κ'))) = []
      by apply (pat_blk_plug_nil Ke (OfTy (&uniq{κ'} ty))).
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_pre_gen E L p K static
      (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ'))) (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))
      (λ _, True) (Forall2 (fold_rel Ke)))].
    - intros post [[x₀ ζm] []] mask π Hπ. split; [done|].
      intros [x₀' ζm'] Hζ Hin (ys' & Hys & Hx). simpl in *. subst. by apply Hπ.
    - by apply lctx_lft_alive_static_r.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - intros e mm. cbn [lty_num_receipts]. apply lty_ncol_plug_fields; [done|]. intros e' mm'. simpl. lia.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp.
    - by apply (pctx_hnsl_uend K κ).
    - apply lty_wf_to_all=> s. by apply lty_wfg_slice_uniq_fold.
    - intros y y' Hys. simpl. by rewrite (Forall2_length _ _ _ Hys).
    - intros Hwf. apply (vplace_conv_slice_uniq_fold K κ); [done|done|done|].
      by apply lty_hok_hole_of_wf.
  Qed.

  Lemma type_vplace_slice_uniq_fold_instr {𝔄 𝔅 𝔇} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
    is_Some (pctx_uend K) → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))])
      (λ post '-[x], λ mask π, ∀ ys', Forall2 (fold_rel Ke) (pctx_get K x.1) ys' →
        post -[(pctx_set K x.1 ys', x.2)] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_uniq_fold. Qed.
End slice_uniq_col.
