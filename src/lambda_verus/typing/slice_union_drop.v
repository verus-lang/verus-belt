(** * The invalidation of a union field in every element of a uniform slice place

A value-changing conversion of the elements of a uniform slice place at the same element place
type: every element [x] becomes [g x], at the same byte tree, with refinements of the same
metadata, masks and reservations ([elem_vchange]). In [Uniq] mode at the whole referent of a
unique borrow the body of the borrow is switched to the new value ([cpd_rebody_gen]); in
[Owned] mode the hole keeps its bytes.

The instance: the cell-free field [j] of the union at [Ke] (reached by struct fields) of every
element is invalidated ([type_vplace_slice_union_invalidate_at_instr], the column form of
[type_union_invalidate_leaf_vplace_instr]). With the invalidation of every field but [f] and the
column unfold at the mask "[f] valid" ([type_vplace_slice_union_unfold_at_instr]), the unions of
a column whose elements have [f] valid (and maybe other fields) are unfolded at "only [f]
valid". *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_union_col.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  place_own place_view place_slice slice_uniq_place slice_elem_place place_union_node slice_uniq_col
  slice_box_place.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_union_drop.
  Context `{!typeG Σ}.

  (** ** Value-changing element conversions *)

  (** A refinement [r'] of a new value that can replace [r]: the same metadata and masks, and
      the reservations of [r]. *)
  Definition rfn_vconv {𝔄} (r r': prfn 𝔄) : Prop :=
    prfn_pmeta r' = prfn_pmeta r ∧ (∀ ζl, prfn_rsv r ζl → prfn_rsv r' ζl) ∧
    (∀ n π, prfn_bmask r' n π = prfn_bmask r n π).

  (** [elem_vchange V g lte]: every element [x] of place type [lte] whose value satisfies [V]
      becomes [g x], at the same byte tree, at any mode and well-formed backend, in a mask that
      contains [lazyE]. *)
  Definition elem_vchange {𝔄} (V: ~~𝔄 → Prop) (g: ~~𝔄 → ~~𝔄) (lte: lty 𝔄) : Prop :=
    pat_blk_lfts (lty_pat lte) = [] ∧
    (∀ x ζm q, V x → rfn_vconv (lty_rfn lte x ζm q) (lty_rfn lte (g x) ζm q)) ∧
    (∀ (iv: bool) bk m x ζm q tπ d g' tid l E, V x → lazyE ⊆ E →
      bk_wf bk -∗
      ltype_obownb bk true false false iv lte m (lty_pat lte) (lty_rfn lte x ζm q) tπ d g' tid l ={E}=∗
      ltype_obownb bk true false false iv lte m (lty_pat lte) (lty_rfn lte (g x) ζm q) tπ d g' tid l).

  Lemma rfn_vconv_pctx_fields {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) :
    pctx_fields Ke → rfn_vconv r r' → rfn_vconv (pctx_rfn Ke x ζm q r) (pctx_rfn Ke x ζm q r').
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, q, r, r', HK |- *; simpl in HK; try done.
    apply andb_True in HK as [Hu HK]. destruct u; [done|]. intros Hc.
    destruct (IH (phd (psepr x)) (fcode (length 𝔄lb) ++ q) r r' HK Hc) as (Hpm & Hr & Hm).
    cbn [pctx_rfn]. split_and!.
    - done.
    - intros ζl. rewrite !prfn_rsv_struct !pforall_app /=. intros (? & ? & ?). split_and!; [done| |done].
      by apply Hr.
    - intros n π. cbn [prfn_bmask]. f_equal. f_equal.
      rewrite !pmap_app /= !plist_to_list_app_cons /fslot. by rewrite Hm.
  Qed.

  Lemma rfn_vconv_slice {𝔅} (V: ~~𝔅 → Prop) (g: ~~𝔅 → ~~𝔅) (f: ~~𝔅 → prfn 𝔅) (xs: list (~~𝔅)) :
    (∀ x, V x → rfn_vconv (f x) (f (g x))) → Forall V xs →
    rfn_vconv (𝔄:=sliceₛ 𝔅) (inr (f <$> xs)) (inr (f <$> (g <$> xs))).
  Proof.
    intros H HV. have H' : ∀ j x, xs !! j = Some x → rfn_vconv (f x) (f (g x)).
    { intros j x Hx. apply H. by eapply Forall_lookup_1. }
    split_and!.
    - by rewrite !prfn_pmeta_slice !length_fmap.
    - intros ζl Hf. cbn [prfn_rsv] in Hf |- *. rewrite -list_fmap_compose. apply Forall_fmap.
      apply Forall_fmap in Hf. apply Forall_forall=> x Hx. destruct (H x) as (_ & Hr & _); [by eapply Forall_forall|].
      apply Hr. by eapply (Forall_forall _ _) in Hf; [|exact Hx].
    - intros n π. cbn [prfn_bmask]. f_equal. rewrite -list_fmap_compose !imap_fmap. apply imap_ext=> j x Hx.
      destruct (H' j x Hx) as (_ & _ & Hm). by rewrite /= Hm.
  Qed.

  Lemma rfn_vconv_slice_elem {𝔄} (V: ~~𝔄 → Prop) g (lte: lty 𝔄) xs ζm q :
    elem_vchange V g lte → Forall V xs →
    rfn_vconv (lty_rfn (SliceLty lte) xs ζm q) (lty_rfn (SliceLty lte) (g <$> xs) ζm q).
  Proof.
    intros (Hp & Hc & _) HV. rewrite !lty_rfn_slice_irrel //.
    apply (rfn_vconv_slice V g (λ x, lty_rfn lte x ζm [])); [|done].
    intros x Hx. by apply Hc.
  Qed.

  Lemma slice_elem_vchange_obown {iv: bool} {o bk 𝔄} (V: ~~𝔄 → Prop) g (lte: lty 𝔄) m ys ζm q tπ d g'
      tid l E :
    elem_vchange V g lte → Forall V ys → lazyE ⊆ E →
    bk_wf bk -∗
    ltype_obownb bk o false false iv (SliceLty lte) m (lty_pat (SliceLty lte))
      (lty_rfn (SliceLty lte) ys ζm q) tπ d g' tid l ={E}=∗
    ltype_obownb bk o false false iv (SliceLty lte) m (lty_pat (SliceLty lte))
      (lty_rfn (SliceLty lte) (g <$> ys) ζm q) tπ d g' tid l.
  Proof.
    intros (Hp & _ & Ho) HV HE.
    rewrite !ltype_obown_slice_elem //. iIntros "#Wf". iDestruct 1 as (tπs Ht) "B".
    iAssert ([∗ list] j ↦ x; tπ' ∈ ys; tπs, |={E}=> ltype_obownb bk true false false iv lte m (lty_pat lte)
        (lty_rfn lte (g x) ζm []) tπ' d g' tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j x tπ' Hx _) "H".
      iApply (Ho with "Wf H"); [|done]. by eapply Forall_lookup_1. }
    iMod (big_sepL2_fupd with "B") as "B". iModIntro. iExists tπs. iSplit; [done|].
    by rewrite big_sepL2_fmap_l.
  Qed.

  Lemma slice_sem_pmeta_fmap {𝔅} (g: ~~𝔅 → ~~𝔅) (lte: lty 𝔅) ys ζm q :
    pat_blk_lfts (lty_pat lte) = [] →
    ⊢@{iPropI Σ} ⟨π, sem_pmeta (prfn_den (lty_rfn (SliceLty lte) (g <$> ys) ζm q) π) =
      sem_pmeta (prfn_den (lty_rfn (SliceLty lte) ys ζm q) π)⟩.
  Proof.
    intros Hp. iApply proph_obs_true=> π. rewrite !lty_rfn_slice_irrel //. cbn [prfn_den].
    by rewrite /= !length_fmap.
  Qed.

  (** The conversion of the hole: at the whole referent of a unique borrow, the node in the
      compound body of the borrow at the new value; in [Owned] mode at the mode of the hole. *)
  Lemma vplace_conv_slice_elem_vchange {𝔅 𝔄} (K: pctx (sliceₛ 𝔅) 𝔄) κx (V: ~~𝔅 → Prop) g
      (lte: lty 𝔅) :
    elem_vchange V g lte → lty_hok K (SliceLty lte) →
    vplace_conv_pre K κx (SliceLty lte) (SliceLty lte) (Forall V) (λ ys ys', ys' = g <$> ys).
  Proof.
    intros Hc Hhok. have Hc' := Hc. destruct Hc' as (Hp & _ & _).
    set X := SliceLty lte.
    split; [apply hole_xok_slice_elem; [done|done|done]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E HV ? HE ? Hdh Hvf Hvl)
      "#LFT #PROPH #UNIQ #TIME #Wf #Gk G #⧖D £ ⧗ H".
    set ys := pctx_get K x. set q := pctx_vpath K.
    have HE' : lazyE ⊆ E by set_solver.
    destruct (rfn_vconv_slice_elem V g lte ys ζm q Hc HV) as (Hpm & Hrsv & Hmk).
    destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { (* [Owned] mode at the mode of the hole. *)
      rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok].
      have Hn : lty_fatb X = false by done.
      destruct (pctx_vfat K); rewrite ?(ltype_bown_nonleaf false X Hn);
      (iMod (slice_elem_vchange_obown with "Wf H") as "H"; [done|done|done|];
       iModIntro; iExists (g <$> ys), [], 1%Qp, tπh; iSplit; [done|];
       iSplitR; [iApply slice_sem_pmeta_fmap; done|];
       iSplit; [iPureIntro; intros ζl; rewrite app_nil_r; apply Hrsv|];
       iSplit; [iPureIntro; split; [apply hole_keep_cond|apply hole_keep_ucond];
         (apply hole_keep_bytes; [done|intros n π; apply Hmk|by apply hole_rpin_same_marks])|];
       iSplitR; [done|]; iIntros "_ !>"; by iFrame). }
    (* At the whole referent of a unique borrow. *)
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
    iMod (slice_elem_vchange_obown with "[] N") as "N"; [done|done|done|iApply bk_wf_nil|].
    iDestruct (slice_sem_pmeta_fmap g lte ys ζm q Hp) as "#Sm".
    iDestruct (prfn_mobs_change with "Sm Mo") as "#Mo'"; [done|].
    have Huok := lty_hok_uend K κ _ Hu Hhok.
    iMod (ltype_bown_obs_keep X URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat X))%I as "#Ok'".
    { iNext. rewrite /pat_ok /X (pat_blk_slice_elem _ Hp). done. }
    iMod ("Close" $! (ltype_obown true false false false X 0) (lty_pat X) (lty_rfn X (g <$> ys) ζm q) dh gh []
      1%Qp emp%I with "[%] [%] Sm [] [N]") as "(C' & H1 & _)".
    { intros ζl Hζ. rewrite app_nil_r. by apply Hrsv. }
    { exact Hpm. }
    { done. }
    { iIntros "_ !>". iExists tπ0. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iSplitL; [|done]. iNext.
      iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite Hpm|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iExists (g <$> ys), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iExact "Sm"|].
    iSplit; [iPureIntro; intros ζl Hζ; rewrite app_nil_r; by apply Hrsv|]. iSplit; [done|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G".
    rewrite ltype_own_cp_uniq_cpd //. iFrame "C'".
    iSplit; [iPureIntro; by apply lty_feq_ufeq, (lty_uok_feq _ URoot)|]. iApply utok_slice_nil.
  Qed.

  Lemma ghost_vplace_slice_elem_vchange {𝔅 𝔄} E L p (K: pctx (sliceₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (V: ~~𝔅 → Prop) g (lte: lty 𝔅) :
    elem_vchange V g lte → pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty lte)) +[] (pctx_plug K (SliceLty lte)) +[] 2
      (λ post '-[x], λ mask π, Forall V (pctx_get K x.1) ∧
        post -[(pctx_set K x.1 (g <$> pctx_get K x.1), x.2)] mask π).
  Proof.
    intros Hc Hh Alv. have Hc' := Hc. destruct Hc' as (Hp & _ & _).
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_pre_gen E L p K static
      (SliceLty lte) (SliceLty lte) (Forall V) (λ ys ys', ys' = g <$> ys))].
    - intros post [[x₀ ζm] []] mask π [HV Hπ]. split; [done|].
      intros [x₀' ζm'] Hζ Hin (ys' & -> & Hx). simpl in *. by subst.
    - by apply lctx_lft_alive_static_r.
    - done.
    - done.
    - done.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp.
    - done.
    - by apply lty_wf_to_all.
    - intros ys ys' ->. by rewrite /= length_fmap.
    - intros Hwf. apply vplace_conv_slice_elem_vchange; [done|]. by apply lty_hok_hole_of_wf.
  Qed.

  (** ** The invalidation of a union field in every element *)

  Lemma elem_vchange_union_drop {UL 𝔄l 𝔅} (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (j: fin (length 𝔄l)) :
    syn_nocell (𝔄l !!ₗ j) → pctx_fields Ke →
    pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL tyl)))) = [] →
    elem_vchange (λ _, True) (λ y, pctx_set Ke y ((pctx_get Ke y).1, pset (pctx_get Ke y).2 j None))
      (pctx_plug Ke (OfTy (union_ty UL tyl))).
  Proof.
    intros Hn HK Hp. have ? := pctx_fields_noshr Ke HK.
    have Hin : ∀ y, pctx_in Ke y by intros y; apply pctx_fields_in.
    split_and!; [done| |].
    - intros y ζm q _. rewrite !lty_rfn_plug pctx_get_set // pctx_rfn_set //.
      apply rfn_vconv_pctx_fields; [done|]. split_and!.
      + by rewrite !(prfn_pmeta_sized (𝔄:=unionₛ UL 𝔄l)).
      + intros ??. apply prfn_rsv_in.
      + intros n π. by rewrite !prfn_bmask_inl.
    - iIntros (iv bk m y ζm q tπ d g tid l E _ _) "_ H". rewrite !lty_rfn_plug !lty_pat_plug.
      rewrite pctx_get_set // pctx_rfn_set //.
      iApply (obown_plug_fields_updP Ke bk m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ True%I with "[//] H"); [done|].
      iIntros (iv' tπ' l') "_ H !>". cbn [ltype_obownb lty_rfn lty_pat] in *.
      by iApply union_leaf_drop_b.
  Qed.

  (** The cell-free field [j] of the union at [Ke] of every element is invalidated: the entry
      [j] of each element's union becomes [None] (the bytes stay, the ghost ownership of the
      field is leaked), at any hole ([pctx_hnsl K]). *)
  Lemma type_vplace_slice_union_invalidate_at_instr {UL 𝔄l 𝔅 𝔄} E L I p (Ke: pctx (unionₛ UL 𝔄l) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
    NoCell (𝔄l !!ₗ j) → pctx_fields Ke →
    pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL tyl)))) = [] →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (union_ty UL tyl))))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (union_ty UL tyl))))])
      (λ post '-[x], post -[(pctx_set K x.1 ((λ y, pctx_set Ke y ((pctx_get Ke y).1,
        pset (pctx_get Ke y).2 j None)) <$> pctx_get K x.1), x.2)]).
  Proof.
    intros Hn HK Hp Hh Alv. eapply typed_instr_tr_impl; [|apply typed_instr_of_ghost2;
      by apply (ghost_vplace_slice_elem_vchange E L p K (λ _, True)); [apply elem_vchange_union_drop|..]].
    intros post [x []] mask π Hπ. split; [|exact Hπ]. apply Forall_true. done.
  Qed.
End slice_union_drop.
