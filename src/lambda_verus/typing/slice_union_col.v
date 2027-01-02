(** * Unions inside the elements of uniform slice places

The unions at a position [Ke] of every element of a uniform slice place (reached by struct
fields, [pctx_fields Ke]) are unfolded at once into the unions of the leaves of the fields valid
in a mask [vm], [SliceLty (pctx_plug Ke (OfTy (union_ty UL tyl)))] to [SliceLty (pctx_plug Ke
(UnionLty UL tyl (uleaves tyl vm)))], with the obligation that every element has the valid
fields [vm] (the column form of [type_unfold_vplace_union_instr]: each element's union node
allocates its own counting storage), and folded back at any hole (the column form of
[type_fold_vplace_union_instr]: each node's storage is retired, and its leaf is at a new byte
tree with the same bytes). The value does not change. See [design_docs/slice-unfold-d8-design.md],
§6.1. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_box_place place_union.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  place_own place_view place_slice slice_uniq_place slice_elem_place place_union_node place_res_view
  slice_absorb_dep slice_uniq_col bown_frepr lty_forget slice_unblock_box.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_union_col.
  Context `{!typeG Σ}.

  (** ** Element conversions with a condition on the value

      [elem_convV V lte lte']: as [elem_convU], for the elements whose value satisfies [V], at
      any mode and any well-formed backend, in a mask that contains [lazyE]. *)
  Definition elem_convV {𝔄} (V: ~~𝔄 → Prop) (lte lte': lty 𝔄) : Prop :=
    lty_fold lte' = lty_fold lte ∧
    pat_blk_lfts (lty_pat lte) = [] ∧ pat_blk_lfts (lty_pat lte') = [] ∧
    (lty_colok false lte = true → lty_colok false lte' = true) ∧
    (∀ e mm, lty_ncol lte' e mm ≤ lty_ncol lte e mm) ∧
    (∀ s, lty_wfg s lte → lty_wfg s lte') ∧
    (∀ x, V x → lty_vin lte x → lty_vin lte' x) ∧
    (∀ x ζm q, V x → rfn_conv (lty_rfn lte x ζm q) (lty_rfn lte' x ζm q)) ∧
    (∀ (iv: bool) bk m x ζm q tπ d g tid l E, V x → lazyE ⊆ E →
      bk_wf bk -∗
      ltype_obownb bk true false false iv lte m (lty_pat lte) (lty_rfn lte x ζm q) tπ d g tid l ={E}=∗
      ltype_obownb bk true false false iv lte' m (lty_pat lte') (lty_rfn lte' x ζm q) tπ d g tid l) ∧
    lty_xexcl lte' = lty_xexcl lte.

  (** [obown_plug_fields_upd] with a persistent hypothesis [P] of the conversion. *)
  Lemma obown_plug_fields_updP {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      tπ d g tid l E (P: iProp Σ) `{!Persistent P} :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, P -∗ ltype_obownb bk true false false iv X m p r tπ d g tid l ={E}=∗
      ltype_obownb bk true false false iv X' m p' r' tπ d g tid l) →
    P -∗ ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l ={E}=∗
    ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p') (pctx_rfn Ke x ζm q r')
      tπ d g tid l.
  Proof.
    intros HK HX. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', HX, x, q, tπ, l, HK |- *; simpl in HK; try done; try by apply HX.
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "#P (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & Pd)".
    iMod (IH with "P K") as "K"; [done|done|].
    iModIntro. iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|]. by iFrame.
  Qed.

  Lemma elem_convV_plug {𝔅 𝔄} (V: ~~𝔅 → Prop) (Ke: pctx 𝔅 𝔄) (X X': lty 𝔅) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke X)) = [] →
    elem_convV V X X' → elem_convV (λ x, V (pctx_get Ke x)) (pctx_plug Ke X) (pctx_plug Ke X').
  Proof.
    intros HK Hp (Hf & HpX & HpX' & Hc & Hn & Hw & Hv & Hr & Ho & Hxe). split_and!.
    - by apply lty_fold_plug_eq'.
    - done.
    - rewrite lty_pat_plug. rewrite lty_pat_plug in Hp.
      destruct (pat_blk_lfts (pctx_pat Ke (lty_pat X'))) as [|α ?] eqn:E; [done|].
      have Hα : α ∈ pat_blk_lfts (pctx_pat Ke (lty_pat X')) by rewrite E; left.
      destruct (pat_blk_lfts_plug Ke (lty_pat X) (lty_pat X') α Hα) as [H|H];
        [rewrite HpX' in H|rewrite Hp in H]; by apply not_elem_of_nil in H.
    - by apply lty_colok_plug_fields.
    - by apply lty_ncol_plug_fields.
    - intros s H. apply (lty_wfg_plug_change Ke s X X'); [done|exact H|]. apply Hw, lty_wfg_plug, H.
    - intros y Hy. apply lty_vin_plug_change; [done|]. intros Hin. by apply Hv.
    - intros y ζm q Hy. rewrite !lty_rfn_plug. apply rfn_conv_pctx_fields; [done|by apply Hr].
    - iIntros (iv bk m y ζm q tπ d g tid l E Hy HE) "#Wf". rewrite !lty_rfn_plug !lty_pat_plug.
      iApply (obown_plug_fields_updP with "Wf"); [done|]. iIntros (iv' tπ' l') "#Wf' H". by iApply (Ho with "Wf' H").
    - by rewrite !lty_xexcl_plug Hxe.
  Qed.

  Lemma elem_convV_xexcl {𝔄} (V: ~~𝔄 → Prop) (lte lte': lty 𝔄) :
    elem_convV V lte lte' → lty_xexcl (SliceLty lte') = lty_xexcl (SliceLty lte).
  Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & H). by apply lty_xexcl_slice_eq. Qed.

  Lemma elem_convV_vxeq {𝔄} (V: ~~𝔄 → Prop) (lte lte': lty 𝔄) :
    elem_convV V lte lte' → lty_vxeq (SliceLty lte) (SliceLty lte').
  Proof.
    intros Hc. have Hx := elem_convV_xexcl V lte lte' Hc. destruct Hc as (_ & Hp & Hp' & Hc & _).
    by apply lty_vxeq_slice_elem.
  Qed.

  Lemma elem_convV_hole_xok {𝔄 𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) (V: ~~𝔄 → Prop) (lte lte': lty 𝔄) R :
    elem_convV V lte lte' → hole_xok K (SliceLty lte) (SliceLty lte') R.
  Proof. intros (_ & Hp & Hp' & Hc & _). by apply hole_xok_slice_elem. Qed.

  Lemma slice_elem_convV_obown {iv: bool} {o bk 𝔄} (V: ~~𝔄 → Prop) (lte lte': lty 𝔄) m ys ζm q tπ d g
      tid l E :
    elem_convV V lte lte' → Forall V ys → lazyE ⊆ E →
    bk_wf bk -∗
    ltype_obownb bk o false false iv (SliceLty lte) m (lty_pat (SliceLty lte))
      (lty_rfn (SliceLty lte) ys ζm q) tπ d g tid l ={E}=∗
    ltype_obownb bk o false false iv (SliceLty lte') m (lty_pat (SliceLty lte'))
      (lty_rfn (SliceLty lte') ys ζm q) tπ d g tid l.
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & _ & _ & Ho & _) HV HE.
    rewrite !ltype_obown_slice_elem //. iIntros "#Wf". iDestruct 1 as (tπs Ht) "B".
    iAssert ([∗ list] j ↦ x; tπ' ∈ ys; tπs, |={E}=> ltype_obownb bk true false false iv lte' m (lty_pat lte')
        (lty_rfn lte' x ζm []) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j x tπ' Hx _) "H".
      iApply (Ho with "Wf H"); [|done]. by eapply Forall_lookup_1. }
    iMod (big_sepL2_fupd with "B") as "B". iModIntro. iExists tπs. by iSplit.
  Qed.

  Lemma rfn_conv_slice_fmapV {𝔅} (V: ~~𝔅 → Prop) (f f': ~~𝔅 → prfn 𝔅) (xs: list (~~𝔅)) :
    (∀ x, V x → rfn_conv (f x) (f' x)) → Forall V xs →
    rfn_conv (𝔄:=sliceₛ 𝔅) (inr (f <$> xs)) (inr (f' <$> xs)).
  Proof.
    intros H HV. have H' : ∀ j x, xs !! j = Some x → rfn_conv (f x) (f' x).
    { intros j x Hx. apply H. by eapply Forall_lookup_1. }
    split_and!.
    - by rewrite !prfn_pmeta_slice !length_fmap.
    - intros π. cbn [prfn_den]. rewrite -!list_fmap_compose. apply list_fmap_ext=> j x Hx.
      destruct (H' j x Hx) as (_ & Hd & _). apply Hd.
    - intros ζl Hf. cbn [prfn_rsv] in Hf |- *. apply Forall_fmap. apply Forall_fmap in Hf.
      apply Forall_forall=> x Hx. destruct (H x) as (_ & _ & Hr & _); [by eapply Forall_forall|].
      apply Hr. by eapply (Forall_forall _ _) in Hf; [|exact Hx].
    - intros n π. cbn [prfn_bmask]. f_equal. rewrite !imap_fmap. apply imap_ext=> j x Hx.
      destruct (H' j x Hx) as (_ & _ & _ & Hm). by rewrite /= Hm.
  Qed.

  Lemma rfn_conv_slice_elemV {𝔄} (V: ~~𝔄 → Prop) (lte lte': lty 𝔄) xs ζm q :
    elem_convV V lte lte' → Forall V xs →
    rfn_conv (lty_rfn (SliceLty lte) xs ζm q) (lty_rfn (SliceLty lte') xs ζm q).
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & _ & Hc & _) HV. rewrite !lty_rfn_slice_irrel //.
    apply (rfn_conv_slice_fmapV V (λ x, lty_rfn lte x ζm []) (λ x, lty_rfn lte' x ζm [])); [|done].
    intros x Hx. by apply Hc.
  Qed.

  Lemma lty_wfg_slice_elem_convV s {𝔄} (V: ~~𝔄 → Prop) (lte lte': lty 𝔄) :
    elem_convV V lte lte' → lty_wfg s (SliceLty lte) → lty_wfg s (SliceLty lte').
  Proof.
    intros (_ & _ & _ & Hc & _ & Hw & _) (Hp & Hr & Hu & Hs & Hwe & Hco).
    split_and!; [done|done| |done|by apply Hw|by apply Hc].
    rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
  Qed.

  (** In [Uniq] mode at the whole referent of a unique borrow, in [Owned] mode at the mode of
      the hole. *)
  Lemma ghost_vplace_slice_elem_convV {𝔅 𝔄} `{!Sized 𝔅} E L p (V: ~~𝔅 → Prop) (K: pctx (sliceₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_convV V lte lte' → pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty lte)) +[] (pctx_plug K (SliceLty lte')) +[] 2
      (λ post '-[x], λ mask π, Forall V (pctx_get K x.1) ∧ post -[x] mask π).
  Proof.
    intros Hc Hh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & Hp' & _ & Hn & _).
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnh E L p K _ _ +[] +[] -[] (λ _, True) (λ ys _, Forall V ys) True)].
    - intros post [a []] mask π [HV Hpost]. split; [done|]. by intros _.
    - done.
    - by rewrite /= Hf.
    - intros e mm. cbn [lty_num_receipts]. apply Hn.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp'.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by eapply lty_wfg_slice_elem_convV.
    - intros xl ys ζm q _ HV. by eapply rfn_conv_slice_elemV.
    - by iIntros.
    - split.
      + intros κ _. apply (uniq_hole_conv_slice_rfn κ PHole (SliceLty lte) (SliceLty lte') (λ _, True) (λ ys _, Forall V ys));
          [done|done|done|by rewrite /= Hf|rewrite (pat_blk_slice_elem lte' Hp'); apply list_subseteq_nil| |].
        * intros xl ys ζm q _ HV. by eapply rfn_conv_slice_elemV.
        * iIntros (xl _ E' ζm ys q tπ d g tid l HE HV) "H".
          iMod (slice_elem_convV_obown with "[] H") as "H"; [done|done|done|iApply bk_wf_nil|]. by iFrame.
      + intros Hu. split_and!; [done|done|(first [by eapply elem_convV_hole_xok | by eapply elem_convV_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_convV_xexcl])|].
        iIntros (xl _ bk E' ζm ys q tπ d g tid l Hvf HE HV) "#Wf H".
        iMod (slice_elem_convV_obown with "Wf H") as "H"; [done|done|done|]. by iFrame.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_elem_convV_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (V: ~~𝔅 → Prop) (K: pctx (sliceₛ 𝔅) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_convV V lte lte' → pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty lte)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lte')])
      (λ post '-[x], λ mask π, Forall V (pctx_get K x.1) ∧ post -[x] mask π).
  Proof.
    intros Hc Hh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _ & Hv & _).
    apply (type_change_vplace_view _ _ _ _ K _ _ (Forall V)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_elem_convV.
    - intros _. split_and!.
      + exact Alv.
      + by rewrite /= Hf.
      + intros e mm. cbn [lty_num_receipts]. apply Hn.
      + apply lty_wf_to_all=> s. by eapply lty_wfg_slice_elem_convV.
      + intros y Hy HV. cbn [lty_vin] in Hy |- *. apply Forall_forall=> x Hx.
        apply Hv; [by eapply Forall_forall|by eapply Forall_forall].
      + intros post x mask π [HV Hp]. split; [done|]. intros _. exact Hp.
  Qed.


  (** ** The unions of the elements *)

  Lemma lty_colok_union_uofty b {UL 𝔄l} (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    lty_colok b (UnionLty UL tyl (uofty os)) = true.
  Proof.
    cbn [lty_colok]. rewrite /uofty. clear. induction os as [|𝔄 𝔄l o os IH]; [done|].
    cbn [hmap hcmap]. destruct o; exact IH.
  Qed.

  Lemma lty_ncol_union_uofty {UL 𝔄l} (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) e mm :
    lty_ncol (UnionLty UL tyl (uofty os)) e mm = 0.
  Proof.
    cbn [lty_ncol]. rewrite /uofty. clear. induction os as [|𝔄 𝔄l o os IH]; [done|].
    cbn [hmap hsum]. destruct o; simpl; lia.
  Qed.

  Lemma rfn_conv_union_unfold {UL 𝔄l} (tyl: typel 𝔄l) vm (y: ~~(unionₛ UL 𝔄l)) ζm q :
    upat_p y.2 = vm →
    rfn_conv (inl (PlaceIn y)) (lty_rfn (UnionLty UL tyl (uleaves tyl vm)) y ζm q).
  Proof.
    intros Hvm. have Hl : length vm = length 𝔄l by rewrite -Hvm upat_p_length.
    rewrite /uleaves lty_rfn_union_uofty; [|by rewrite hcmap_usel]. destruct y as [rc ys]. split_and!.
    - by rewrite !(prfn_pmeta_syn_sized (𝔄:=unionₛ UL 𝔄l) _ (rc, ys)).
    - intros π. by rewrite prfn_den_union_uin prfn_den_in.
    - intros ζl _. apply prfn_rsv_uin.
    - intros n π. by rewrite prfn_bmask_uin prfn_bmask_inl.
  Qed.

  Lemma elem_convV_union_unfold {UL 𝔄l} `{!TCForall Sized 𝔄l} (tyl: typel 𝔄l) vm :
    uapart UL 𝔄l vm →
    elem_convV (λ y: ~~(unionₛ UL 𝔄l), upat_p y.2 = vm) (OfTy (union_ty UL tyl)) (UnionLty UL tyl (uleaves tyl vm)).
  Proof.
    intros Hap. split_and!.
    - apply lty_fold_union_leaves.
    - done.
    - apply pat_blk_union_uofty.
    - intros _. apply lty_colok_union_uofty.
    - intros e mm. rewrite /uleaves lty_ncol_union_uofty. lia.
    - intros s Hw. apply (lty_wfg_unfold_union _ (union_ty UL tyl)); [by apply TCForall_Forall|apply uofty_ileaf|done].
    - intros y Hvm _. apply lty_vin_union_leaves. intros j Hj. apply upat_p_lookup_true. by rewrite Hvm.
    - intros y ζm q Hvm. by apply rfn_conv_union_unfold.
    - iIntros (iv bk m y ζm q tπ d g tid l E Hvm HE) "#Wf H".
      have Hl : length vm = length 𝔄l by rewrite -Hvm upat_p_length.
      iMod (union_uofty_unfold_b E bk true false iv m tyl (usel tyl vm) y ζm q with "Wf [H]") as "H";
        [etrans; [apply bkN_lazyE|done]|by rewrite hcmap_usel|by rewrite hcmap_usel| |by iFrame].
      rewrite uftys_usel. iEval (cbn [ltype_obownb lty_rfn lty_pat]) in "H". iExact "H".
    - rewrite ?lty_xexcl_union_uofty; xexcl_solve.
  Qed.

  (** ** The rule *)

  Lemma type_vplace_slice_union_unfold_at_instr {UL 𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I p
      (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (vm: list bool) :
    uapart UL 𝔄l vm → pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL tyl)))) = [] →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (union_ty UL tyl))))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UnionLty UL tyl (uleaves tyl vm))))])
      (λ post '-[x], λ mask π, Forall (λ y, upat_p (pctx_get Ke y).2 = vm) (pctx_get K x.1) ∧ post -[x] mask π).
  Proof.
    intros Hap HK Hp Hh Alv.
    apply (type_vplace_slice_elem_convV_instr _ _ _ _ (λ y, upat_p (pctx_get Ke y).2 = vm) K); [|done..].
    apply (elem_convV_plug (λ y: ~~(unionₛ UL 𝔄l), upat_p y.2 = vm)); [done|done|by apply elem_convV_union_unfold].
  Qed.


  (** ** The fold

      The unions of leaves at [Ke] of every element folded back: each element's node becomes the
      leaf of its folded type at a new byte tree (the tree of a node need not be a leaf), with
      the same bytes and no marks; the value does not change. The valid fields of each element
      are those of the node (its counting storage is retired), which gives the refinement of the
      leaves. *)

  Lemma struct_tree_same_at offs tπsb (tπk tπk': proph btree) tπsa bs π :
    bt_bytes (tπk' π) = bt_bytes (tπk π) → bt_marks (tπk' π) = bt_marks (tπk π) →
    bt_bytes (struct_tree offs (tπsb ++ tπk' :: tπsa) bs π) = bt_bytes (struct_tree offs (tπsb ++ tπk :: tπsa) bs π) ∧
    bt_marks (struct_tree offs (tπsb ++ tπk' :: tπsa) bs π) = bt_marks (struct_tree offs (tπsb ++ tπk :: tπsa) bs π).
  Proof. intros Hb Hm. rewrite /struct_tree /bt_fill. cbn [bt_bytes bt_marks]. rewrite !fmap_app !fmap_cons Hb Hm. done. Qed.

  (** [obown_plug_fields_updP] at a new tree of the same bytes and marks, with a pure fact [R]
      of the conversion. *)
  Lemma obown_plug_fields_updT {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      tπ d g tid l E (P: iProp Σ) `{!Persistent P} (R: Prop) :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, P -∗ ltype_obownb bk true false false iv X m p r tπ d g tid l ={E}=∗
      ∃ tπ', ⌜R ∧ ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π) ∧ bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
      ltype_obownb bk true false false iv X' m p' r' tπ' d g tid l) →
    P -∗ ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l ={E}=∗
    ∃ tπ', ⌜R ∧ ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π) ∧ bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
    ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p') (pctx_rfn Ke x ζm q r')
      tπ' d g tid l.
  Proof.
    intros HK HX. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', HX, x, q, tπ, l, HK |- *; simpl in HK; try done; try by apply HX.
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "#P (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & Pd)".
    iMod (IH with "P K") as (tπk' [HR Hs]) "K"; [done|done|].
    iModIntro. iExists _. iSplitR; last first.
    { rewrite (ltype_obown_gstruct_field bk). iExists tπsb, tπk', tπsa, bs.
      iSplit; [iPureIntro; intros π; reflexivity|]. by iFrame. }
    iPureIntro. split; [done|]. intros π. rewrite Ht. destruct (Hs π) as [Hb Hm].
    by apply struct_tree_same_at.
  Qed.

  (** The fold of the union of an element. *)
  Lemma elem_union_fold {iv: bool} bk m {UL 𝔄l 𝔅} (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) y ζm q tπ d g tid l E :
    pctx_fields Ke → lazyE ⊆ E →
    bk_wf bk -∗
    ltype_obownb bk true false false iv (pctx_plug Ke (UnionLty UL tyl (uofty os))) m
      (lty_pat (pctx_plug Ke (UnionLty UL tyl (uofty os))))
      (lty_rfn (pctx_plug Ke (UnionLty UL tyl (uofty os))) y ζm q) tπ d g tid l ={E}=∗
    ∃ tπ', ⌜upat_p (pctx_get Ke y).2 = hcmap (λ _ o, bool_decide (is_Some o)) os ∧
      ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π) ∧ bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
    ltype_obownb bk true false false iv (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))) m
      (lty_pat (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))))
      (lty_rfn (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))) y ζm q) tπ' d g tid l.
  Proof.
    iIntros (HK HE) "#Wf H". rewrite !lty_rfn_plug !lty_pat_plug.
    iApply (obown_plug_fields_updT with "Wf H"); [done|].
    iIntros (iv' tπk l') "#Wf' N".
    iMod (union_uofty_fold_b with "Wf' N") as (fbs (Hp & _ & Ht)) "L"; [etrans; [apply bkN_lazyE|done]|].
    iModIntro. iExists (λ _, bt_leaf fbs). iSplit.
    { iPureIntro. split; [done|]. intros π. destruct (Ht π) as [Hb Hm].
      rewrite bt_marks_leaf Hm Hb. done. }
    cbn [ltype_obownb lty_rfn lty_pat]. iExact "L".
  Qed.

  Lemma slice_union_fold_obown {iv: bool} {o bk UL 𝔄l 𝔅} (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) m ys ζm q tπ d g tid l E :
    let X := pctx_plug Ke (UnionLty UL tyl (uofty os)) in
    let X' := pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))) in
    pctx_fields Ke → pat_blk_lfts (lty_pat X') = [] → lazyE ⊆ E →
    bk_wf bk -∗
    ltype_obownb bk o false false iv (SliceLty X) m (lty_pat (SliceLty X))
      (lty_rfn (SliceLty X) ys ζm q) tπ d g tid l ={E}=∗
    ∃ tπ', ⌜Forall (λ y, upat_p (pctx_get Ke y).2 = hcmap (λ _ o, bool_decide (is_Some o)) os) ys ∧
      ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π) ∧ bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
    ltype_obownb bk o false false iv (SliceLty X') m (lty_pat (SliceLty X'))
      (lty_rfn (SliceLty X') ys ζm q) tπ' d g tid l.
  Proof.
    intros X X' HK Hp' HE. iIntros "#Wf H".
    have Hp : pat_blk_lfts (lty_pat X) = [].
    { apply (pat_blk_plug_nil Ke (OfTy (union_ty UL (uftys tyl os)))); [apply pat_blk_union_uofty|done]. }
    rewrite !ltype_obown_slice_elem //. iDestruct "H" as (tπs Ht) "B".
    iDestruct (big_sepL2_length with "B") as %Hl.
    set Φ := (λ j y tπk', ⌜upat_p (pctx_get Ke y).2 = hcmap (λ _ o, bool_decide (is_Some o)) os ∧
        ∀ π, bt_bytes (tπk' π) = bt_bytes ((tπs !!! j) π) ∧ bt_marks (tπk' π) = bt_marks ((tπs !!! j) π)⌝ ∗
      ltype_obownb bk true false false iv X' m (lty_pat X') (lty_rfn X' y ζm []) tπk' d g tid
        (l +ₗ (j * syn_bsize 𝔅)%nat))%I.
    iAssert ([∗ list] j ↦ y; tπk ∈ ys; tπs, |={E}=> ∃ tπk', Φ j y tπk')%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπk _ Htk) "H".
      rewrite /Φ (list_lookup_total_correct _ _ _ Htk). by iApply (elem_union_fold with "Wf H"). }
    iMod (big_sepL2_fupd with "B") as "B".
    iDestruct (big_sepL2_exist_new Φ with "B") as (tπs') "B".
    iDestruct (big_sepL2_length with "B") as %Hl'.
    iAssert (⌜∀ j y tπk', ys !! j = Some y → tπs' !! j = Some tπk' →
      upat_p (pctx_get Ke y).2 = hcmap (λ _ o, bool_decide (is_Some o)) os ∧
      ∀ π, bt_bytes (tπk' π) = bt_bytes ((tπs !!! j) π) ∧ bt_marks (tπk' π) = bt_marks ((tπs !!! j) π)⌝)%I
      as %Hf.
    { iIntros (j y tπk' Hy Htk'). iDestruct (big_sepL2_lookup with "B") as "[$ _]"; done. }
    iModIntro. iExists (elems_tree tπs'). iSplit.
    - iPureIntro. split.
      + apply Forall_lookup=> j y Hy. destruct (lookup_lt_is_Some_2 tπs' j) as [tπk' Htk'].
        { rewrite -Hl'. by eapply lookup_lt_Some. }
        by destruct (Hf j y tπk' Hy Htk').
      + intros π. rewrite Ht. apply elems_tree_same; [lia|]. intros j tπk tπk' Htk Htk'.
        destruct (lookup_lt_is_Some_2 ys j) as [y Hy]; [rewrite Hl; by eapply lookup_lt_Some|].
        rewrite -(list_lookup_total_correct _ _ _ Htk). by destruct (Hf j y tπk' Hy Htk').
    - rewrite ltype_obown_slice_elem //. iExists tπs'. iSplit; [done|].
      iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπk' _ _) "[_ $]".
  Qed.

  Lemma rfn_conv_union_fold {UL 𝔄l} (tyl: typel 𝔄l) os (y: ~~(unionₛ UL 𝔄l)) ζm q :
    upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) os →
    rfn_conv (lty_rfn (UnionLty UL tyl (uofty os)) y ζm q) (inl (PlaceIn y)).
  Proof.
    intros Hp. rewrite lty_rfn_union_uofty //. destruct y as [rc ys]. split_and!.
    - by rewrite !(prfn_pmeta_syn_sized (𝔄:=unionₛ UL 𝔄l) _ (rc, ys)).
    - intros π. by rewrite prfn_den_union_uin prfn_den_in.
    - intros ζl _. apply prfn_rsv_in.
    - intros n π. by rewrite prfn_bmask_uin prfn_bmask_inl.
  Qed.

  Lemma rfn_conv_slice_union_fold {UL 𝔄l 𝔅} (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) ys ζm q :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))))) = [] →
    Forall (λ y, upat_p (pctx_get Ke y).2 = hcmap (λ _ o, bool_decide (is_Some o)) os) ys →
    rfn_conv (lty_rfn (SliceLty (pctx_plug Ke (UnionLty UL tyl (uofty os)))) ys ζm q)
      (lty_rfn (SliceLty (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))))) ys ζm q).
  Proof.
    intros HK Hp' HV.
    have Hp : pat_blk_lfts (lty_pat (pctx_plug Ke (UnionLty UL tyl (uofty os)))) = [].
    { apply (pat_blk_plug_nil Ke (OfTy (union_ty UL (uftys tyl os)))); [apply pat_blk_union_uofty|done]. }
    rewrite !lty_rfn_slice_irrel //.
    apply (rfn_conv_slice_fmapV (λ y, upat_p (pctx_get Ke y).2 = hcmap (λ _ o, bool_decide (is_Some o)) os)
      (λ x, lty_rfn (pctx_plug Ke (UnionLty UL tyl (uofty os))) x ζm [])
      (λ x, lty_rfn (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))) x ζm [])); [|exact HV].
    intros y Hy. rewrite !lty_rfn_plug. apply rfn_conv_pctx_fields; [done|]. by apply rfn_conv_union_fold.
  Qed.

  (** The fold as a conversion of the hole: at the whole referent of a unique borrow, the node
      in the compound body of the borrow; in [Owned] mode at the mode of the hole. *)
  Lemma vplace_conv_slice_union_fold {UL 𝔄l 𝔅 𝔄} (K: pctx (sliceₛ 𝔅) 𝔄) κx
      (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    let lt := pctx_plug Ke (UnionLty UL tyl (uofty os)) in
    let lt' := pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))) in
    pctx_fields Ke → pat_blk_lfts (lty_pat lt') = [] →
    lty_hok K (SliceLty lt') →
    vplace_conv K κx (SliceLty lt) (SliceLty lt') (=).
  Proof.
    intros lt lt' HK Hp' Hhok.
    have Hp : pat_blk_lfts (lty_pat lt) = [].
    { apply (pat_blk_plug_nil Ke (OfTy (union_ty UL (uftys tyl os)))); [apply pat_blk_union_uofty|done]. }
    set X := SliceLty lt. set X' := SliceLty lt'.
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X'. cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by rewrite lty_fold_union_uofty. }
    split; [apply hole_xok_slice_elem; [done|done|]; intros Hc; apply (lty_colok_plug_fields Ke false (UnionLty UL tyl (uofty os)) (OfTy (union_ty UL (uftys tyl os))) HK);
      [by intros|exact Hc]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E _ ? HE ? Hdh Hvf Hvl)
      "#LFT #PROPH #UNIQ #TIME #Wf #Gk G #⧖D £ ⧗ H".
    set ys := pctx_get K x. set q := pctx_vpath K.
    have HE' : lazyE ⊆ E by set_solver.
    destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { (* [Owned] mode at the mode of the hole. *)
      rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok].
      have Hn : lty_fatb X = false by done. have Hn' : lty_fatb X' = false by done.
      destruct (pctx_vfat K); rewrite ?(ltype_bown_nonleaf false X Hn) ?(ltype_bown_nonleaf false X' Hn');
      (iMod (slice_union_fold_obown with "Wf H") as (tπh' [HV Hs]) "H"; [done|done|done|];
       destruct (rfn_conv_slice_union_fold Ke tyl os ys ζm q HK Hp' HV) as (_ & Hden & Hrsv & Hmk);
       iModIntro; iExists ys, [], 1%Qp, tπh'; iSplit; [done|];
       iSplitR; [iApply prfn_sem_den; intros π; by rewrite Hden|];
       iSplit; [iPureIntro; intros ζl; rewrite app_nil_r; apply Hrsv|];
       iSplit; [iPureIntro; split; [apply hole_keep_cond|apply hole_keep_ucond];
         (apply hole_keep_bytes; [intros π; apply Hs|intros n π; apply Hmk|apply hole_rpin_same_marks; intros π; apply Hs])|];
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
    iMod (slice_union_fold_obown with "[] N") as (tπ0' [HV _]) "N"; [done|done|done|iApply bk_wf_nil|].
    destruct (rfn_conv_slice_union_fold Ke tyl os ys ζm q HK Hp' HV) as (Hpm & Hden & Hrsv & _).
    have Hsm : ∀ π, sem_pmeta (prfn_den (lty_rfn X' ys ζm q) π) = sem_pmeta (prfn_den (lty_rfn X ys ζm q) π).
    { intros π. by rewrite Hden. }
    iDestruct (prfn_mobs_change with "[] Mo") as "#Mo'"; [done|iApply proph_obs_true=> π; apply Hsm|].
    have Huok := lty_hok_uend K κ _ Hu Hhok.
    iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
    { iNext. rewrite /pat_ok /X' (pat_blk_slice_elem _ Hp'). done. }
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X' ys ζm q) dh gh []
      1%Qp emp%I with "[%] [%] [] [] [N]") as "(C' & H1 & _)".
    { intros ζl Hζ. rewrite app_nil_r. by apply Hrsv. }
    { exact Hpm. }
    { iApply proph_obs_true=> π. apply Hsm. }
    { done. }
    { iIntros "_ !>". iExists tπ0'. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iSplitL; [|done]. iNext. iEval (rewrite -Hf).
      iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite Hpm|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iExists ys, [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iApply proph_obs_true=> π; apply Hsm|].
    iSplit; [iPureIntro; intros ζl Hζ; rewrite app_nil_r; by apply Hrsv|]. iSplit; [done|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G".
    rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'". iFrame "C'".
    iSplit; [iPureIntro; by apply lty_feq_ufeq, (lty_uok_feq _ URoot)|]. iApply utok_slice_nil.
  Qed.

  Lemma lty_wfg_slice_union_fold {UL 𝔄l 𝔅} s (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    pctx_fields Ke →
    lty_wfg s (SliceLty (pctx_plug Ke (UnionLty UL tyl (uofty os)))) →
    lty_wfg s (SliceLty (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))))).
  Proof.
    intros HK (Hp & Hr & Hu & Hs & Hwe & Hco).
    split_and!; [done|done| |done| |].
    - rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
    - apply (lty_wfg_plug_change Ke _ (UnionLty UL tyl (uofty os))); [|exact Hwe|].
      + by rewrite lty_fold_union_uofty.
      + apply (lty_wfg_fold_ofty _ (UnionLty UL tyl (uofty os))); [by intros []|done|].
        apply (lty_wfg_plug Ke _ _ Hwe).
    - by apply (lty_colok_plug_fields Ke false (UnionLty UL tyl (uofty os))).
  Qed.

  Lemma ghost_vplace_slice_union_fold {UL 𝔄l 𝔅 𝔄} E L p (K: pctx (sliceₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))))) = [] →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty (pctx_plug Ke (UnionLty UL tyl (uofty os))))) +[]
      (pctx_plug K (SliceLty (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Hh Alv.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_pre_gen E L p K static
      (SliceLty (pctx_plug Ke (UnionLty UL tyl (uofty os)))) (SliceLty (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))))
      (λ _, True) (=))].
    - intros post [[x₀ ζm] []] mask π Hπ. split; [done|].
      intros [x₀' ζm'] Hζ Hin (ys' & <- & Hx). simpl in *. subst. by rewrite pctx_set_get.
    - by apply lctx_lft_alive_static_r.
    - cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by rewrite lty_fold_union_uofty.
    - done.
    - intros e mm. cbn [lty_num_receipts]. apply lty_ncol_plug_fields; [done|]. intros e' mm'.
      rewrite lty_ncol_union_uofty. simpl. lia.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp.
    - done.
    - apply lty_wf_to_all=> s. by apply lty_wfg_slice_union_fold.
    - by intros y y' ->.
    - intros Hwf. apply vplace_conv_slice_union_fold; [done|done|]. by apply lty_hok_hole_of_wf.
  Qed.

  Lemma type_vplace_slice_union_fold_at_instr {UL 𝔄l 𝔅 𝔄} E L I p (Ke: pctx (unionₛ UL 𝔄l) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))))) = [] →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UnionLty UL tyl (uofty os))))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))))])
      (λ post '-[x], post -[x]).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_union_fold. Qed.
End slice_union_col.
