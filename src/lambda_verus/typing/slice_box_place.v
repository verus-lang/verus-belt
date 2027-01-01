(** * Boxes inside the elements of uniform slice places

The boxes at a position [Ke] of every element of a uniform slice place (reached by struct fields,
[pctx_fields Ke]) are unfolded at once, [SliceLty (pctx_plug Ke (OfTy (own_ty n ty)))] to
[SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty)))], and folded back, with the value unchanged:
the column form of [ghost_unfold_vplace_own_any] and [ghost_fold_vplace_own_any]. The unfold of a
box strips the later in front of the points-to of its pointee, so it is stated where the elements
are at [Owned 0] (the whole referent of a unique borrow) or at [Owned 1] (the pointee of a box:
of the root box of an owned place, [pctx_mode K 1 = 1], or of the referent of a unique borrow,
[pctx_hmode K 0 = 1]); the fold holds at any hole. After the unfold, a position below the boxes is a column position ([pctx_cpos]), which the
absorb ([type_vplace_slice_absorb_instr]) blocks. See [design_docs/slice-unfold-d8-design.md],
§3. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_share_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  place_own place_view.
Set Default Proof Using "Type".

Section slice_box_place.
  Context `{!typeG Σ}.

  (** ** Boxes of an element *)

  (** At [Owned 0] (the elements of the referent of a unique borrow, backend [[]]). *)
  Lemma ofty_box_unfold0 {iv: bool} {𝔄} n (ty: type 𝔄) (x: ~~(boxₛ 𝔄)) tπ d g tid l :
    syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
    ltype_obownb [] true false false iv (OfTy (own_ty n ty)) 0 (lty_pat (OfTy (own_ty n ty)))
      (inl (PlaceIn x)) tπ d g tid l ⊢
    ltype_obownb [] true false false iv (OwnPtrLty n (OfTy ty)) 0 (lty_pat (OwnPtrLty n (OfTy ty)))
      (inr (x.1.1, x.1.2, inl (PlaceIn x.2))) tπ d g tid l.
  Proof.
    intros Hk. destruct x as [[l' bs] y].
    rewrite -(ltype_obownb_unfat [] false true (OwnPtrLty n (OfTy ty))) //.
    iIntros "H". iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb /bkfrz) in "H".
    iDestruct "H" as (bπ Ht x' fbs Hx Hb) "[B G]". simpl in Hx. subst x'.
    have -> : tπ = λ _, bt_leaf fbs. { fun_ext=> π. by rewrite Ht Hb. }
    iApply (ownptr_ofty_unfold_bown with "[$G $B]"). done.
  Qed.

  (** At [Owned 1] (the elements of the pointee of a box), at any backend. *)
  Lemma ofty_box_unfold1 {iv: bool} {𝔄} bk n (ty: type 𝔄) (x: ~~(boxₛ 𝔄)) tπ d g tid l E :
    syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
    ltype_obownb bk true false false iv (OfTy (own_ty n ty)) 1 (lty_pat (OfTy (own_ty n ty)))
      (inl (PlaceIn x)) tπ d g tid l ={E}=∗
    ltype_obownb bk true false false iv (OwnPtrLty n (OfTy ty)) 1 (lty_pat (OwnPtrLty n (OfTy ty)))
      (inr (x.1.1, x.1.2, inl (PlaceIn x.2))) tπ d g tid l.
  Proof.
    intros Hk. destruct x as [[l' bs] y]. iIntros "H".
    iApply (ownptr_ofty_unfold_bown1 (iv:=iv) bk n ty l' bs y tπ d g tid l E with "H"). done.
  Qed.

  Lemma ofty_box_fold {iv: bool} {𝔄} bk m n (ty: type 𝔄) (x: ~~(boxₛ 𝔄)) tπ d g tid l :
    ltype_obownb bk true false false iv (OwnPtrLty n (OfTy ty)) m (lty_pat (OwnPtrLty n (OfTy ty)))
      (inr (x.1.1, x.1.2, inl (PlaceIn x.2))) tπ d g tid l ⊢
    ltype_obownb bk true false false iv (OfTy (own_ty n ty)) m (lty_pat (OfTy (own_ty n ty)))
      (inl (PlaceIn x)) tπ d g tid l.
  Proof.
    destruct x as [[l' bs] y]. iIntros "H".
    iDestruct (ownptr_ofty_fold_bown_m (iv:=iv) (bk:=bk) m n ty l' bs y tπ d g tid l with "H") as (fbs Hb) "H". iExact "H".
  Qed.


  (** ** Element conversions by a ghost update

      [elem_convU P lte lte']: as [elem_conv], with the element conversion an update, at the modes
      [m] and backends [bk] with [P m bk]. *)
  Definition elem_convU (P: nat → bkend → Prop) {𝔄} (lte lte': lty 𝔄) : Prop :=
    lty_fold lte' = lty_fold lte ∧
    pat_blk_lfts (lty_pat lte) = [] ∧ pat_blk_lfts (lty_pat lte') = [] ∧
    (lty_colok false lte = true → lty_colok false lte' = true) ∧
    (∀ e mm, lty_ncol lte' e mm ≤ lty_ncol lte e mm) ∧
    (∀ s, lty_wfg s lte → lty_wfg s lte') ∧
    (∀ x, lty_vin lte x → lty_vin lte' x) ∧
    (∀ x ζm q, rfn_conv (lty_rfn lte x ζm q) (lty_rfn lte' x ζm q)) ∧
    (∀ (iv: bool) bk m x ζm q tπ d g tid l E, P m bk →
      ltype_obownb bk true false false iv lte m (lty_pat lte) (lty_rfn lte x ζm q) tπ d g tid l ={E}=∗
      ltype_obownb bk true false false iv lte' m (lty_pat lte') (lty_rfn lte' x ζm q) tπ d g tid l) ∧
    lty_xexcl lte' = lty_xexcl lte.

  (** The modes at which a box is unfolded: [Owned 0] at the backend [[]], [Owned 1]. *)
  Definition box_umode (m: nat) (bk: bkend) : Prop := (m = 0 ∧ bk = []) ∨ m = 1.

  Lemma rfn_conv_box_unfold {𝔄} (x: ~~(boxₛ 𝔄)) :
    rfn_conv (𝔄:=boxₛ 𝔄) (inl (PlaceIn x)) (inr (x.1.1, x.1.2, inl (PlaceIn x.2))).
  Proof.
    destruct x as [[l' bs] y]. split_and!; try done.
    - intros π. simpl. rewrite prfn_breg_in !prfn_den_in. done.
    - intros ζl _. simpl. apply prfn_rsv_in.
  Qed.

  Lemma elem_convU_box_unfold {𝔄} n (ty: type 𝔄) :
    syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
    elem_convU box_umode (OfTy (own_ty n ty)) (OwnPtrLty n (OfTy ty)).
  Proof.
    intros Hk. split_and!.
    - done.
    - done.
    - done.
    - done.
    - intros e mm. simpl. lia.
    - intros s. by apply lty_wfg_unfold_own.
    - done.
    - intros x ζm q. by apply rfn_conv_box_unfold.
    - iIntros (iv bk m x ζm q tπ d g tid l E [[-> ->]| ->]) "H".
      + iModIntro. by iApply ofty_box_unfold0.
      + by iApply ofty_box_unfold1.
    - xexcl_solve.
  Qed.


  (** ** The slice place of converted elements *)

  Lemma elem_conv_convU P {𝔄} (lte lte': lty 𝔄) : elem_conv lte lte' → elem_convU P lte lte'.
  Proof.
    intros (Hf & Hp & Hp' & Hc & Hn & Hw & Hv & Hr & Ho & Hxe). split_and!; try done.
    iIntros (iv bk m x ζm q tπ d g tid l E _) "H !>". by iApply Ho.
  Qed.

  Lemma obown_plug_fields_upd {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      tπ d g tid l E :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, ltype_obownb bk true false false iv X m p r tπ d g tid l ={E}=∗
      ltype_obownb bk true false false iv X' m p' r' tπ d g tid l) →
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l ={E}=∗
    ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p') (pctx_rfn Ke x ζm q r')
      tπ d g tid l.
  Proof.
    intros HK HX. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', HX, x, q, tπ, l, HK |- *; simpl in HK; try done; try by apply HX.
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "(%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & P)".
    iMod (IH with "K") as "K"; [done|done|].
    iModIntro. iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|]. by iFrame.
  Qed.

  Lemma elem_convU_plug P {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X X': lty 𝔅) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke X)) = [] →
    elem_convU P X X' → elem_convU P (pctx_plug Ke X) (pctx_plug Ke X').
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
    - intros y. apply lty_vin_plug_change; [done|apply Hv].
    - intros y ζm q. rewrite !lty_rfn_plug. by apply rfn_conv_pctx_fields.
    - iIntros (iv bk m y ζm q tπ d g tid l E HP). rewrite !lty_rfn_plug !lty_pat_plug.
      iApply obown_plug_fields_upd; [done|]. iIntros (iv' tπ' l'). by iApply Ho.
    - by rewrite !lty_xexcl_plug Hxe.
  Qed.

  Lemma elem_convU_xexcl P {𝔄} (lte lte': lty 𝔄) :
    elem_convU P lte lte' → lty_xexcl (SliceLty lte') = lty_xexcl (SliceLty lte).
  Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & H). by apply lty_xexcl_slice_eq. Qed.

  Lemma elem_convU_vxeq P {𝔄} (lte lte': lty 𝔄) :
    elem_convU P lte lte' → lty_vxeq (SliceLty lte) (SliceLty lte').
  Proof.
    intros Hc. have Hx := elem_convU_xexcl P lte lte' Hc. destruct Hc as (_ & Hp & Hp' & Hc & _).
    by apply lty_vxeq_slice_elem.
  Qed.

  Lemma elem_convU_hole_xok P {𝔄 𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) (lte lte': lty 𝔄) R :
    elem_convU P lte lte' → hole_xok K (SliceLty lte) (SliceLty lte') R.
  Proof. intros (_ & Hp & Hp' & Hc & _). by apply hole_xok_slice_elem. Qed.

  Lemma slice_elem_convU_obown {iv: bool} {o bk 𝔄} P (lte lte': lty 𝔄) m ys ζm q tπ d g tid l E :
    elem_convU P lte lte' → P m bk →
    ltype_obownb bk o false false iv (SliceLty lte) m (lty_pat (SliceLty lte))
      (lty_rfn (SliceLty lte) ys ζm q) tπ d g tid l ={E}=∗
    ltype_obownb bk o false false iv (SliceLty lte') m (lty_pat (SliceLty lte'))
      (lty_rfn (SliceLty lte') ys ζm q) tπ d g tid l.
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & _ & _ & Ho & _) HP.
    rewrite !ltype_obown_slice_elem //. iDestruct 1 as (tπs Ht) "B".
    iAssert ([∗ list] j ↦ x; tπ' ∈ ys; tπs, |={E}=> ltype_obownb bk true false false iv lte' m (lty_pat lte')
        (lty_rfn lte' x ζm []) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[B]" as "B".
    { iApply (big_sepL2_mono with "B"). iIntros (j x tπ' _ _) "H". by iApply Ho. }
    iMod (big_sepL2_fupd with "B") as "B". iModIntro. iExists tπs. by iSplit.
  Qed.

  Lemma rfn_conv_slice_elemU P {𝔄} (lte lte': lty 𝔄) xs ζm q :
    elem_convU P lte lte' → rfn_conv (lty_rfn (SliceLty lte) xs ζm q) (lty_rfn (SliceLty lte') xs ζm q).
  Proof.
    intros (_ & Hp & Hp' & _ & _ & _ & _ & Hc & _). rewrite !lty_rfn_slice_irrel //.
    apply (rfn_conv_slice_fmap (λ x, lty_rfn lte x ζm []) (λ x, lty_rfn lte' x ζm [])). intros x. apply Hc.
  Qed.

  Lemma lty_wfg_slice_elem_convU P s {𝔄} (lte lte': lty 𝔄) :
    elem_convU P lte lte' → lty_wfg s (SliceLty lte) → lty_wfg s (SliceLty lte').
  Proof.
    intros (_ & _ & _ & Hc & _ & Hw & _) (Hp & Hr & Hu & Hs & Hwe & Hco).
    split_and!; [done|done| |done|by apply Hw|by apply Hc].
    rewrite /lty_wknode /lty_uknode in Hu |- *. by destruct (wp_uk s).
  Qed.

  Lemma slice_elem_convU_bconv P v m {𝔄} (lte lte': lty 𝔄) :
    elem_convU P lte lte' → (∀ bk, P m bk) → hole_bconv v m (SliceLty lte) (SliceLty lte') (=).
  Proof.
    intros Hc HP. apply hole_bconv_nonleaf; [done|done|].
    iIntros (bk iv ys ζm q tπ d g tid l _) "_ H".
    iMod (slice_elem_convU_obown with "H") as "H"; [done|apply HP|].
    iModIntro. iExists ys, tπ. iSplit; [done|]. iSplit; [|done].
    iPureIntro. apply hole_keep_bytes; [done| |apply hole_rpin_same].
    intros n π. destruct (rfn_conv_slice_elemU P lte lte' ys ζm q Hc) as (_ & _ & _ & Hm). apply Hm.
  Qed.

  (** In [Owned] mode at the pointee of a root box. *)
  Lemma tctx_oplace_slice_elem_convU {𝔅 𝔄} E L p n P (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K}
      (lte lte': lty 𝔅) :
    elem_convU P lte lte' → (∀ bk, P (pctx_mode K 1) bk) → pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SliceLty lte)] +[p ◁ₗown{n} pctx_plug K (SliceLty lte')]
      (λ post '-[x], post -[x]).
  Proof.
    intros Hc HP Hh. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _).
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [by intros|apply lty_wf_to_all=> s; by eapply lty_wfg_slice_elem_convU|by rewrite /= Hf|done|
       intros e mm; cbn [lty_num_receipts]; apply Hn|(first [by eapply elem_convU_hole_xok | by eapply elem_convU_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_convU_xexcl])|].
    by eapply slice_elem_convU_bconv.
  Qed.

  (** As [vhole_conv], with the [Owned] case at the mode of the hole only ([pctx_hmode K 0], the
      mode at which [vplace_conv_gen] opens it), where the backend is [[]] at a fat position
      ([pctx_vfat K]), the mask contains [lazyE] and the backend is well-formed ([bk_wf]). *)
  Definition vhole_convh {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (Q: plist (~~) ℭl → Prop)
      (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    (∀ κ, pctx_uend K = Some κ → uniq_hole_conv κ lt lt' Q P R) ∧
    (pctx_uend K = None → lty_fatb lt = false ∧ lty_fatb lt' = false ∧ lty_vxeq lt lt' ∧
      ∀ xl, Q xl → ∀ bk E ζm y q tπ d g tid l, (pctx_vfat K → bk = []) → lazyE ⊆ E → P y xl →
      bk_wf bk -∗
      ltype_obownb bk false false false (pctx_hinv K false) lt (pctx_hmode K 0) (lty_pat lt)
        (lty_rfn lt y ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false (pctx_hinv K false) lt' (pctx_hmode K 0) (lty_pat lt')
        (lty_rfn lt' y ζm q) tπ d g tid l).

  Lemma vplace_conv_gen_hole_rfnh {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    (∀ xl y ζm q, Q xl → P y xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    vhole_convh K lt lt' Q P R → vplace_conv_gen K lt lt' Q P R.
  Proof.
    intros Hr [Hcu Hco]. destruct (pctx_uend K) as [κ|] eqn:Hu.
    { apply (vplace_conv_gen_hole_rfn K lt lt' Q P R Hr). split; [intros κ' Hκ'; apply Hcu; congruence|]. intros Hn. by rewrite Hu in Hn. }
    destruct (Hco eq_refl) as (Hn & Hn' & Hx & Hc).
    change (vplace_conv_genmF K lt lt' (λ y ζm, ζm) Q (λ y ζm xl, P y xl) R). split; [exact (hole_xok_of_vxeq K lt lt' (λ y y', y' = y) (λ _ _ H, H) Hx)|].
    iIntros (_ xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE Hdl [Hdh Hgh] Hvf ?)
      "_ _ _ #TIME #Wf _ G #⧖ _ ⧗ H".
    have HE' : lazyE ⊆ E by set_solver.
    destruct (Hr xl _ ζm (pctx_vpath K) HQ HP) as (_ & Hden & Hrsv & Hmk).
    have Hk : hole_keep (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
      (lty_rfn lt' (pctx_get K x) ζm (pctx_vpath K)) tπh tπh.
    { apply hole_keep_bytes; [done| |apply hole_rpin_same]. intros n π. apply Hmk. }
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok].
    destruct (pctx_vfat K); rewrite ?(ltype_bown_nonleaf false lt Hn) ?(ltype_bown_nonleaf false lt' Hn');
    (iMod (Hc xl HQ bkh E ζm (pctx_get K x) (pctx_vpath K) tπh dh gh tid lh Hvf HE' HP with "Wf H") as "[$ H]";
     iModIntro; iExists [], 1%Qp, tπh;
     iSplitR; [iApply prfn_sem_den; intros π; by rewrite Hden|];
     iSplit; [iPureIntro; intros ζl; rewrite app_nil_r; apply Hrsv|];
     iSplit; [iPureIntro; split; [by apply hole_keep_cond|by apply hole_keep_ucond]|];
     iSplitR; [done|]; iIntros "_ !>"; by iFrame).
  Qed.
  Lemma vplace_ghost_change_hole_rfnh {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' → pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ xl y ζm q, Q xl → P y xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vhole_convh K lt lt' Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' 2
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hnrc Hp Hh Hto Hr HQ Hc HT'.
    apply (vplace_ghost_change_gen E L p K lt lt' T T' f Q P R Alv Hf eq_refl Hnrc Hp
      Hh Hto HQ (vplace_conv_gen_hole_rfnh K lt lt' Q P R Hr Hc) HT').
  Qed.

  (** In [Uniq] mode at the whole referent of a unique borrow ([P 0 []]), in [Owned] mode at the
      mode of the hole. *)
  Lemma ghost_vplace_slice_elem_convU {𝔅 𝔄} `{!Sized 𝔅} E L p P (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_convU P lte lte' → P 0 [] → (pctx_uend K = None → ∀ bk, (pctx_vfat K → bk = []) → P (pctx_hmode K 0) bk) →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty lte)) +[] (pctx_plug K (SliceLty lte')) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hc HP0 HPh Hh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & Hp' & _ & Hn & _).
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnh E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by rewrite /= Hf.
    - intros e mm. cbn [lty_num_receipts]. apply Hn.
    - apply lty_blk_ok_nil, pat_blk_slice_elem, Hp'.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by eapply lty_wfg_slice_elem_convU.
    - intros. by eapply rfn_conv_slice_elemU.
    - by iIntros.
    - split.
      + intros κ _. apply (uniq_hole_conv_slice_rfn κ PHole (SliceLty lte) (SliceLty lte') (λ _, True) (λ _ _, True));
          [done|done|done|by rewrite /= Hf|rewrite (pat_blk_slice_elem lte' Hp'); apply list_subseteq_nil| |].
        * intros. by eapply rfn_conv_slice_elemU.
        * iIntros (xl _ E' ζm ys q tπ d g tid l _ _) "H". iMod (slice_elem_convU_obown with "H") as "H"; [done|done|].
          by iFrame.
      + intros Hu. split_and!; [done|done|(first [by eapply elem_convU_hole_xok | by eapply elem_convU_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_convU_xexcl])|].
        iIntros (xl _ bk E' ζm ys q tπ d g tid l Hvf _ _) "_ H".
        iMod (slice_elem_convU_obown with "H") as "H"; [done|by apply HPh|]. by iFrame.
    - by iIntros.
  Qed.
  Lemma type_vplace_slice_elem_convU_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p P (K: pctx (sliceₛ 𝔅) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_convU P lte lte' → P 0 [] → (pctx_uend K = None → ∀ bk, (pctx_vfat K → bk = []) → P (pctx_hmode K 0) bk) →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty lte)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lte')]) (λ post '-[x], post -[x]).
  Proof.
    intros Hc HP HPh Hh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _ & Hv & _).
    apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_elem_convU.
    - intros _. split_and!.
      + exact Alv.
      + by rewrite /= Hf.
      + intros e mm. cbn [lty_num_receipts]. apply Hn.
      + apply lty_wf_to_all=> s. by eapply lty_wfg_slice_elem_convU.
      + intros y Hy _. eapply Forall_impl; [exact Hy|]. exact Hv.
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.


  (** The fold of a box of every element, at any mode. *)
  Lemma rfn_conv_box_fold {𝔄} (x: ~~(boxₛ 𝔄)) :
    rfn_conv (𝔄:=boxₛ 𝔄) (inr (x.1.1, x.1.2, inl (PlaceIn x.2))) (inl (PlaceIn x)).
  Proof.
    destruct x as [[l' bs] y]. split_and!; try done.
    intros π. simpl. rewrite prfn_breg_in !prfn_den_in. done.
  Qed.

  Lemma elem_conv_box_fold {𝔄} n (ty: type 𝔄) : elem_conv (OwnPtrLty n (OfTy ty)) (OfTy (own_ty n ty)).
  Proof.
    split_and!.
    - done.
    - done.
    - done.
    - done.
    - intros e mm. simpl. lia.
    - intros s Hw. apply (lty_wfg_fold_ofty _ (OwnPtrLty n (OfTy ty))); [by intros []|done|done].
    - done.
    - intros x ζm q. apply rfn_conv_box_fold.
    - iIntros (iv bk m x ζm q tπ d g tid l) "H". by iApply ofty_box_fold.
    - xexcl_solve.
  Qed.

  (** ** The rules

      In [Owned] mode at the pointee of the root box of an owned place, and at the whole referent
      of a unique borrow. *)
  Lemma tctx_unfold_oplace_slice_own_at {𝔇 𝔅 𝔄} E L p n' n (Ke: pctx (boxₛ 𝔇) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K} (ty: type 𝔇) :
    syn_sized 𝔇 ∨ syn_kind 𝔇 ≠ MKThin →
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (own_ty n ty)))) = [] →
    pctx_hnsl K → pctx_mode K 1 = 1%nat →
    tctx_incl E L +[p ◁ₗown{n'} pctx_plug K (SliceLty (pctx_plug Ke (OfTy (own_ty n ty))))]
      +[p ◁ₗown{n'} pctx_plug K (SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty))))]
      (λ post '-[x], post -[x]).
  Proof.
    intros Hk HK Hp Hh Hm. apply (tctx_oplace_slice_elem_convU _ _ _ _ box_umode K).
    - apply elem_convU_plug; [done|done|by apply elem_convU_box_unfold].
    - intros bk. rewrite Hm. by right.
    - done.
  Qed.

  Lemma tctx_fold_oplace_slice_own_at {𝔇 𝔅 𝔄} E L p n' n (Ke: pctx (boxₛ 𝔇) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K} (ty: type 𝔇) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OwnPtrLty n (OfTy ty)))) = [] →
    pctx_hnsl K →
    tctx_incl E L +[p ◁ₗown{n'} pctx_plug K (SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty))))]
      +[p ◁ₗown{n'} pctx_plug K (SliceLty (pctx_plug Ke (OfTy (own_ty n ty))))]
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Hh. apply (tctx_oplace_slice_elem_conv _ _ _ _ K); [|done].
    apply elem_conv_plug; [done|done|apply elem_conv_box_fold].
  Qed.

  Lemma type_vplace_slice_unfold_own_at_instr {𝔇 𝔅 𝔄} `{!Sized 𝔅} E L I p n (Ke: pctx (boxₛ 𝔇) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔇) :
    syn_sized 𝔇 ∨ syn_kind 𝔇 ≠ MKThin →
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (own_ty n ty)))) = [] →
    pctx_hnsl K →
    (pctx_uend K = None → pctx_hmode K 0 = 1%nat ∨ (pctx_hmode K 0 = 0%nat ∧ pctx_vfat K = true)) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (own_ty n ty))))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hk HK Hp Hh Hu Alv. apply (type_vplace_slice_elem_convU_instr _ _ _ _ box_umode K); [|by left| |done..].
    - apply elem_convU_plug; [done|done|by apply elem_convU_box_unfold].
    - intros Hn bk Hvf. destruct (Hu Hn) as [H1|[H0 Hf]]; [by right|]. left. split; [done|]. apply Hvf. by rewrite Hf.
  Qed.

  Lemma type_vplace_slice_fold_own_at_instr {𝔇 𝔅 𝔄} `{!Sized 𝔅} E L I p n (Ke: pctx (boxₛ 𝔇) 𝔅)
      (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔇) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OwnPtrLty n (OfTy ty)))) = [] →
    pctx_hnsl K → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty))))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (own_ty n ty))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Hh Alv. apply (type_vplace_slice_elem_conv_instr _ _ _ _ K); [|done..].
    apply elem_conv_plug; [done|done|apply elem_conv_box_fold].
  Qed.
End slice_box_place.
