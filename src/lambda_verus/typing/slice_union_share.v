(** * The share-absorb through union fields of the elements of a uniform slice place

A shared borrow of a position [Ke] of the focused element [k] of a uniform slice place, where
[Ke] goes through struct fields and the fields of unfolded unions ([pctx_ucpos Ke]), makes its
leaf shared-blocked. The share-absorb turns the focused slice place back into a uniform one,
whose elements all have a shared-blocked leaf at [Ke] (the column form of the share of a union
field): the leaf of each other element is shared at its backend (the storage of its unions), so
no bytes are exchanged, and the exclusive bytes of the element do not change (a shared-blocked
leaf has the exclusive bytes of its leaf). Shares through union fields need no exclusivity of
the union fields on the way (as [pctx_shr_bor_ok]). As in [slice_share_place.v], the shares of
the other elements are done within one batch of credits for a [Copy] leaf type, and with one
package per element, minted by [skips max_usize], otherwise. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_share_place slice_union_absorb.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_ghost place_slice_uniq place_share slice_union_unblock.
Set Default Proof Using "Type".

Section union_share_absorb.
  Context `{!typeG Σ}.

  (** ** One element *)

  (** The leaf at a position reached by struct fields and union fields is at a valid range if
      the place is. *)
  Lemma pctx_ucpos_valid {𝔇 𝔄} (Ke: pctx 𝔇 𝔄) n x l :
    syn_sized 𝔇 → pctx_ucpos Ke → ptr_valid_range l (syn_vbsize x) →
    ptr_valid_range (pctx_thin_ptr Ke n x l) (syn_bsize 𝔇).
  Proof.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l0 EL tyl0 i0 w0 K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w0 K IH|𝔅 𝔄s na Hn ty0 K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w0 K IH]
      in x, l |- *; simpl; try done; intros Hs HK Hl.
    - by rewrite syn_vbsize_sized in Hl.
    - apply andb_True in HK as [_ HK]. apply IH; [done|done|]. by apply struct_field_vbound.
    - have Hl' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply union_offset_bound. }
      apply IH; [done|done|]. rewrite syn_vbsize_sized; [|by eapply ptr_valid_range_sized]. exact Hl'.
  Qed.

  (** An element whose position [Ke] is a leaf gives the bytes of the leaf at their backend (the
      storage of its unions) and its ghost ownership, and gets a shared-blocked leaf there once
      its shared-blocked interpretation at that backend is given back. *)
  Lemma obown_ucpos_share_split {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) α
      x ζm q tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (syn_vbsize x) →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l -∗
    ∃ t: thin_ptr * list fbyte * bkend,
      (⌜ptr_valid_range t.1.1 (ty_bsize ty)⌝ ∗ bk_wf t.2 ∗ bkfrz t.2 ty t.1.1 (pctx_get Ke x) t.1.2) ∗
      ▷^m ty.(ty_gho_own) (pctx_get Ke x) d g tid ∗
      (shr_blocked_owned_bb t.2 m ty α (PlaceIn (pctx_get Ke x)) (λ _, t.1.2) d g tid t.1.1 -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (ShrBlocked (OfTy ty) α)) m
          (pctx_pat Ke (lty_pat (ShrBlocked (OfTy ty) α)))
          (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l).
  Proof.
    iIntros (HK Hvl) "H".
    have ? : PctxNoRef Ke by apply pctx_in_region_noref, pctx_ucpos_region.
    have ? : PctxSwf Ke by apply pctx_ucpos_swf.
    have Hpm : prfn_pmeta (𝔄:=𝔇) (inl (PlaceIn (pctx_get Ke x))) = syn_pmeta (pctx_get Ke x).
    { by apply prfn_pmeta_syn_sized. }
    iDestruct (ltype_obown_gplug_open Ke [] false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπ d g tid l with "H") as (tπh bkh) "(Hh & Fr & _)";
      [done|done|done|].
    iDestruct (pctx_obgownb_bkwf with "Fr") as "#Wfi".
    iDestruct ("Wfi" with "[]") as "#Wf"; [iApply bk_wf_nil|].
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat].
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    iDestruct (ofty_share_split bkh m ty α with "Hh") as (fbs) "[[B G] Cl]".
    iExists (pctx_thin_ptr Ke (lty_size (OfTy ty)) x l, fbs, bkh). iFrame "B G Wf".
    iSplit. { iPureIntro. rewrite ty_bsize_eq. apply pctx_ucpos_valid; [apply sized|done|done]. }
    iIntros "S". iDestruct ("Cl" with "S") as "Hh".
    iApply (ltype_obown_gplug_close Ke [] false (ShrBlocked (OfTy ty) α) m (lty_pat (ShrBlocked (OfTy ty) α))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπh bkh tπ d g tid l with "[Hh Fr]"); [done|done|].
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat]. iFrame.
  Qed.

  (** ** The node *)

  (** The focused slice place, whose element [k] has a shared-blocked leaf at [Ke], gives the
      bytes (at their backends) and the ghost ownership of that position in the other elements,
      and becomes the uniform slice place at the same tree once their shared-blocked leaves are
      given back. *)
  Lemma slice_share_absorb_split_ucpos {iv: bool} {𝔄 𝔅} `{!Sized 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α px b m
      ζm ys q tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) α) in
    pctx_ucpos Ke → lty_colok b lt' = true → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l -∗
    ∃ ts: list (thin_ptr * list fbyte * bkend),
      ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        (⌜ptr_valid_range (ts !!! j).1.1 (ty_bsize ty)⌝ ∗ bk_wf (ts !!! j).2 ∗
          bkfrz (ts !!! j).2 ty (ts !!! j).1.1 (pctx_get Ke y) (ts !!! j).1.2) ∗
        ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) ∗
      (([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        shr_blocked_owned_bb (ts !!! j).2 m ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).1.2)
          d g tid (ts !!! j).1.1) -∗
        ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
          (lty_rfn (SliceLty lt') ys ζm q) tπ d g tid l).
  Proof.
    intros lt lt' HK Hc Hvl. subst lt lt'. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "([_ %Hk] & %tπs & %Ht & B)".
    rewrite !big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ∃ t: thin_ptr * list fbyte * bkend,
      (if decide (j = px_len px 0) then emp else
        (⌜ptr_valid_range t.1.1 (ty_bsize ty)⌝ ∗ bk_wf t.2 ∗ bkfrz t.2 ty t.1.1 (pctx_get Ke y) t.1.2) ∗
        ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) ∗
      ((if decide (j = px_len px 0) then emp else
        shr_blocked_owned_bb t.2 m ty α (PlaceIn (pctx_get Ke y)) (λ _, t.1.2) d g tid t.1.1) -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (ShrBlocked (OfTy ty) α)) m
          (lty_pat (pctx_plug Ke (ShrBlocked (OfTy ty) α)))
          (lty_rfn (pctx_plug Ke (ShrBlocked (OfTy ty) α)) y ζm (fcode j ++ q))
          tπj d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)))%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj Hy _) "H".
      have Hlj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_shift _ _ _ _ Hvl). apply lookup_lt_Some in Hy.
        rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hy. }
      destruct (decide (j = px_len px 0)) as [->|Hj].
      - rewrite (ltype_obownb_colok_o [] false false b) //.
        iExists inhabitant. iSplit; [done|]. by iIntros "_".
      - rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
        iDestruct (obown_ucpos_share_split Ke m ty α with "H") as (t) "(A & Gh & Cl)"; [done| |].
        { rewrite syn_vbsize_sized; [exact Hlj|apply sized]. }
        iExists t. iFrame. }
    iDestruct (big_sepL2_length with "B") as %Hlts.
    iDestruct (big_sepL2_exist_l with "B") as (ts Htl) "B".
    iDestruct (big_sepL2_sep with "B") as "[As Cls]".
    iEval (rewrite big_sepL2_const_sepL_l) in "As". iDestruct "As" as "[%Hlt As]".
    iExists ts. iFrame "As". iIntros "Bs". iExists tπs. iSplit; [done|].
    rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, if decide (j = px_len px 0) then emp else
      shr_blocked_owned_bb (ts !!! j).2 m ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).1.2) d g tid
        (ts !!! j).1.1)%I with "[Bs]" as "Bs".
    { rewrite big_sepL2_const_sepL_l. by iFrame. }
    iDestruct (big_sepL2_sep with "[$Bs $Cls]") as "B".
    iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj _ _) "[S Cl]". by iApply "Cl".
  Qed.

  Lemma lty_num_receipts_share_absorb_ucpos {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px e mm :
    pctx_ucpos Ke →
    lty_num_receipts (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))) e mm ≤
    lty_num_receipts (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) α))) e mm.
  Proof.
    intros HK. cbn [lty_num_receipts].
    have H1 := lty_ncol_plug_ucpos_eq Ke (ShrBlocked (OfTy ty) α) (OfTy ty) e mm HK.
    have H2 := lty_num_receipts_plug_ucpos_ge Ke (ShrBlocked (OfTy ty) α) e mm HK.
    simpl in H1, H2. lia.
  Qed.

  (** The other elements, selected. *)
  Local Lemma share_others_sel {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) px (ts: list (thin_ptr * list fbyte * bkend))
      (ys: list (~~𝔄)) m d g tid :
    let f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y) in
    ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      (⌜ptr_valid_range (ts !!! j).1.1 (ty_bsize ty)⌝ ∗ bk_wf (ts !!! j).2 ∗
        bkfrz (ts !!! j).2 ty (ts !!! j).1.1 (pctx_get Ke y) (ts !!! j).1.2) ∗
      ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) ⊢
    [∗ list] w ∈ omap id (imap f ys), (⌜ptr_valid_range (ts !!! w.1).1.1 (ty_bsize ty)⌝ ∗
      bk_wf (ts !!! w.1).2 ∗ bkfrz (ts !!! w.1).2 ty (ts !!! w.1).1.1 (pctx_get Ke w.2) (ts !!! w.1).1.2) ∗
      ▷^m ty.(ty_gho_own) (pctx_get Ke w.2) d g tid.
  Proof.
    intros f. iIntros "As".
    iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
      (⌜ptr_valid_range (ts !!! j).1.1 (ty_bsize ty)⌝ ∗ bk_wf (ts !!! j).2 ∗
        bkfrz (ts !!! j).2 ty (ts !!! j).1.1 (pctx_get Ke y) (ts !!! j).1.2) ∗
      ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid)%I
      (λ w, (⌜ptr_valid_range (ts !!! w.1).1.1 (ty_bsize ty)⌝ ∗ bk_wf (ts !!! w.1).2 ∗
        bkfrz (ts !!! w.1).2 ty (ts !!! w.1).1.1 (pctx_get Ke w.2) (ts !!! w.1).1.2) ∗
        ▷^m ty.(ty_gho_own) (pctx_get Ke w.2) d g tid)%I); [|iExact "As"].
    intros j y. rewrite /f. by case_decide.
  Qed.

  Local Lemma share_others_unsel {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px
      (ts: list (thin_ptr * list fbyte * bkend)) (ys: list (~~𝔄)) m d g tid :
    let f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y) in
    ([∗ list] w ∈ omap id (imap f ys), shr_blocked_owned_bb (ts !!! w.1).2 m ty α (PlaceIn (pctx_get Ke w.2))
      (λ _, (ts !!! w.1).1.2) d g tid (ts !!! w.1).1.1) ⊢
    [∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      shr_blocked_owned_bb (ts !!! j).2 m ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).1.2) d g tid
        (ts !!! j).1.1.
  Proof.
    intros f. iIntros "Ss".
    iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
      shr_blocked_owned_bb (ts !!! j).2 m ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).1.2) d g tid
        (ts !!! j).1.1)%I
      (λ w, shr_blocked_owned_bb (ts !!! w.1).2 m ty α (PlaceIn (pctx_get Ke w.2)) (λ _, (ts !!! w.1).1.2)
        d g tid (ts !!! w.1).1.1)%I); [|iExact "Ss"].
    intros j y. rewrite /f. by case_decide.
  Qed.

  (** ** The conversions *)

  (** At the whole referent of a unique borrow: the node in the compound body of the borrow. *)
  Lemma vplace_conv_slice_share_absorb_union_uniq {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px c' :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) α) in
    pctx_uend K = Some κ → pctx_ucpos Ke → lty_colok false lt' = true →
    inhabited (Copy ty) ∨ max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True α (α ⊑ ty_lft ty) c'.
  Proof.
    intros lt lt' Hu HK Hc Hcp. subst lt lt'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (proj2 (pctx_uend_xseen K κ Hu))|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #Incl #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Huok := lty_hok_uend K κ _ Hu Huk.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    set X' := SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_share_absorb.
    cbv beta.
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] U]".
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
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_split with "£") as "[£D £1]".
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iDestruct (slice_share_absorb_split_ucpos Ke ty α px false 0 ζm ys q tπ0 dh gh tid lh with "N")
      as (ts) "[As Cl]"; [done|done|exact Hvl|].
    set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
    iDestruct (share_others_sel Ke ty px ts ys 0 dh gh tid with "As") as "As".
    iMod (share_list_pkg_bk ty E α (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, (ts !!! w.1).1.1)
      (λ w, (ts !!! w.1).1.2) (λ w, (ts !!! w.1).2) 0 dh gh tid (fractional.half γh) D c'
      with "LFT TIME ⧖D Incl Hα H2 [£D] ⧗x As") as "[H2 Ss]";
      [done|exact sized|exact (share_absorb_case ty c' _ ys (length_omap_imap_le f ys) (Hpmv (or_introl (mk_is_Some _ _ Hu))) Hcp)|
       lia| |].
    { iApply (lc_weaken with "£D"). lia. }
    iDestruct (share_others_unsel Ke ty α px ts ys 0 dh gh tid with "Ss") as "Ss".
    iDestruct ("Cl" with "Ss") as "N".
    iDestruct (ltype_obown_split with "N") as "[N U]".
    iAssert (prfn_mobs (lty_rfn X' ys ζm q)) as "#Mo'"; [by rewrite Hr|].
    iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
    { iNext. rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i β Hi).
      apply elem_of_list_lookup_2 in Hi.
      have Hs : pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) by apply pat_blk_absorb.
      apply Hs, elem_of_list_lookup in Hi as [i' Hi']. by iApply (big_sepL_lookup with "Ok"). }
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X' ys ζm q) dh gh []
      1%Qp (utok false X' (lty_pat X'))%I with "[%] [%] [] [] [N U]") as "(C' & H1 & U)".
    { intros ζl Hrs. by rewrite app_nil_r Hr. }
    { by rewrite !lty_rfn_pmeta. }
    { iApply proph_obs_true=> π. by rewrite Hr. }
    { done. }
    { iIntros "_ !>". iExists tπ0. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iSplitL "N"; [|iExact "U"]. iNext.
      iEval (rewrite -Hf). iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite -Hcm1 !lty_rfn_pmeta|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iApply proph_obs_true=> π; by rewrite Hr|].
    iSplit; [iPureIntro; intros ζl Hrs; by rewrite app_nil_r Hr|].
    iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". iFrame "G".
    iSplitL; [|by iApply proph_obs_true].
    rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'". iFrame "C' U".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** In [Owned] mode at the end of the allocation ([pctx_ltail K]): the node at the hole. *)
  Lemma vplace_conv_slice_share_absorb_union_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px c' :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) α) in
    pctx_ltail K = true → pctx_ucpos Ke → lty_colok false lt' = true →
    inhabited (Copy ty) ∨ max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True α (α ⊑ ty_lft ty) c'.
  Proof.
    intros lt lt' Htl HK Hc Hcp. subst lt lt'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (pctx_ltail_xseen K Htl)|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE Hdl [Hdh Hgh] Hvf Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #Incl #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Hu := pctx_ltail_uend K Htl.
    have Hvt : pctx_vfat K = true by apply pctx_ltail_vfat.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    set X' := SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    set m := pctx_hmode K 0.
    have Hm : m ≤ D by have := pctx_hmode_le K 0; lia.
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_share_absorb.
    cbv beta.
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok]. rewrite Hvt. rewrite Hvt in Hvf.
    rewrite (Hvf I).
    rewrite (ltype_bown_nonleaf false X) // (ltype_bown_nonleaf false X') //.
    iDestruct (slice_share_absorb_split_ucpos Ke ty α px false m ζm ys q tπh dh gh tid lh with "H")
      as (ts) "[As Cl]"; [done|done|exact Hvl|].
    iAssert (G &&{↑NllftG}&&> @[α])%I as "#Gα".
    { iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r. }
    (* The credits: [m] for the laters of the ghost ownership, a batch for the share. *)
    iDestruct (lc_weaken m with "£") as "£m"; [lia|].
    iDestruct (cumulative_time_receipt_mono 1 with "⧗") as "⧗"; [lia|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖D") as "[_ £a]"; [solve_ndisj|].
    iDestruct (lc_weaken dh with "£a") as "£d"; [rewrite /advance_credits; nia|].
    set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
    iDestruct (share_others_sel Ke ty px ts ys m dh gh tid with "As") as "As".
    iMod (share_list_pkg_bk ty E α (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, (ts !!! w.1).1.1)
      (λ w, (ts !!! w.1).1.2) (λ w, (ts !!! w.1).2) m dh gh tid G D c'
      with "LFT TIME ⧖D Incl Gα G [£m £d] ⧗x As") as "[G Ss]";
      [done|exact sized|exact (share_absorb_case ty c' _ ys (length_omap_imap_le f ys) (Hpmv (or_intror Htl)) Hcp)|
       lia| |].
    { iApply lc_split. iFrame. }
    iDestruct (share_others_unsel Ke ty α px ts ys m dh gh tid with "Ss") as "Ss".
    iDestruct ("Cl" with "Ss") as "N".
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iApply proph_obs_true=> π; by rewrite Hr|].
    iSplit; [iPureIntro; intros ζl Hrs; by rewrite app_nil_r Hr|].
    iSplit; [iPureIntro; rewrite Hr; split; [apply hole_cond_same|left; by apply pctx_ltail_uexcl]|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G N". by iApply proph_obs_true.
  Qed.

  (** ** The rule *)

  Lemma ghost_vplace_slice_share_absorb_union_pkg {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇)
      κ px c' :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
    pctx_ucpos Ke → lty_colok false lt = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    inhabited (Copy ty) ∨ max_usize ≤ c' →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] (0 + c' + 2)
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HK Hc Hh Hfat Out Alv Alvκ Hcp.
    have Hc' : lty_colok false lt' = true by apply (lty_colok_plug_ucpos Ke false (OfTy ty)); [done|done|].
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmWIPX E L p K (SliceAtLty lt px lt')
      (SliceLty lt') +[] +[] -[] (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _, True) (λ _ _ _, True) True 0 κ (κ ⊑ ty_lft ty)%I c')].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ [] _ _. by destruct a.
    - iIntros "L E". iDestruct (Out with "L E") as "#Out". iModIntro.
      by iApply elctx_interp_ty_outlives_E.
    - exact Alv.
    - exact Alvκ.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_share_absorb_ucpos.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - done.
    - by iIntros.
    - destruct Hfat as [[κ0 Hu]|Ht].
      + by apply (vplace_conv_slice_share_absorb_union_uniq K κ0).
      + by apply vplace_conv_slice_share_absorb_union_own.
    - by iIntros.
  Qed.

  (** The share-absorb through union fields: the focused element [k] has a leaf shared at [κ] at
      the position [Ke] (struct fields and union fields, [pctx_ucpos Ke]); the same leaf of every
      other element is shared at [κ] too, at its backend. The value, the refinement and the
      blocking map do not change. At the whole referent of a unique borrow or at the end of the
      allocation; the leaf type is [Copy], included in [κ], and [κ] is alive. *)
  Lemma type_vplace_slice_share_absorb_union_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) `{!Copy ty}
      κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
    pctx_ucpos Ke → lty_colok false lt = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof.
    intros. apply typed_instr_of_ghost2.
    apply (ghost_vplace_slice_share_absorb_union_pkg E L p K Ke ty κ px 0); try done.
    left. by constructor.
  Qed.

  (** The same for a leaf of any type: the leaf of each other element is shared with the credits
      of one package, minted by [skips max_usize]. *)
  Lemma type_vplace_slice_share_absorb_union_gen_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
    pctx_ucpos Ke → lty_colok false lt = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof.
    intros. apply typed_instr_of_ghost_skips.
    apply (ghost_vplace_slice_share_absorb_union_pkg E L p K Ke ty κ px max_usize); try done. by right.
  Qed.

  (** ** The unblock of the shared column at the end of the share *)

  (** A shared-blocked leaf at the backend [bk] is given back by its inheritance, at the same
      tree. *)
  Lemma ofty_shr_unblock {iv: bool} {𝔅} bk m (ty: type 𝔅) α x tπ d g tid l :
    [†α] -∗
    ltype_obownb bk true false false iv (ShrBlocked (OfTy ty) α) m (lty_pat (ShrBlocked (OfTy ty) α))
      (inl (PlaceIn x)) tπ d g tid l ={lazyB}=∗
    ltype_obownb bk true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l.
  Proof.
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /shr_blocked_owned_bb /ofty_rel_bb.
    iIntros "#†α (%bπ & %Ht & %x' & %fbs & %Hx & %Hb & _ & _ & _ & Inh)". simpl in Hx. subst x'.
    iMod ("Inh" with "†α") as "O". iModIntro. iExists bπ. iSplit; [done|]. iExists x, fbs. by iFrame.
  Qed.

  Lemma elem_shr_unblock_ucpos {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) α
      x ζm q tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (syn_vbsize x) →
    [†α] -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (ShrBlocked (OfTy ty) α)) m
      (pctx_pat Ke (lty_pat (ShrBlocked (OfTy ty) α)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l ={lazyB}=∗
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l.
  Proof.
    iIntros (HK Hvl) "#†α H".
    have ? : PctxNoRef Ke by apply pctx_in_region_noref, pctx_ucpos_region.
    have ? : PctxSwf Ke by apply pctx_ucpos_swf.
    have Hpm : prfn_pmeta (𝔄:=𝔇) (inl (PlaceIn (pctx_get Ke x))) = syn_pmeta (pctx_get Ke x).
    { by apply prfn_pmeta_syn_sized. }
    iDestruct (ltype_obown_gplug_open Ke [] false (ShrBlocked (OfTy ty) α) m (lty_pat (ShrBlocked (OfTy ty) α))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπ d g tid l with "H") as (tπh bkh) "(Hh & Fr & _)";
      [done|done|done|].
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat].
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    iMod (ofty_shr_unblock with "†α Hh") as "Hh". iModIntro.
    iApply (ltype_obown_gplug_close Ke [] false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπh bkh tπ d g tid l with "[Hh Fr]"); [done|done|].
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat]. iFrame.
  Qed.

  Lemma slice_shr_unblock_bown_ucpos {iv: bool} {o v} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m
      (ty: type 𝔇) α ζm (ys: list (~~𝔄)) q tπ d g tid l :
    pctx_ucpos Ke → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    [†α] -∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))) m
      (lty_pat (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))))
      (lty_rfn (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))) ys ζm q) tπ d g tid l ={lazyB}=∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
      (lty_pat (SliceLty (pctx_plug Ke (OfTy ty))))
      (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) ys ζm q) tπ d g tid l.
  Proof.
    iIntros (HK Hvl) "#†α H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite !big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ y; tπ' ∈ ys; tπs, |={lazyB}=> ltype_obownb [] true false false iv
      (pctx_plug Ke (OfTy ty)) m (lty_pat (pctx_plug Ke (OfTy ty)))
      (lty_rfn (pctx_plug Ke (OfTy ty)) y ζm (fcode j ++ q)) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I
      with "[H]" as "H".
    { iApply (big_sepL2_impl with "H"). iIntros "!>" (j y tπ' Hy _) "H".
      rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
      iApply (elem_shr_unblock_ucpos with "†α H"); [done|].
      rewrite syn_vbsize_sized; [|apply sized]. apply (ptr_valid_range_shift _ _ _ _ Hvl).
      apply lookup_lt_Some in Hy. rewrite -Nat.mul_succ_l. by apply Nat.mul_le_mono_r. }
    iMod (big_sepL2_fupd with "H") as "H". iModIntro. iExists tπs. iSplit; [done|].
    by rewrite big_sepL2_imap_l'.
  Qed.

  Lemma lty_wfg_slice_shr_unblock_ucpos s {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α :
    pctx_ucpos Ke →
    lty_wfg s (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))) → lty_wfg s (SliceLty (pctx_plug Ke (OfTy ty))).
  Proof.
    intros HK. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
    split_and!; try done.
    - eapply (lty_wfg_plug_change Ke _ (ShrBlocked (OfTy ty) α)); [done|exact Hw|].
      eapply (lty_wfg_leaf _ (ShrBlocked (OfTy ty) α)); [done|done|]. by eapply lty_wfg_plug.
    - eapply lty_colok_plug_ucpos; [done| |exact Hc]. by intros ? ?.
  Qed.

  (** The unblock of the column shared through union fields at the whole referent of a unique
      borrow: after [α], the leaf at the position [Ke] of every element is given back by the
      inheritance of its share (at its backend), at the same value. *)
  Lemma unblock_tctx_vplace_slice_shr_union {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_ucpos Ke → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (HKe Hh [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set lt := SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α)). set lt' := SliceLty (pctx_plug Ke (OfTy ty)).
    have ? := pctx_ucpos_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_shr_unblock_ucpos _ Ke ty α); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hr : ∀ ys q, lty_rfn lt' ys ζm q = lty_rfn lt ys ζm q.
    { intros ys q. subst lt lt'. cbn [lty_rfn]. f_equal. apply imap_ext=> j y _. by rewrite !lty_rfn_plug. }
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + 1.
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_ucpos_eq Ke (ShrBlocked (OfTy ty) α) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      destruct (pctx_vne K) as [|ne]; [lia|]. simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "£a";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "GhT Lα"). }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu GP £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have -> : bkh = [] by apply Hvf; rewrite /pctx_uvfat Hu.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm.
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length (pctx_get K x₀) * syn_bsize 𝔄)
      by exact Hvl.
    iMod (fupd_mask_mono with "[Hb]") as "Hb";
      [|iApply (slice_shr_unblock_bown_ucpos Ke 0 ty α ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKe Hvl'
          with "†α Hb")|]; [solve_ndisj|].
    iMod ("Cl" $! lt' (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) dh gh D tπ
      with "[%] [//] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [] G' P [Hb]") as "(Own & GP)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. by rewrite Hr. }
    { by rewrite Hr. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
    { iApply proph_obs_true=> π. by rewrite Hr. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (ShrBlocked (OfTy ty) α))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    { by rewrite Hcm Hr. }
    iModIntro. iExists dT, ((x₀, ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ D with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      iExact "Own". }
    iApply (proph_obs_impl with "Obs'")=> π Hf /=. by split.
  Qed.
End union_share_absorb.
