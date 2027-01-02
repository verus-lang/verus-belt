(** * The absorb of a column of leaves of any type at a column position

The absorb of [slice_absorb_dep.v] (the other elements get blocked leaves refined by fresh
variables, resolved to the current values of the leaves and reserved by the enclosing unique
borrow) at a column position [pctx_cpos Ke]: the fields of structs and the pointees of boxes of
sized types. Below a box, the leaf of each element is at the mode [pctx_mode Ke m] and depth
[pctx_depth Ke d] of its position; the frame of the leaf keeps the recorded bytes of the boxes,
since the bytes of the new blocked leaf are its mask ([elem_phantom_dep_cpos]).

Both forms are here: at the whole referent of a unique borrow ([type_vplace_slice_absorb_dep_instr])
and in [Owned] mode ([type_vplace_slice_absorb_dep_own_instr], the pointee of a box). In [Owned]
mode the byte tree of the slice place changes: in the region of the element (no box above the
leaf) the leaf becomes the leaf of its byte prophecy, below a box the tree does not change (the
mask of the element there does not depend on the leaf, [pctx_cpos_bmask_irrel]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_unblock_box.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree uniq_cmra pctx_retype bown_obs bytes_layout.
Set Default Proof Using "Type".

Section absorb_dep_box.
  Context `{!typeG Σ}.

  (** ** One element *)

  (** The leaf at a column position [Ke] of an element gives its ghost ownership (to be shared)
      and becomes a blocked leaf from which nothing was lent once a variable is resolved to its
      value; the boxes above it keep their recorded bytes. *)
  Lemma elem_phantom_dep_cpos {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) α
      y ζm q tπ d g tid l :
    pctx_cpos Ke → ptr_valid_range l (syn_bsize 𝔄) →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
      (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) tπ d g tid l -∗
    ∃ fbs, ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid ∗
      ∀ ξi, ⧖((pctx_mode Ke m + S (pctx_depth Ke d)) `max` g) -∗
        ⟨π, π (uniq_prvar (pctx_get Ke y) ξi) = phantom_cell (pctx_get Ke y) fbs π⟩ -∗
        ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid -∗
        ∃ tπn, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
          (pctx_pat Ke (lty_pat (UniqBlocked ty α)))
          (pctx_rfn Ke y ζm q (inl (PlaceGhost (pctx_get Ke y) ξi))) tπn d g tid l.
  Proof.
    intros HK Hl. have ? := pctx_cpos_noref Ke HK. have ? := pctx_cpos_swf_c Ke HK.
    iIntros "N".
    have Hsh : prfn_lshape (OfTy ty) (inl (PlaceIn (pctx_get Ke y))) by solve_lshape.
    have Hpmx : prfn_pmeta (inl (PlaceIn (pctx_get Ke y))) = syn_pmeta (pctx_get Ke y).
    { apply prfn_pmeta_syn_sized. apply sized. }
    have Hly : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    iDestruct (ltype_obown_gplug_open Ke [] false (OfTy ty) m (lty_pat (OfTy ty)) _
      y ζm q tπ d g tid l Hsh Hpmx Hly with "N") as (tπh bkh) "(H & Fr & %Hlh)".
    iDestruct (bi.persistent_entails_r _ _ (pctx_cpos_frame_bk Ke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HK)
      with "Fr") as "[Fr ->]".
    iEval (rewrite (ltype_obownb_unfat (𝔄:=𝔇) [] false (pctx_hfat Ke false)); [|done]) in "H".
    iDestruct (ofty_phantom_dep_split (pctx_mode Ke m) ty α (pctx_get Ke y) tπh (pctx_depth Ke d) g tid _
      with "H") as (fbs) "[G Cl]".
    iExists fbs. iFrame "G". iIntros (ξi) "#⧖ #Obs G".
    iDestruct ("Cl" $! ξi with "⧖ Obs G") as "H".
    have Hpm' : prfn_pmeta (inl (PlaceGhost (pctx_get Ke y) ξi)) = prfn_pmeta (inl (PlaceIn (pctx_get Ke y)) : prfn 𝔇).
    { apply prfn_pmeta_eq_sized. apply sized. }
    iDestruct (pctx_obgown_change Ke [] _ _ m y ζm q
      (inl (PlaceIn (pctx_get Ke y))) (inl (PlaceGhost (pctx_get Ke y) ξi)) tπh
      (λ π, bt_leaf (PlaceGhostB (pctx_get Ke y) ξi π)) _ [] tπ _ _ tid l None
      eq_refl Hpm' Hpmx with "Fr") as (tπ') "(Fr & _ & _)".
    { split; [|apply hole_rpin_leaf]. left. intros π. rewrite !prfn_bmask_inl /=. split.
      - rewrite bover_some; [|by rewrite length_fit Hlh].
        rewrite Hlh. symmetry. apply fit_length. by rewrite /PlaceGhostB length_fit.
      - intros j b Hj. apply lookup_replicate in Hj as [? _]. discriminate. }
    { left. by apply pctx_cpos_uexcl. }
    iDestruct (pctx_cpos_frame_xh Ke _ _ _ _ _ _ _ _ _ _ _ _ _ (lty_xexcl (UniqBlocked ty α)) with "Fr") as "Fr";
      [done|].
    have Hsh' : prfn_lshape (UniqBlocked ty α) (inl (PlaceGhost (pctx_get Ke y) ξi)) by solve_lshape.
    have Hpmx' : prfn_pmeta (inl (PlaceGhost (pctx_get Ke y) ξi)) = syn_pmeta (pctx_get Ke (pctx_xset Ke y None)).
    { rewrite /= Hpm'. exact Hpmx. }
    iExists tπ'.
    iApply (ltype_obown_gplug_close Ke [] false (UniqBlocked ty α) m (lty_pat (UniqBlocked ty α))
      _ y ζm q _ [] tπ' _ _ tid l Hsh' Hpmx').
    rewrite Hpm'. iSplitR "Fr"; [|iExact "Fr"].
    rewrite (ltype_obownb_unfat (𝔄:=𝔇) [] false (pctx_hfat Ke false)); [|done].
    iExact "H".
  Qed.

  (** The mode of the boxes above a column position is at most the depth. *)
  Lemma obown_plug_cpos_mode_le {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m (X: lty 𝔅) p r x ζm q tπ d g tid l :
    pctx_cpos Ke → ptr_valid_range l (syn_bsize 𝔄) →
    ltype_obownb [] true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r) tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗
    ltype_obownb [] true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r) tπ d g tid l.
  Proof.
    iIntros (HK Hl) "H".
    iDestruct (obown_plug_cpos_split_same Ke m X X p p r x ζm q tπ d g tid l (λ _: unit, True)%I
      (λ _: unit, True)%I with "[] H") as "[$ (%u & _ & Cl)]"; [done|done| |by iApply "Cl"].
    iIntros (iv' tπ' l' _) "H". iExists (). iSplit; [done|]. by iIntros "_".
  Qed.

  (** ** The node *)

  (** [slice_absorb_dep_split] at a column position: the ghost ownership of the leaves at their
      mode and depth. *)
  Lemma slice_absorb_dep_split_cpos {iv: bool} {𝔄 𝔅} `{!Sized 𝔄} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α px b m
      ζm ys q tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    let k := px_len px 0 in
    pctx_cpos Ke → lty_colok b lt' = true → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ fbss: list (list fbyte), ⌜k < length ys⌝ ∗
      ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid) ∗
      ∀ ξs, ⧖((pctx_mode Ke m + S (pctx_depth Ke d)) `max` g) -∗
        ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
          ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid) -∗
        ⌜length ξs = length ys⌝ -∗
        ∃ tπ', ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
          (lty_rfn (SliceLty lt') ys (col_entries (pctx_path Ke []) q k ξs ++ ζm) q) tπ' d g tid l.
  Proof.
    intros lt lt' k HK Hc Hvl. subst lt lt' k. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "([_ %Hk] & %tπs & %Ht & B)". rewrite length_imap in Hk.
    rewrite big_sepL2_imap_l'.
    set M := pctx_mode Ke m. set Dd := pctx_depth Ke d.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ fbs: list fbyte,
      (if decide (j = px_len px 0) then emp else ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid) ∗
      ∀ ξ, ⧖((M + S Dd) `max` g) -∗
        (if decide (j = px_len px 0) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) ξ) = phantom_cell (pctx_get Ke y) fbs π⟩ ∗
          ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid) -∗
        ∃ tπn, if decide (j = px_len px 0) then
          ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
            (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (lty_rfn (pctx_plug Ke (UniqBlocked ty α)) y ζm (fcode j ++ q))
            tπn d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)
        else ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
            (lty_pat (pctx_plug Ke (UniqBlocked ty α)))
            (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceGhost (pctx_get Ke y) ξ)))
            tπn d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj Hy _) "H".
      have Hlj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_shift _ _ _ _ Hvl). apply lookup_lt_Some in Hy.
        rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hy. }
      destruct (decide (j = px_len px 0)) as [->|Hj].
      - rewrite (ltype_obownb_colok_o [] false false b) //. rewrite !lty_rfn_plug !lty_pat_plug.
        iDestruct (obown_plug_cpos_mode_le with "H") as "[$ H]"; [done|exact Hlj|].
        iExists []. iSplit; [done|]. iIntros (ξ) "_ _". iExists tπj. iExact "H".
      - rewrite lty_rfn_plug lty_pat_plug. cbn [lty_rfn].
        iDestruct (obown_plug_cpos_mode_le with "H") as "[$ H]"; [done|exact Hlj|].
        iDestruct (elem_phantom_dep_cpos Ke m ty α y ζm (fcode j ++ q) tπj d g tid _ HK Hlj with "H")
          as (fbs) "[G Cl]".
        iExists fbs. iFrame "G". iIntros (ξ) "⧖ [Obs G]".
        iDestruct ("Cl" $! ξ with "⧖ Obs G") as (tπn) "H". iExists tπn.
        by rewrite lty_pat_plug. }
    iDestruct (big_sepL2_sep with "B") as "[Pk B]".
    iDestruct (big_sepL2_length with "B") as %Hlts.
    destruct (lookup_lt_is_Some_2 ys (px_len px 0) Hk) as [y0 Hy0].
    destruct (lookup_lt_is_Some_2 tπs (px_len px 0)) as [t0 Ht0]; [lia|].
    iDestruct (big_sepL2_lookup with "Pk") as %Hk0; [exact Hy0|exact Ht0|].
    iSplit; [done|].
    iDestruct (big_sepL2_exist_l with "B") as (fbss Hfl) "B".
    iDestruct (big_sepL2_sep with "B") as "[Gs Cls]".
    iEval (rewrite big_sepL2_const_sepL_l) in "Gs". iDestruct "Gs" as "[_ Gs]".
    iExists fbss. iSplit; [done|]. iFrame "Gs". iIntros (ξs) "#⧖ Ins %Hξl".
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ∃ tπn,
      ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
        (lty_pat (pctx_plug Ke (UniqBlocked ty α)))
        (lty_rfn (pctx_plug Ke (UniqBlocked ty α)) y (col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm) (fcode j ++ q))
        tπn d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[Ins Cls]" as "N".
    { iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, if decide (j = px_len px 0) then emp else
        ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
        ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid)%I with "[Ins]" as "Ins".
      { rewrite big_sepL2_const_sepL_l. by iFrame. }
      iDestruct (big_sepL2_sep with "[$Ins $Cls]") as "B".
      iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj Hy _) "[In Cl]".
      iDestruct ("Cl" $! (ξs !!! j) with "⧖ In") as (tπn) "H". iExists tπn.
      destruct (decide (j = px_len px 0)) as [->|Hj].
      - by rewrite lty_rfn_absorb_dep_self.
      - have [ξ Hξ] : is_Some (ξs !! j).
        { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
        rewrite (lty_rfn_absorb_dep_other Ke ty α ξs ζm q (px_len px 0) j ξ y Hj Hξ).
        by rewrite (list_lookup_total_correct _ _ _ Hξ). }
    iDestruct (big_sepL2_exist_new with "N") as (tπs') "N".
    iExists (λ π, elems_tree tπs' π). iExists tπs'. iSplit; [done|].
    by rewrite big_sepL2_imap_l'.
  Qed.
  Lemma lty_fold_plug_cpos_lft {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X: lty 𝔅) :
    pctx_cpos Ke → ⊢ ty_lft (lty_fold (pctx_plug Ke X)) ⊑ ty_lft (lty_fold X).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in X, HK |- *; simpl in HK; try done.
    - iApply lft_incl_refl.
    - apply andb_True in HK as [_ HK]. iApply llftl_incl_trans; [|by iApply IH].
      cbn [pctx_plug lty_fold]. rewrite struct_ty_lfts hmap_app tyl_lfts_app /=.
      iApply lft_intersect_list_submseteq_incl. apply submseteq_inserts_l.
      rewrite /tyl_lfts /=. apply submseteq_inserts_r. done.
    - apply andb_True in HK as [_ HK]. cbn [pctx_plug lty_fold]. by iApply IH.
  Qed.

  Lemma prfn_rsv_absorb_dep_cpos {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px ξs ys ζm q ζl :
    pctx_cpos Ke → length ξs = length ys →
    prfn_rsv (lty_rfn (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty α))) ys ζm q) ζl →
    prfn_rsv (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty α))) ys
      (col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm) q)
      (ζl ++ imap (λ j y, uniq_prvar (pctx_get Ke y) (ξs !!! j)) ys).
  Proof.
    intros HK Hl. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros H j e He.
    rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
    have Ho := H j _ (ltac:(rewrite list_lookup_imap Hy; done)). simpl in Ho.
    destruct (decide (j = px_len px 0)) as [->|Hj].
    - rewrite lty_rfn_absorb_dep_self. eapply prfn_rsv_weaken; [|exact Ho]. intros ζ ?. set_solver.
    - have [ξ Hξ] : is_Some (ξs !! j).
      { apply lookup_lt_is_Some_2. rewrite Hl. by eapply lookup_lt_Some. }
      rewrite (lty_rfn_absorb_dep_other Ke ty α ξs ζm q _ j ξ y Hj Hξ).
      rewrite lty_rfn_plug in Ho. cbn [lty_rfn] in Ho.
      eapply (pctx_rfn_rsv_mono Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y))));
        [by destruct (pctx_cpos_swf_c Ke HK)|done| | |exact Ho].
      + intros ζ ?. set_solver.
      + intros _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. apply elem_of_app; right.
        apply elem_of_list_lookup. exists j. rewrite list_lookup_imap Hy /=.
        by rewrite (list_lookup_total_correct _ _ _ Hξ).
  Qed.

  (** ** The conversion at the whole referent of a unique borrow *)

  Lemma vplace_conv_slice_absorb_dep_uniq {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px κx :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_uend K = Some κ → pctx_cpos Ke → lty_colok false lt' = true →
    vplace_conv_genmW K (SliceAtLty lt px lt') (SliceLty lt')
      (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True κx.
  Proof.
    intros lt lt' Hu HK Hc. subst lt lt'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (proj2 (pctx_uend_xseen K κ Hu))|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl)
      "#LFT #PROPH #UNIQ #TIME _ #Gk G #⧖D £ ⧗ H".
    have Huok := lty_hok_uend K κ _ Hu Huk.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty α)).
    set X' := SliceLty (pctx_plug Ke (UniqBlocked ty α)).
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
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
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_weaken 1 with "£") as "£1"; [lia|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iDestruct (slice_absorb_dep_split_cpos Ke ty α px false 0 ζm ys q tπ0 dh gh tid lh with "N")
      as "[%Hk0 (%fbss & %Hk & Gs & Cl)]"; [done|done|exact Hvl|].
    set kb := pctx_mode Ke 0. set Dd := pctx_depth Ke dh.
    have HDd : Dd ≤ dh by rewrite /Dd (pctx_depth_sub Ke); lia.
    iAssert (⧖((kb + S Dd) `max` gh))%I as "#⧖k".
    { iApply (persistent_time_receipt_mono with "⧖'"). rewrite /Dd /kb (pctx_depth_sub Ke). lia. }
    iMod (proph_intro_uniq_list E ys (pctx_get Ke) with "PROPH") as (ξs Hξl) "Toks"; [solve_ndisj|].
    set vars := imap (λ j y, uniq_prvar (pctx_get Ke y) (ξs !!! j)) ys.
    iDestruct (big_sepL_sep with "Toks") as "[Toks #Cs]".
    iAssert (1:+[vars])%I with "[Toks]" as "Toks"; [by rewrite /vars big_sepL_imap'|].
    iEval (rewrite -(Qp.div_2 1)) in "Toks". iDestruct "Toks" as "[Tk1 Tk2]".
    iModIntro. iSplit; [done|]. iExists ξs, vars, (1/2)%Qp, tπh. iSplit; [done|].
    iSplitR.
    { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
    iSplit; [iPureIntro; intros ζl Hr; by apply prfn_rsv_absorb_dep_cpos|].
    iSplit; [done|]. iFrame "Tk1". iIntros "Tk1".
    set ζm' := col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm.
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X' ys ζm' q) dh gh vars
      (1/2)%Qp (utok false X' (lty_pat X') ∗ fractional.half γh ∗
        ⟨π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩)%I
      with "[%] [%] [] Tk2 [-Back]") as "(C' & H1 & U & H2 & #ObΦ)".
    { intros ζl Hr. by apply prfn_rsv_absorb_dep_cpos. }
    { by rewrite !lty_rfn_pmeta. }
    { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
    { iIntros "Tk2". iAssert (1:+[vars])%I with "[Tk1 Tk2]" as "Tk".
      { iEval (rewrite -(Qp.div_2 1)). iSplitL "Tk1"; [iExact "Tk1"|iExact "Tk2"]. }
      iEval (rewrite /vars big_sepL_imap') in "Tk".
      iDestruct (cumulative_time_receipt_mono (1 + (D + 1)) with "⧗") as "⧗"; [lia|].
      iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗1 ⧗2]".
      iDestruct (cumulative_time_receipt_mono 1 with "⧗2") as "⧗2"; [lia|].
      iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖D") as "[_ £a]";
        [solve_ndisj|].
      iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗2 ⧖D") as "[_ £b]";
        [solve_ndisj|].
      iDestruct (lc_weaken kb with "£b") as "£k"; [rewrite /advance_credits; nia|].
      iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty'".
      { iApply (guards_transitive with "Hty"). iApply (lty_fold_plug_cpos_lft Ke (OfTy ty) HK). }
      set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
      iAssert ([∗ list] w ∈ omap id (imap f ys), ▷^kb ty.(ty_gho_own) (pctx_get Ke w.2) Dd gh tid)%I
        with "[Gs]" as "Gs".
      { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
          ▷^kb ty.(ty_gho_own) (pctx_get Ke y) Dd gh tid)%I
          (λ w, ▷^kb ty.(ty_gho_own) (pctx_get Ke w.2) Dd gh tid)%I); [|iExact "Gs"].
        intros j y. rewrite /f. by case_decide. }
      iEval (rewrite -big_sepL_laterN) in "Gs".
      iMod (lc_fupd_elim_laterN with "£k Gs") as "Gs".
      iAssert ([∗ list] w ∈ omap id (imap f ys),
        proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
        1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)])%I with "[Tk]" as "TC".
      { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
          proph_constr (uniq_prvar (pctx_get Ke y) (ξs !!! j)) (λ _, True%type) ∗
          1:[uniq_prvar (pctx_get Ke y) (ξs !!! j)])%I
          (λ w, proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
          1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)])%I).
        { intros j y. rewrite /f. by case_decide. }
        iCombine "Cs Tk" as "L". rewrite -!big_sepL_sep.
        iApply (big_sepL_impl with "L"). iIntros "!>" (j y _) "(C & T)".
        case_decide; [done|]. iFrame. }
      iAssert ([∗ list] w ∈ omap id (imap f ys),
        proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
        1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)] ∗ ty.(ty_gho_own) (pctx_get Ke w.2) Dd gh tid)%I
        with "[TC Gs]" as "W".
      { iCombine "TC Gs" as "L". rewrite -big_sepL_sep.
        iApply (big_sepL_impl with "L"). iIntros "!>" (j w _) "[[C T] G]". iFrame. }
      iMod (share_resolve_list ty E (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, fbss !!! w.1)
        (λ w, ξs !!! w.1) Dd gh tid (fractional.half γh) D with "LFT PROPH Hty' H2 £a W")
        as "[H2 W]"; [solve_ndisj|lia|lia|].
      iAssert ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        ty.(ty_gho_own) (pctx_get Ke y) Dd gh tid ∗
        ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩)%I
        with "[W]" as "Ins".
      { iApply (big_sepL_omap_sel f _ (λ w, ty.(ty_gho_own) (pctx_get Ke w.2) Dd gh tid ∗
          ⟨π, π (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) = phantom_cell (pctx_get Ke w.2) (fbss !!! w.1) π⟩)%I);
          [|iExact "W"].
        intros j y. rewrite /f. by case_decide. }
      iAssert ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
        ▷^(pctx_mode Ke 0) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke dh) gh tid)%I with "[Ins]" as "Ins".
      { iApply (big_sepL_impl with "Ins"). iIntros "!>" (j y _) "H". case_decide; [done|].
        iDestruct "H" as "[G $]". by iApply bi.laterN_intro. }
      iAssert ⟨π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩%I as "#ObΦ".
      { iClear "Cs". iAssert ([∗ list] j ↦ y ∈ ys, ⟨π, j ≠ px_len px 0 →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩)%I with "[Ins]" as "Os".
        { iApply (big_sepL_impl with "Ins"). iIntros "!>" (j y _) "H". case_decide as Hj.
          - iApply proph_obs_true=> π Hn. done.
          - iDestruct "H" as "[O _]". iApply (proph_obs_impl with "O")=> π -> _. done. }
        iDestruct (proph_obs_big_sepL with "Os") as "O". iApply (proph_obs_impl with "O")=> π Hall j y Hj Hy.
        by apply (Hall j y Hy). }
      iDestruct ("Cl" $! ξs with "⧖k Ins [//]") as (tπ') "N".
      iDestruct (ltype_obown_split with "N") as "[N U]".
      iAssert (⟨π, sem_pmeta (prfn_den (lty_rfn X' ys ζm' q) π) =
        sem_pmeta (prfn_den (lty_rfn X ys ζm q) π)⟩)%I as "#Hsem".
      { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
      iDestruct (prfn_mobs_change with "Hsem Mo") as "#Mo'"; [by rewrite !lty_rfn_pmeta|].
      iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|].
      iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
      { iNext. rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i β Hi).
        apply elem_of_list_lookup_2 in Hi.
        have Hs : pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) by apply pat_blk_absorb.
        apply Hs, elem_of_list_lookup in Hi as [i' Hi']. by iApply (big_sepL_lookup with "Ok"). }
      iModIntro. iExists tπ'. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iSplitL "N"; [|by iFrame]. iNext.
      iEval (rewrite -Hf). iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite -Hcm1 !lty_rfn_pmeta|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iFrame "G ObΦ". rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'".
    iFrame "C' U".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** ** The rule *)

  (** The absorb at the whole referent of a unique borrow of a slice, for any leaf type: the
      other elements get a blocked leaf from which nothing was lent at the borrowed position [Ke]
      of the focused element (a column position: below struct fields and boxes), refined by a fresh variable each ([ξs !!! j]), resolved to the
      current value of the leaf (shared at a fresh lifetime to get the tokens of its
      dependencies) and reserved by the borrow; the blocking map gets their entries
      ([col_entries]). *)
  Lemma ghost_vplace_slice_absorb_dep {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof.
    intros lt lt' HK Hc Hh [κ0 Hu] Alv.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_cpos.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmW E L p K (SliceAtLty lt px lt') (SliceLty lt')
      +[] +[] -[] (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _, True) (λ _ _ _, True) True 0 static)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ ξs Hl Hπ. by apply Hpost.
    - exact Alv.
    - apply lctx_lft_alive_static.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_absorb_cpos.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - intros ξs y ζm t Ht. rewrite blk_lookup_opt_app blk_lookup_opt_col_entries_from_out //.
      intros j _ _ ->. apply (Ht (pctx_path Ke [] ++ fcode j)). by rewrite -app_assoc.
    - by iIntros.
    - by apply (vplace_conv_slice_absorb_dep_uniq K κ0).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_absorb_dep_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_absorb_dep. Qed.


  (** ** In [Owned] mode *)

  Lemma pctx_cpos_region_fields {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) :
    pctx_cpos Ke → pctx_in_region Ke = true → pctx_fields Ke.
  Proof.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl; intros HK Hr; try done.
    apply andb_True in HK as [Hu HK]. apply andb_True. split; [done|]. by apply IH.
  Qed.

  (** Below a box the mask of an element does not depend on the refinement of the hole. *)
  Lemma pctx_cpos_bmask_irrel {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) y ζm q (r r': prfn 𝔅) n π :
    pctx_cpos Ke → pctx_in_region Ke = false →
    prfn_bmask (pctx_rfn Ke y ζm q r') n π = prfn_bmask (pctx_rfn Ke y ζm q r) n π.
  Proof.
    intros HK Hr. etrans; [symmetry; apply (pctx_cpos_bmask_bset Ke y 0 [] ζm q r' r')|];
      [done|done|]. by apply (pctx_cpos_bmask_bset Ke y 0 [] ζm q r r').
  Qed.

  (** The element [j ≠ k] in [Owned] mode: as [elem_phantom_dep_cpos] with the variable given
      before, and the change of its byte tree: in the region of the element (no box above the
      leaf) the leaf becomes the leaf of its byte prophecy, below a box the tree does not
      change. *)
  Lemma elem_absorb_dep_cpos_own {iv: bool} {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α m
      y ζm q ξ tπ d g tid l :
    pctx_cpos Ke → ptr_valid_range l (syn_bsize 𝔄) →
    (∀ π, bpinned (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π)
      (bt_bytes (tπ π)) ∧ length (bt_bytes (tπ π)) = syn_bsize 𝔄) →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) tπ d g tid l -∗
    ∃ fbs tπ', ⌜∀ π, brel (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π)
        (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceGhost (pctx_get Ke y) ξ))) (syn_bsize 𝔄) π)
        (bt_bytes (tπ π)) (bt_bytes (tπ' π)) (bt_marks (tπ π)) (bt_marks (tπ' π))⌝ ∗
      ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid ∗
      (⧖((pctx_mode Ke m + S (pctx_depth Ke d)) `max` g) -∗
        ⟨π, π (uniq_prvar (pctx_get Ke y) ξ) = phantom_cell (pctx_get Ke y) fbs π⟩ -∗
        ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
          (pctx_pat Ke (lty_pat (UniqBlocked ty α)))
          (pctx_rfn Ke y ζm q (inl (PlaceGhost (pctx_get Ke y) ξ))) tπ' d g tid l).
  Proof.
    intros HK Hl Hpin. destruct (pctx_in_region Ke) eqn:Hr.
    - have HKf := pctx_cpos_region_fields Ke HK Hr.
      rewrite (pctx_fields_mode Ke m HKf) (pctx_fields_depth Ke d HKf).
      iIntros "N".
      iDestruct (elem_absorb_dep_own Ke ty α m y ζm q ξ tπ d g tid l HKf Hl with "N")
        as (fbs tπn Htr) "[G Cl]".
      iExists fbs, tπn. iFrame "G Cl". iPureIntro. intros π.
      destruct (Hpin π) as [Hpn Hlen]. destruct (Htr π) as [Hb Hmk]. rewrite Hb Hmk.
      destruct (elem_absorb_dep_bmask Ke y ζm q ξ l π HKf Hl) as [Hm Ho].
      rewrite Hm -(length_place_ghostb (pctx_get Ke y) ξ π); [|apply sized].
      apply brel_inserts; [exact Hpn|by rewrite length_prfn_bmask|].
      rewrite length_place_ghostb; [lia|apply sized].
    - have ? := pctx_cpos_noref Ke HK. have ? := pctx_cpos_swf_c Ke HK.
      iIntros "N".
      have Hsh : prfn_lshape (OfTy ty) (inl (PlaceIn (pctx_get Ke y))) by solve_lshape.
      have Hpmx : prfn_pmeta (inl (PlaceIn (pctx_get Ke y))) = syn_pmeta (pctx_get Ke y).
      { apply prfn_pmeta_syn_sized. apply sized. }
      have Hly : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
      iDestruct (ltype_obown_gplug_open Ke [] false (OfTy ty) m (lty_pat (OfTy ty)) _
        y ζm q tπ d g tid l Hsh Hpmx Hly with "N") as (tπh bkh) "(H & Fr & %Hlh)".
      iDestruct (bi.persistent_entails_r _ _ (pctx_cpos_frame_bk Ke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HK)
        with "Fr") as "[Fr ->]".
      iEval (rewrite (ltype_obownb_unfat (𝔄:=𝔇) [] false (pctx_hfat Ke false)); [|done]) in "H".
      iDestruct (ofty_phantom_dep_split (pctx_mode Ke m) ty α (pctx_get Ke y) tπh (pctx_depth Ke d) g tid _
        with "H") as (fbs) "[G Cl]".
      have Hpm' : prfn_pmeta (inl (PlaceGhost (pctx_get Ke y) ξ)) = prfn_pmeta (inl (PlaceIn (pctx_get Ke y)) : prfn 𝔇).
      { apply prfn_pmeta_eq_sized. apply sized. }
      iDestruct (pctx_obgown_change Ke [] _ _ m y ζm q
        (inl (PlaceIn (pctx_get Ke y))) (inl (PlaceGhost (pctx_get Ke y) ξ)) tπh
        (λ π, bt_leaf (PlaceGhostB (pctx_get Ke y) ξ π)) _ [] tπ _ _ tid l None
        eq_refl Hpm' Hpmx with "Fr") as (tπ') "(Fr & %Hb & %Hmk)".
      { split; [|apply hole_rpin_leaf]. left. intros π. rewrite !prfn_bmask_inl /=. split.
        - rewrite bover_some; [|by rewrite length_fit Hlh].
          rewrite Hlh. symmetry. apply fit_length. by rewrite /PlaceGhostB length_fit.
        - intros j b Hj. apply lookup_replicate in Hj as [? _]. discriminate. }
      { left. by apply pctx_cpos_uexcl. }
      iExists fbs, tπ'. iSplit.
      { iPureIntro. intros π. destruct (Hpin π) as [Hpn _]. rewrite (Hb π) (Hmk π) Hr.
        rewrite (pctx_cpos_bmask_irrel Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))
          (inl (PlaceGhost (pctx_get Ke y) ξ))) //. by apply brel_self. }
      iFrame "G". iIntros "#⧖ #Obs G".
      iDestruct ("Cl" $! ξ with "⧖ Obs G") as "H".
      iDestruct (pctx_cpos_frame_xh Ke _ _ _ _ _ _ _ _ _ _ _ _ _ (lty_xexcl (UniqBlocked ty α)) with "Fr") as "Fr";
        [done|].
      have Hsh' : prfn_lshape (UniqBlocked ty α) (inl (PlaceGhost (pctx_get Ke y) ξ)) by solve_lshape.
      have Hpmx' : prfn_pmeta (inl (PlaceGhost (pctx_get Ke y) ξ)) = syn_pmeta (pctx_get Ke (pctx_xset Ke y None)).
      { rewrite /= Hpm'. exact Hpmx. }
      iApply (ltype_obown_gplug_close Ke [] false (UniqBlocked ty α) m (lty_pat (UniqBlocked ty α))
        _ y ζm q _ [] tπ' _ _ tid l Hsh' Hpmx').
      rewrite Hpm'. iSplitR "Fr"; [|iExact "Fr"].
      rewrite (ltype_obownb_unfat (𝔄:=𝔇) [] false (pctx_hfat Ke false)); [|done].
      iExact "H".
  Qed.

  (** The focused slice place, whose element [k] has a borrowed column position [Ke], gives the
      ghost ownership of that position in the other elements (to be shared, at the mode and depth
      of the position) and has a new tree, at which it becomes the uniform slice place once
      variables [ξs] resolved to their values are given back. *)
  Lemma slice_absorb_dep_split_cpos_own {iv: bool} {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px
      m ζm ys q (ξs: list positive) tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    let k := px_len px 0 in
    pctx_cpos Ke → lty_colok false lt = true → length ξs = length ys →
    ptr_valid_range l (length ys * syn_bsize 𝔄) →
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ (fbss: list (list fbyte)) tπ', ⌜k < length ys⌝ ∗
      ⌜hole_cond None (lty_rfn (SliceAtLty lt px lt') ys ζm q)
        (lty_rfn (SliceLty lt') ys (col_entries (pctx_path Ke []) q k ξs ++ ζm) q) tπ tπ'⌝ ∗
      ([∗ list] j ↦ y ∈ ys, if decide (j = k) then emp else
        ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid) ∗
      (⧖((pctx_mode Ke m + S (pctx_depth Ke d)) `max` g) -∗
        ([∗ list] j ↦ y ∈ ys, if decide (j = k) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
          ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid) -∗
        ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
          (lty_rfn (SliceLty lt') ys (col_entries (pctx_path Ke []) q k ξs ++ ζm) q) tπ' d g tid l).
  Proof.
    intros lt lt' k HK Hc Hξl Hl. subst lt lt' k.
    have Hc' : lty_colok false (pctx_plug Ke (UniqBlocked ty α)) = true by eapply lty_colok_plug_cpos.
    set sz := syn_bsize 𝔄.
    set M := pctx_mode Ke m. set Dd := pctx_depth Ke d.
    set ζm' := col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm.
    set f := λ (j: nat) (x: ~~𝔄), if decide (j = px_len px 0)
      then lty_rfn (pctx_plug Ke (UniqBlocked ty α)) x ζm (fcode j ++ q)
      else lty_rfn (pctx_plug Ke (OfTy ty)) x ζm (fcode j ++ q).
    set f' := λ (j: nat) (x: ~~𝔄), lty_rfn (pctx_plug Ke (UniqBlocked ty α)) x ζm' (fcode j ++ q).
    cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "([_ %Hk] & %tπs & %Ht & B)". rewrite length_imap in Hk.
    rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ c: list fbyte * proph btree,
      ⌜∀ π, length (bt_bytes (tπj π)) = sz ∧
        brel (prfn_bmask (f j y) sz π) (prfn_bmask (f' j y) sz π)
          (bt_bytes (tπj π)) (bt_bytes (c.2 π)) (bt_marks (tπj π)) (bt_marks (c.2 π))⌝ ∗
      (if decide (j = px_len px 0) then emp else ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid) ∗
      (⧖((M + S Dd) `max` g) -∗
        (if decide (j = px_len px 0) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) c.1 π⟩ ∗
          ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid) -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
          (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (f' j y) c.2 d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)))%I
      with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj Hy _) "H".
      have Hj : j < length ys by eapply lookup_lt_Some.
      have Hlj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_shift _ _ _ _ Hl). nia. }
      have Hne : UIn ≠ UNone by done.
      rewrite /f /f'. destruct (decide (j = px_len px 0)) as [->|Hjk]; iEval (cbv iota) in "H".
      - iEval (rewrite (ltype_obownb_colok_o (iv:=iv) [] false false false (pctx_plug Ke (UniqBlocked ty α))
          m _ _ tπj d g tid _ Hc')) in "H".
        iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pin_pok_gen true (pctx_plug Ke (UniqBlocked ty α)) [] UIn
          false iv m _ _ tπj d g tid _ Hne (lty_colok_pok _ Hc') (lty_rok_rfn _ _ _ _)) with "H")
          as "[H %Hpin]".
        rewrite lty_rfn_absorb_dep_self.
        iEval (rewrite lty_rfn_plug lty_pat_plug) in "H".
        iDestruct (obown_plug_cpos_mode_le with "H") as "[$ H]"; [done|exact Hlj|].
        iExists ([], tπj). iSplit.
        { iPureIntro. intros π. destruct (Hpin π) as [Hbl Hbp].
          have Hlen : length (bt_bytes (tπj π)) = sz by apply (prfn_blen_sized _ _ sized) in Hbl.
          split; [done|]. apply brel_self.
          exact (lty_rfn_pinned _ Hc' y ζm (fcode _ ++ q) (tπj π) π Hbp sz). }
        iSplit; [done|]. iIntros "_ _". by rewrite lty_rfn_plug lty_pat_plug.
      - iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pin_pok_gen true (pctx_plug Ke (OfTy ty)) [] UIn
          false iv m _ _ tπj d g tid _ Hne (lty_colok_pok _ Hc) (lty_rok_rfn _ _ _ _)) with "H")
          as "[H %Hpin]".
        have [ξ Hξ] : is_Some (ξs !! j) by apply lookup_lt_is_Some_2; lia.
        rewrite (lty_rfn_absorb_dep_other Ke ty α ξs ζm q (px_len px 0) j ξ y Hjk Hξ).
        rewrite (list_lookup_total_correct _ _ _ Hξ).
        have Hp2 : ∀ π, bpinned (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y))))
            (syn_bsize 𝔄) π) (bt_bytes (tπj π)) ∧ length (bt_bytes (tπj π)) = syn_bsize 𝔄.
        { intros π. destruct (Hpin π) as [Hbl Hbp].
          have Hpn := lty_rfn_pinned _ Hc y ζm (fcode j ++ q) (tπj π) π Hbp sz.
          rewrite lty_rfn_plug in Hpn. split; [exact Hpn|].
          by apply (prfn_blen_sized _ _ sized) in Hbl. }
        iEval (rewrite lty_rfn_plug lty_pat_plug /=) in "H".
        iDestruct (obown_plug_cpos_mode_le with "H") as "[$ H]"; [done|exact Hlj|].
        iDestruct (elem_absorb_dep_cpos_own Ke ty α m y ζm (fcode j ++ q) ξ tπj d g tid _ HK Hlj Hp2 with "H")
          as (fbs tπn Htr) "[G Cl]".
        iExists (fbs, tπn). iSplit.
        { iPureIntro. intros π. split; [by destruct (Hp2 π)|]. simpl. rewrite lty_rfn_plug. exact (Htr π). }
        iFrame "G". iIntros "#⧖ [Obs G]". iEval (rewrite lty_pat_plug). by iApply ("Cl" with "⧖ Obs G"). }
    iDestruct (big_sepL2_sep with "B") as "[Pk B]".
    iDestruct (big_sepL2_length with "B") as %Hlts.
    destruct (lookup_lt_is_Some_2 ys (px_len px 0) Hk) as [y0 Hy0].
    destruct (lookup_lt_is_Some_2 tπs (px_len px 0)) as [t0 Ht0]; [lia|].
    iDestruct (big_sepL2_lookup with "Pk") as %Hk0; [exact Hy0|exact Ht0|].
    iSplit; [done|].
    iDestruct (big_sepL2_exist_l with "B") as (cs Hcl) "B".
    iDestruct (big_sepL2_sep with "B") as "[P B]".
    iDestruct (big_sepL2_sep with "B") as "[Gs Cls]".
    iDestruct (big_sepL2_pure_lookup _ (λ j y tπj, ∀ π, length (bt_bytes (tπj π)) = sz ∧
        brel (prfn_bmask (f j y) sz π) (prfn_bmask (f' j y) sz π)
          (bt_bytes (tπj π)) (bt_bytes ((cs !!! j).2 π)) (bt_marks (tπj π)) (bt_marks ((cs !!! j).2 π)))
      with "P") as %[Hlt Hrel].
    { intros j y tπj _ _. by iIntros "%". }
    iEval (rewrite big_sepL2_const_sepL_l) in "Gs". iDestruct "Gs" as "[_ Gs]".
    iExists ((λ c, c.1) <$> cs), (elems_tree ((λ c, c.2) <$> cs)).
    iSplit; [done|]. iSplit.
    { iPureIntro.
      have Hbr : ∀ π, brel (prfn_bmask (inr (imap f ys) : prfn (sliceₛ 𝔄)) (length (bt_bytes (tπ π))) π)
          (prfn_bmask (inr (imap f' ys) : prfn (sliceₛ 𝔄)) (length (bt_bytes (tπ π))) π)
          (bt_bytes (tπ π)) (bt_bytes (elems_tree ((λ c, c.2) <$> cs) π))
          (bt_marks (tπ π)) (bt_marks (elems_tree ((λ c, c.2) <$> cs) π)).
      { intros π. rewrite Ht.
        have Hn : length (bt_bytes (elems_tree tπs π)) = length (imap f ys) * sz.
        { rewrite /elems_tree /= (length_concat_const sz).
          - by rewrite !length_fmap length_imap Hlt.
          - apply Forall_lookup=> j B. rewrite !list_lookup_fmap.
            destruct (tπs !! j) as [tπj|] eqn:Htj; [|done]. intros [= <-].
            have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2; rewrite Hlt; eapply lookup_lt_Some.
            by apply (Hrel j y tπj Hy Htj π). }
        have Hn' : length (bt_bytes (elems_tree tπs π)) = length (imap f' ys) * sz by rewrite Hn !length_imap.
        rewrite !prfn_bmask_slice {1}Hn smask_concat Hn' smask_concat.
        rewrite /elems_tree !bt_marks_concat /=.
        apply (brel_concat _ _ _ _ _ _ sz); rewrite ?length_fmap ?length_imap; [lia..|].
        intros j B HB. rewrite !list_lookup_fmap in HB.
        destruct (tπs !! j) as [tπj|] eqn:Htj; [|done]. injection HB as <-.
        have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2; rewrite Hlt; eapply lookup_lt_Some.
        have [c Hc0] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
        destruct (Hrel j y tπj Hy Htj π) as [Hlen Hb].
        rewrite (list_lookup_total_correct _ _ _ Hc0) in Hb.
        erewrite (list_lookup_total_correct (_ <$> imap f ys) j); [|by rewrite list_lookup_fmap list_lookup_imap Hy].
        erewrite (list_lookup_total_correct (_ <$> imap f' ys) j); [|by rewrite list_lookup_fmap list_lookup_imap Hy].
        erewrite (list_lookup_total_correct (_ <$> (_ <$> tπs)) j); [|by rewrite !list_lookup_fmap Htj].
        erewrite (list_lookup_total_correct (_ <$> (_ <$> (_ <$> cs))) j); [|by rewrite !list_lookup_fmap Hc0].
        erewrite (list_lookup_total_correct (_ <$> (_ <$> (_ <$> cs))) j); [|by rewrite !list_lookup_fmap Hc0].
        simpl. have Hl' : length (bt_bytes (c.2 π)) = sz by rewrite (proj1 Hb) length_bover.
        rewrite !length_prfn_bmask !length_bt_marks Hl' Hlen. do 5 (split; [done|]). exact Hb. }
      split; [left; intros π; destruct (Hbr π) as (? & ? & ?); by split|].
      intros π. by destruct (Hbr π) as (? & ? & ?). }
    iFrame "Gs". iIntros "#⧖ Ins".
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, if decide (j = px_len px 0) then emp else
      ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (cs !!! j).1 π⟩ ∗
      ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid)%I with "[Ins]" as "Ins".
    { rewrite big_sepL2_const_sepL_l. iSplit; [done|]. iApply (big_sepL_impl with "Ins").
      iIntros "!>" (j y Hy) "H". have [c Hc0] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      by rewrite (list_lookup_total_correct ((λ c, c.1) <$> cs) j c.1) ?(list_lookup_total_correct _ _ _ Hc0) //
        list_lookup_fmap Hc0. }
    iDestruct (big_sepL2_sep_2 with "Ins Cls") as "N".
    iAssert ([∗ list] j ↦ y ∈ ys, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
      (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (f' j y) (((λ c, c.2) <$> cs) !!! j) d g tid
      (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[N]" as "N".
    { rewrite big_sepL2_const_sepL_l. iDestruct "N" as "[_ N]". iApply (big_sepL_impl with "N").
      iIntros "!>" (j y Hy) "[In Cl]". have [c Hc0] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      rewrite (list_lookup_total_correct ((λ c, c.2) <$> cs) j c.2); [|by rewrite list_lookup_fmap Hc0].
      rewrite (list_lookup_total_correct _ _ _ Hc0). by iApply ("Cl" with "⧖ In"). }
    iDestruct (big_sepL2_of_total (λ j y tπj, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
      (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (f' j y) tπj d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))
      ys ((λ c, c.2) <$> cs) with "N") as "N"; [by rewrite length_fmap|].
    iExists ((λ c, c.2) <$> cs). iSplit; [done|]. by rewrite big_sepL2_imap_l'.
  Qed.

  (** The conversion at a slice-typed hole in [Owned] mode ([pctx_ltail K = true]). *)
  Lemma vplace_conv_slice_absorb_dep_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_ltail K = true → pctx_cpos Ke → lty_colok false lt = true →
    vplace_conv_genmW K (SliceAtLty lt px lt') (SliceLty lt')
      (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True (ty_lft ty).
  Proof.
    intros lt lt' Htl HK Hc. subst lt lt'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (pctx_ltail_xseen K Htl)|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE Hdl [Hdh Hgh] Hvf Hvl)
      "#LFT #PROPH #UNIQ #TIME _ #Gk G #⧖D £ ⧗ H".
    have Hu := pctx_ltail_uend K Htl.
    have Hvt : pctx_vfat K = true by apply pctx_ltail_vfat.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty α)).
    set X' := SliceLty (pctx_plug Ke (UniqBlocked ty α)).
    set m := pctx_hmode K 0.
    have Hm : m ≤ D by have := pctx_hmode_le K 0; lia.
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok]. rewrite Hvt. rewrite Hvt in Hvf.
    rewrite (Hvf I).
    rewrite (ltype_bown_nonleaf false X) // (ltype_bown_nonleaf false X') //.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    iMod (proph_intro_uniq_list E ys (pctx_get Ke) with "PROPH") as (ξs Hξl) "Toks"; [solve_ndisj|].
    have Hvl' : ptr_valid_range lh (length ys * syn_bsize 𝔄) by exact Hvl.
    iDestruct (slice_absorb_dep_split_cpos_own Ke ty α px m ζm ys q ξs tπh dh gh tid lh HK Hc Hξl Hvl' with "H")
      as "[%Hk0 (%fbss & %tπ' & %Hk & %Hcond & Gs & Cl)]".
    set kb := pctx_mode Ke 0. set Dd := pctx_depth Ke dh.
    have HDd : Dd ≤ dh by rewrite /Dd (pctx_depth_sub Ke); lia.
    have HM : pctx_mode Ke m = m + kb by rewrite /kb (pctx_mode_add Ke m).
    set vars := imap (λ j y, uniq_prvar (pctx_get Ke y) (ξs !!! j)) ys.
    iDestruct (big_sepL_sep with "Toks") as "[Toks #Cs]".
    iAssert (1:+[vars])%I with "[Toks]" as "Toks"; [by rewrite /vars big_sepL_imap'|].
    iEval (rewrite -(Qp.div_2 1)) in "Toks". iDestruct "Toks" as "[Tk1 Tk2]".
    iModIntro. iSplit; [done|]. iExists ξs, vars, (1/2)%Qp, tπ'. iSplit; [done|].
    iSplitR.
    { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
    iSplit; [iPureIntro; intros ζl Hr; by apply prfn_rsv_absorb_dep_cpos|].
    iSplit; [iPureIntro; split; [exact Hcond|left; by apply pctx_ltail_uexcl]|].
    iFrame "Tk1". iIntros "Tk1".
    iAssert (1:+[vars])%I with "[Tk1 Tk2]" as "Tk".
    { iEval (rewrite -(Qp.div_2 1)). iSplitL "Tk1"; [iExact "Tk1"|iExact "Tk2"]. }
    iEval (rewrite /vars big_sepL_imap') in "Tk".
    (* The guard of the lifetime of the type, for the share. *)
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    (* The credits: a batch for the share, a batch for the laters of the ghost ownership (the
       mode [m] of the slice and the boxes above the column position), and the receipt of the
       depths of the new leaves. *)
    iDestruct (cumulative_time_receipt_mono (1 + (1 + D)) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep 1 (1 + D) with "⧗") as "[⧗1 ⧗r]".
    iDestruct (cumulative_time_receipt_sep 1 D with "⧗r") as "[⧗2 ⧗r]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖D") as "[_ £a]"; [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗2 ⧖D") as "[_ £b]"; [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗r ⧖D") as "#⧖'"; [solve_ndisj|].
    iAssert (⧖((pctx_mode Ke m + S Dd) `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖'"). rewrite HM /Dd (pctx_depth_sub Ke). lia. }
    iDestruct (lc_weaken (pctx_mode Ke m) with "£b") as "£m"; [rewrite HM /advance_credits; nia|].
    iAssert (▷^(pctx_mode Ke m) [∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      ty.(ty_gho_own) (pctx_get Ke y) Dd gh tid)%I with "[Gs]" as "Gs".
    { rewrite big_sepL_laterN. iApply (big_sepL_impl with "Gs"). iIntros "!>" (j y _) "H".
      case_decide; [iApply bi.laterN_intro; done|done]. }
    iMod (lc_fupd_elim_laterN _ _ (pctx_mode Ke m) with "£m [Gs]") as "Gs".
    { iNext. iExact "Gs". }
    set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
    iAssert ([∗ list] w ∈ omap id (imap f ys),
      proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
      1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)] ∗ ty.(ty_gho_own) (pctx_get Ke w.2) Dd gh tid)%I
      with "[Tk Gs]" as "W".
    { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
        proph_constr (uniq_prvar (pctx_get Ke y) (ξs !!! j)) (λ _, True%type) ∗
        1:[uniq_prvar (pctx_get Ke y) (ξs !!! j)] ∗ ty.(ty_gho_own) (pctx_get Ke y) Dd gh tid)%I
        (λ w, proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
        1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)] ∗ ty.(ty_gho_own) (pctx_get Ke w.2) Dd gh tid)%I).
      { intros j y. rewrite /f. by case_decide. }
      iCombine "Cs Tk Gs" as "L". rewrite -!big_sepL_sep.
      iApply (big_sepL_impl with "L"). iIntros "!>" (j y _) "(C & T & G)".
      case_decide; [done|]. iFrame. }
    iMod (share_resolve_list ty E (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, fbss !!! w.1)
      (λ w, ξs !!! w.1) Dd gh tid (fractional.half γh) D with "LFT PROPH Hty H2 £a W")
      as "[H2 W]"; [solve_ndisj|lia|lia|].
    iAssert ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
      ty.(ty_gho_own) (pctx_get Ke y) Dd gh tid)%I with "[W]" as "Ins".
    { iApply (big_sepL_omap_sel f _ (λ w, ty.(ty_gho_own) (pctx_get Ke w.2) Dd gh tid ∗
        ⟨π, π (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) = phantom_cell (pctx_get Ke w.2) (fbss !!! w.1) π⟩)%I);
        [|iExact "W"].
      intros j y. rewrite /f. case_decide; [done|]. simpl. by rewrite comm. }
    iAssert ⟨π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
      (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩%I as "#ObΦ".
    { iClear "Cs". iAssert ([∗ list] j ↦ y ∈ ys, ⟨π, j ≠ px_len px 0 →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩)%I with "[Ins]" as "Os".
      { iApply (big_sepL_impl with "Ins"). iIntros "!>" (j y _) "H". case_decide as Hj.
        - iApply proph_obs_true=> π Hn. done.
        - iDestruct "H" as "[O _]". iApply (proph_obs_impl with "O")=> π -> _. done. }
      iDestruct (proph_obs_big_sepL with "Os") as "O". iApply (proph_obs_impl with "O")=> π Hall j y Hj Hy.
      by apply (Hall j y Hy). }
    iDestruct ("Cl" with "⧖h [Ins]") as "N".
    { iApply (big_sepL_impl with "Ins"). iIntros "!>" (j y _) "H". case_decide; [done|].
      iDestruct "H" as "[$ H]". by iApply bi.laterN_intro. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iFrame "N G ObΦ".
  Qed.

  (** The absorb at a slice-typed hole in [Owned] mode (the pointee of a box, [pctx_ltail]), for
      any leaf type: the other elements get a blocked leaf from which nothing was lent at the
      borrowed position [Ke] of the focused element (a column position: below struct fields and
      boxes), refined by a fresh variable each ([ξs !!! j]), resolved to the current value of the
      leaf (shared at a fresh lifetime, which needs the lifetime of the type alive) and reserved
      by the enclosing unique borrows; the blocking map gets their entries ([col_entries]). *)
  Lemma ghost_vplace_slice_absorb_dep_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K → pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L (ty_lft ty) →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof.
    intros lt lt' HK Hc Hh Htl Alv Alvt.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_cpos.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmW E L p K (SliceAtLty lt px lt') (SliceLty lt')
      +[] +[] -[] (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _, True) (λ _ _ _, True) True 0 (ty_lft ty))].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ ξs Hl Hπ. by apply Hpost.
    - exact Alv.
    - exact Alvt.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_absorb_cpos.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - intros ξs y ζm t Ht. rewrite blk_lookup_opt_app blk_lookup_opt_col_entries_from_out //.
      intros j _ _ ->. apply (Ht (pctx_path Ke [] ++ fcode j)). by rewrite -app_assoc.
    - by iIntros.
    - by apply vplace_conv_slice_absorb_dep_own.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_absorb_dep_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K → pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_absorb_dep_own. Qed.
End absorb_dep_box.
