(** * Shared payloads of enums at any variant inside the elements of a uniform slice place

The share-absorb of [slice_share_place.v] at the position [Kc] of the payload of the variant [j]
of the enums at a column position [Ke] of the elements ([SumAnyLty]): the focused element, whose
payload leaf at [Kc] is shared at [κ], is absorbed; the leaves at [Kc] of the other elements at
variant [j] are shared at [κ] too, in parallel; the elements at another variant are unchanged.
The value, the refinement and the blocking map do not change. Shared payloads may be in several
variants ([lty_colok] counts only unique-blocked leaves). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_enum_unblock.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_own place_sum place_sum_any slice_absorb_dep slice_share_place.
Set Default Proof Using "Type".

Section slice_enum_share.
  Context `{!typeG Σ}.

  Lemma lty_colok_sumany_set_r b {EL 𝔅l} (lts0: hlist lty 𝔅l) j (A: lty (𝔅l !!ₗ j)) :
    (lty_colok false (lts0 +!! j) = true → lty_colok false A = true) →
    (lty_has_ublk A = true → lty_has_ublk (lts0 +!! j) = true) →
    lty_colok b (SumAnyLty EL lts0) = true → lty_colok b (SumAnyLty EL (hlist_set lts0 j A)) = true.
  Proof.
    intros Hc Hu. rewrite -{1}(hlist_set_hlookup lts0 j). cbn [lty_colok].
    rewrite !hcmap_hlist_set !andb_true_iff !bool_decide_eq_true. intros [H1 H2]. split.
    - revert H1. by apply forallb_insert_mono.
    - etrans; [|exact H2]. by apply filter_true_insert_le.
  Qed.

  Section sumany_share.
    Context {𝔄 𝔇 𝔅l} (EL: enum_layout) (Ke: pctx (enumₛ EL 𝔅l) 𝔄) (lts: hlist lty 𝔅l)
      (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) (κ: lft).

    Local Notation lts' := (hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ))).
    Local Notation ltS := (pctx_plug Ke (SumAnyLty EL lts)).
    Local Notation ltS' := (pctx_plug Ke (SumAnyLty EL lts')).
    Local Notation Kf w := (pctx_app Ke (PSum EL (sumany_tyl lts) j w Kc)).

    Lemma lty_fold_sumany_share :
      lts +!! j = pctx_plug Kc (OfTy ty) → lty_fold (SumAnyLty EL lts') = lty_fold (SumAnyLty EL lts).
    Proof.
      intros Hj. cbn [lty_fold]. f_equal. rewrite hmap_hlist_set.
      rewrite (lty_fold_plug_eq' Kc (ShrBlocked (OfTy ty) κ) (OfTy ty)) // -Hj.
      have E : lty_fold (lts +!! j) = hmap (λ _ lt, lty_fold lt) lts +!! j by rewrite hmap_hlookup.
      rewrite E. apply hlist_set_hlookup.
    Qed.

    Lemma lty_rfn_share_absorb_sumany px xs ζm q :
      lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_rfn (SliceLty ltS') xs ζm q = lty_rfn (SliceAtLty ltS px ltS') xs ζm q.
    Proof.
      intros Hj. cbn [lty_rfn]. f_equal. apply imap_ext=> k x _. case_decide; [done|].
      rewrite !lty_rfn_plug. f_equal. destruct (pinj_cases (pctx_get Ke x)) as (i & a & ->).
      rewrite !lty_rfn_sumany_pinj. f_equal. destruct (decide (i = j)) as [->|Hij].
      - rewrite hlookup_hlist_set Hj !lty_rfn_plug. by cbn [lty_rfn].
      - by rewrite hlookup_hlist_set_ne.
    Qed.

    Lemma lty_colok_sumany_share b :
      pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok b (SumAnyLty EL lts) = true → lty_colok b (SumAnyLty EL lts') = true.
    Proof.
      intros HKc Hj. apply lty_colok_sumany_set_r.
      - rewrite Hj. intros Hc. apply (lty_colok_plug_cpos Kc false (OfTy ty)); [done|by intros ? ?|exact Hc].
      - rewrite Hj (lty_has_ublk_plug_eq Kc (ShrBlocked (OfTy ty) κ) (OfTy ty)) //.
    Qed.

    Local Notation M m := (pctx_mode Kc (pctx_mode Ke m)).
    Local Notation D d := (pctx_depth Kc (pctx_depth Ke d)).
    Local Notation SA1 px m d g tid k y t := (if decide (k = px_len px 0) then emp else
      match psum_proj j (pctx_get Ke y) with
      | Some a => ⌜pctx_mode Kc (pctx_mode Ke 0) ≤ d⌝ ∗
          (⌜ptr_valid_range t.1 (ty_bsize ty)⌝ ∗ bkfrz [] ty t.1 (pctx_get Kc a) t.2) ∗
          ▷^(M m) ty.(ty_gho_own) (pctx_get Kc a) (D d) g tid
      | None => emp end)%I.
    Local Notation SB1 px m d g tid k y t := (if decide (k = px_len px 0) then emp else
      match psum_proj j (pctx_get Ke y) with
      | Some a => shr_blocked_owned_bb [] (M m) ty κ (PlaceIn (pctx_get Kc a))
          (λ _, t.2) (D d) g tid t.1
      | None => emp end)%I.

    (** The focused slice place, whose element [k] has a shared-blocked leaf at [Kc] in the
        payload of variant [j], gives the bytes and the ghost ownership of that leaf in the other
        elements at variant [j], and becomes the uniform slice place once their shared-blocked
        leaves are given back. *)
    Lemma slice_share_absorb_split_sumany {iv: bool} `{!Sized 𝔄} `{!Sized 𝔇} px b m ζm ys q tπ d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts) = true → lty_colok b ltS' = true →
      ptr_valid_range l (length ys * syn_bsize 𝔄) →
      ltype_obownb [] false false false iv (SliceAtLty ltS px ltS') m (lty_pat (SliceAtLty ltS px ltS'))
        (lty_rfn (SliceAtLty ltS px ltS') ys ζm q) tπ d g tid l -∗
      ∃ ts: list (thin_ptr * list fbyte),
        ([∗ list] k ↦ y ∈ ys, SA1 px m d g tid k y (ts !!! k)) ∗
        (([∗ list] k ↦ y ∈ ys, SB1 px m d g tid k y (ts !!! k)) -∗
          ltype_obownb [] false false false iv (SliceLty ltS') m (lty_pat (SliceLty ltS'))
            (lty_rfn (SliceLty ltS') ys ζm q) tπ d g tid l).
    Proof.
      intros HK HKc Hj Hc0 Hc Hvl. cbn [ltype_obownb lty_pat lty_rfn].
      rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
      iIntros "([_ %Hk] & %tπs & %Ht & B)".
      rewrite !big_sepL2_imap_l'.
      have Hno : lty_no_open (pctx_plug Kc (OfTy ty)).
      { apply (lty_colok_no_open false). cbn [lty_colok] in Hc0. apply andb_true_iff in Hc0 as [Hc0 _].
        have := forallb_hcmap_hlookup (λ _ lt, lty_colok false lt) lts j Hc0. by rewrite /= Hj. }
      have Hc1 := lty_colok_sumany_share false HKc Hj Hc0.
      have Hno' : lty_no_open (pctx_plug Kc (ShrBlocked (OfTy ty) κ)).
      { apply (lty_colok_no_open false). cbn [lty_colok] in Hc1. apply andb_true_iff in Hc1 as [Hc1 _].
        have := forallb_hcmap_hlookup (λ _ lt, lty_colok false lt) lts' j Hc1. by rewrite /= hlookup_hlist_set. }
      have HKf : ∀ w, pctx_cposs (Kf w).
      { intros w. rewrite pctx_cposs_app /=. apply andb_True. split; by apply pctx_cpos_cposs. }
      iAssert ([∗ list] k ↦ y; tπj ∈ ys; tπs, ∃ t: thin_ptr * list fbyte,
        SA1 px m d g tid k y t ∗ (SB1 px m d g tid k y t -∗
          ltype_obownb [] true false false iv ltS' m (lty_pat ltS') (lty_rfn ltS' y ζm (fcode k ++ q))
            tπj d g tid (l +ₗ (k * syn_bsize 𝔄)%nat)))%I with "[B]" as "B".
      { iApply (big_sepL2_impl with "B"). iIntros "!>" (k y tπj Hy _) "H".
        have Hlk : ptr_valid_range (l +ₗ (k * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
        { apply (ptr_valid_range_shift _ _ _ _ Hvl). apply lookup_lt_Some in Hy.
          rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hy. }
        destruct (decide (k = px_len px 0)) as [->|Hkn].
        { rewrite (ltype_obownb_colok_o [] false false b) //. iExists inhabitant. iSplit; [done|].
          iIntros "_". iExact "H". }
        cbn beta iota.
        destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; last first.
        { iExists inhabitant. iSplit; [done|]. iIntros "_".
          iEval (rewrite (obown_sumany_set_other EL Ke j m lts (pctx_plug Kc (ShrBlocked (OfTy ty) κ))
            y ζm (fcode k ++ q) tπj d g tid _ HK Ea)) in "H". iExact "H". }
        iEval (rewrite (obown_sumany_at EL Ke lts j Kc m lts (OfTy ty) a y a ζm (fcode k ++ q) tπj d g tid _
          HK Hj Ea Hno)) in "H".
        iEval (cbn [lty_rfn]) in "H".
        iDestruct (obown_plug_cposs_split_same (Kf a) m (OfTy ty) (ShrBlocked (OfTy ty) κ) _ _ _
          y ζm (fcode k ++ q) tπj d g tid _
          (λ t, (⌜ptr_valid_range t.1 (ty_bsize ty)⌝ ∗ bkfrz [] ty t.1 (pctx_get Kc a) t.2) ∗
            ▷^(pctx_mode (Kf a) m) ty.(ty_gho_own) (pctx_get Kc a) (pctx_depth (Kf a) d) g tid)%I
          (λ t, shr_blocked_owned_bb [] (pctx_mode (Kf a) m) ty κ (PlaceIn (pctx_get Kc a))
            (λ _, (t: thin_ptr * list fbyte).2) (pctx_depth (Kf a) d) g tid t.1)%I
          with "[] H") as "[%Hm (%t & A & Cl)]"; [done|exact Hlk| |].
        { iIntros (iv' tπ' l' Hl') "H". iDestruct (ofty_share_split with "H") as (fbs) "[[B G] Cl]".
          iExists (l', fbs). iFrame "B G Cl". iPureIntro. by rewrite ty_bsize_eq. }
        rewrite pctx_mode_app /= in Hm. rewrite !pctx_mode_app !pctx_depth_app /=.
        iExists t. iFrame "A". iSplit; [done|]. iIntros "S". iDestruct ("Cl" with "S") as "H".
        rewrite (obown_sumany_at EL Ke lts j Kc m lts' (ShrBlocked (OfTy ty) κ) a y a ζm (fcode k ++ q) tπj d g tid _
          HK ltac:(by rewrite hlookup_hlist_set) Ea Hno').
        cbn [lty_rfn]. iExact "H". }
      iDestruct (big_sepL2_exist_l with "B") as (ts Htl) "B".
      iDestruct (big_sepL2_sep with "B") as "[As Cls]".
      iEval (rewrite big_sepL2_const_sepL_l) in "As". iDestruct "As" as "[%Hlt As]".
      iExists ts. iFrame "As". iIntros "Bs". iExists tπs. iSplit; [done|].
      rewrite big_sepL2_imap_l'.
      iAssert ([∗ list] k ↦ y; tπj ∈ ys; tπs, SB1 px m d g tid k y (ts !!! k))%I with "[Bs]" as "Bs".
      { rewrite big_sepL2_const_sepL_l. by iFrame. }
      iDestruct (big_sepL2_sep with "[$Bs $Cls]") as "B".
      iApply (big_sepL2_impl with "B"). iIntros "!>" (k y tπj _ _) "[S Cl]". by iApply "Cl".
    Qed.


    Lemma lty_num_receipts_share_absorb_sumany px e mm :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_num_receipts (SliceLty ltS') e mm ≤ lty_num_receipts (SliceAtLty ltS px ltS') e mm.
    Proof.
      intros HK HKc Hj. cbn [lty_num_receipts].
      have H1 := lty_ncol_plug_cpos_eq Ke (SumAnyLty EL lts') (SumAnyLty EL lts) e mm HK.
      have H2 := lty_num_receipts_plug_cpos_ge Ke (SumAnyLty EL lts') e mm HK.
      have H3 := lty_num_receipts_sumany_ge (EL:=EL) lts' j (pctx_ne Ke e mm) (pctx_nmm Ke e mm). rewrite hlookup_hlist_set in H3.
      have H4 := lty_num_receipts_plug_cpos_ge Kc (ShrBlocked (OfTy ty) κ) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) HKc.
      have H5 : lty_ncol (SumAnyLty EL lts') (pctx_ne Ke e mm) (pctx_nmm Ke e mm) + lty_ncol (pctx_plug Kc (OfTy ty)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) =
        lty_ncol (SumAnyLty EL lts) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) + lty_ncol (pctx_plug Kc (ShrBlocked (OfTy ty) κ)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm).
      { rewrite -Hj. cbn [lty_ncol].
        exact (hsum_hlist_set (λ _ lt, lty_ncol lt (pctx_ne Ke e mm) (pctx_nmm Ke e mm)) lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ))). }
      have H6 := lty_ncol_plug_cpos_eq Kc (ShrBlocked (OfTy ty) κ) (OfTy ty) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) HKc.
      simpl in H4, H6. lia.
    Qed.


    Local Notation fsel px := (λ (k: nat) (y: ~~𝔄), if decide (k = px_len px 0) then None
      else (λ a, (k, a)) <$> psum_proj j (pctx_get Ke y)).

    Lemma share_sel_split (ts: list (thin_ptr * list fbyte)) px m d g tid (ys: list (~~𝔄)) :
      ([∗ list] k ↦ y ∈ ys, SA1 px m d g tid k y (ts !!! k)) ⊣⊢
      [∗ list] w ∈ omap id (imap (fsel px) ys), ⌜pctx_mode Kc (pctx_mode Ke 0) ≤ d⌝ ∗
        (⌜ptr_valid_range (ts !!! w.1).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! w.1).1 (pctx_get Kc w.2) (ts !!! w.1).2) ∗
        ▷^(M m) ty.(ty_gho_own) (pctx_get Kc w.2) (D d) g tid.
    Proof.
      apply big_sepL_omap_sel. intros k y. case_decide; [done|]. by destruct (psum_proj j (pctx_get Ke y)).
    Qed.

    Lemma share_sel_back (ts: list (thin_ptr * list fbyte)) px m d g tid (ys: list (~~𝔄)) :
      ([∗ list] k ↦ y ∈ ys, SB1 px m d g tid k y (ts !!! k)) ⊣⊢
      [∗ list] w ∈ omap id (imap (fsel px) ys),
        shr_blocked_owned_bb [] (M m) ty κ (PlaceIn (pctx_get Kc w.2)) (λ _, (ts !!! w.1).2) (D d) g tid
          (ts !!! w.1).1.
    Proof.
      apply big_sepL_omap_sel. intros k y. case_decide; [done|]. by destruct (psum_proj j (pctx_get Ke y)).
    Qed.

    (** The share of the leaves (none if no other element is at variant [j]): in parallel for a
        [Copy] type, with one of the [c'] packages per leaf otherwise ([share_list_pkg]). *)
    Lemma share_sel_share `{!Sized 𝔇} E (ts: list (thin_ptr * list fbyte)) px m d g tid (ys: list (~~𝔄)) G
        Dp c' :
      lazyE ∪ ↑timeN ⊆ E → Timeless G →
      inhabited (Copy ty) ∨ length (omap id (imap (fsel px) ys)) ≤ c' → m + d ≤ 2 * Dp + 1 →
      llft_ctx -∗ time_ctx -∗ ⧖Dp -∗ κ ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £ (m + d) -∗
      ⧗(c' * (2 + Dp)) -∗
      ([∗ list] k ↦ y ∈ ys, SA1 px m d g tid k y (ts !!! k)) ={E}=∗
      G ∗ [∗ list] k ↦ y ∈ ys, SB1 px m d g tid k y (ts !!! k).
    Proof.
      iIntros (HE ? Hc Hmd) "#LFT #TIME #⧖ #Incl #Gκ G £ ⧗ As". rewrite share_sel_split share_sel_back.
      iDestruct (big_sepL_sep with "As") as "[Ps As]".
      destruct (omap id (imap (fsel px) ys)) as [|w0 ws] eqn:Ews; [by iFrame|].
      iDestruct "Ps" as "[%Hk _]".
      have Hle : M m + D d ≤ m + d.
      { have := pctx_mode_add Kc (pctx_mode Ke m). have := pctx_mode_add Kc (pctx_mode Ke 0).
        have := pctx_mode_add Ke m. have := pctx_depth_sub Kc (pctx_depth Ke d). have := pctx_depth_sub Ke d.
        lia. }
      iApply (share_list_pkg ty E κ (w0 :: ws) (λ w, pctx_get Kc w.2) (λ w, (ts !!! w.1).1) (λ w, (ts !!! w.1).2)
        (M m) (D d) g tid G Dp c' with "LFT TIME ⧖ Incl Gκ G [£] ⧗ As"); [done|exact sized|exact Hc|lia|].
      iApply (lc_weaken with "£"). lia.
    Qed.


    (** At the whole referent of a unique borrow: the node in the compound body of the borrow. *)
    Lemma vplace_conv_slice_share_absorb_sumany_uniq `{!Sized 𝔄} `{!Sized 𝔇} {𝔅} (K: pctx (sliceₛ 𝔄) 𝔅) κu
        px c' :
      pctx_uend K = Some κu → pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts) = true → lty_colok false ltS' = true →
      inhabited (Copy ty) ∨ max_usize ≤ c' →
      vplace_conv_genmWIPX K (SliceAtLty ltS px ltS') (SliceLty ltS')
        (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
        (λ _: plist (~~) [], True) (λ _ _ _, True) True κ (κ ⊑ ty_lft ty) c'.
    Proof.
      intros Hu HK HKc Hj Hc0 Hc Hcp.
      split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (proj2 (pctx_uend_xseen K κu Hu))|].
      iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl Hpmv)
        "#LFT #PROPH #UNIQ _ #Incl #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
      have Huok := lty_hok_uend K κu _ Hu Huk.
      set ys := pctx_get K x. set q := pctx_vpath K.
      set X := SliceAtLty ltS px ltS'. set X' := SliceLty ltS'.
      have Hf : lty_fold X' = lty_fold X.
      { rewrite /X /X'. cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by apply lty_fold_sumany_share. }
      have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_share_absorb_sumany.
      cbv beta.
      rewrite (pctx_kind_uniq K κu) // (pctx_uend_hinv K κu false Hu). cbn [hole_bown hole_ok].
      rewrite !ltype_own_gcp_uniq.
      have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
      rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] U]".
      iAssert (G &&{↑NllftG}&&> @[κu ⊓ ty_lft (lty_fold X)])%I as "#Gk'".
      { iApply (guards_transitive with "Gk").
        iApply llftl_incl_glb; (iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]);
          [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
      have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
      have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
      iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
        as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
      iAssert (fractional.half γh &&{↑NllftG}&&> @[κu])%I as "#Hκ".
      { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
        iApply llftl_intersect_incl_l. }
      iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
      { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
        iApply llftl_intersect_incl_r. }
      iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hα".
      { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
        iApply llftl_intersect_incl_r. }
      iMod (cpd_rebody_gen κu (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
        (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
        as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
      iDestruct (lc_split with "£") as "[£D £1]".
      iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
      iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
      rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
      iDestruct (slice_share_absorb_split_sumany px false 0 ζm ys q tπ0 dh gh tid lh with "N")
        as "(%ts & As & Cl)"; [done..|exact Hvl|].
      iMod (share_sel_share E ts px 0 dh gh tid ys (fractional.half γh) D c'
        with "LFT TIME ⧖D Incl Hα H2 [£D] ⧗x As") as "[H2 Ss]";
        [done|exact (share_absorb_case ty c' _ ys (length_omap_imap_le _ ys) (Hpmv (or_introl (mk_is_Some _ _ Hu))) Hcp)|lia| |].
      { iApply (lc_weaken with "£D"). lia. }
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
    Lemma vplace_conv_slice_share_absorb_sumany_own `{!Sized 𝔄} `{!Sized 𝔇} {𝔅} (K: pctx (sliceₛ 𝔄) 𝔅)
        `{!PctxVRoot K} px c' :
      pctx_ltail K = true → pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts) = true → lty_colok false ltS' = true →
      inhabited (Copy ty) ∨ max_usize ≤ c' →
      vplace_conv_genmWIPX K (SliceAtLty ltS px ltS') (SliceLty ltS')
        (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
        (λ _: plist (~~) [], True) (λ _ _ _, True) True κ (κ ⊑ ty_lft ty) c'.
    Proof.
      intros Htl HK HKc Hj Hc0 Hc Hcp.
      split; [intros ?; by apply hole_xokm_unseen, pctx_ltail_xseen|].
      iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE Hdl [Hdh Hgh] Hvf Hvl Hpmv)
        "#LFT #PROPH #UNIQ _ #Incl #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
      have Hu := pctx_ltail_uend K Htl.
      have Hvt : pctx_vfat K = true by apply pctx_ltail_vfat.
      set ys := pctx_get K x. set q := pctx_vpath K.
      set X := SliceAtLty ltS px ltS'. set X' := SliceLty ltS'.
      set m := pctx_hmode K 0.
      have Hm : m ≤ D by have := pctx_hmode_le K 0; lia.
      have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_share_absorb_sumany.
      cbv beta.
      rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok]. rewrite Hvt. rewrite Hvt in Hvf.
      rewrite (Hvf I).
      rewrite (ltype_bown_nonleaf false X) // (ltype_bown_nonleaf false X') //.
      iDestruct (slice_share_absorb_split_sumany px false m ζm ys q tπh dh gh tid lh with "H")
        as "(%ts & As & Cl)"; [done..|exact Hvl|].
      iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gα".
      { iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r. }
      (* The credits: [m] for the laters of the ghost ownership, a batch for the share. *)
      iDestruct (lc_weaken m with "£") as "£m"; [lia|].
      iDestruct (cumulative_time_receipt_mono 1 with "⧗") as "⧗"; [lia|].
      iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖D") as "[_ £a]"; [solve_ndisj|].
      iDestruct (lc_weaken dh with "£a") as "£d"; [rewrite /advance_credits; nia|].
      iMod (share_sel_share E ts px m dh gh tid ys G D c' with "LFT TIME ⧖D Incl Gα G [£m £d] ⧗x As")
        as "[G Ss]"; [done|exact (share_absorb_case ty c' _ ys (length_omap_imap_le _ ys) (Hpmv (or_intror Htl)) Hcp)|lia| |].
      { iApply lc_split. iFrame. }
      iDestruct ("Cl" with "Ss") as "N".
      iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
      iSplitR; [iApply proph_obs_true=> π; by rewrite Hr|].
      iSplit; [iPureIntro; intros ζl Hrs; by rewrite app_nil_r Hr|].
      iSplit; [iPureIntro; rewrite Hr; split; [apply hole_cond_same|left; by apply pctx_ltail_uexcl]|].
      iSplitR; [done|]. iIntros "_ !>". iFrame "G N". by iApply proph_obs_true.
    Qed.

  End sumany_share.

  (** The share-absorb at a component of an enum, with [c'] packages for the shares of the other
      elements (as [ghost_vplace_slice_share_absorb_pkg]). *)
  Lemma ghost_vplace_slice_share_absorb_sumany_pkg {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ px c' :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
    lts' = hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ)) →
    lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    inhabited (Copy ty) ∨ max_usize ≤ c' →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] (0 + c' + 2)
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HK HKc Hj -> Hc Hh Hfat Out Alv Alvκ Hcp. subst lt lt'.
    have Hc0 : lty_colok false (SumAnyLty EL lts) = true.
    { destruct (lty_colok_plug_cpos_hole Ke false _ HK Hc) as [[|] Hb]; exact Hb. }
    have Hc' : lty_colok false (pctx_plug Ke (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ))))) = true.
    { eapply lty_colok_plug_cpos; [done| |exact Hc]. intros b. by apply lty_colok_sumany_share. }
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmWIPX E L p K (SliceAtLty _ px _)
      (SliceLty _) +[] +[] -[] (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _, True) (λ _ _ _, True) True 0 κ (κ ⊑ ty_lft ty)%I c')].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ [] _ _. by destruct a.
    - iIntros "L E". iDestruct (Out with "L E") as "#Out". iModIntro.
      by iApply elctx_interp_ty_outlives_E.
    - exact Alv.
    - exact Alvκ.
    - cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. by apply lty_fold_sumany_share.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_share_absorb_sumany.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - done.
    - by iIntros.
    - destruct Hfat as [[κ0 Hu]|Ht].
      + by apply (vplace_conv_slice_share_absorb_sumany_uniq EL Ke lts j Kc ty κ K κ0).
      + by apply vplace_conv_slice_share_absorb_sumany_own.
    - by iIntros.
  Qed.

  (** The share-absorb at a component of an enum at any variant: the focused element [k] has the
      leaf at the position [Kc] (in the payload of variant [j] of its enum at [Ke]) shared at [κ];
      the same leaf of every other element at variant [j] is shared at [κ] too, the elements at
      another variant are unchanged, so the place becomes the uniform slice place with a
      shared-blocked component. The value, the refinement and the blocking map do not change. As
      [type_vplace_slice_share_absorb_instr]. *)
  Lemma ghost_vplace_slice_share_absorb_sumany {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) `{!Copy ty} κ px :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
    lts' = hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ)) →
    lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], post -[a]).
  Proof.
    intros. eapply (ghost_vplace_slice_share_absorb_sumany_pkg E L p K EL Ke lts lts' j Kc ty κ px 0); try done.
    left. by constructor.
  Qed.

  Lemma type_vplace_slice_share_absorb_sumany_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) `{!Copy ty} κ px :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
    lts' = hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ)) →
    lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_share_absorb_sumany. Qed.

  (** As [type_vplace_slice_share_absorb_sumany_instr], for a leaf of any type: as
      [type_vplace_slice_share_absorb_gen_instr]. *)
  Lemma type_vplace_slice_share_absorb_sumany_gen_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (SumAnyLty EL lts) in
    let lt' := pctx_plug Ke (SumAnyLty EL lts') in
    pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
    lts' = hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ)) →
    lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof.
    intros. apply typed_instr_of_ghost_skips.
    eapply (ghost_vplace_slice_share_absorb_sumany_pkg E L p K EL Ke lts lts' j Kc ty κ px max_usize); try done.
    by right.
  Qed.
End slice_enum_share.
