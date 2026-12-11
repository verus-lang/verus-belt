(** * Sums below unique borrows, and the access to a leaf

  Rules for places rooted at a value
  ([p ◁ₗ …], hence also owned places, [POwn n K]) whose context contains unique borrows
  ([PUniq], at any depth, interleaved with fields, owned pointers and sums).

  - [vplace_leaf_acc]: the access to a leaf [OfTy ty] at the hole of [K]: the access of
    [pctx_acc.v] (opening the enclosing borrows with the credits of the program step), and,
    if the hole is the whole referent of the innermost borrow, the opening of its body; it
    gives the bytes of the leaf ([cbytes]), the ownership of its value without laters, and a
    closer for a new value of the leaf (of the same type). It is the same-type case of the
    write access [wp_vplace_wacc] ([place_write.v]), used by the writes and the byte copies
    ([place_memcpy.v]).
  - [type_case_vplace_deep]: case analysis on a sum leaf, which reads its discriminant with
    [GetDiscr] (typed loads of the rest of its bytes); the leaf becomes the sum place
    [SumLty EL tyl i (OfTy (tyl +!! i))] in branch [i]; [type_fold_vplace_sum_deep_instr]
    folds it back.

  Assigning a variant below unique borrows is a typed [Store] of a variant value
  ([type_mk_variant_val_instr], [type_write_place_instr]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit uninit freeable_util place_sum place_puniq sum.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Access to a leaf below unique borrows *)

Section leaf_acc.
  Context `{!typeG Σ}.

  (** The closer of [vplace_leaf_acc]: a new value [y'] of the leaf at its frozen bytes [fb],
      with its cells and ownership, at new depths; the bytes [fb] are written into the
      records above the hole ([pctx_bset]). *)
  Definition vplace_leaf_closer {𝔅 𝔄} (K: pctx 𝔅 𝔄) (ty: type 𝔅) (x₀: ~~𝔄) (ζm: blk_map)
      (bss: list (bkend * list abyte)) (D: nat) (tid: thread_id) (v: val) (E: coPset) (G G': iProp Σ)
      : iProp Σ :=
    ∀ y' fb dh' gh' D', ⌜D ≤ D' ∧ dh' + pctx_dlev K ≤ D' ∧ gh' ≤ D'⌝ -∗
      ⧖D' -∗ G' -∗ pctx_vbptrs K (lty_size (OfTy ty)) x₀ bss -∗
      bytes_frz ty (pctx_vloc K (lty_size (OfTy ty)) x₀) y' fb -∗
      ty_gho_own ty y' dh' gh' tid ={E}=∗
      vroot_own (pctx_plug K (OfTy ty)) (pctx_vrfn K (pctx_bset K x₀ 0 fb) ζm (inl (PlaceIn y')))
        D' tid v ∗ G.

  (** The access to the leaf [OfTy ty] at the hole of [K] of a place rooted at a value (the
      first step of [K] is the root pointer), below any number of unique borrows, in both
      modes of the hole. The returned token [G'] guards the lifetime of the enclosing
      borrows; the pointer cells on the path are
      returned to compute the address ([wp_pctx_vbptrs]). The closer writes new bytes, so the
      unions of the byte region of the hole have no valid sibling of its field ([PctxUExcl K]). *)
  Lemma vplace_leaf_acc {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (ty: type 𝔅)
      x₀ ζm D tid v E (G: iProp Σ) :
    lty_wf (pctx_plug K (OfTy ty)) → Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_alft K]) -∗ G -∗
    £(3 * D + 5) -∗
    vroot_own (pctx_plug K (OfTy ty)) (pctx_vrfn K x₀ ζm (inl (PlaceIn (pctx_get K x₀)))) D tid v
      ={E}=∗
    ∃ (G': iProp Σ) dh gh bss, ⌜Timeless G'⌝ ∗ G' ∗
      ⌜v = MLitV (ptr_value (pctx_vrloc K (lty_size (OfTy ty)) x₀) (pctx_vrmeta K x₀))⌝ ∗
      ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D ∧ pctx_in K x₀⌝ ∗
      (G' &&{↑NllftG}&&> @[pctx_alft K]) ∗
      (∃ B, ⌜pctx_bagree K x₀ B⌝ ∗
        bytes_frz ty (pctx_vloc K (lty_size (OfTy ty)) x₀) (pctx_get K x₀) B) ∗
      ty_gho_own ty (pctx_get K x₀) dh gh tid ∗
      pctx_vbptrs K (lty_size (OfTy ty)) x₀ bss ∗
      vplace_leaf_closer K ty x₀ ζm bss D tid v E G G'.
  Proof.
    iIntros (Hwf ? HE) "#LFT #PROPH #UNIQ #Gu G £ Own".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 2)) with "£") as "[£a £]";
      [have := pctx_vacc_cred_le K D; nia|].
    iMod (vroot_xbacc K (OfTy ty) with "LFT PROPH UNIQ Gu G £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hag & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [done|done|by rewrite prfn_pmeta_inl|solve_lshape| |].
    { intros _ _. split; [done|]. left. split; [by apply sized|done]. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iAssert (G' &&{↑NllftG}&&> @[pctx_alft K])%I as "#G'u".
    { iApply (guards_transitive with "G'G Gu"). }
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - (* The hole is the whole referent of the innermost borrow: open its body. *)
      iEval (rewrite (pctx_kind_uniq K κ) //) in "H". iEval (rewrite /hole_bown) in "H".
      iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
      iDestruct "H" as (? idx -> _) "Body".
      iMod (fractional.frac_split_guard_in_half NllftG G' G' with "G' []")
        as (γ2) "[A [B [#Gh2 #Back2]]]"; [done|iApply guards_refl|].
      iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κ])%I as "#Aκ".
      { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
        by iApply pctx_alft_uend. }
      iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Aty".
      { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
        by iApply (pctx_alft_uincl_fold K _ (OfTy ty) with "UI"). }
      iMod (uniq_body_acc with "LFT UNIQ Aκ Body A") as "(Pl & ⧗1 & CloseB)"; [done|].
      iDestruct (lc_weaken 1 with "£") as "£1"; [lia|].
      iMod (lc_fupd_elim_later with "£1 Pl") as "Pl".
      iMod (uniq_payload_run with "Aty B Pl") as "(B & _ & Gho1 & Pt1)"; [done|].
      rewrite rbytes_sized. iEval (rewrite /cbytes bytes_own_frz) in "Pt1". iDestruct "Pt1" as (B) "Pt1".
      iAssert (∃ B, ⌜pctx_bagree K x₀ B⌝ ∗ bytes_frz ty (pctx_vloc K (lty_size (OfTy ty)) x₀) y B)%I
        with "[Pt1]" as "Pt1". { iExists B. iFrame "Pt1". iPureIntro. by eapply pctx_bagree_uend. }
      iModIntro. iExists (fractional.half γ2), dh, gh, bss. iSplit; [iPureIntro; apply _|].
      iFrame "B Gho1 Pt1 P". iSplit; [done|]. iSplit; [done|].
      iSplitR. { iApply (guards_transitive with "Gh2 G'u"). }
      iIntros (y' fb dh' gh' D' (? & ? & ?)) "#⧖ B P Pt Gho".
      iDestruct (bytes_frz_own with "Pt") as "Pt".
      iSpecialize ("CloseB" $! y' dh' gh' with "[%] [Pt Gho] ⧗1"); [apply syn_pmeta_eq_sized| |].
      { iNext. rewrite rbytes_sized. iFrame "Gho Pt".
        iApply (persistent_time_receipt_mono with "⧖"). lia. }
      iMod (fupd_mask_mono with "CloseB") as "[Body A]"; [done|].
      iMod (fupd_mask_mono with "(Back2 A B)") as "G'"; [done|].
      iMod ("Cl" $! (OfTy ty) (inl (PlaceIn y')) dh' gh' D' [] 1%Qp True%I (Some fb) tπh
        with "[//] [//] [//] [%] [%] [%] [//] [%] [//] [%] [//] [] ⧖ G' P [] [Body]") as "(Own & G & _)".
      { intros ??. apply prfn_rsv_in. }
      { by apply prfn_pmeta_eq_sized. }
      { apply lty_rok_in. }
      { lia. }
      { intros _. by left. }
      { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
      { done. }
      { iIntros "_ !>". iSplit; [|done]. iExists y', idx. iFrame. iPureIntro. split; [done|]. by rewrite syn_pmeta_sized. }
      by iFrame "G Own".
    - (* The hole is in [Owned] mode. *)
      iEval (rewrite (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
      iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
      have Hm := pctx_hmode_le K 0. set mh := pctx_hmode K 0.
      iEval (simpl) in "H". iDestruct "H" as (bπ Htπ ? fbs -> Hb) "[Pt1 Gho1]".
      iDestruct (bytes_frz_length with "Pt1") as %Hl0.
      iDestruct (lc_weaken mh with "£") as "£"; [lia|].
      iMod (lc_fupd_elim_laterN with "£ Gho1") as "Gho1".
      iAssert (∃ B, ⌜pctx_bagree K x₀ B⌝ ∗ bytes_frz ty (pctx_vloc K (lty_size (OfTy ty)) x₀) y B)%I
        with "[Pt1]" as "Pt1".
      { iExists fbs. iFrame "Pt1". iPureIntro. apply Hag; [intros k π; by rewrite prfn_bmask_inl|].
        intros π. by rewrite Htπ Hb. }
      iModIntro. iExists G', dh, gh, bss. iSplit; [done|]. iFrame "G' Gho1 Pt1 P".
      iSplit; [done|]. iSplit; [done|]. iSplitR; [done|].
      iIntros (y' fb dh' gh' D' (? & ? & ?)) "#⧖ G' P Pt Gho".
      iDestruct (bytes_frz_length with "Pt") as %Hl1.
      iMod ("Cl" $! (OfTy ty) (inl (PlaceIn y')) dh' gh' D' [] 1%Qp True%I (Some fb) (λ _, bt_leaf fb)
        with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖ G' P [] [Pt Gho]") as "(Own & G & _)".
      { intros ??. apply prfn_rsv_in. }
      { by apply prfn_pmeta_eq_sized. }
      { apply lty_rok_in. }
      { lia. }
      { split; [|by left]. split; [|apply hole_rpin_leaf]. left. intros π. rewrite prfn_breg_in Htπ Hb /=. split; [done|]. by rewrite Hl0 Hl1. }
      { intros _. by left. }
      { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
      { done. }
      { iIntros "_ !>". iSplit; [|done]. iExists (λ _, fb). iSplit; [done|]. iExists y', fb.
        iSplit; [done|]. iSplit; [done|]. iFrame "Pt". by iApply bi.laterN_intro. }
      by iFrame "G Own".
  Qed.
End leaf_acc.

(** * Sums below unique borrows *)

Section sum_deep.
  Context `{!typeG Σ}.

  (** Reading the discriminant of the leaf at the hole of [K] (a sum, below any number of
      unique borrows, in both modes of the hole): the leaf becomes the sum place at the
      variant [i] of its value (in [Uniq] mode, the body of the innermost borrow is
      switched to the node of the sum place, [cpd_unfold_uniq]), and the program continues
      with branch [i]. The first step (the address) gives the credits. *)
  Lemma type_case_vplace_deep {EL 𝔄l 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' → lctx_lft_alive E L (pctx_alft K) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ pctx_plug K (SumLty EL tyl i (OfTy (tyl +!! i))) +:: T) (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug K (OfTy (enum_ty EL tyl)) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr K p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof. 
    move=> -> Alv. iIntros "el".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C /=[Tp T] #Obs".
    destruct x as [x₀ ζm].
    rewrite /tctx_elt_interp.
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)". have Hdl := pctx_vroot_dlev K.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed. by eapply eval_path_closed. }
    destruct (to_xsum (pctx_get K x₀)) as [j a] eqn:Hj.
    have Hy: pctx_get K x₀ = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K x₀)) Hj. }
    try rewrite Hy.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind (GetDiscr _ (pctx_vexpr K p))%E.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "£ #⧖S". iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_alft K])%I as "#Hu".
    { iApply (guards_transitive with "Ghalf Alv"). }
    set lt' := SumLty EL tyl j (OfTy (tyl +!! j)).
    set r' := (prfn_sum j (inl (PlaceIn a)) : prfn (enumₛ EL 𝔄l)).
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "[£a £1]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc K (OfTy (enum_ty EL tyl)) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(%Hvf & _ & #BK) & H & P & #UI & Cl)"; [done|solve_ndisj|by rewrite prfn_pmeta_inl|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    set lK := pctx_vloc K (lty_size (OfTy (enum_ty EL tyl))) x₀.
    iAssert (G' &&{↑NllftG}&&> @[pctx_alft K])%I as "#G'u".
    { iApply (guards_transitive with "G'G Hu"). }
    (* The address of the hole. *)
    wp_bind (pctx_vexpr K p).
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs _ K (lty_size (OfTy (enum_ty EL tyl))) G' x₀ bss p True%I with "[G'] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    have Hf: lty_fold lt' = lty_fold (OfTy (enum_ty EL tyl)) by apply lty_fold_sum_ofty.
    have Hsz: lty_size lt' = lty_size (OfTy (enum_ty EL tyl)) by apply lty_size_sum_ofty.
    have Hr': ∀ ζl, prfn_rsv (lty_rfn (OfTy (enum_ty EL tyl)) (pctx_get K x₀) ζm (pctx_vpath K)) ζl →
      prfn_rsv r' (ζl ++ []).
    { intros ζl _. rewrite /r' prfn_rsv_sum. apply prfn_rsv_in. }
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - (* The whole referent of the innermost borrow: read the discriminant in its body, then switch
         the body to the sum place. *)
      iEval (rewrite (pctx_kind_uniq K κ) //) in "H". iSimpl in "H".
      iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl".
      iDestruct "H" as (? idx -> _) "Body". rewrite ?Hy.
      iMod (fractional.frac_split_guard_in_half NllftG G' G' with "G' []")
        as (γ2) "[A [B [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
      iAssert (G' &&{↑NllftG}&&> @[κ])%I as "#G'κ".
      { iApply (guards_transitive with "G'u"). by iApply pctx_alft_uend. }
      iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κ])%I as "#Aκ".
      { iApply (guards_transitive with "Gh2 G'κ"). }
      iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft (enum_ty EL tyl)])%I as "#Aty".
      { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
        by iApply (pctx_alft_uincl_fold K _ (OfTy (enum_ty EL tyl)) with "UI"). }
      iMod (uniq_body_acc with "LFT UNIQ Aκ Body A") as "(Pl & ⧗1 & CloseB)"; [solve_ndisj|].
      iMod (lc_fupd_elim_later with "£1 Pl") as "Pl".
      iMod (uniq_payload_run with "Aty B Pl") as "(B & #⧖' & Gho1 & Pt1)"; [solve_ndisj|].
      rewrite rbytes_sized. iApply (wp_get_discr_cbytes with "Pt1"). iIntros "Pt1".
      iEval (rewrite (cbytes_sum _ j (tyl +!! j))) in "Pt1". iDestruct "Pt1" as "(ERest & Pay)".
      iDestruct "ERest" as (b1 b2) "(B1 & B2 & %Hr & %Hal)".
      iSpecialize ("CloseB" $! (pinj j a) dh gh with "[%] [B1 B2 Pay Gho1] ⧗1"); [apply syn_pmeta_eq_sized| |].
      { iNext. iFrame "⧖' Gho1". rewrite rbytes_sized (cbytes_sum _ j (tyl +!! j)). by iFrame. }
      iMod (fupd_mask_mono with "CloseB") as "[Body A]"; [solve_ndisj|].
      iMod (fupd_mask_mono with "(Back2 A B)") as "G'"; [solve_ndisj|].
      iMod (cpd_unfold_uniq lt' κ (pctx_hξi K x₀) (pinj j a) r' dh gh tid lK
        with "LFT PROPH UNIQ G'κ G' [Body]") as "[Own G']";
        [done|done|done|by eexists| |intros t π; rewrite /r' /prfn_sum /= psum_all_off_pinj; apply prfn_bpins_t_in| |done|done| |solve_ndisj| |].
      { rewrite /r' prfn_rsv_sum. apply prfn_rsv_in. }
      { intros π. rewrite /r' prfn_den_sum /= prfn_den_in. by rewrite psum_map1_pinj. }
      { iIntros (d0 g0 fbs0) "[Gho Pt] !>". rewrite vbytes_frz_sized lty_fold_sum_ofty.
        rewrite (bytes_frz_sum_exact _ j (tyl +!! j)). iDestruct "Pt" as (b1' b2' fp ->) "[R Pt]".
        iExists _. iSplit; [iPureIntro; apply bt_agree_refl|].
        rewrite /= psum_proj_pinj /=. iExists b1', b2', (λ _, bt_leaf fp).
        iSplit; [iPureIntro; intros π; by rewrite bt_mid_leaf|]. iFrame "R".
        iExists (λ _, fp). iSplit; [done|].
        iExists a, fp. iSplit; [done|]. iSplit; [done|]. iFrame "Pt".
        by rewrite enum_gho_own_pinj. }
      { rewrite Hf /ltype_own /=. iExists _, idx. iFrame. iPureIntro. split; [done|]. by rewrite syn_pmeta_sized. }
      iMod ("Cl" $! lt' r' dh gh D [] 1%Qp True%I None tπh
        with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖ G' P [] [Own]") as "(Own & H1 & _)".
      { exact Hr'. }
      { by apply prfn_pmeta_eq_sized. }
      { rewrite /lt' /r' /prfn_sum /= psum_proj_pinj. by eexists. }
      { lia. }
      { done. }
      { by intros _. }
      { iRight. iApply pat_mix_of_ok. by iApply big_sepL_pat_ok_nil. }
      { done. }
      { iIntros "_ !>". by iFrame "Own". }
      iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|]. iModIntro.
      wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
      iDestruct (big_sepN_lookup _ _ j with "el") as "el".
      iApply ("el" $! _ ((x₀, ζm) -:: xl)
        with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
      { iApply proph_obs_impl; [|done]=>/= ?. by rewrite ?Hy to_xsum_pinj. }
      iFrame "T". iExists _. iSplit; [done|].
      iApply (vplace_own_close with "⧖ [⧗p]");
        [apply (lty_wf_plug_to K (OfTy (enum_ty EL tyl))); [|by rewrite lty_fold_sum_ofty|done];
         apply lty_wf_to_all=> s; by apply lty_wfg_unfold_sum|
         by rewrite (lty_vnrc_plug_eq K lt' (OfTy (enum_ty EL tyl)))|].
      rewrite ?Hy lty_rfn_sum_in. iExact "Own".
    - (* [Owned] mode. *)
      iEval (rewrite (pctx_kind_owned K) //) in "H". iSimpl in "H".
      iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
      set mh := pctx_hmode K 0.
      iDestruct "H" as (bπ Htπ ? fbs -> Hb) "[Pt1 Gho1]". rewrite ?Hy.
      iApply (wp_get_discr_frz with "BK Pt1"); [solve_ndisj|]. iIntros "Pt1".
      iDestruct (ofty_sum_bown (iv:=pctx_hinv K false) bkh mh tyl j a ζm (pctx_vpath K) with "[$Pt1 $Gho1]") as (tπh' Hb' Hm') "L1".
      iEval (rewrite lty_rfn_sum psum_proj_pinj) in "L1".
      iMod ("Cl" $! lt' r' dh gh D [] 1%Qp True%I None tπh'
        with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖ G' P [] [L1]") as "(Own & H1 & _)".
      { exact Hr'. }
      { by apply prfn_pmeta_eq_sized. }
      { rewrite /lt' /r' /prfn_sum /= psum_proj_pinj. by eexists. }
      { lia. }
      { apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Hb' Htπ Hb| |by apply pctx_tree.hole_rpin_nomarks].
        intros n' π. rewrite /r' /prfn_sum. cbn [prfn_bmask].
        by rewrite psum_at_off_pinj /bmask_at !prfn_bmask_inl list_inserts_replicate_none. }
      { by intros _. }
      { iRight. iApply pat_mix_of_ok. by iApply big_sepL_pat_ok_nil. }
      { done. }
      { iIntros "_ !>". iSplitL; [|done]. iExact "L1". }
      iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|]. iModIntro.
      wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
      iDestruct (big_sepN_lookup _ _ j with "el") as "el".
      iApply ("el" $! _ ((x₀, ζm) -:: xl)
        with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
      { iApply proph_obs_impl; [|done]=>/= ?. by rewrite ?Hy to_xsum_pinj. }
      iFrame "T". iExists _. iSplit; [done|].
      iApply (vplace_own_close with "⧖ [⧗p]");
        [apply (lty_wf_plug_to K (OfTy (enum_ty EL tyl))); [|by rewrite lty_fold_sum_ofty|done];
         apply lty_wf_to_all=> s; by apply lty_wfg_unfold_sum|
         by rewrite (lty_vnrc_plug_eq K lt' (OfTy (enum_ty EL tyl)))|].
      rewrite ?Hy lty_rfn_sum_in. iExact "Own".
  Qed.

  (** Folding back a sum place whose payload is the leaf of its variant (both modes). *)
  Lemma vplace_conv_sum_fold {EL 𝔄l 𝔄} (K: pctx (enumₛ EL 𝔄l) 𝔄) κx (tyl: typel 𝔄l) i :
    vplace_conv K κx (SumLty EL tyl i (OfTy (tyl +!! i))) (OfTy (enum_ty EL tyl)) (=).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - apply vplace_conv_of_uniq; [by eexists|].
      apply vplace_uconv_sized. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ £ _ H".
      iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
      iModIntro. iExists (pctx_get K x), [], 1%Qp. iSplit; [done|]. iSplit.
      { iPureIntro. intros ??. apply prfn_rsv_in. }
      iSplitR; [done|]. iIntros "_".
      rewrite (pctx_kind_uniq K κ) //. rewrite -(lty_fold_sum_ofty tyl i).
      iApply (cpd_fold_uniq (SumLty EL tyl i (OfTy (tyl +!! i))) with "LFT PROPH UNIQ [] [] G £ H");
        [done|done| |set_solver| |].
      + iIntros (x₀ bπ d' g' _) "N". rewrite lty_fold_sum_ofty lty_rfn_sum.
        destruct (psum_proj i (pctx_get K x)) as [y|] eqn:Ha; last first.
        { by iDestruct "N" as "[]". }
        apply psum_proj_Some in Ha. rewrite Ha.
        rewrite /= /sum_bnodeb psum_proj_pinj /=.
        iDestruct "N" as (b1 b2 bπ' _) "[R N]". iDestruct "N" as (bπl _ x' fp -> _) "[Pt Gho]".
        iModIntro. iExists ((inr <$> b1) ++ fp ++ (inr <$> b2)).
        rewrite vbytes_frz_sized enum_gho_own_pinj (bytes_frz_sum_exact _ i (tyl +!! i)).
        iFrame "Gho". iExists b1, b2, fp. by iFrame.
      + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend.
      + iApply (guards_transitive with "Gk").
        iApply llftl_incl_trans; [by iApply pctx_ulft_uend_fold_l|]. rewrite lty_fold_sum_ofty. iApply guards_refl.
    - apply vplace_conv_sized; [by intros _|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ _ _ G _ _ _ H".
      rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      iDestruct (sum_ofty_bown_rfn with "H") as (fbs Hb [y0 Hy]) "H".
      iModIntro. iExists (pctx_get K x), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Hb| |apply hole_rpin_leaf].
        intros n' π. rewrite prfn_bmask_inl lty_rfn_sum Hy psum_proj_pinj /prfn_sum. cbn [prfn_bmask].
        by rewrite psum_at_off_pinj /bmask_at prfn_bmask_inl list_inserts_replicate_none. }
      iSplitR; [done|]. iIntros "_ !>". by iFrame.
  Qed.

  Lemma type_fold_vplace_sum_deep_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) i :
    lctx_lft_alive E L (pctx_alft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SumLty EL tyl i (OfTy (tyl +!! i)))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (enum_ty EL tyl))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _ (=));
      [by apply lctx_lft_alive_static_r|by rewrite lty_fold_sum_ofty|by rewrite lty_size_sum_ofty|
       done|done|by apply pctx_hnsl_nslice|
       apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
       by intros ?? ->|apply vplace_conv_sum_fold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

End sum_deep.
