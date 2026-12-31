(** * The column unblock through boxes at the slice place of an array in a box, in [Owned] mode

The column unblock of [unblock_tctx_vplace_slice_col_cpos_own] ([slice_unblock_box.v]) at the
slice place [AsSliceLty n aty (SliceLty _)] of an array along the tail path of the root in
[Owned] mode ([Box<[(Box<u64>, u64); n]>] below a unique borrow: [pctx_ltail K]): the node of the
array is the node of its slice place with the padding of the array layout
([ltype_obown_asslice_sshape]), and its mask is that of the slice place ([prfn_bmask_asslice]).
The position [Ke] goes through a box ([pctx_in_region Ke = false]), so the bytes of the elements do
not change. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_box_arr slice_unblock_arr_own.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pctx_acc place_slice slice_uniq_place
  place_proj_cases slice_elem_place slice_box_place slice_unblock_place slice_unblock_own.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_box_arr_own.
  Context `{!typeG Σ}.

  (** After [κ], every element of the array gets the leaf at [Ke] back, at the denotation of the
      refinement of its blocked leaf (as [unblock_tctx_vplace_asslice_col_cpos]). *)
  Lemma unblock_tctx_vplace_asslice_col_cpos_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_cpos Ke → pctx_in_region Ke = false → pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
      (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs: list (~~𝔇 * list fbyte), length zs = n ∧
          x'.1 = pctx_set K x.1 (parray_set n (pctx_get K x.1)
            (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (array_to_list (pctx_get K x.1)) zs)) ∧
          ∀ j y z, array_to_list (pctx_get K x.1) !! j = Some y → zs !! j = Some z →
            vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
              (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hreg Hlt Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_ltail_uend K Hlt.
    set lt := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set lt' := SliceLty (pctx_plug Ke (OfTy ty)).
    set At := AsSliceLty n aty lt. set At' := AsSliceLty n aty lt'.
    have ? := pctx_cpos_noshr Ke HKe.
    have Hh : pctx_hnsl K by apply pctx_hnsl_nslice.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have HfoldS : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hfold : lty_fold At' = lty_fold At by done.
    have Hwf' : lty_wf (pctx_plug K At').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_concats_conv (PAsSlice n aty PHole) lt lt'); [exact HfoldS| |exact (lty_wf_plug K At Hwf)].
      intros s Hs. by apply (lty_wfg_slice_col_unblock_cpos _ Ke ty κ). }
    have Hnr : lty_vnrc (pctx_plug K At) = lty_vnrc (pctx_plug K At') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_cpos_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      rewrite pctx_cpos_ne //. simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    have Hhn': pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    set mh := pctx_hmode K 0. set ne := pctx_vne K.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †κ T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    (* The credits for the access: none below no unique borrow, otherwise from one receipt. *)
    iAssert (|={⊤}=> £(pctx_vacc_cred K D) ∗ ⧗1 ∗ ⧗(ne - 1))%I with "[⧗]" as ">(£a & ⧗b & ⧗e)".
    { destruct ne as [|ne'] eqn:Hne.
      - rewrite /pctx_vacc_cred (pctx_vne_ulfts K Hne). iMod lc_zero as "$". iFrame "⧗".
        iMod cumulative_time_receipt_0 as "$". done.
      - iDestruct (cumulative_time_receipt_sep 1 (S ne') with "⧗") as "[⧗a ⧗]".
        iDestruct (cumulative_time_receipt_sep 1 ne' with "⧗") as "[$ ⧗e]".
        iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖0") as "[_ £]";
          [solve_ndisj|].
        iModIntro. iSplitL "£".
        + iApply (lc_weaken with "£"). have := pctx_vacc_cred_le K D.
          rewrite /advance_credits. nia.
        + iApply (cumulative_time_receipt_mono with "⧗e"). lia. }
    have Hpm : prfn_pmeta (lty_rfn At (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K At Hwf). }
    iMod (vroot_xbacc_gen K At with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [done|done|solve_ndisj|exact Hpm|solve_lshape|..].
    { intros _ Hx. by rewrite (pctx_ltail_xseen K Hlt) in Hx. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "Hb".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    set v0 := pctx_get K x₀. set q := fcode 0 ++ pctx_vpath K. set ys := array_to_list v0.
    have Hlys : length ys = n by apply length_array_to_list.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size At) x₀) (length ys * syn_bsize 𝔄).
    { rewrite Hlys -syn_bsize_array. exact Hvl. }
    have Hmd : mh ≤ pctx_dlev K by have := pctx_hmode_le K 0; lia.
    iEval (cbn [hole_bown]) in "Hb".
    iEval (rewrite (ltype_bown_nonleaf_any false At) //) in "Hb".
    iEval (rewrite /At (ltype_obown_asslice_sshape n aty lt) //) in "Hb". iDestruct "Hb" as "[Hb Pad]".
    iDestruct (slice_col_unblock_cpos_own Ke mh ty κ ζm ys q tπh dh gh D tid _ HKe Hreg Hvl' with "†κ ⧖0 Hb")
      as "U".
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U")
      as "(H2 & %zs & %d' & %g' & %tπ' & %R' & (%Hl & %Hd' & %Hg' & %HR & %Hdd & %Hgg) & #⧖1 & Eqz & %Hsame & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    (* One receipt for the credits of the laters and of the share, the others for the depth. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]"; [solve_ndisj|].
    set ys' := zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs.
    set dd := pctx_depth Ke d'. set kb := pctx_mode Ke 0.
    have Hdd' : dd ≤ d' by rewrite /dd (pctx_depth_sub Ke); lia.
    iDestruct (lc_weaken ((mh + (kb `min` d')) + 1 + (dd + dd * (g' + 2) + (0 + (dd + 1) * (g' + 1)) + 1 + 1))
      with "£") as "[[£m £e] £s]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    iDestruct (slice_ofty_gho_split_cpos Ke mh ty ζm ys' with "Hb") as "(%Hk & Gs & Hb)"; [done|].
    iAssert (|={⊤}=> [∗ list] z ∈ ys', ty.(ty_gho_own) (pctx_get Ke z) dd g' tid)%I
      with "[Gs £m]" as ">Gs".
    { destruct Hk as [He|Hk].
      - iModIntro. rewrite He. done.
      - rewrite Nat.min_l; [|exact Hk]. rewrite (pctx_mode_add Ke mh) -/kb.
        iEval (rewrite -big_sepL_laterN) in "Gs". iApply (lc_fupd_elim_laterN with "£m Gs"). }
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) dd g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, ys !! j = Some y → zs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π = vπ z.1 π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n' ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n' G0 ys zs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π)
        (λ z π, vπ z.1 π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_wset // big_sepL_fmap. done. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_mono with "Gs"). iIntros (? ? ?) "G". by iApply bi.laterN_intro. }
    have Hly' : length ys' = n by rewrite /ys' length_zip_with Hl Nat.min_id.
    set v0' := parray_set n v0 ys'.
    have Hv0' : array_to_list v0' = ys' by rewrite array_to_list_parray parray_to_list_set.
    iCombine "Hb Pad" as "Hb".
    iEval (rewrite -Hv0' -(ltype_obown_asslice_sshape n aty lt') // -/At') in "Hb".
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (ne - 1 + S R').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! At' (lty_rfn At' v0' ζm (pctx_vpath K)) d' g' Dn [] 1%Qp True%I None tπ'
      with "[%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [] [Hb]") as "(Own & H1 & _)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. rewrite app_nil_r. subst At At'. cbn [lty_rfn]. rewrite !prfn_rsv_asslice; last first.
      { by rewrite length_imap. } { by rewrite length_imap Hv0'. }
      rewrite Hv0'. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ q)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      destruct (pctx_cpos_wset Ke y z.1 z.2 ζm (fcode j ++ q) (inl (PlaceIn z.1)) HKe) as [Hg Hrw].
      rewrite Hg Hrw pctx_cpos_rsv_bset //.
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_swf_c, pctx_cpos_swf_c| |first [done|intros ? ?; set_solver]|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ q)))). }
    { rewrite !lty_rfn_pmeta //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { split; [|left; by apply pctx_ltail_uexcl]. split.
      - right. split; [done|]. split.
        + intros π. by destruct (Hsame π).
        + intros π. rewrite !prfn_bmask_asslice Hv0'. subst lt lt'. by apply slice_bmask_col_cpos.
      - intros π. rewrite /hole_rpin_at (proj2 (Hsame π)). apply rmarks_keep_refl. }
    { intros Hx. by rewrite (pctx_ltail_xseen K Hlt) in Hx. }
    { iApply proph_obs_true=> π. done. }
    { iLeft. iPureIntro. subst At At' lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown]. rewrite (ltype_bown_nonleaf_any false At') //. }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K x₀ v0', ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      rewrite pctx_get_set // pctx_vrfn_set //. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Ho Hf] /=.
    split; [done|]. split; [|done]. exists zs. split; [lia|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.
End slice_box_arr_own.
