(** * The column unblock at the slice place of an array in a box, in [Owned] mode

The column unblock of [unblock_tctx_vplace_slice_col_own] ([slice_unblock_own.v]) at the slice
place [AsSliceLty n aty (SliceLty _)] of an array ([Box<[T; n]>] below a unique borrow, or the tail
of a struct there: [pctx_box_tail K]): the node of the array is the node of its slice place with
the padding of the array layout ([ltype_obown_asslice_sshape]), and its mask is that of the slice
place ([prfn_bmask_asslice]); the bytes recorded for the array in the box get the final bytes of
the blocked leaves ([vplace_acol_finb]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_unblock_own.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pbrel_nodes place_slice
  slice_unblock_place.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Section slice_unblock_arr_own.
  Context `{!typeG Σ}.

  (** The final bytes of the slice place of an array in a box whose column [Ke] is unblocked: as
      [vplace_col_finb], for the elements of the array (at the paths [fcode j ++ fcode 0 ++
      pctx_vpath K] of the slice place of the array). *)
  Definition vplace_acol_finb {𝔄 𝔅 𝔇} {n} (K: pctx (arrayₛ n 𝔄) 𝔅) (Ke: pctx 𝔇 𝔄) (x: ~~ (vplaceₛ 𝔅))
      : proph (list fbyte) := λ π,
    let fb := default [] (pctx_bget K (n * syn_bsize 𝔄) x.1) in
    concat (imap (λ j y,
      let c := list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) fb in
      match blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K)) with
      | PlaceIn _ => c
      | PlaceProph _ _ fbp => list_inserts (pctx_hole_offset Ke y) (fbp π) c
      end) (array_to_list (pctx_get K x.1))).

  Lemma prfn_bmask_asslice {𝔄} n `{!ArrayLen n} (aty: type 𝔄) (X: lty 𝔄) y ζm q N π :
    prfn_bmask (lty_rfn (AsSliceLty n aty (SliceLty X)) y ζm q) N π =
    prfn_bmask (lty_rfn (SliceLty X) (array_to_list y) ζm (fcode 0 ++ q)) N π.
  Proof.
    cbn [lty_rfn]. rewrite prfn_bmask_array; [|by rewrite ?length_imap length_array_to_list].
    by rewrite prfn_bmask_slice.
  Qed.

  Lemma ltype_bown_nonleaf_any {iv: bool} {o bk} c {𝔄} (lt: lty 𝔄) v :
    lty_fatb lt = false → ltype_obownb bk o c v iv lt = ltype_obownb bk o c false iv lt.
  Proof. destruct v; [apply ltype_bown_nonleaf|done]. Qed.

  (** The column unblock of [unblock_tctx_vplace_slice_col_own] at the slice place of an array:
      after [κ], every element of the array gets the leaf at [Ke] back, at the denotation of the
      refinement of its blocked leaf; the bytes recorded for the array in the box are those of
      [vplace_acol_finb]. *)
  Lemma unblock_tctx_vplace_asslice_col_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Ke → pctx_hnsl K → pctx_box_tail K = true →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
      (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ xs, length xs = n ∧
          x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_acol_finb K Ke x π)) (parray_set n (pctx_get K x.1)
            (zip_with (pctx_set Ke) (array_to_list (pctx_get K x.1)) xs)) ∧
          ∀ j y z, array_to_list (pctx_get K x.1) !! j = Some y → xs !! j = Some z →
            vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
              (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hh Hbw Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_box_tail_uend K Hbw.
    set lt := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set lt' := SliceLty (pctx_plug Ke (OfTy ty)).
    set At := AsSliceLty n aty lt. set At' := AsSliceLty n aty lt'.
    have ? := pctx_fields_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have HfoldS : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hfold : lty_fold At' = lty_fold At by done.
    have Hwf' : lty_wf (pctx_plug K At').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_concats_conv (PAsSlice n aty PHole) lt lt'); [exact HfoldS| |exact (lty_wf_plug K At Hwf)].
      intros s. by apply (lty_wfg_slice_col_unblock _ Ke ty κ). }
    have Hnr : lty_vnrc (pctx_plug K At) = lty_vnrc (pctx_plug K At') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      simpl. lia. }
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
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [done|done|solve_ndisj|exact Hpm|solve_lshape|..].
    { intros _ Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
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
    iDestruct (slice_col_unblock_own Ke mh ty κ ζm ys q tπh dh gh D tid _ HKe Hvl' with "†κ ⧖0 Hb") as "U".
    iMod (fupd_mask_mono with "U") as (cs tπs [Hcl Hlt] Ht Hcs) "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U")
      as "(H2 & %xs & %d' & %g' & %tπs' & %R' & (%Hl & %Hlt' & %Hd' & %Hg' & %HR & %Hdd & %Hgg) & #⧖1 & Eqz & %Hts & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    (* One receipt for the credits of the laters and of the share, the others for the depth. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]"; [solve_ndisj|].
    iDestruct (lc_weaken (mh + 1 + (d' + d' * (g' + 2) + (0 + (d' + 1) * (g' + 1)) + 1 + 1)) with "£")
      as "[[£m £e] £s]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    set ys' := zip_with (pctx_set Ke) ys xs.
    iDestruct (slice_ofty_gho_split Ke mh ty ζm ys' with "Hb") as "[Gs Hb]"; [done|].
    iEval (rewrite -big_sepL_laterN) in "Gs". iMod (lc_fupd_elim_laterN with "£m Gs") as "Gs".
    set Fj := λ (j: nat) (y: ~~𝔄) (π: proph_asn),
      (place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π, (cs !!! j).1 π).
    set Vj := λ (j: nat) (z: ~~𝔇) (π: proph_asn), (vπ z π, (cs !!! j).2).
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) d' g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, ys !! j = Some y → xs !! j = Some z → Fj j y π = Vj j z π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n' ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded_i ⊤ (↑NllftG) n' G0 ys xs Fj Vj with "Gt £ Eqz [Ws] G0");
        [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_set //. iApply (big_sepL_impl with "Ws").
      iIntros "!>" (j z _) "(%wπ & %Hd & Ow)". iExists (λ π, (wπ π, (cs !!! j).2)). iSplit.
      - iPureIntro. intros π π' Heq. simpl. by rewrite (Hd π π' Heq).
      - iApply (proph_obs_impl with "Ow")=> π Hπ. by rewrite /Vj Hπ. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_impl with "Gs"). iIntros "!>" (j z _) "G". by iApply bi.laterN_intro. }
    have Hly' : length ys' = n by rewrite /ys' length_zip_with Hl Nat.min_id.
    set v0' := parray_set n v0 ys'.
    have Hv0' : array_to_list v0' = ys' by rewrite array_to_list_parray parray_to_list_set.
    iCombine "Hb Pad" as "Hb".
    iEval (rewrite -Hv0' -(ltype_obown_asslice_sshape n aty lt') // -/At') in "Hb".
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (ne - 1 + S R').
    iCombine "⧖0 ⧖2" as "⧖D".
    (* The bytes recorded for the slice in the box, and the new ones. *)
    destruct (pctx_box_tail_bget K (n * syn_bsize 𝔄) x₀ Hbw) as [F HF].
    have Hlen : ∀ j tπj, tπs !! j = Some tπj → ∀ π, length (bt_bytes (tπj π)) = syn_bsize 𝔄.
    { intros j tπj Htj π. have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2; rewrite -Hlt; eapply lookup_lt_Some.
      have [c Hc] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      by destruct (Hcs j y tπj c Hy Htj Hc) as [_ Hc']; destruct (Hc' π) as (_ & _ & ?). }
    have Hnt : ∀ π, length (bt_bytes (tπh π)) = length ys * syn_bsize 𝔄.
    { intros π. rewrite Ht bt_bytes_elems_tree (length_concat_const (syn_bsize 𝔄)); [by rewrite length_fmap Hlt|].
      apply Forall_lookup=> j B. rewrite list_lookup_fmap. destruct (tπs !! j) as [tπj|] eqn:Htj; [|done].
      intros [= <-]. by apply (Hlen j tπj). }
    have Hbr : ∀ π, bt_bytes (tπh π) = prfn_breg (lty_rfn lt ys ζm q) F π ∧ bmark_ok (bt_marks (tπh π)) F.
    { intros π. have Hnt' : length (bt_bytes (tπh π)) = n * syn_bsize 𝔄 by rewrite Hnt Hlys.
      destruct (proj2 Hagr _ F π Hnt' HF) as [H1 H2]. split.
      - rewrite H1 /prfn_breg prfn_bmask_asslice //.
      - by rewrite (pctx_box_tail_bmk K _ Hbw) in H2. }
    set fb := concat (imap (λ j y, list_inserts (pctx_hole_offset Ke y) (cs !!! j).2
      (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F)) ys).
    have Hnew : ∀ π, bt_bytes (elems_tree tπs' π) = prfn_breg (lty_rfn lt' ys' ζm q) fb π ∧
        length fb = length (bt_bytes (tπh π)) ∧ bmark_ok (bt_marks (elems_tree tπs' π)) fb ∧
        ∀ j y tπj, ys !! j = Some y → tπs !! j = Some tπj →
          bt_bytes (tπj π) = bover (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q)
            (inl (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))))) (syn_bsize 𝔄) π)
            (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F).
    { intros π. exact (col_unblock_bytes Ke ty κ ζm q ys xs cs tπs tπs' tπh F _ π HKe Hvl' Hlt Hlt' Hl Ht
        Hlen Hts (proj1 (Hbr π)) (proj2 (Hbr π))). }
    iMod ("Cl" $! At' (lty_rfn At' v0' ζm (pctx_vpath K)) d' g' Dn [] 1%Qp True%I (Some fb) (elems_tree tπs')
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
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      revert Hr. apply pctx_rfn_rsv_mono.
      - by apply slice_unblock_place.pctx_fields_swf.
      - exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
          (pctx_path Ke (fcode j ++ q)))).
      - intros ζ Hζ. set_solver.
      - intros _. apply prfn_rsv_in. }
    { rewrite !lty_rfn_pmeta //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { split; [|left; by apply pctx_box_tail_uexcl]. split.
      - left. intros π. destruct (Hnew π) as (H1 & H2 & _). split; [|done].
        rewrite H1 /prfn_breg prfn_bmask_asslice Hv0' //.
      - intros π. by destruct (Hnew π) as (_ & _ & H3 & _). }
    { intros Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    { iApply proph_obs_true=> π. done. }
    { iLeft. iPureIntro. subst At At' lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown]. rewrite (ltype_bown_nonleaf_any false At') //. }
    have Hin' := pctx_in_bset K x₀ 0 fb Hin.
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K (pctx_xset K x₀ (Some fb)) v0', ζm) -:: xl').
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
    split; [done|]. split; [|done]. exists xs. split; [lia|]. split.
    - f_equal. rewrite /pctx_xset. f_equal. rewrite /vplace_acol_finb /= -/v0 -/ys HF /=. rewrite /fb.
      f_equal. apply imap_ext=> j y Hy.
      change (false :: replicate j true ++ false :: pctx_vpath K) with (fcode j ++ q).
      have Hj : j < length ys by eapply lookup_lt_Some.
      have [z Hz] : is_Some (xs !! j) by apply lookup_lt_is_Some_2; rewrite Hl; exact Hj.
      have [tπj Htj] : is_Some (tπs !! j) by apply lookup_lt_is_Some_2; rewrite Hlt; exact Hj.
      have [c Hc] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; exact Hj.
      rewrite (list_lookup_total_correct _ _ _ Hc).
      destruct (Hcs j y tπj c Hy Htj Hc) as [Hpin Hc'].
      have Hoj := Ho j y z Hy Hz. rewrite /Fj /Vj (list_lookup_total_correct _ _ _ Hc) in Hoj.
      injection Hoj as Hoj1 Hoj2.
      destruct (Hc' π) as (Hself & Hlc & Hlt0).
      destruct (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) as [y0|x0 f0 fb0] eqn:Hr.
      + (* Nothing was lent from the leaf: its bytes do not change. *)
        rewrite -Hoj2.
        have Hlj : ptr_valid_range (pctx_vloc K (lty_size At) x₀ +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
        { apply (ptr_valid_range_shift _ _ _ _ Hvl'). nia. }
        destruct (elem_bmask_leaf Ke y ζm (fcode j ++ q) (PlaceIn y0) _ π HKe Hlj) as [Hm _].
        destruct (Hnew π) as (_ & _ & _ & Hsl). specialize (Hsl j y tπj Hy Htj). rewrite Hr Hm /= in Hsl.
        rewrite Hsl in Hself.
        have Hlf : j * syn_bsize 𝔄 + syn_bsize 𝔄 ≤ length F.
        { destruct (Hbr π) as [Hb1 _]. rewrite -(prfn_breg_length (lty_rfn lt ys ζm q) F π) -Hb1 Hnt. nia. }
        have Hid : list_inserts (pctx_hole_offset Ke y) (c.1 π) (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F) =
          list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F.
        { apply (inserts_self_none _ _ (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y))))
            (syn_bsize 𝔄) π)).
          { by rewrite length_prfn_bmask length_list_slice_le. }
          rewrite Hlc. exact Hself. }
        by rewrite Hid.
      + try rewrite Hr in Hpin. by rewrite -Hoj2 (Hpin π).
    - intros j y z Hy Hz. have Hoj := Ho j y z Hy Hz. rewrite /Fj /Vj in Hoj. by injection Hoj as ? _.
  Qed.

End slice_unblock_arr_own.
