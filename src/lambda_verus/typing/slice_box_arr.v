(** * Boxes inside the elements of the slice place of an array

The column box unfold and fold of [slice_box_place.v] and the column unblock through boxes of
[slice_unblock_box.v] at the slice place [AsSliceLty n aty (SliceLty _)] of an array: the node of
the array is the node of its slice place with the padding of the array layout
([ltype_obown_asslice_sshape]); the element paths are below [fcode 0] of the array. At the end, the
same column unblock at the unsized tail of the referent of a unique borrow. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_unblock_box.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pctx_acc place_slice slice_uniq_place
  place_proj_cases slice_elem_place slice_box_place slice_unblock_place slice_unblock_own.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_box_arr.
  Context `{!typeG Σ}.

  (** ** The column box unfold and fold

      [vhole_conv_asslice_rfn] in the form of [vhole_convh]: in [Owned] mode the conversion of the
      slice place of the array is at the mode of the hole. *)
  Lemma vhole_convh_asslice_rfn {𝔅 𝔄 ℭl} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) (ty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄)) (Pm: nat → bkend → Prop)
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') = [] → lty_vxeq X X' →
    (∀ xl y ζm q, Q xl → P (pctx_get Ks (array_to_list y)) xl →
      rfn_conv (lty_rfn (AsSliceLty n ty (pctx_plug Ks X)) y ζm q)
        (lty_rfn (AsSliceLty n ty (pctx_plug Ks X')) y ζm q)) →
    (∀ xl, Q xl → ∀ bk iv E m ζm ys q tπ d g tid l, Pm m bk → P ys xl →
      ltype_obownb bk false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    Pm 0 [] → (pctx_uend K = None → ∀ bk, (pctx_vfat K → bk = []) → Pm (pctx_hmode K 0) bk) →
    vhole_convh K (AsSliceLty n ty (pctx_plug Ks X)) (AsSliceLty n ty (pctx_plug Ks X'))
      Q (λ y xl, P (pctx_get Ks (array_to_list y)) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hx Hr Hc HP0 HPh. split.
    - intros κ _. apply (uniq_hole_conv_asslice_rfn κ n ty Ks X X'); [done..|].
      intros xl Hq E ζm ys q tπ d g tid l _ Hy. by apply (Hc xl Hq [] false E 0).
    - intros Hu. split_and!; [done|done|apply lty_vxeq_asslice; [by apply lty_sshape_rpshape, lty_sshape_concats..|by apply (lty_vxeq_plug_concats Ks X X')]|].
      iIntros (xl Hq bk E ζm y q tπ d g tid l Hvf _ Hy) "_ H".
      iApply (asslice_concats_bconv n ty Ks X X' (λ ys, P ys xl) R (pctx_hmode K 0) E HKs HX HX'
        (λ ζm' ys q tπ d g tid l HPy, Hc xl Hq bk _ E _ ζm' ys q tπ d g tid l (HPh Hu bk Hvf) HPy) y ζm q tπ d g tid l Hy with "H").
  Qed.

  (** An element conversion by a ghost update at the slice place of an array, as
      [ghost_vplace_slice_elem_convU]. *)
  Lemma ghost_vplace_asslice_elem_convU {𝔅 𝔄} E L p P n `{!ArrayLen n} (ty: type 𝔅)
      (K: pctx (arrayₛ n 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_convU P lte lte' → P 0 [] → (pctx_uend K = None → ∀ bk, (pctx_vfat K → bk = []) → P (pctx_hmode K 0) bk) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (AsSliceLty n ty (SliceLty lte))) +[]
      (pctx_plug K (AsSliceLty n ty (SliceLty lte'))) +[] 2 (λ post '-[x], post -[x]).
  Proof.
    intros Hc HP0 HPh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & Hp' & _ & Hn & _).
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnh E L p K _ _ +[] +[] -[] (λ _, True) (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - intros e mm. cbn [lty_num_receipts]. apply Hn.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty PHole)); [done|]. apply pat_blk_slice_elem, Hp'.
    - by apply pctx_hnsl_nslice.
    - intros _ _. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty PHole));
        [by rewrite /= Hf|]. intros s'. by eapply lty_wfg_slice_elem_convU.
    - intros. apply rfn_conv_asslice; [done|done|]. by eapply rfn_conv_slice_elemU.
    - by iIntros.
    - apply (vhole_convh_asslice_rfn n K _ PHole _ _ P (λ _, True) (λ _ _, True));
        [done|done|done|by rewrite /= Hf|apply pat_blk_slice_elem, Hp'|(first [by eapply elem_convU_vxeq | hole_xok_solve | xexcl_solve | by eapply elem_convU_xexcl])| | |done|done].
      + intros. apply rfn_conv_asslice; [done|done|]. by eapply rfn_conv_slice_elemU.
      + iIntros (xl _ bk iv E' m ζm ys q tπ d g tid l HPm _) "H".
        iMod (slice_elem_convU_obown with "H") as "H"; [done|done|]. by iFrame.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_elem_convU_instr {𝔅 𝔄} E L I p P n `{!ArrayLen n} (ty: type 𝔅)
      (K: pctx (arrayₛ n 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (lte lte': lty 𝔅) :
    elem_convU P lte lte' → P 0 [] → (pctx_uend K = None → ∀ bk, (pctx_vfat K → bk = []) → P (pctx_hmode K 0) bk) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty lte))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty lte'))]) (λ post '-[x], post -[x]).
  Proof.
    intros Hc HP HPh Alv. have Hc' := Hc. destruct Hc' as (Hf & _ & _ & _ & Hn & _ & Hv & _).
    apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_elem_convU.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + intros e mm. cbn [lty_num_receipts]. apply Hn.
      + apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty PHole));
          [by rewrite /= Hf|]. intros s'. by eapply lty_wfg_slice_elem_convU.
      + intros y Hy _. apply (lty_vin_plug (PAsSlice n ty PHole)) in Hy as (Hk & Hy & Hfe).
        apply (lty_vin_plug (PAsSlice n ty PHole)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty PHole)); [exact Hfe|by rewrite /= Hf]].
        eapply Forall_impl; [exact Hy|]. exact Hv.
      + intros post x mask π Hp. split; [done|]. intros _. exact Hp.
  Qed.

  (** The boxes at a position [Ke] of every element of the slice place of an array unfolded at
      once, as [type_vplace_slice_unfold_own_at_instr]; and folded back. *)
  Lemma type_vplace_asslice_unfold_own_at_instr {𝔇 𝔅 𝔄} E L I p n `{!ArrayLen n} (aty: type 𝔅) m
      (Ke: pctx (boxₛ 𝔇) 𝔅) (K: pctx (arrayₛ n 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔇) :
    syn_sized 𝔇 ∨ syn_kind 𝔇 ≠ MKThin →
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (own_ty m ty)))) = [] →
    (pctx_uend K = None → pctx_hmode K 0 = 1%nat) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy (own_ty m ty)))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OwnPtrLty m (OfTy ty)))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hk HK Hp Hu Alv. apply (type_vplace_asslice_elem_convU_instr _ _ _ _ box_umode n aty K);
      [|by left| |done].
    - apply elem_convU_plug; [done|done|by apply elem_convU_box_unfold].
    - intros Hn bk _. right. by apply Hu.
  Qed.

  Lemma type_vplace_asslice_fold_own_at_instr {𝔇 𝔅 𝔄} E L I p n `{!ArrayLen n} (aty: type 𝔅) m
      (Ke: pctx (boxₛ 𝔇) 𝔅) (K: pctx (arrayₛ n 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔇) :
    pctx_fields Ke → pat_blk_lfts (lty_pat (pctx_plug Ke (OwnPtrLty m (OfTy ty)))) = [] →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OwnPtrLty m (OfTy ty)))))]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy (own_ty m ty)))))])
      (λ post '-[x], post -[x]).
  Proof.
    intros HK Hp Alv. apply (type_vplace_asslice_elem_conv_instr _ _ _ _ _ aty K); [|done].
    apply elem_conv_plug; [done|done|apply elem_conv_box_fold].
  Qed.

  (** ** The column unblock through boxes *)

  (** After [κ], every element of the array gets the leaf at the column position [Ke] (struct
      fields and pointees of boxes, [pctx_cpos]) back, at the denotation of the refinement of its
      blocked leaf; the boxes above the leaf record its final bytes ([pctx_wset]). *)
  Lemma unblock_tctx_vplace_asslice_col_cpos {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_cpos Ke → is_Some (pctx_uend K) →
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
    iIntros (HKe [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set Sl := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set Sl' := SliceLty (pctx_plug Ke (OfTy ty)).
    set lt := AsSliceLty n aty Sl. set lt' := AsSliceLty n aty Sl'.
    have ? := pctx_cpos_noshr Ke HKe.
    have Hh : pctx_hnsl K by apply pctx_hnsl_nslice.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have HfoldS : lty_fold Sl' = lty_fold Sl.
    { subst Sl Sl'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hfold : lty_fold lt' = lty_fold lt by done.
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_concats_conv (PAsSlice n aty PHole) Sl Sl'); [exact HfoldS| |exact (lty_wf_plug K lt Hwf)].
      intros s Hs. by apply (lty_wfg_slice_col_unblock_cpos _ Ke ty κ). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_cpos_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      rewrite pctx_cpos_ne //. simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    iDestruct (cumulative_time_receipt_sep 1 (pctx_vne K) with "⧗") as "[⧗1 ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1 + 1) with "£") as "[£a £e]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    have Hdl: pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hhm : pctx_hmode K 0 = 0 by apply (pctx_hmode_uend K κu).
    have Hdl1 : 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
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
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hcf : pctx_uvfat K = true by rewrite /pctx_uvfat Hu.
    have -> : bkh = [] by apply Hvf; rewrite Hcf.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm Hcf (ltype_bown_nonleaf false lt) //.
    set v0 := pctx_get K x₀. set q := pctx_vpath K. set ys := array_to_list v0.
    have Hlys : length ys = n by apply length_array_to_list.
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length ys * syn_bsize 𝔄).
    { rewrite Hlys -syn_bsize_array. exact Hvl. }
    iEval (rewrite /lt ltype_obown_asslice_sshape //) in "Hb". iDestruct "Hb" as "[Hb Pad]".
    iDestruct (slice_col_unblock_bown_cpos Ke 0 ty κ ζm ys (fcode 0 ++ q) _ dh gh tid _ HKe Hvl'
      with "†κ [] Hb") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U") as "(H2 & %zs & %d' & %g' & %tπ' & (%Hl & %Hd' & %Hg') & #⧖1 & Eqz & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* One receipt of the batch for the credits of the share and of the laters of the boxes, the
       others for the depth. *)
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (pctx_vne K - 1)) with "⧗e") as "⧗e"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗e") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    set ys' := zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs.
    set dd := pctx_depth Ke d'. set kb := pctx_mode Ke 0.
    have Hdd : dd ≤ d' by rewrite /dd (pctx_depth_sub Ke); lia.
    iDestruct (slice_ofty_gho_split_cpos Ke 0 ty ζm ys' with "Hb") as "(%Hk & Gs & Hb)"; [done|].
    iDestruct (lc_weaken ((dd + dd * (g' + 2) + (0 + (dd + 1) * (g' + 1)) + 1 + 1) + (kb `min` d'))
      with "£s") as "[£s £k]"; [rewrite /advance_credits; nia|].
    iAssert (|={⊤}=> [∗ list] z ∈ ys', ty.(ty_gho_own) (pctx_get Ke z) dd g' tid)%I
      with "[Gs £k]" as ">Gs".
    { destruct Hk as [He|Hk].
      - iModIntro. rewrite He. done.
      - rewrite Nat.min_l; [|exact Hk]. iEval (rewrite -big_sepL_laterN) in "Gs".
        iApply (lc_fupd_elim_laterN with "£k Gs"). }
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) dd g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, ys !! j = Some y → zs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ fcode 0 ++ q))) π = vπ z.1 π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n' ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n' G0 ys zs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ fcode 0 ++ q))) π)
        (λ z π, vπ z.1 π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_wset // big_sepL_fmap. done. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_mono with "Gs"). iIntros (? ? ?) "G". by iApply bi.laterN_intro. }
    have Hly' : length ys' = n by rewrite /ys' length_zip_with Hl Nat.min_id.
    set v0' := parray_set n v0 ys'.
    have Hv0' : array_to_list v0' = ys' by rewrite array_to_list_parray parray_to_list_set.
    iCombine "Hb Pad" as "Hb".
    iEval (rewrite -Hv0' -(ltype_obown_asslice_sshape n aty Sl') // -/lt') in "Hb".
    iEval (rewrite -(ltype_bown_nonleaf false lt') //) in "Hb".
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (pctx_vne K + (0 + S d') `max` g').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' v0' ζm q) d' g' Dn tπ'
      with "[%] [//] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn]. rewrite !prfn_rsv_asslice; last first.
      { by rewrite length_imap. } { by rewrite length_imap Hv0'. }
      rewrite Hv0'. subst Sl Sl'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ fcode 0 ++ q)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      destruct (pctx_cpos_wset Ke y z.1 z.2 ζm (fcode j ++ fcode 0 ++ q) (inl (PlaceIn z.1)) HKe) as [Hg Hrw].
      rewrite Hg Hrw pctx_cpos_rsv_bset //.
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_swf_c, pctx_cpos_swf_c| |done|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ fcode 0 ++ q)))). }
    { rewrite !lty_rfn_pmeta //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
    { iApply proph_obs_true=> π. done. }
    { iLeft. iPureIntro. subst lt lt' Sl Sl'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { rewrite ?Hcm ?Hcf. iExact "Hb". }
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

  (** ** At the unsized tail of the referent of a unique borrow

      The column unblock of [unblock_tctx_vplace_slice_col_tail] ([slice_unblock_own.v]) at a
      column position below boxes ([pctx_cpos Ke]), e.g. [*s.t[i].0] for [s: &mut S] with [struct S
      { a: u64, t: [(Box<u64>, u64)] }]: the boxes above the leaf record its final bytes
      ([pctx_wset]). *)
  Lemma unblock_tctx_vplace_slice_col_tail_cpos {𝔄 𝔉 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx 𝔉 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kt: pctx (sliceₛ 𝔄) 𝔉) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_cpos Ke → pctx_fat Kt true = true → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
      (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get Kt (pctx_get K x.1)) ∧
          x'.1 = pctx_set K x.1 (pctx_set Kt (pctx_get K x.1)
            (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get Kt (pctx_get K x.1)) zs)) ∧
          ∀ j y z, pctx_get Kt (pctx_get K x.1) !! j = Some y → zs !! j = Some z →
            vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
              (pctx_path Ke (fcode j ++ pctx_path Kt (pctx_vpath K)))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hft Hh [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set Sl := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set Sl' := SliceLty (pctx_plug Ke (OfTy ty)).
    set lt := pctx_plug Kt Sl. set lt' := pctx_plug Kt Sl'.
    have ? := pctx_cpos_noshr Ke HKe. have HtS := pctx_fat_noshr Kt Hft.
    have ? := pctx_fat_noref Kt Hft. have HtW := pctx_fat_swf Kt Hft.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have HfoldS : lty_fold Sl' = lty_fold Sl.
    { subst Sl Sl'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hfold : lty_fold lt' = lty_fold lt by apply lty_fold_plug_eq'.
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      have Hw := lty_wf_plug K lt Hwf.
      eapply (lty_wfg_plug_change Kt); [exact HfoldS|exact Hw|].
      apply (lty_wfg_slice_col_unblock_cpos _ Ke ty κ); [done|]. exact (lty_wfg_plug Kt _ Sl Hw). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { subst lt lt'. rewrite !lty_vnrc_plug !(lty_num_receipts_plug Kt).
      destruct (pctx_fat_ne Kt (pctx_vne K) (pctx_vnmm K) Hft) as [-> ->]. subst Sl Sl'. cbn [lty_num_receipts].
      have := lty_ncol_plug_cpos_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      rewrite pctx_cpos_ne //. simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    iDestruct (cumulative_time_receipt_sep 1 (pctx_vne K) with "⧗") as "[⧗1 ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1 + 1) with "£") as "[£a £e]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    have Hdl: pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hhm : pctx_hmode K 0 = 0 by apply (pctx_hmode_uend K κu).
    have Hdl1 : 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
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
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [by apply lty_is_cpd_plug_fat|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have -> : bkh = [] by apply Hvf; rewrite /pctx_uvfat Hu.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm.
    set v0 := pctx_get K x₀. set q := pctx_vpath K. set ys := pctx_get Kt v0. set qt := pctx_path Kt q.
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    iEval (rewrite /lt lty_rfn_plug lty_pat_plug) in "Hb".
    iDestruct (ltype_obown_gplug_open Kt with "Hb") as (tπh bkh') "(Hh & F & %Hlh)".
    { apply lty_rfn_lshape. } { apply lty_rfn_pmeta. by apply lty_sshape_pmok. } { exact Hvl. }
    iDestruct (pctx_fat_obgown_bk with "F") as %->; [done|].
    iEval (rewrite (pctx_fat_mode Kt 0 Hft) (pctx_fat_depth Kt dh Hft)) in "Hh".
    have Hvh := pctx_fat_valid Kt true (lty_size Sl) v0 _ Hft Hvl.
    iDestruct (slice_col_unblock_bown_cpos Ke 0 ty κ ζm ys qt _ dh gh tid _ HKe Hvh
      with "†κ [] Hh") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U") as "(H2 & %zs & %d' & %g' & %tπ' & (%Hl & %Hd' & %Hg') & #⧖1 & Eqz & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* One receipt of the batch for the credits of the share and of the laters of the boxes, the
       others for the depth. *)
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (pctx_vne K - 1)) with "⧗e") as "⧗e"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗e") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    set ys' := zip_with (λ y z, pctx_wset Ke y z.1 z.2) ys zs.
    set dd := pctx_depth Ke d'. set kb := pctx_mode Ke 0.
    have Hdd : dd ≤ d' by rewrite /dd (pctx_depth_sub Ke); lia.
    iDestruct (slice_ofty_gho_split_cpos Ke 0 ty ζm ys' with "Hb") as "(%Hk & Gs & Hb)"; [done|].
    iDestruct (lc_weaken ((dd + dd * (g' + 2) + (0 + (dd + 1) * (g' + 1)) + 1 + 1) + (kb `min` d'))
      with "£s") as "[£s £k]"; [rewrite /advance_credits; nia|].
    iAssert (|={⊤}=> [∗ list] z ∈ ys', ty.(ty_gho_own) (pctx_get Ke z) dd g' tid)%I
      with "[Gs £k]" as ">Gs".
    { destruct Hk as [He|Hk].
      - iModIntro. rewrite He. done.
      - rewrite Nat.min_l; [|exact Hk]. iEval (rewrite -big_sepL_laterN) in "Gs".
        iApply (lc_fupd_elim_laterN with "£k Gs"). }
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) dd g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, ys !! j = Some y → zs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ qt))) π = vπ z.1 π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 ys zs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ qt))) π)
        (λ z π, vπ z.1 π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_wset // big_sepL_fmap. done. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_mono with "Gs"). iIntros (? ? ?) "G". by iApply bi.laterN_intro. }
    (* The tail fields closed again, at the new tree of the slice. *)
    have Hpmr : prfn_pmeta (lty_rfn Sl' ys' ζm qt) = prfn_pmeta (lty_rfn Sl ys ζm qt).
    { rewrite !lty_rfn_pmeta; [|by apply lty_sshape_pmok..]. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    iDestruct (ltype_bown_len with "Hb") as %Hl1.
    { cbn [lty_rfn]. rewrite vbsize_wit_slice length_imap /ys' length_zip_with Hl Nat.min_id. exact Hvh. }
    iDestruct (pctx_obgown_change_fat Kt _ _ _ _ _ _ _ (lty_rfn Sl ys ζm qt) (lty_rfn Sl' ys' ζm qt)
      tπh tπ' with "F") as (tπr) "[F %Hlr]"; [done| |].
    { intros π. rewrite Hl1 Hlh. cbn [lty_rfn].
      rewrite vbsize_wit_slice length_imap /ys' length_zip_with Hl Nat.min_id. reflexivity. }
    iDestruct (pctx_obgown_depth_mono Kt _ _ _ _ _ _ _ _ _ _ _ _ _ _ d' g' with "F") as "F"; [lia|lia|].
    iEval (rewrite -Hpmr) in "F".
    iDestruct (ltype_obown_gplug_close Kt _ _ Sl' 0 _ (lty_rfn Sl' ys' ζm qt) v0 ζm q tπ' [] tπr d' g'
      with "[Hb F]") as "Hb".
    { apply lty_rfn_lshape. }
    { rewrite lty_rfn_pmeta; [|by apply lty_sshape_pmok]. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { rewrite (pctx_fat_mode Kt 0 Hft) (pctx_fat_depth Kt d' Hft). iFrame "Hb".
      rewrite (pctx_obgownb_xh Kt _ _ _ _ _ _ _ _ _ (lty_vxexcl Sl' (lty_rfn Sl' ys' ζm qt))
        (lty_vxexcl Sl (lty_rfn Sl (pctx_get Kt v0) ζm (pctx_path Kt q)))); [iFrame|].
      by apply pctx_fat_xseen. }
    set v0' := pctx_set Kt v0 ys'.
    have Hr' : lty_rfn lt' v0' ζm q = pctx_rfn Kt v0 ζm q (lty_rfn Sl' ys' ζm qt).
    { rewrite /lt' lty_rfn_plug /v0' pctx_get_set; [|by apply pctx_fat_in]. by rewrite pctx_rfn_set; [|apply pctx_fat_in]. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (pctx_vne K + (0 + S d') `max` g').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' v0' ζm q) d' g' Dn tπr
      with "[%] [%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { by apply lty_is_cpd_plug_fat. }
    { exact Hfold. }
    { intros ζl. rewrite Hr' /lt lty_rfn_plug -/v0 -/ys -/qt.
      apply pctx_rfn_rsv_mono; [by apply pctx_swf_c|exact (rshape_ok_fit _ _ (lty_rfn_lshape Sl ys ζm qt))|done|].
      subst Sl Sl'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ qt)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      destruct (pctx_cpos_wset Ke y z.1 z.2 ζm (fcode j ++ qt) (inl (PlaceIn z.1)) HKe) as [Hg Hrw].
      rewrite Hg Hrw pctx_cpos_rsv_bset //.
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_swf_c, pctx_cpos_swf_c| |done|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ qt)))). }
    { rewrite !lty_rfn_pmeta; [|by apply (lty_pmok_of_wf K lt Hwf)|by apply (lty_pmok_of_wf K lt' Hwf')].
      rewrite -(pctx_rpmeta_get Kt v0 (syn_pmeta ys)) //.
      rewrite -(pctx_rpmeta_get Kt v0' (syn_pmeta ys)); [by rewrite pctx_rpmeta_set_fat|].
      rewrite /v0' pctx_get_set; [|by apply pctx_fat_in]. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
    { iApply proph_obs_true=> π. rewrite Hr' /lt lty_rfn_plug -/v0 -/ys -/qt.
      apply pctx_rfn_sem_pmeta_fat; [done|]. rewrite !lty_rfn_sem_sshape //.
      rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro.
      have Hbl : pat_blk_lfts (lty_pat Sl') ⊆ pat_blk_lfts (lty_pat Sl).
      { subst Sl Sl'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct /= !app_nil_r !lty_pat_plug.
        apply pat_blk_lfts_plug_mono; set_solver. }
      have Hok : pat_okeys (lty_pat Sl') ⊆ pat_okeys (lty_pat Sl).
      { subst Sl Sl'. cbn [lty_pat]. rewrite !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
        rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
      rewrite /lt /lt' !lty_pat_plug. split; [by apply pat_blk_lfts_plug_mono|].
      rewrite (pat_okeys_plug Kt (lty_pat Sl')) // (pat_okeys_plug Kt (lty_pat Sl)) //. set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { rewrite Hr' /lt' lty_pat_plug Hcm. iExact "Hb". }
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
    split; [done|]. split; [|done]. exists zs. split; [done|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.
End slice_box_arr.
