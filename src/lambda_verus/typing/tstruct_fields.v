From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout gmb_cells.
From lrust.typing Require Export type struct own.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * The fields of structs whose last field is unsized, at their value-dependent bytes

(Without the slice types, so that the place files can use it.) The guarded bytes of a head field
and of the tail of a [gstruct_ty L true] at the zipper of a field step ([GPField L true lb K la]
of [lpath.v]; [design_docs/layout-meta-and-slices.md], §13.4). *)

Implicit Type 𝔄 𝔅 𝔗: syn_type.

(** ** Sub-values of value-dependent bytes

The forms of [bytes_frz_sub] and [bytes_grd_sub] at the value-dependent MiniRust types: a
field of a struct with an unsized tail, or its tail. *)
Section vbytes_sub.
  Context `{!typeG Σ}.

  Lemma vbytes_frz_sub {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅) l x x' fbs (o: nat) fv fv' :
    ty.(ty_fval) x = Some fv → ty'.(ty_fval) x' = Some fv' →
    fv_sub (ty_vmty ty x) (fv_top fv) o (ty_vmty ty' x') (fv_top fv') →
    vbytes_frz ty l x fbs -∗ vbytes_frz ty' (l +ₗ o) x' (list_slice o (ty_vsize ty' x') fbs) ∗
      (vbytes_frz ty' (l +ₗ o) x' (list_slice o (ty_vsize ty' x') fbs) -∗ vbytes_frz ty l x fbs).
  Proof.
    intros Hfv Hfv' Hsub. rewrite /vbytes_frz.
    iIntros "[%Hal (%R & %fv0 & Hfb & ((%Hlen & %fv1 & %Hfv1 & %Hrep) & %HR & %Hfv0) & C)]".
    rewrite Hfv in Hfv0 Hfv1. injection Hfv0 as <-. injection Hfv1 as <-.
    have Hb := fv_sub_bound _ _ _ _ _ Hsub (ty_vmty_wf ty x).
    destruct (fv_sub_aligned _ _ _ _ _ Hsub (ty_vmty_wf ty x)) as [Hao Haa].
    rewrite /ty_vsize in Hlen |- *.
    iEval (rewrite (gfbytes_slice l fbs o (mty_size (ty_vmty ty' x'))); [|lia]) in "Hfb".
    iDestruct "Hfb" as "(F1 & Fs & F2)".
    iDestruct (gcells_sub with "C") as "[Cs Cl]"; [done|].
    iSplitL "Fs Cs".
    - iSplit; [iPureIntro; by eapply thin_ptr_aligned_field|].
      iExists R, fv'. iFrame. iPureIntro. split_and!; [|done|done]. split.
      + rewrite /ty_vsize /list_slice length_take length_drop. lia.
      + exists fv'. split; [done|]. by eapply frepr_sub; [|done|done|apply ty_vmty_wf].
    - iIntros "[_ (%R' & %fv2 & Fs & (_ & _ & %Hfv2) & Cs)]". rewrite Hfv' in Hfv2.
      injection Hfv2 as <-. iSplit; [done|]. iExists R, fv.
      iEval (rewrite (gfbytes_slice l fbs o (mty_size (ty_vmty ty' x'))); [|lia]). iFrame "F1 Fs F2".
      iSplit; [iPureIntro; split_and!; [split; [done|by exists fv]|done|done]|].
      by iApply "Cl".
  Qed.

  Lemma vbytes_grd_sub {𝔄 𝔅} G E n (ty: type 𝔄) (ty': type 𝔅) l x x' (o: nat) :
    (ty_vvalid ty l x → ty_vvalid ty' (l +ₗ o) x') →
    (∀ fv, ty.(ty_fval) x = Some fv → ∃ fv', ty'.(ty_fval) x' = Some fv' ∧
      fv_sub (ty_vmty ty x) (fv_top fv) o (ty_vmty ty' x') (fv_top fv')) →
    vbytes_grd G E n ty l x -∗ vbytes_grd G E n ty' (l +ₗ o) x'.
  Proof.
    iIntros (Hv' Hsub) "(%Hv & %fbs & #G)". iSplit; [iPureIntro; by apply Hv'|].
    iExists (list_slice o (ty_vsize ty' x') fbs).
    iApply (guards_weaken_rhs_wand with "G"). iIntros "!> Fz".
    iDestruct "Fz" as "[%Hal (%R & %fv & Hfb & (%Hfb & %HR & %Hfv) & C)]".
    destruct (Hsub fv Hfv) as (fv' & Hfv' & Hs).
    iApply (vbytes_frz_sub with "[Hfb C]"); [done|done|done|]. iSplit; [done|]. iExists R, fv.
    by iFrame.
  Qed.
End vbytes_sub.

Section tstruct_fields.
  Context `{!typeG Σ}.

  (** The tail of a struct with a tail at a valid range is valid. *)
  Lemma tstruct_valid_tail {L 𝔄l 𝔗} (x: ~~(tstructₛ L (𝔄l ++ [𝔗]))) l :
    ptr_valid_range l (mty_size (syn_vmty x)) → lm_valid (syn_meta 𝔗).
  Proof.
    intros Hv. have Hd := tstruct_valid_nodyn x l Hv. apply lm_vmty_invalid_size in Hv.
    move: Hv. rewrite syn_meta_tstruct //. destruct (syn_sized 𝔗) eqn:Hs; [|done].
    intros _. rewrite /syn_sized in Hs. by destruct (syn_meta 𝔗).
  Qed.

  (** The same at the zipper of a field step ([GPField L true lb K la] of [lpath.v]): a head
      field ([𝔄la ≠ []]) and the tail ([𝔄la = []]), for a struct at a valid range. *)
  Lemma tstruct_vmty_hfield {𝔄lb 𝔄 𝔄la} L (x: ~~(gstructₛ L true (𝔄lb ++ 𝔄 :: 𝔄la))) l :
    𝔄la ≠ [] → ptr_valid_range l (mty_size (syn_vmty x)) → ∃ fs sz al, syn_vmty x = MTuple fs sz al ∧
      fs !! length 𝔄lb = Some (struct_goff L true (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb), syn_mty 𝔄).
  Proof.
    intros Hne Hv. destruct (exists_last Hne) as (𝔄m & 𝔗 & Heq).
    have E : 𝔄lb ++ 𝔄 :: 𝔄la = (𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗] by rewrite Heq -app_assoc.
    revert x Hv. rewrite E. intros x Hv. rewrite syn_vmty_tstruct; [|by eapply tstruct_valid_nodyn].
    eexists _, _, _. split; [done|].
    have Hlen : length (struct_hlay L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m)).(sl_offs) = length (𝔄lb ++ 𝔄 :: 𝔄m).
    { destruct (struct_hlay_wf L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m) (syn_mty_wf_list _)) as [Hl _].
      by rewrite Hl length_fmap. }
    have [o Ho] : is_Some ((struct_hlay L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m)).(sl_offs) !! length 𝔄lb).
    { apply lookup_lt_is_Some. rewrite Hlen length_app /=. lia. }
    rewrite /struct_goff tstruct_goffs_snoc lookup_app_l; [|rewrite Hlen length_app /=; lia].
    rewrite Ho /= lookup_zip_with !lookup_app_l; [|rewrite ?length_fmap ?Hlen length_app /=; lia..].
    by rewrite Ho /= list_lookup_fmap list_lookup_middle.
  Qed.

  Lemma tstruct_vmty_tfield {𝔄lb 𝔄} L (x: ~~(gstructₛ L true (𝔄lb ++ [𝔄]))) l :
    ptr_valid_range l (mty_size (syn_vmty x)) → ∃ fs sz al, syn_vmty x = MTuple fs sz al ∧
      fs !! length 𝔄lb = Some (struct_goff L true (𝔄lb ++ [𝔄]) (syn_pmeta x) (length 𝔄lb), syn_vmty (plast x)).
  Proof.
    intros Hv. have Hd := tstruct_valid_nodyn x l Hv.
    rewrite syn_vmty_tstruct //. eexists _, _, _. split; [done|].
    have Hlen : length (struct_hlay L (syn_mty <$> 𝔄lb)).(sl_offs) = length 𝔄lb.
    { destruct (struct_hlay_wf L (syn_mty <$> 𝔄lb) (syn_mty_wf_list _)) as [Hl _].
      by rewrite Hl length_fmap. }
    rewrite /struct_goff tstruct_goffs_snoc lookup_zip_with !lookup_app_r;
      [|by rewrite ?length_fmap ?Hlen..].
    rewrite (syn_pmeta_tstruct x) ?length_fmap Hlen !Nat.sub_diag /=. by rewrite tail_align_vmty.
  Qed.

  Lemma gstruct_fval_field {𝔄lb 𝔄 𝔄la} L u (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) fv :
    syn_fval x = Some fv → ∃ fvs fv', fv = FVTuple fvs ∧ fvs !! length 𝔄lb = Some fv' ∧
      syn_fval (phd (psepr x)) = Some fv'.
  Proof.
    change (syn_fval (𝔄:=gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) x) with
      (FVTuple <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) x))).
    intros (fvs & Hfvs & ->)%fmap_Some. apply mapM_Some in Hfvs.
    have Hk := plist_to_list_pmap_mid (λ _ x0, syn_fval x0) x.
    destruct (Forall2_lookup_l _ _ _ _ _ Hfvs Hk) as (fv' & Hfv' & Hx). simpl in Hx.
    by exists fvs, fv'.
  Qed.

  (** A head field of a struct with an unsized tail is sized when the struct has a valid
      range (an unsized type has a size beyond any valid range, [ptr_valid_range_sized]). *)
  Lemma vbytes_grd_tstruct_hfield_sized {𝔄lb 𝔄 𝔄la} G E n L
      (ty: type (gstructₛ L true (𝔄lb ++ 𝔄 :: 𝔄la))) l x :
    𝔄la ≠ [] → vbytes_grd G E n ty l x -∗ ⌜Sized 𝔄⌝.
  Proof.
    iIntros (Hne) "[%Hv _]". iPureIntro.
    apply ty_vvalid_range in Hv. rewrite /ty_vsize -ty_vmty_eq in Hv.
    destruct (tstruct_vmty_hfield L x l Hne Hv) as (fs & sz & al & Hm & Hf).
    have Hwf := syn_vmty_wf x. rewrite Hm in Hwf. apply mty_wf_tuple_inv in Hwf as (_ & Hb & _).
    have Hle := Forall_lookup_1 _ _ _ _ Hb Hf. rewrite Hm in Hv.
    apply (ptr_valid_range_Sized (l +ₗ struct_goff L true (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb))).
    eapply ptr_valid_range_shift; [exact Hv|]. exact Hle.
  Qed.

  Lemma vbytes_grd_tstruct_hfield {𝔄lb 𝔄 𝔄la} `{!Sized 𝔄} G E n L
      (ty: type (gstructₛ L true (𝔄lb ++ 𝔄 :: 𝔄la))) (tyf: type 𝔄) l x :
    𝔄la ≠ [] → vbytes_grd G E n ty l x -∗
    bytes_grd G E n tyf (l +ₗ struct_goff L true (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (phd (psepr x)).
  Proof.
    iIntros (Hne) "B". rewrite -vbytes_grd_sized.
    iDestruct (vbytes_grd_valid with "B") as %Hv0%ty_vvalid_range.
    rewrite /ty_vsize -ty_vmty_eq in Hv0.
    destruct (tstruct_vmty_hfield L x l Hne Hv0) as (fs & sz & al & Hm & Hf).
    iApply (vbytes_grd_sub with "B").
    - intros Hv%ty_vvalid_range. rewrite ty_vvalid_sized. eapply ptr_valid_range_shift; [done|].
      have Hwf := syn_vmty_wf x. rewrite Hm in Hwf. apply mty_wf_tuple_inv in Hwf as (_ & Hb & _).
      have := Forall_lookup_1 _ _ _ _ Hb Hf. rewrite /ty_vsize -ty_vmty_eq Hm ty_bsize_eq /=. intros Hle; exact Hle.
    - intros fv Hfv. rewrite -ty_fval_eq in Hfv.
      destruct (gstruct_fval_field L true x fv Hfv) as (fvs & fv' & -> & Hfvs & Hfv').
      exists fv'. rewrite -!ty_fval_eq -!ty_vmty_eq Hm syn_vmty_sized //. split; [done|].
      rewrite (syn_fval_top _ fv' _ Hfv'); [|by rewrite syn_kind_sized].
      rewrite -(Nat.add_0_r (struct_goff _ _ _ _ _)).
      by apply (fv_sub_field _ _ _ _ (length 𝔄lb) _ (syn_mty 𝔄) fv'); [| |constructor].
  Qed.

  Lemma vbytes_grd_tstruct_tfield {𝔄lb 𝔄} G E n L
      (ty: type (gstructₛ L true (𝔄lb ++ [𝔄]))) (tyt: type 𝔄) l x :
    vbytes_grd G E n ty l x -∗
    vbytes_grd G E n tyt (l +ₗ struct_goff L true (𝔄lb ++ [𝔄]) (syn_pmeta x) (length 𝔄lb)) (plast x).
  Proof.
    iIntros "B". iDestruct (vbytes_grd_valid with "B") as %Hv0%ty_vvalid_range.
    rewrite /ty_vsize -ty_vmty_eq in Hv0.
    destruct (tstruct_vmty_tfield L x l Hv0) as (fs & sz & al & Hm & Hf).
    iApply (vbytes_grd_sub with "B").
    - intros Hv. have Hr := ty_vvalid_range _ _ _ Hv.
      have Hb' : ptr_valid_range (l +ₗ struct_goff L true (𝔄lb ++ [𝔄]) (syn_pmeta x) (length 𝔄lb))
          (ty_vsize tyt (plast x)).
      { eapply ptr_valid_range_shift; [done|].
        have Hwf := syn_vmty_wf x. rewrite Hm in Hwf. apply mty_wf_tuple_inv in Hwf as (_ & Hb & _).
        have := Forall_lookup_1 _ _ _ _ Hb Hf. rewrite /ty_vsize -!ty_vmty_eq Hm /=. lia. }
      rewrite /ty_vvalid in Hv |- *. rewrite syn_sized_tstruct in Hv.
      destruct (syn_sized 𝔄); [done|]. split; [done|]. destruct Hv as [_ Hp].
      by rewrite syn_pmeta_tstruct in Hp.
    - intros fv Hfv. rewrite -ty_fval_eq in Hfv.
      destruct (gstruct_fval_field L true x fv Hfv) as (fvs & fv' & -> & Hfvs & Hfv').
      exists fv'. rewrite -!ty_fval_eq -!ty_vmty_eq Hm. split; [done|].
      rewrite (syn_fval_top_valid _ fv' (tstruct_valid_nodyn x l Hv0) (tstruct_valid_tail x l Hv0) Hfv').
      rewrite -(Nat.add_0_r (struct_goff _ _ _ _ _)).
      by apply (fv_sub_field _ _ _ _ (length 𝔄lb) _ (syn_vmty (plast x)) fv'); [| |constructor].
  Qed.
End tstruct_fields.
