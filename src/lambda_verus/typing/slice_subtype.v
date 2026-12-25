From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout own freeable_util type_context value_ctx.
From lrust.typing Require Export type slice_ty slice shr_bor subtype.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Subtyping of slices and of shared references to slices

- [slice_mapₛ f]: the map of the elements of a slice; [syn_bincl_slice_map]: it preserves
  the (static) bytes of a slice of sized elements (there are none: a slice has no bytes at
  its static MiniRust type, [syn_fbytes_unsized]) as soon as [f] preserves those of the
  elements.
- [slice_subtype]: element-wise subtyping.
- [vbytes_grd_slice_map]: the value-dependent bytes of a slice (those of the array of its
  elements, [vbytes_grd_slice_array]) are preserved by [slice_mapₛ f], through
  [array_mapₛ n f] ([syn_bincl_array_map]).
- [shr_ty_slice_subtype]: [&shr{κ} [T]] is covariant in [T] (the subtyping of [&shr] of
  [typing/subtype.v], [shr_ty_subtype], takes sized referents). *)

Implicit Type 𝔄 𝔅: syn_type.

Program Definition slice_mapₛ {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : sliceₛ 𝔄 →ₛ sliceₛ 𝔅 := {|
  syn_type_morphism_fn := (λ xs: ~~(sliceₛ 𝔄), (~~!ₛ f) <$> xs : ~~(sliceₛ 𝔅));
  syn_type_morphism_proph_fn := (λ xs: sliceₛ 𝔄, (!ₛ f) <$> xs : sliceₛ 𝔅);
|}.
Next Obligation.
  intros 𝔄 𝔅 f xs π. simpl. rewrite -!list_fmap_compose. apply list_fmap_ext=> _ x _ /=.
  apply syn_type_morphism_commutes.
Qed.
Next Obligation.
  intros 𝔄 𝔅 f xs. simpl. f_equal. rewrite -list_fmap_compose. apply list_fmap_ext=> _ x _ /=.
  apply syn_type_morphism_ξl.
Qed.

Lemma syn_bsize_slice 𝔄 `{!Sized 𝔄} : syn_bsize (sliceₛ 𝔄) = mty_size (never_mty (syn_align 𝔄)).
Proof.
  rename select (Sized 𝔄) into Hs. move: Hs. rewrite /Sized /syn_sized /syn_bsize /syn_align /syn_mty /=.
  by destruct (syn_meta 𝔄).
Qed.

Lemma syn_pbytes_slice 𝔄 `{!Sized 𝔄} : syn_pbytes (sliceₛ 𝔄) = PBAny (syn_bsize (sliceₛ 𝔄)).
Proof.
  rename select (Sized 𝔄) into Hs. move: Hs. rewrite /Sized /syn_sized /syn_bsize /syn_pbytes /syn_mty /=.
  by destruct (syn_meta 𝔄).
Qed.

(** A slice has no bytes at its static MiniRust type, so [slice_mapₛ f] preserves them as
    soon as the alignments of the elements agree. *)
Lemma syn_bincl_slice_map {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} (f: 𝔄 →ₛ 𝔅) :
  syn_bincl f → syn_bincl (slice_mapₛ f).
Proof.
  intros Hb. have Ha := syn_bincl_align f Hb.
  have Hs : syn_bsize (sliceₛ 𝔄) = syn_bsize (sliceₛ 𝔅) by rewrite !syn_bsize_slice Ha.
  split; [done|]. split.
  { intros x R fbs. split; intros Hf; exfalso; (eapply syn_fbytes_unsized; [| |exact Hf]);
      [apply syn_sized_slice|by right|apply syn_sized_slice|by right]. }
  split.
  { intros x R fbs ?? Hf ??. exfalso. eapply syn_fbytes_unsized; [| |exact Hf]; [apply syn_sized_slice|by right]. }
  split; [by rewrite !syn_align_slice|].
  rewrite !syn_pbytes_slice Hs. by intros ??.
Qed.

Lemma syn_pmeta_pres_slice_map {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : syn_pmeta_pres (slice_mapₛ f).
Proof. split; [done|]. intros xs. by rewrite /= length_fmap. Qed.

(** ** Arrays *)

Lemma array_to_list_map {𝔄 𝔅} n (f: 𝔄 →ₛ 𝔅) (ys: ~~(arrayₛ n 𝔄)) :
  array_to_list (array_mapₛ n f ~~$ₛ ys) = (~~!ₛ f) <$> array_to_list ys.
Proof.
  rewrite /array_mapₛ /= struct_mapₛ_fn !array_to_list_parray.
  induction n as [|n IH]; [by destruct ys|]. destruct ys as [y ys].
  rewrite /= !parray_to_list_cons /=. f_equal. apply IH.
Qed.

Lemma syn_bincl_array_map {𝔄 𝔅} n (f: 𝔄 →ₛ 𝔅) :
  syn_sized 𝔄 → syn_sized 𝔅 → syn_bincl f → syn_bincl (array_mapₛ n f).
Proof.
  intros HsA HsB Hb. have Ha := syn_bincl_align f Hb. have Hs := proj1 Hb.
  apply syn_bincl_compose.
  - apply syn_bincl_struct_map; [by apply Forall_replicate..|]. intros i.
    induction n as [|n IH]; [by inv_fin i|]. inv_fin i; [done|]. intros i. apply IH.
  - apply syn_bincl_struct_relay. by rewrite Hs Ha.
Qed.

Section slice_subtype.
  Context `{!typeG Σ}.

  (** ** Slices, element-wise *)

  Lemma slice_type_incl {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} (f: 𝔄 →ₛ 𝔅) (ty: type 𝔄) (ty': type 𝔅) :
    type_incl ty ty' f -∗ type_incl (slice_ty ty) (slice_ty ty') (slice_mapₛ f).
  Proof.
    iIntros "(%Hb & #Lft & #Own & #Pers & #Shr)".
    iSplit; [iPureIntro; by apply syn_bincl_slice_map|]. iSplit; [done|].
    iSplit; [|iSplit].
    - iIntros "!>" (xs d g tid) "H". rewrite /= big_sepL_fmap.
      iAssert ([∗ list] x ∈ xs, ty'.(ty_gho_own) (f ~~$ₛ x) d g tid ∗
        (ty'.(ty_gho_own) (f ~~$ₛ x) d g tid -∗ ty.(ty_gho_own) x d g tid))%I
        with "[H]" as "H".
      { iApply (big_sepL_impl with "H"). iIntros "!>" (k x _) "H". by iApply "Own". }
      rewrite big_sepL_sep. iDestruct "H" as "[$ W]". iIntros "H".
      iApply (big_sepL_wand with "H W").
    - iIntros "!>" (xs d g tid) "H". rewrite /= big_sepL_fmap.
      iApply (big_sepL_impl with "H"). iIntros "!>" (k x _) "H". by iApply "Pers".
    - iIntros "!>" (κ xs d g tid) "H". rewrite /= big_sepL_fmap.
      iApply (big_sepL_impl with "H"). iIntros "!>" (k x _) "H". by iApply "Shr".
  Qed.

  Lemma slice_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L (ty: type 𝔄) (ty': type 𝔅) f :
    subtype E L ty ty' f → subtype E L (slice_ty ty) (slice_ty ty') (slice_mapₛ f).
  Proof.
    move=> Sub. iIntros "L". iDestruct (Sub with "L") as "#Incl".
    iIntros "!> #E". iApply (slice_type_incl f ty ty' with "[]"). by iApply "Incl".
  Qed.

  (** ** The value-dependent bytes of a slice *)

  Lemma vbytes_grd_slice_map {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} G E k (f: 𝔄 →ₛ 𝔅)
      (ty: type 𝔄) (ty': type 𝔅) l xs :
    syn_bincl f →
    vbytes_grd G E k (slice_ty ty) l xs ⊣⊢ vbytes_grd G E k (slice_ty ty') l ((~~!ₛ f) <$> xs).
  Proof.
    intros Hb.
    have Harr : ∀ n (Hn: ArrayLen n) (ys: ~~(arrayₛ n 𝔄)),
      vbytes_grd G E k (slice_ty ty) l (array_to_list ys) ⊣⊢
      vbytes_grd G E k (slice_ty ty') l ((~~!ₛ f) <$> array_to_list ys).
    { intros n ? ys. rewrite (vbytes_grd_slice_array G E k n ty)
        (bytes_grd_bincl G E k (array_ty n ty) (array_ty n ty') (array_mapₛ n f));
        [|by apply syn_bincl_array_map].
      by rewrite -(vbytes_grd_slice_array G E k n ty') array_to_list_map. }
    have Hgen : ArrayLen (length xs) →
      vbytes_grd G E k (slice_ty ty) l xs ⊣⊢ vbytes_grd G E k (slice_ty ty') l ((~~!ₛ f) <$> xs).
    { intros Hn. have := Harr (length xs) Hn (list_to_array xs).
      rewrite array_to_list_to_array. intros Hq. by apply Hq. }
    iSplit.
    - iIntros "[%Hv H]". have ? := slice_ty_vvalid_len _ _ _ Hv.
      rewrite -Hgen //. iSplit; [done|iExact "H"].
    - iIntros "[%Hv H]". have Hl := slice_ty_vvalid_len _ _ _ Hv. rewrite length_fmap in Hl.
      rewrite Hgen //. iSplit; [done|iExact "H"].
  Qed.

  Lemma slice_ty_vvalid_map {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} (f: 𝔄 →ₛ 𝔅)
      (ty: type 𝔄) (ty': type 𝔅) l xs :
    syn_bincl f → ty_vvalid (slice_ty ty) l xs ↔ ty_vvalid (slice_ty ty') l ((~~!ₛ f) <$> xs).
  Proof.
    intros [Hs _]. rewrite !slice_ty_vvalid !slice_ty_vsize length_fmap !ty_bsize_eq Hs //.
  Qed.

  (** ** Shared references to slices *)

  Lemma shr_ty_slice_type_incl {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} κ κ' (f: 𝔄 →ₛ 𝔅) ty ty' :
    κ' ⊑ κ -∗ type_incl ty ty' f -∗
    type_incl (&shr{κ} (slice_ty ty)) (&shr{κ'} (slice_ty ty')) (at_thin_ptr_mapₛ (slice_mapₛ f)).
  Proof.
    iIntros "#Incl #Sub". iDestruct (slice_type_incl with "Sub") as "#SSub".
    iDestruct "Sub" as "(%Hb & _)".
    iDestruct "SSub" as "(_ & #Incl2 & _ & #SubPers & #SubShr)".
    iApply (type_incl_simple_type _ _ _
      (syn_bincl_at_thin_ptr_map (slice_mapₛ f) (syn_pmeta_pres_slice_map f))).
    - unfold ty_lfts, ty_of_st, st_lfts. by iApply lft_intersect_mono.
    - iModIntro. iIntros ([l xs] d g tid) "A".
      destruct d as [|d]; [done|].
      rewrite /= /by_succ. iDestruct "A" as "(%Hv & #Vp & #Hpt & #Hshr)".
      iSplit; [iPureIntro; by apply (slice_ty_vvalid_map f ty ty')|].
      iSplit; [by rewrite !vptr_ok_slice -(syn_bincl_align f Hb)|].
      iSplit.
      { rewrite /shr_ty_own -(vbytes_grd_slice_map _ _ _ f ty ty') //.
        iApply (vbytes_grd_trans_r with "Incl Hpt"). }
      iApply (ty_shr_lft_mono0 (slice_ty ty') with "Incl"). iApply ("SubShr" $! κ xs with "Hshr").
  Qed.

  Lemma shr_ty_slice_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L κ κ' (f: 𝔄 →ₛ 𝔅) ty ty' :
    lctx_lft_incl E L κ' κ → subtype E L ty ty' f →
    subtype E L (&shr{κ} (slice_ty ty)) (&shr{κ'} (slice_ty ty')) (at_thin_ptr_mapₛ (slice_mapₛ f)).
  Proof.
    move=> In Sub. iIntros "L". iDestruct (In with "L") as "#In".
    iDestruct (Sub with "L") as "#Sub". iIntros "!> #E".
    iApply (shr_ty_slice_type_incl κ κ' f ty ty' with "[] []"); by [iApply "In"|iApply "Sub"].
  Qed.

  (** A value of [&shr{κ} [T]] is one of [&shr{κ'} [T']]: the same fat pointer. *)
  Lemma tctx_subtype_shr_slice {𝔄 𝔅 𝔄l} `{!Sized 𝔄, !Sized 𝔅} κ κ' (ty: type 𝔄) (ty': type 𝔅)
      (f: 𝔄 →ₛ 𝔅) (T: tctx 𝔄l) p E L :
    lctx_lft_incl E L κ' κ → subtype E L ty ty' f →
    tctx_incl E L (p ◁ᵥ (&shr{κ} (slice_ty ty))%T +:: T) (p ◁ᵥ (&shr{κ'} (slice_ty ty'))%T +:: T)
      (λ post '(a -:: al), post ((a.1, (~~!ₛ f) <$> a.2) -:: al)).
  Proof.
    intros. eapply tctx_incl_ext; [apply tctx_subtype_val; [by apply shr_ty_slice_subtype|by rewrite -!ty_mty_eq !syn_mty_at_thin_ptr|]|].
    - intros _ [??]. rewrite -!ty_fval_eq /= length_fmap //.
    - by intros ? [[??]?].
  Qed.
End slice_subtype.
