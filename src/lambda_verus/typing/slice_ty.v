From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout gmb_cells freeable_util.
From lrust.typing Require Export type struct own.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Array and slice types

The types of arrays [array_ty n ty] (with the bound [ArrayLen n] on their length) and of
slices [slice_ty ty], below the place types ([typing/ltype.v], whose slice places fold to
them). Their place rules are in [typing/array.v] and [typing/slice.v]. *)

Implicit Type 𝔄 𝔅: syn_type.
(** The length of an array is in the range of [usize] (as rustc requires: the length of
    [[T; n]] is a [usize], even for zero-sized elements). Every array type [array_ty n ty]
    takes this bound, so every value or place of an array type carries it. Solved for a
    literal length below [256] ([array_len_small]; [usize] has at least one byte). *)
Class ArrayLen (n: nat) : Prop := array_len : (Z.of_nat n < int_modulus usize)%Z.

Lemma int_modulus_usize_ge : (256 ≤ int_modulus usize)%Z.
Proof.
  rewrite /int_modulus /usize /=. have := PTR_SIZE_pos.
  rewrite -{1}(Z.pow_1_r 256). intros. apply Z.pow_le_mono_r; lia.
Qed.

Lemma array_len_small (n: nat) : (n < 256)%nat → ArrayLen n.
Proof. rewrite /ArrayLen. have := int_modulus_usize_ge. lia. Qed.

Global Hint Extern 1 (ArrayLen _) => apply array_len_small; lia : typeclass_instances.

Lemma array_len_range n `{!ArrayLen n} : int_in_range usize (Z.of_nat n).
Proof. rename select (ArrayLen n) into H. rewrite /int_in_range /=. move: H. rewrite /ArrayLen. lia. Qed.

Lemma array_len_of_range n : int_in_range usize (Z.of_nat n) → ArrayLen n.
Proof. rewrite /int_in_range /ArrayLen /=. lia. Qed.

Section array.
  Context `{!typeG Σ}.

  Definition array_ty {𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) : type (arrayₛ n 𝔄) :=
    struct_ty (array_lay n 𝔄) (hreplicate n ty).

  Lemma hreplicate_ne {𝔄} n k (ty ty': type 𝔄) : ty ≡{k}≡ ty' → hreplicate n ty ≡{k}≡ hreplicate n ty'.
  Proof. intros Heq. induction n; constructor; done. Qed.

  Global Instance array_ty_ne {𝔄} n `{!ArrayLen n} : NonExpansive (@array_ty 𝔄 n _).
  Proof. intros k ty ty' Heq. apply gstruct_ty_ne. by apply hreplicate_ne. Qed.

  Lemma array_ty_lfts {𝔄} n `{!ArrayLen n} (ty: type 𝔄) : ty_lfts (array_ty n ty) = tyl_lfts (hreplicate n ty).
  Proof. apply struct_ty_lfts. Qed.

  (** Recursive types through arrays. *)
  Global Instance hreplicate_type_ne {𝔄 𝔅} n (T: type 𝔄 → type 𝔅) :
    TypeNonExpansive T → ListTypeNonExpansive (λ ty, hreplicate n (T ty)).
  Proof. intros. induction n; simpl; apply _. Qed.

  Global Instance hreplicate_type_contractive {𝔄 𝔅} n (T: type 𝔄 → type 𝔅) :
    TypeContractive T → ListTypeContractive (λ ty, hreplicate n (T ty)).
  Proof. intros. induction n; simpl; apply _. Qed.

  Global Instance array_type_ne {𝔄 𝔅} n `{!ArrayLen n} (T: type 𝔄 → type 𝔅) :
    TypeNonExpansive T → TypeNonExpansive (array_ty n ∘ T)%T.
  Proof. intros. apply (struct_type_ne (array_lay n 𝔅) (λ ty, hreplicate n (T ty))). apply _. Qed.

  Global Instance array_type_contractive {𝔄 𝔅} n `{!ArrayLen n} (T: type 𝔄 → type 𝔅) :
    TypeContractive T → TypeContractive (array_ty n ∘ T)%T.
  Proof. intros. apply (struct_type_contractive (array_lay n 𝔅) (λ ty, hreplicate n (T ty))). apply _. Qed.

  (** The instances, from those of the element. *)
  Lemma hreplicate_forall {𝔄} (P: ∀ 𝔅, type 𝔅 → Prop) n (ty: type 𝔄) :
    P _ ty → TCHForall P (hreplicate n ty).
  Proof. intros. induction n; constructor; done. Qed.

  Global Instance array_nocell 𝔄 n : NoCell 𝔄 → NoCell (arrayₛ n 𝔄).
  Proof.
    intros Hnc. apply struct_nocell. rewrite /NoCellL.
    induction n as [|n IH]; [done|]. simpl. by apply andb_True.
  Qed.

  Global Instance array_copy {𝔄} n `{!ArrayLen n} (ty: type 𝔄) : Copy ty → Copy (array_ty n ty).
  Proof. intros. apply struct_copy. by apply hreplicate_forall. Qed.
  Global Instance array_send {𝔄} n `{!ArrayLen n} (ty: type 𝔄) : Send ty → Send (array_ty n ty).
  Proof. intros. apply struct_send. by apply hreplicate_forall. Qed.
  Global Instance array_sync {𝔄} n `{!ArrayLen n} (ty: type 𝔄) : Sync ty → Sync (array_ty n ty).
  Proof. intros. apply struct_sync. by apply hreplicate_forall. Qed.
  Global Instance array_res_own {𝔄} n `{!ArrayLen n} (ty: type 𝔄) : ResOwn ty → ResOwn (array_ty n ty).
  Proof. intros. apply struct_res_own. by apply hreplicate_forall. Qed.

  (** Resolution: every element satisfies the predicate of the element type. *)
  Lemma array_resolve {𝔄} E L n `{!ArrayLen n} (ty: type 𝔄) Φ :
    resolve E L ty Φ →
    resolve E L (array_ty n ty) (λ al π, pforall (λ _ '(Φ, a), Φ a π) (pzip (preplicate n Φ) al)).
  Proof.
    intros. apply struct_resolve. rewrite /resolvel. repeat match goal with H : ArrayLen _ |- _ => clear H end.
    induction n; constructor; done.
  Qed.

  Lemma array_resolve_just {𝔄} E L n `{!ArrayLen n} (ty: type 𝔄) :
    resolve E L (array_ty n ty) (const (const True)).
  Proof. apply resolve_just. Qed.

  (** Subtyping, element-wise, for elements of the same layout (the layout of the array
      mentions that of the element). *)
  Definition array_mapₛ {𝔄 𝔅} n (f: 𝔄 →ₛ 𝔅) : arrayₛ n 𝔄 →ₛ arrayₛ n 𝔅 :=
    struct_relayₛ (array_lay n 𝔄) (array_lay n 𝔅) ∘ₛ struct_mapₛ (array_lay n 𝔄) (p2replicate n f).

  Lemma array_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L n `{!ArrayLen n} (ty: type 𝔄) (ty': type 𝔅) f :
    syn_layout 𝔄 = syn_layout 𝔅 → subtype E L ty ty' f →
    subtype E L (array_ty n ty) (array_ty n ty') (array_mapₛ n f).
  Proof.
    intros [Hs Ha]%syn_layout_eq Sub. eapply subtype_trans.
    - have ? : TCForall Sized (replicate n 𝔄) by apply TCForall_Forall, Forall_replicate.
      have ? : TCForall Sized (replicate n 𝔅) by apply TCForall_Forall, Forall_replicate.
      apply (struct_subtype E L (array_lay n 𝔄) (hreplicate n ty) (hreplicate n ty')).
      rewrite /subtypel. repeat match goal with H : ArrayLen _ |- _ => clear H end.
      repeat match goal with H : TCForall _ _ |- _ => clear H end. induction n; constructor; done.
    - apply (struct_relay_eqtype E L (array_lay n 𝔄) (array_lay n 𝔅) (hreplicate n ty')).
      by rewrite Hs Ha.
  Qed.

  Lemma array_outlives_E_elctx_sat {𝔄} E L n `{!ArrayLen n} (ty: type 𝔄) κ :
    elctx_sat E L (tyl_outlives_E (hreplicate n ty) κ) →
    elctx_sat E L (ty_outlives_E (array_ty n ty) κ).
  Proof. apply struct_outlives_E_elctx_sat. Qed.

End array.

Global Hint Resolve array_resolve | 5 : lrust_typing.
(* After [array_resolve], which learns the predicate of the elements. *)
Global Hint Resolve array_resolve_just | 10 : lrust_typing.
Global Hint Resolve array_outlives_E_elctx_sat : lrust_typing.

(** * Slices

[slice_ty ty : type (sliceₛ 𝔄)] is the slice [[T]] of elements of type [ty] (see
[design_docs/layout-meta-and-slices.md], §3): our first unsized type. Its value is the list
of the values of its elements, and its ghost parts are those of the elements. Its metadata
is [LMSlice] of the element's ([slice_meta]): it has no size and no MiniRust type
([never_mty]), so it is never a MiniRust value ([syn_val] is [None]), and its fancy value is
the tuple of those of its elements. A slice is only reached through a pointer. *)

Section slice.
  Context `{!typeG Σ}.

  (** The sharing law of the elements, run in parallel ([share_par]). *)
  Lemma big_sepL_share {𝔄} (ty: type 𝔄) E κ xs d g tid G :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
    llft_ctx -∗ κ ⊑ ty_lft ty -∗ ([∗ list] x ∈ xs, ty.(ty_gho_pers) x d g tid) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} ([∗ list] x ∈ xs, ty.(ty_gho_own) x d g tid)
    ={E}=∗ |={E}▷=>^d |={E}=> G ∗ [∗ list] x ∈ xs, ty.(ty_shr) κ x d g tid.
  Proof.
    intros HE. revert G. induction xs as [|x xs IH]; intros G HG;
      iIntros "#LFT #Incl #Pers #Gκ G Bor".
    - iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. by iFrame.
    - rewrite !big_sepL_cons. iDestruct "Pers" as "[P1 P2]".
      iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [solve_ndisj|].
      iApply (share_par with "Gκ G [B1] [B2]"); [solve_ndisj|..].
      + iIntros (W ?) "#Wκ W". by iApply (ty_share with "LFT Incl P1 Wκ W B1").
      + iIntros (W ?) "#Wκ W". by iApply (IH with "LFT Incl P2 Wκ W B2").
  Qed.

  (** The same for the resolved ownership ([ty_share_res]). *)
  Lemma big_sepL_share_res {𝔄} (ty: type 𝔄) E κ xs d g tid G :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
    llft_ctx -∗ κ ⊑ ty_lft ty -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ ([∗ list] x ∈ xs, ty.(ty_gho_res) x d g tid)
    ={E}=∗ |={E}▷=>^d |={E}=> G ∗ ([∗ list] x ∈ xs, ty.(ty_shr) κ x d g tid) ∗
      ([†κ] ={↑Nllft}=∗ ▷ [∗ list] x ∈ xs, ty.(ty_gho_res) x d g tid).
  Proof.
    intros HE. revert G. induction xs as [|x xs IH]; intros G HG;
      iIntros "#LFT #Incl #Gκ G R".
    - iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro.
      iModIntro. iFrame "G". iSplit; [done|]. by iIntros "_ !> !>".
    - rewrite !big_sepL_cons. iDestruct "R" as "[R1 R2]".
      iMod (share_par with "Gκ G [R1] [R2]") as "Upd"; [solve_ndisj|..].
      + iIntros (W ?) "#Wκ W". by iApply (ty_share_res with "LFT Incl Wκ W R1").
      + iIntros (W ?) "#Wκ W". by iApply (IH with "LFT Incl Wκ W R2").
      + iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & [$ I1] & [$ I2]) !>".
        iIntros "#†". iMod ("I1" with "†") as "R1". iMod ("I2" with "†") as "R2".
        iModIntro. iNext. iFrame.
  Qed.

  Program Definition slice_ty {𝔄} (ty: type 𝔄) : type (sliceₛ 𝔄) := {|
    ty_lfts := ty.(ty_lfts);
    ty_E := ty.(ty_E);
    ty_gho_own xs d g tid := [∗ list] x ∈ xs, ty.(ty_gho_own) x d g tid;
    ty_gho_res xs d g tid := [∗ list] x ∈ xs, ty.(ty_gho_res) x d g tid;
    ty_gho_pers xs d g tid := [∗ list] x ∈ xs, ty.(ty_gho_pers) x d g tid;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ xs d g tid := [∗ list] x ∈ xs, ty.(ty_shr) κ x d g tid;
  |}%I.
  Next Obligation.
    intros 𝔄 ty d g d' g' xs tid ??. iIntros "H".
    iAssert ([∗ list] x ∈ xs, ty.(ty_gho_own) x d' g' tid ∗
      (ty.(ty_gho_own) x d' g' tid -∗ ty.(ty_gho_own) x d g tid))%I with "[H]" as "H".
    { iApply (big_sepL_mono with "H"). iIntros (k y _) "H".
      by iApply (ty_gho_own_depth_mono with "H"). }
    rewrite big_sepL_sep. iDestruct "H" as "[$ W]". iIntros "H".
    iApply (big_sepL_wand with "H W").
  Qed.
  Next Obligation.
    intros 𝔄 ty d g d' g' xs tid ??. iIntros "H". iApply (big_sepL_mono with "H").
    iIntros (k y _) "H". by iApply (ty_gho_pers_depth_mono with "H").
  Qed.
  Next Obligation.
    intros 𝔄 ty xs d g tid. iIntros "H". iApply (big_sepL_mono with "H").
    iIntros (k y _) "H". by iApply ty_gho_pers_impl.
  Qed.
  Next Obligation.
    intros 𝔄 ty κ κ' xs n d g tid. iIntros "#Incl H". iApply (big_sepL_impl with "H").
    iIntros "!>" (k y _) "H". by iApply (ty_shr_lft_mono with "Incl H").
  Qed.
  Next Obligation.
    intros 𝔄 ty κ d g d' g' xs tid ??. iIntros "H". iApply (big_sepL_mono with "H").
    iIntros (k y _) "H". by iApply (ty_shr_depth_mono with "H").
  Qed.
  Next Obligation.
    intros 𝔄 ty E κ xs d g tid G ??. iIntros "#LFT #Incl #Pers #Gκ G Bor".
    by iApply (big_sepL_share with "LFT Incl Pers Gκ G Bor").
  Qed.
  Next Obligation.
    intros 𝔄 ty κ xs n d g tid R. iIntros "#LFT #Incl #Shr".
    iApply (proph_grd_laterN_list (R &&{↑NllftG; n}&&> @[κ])%I R _ _ ((λ x, vπ x) <$> xs)).
    { intros π. by rewrite /= -list_fmap_compose. }
    rewrite big_sepL_fmap.
    iApply (big_sepL_impl with "Shr"). iIntros "!>" (k x _) "S".
    iApply (ty_shr_guard_proph _ _ _ n _ _ _ R with "LFT Incl S").
  Qed.
  Next Obligation.
    intros 𝔄 ty xs d g tid. iIntros "H". iApply (big_sepL_mono with "H").
    iIntros (k y _) "H". by iApply ty_gho_res_of_own.
  Qed.
  Next Obligation.
    intros 𝔄 ty xs d g tid. iIntros "H". iApply (big_sepL_mono with "H").
    iIntros (k y _) "H". by iApply ty_gho_pers_of_res.
  Qed.
  Next Obligation.
    intros 𝔄 ty E κ xs d g tid G ??. iIntros "#LFT #Incl #Gκ G R".
    by iApply (big_sepL_share_res with "LFT Incl Gκ G R").
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation.
    intros. iIntros "_ _ $ $ $ !>". iApply laterN_except_0_pure_intro.
    rewrite /syn_mty /=. destruct (syn_meta _); by destruct v.
  Qed.

  Global Instance slice_ty_ne {𝔄} : NonExpansive (@slice_ty 𝔄).
  Proof. solve_ne_type. Qed.

  Lemma slice_ty_lfts {𝔄} (ty: type 𝔄) : ty_lfts (slice_ty ty) = ty_lfts ty.
  Proof. done. Qed.

  (** The instances, from those of the element. There is no [Copy] instance: a slice is
      unsized. *)
  Global Instance slice_send {𝔄} (ty: type 𝔄) : Send ty → Send (slice_ty ty).
  Proof. move=> Hs tid tid' xs d g /=. apply big_sepL_proper=> ???. apply Hs. Qed.

  Global Instance slice_sync {𝔄} (ty: type 𝔄) : Sync ty → Sync (slice_ty ty).
  Proof.
    move=> Hs tid tid' xs d g /=. split; [|split; [|intros κ]];
      apply big_sepL_proper=> ???; apply Hs.
  Qed.

  Global Instance slice_res_own {𝔄} (ty: type 𝔄) : ResOwn ty → ResOwn (slice_ty ty).
  Proof. move=> ? xs d g tid /=. apply big_sepL_proper=> ???. apply res_own. Qed.

  (** Resolution: every element satisfies the predicate of the element type. *)
  Lemma slice_resolve {𝔄} E L (ty: type 𝔄) Φ :
    resolve E L ty Φ → resolve E L (slice_ty ty) (λ xs π, Forall (λ x, Φ x π) xs).
  Proof.
    intros Rslv G F xs. revert G. induction xs as [|x xs IH]; intros G d g tid TG HF;
      iIntros "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G T".
    - iModIntro. iApply step_fupdN_full_intro. iFrame. iApply proph_obs_true. by constructor.
    - iDestruct "T" as "[T1 T2]".
      iMod (fractional.frac_split_guard_in_half NllftG with "G L")
        as (hγ) "[F1 [F2 [#Ghalf #back]]]"; [solve_ndisj|].
      iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E Ghalf F1 T1") as "ToObs"; [done|].
      iMod (IH with "LFT LCNT PROPH UNIQ TIME E Ghalf F2 T2") as "ToObs'"; [done|].
      iCombine "ToObs ToObs'" as "ToObs". iModIntro. iApply (step_fupdN_wand with "ToObs").
      iIntros "[>[A F1] >[B F2]]".
      iMod (fupd_mask_mono with "(back F1 F2)") as "$"; [solve_ndisj|].
      iModIntro. iCombine "A B" as "C". iApply (proph_obs_impl with "C").
      intros π [??]. by constructor.
  Qed.

  Lemma slice_resolve_just {𝔄} E L (ty: type 𝔄) :
    resolve E L (slice_ty ty) (const (const True)).
  Proof. apply resolve_just. Qed.

End slice.

(** * The bytes of a slice

A pointer owns the bytes of a slice at its value-dependent MiniRust type ([ty_vmty]): the
array of its elements. So the pointee bytes of a slice are the bytes of the array of the
same elements ([vbytes_own_slice_array]); a pointer to an array gives one to a slice
(the unsizing coercions). *)

(** The list of the elements of an array. *)
Definition array_to_list {𝔄 n} (xs: ~~(arrayₛ n 𝔄)) : list (~~𝔄) := vec_to_list (plist_to_vec xs).

Lemma length_array_to_list {𝔄 n} (xs: ~~(arrayₛ n 𝔄)) : length (array_to_list xs) = n.
Proof. apply length_vec_to_list. Qed.

Lemma syn_fval_array_to_list {𝔄 n} `{!Sized 𝔄} (xs: ~~(arrayₛ n 𝔄)) :
  syn_fval (𝔄:=sliceₛ 𝔄) (array_to_list xs) = syn_fval (𝔄:=arrayₛ n 𝔄) xs.
Proof.
  transitivity (FVTuple <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
  - rewrite /= /array_to_list. f_equal. induction n as [|n IH]; [by destruct xs|].
    destruct xs as [x xs]. simpl. rewrite IH. done.
  - cbn [syn_fval]. destruct (mapM id _) as [fvs|] eqn:Hm; [|done]. simpl.
    rewrite (fields_fval_top xs fvs) //. apply Forall_replicate. done.
Qed.

Lemma syn_align_slice 𝔄 `{!Sized 𝔄} : syn_align (sliceₛ 𝔄) = syn_align 𝔄.
Proof.
  rename select (Sized 𝔄) into Hs. move: Hs. rewrite /Sized /syn_sized /syn_align /syn_mty /=.
  by destruct (syn_meta 𝔄).
Qed.

(** The alignment fact of a slice is the alignment of its elements (a slice has no vtable). *)
Lemma vptr_ok_slice `{!typeG Σ} {𝔄} `{!Sized 𝔄} l (xs: ~~(sliceₛ 𝔄)) :
  vptr_ok l xs ⊣⊢ ⌜thin_ptr_aligned l (syn_align 𝔄)⌝.
Proof.
  rewrite /vptr_ok /vptr_okm -/(syn_vmty xs) syn_vmty_slice; [|apply sized].
  rewrite mty_align_array /pm_vtable_own /= right_id. done.
Qed.

Section slice_bytes.
  Context `{!typeG Σ}.

  Lemma slice_ty_vmty_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) (xs: ~~(arrayₛ n 𝔄)) :
    ty_vmty (slice_ty ty) (array_to_list xs) = ty_mty (array_ty n ty).
  Proof. by rewrite -ty_vmty_eq syn_vmty_slice // length_array_to_list -ty_mty_eq syn_mty_array. Qed.

  Lemma slice_ty_align {𝔄} `{!Sized 𝔄} (ty: type 𝔄) : ty_align (slice_ty ty) = ty_align ty.
  Proof. by rewrite !ty_align_eq syn_align_slice. Qed.

  (** The validity of a pointer to a slice: the range of its bytes, and its length in the
      range of [usize]. *)
  Lemma slice_ty_vvalid {𝔄} (ty: type 𝔄) l xs :
    ty_vvalid (slice_ty ty) l xs ↔
      ptr_valid_range l (ty_vsize (slice_ty ty) xs) ∧ int_in_range usize (Z.of_nat (length xs)).
  Proof. by rewrite ty_vvalid_unsized; [|apply syn_sized_slice]. Qed.

  Lemma slice_ty_vvalid_len {𝔄} (ty: type 𝔄) l xs :
    ty_vvalid (slice_ty ty) l xs → ArrayLen (length xs).
  Proof. rewrite slice_ty_vvalid. intros [_ ?]. by apply array_len_of_range. Qed.

  Lemma slice_ty_vvalid_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) l
      (xs: ~~(arrayₛ n 𝔄)) :
    ty_vvalid (slice_ty ty) l (array_to_list xs) ↔ ptr_valid_range l (ty_bsize (array_ty n ty)).
  Proof.
    rewrite slice_ty_vvalid /ty_vsize slice_ty_vmty_array length_array_to_list.
    have := array_len_range n. naive_solver.
  Qed.

  Lemma vbytes_frz_slice_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) l (xs: ~~(arrayₛ n 𝔄)) fbs :
    vbytes_frz (slice_ty ty) l (array_to_list xs) fbs ⊣⊢ bytes_frz (array_ty n ty) l xs fbs.
  Proof.
    rewrite vbytes_frz_nodyn // /bytes_frz. setoid_rewrite ty_vfbytes_nodyn; [|done].
    rewrite /ty_fbytes /ty_vsize /ty_bsize slice_ty_vmty_array -!ty_fval_eq syn_fval_array_to_list //.
  Qed.

  (** The bytes of a slice are those of the array of its elements. *)
  Lemma vbytes_own_slice_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) l (xs: ~~(arrayₛ n 𝔄)) :
    vbytes_own (slice_ty ty) l (array_to_list xs) ⊣⊢ bytes_own (array_ty n ty) l xs.
  Proof. rewrite vbytes_own_frz bytes_own_frz. by setoid_rewrite vbytes_frz_slice_array. Qed.

  Lemma vbytes_grd_slice_array {𝔄} `{!Sized 𝔄} G E k n `{!ArrayLen n} (ty: type 𝔄) l
      (xs: ~~(arrayₛ n 𝔄)) :
    vbytes_grd G E k (slice_ty ty) l (array_to_list xs) ⊣⊢ bytes_grd G E k (array_ty n ty) l xs.
  Proof.
    rewrite /vbytes_grd /bytes_grd (slice_ty_vvalid_array n). by setoid_rewrite vbytes_frz_slice_array.
  Qed.
End slice_bytes.

(** The array of the elements of a list. *)
Definition list_to_array {𝔄} (xs: list (~~𝔄)) : ~~(arrayₛ (length xs) 𝔄) :=
  vec_to_plist (list_to_vec xs).

(** The values of an array type are inhabited if those of its elements are (e.g. the dummy
    element of the index context [Kidx] of an array of arrays). *)
Global Instance array_inhabited {𝔄} n `{!Inhabited (~~𝔄)} : Inhabited (~~(arrayₛ n 𝔄)) :=
  populate (vec_to_plist (vreplicate n inhabitant)).

Lemma plist_to_vec_to_plist {X: Type} {F: X → Type} {Y n} (v: vec (F Y) n) :
  plist_to_vec (vec_to_plist v) = v.
Proof. induction v as [|y n v IH]; [done|]. simpl. by rewrite IH. Qed.

Lemma array_to_list_to_array {𝔄} (xs: list (~~𝔄)) : array_to_list (list_to_array xs) = xs.
Proof. by rewrite /array_to_list /list_to_array plist_to_vec_to_plist vec_to_list_to_vec. Qed.


(** The list of the components of a [plist] over [replicate n X] (e.g. the refinements of the
    elements of an array place, [AsSliceLty] of [typing/ltype.v]), and back: [parray_set n xs ys]
    replaces the components of [xs] by those of [ys] (if [ys] is shorter, the rest is kept). *)
Definition parray_to_list {A} {F: A → Type} {X n} (xs: plist F (replicate n X)) : list (F X) :=
  vec_to_list (plist_to_vec xs).

Fixpoint parray_set {A} {F: A → Type} {X} (n: nat) :
    plist F (replicate n X) → list (F X) → plist F (replicate n X) :=
  match n with
  | 0 => λ xs _, xs
  | S n' => λ xs ys, default (phd xs) (head ys) -:: parray_set n' (ptl xs) (tail ys)
  end.

Lemma array_to_list_parray {𝔄 n} (xs: ~~(arrayₛ n 𝔄)) : array_to_list xs = parray_to_list xs.
Proof. done. Qed.

Lemma length_parray_to_list {A} {F: A → Type} {X n} (xs: plist F (replicate n X)) :
  length (parray_to_list xs) = n.
Proof. apply length_vec_to_list. Qed.

Lemma parray_to_list_cons {A} {F: A → Type} {X n} (x: F X) (xs: plist F (replicate n X)) :
  parray_to_list (n:=S n) (x -:: xs) = x :: parray_to_list xs.
Proof. done. Qed.

Lemma parray_to_list_set {A} {F: A → Type} {X} n (xs: plist F (replicate n X)) ys :
  length ys = n → parray_to_list (parray_set n xs ys) = ys.
Proof.
  revert xs ys. induction n as [|n IH]; intros xs ys Hl; [by destruct ys|].
  destruct ys as [|y ys]; [done|]. destruct xs as [x xs]. simpl in Hl.
  rewrite /= parray_to_list_cons IH //. lia.
Qed.

Lemma parray_set_to_list {A} {F: A → Type} {X} n (xs: plist F (replicate n X)) :
  parray_set n xs (parray_to_list xs) = xs.
Proof.
  induction n as [|n IH]; [by destruct xs|]. destruct xs as [x xs].
  rewrite parray_to_list_cons /= IH. done.
Qed.

Lemma parray_to_list_pmap {A} {F G: A → Type} (f: ∀ X, F X → G X) {X n}
    (xs: plist F (replicate n X)) :
  parray_to_list (pmap f xs) = f X <$> parray_to_list xs.
Proof.
  induction n as [|n IH]; [by destruct xs|]. destruct xs as [x xs].
  change (f X x :: parray_to_list (pmap f xs) = f X x :: (f X <$> parray_to_list xs)). by rewrite IH.
Qed.

Lemma parray_set_full {A} {F: A → Type} {X} n (xs xs': plist F (replicate n X)) ys :
  length ys = n → parray_set n xs ys = parray_set n xs' ys.
Proof.
  revert xs xs' ys. induction n as [|n IH]; intros xs xs' ys Hl; [by destruct xs, xs'|].
  destruct ys as [|y ys]; [done|]. simpl in Hl. rewrite /= (IH _ (ptl xs')) //. lia.
Qed.

Lemma pmap_parray_set {A} {F G: A → Type} (f: ∀ X, F X → G X) {X} n (xs: plist F (replicate n X)) ys :
  length ys = n → pmap f (parray_set n xs ys) = parray_set n (pmap f xs) (f X <$> ys).
Proof.
  revert xs ys. induction n as [|n IH]; intros xs ys Hl; [done|].
  destruct ys as [|y ys]; [done|]. destruct xs as [x xs]. simpl in Hl.
  change (f X y -:: pmap f (parray_set n xs ys) = f X y -:: parray_set n (pmap f xs) (f X <$> ys)).
  rewrite IH //. lia.
Qed.

(** The ghost parts of an array are those of the slice of its elements, and an element of
    the fancy value of an array (used by the shared views of slices, [place_pshr.v]). *)
Section array_slice.
  Context `{!typeG Σ}.

  (** The ghost parts of an array are those of the slice of its elements. *)
  Lemma array_ty_own_slice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (xs: ~~(arrayₛ n 𝔄)) d g tid :
    ty_gho_own (array_ty n ty) xs d g tid ⊣⊢ ty_gho_own (slice_ty ty) (array_to_list xs) d g tid.
  Proof.
    rewrite /array_to_list /array_ty. repeat match goal with H : ArrayLen _ |- _ => clear H end.
    induction n as [|n IH]; [by destruct xs|]. destruct xs as [x xs].
    simpl. f_equiv. apply (IH xs).
  Qed.

  Lemma array_ty_shr_slice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) κ (xs: ~~(arrayₛ n 𝔄)) d g tid :
    ty_shr (array_ty n ty) κ xs d g tid ⊣⊢ ty_shr (slice_ty ty) κ (array_to_list xs) d g tid.
  Proof.
    rewrite /array_to_list /array_ty. repeat match goal with H : ArrayLen _ |- _ => clear H end.
    induction n as [|n IH]; [by destruct xs|]. destruct xs as [x xs].
    simpl. f_equiv. apply (IH xs).
  Qed.

  Lemma array_ty_pers_slice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (xs: ~~(arrayₛ n 𝔄)) d g tid :
    ty_gho_pers (array_ty n ty) xs d g tid ⊣⊢ ty_gho_pers (slice_ty ty) (array_to_list xs) d g tid.
  Proof.
    rewrite /array_to_list /array_ty. repeat match goal with H : ArrayLen _ |- _ => clear H end.
    induction n as [|n IH]; [by destruct xs|]. destruct xs as [x xs].
    simpl. f_equiv. apply (IH xs).
  Qed.

  Lemma array_mty_fv_sub {𝔄} `{!Sized 𝔄} (xs: list (~~𝔄)) i x fv :
    xs !! i = Some x → syn_fval (𝔄:=sliceₛ 𝔄) xs = Some fv →
    ∃ fvx, syn_fval x = Some fvx ∧
      fv_sub (array_mty (syn_mty 𝔄) (length xs)) fv (i * syn_bsize 𝔄) (syn_mty 𝔄) fvx.
  Proof.
    intros Hx Hfv. simpl in Hfv. apply fmap_Some in Hfv as (fvs & Hfvs & ->).
    apply mapM_Some in Hfvs. destruct (Forall2_lookup_l _ _ _ _ _ Hfvs Hx) as (fvx & Hfvx & Hx').
    exists fvx. split; [done|]. rewrite -(Nat.add_0_r (i * _)).
    eapply fv_sub_field; [|done|apply fv_sub_here].
    apply lookup_array_fields. split; [by eapply lookup_lt_Some|done].
  Qed.

End array_slice.
