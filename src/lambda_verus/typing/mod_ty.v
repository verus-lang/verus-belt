From lrust.util Require Import basic.
From lrust.typing Require Export type.
From guarding Require Import guard.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ: syn_type.

Section mod_ty.
  Context `{!typeG Σ}.

  Program Definition mod_ty {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) (fⁱ: 𝔅 →ₛ 𝔄) `{!Isoₛ f fⁱ} (ty: type 𝔄) : type 𝔅 := {|
    ty_lfts := ty.(ty_lfts);
    ty_E := ty.(ty_E);
    ty_gho_pers x d g tid := ty.(ty_gho_pers) (fⁱ ~~$ₛ x) d g tid ;
    ty_gho_own x d g tid := ty.(ty_gho_own) (fⁱ ~~$ₛ x) d g tid ;
    ty_gho_res x d g tid := ty.(ty_gho_res) (fⁱ ~~$ₛ x) d g tid ;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid := ty.(ty_shr) κ (fⁱ ~~$ₛ x) d g tid;
  |}%I.
  Next Obligation. intros. apply ty_gho_own_depth_mono; trivial. Qed.
  Next Obligation. intros. apply ty_gho_pers_depth_mono; trivial. Qed.
  Next Obligation. intros. apply ty_gho_pers_impl. Qed.
  Next Obligation. intros. apply ty_shr_lft_mono. Qed.
  Next Obligation. intros. by apply ty_shr_depth_mono. Qed.
  Next Obligation. intros. by apply ty_share. Qed.
  Next Obligation.
    intros. iIntros "LFT Incl Shr".
    iDestruct (ty_shr_guard_proph with "LFT Incl Shr") as "G".
    iApply (proph_grd_laterN_map _ _ _ _ (syn_type_morphism_proph_fn f) with "G").
    intros π. rewrite syn_type_morphism_commutes. by rewrite semi_iso'.
  Qed.
  Next Obligation. intros. apply ty_gho_res_of_own. Qed.
  Next Obligation. intros. apply ty_gho_pers_of_res. Qed.
  Next Obligation. intros. by apply ty_share_res. Qed.
  Next Obligation.
    intros. iIntros "P". iDestruct (ty_gho_pers_vt with "P") as "V".
    by rewrite /syn_vt_own (syn_iso_vts_inv f fⁱ).
  Qed.

  Next Obligation.
    intros 𝔄 𝔅 f fⁱ ? ty E y d g tid G σ v ? Hv. iIntros "LFT Gκ G £ σ Own".
    have Hy : f ~~$ₛ (fⁱ ~~$ₛ y) = y by rewrite semi_iso'.
    have Hc : ∀ P : Prop, (P → ∀ w, syn_val (fⁱ ~~$ₛ y) = Some w → check_value σ (syn_mty 𝔄) w) →
      P → check_value σ (syn_mty 𝔅) v.
    { intros P HPw HP. rewrite -Hy in Hv. by apply (syn_iso_check σ (fⁱ ~~$ₛ y) (HPw HP)). }
    destruct (syn_val (fⁱ ~~$ₛ y)) as [w|] eqn:Hw; last first.
    { iFrame. iPureIntro. apply (Hc True); [|done]. intros _ w' Hw'. rewrite ?Hw in Hw'. by simplify_eq. }
    iDestruct (lc_weaken (mty_nsafe (syn_mty 𝔄) * S g) with "£") as "£".
    { apply Nat.mul_le_mono_r. eapply syn_iso_nsafe. }
    iMod (ty_check with "LFT [Gκ] G £ σ Own") as "(%Hcw & $ & $ & $)"; [done|done| |].
    { iIntros (Hn). iApply "Gκ". iPureIntro.
      have Hle : mty_nsafe (syn_mty 𝔄) ≤ mty_nsafe (syn_mty 𝔅) by eapply syn_iso_nsafe. lia. }
    iPureIntro. apply (Hc True); [|done]. intros _ w' Hw'. rewrite ?Hw in Hw'. by simplify_eq.
  Qed.

  Global Instance mod_ty_ne {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) (fⁱ: 𝔅 →ₛ 𝔄) `{!Isoₛ f fⁱ} : NonExpansive (mod_ty f fⁱ).
  Proof. solve_ne_type. Qed.
End mod_ty.

Notation "<{ f ; fⁱ }>" := (mod_ty f fⁱ) (format "<{ f ; fⁱ }>"): lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Global Instance mod_ty_type_ne {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} : TypeNonExpansive <{f;fⁱ}>%T.
  Proof.
    split=>/= *; by [apply type_lft_morphism_id_like|do 3 f_equiv|do 3 f_equiv|eauto].
  Qed.

  Global Instance mod_ty_copy {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} `{!NoCell 𝔅} ty :
    Copy ty → Copy (<{f;fⁱ}> ty).
  Proof.
    intros Hcopy. inversion Hcopy. split.
      - done.
      - intros. apply copy_persistent.
      - intros. apply copy_shr.
  Qed.

  Global Instance mod_ty_send {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty : Send ty → Send (<{f;fⁱ}> ty).
  Proof. move=> Hsend ?????. apply Hsend. Qed.

  Global Instance mod_ty_sync {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty : Sync ty → Sync (<{f;fⁱ}> ty).
  Proof.
    intros Hsync. unfold Sync in Hsync. intros tid tid' x d g.
      have Hsync' := Hsync tid tid' (fⁱ ~~$ₛ x) d g.
      split; [apply Hsync'|split; apply Hsync'].
  Qed.

  Lemma mod_ty_resolve {𝔄 𝔅} E L `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty Φ :
    resolve E L ty Φ → resolve E L (<{f;fⁱ}> ty) (λ b, Φ (fⁱ ~~$ₛ b)).
  Proof.
    intros Hres G F x d g tid Htimeless Hmask. iIntros "#LFT #LCNT #PROPH #E #GuardsL G Gho".
    iApply (Hres with "LFT LCNT PROPH E GuardsL G Gho"). trivial.
  Qed.

  Global Instance mod_ty_res_own {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
    ResOwn ty → ResOwn (<{f;fⁱ}> ty).
  Proof. move=> ? x d g tid /=. by rewrite res_own. Qed.

  Lemma mod_ty_resolve_just {𝔄 𝔅} E L `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
    resolve E L ty (const (const True)) → resolve E L (<{f;fⁱ}> ty) (const (const True)).
  Proof. move=> ?. apply resolve_just. Qed.

  (** The subtypings along an isomorphism need no hypothesis: an [Isoₛ] preserves the
      byte representation ([syn_iso_bincl]). *)
  Lemma mod_ty_in {𝔄 𝔅} E L `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
    subtype E L ty (<{f;fⁱ}> ty) f.
  Proof.
    iIntros "*_!>_". iSplit; [iPureIntro; apply syn_iso_bincl|]. iSplit; [by iApply lft_incl_refl|].
    unfold mod_ty; simpl.
    iSplit. { iModIntro. iIntros. rewrite semi_iso'. iFrame. iIntros. done. }
    iSplit. { iModIntro. iIntros. rewrite semi_iso'. done. }
    iIntros "!>" (κ x d g tid) "Shr". by rewrite /= semi_iso'.
  Qed.

  Lemma mod_ty_out {𝔄 𝔅} E L f fⁱ `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
    subtype E L (<{f;fⁱ}> ty) ty fⁱ.
  Proof.
    iIntros "*_!>_". iSplit; [iPureIntro; by eapply syn_bincl_iso|].
    iSplit; [by iApply lft_incl_refl|].
    unfold mod_ty; simpl.
    iSplit. { iModIntro. iIntros. iFrame. iIntros. done. }
    iSplit. { iModIntro. iIntros. done. }
    iIntros "!>" (κ x d g tid) "Shr". done.
  Qed.

  Lemma mod_ty_inout {𝔄 𝔅} E L f fⁱ `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
    eqtype E L ty (<{f;fⁱ}> ty) f fⁱ.
  Proof. by split; [apply mod_ty_in|apply mod_ty_out]. Qed.
  
  Lemma mod_ty_outin {𝔄 𝔅} E L f fⁱ `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
    eqtype E L (<{f;fⁱ}> ty) ty fⁱ f.
  Proof. by apply eqtype_symm, mod_ty_inout. Qed.
  
  Lemma mod_ty_subtype {𝔄 𝔅 𝔄' 𝔅'} E L (h: 𝔄 →ₛ 𝔄')
      `{!@Isoₛ 𝔄 𝔅 f fⁱ} `{!@Isoₛ 𝔄' 𝔅' g gⁱ} (ty : type 𝔄) (ty' : type 𝔄') :
    subtype E L ty ty' h → subtype E L (<{f;fⁱ}> ty) (<{g;gⁱ}> ty') (g ∘ₛ h ∘ₛ fⁱ).
  Proof.
    move=> ?. eapply subtype_trans; [by apply mod_ty_out|].
    eapply subtype_trans; by [|apply mod_ty_in].
  Qed.
  
  Lemma mod_ty_eqtype {𝔄 𝔅 𝔄' 𝔅'} E L (h: 𝔄 →ₛ 𝔄') (h': 𝔄' →ₛ 𝔄) f fⁱ g gⁱ
      `{!@Isoₛ 𝔄 𝔅 f fⁱ} `{!@Isoₛ 𝔄' 𝔅' g gⁱ} (ty : type 𝔄) (ty' : type 𝔄') :
    eqtype E L ty ty' h h' →
    eqtype E L (<{f;fⁱ}> ty) (<{g;gⁱ}> ty') (g ∘ₛ h ∘ₛ fⁱ) (f ∘ₛ h' ∘ₛ gⁱ).
  Proof.
    move=> [??]. split; by apply mod_ty_subtype.
  Qed.
End typing.

Global Hint Resolve mod_ty_in mod_ty_out mod_ty_inout mod_ty_outin
  | 20 : lrust_typing.
Global Hint Resolve mod_ty_resolve | 5 : lrust_typing.
Global Hint Resolve mod_ty_resolve_just mod_ty_subtype mod_ty_eqtype
  : lrust_typing.
