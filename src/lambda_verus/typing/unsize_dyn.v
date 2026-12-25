From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export dyn_rules unsize.
From lrust.typing Require Import bytes_layout value_ctx int programs gmb_cells freeable_util
  lpath.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ 𝔐: syn_type.

(** * Unsizing to a trait-object tail

[UnsizeDyn Tr α mk tyc vw ty ty' f] ([design_docs/dyn-tails-handover.md], decision T5 (a)): a
value [x] of the sized type [ty] is laid out as the value [f vtable dd x] of the unsized type [ty'],
whose pointers have the metadata of the trait object of the impl [tyc], [vw] of [Tr] at the
vtable [vtable] ([PMVtable vtable (ty_mty tyc)]); [dd] is the depth at which the trait object owns its
concrete value. The instances are a sized type as the trait object of its impl
([unsize_dyn_base]: [T] as [dyn Tr]) and, recursively, the last field of a struct with a tail
([unsize_dyn_tail]: [S<T>] as [S<U>] if [T] unsizes to [U]). The fancy value of [f vtable dd x] is
that of [x] tagged with the metadata ([unsize_dyn_fval]), as the fancy value of a struct with a
trait-object tail is its tuple tagged with its metadata ([syn_fval]).

The rules build the wide pointer [BinOp (ConstructWideOp pt) p q] (MiniRust's
[ConstructWidePointer]) of a thin pointer [p] to a value of [ty] and the vtable pointer [q] of
the impl, checked at the pointer type [pt] of the result: [type_unsize_dyn_gen_shr_instr] (a
shared reference) and [type_unsize_dyn_gen_own_instr] (a box). The trait-object rules
[type_unsize_dyn_shr_instr] and [type_unsize_dyn_own_instr] of [typing/dyn_rules.v] are their
[unsize_dyn_base] instances. [type_size_of_val_shr_instr] and [type_align_of_val_shr_instr]:
the size and the alignment of the referent of a shared reference to a value of an unsized type
(MiniRust's [ComputeSize] and [ComputeAlign] of its layout at the metadata of the pointer: the
length of a slice, or the vtable of a trait object, also at the tail of a struct). *)

Class UnsizeDyn `{!typeG Σ} {𝔐 ℭ 𝔄 𝔄'} (Tr: trait_spec 𝔐) (α: lft) (mk: markers)
    (tyc: type ℭ) (vw: ℭ →ₛ 𝔐) (ty: type 𝔄) (ty': type 𝔄')
    (f: thin_ptr → nat * nat → ~~𝔄 → ~~𝔄') : Prop := {
  unsize_dyn_sized : syn_sized 𝔄;
  unsize_dyn_kind : syn_kind 𝔄' = MKVtable;
  unsize_dyn_freeze : syn_freeze 𝔄' = false;
  unsize_dyn_pmeta vtable dd x : syn_pmeta (f vtable dd x) = PMVtable vtable (ty_mty tyc);
  unsize_dyn_vmty vtable dd x : syn_vmty (f vtable dd x) = syn_mty 𝔄;
  unsize_dyn_fval vtable dd x fv :
    syn_fval x = Some fv → syn_fval (f vtable dd x) = Some (FVDyn vtable (ty_mty tyc) fv);
  unsize_dyn_own vtable x d g tid : is_Some (syn_fval x) →
    dyn_impl Tr α mk tyc vw vtable tid ∗ ty_gho_own ty x d g tid ⊢
      ty_gho_own ty' (f vtable (d, g) x) (S (S d)) g tid;
  unsize_dyn_shr vtable dd κ x d g tid : is_Some (syn_fval x) →
    dyn_impl Tr α mk tyc vw vtable tid ∗ ty_shr ty κ x d g tid ⊢ ty_shr ty' κ (f vtable dd x) d g tid;
}.
Global Arguments unsize_dyn_sized {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Global Arguments unsize_dyn_kind {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.
Global Arguments unsize_dyn_freeze {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.
Global Arguments unsize_dyn_pmeta {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _.
Global Arguments unsize_dyn_vmty {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _.
Global Arguments unsize_dyn_fval {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _ _ _.
Global Arguments unsize_dyn_own {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _ _ _ _.
Global Arguments unsize_dyn_shr {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _ _ _ _ _ _.

Section unsize_dyn.
  Context `{!typeG Σ}.

  (** The metadata of a trait object of the impl [tyc] owns the vtable of the impl. *)
  Lemma vtable_impl_pm_vtable_own {𝔐} (Tr: trait_spec 𝔐) {ℭ} (tyc: type ℭ) vw vtable tid :
    vtable_impl Tr tyc vw vtable tid -∗ pm_vtable_own (PMVtable vtable (ty_mty tyc)).
  Proof.
    iIntros "[(%ps & Hvtable & _) _]". rewrite /pm_vtable_own /= right_id /vtable_own /=.
    iSplit; [iPureIntro; apply ty_mty_wf|]. iExists ps. by rewrite /ty_bsize /ty_align.
  Qed.

  (** The pointer type of a reference to a value of a trait-object kind. *)
  Lemma at_thin_ptr_pt_vtable 𝔄 pi : syn_kind 𝔄 = MKVtable → at_thin_ptr_pt 𝔄 pi = PTRef Immutable pi.
  Proof. by destruct 𝔄. Qed.

  Set Default Proof Using "All".
  Section laws.
    Context {𝔐 ℭ 𝔄 𝔄'} (Tr: trait_spec 𝔐) α mk (tyc: type ℭ) vw (ty: type 𝔄) (ty': type 𝔄') f
      `{!UnsizeDyn Tr α mk tyc vw ty ty' f}.

    Local Lemma unsize_dyn_Sized : Sized 𝔄.
    Proof. eapply unsize_dyn_sized; apply _. Qed.

    Local Lemma unsize_dyn_unsized : ¬ syn_sized 𝔄'.
    Proof. intros Hs. have := syn_kind_sized _ Hs. by rewrite unsize_dyn_kind. Qed.

    Lemma unsize_dyn_vmty_ty vtable dd x : ty_vmty ty' (f vtable dd x) = ty_mty ty.
    Proof. by rewrite -ty_vmty_eq -ty_mty_eq unsize_dyn_vmty. Qed.

    Lemma unsize_dyn_vsize vtable dd x : ty_vsize ty' (f vtable dd x) = ty_bsize ty.
    Proof. by rewrite /ty_vsize unsize_dyn_vmty_ty. Qed.

    Lemma unsize_dyn_vvalid vtable dd l x :
      ty_vvalid ty' l (f vtable dd x) ↔ ptr_valid_range l (ty_bsize ty) ∧ ptr_valid vtable.
    Proof.
      rewrite ty_vvalid_unsized; [|apply unsize_dyn_unsized].
      by rewrite unsize_dyn_vsize unsize_dyn_pmeta.
    Qed.

    Lemma unsize_dyn_vptr_ok vtable dd l x tid :
      vtable_impl Tr tyc vw vtable tid -∗ vptr_ok l x -∗ vptr_ok l (f vtable dd x).
    Proof.
      have ? := unsize_dyn_Sized.
      iIntros "Im Vp". iDestruct (vptr_ok_aligned ty with "Vp") as %Hal.
      rewrite ty_vmty_sized in Hal. iApply (vptr_ok_intro ty'); [by rewrite unsize_dyn_vmty_ty|].
      rewrite unsize_dyn_pmeta. by iApply vtable_impl_pm_vtable_own.
    Qed.

    Lemma unsize_dyn_vbytes_frz vtable dd l x fbs :
      is_Some (syn_fval x) → vbytes_frz ty' l (f vtable dd x) fbs ⊣⊢ bytes_frz ty l x fbs.
    Proof.
      have ? := unsize_dyn_Sized. intros [fv Hfv].
      have Hfv' : syn_fval (f vtable dd x) = Some (FVDyn vtable (ty_mty tyc) fv) by apply unsize_dyn_fval.
      have Htop : fv_top fv = fv by apply (syn_fval_top_sized x); [apply sized|].
      rewrite -vbytes_frz_sized /vbytes_frz /ty_vfbytes unsize_dyn_vmty_ty
        (unsize_dyn_vsize vtable dd x) ty_vmty_sized ty_vsize_sized -!ty_fval_eq Hfv Hfv' /=.
      cbn [fv_top]. iSplit.
      - iIntros "[$ (%R & %fv0 & Fb & %H & C)]". destruct H as ([Hl (fv1 & [= <-] & Hr)] & HR & [= <-]).
        iExists R, fv. rewrite Htop. iFrame "Fb C". iPureIntro. split_and!; [done| |done|done].
        exists fv. by rewrite Htop.
      - iIntros "[$ (%R & %fv0 & Fb & %H & C)]". destruct H as ([Hl (fv1 & [= <-] & Hr)] & HR & [= <-]).
        iExists R, (FVDyn vtable (ty_mty tyc) fv). rewrite Htop. iFrame "Fb C". iPureIntro.
        split_and!; [done| |done|done]. exists (FVDyn vtable (ty_mty tyc) fv).
        split; [done|]. cbn [fv_top]. by rewrite Htop in Hr.
    Qed.

    Lemma unsize_dyn_vbytes_grd G E k vtable dd l x :
      is_Some (syn_fval x) → ptr_valid vtable →
      vbytes_grd G E k ty' l (f vtable dd x) ⊣⊢ bytes_grd G E k ty l x.
    Proof.
      intros Hfv Hvtable. rewrite /vbytes_grd /bytes_grd unsize_dyn_vvalid.
      setoid_rewrite (unsize_dyn_vbytes_frz vtable dd l x); [|done]. iSplit.
      - iIntros "[[% _] $]". done.
      - iIntros "[% $]". done.
    Qed.

    Lemma unsize_dyn_ptr_val vtable dd l x :
      ptr_valid l → ptr_valid vtable →
      syn_val (𝔄:=at_thin_ptrₛ 𝔄') (l, f vtable dd x) = Some (VWPtr l (VMVtable vtable)).
    Proof.
      intros Hl Hvtable. apply syn_val_at_thin_ptr_gen. rewrite /= unsize_dyn_pmeta. by split_and!.
    Qed.

    Lemma unsize_dyn_box_val vtable dd l bs x :
      ptr_valid l → ptr_valid vtable →
      syn_val (𝔄:=boxₛ 𝔄') ((l, bs), f vtable dd x) = Some (VWPtr l (VMVtable vtable)).
    Proof.
      intros Hl Hvtable. apply syn_val_box_gen. rewrite /= unsize_dyn_pmeta. by split_and!.
    Qed.

    (** A reference to a value of [ty'] is not checked for its referent ([syn_freeze]). *)
    Lemma unsize_dyn_nsafe κ : mty_nsafe (ty_mty (shr_ty κ ty')) = 0%nat.
    Proof.
      rewrite -ty_mty_eq /syn_mty /= at_thin_ptr_pt_vtable; [|apply unsize_dyn_kind].
      by rewrite /= unsize_dyn_freeze.
    Qed.
  End laws.
  Set Default Proof Using "Type".

  (** The instances. *)
  Global Instance unsize_dyn_base {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} `{!Sized ℭ} (tyc: type ℭ) vw :
    UnsizeDyn Tr α mk tyc vw tyc (dyn_ty Tr α mk) (λ vtable dd xc, dyn_of tyc vw vtable dd xc).
  Proof.
    split.
    - apply sized.
    - done.
    - done.
    - done.
    - intros vtable dd xc. rewrite /syn_vmty /= /vtable_mty.
      rewrite (_ : mty_wfb (ty_mty tyc) = true); [by rewrite (ty_mty_eq tyc)|].
      apply Is_true_true_1, mty_wfb_correct, ty_mty_wf.
    - intros vtable dd xc fv Hfv. rewrite /= /dyn_of /= -ty_fval_eq Hfv. done.
    - intros vtable xc d g tid [fv Hfv]. iIntros "[#Im Own]". iSplit; [iPureIntro; simpl; lia|].
      iExists ℭ, tyc, vw, xc. iFrame "Im Own". iPureIntro.
      apply dyn_of_match. rewrite -ty_fval_eq Hfv. by eexists.
    - intros vtable dd κ xc d g tid [fv Hfv]. iIntros "[#Im Shr]".
      iExists ℭ, tyc, vw, xc. iFrame "Im". iSplit.
      + iPureIntro. apply dyn_of_match. rewrite -ty_fval_eq Hfv. by eexists.
      + iExists d, g. by iFrame "Shr".
  Qed.

  Global Instance unsize_dyn_tail {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} (tyc: type ℭ) vw
      {𝔄l 𝔄 𝔄'} L (tyl: typel 𝔄l) (ty: type 𝔄) (ty': type 𝔄') f :
    UnsizeDyn Tr α mk tyc vw ty ty' f →
    UnsizeDyn Tr α mk tyc vw (tstruct_ty L (tyl h++ +[ty])) (tstruct_ty L (tyl h++ +[ty']))
      (λ vtable dd, plast_map (f vtable dd)).
  Proof.
    intros Hu. have Hs : Sized 𝔄 := unsize_dyn_sized Hu. split.
    - by apply tstruct_sized.
    - rewrite syn_kind_meta /= /gtail_meta fmap_app /= last_snoc.
      have Hk := unsize_dyn_kind (UnsizeDyn:=Hu). rewrite syn_kind_meta in Hk.
      destruct (syn_meta 𝔄'); simpl in *; done.
    - rewrite /= forallb_app /= unsize_dyn_freeze. by rewrite !andb_false_r.
    - intros vtable dd x. by rewrite syn_pmeta_tstruct /plast_map plast_psnoc unsize_dyn_pmeta.
    - intros vtable dd x. rewrite syn_vmty_tstruct.
      rewrite /plast_map plast_psnoc unsize_dyn_vmty. by rewrite syn_mty_tstruct_sized.
    - intros vtable dd x fv Hfv. move: Hfv. rewrite !syn_fval_tstruct_eq /plast_map psepl_psnoc plast_psnoc.
      rewrite (syn_pmeta_sized (plast x)); [|done].
      destruct (mapM _ _) as [fvs|]; [|done]. destruct (syn_fval (plast x)) as [fvt|] eqn:Ht; [|done].
      intros [= <-]. rewrite (unsize_dyn_fval (UnsizeDyn:=Hu) vtable dd _ fvt Ht) unsize_dyn_pmeta /=.
      by rewrite (syn_fval_top_sized (plast x) fvt).
    - intros vtable x d g tid Hfv. iIntros "[#Im Own]".
      rewrite /= !fields_ty_gho_own_app /plast_map psepl_psnoc /psnoc papp_sepr !psepr_last /=.
      iDestruct "Own" as "[H [T $]]".
      iDestruct (ty_gho_own_depth_mono _ d g (S (S d)) g with "H") as "[$ _]"; [lia|lia|].
      iApply (unsize_dyn_own with "[$Im $T]"). move: Hfv.
      rewrite syn_fval_tstruct_eq. destruct (mapM _ _); [|by intros []].
      destruct (syn_fval (plast x)); [by eexists|by intros []].
    - intros vtable dd κ x d g tid Hfv. iIntros "[#Im Shr]".
      rewrite /= !fields_ty_shr_app /plast_map psepl_psnoc /psnoc papp_sepr !psepr_last /=.
      iDestruct "Shr" as "[$ [T $]]".
      iApply (unsize_dyn_shr with "[$Im $T]"). move: Hfv.
      rewrite syn_fval_tstruct_eq. destruct (mapM _ _); [|by intros []].
      destruct (syn_fval (plast x)); [by eexists|by intros []].
  Qed.

  (** The fancy value of guarded bytes, by opening the guard. *)
  Local Lemma vbytes_grd_fval {𝔄} G E F n (ty: type 𝔄) l x :
    E ⊆ F →
    vbytes_grd G E n ty l x -∗ G -∗ £n ={F}=∗ G ∗ ⌜is_Some (ty.(ty_fval) x)⌝.
  Proof.
    iIntros (?) "(_ & %fbs & #Gd) G £".
    iMod (guards_extract_persistent_later G _ ⌜is_Some (ty.(ty_fval) x)⌝%I
      with "Gd G []") as "Upd"; [done| |].
    { iIntros "(_ & %R & %fv & _ & (_ & _ & %Hfv) & _)". iPureIntro. by eexists. }
    iMod (lc_fupd_elim_laterN with "£ Upd") as "Upd". by iMod "Upd".
  Qed.

  (** [&T] to [&U] for [T] unsizing to [U] with a trait-object tail ([ConstructWidePointer],
      [ConstructWideOp], with the vtable pointer [q] of an impl [tyc], [vw] of [Tr]): the
      reference keeps its location and its lifetime. The lifetime must be alive: the guard of
      the bytes is opened at the step, for the fancy value of the value. The impl must outlive
      [α], satisfy its implied bounds and the markers, and have a prophecy-injective view if
      [Tr] has an [&mut self] method. *)
  Lemma type_unsize_dyn_gen_shr_instr {𝔐 ℭ 𝔄 𝔄'} (Tr: trait_spec 𝔐) α mk (tyc: type ℭ) vw
      (ty: type 𝔄) (ty': type 𝔄') f `{!UnsizeDyn Tr α mk tyc vw ty ty' f} κ p q E L I :
    lctx_lft_alive E L κ → lctx_lft_incl E L α (ty_lft tyc) → elctx_sat E L tyc.(ty_E) →
    (mk_send mk → Send tyc) → (mk_sync mk → Sync tyc) → (tr_uniq Tr → view_proph_inj vw) →
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty; q ◁ᵥ vtable_ptr_ty Tr tyc vw]
      (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ 𝔄'))) p q)
      (λ v, +[v ◁ᵥ &shr{κ} ty'])
      (λ post '-[a; v], post -[(a.1, f v.1 (0, 0)%nat a.2)]).
  Proof.
    have ? : Sized 𝔄 by eapply unsize_dyn_sized; apply _.
    intros Alv Hα HE Hs Hy HA.
    iIntros (tid post mask iκs [[l x] [[vtable []] []]]) "#LFT #LCNT #TIME _ _ #E L $ (p & q & _) Obs".
    iDestruct (Hα with "L") as "#Hα". iDestruct (HE with "L") as "#HE".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iDestruct ("Hα" with "E") as "#Hα'". iDestruct ("HE" with "E") as "#HE'".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have [-> Hl] : w = VPtr l ∧ ptr_valid l.
    { rewrite -ty_val_eq in Hw. by apply syn_val_at_thin_ptr in Hw. }
    wp_bind q. iApply (wp_val with "q"). iIntros (wq dq Hq Hwq) "_ #Vtable".
    have [-> Hvtable] : wq = VPtr vtable ∧ ptr_valid vtable.
    { rewrite -ty_val_eq in Hwq. by apply syn_val_vtable_ptr in Hwq. }
    destruct d as [|d]; [done|].
    iAssert (dyn_impl Tr α mk tyc vw vtable tid) as "#Im".
    { iFrame "Vtable Hα' HE'". iPureIntro. done. }
    iDestruct "Own" as "(%Hv & #Vp & #Bytes & #Shr)".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken ((S d + 1) + S (S d)) with "£") as "[£ £c]";
      [rewrite /advance_credits; nia|].
    iDestruct (vbytes_grd_trans_r with "Alv Bytes") as "BytesL".
    iMod (vbytes_grd_fval with "BytesL L £") as "[$ %Hfv]"; [solve_ndisj|].
    rewrite -ty_fval_eq in Hfv.
    set y := f vtable (0, 0)%nat x.
    have Hval : (shr_ty κ ty').(ty_val) (l, y) = Some (VWPtr l (VMVtable vtable)).
    { rewrite -ty_val_eq. by apply (unsize_dyn_ptr_val Tr α mk tyc vw ty ty' f). }
    rewrite ty_vvalid_sized in Hv.
    have Hv' : ty_vvalid ty' l y by apply (unsize_dyn_vvalid Tr α mk tyc vw ty ty' f).
    iAssert ((shr_ty κ ty').(ty_gho_own) (l, y) (S d) (S d) tid)%I as "#Own'".
    { rewrite /= /by_succ. iSplit; [done|].
      iSplit; [by iApply (unsize_dyn_vptr_ok Tr α mk tyc vw ty ty' f with "Vtable Vp")|].
      iSplit.
      - rewrite /shr_ty_own (unsize_dyn_vbytes_grd Tr α mk tyc vw ty ty' f) //.
        by rewrite -vbytes_grd_sized.
      - iApply (unsize_dyn_shr with "[$Im $Shr]"). done. }
    (* The check of the constructed pointer, from the law of the reference (the referent is
       not [Freeze]: no guard). *)
    iApply (wp_wand with "[£c]").
    { iApply (wp_construct_wide_ty (shr_ty κ ty') _ _ _ _ _ tid True%I
        with "LFT [] [//] £c Own'"); [solve_ndisj|done|exact Hval|done|].
      rewrite (unsize_dyn_nsafe Tr α mk tyc vw ty ty' f). iIntros (H). exfalso. by apply H. }
    iIntros (v) "(-> & _ & _)".
    iExists -[(l, y)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π Hpost. apply Hpost. }
    iSplit; [|done]. rewrite tctx_val_val. iExists (S d). by iFrame "⧖ Own'".
  Qed.

  (** [Box<T>] to [Box<U>] for [T] unsizing to [U] with a trait-object tail
      ([ConstructWidePointer], [ConstructWideOp], with the vtable pointer [q] of an impl
      [tyc], [vw] of [Tr]): the box keeps its bytes and its block. The impl must outlive [α],
      satisfy its implied bounds and the markers, and have a prophecy-injective view if [Tr]
      has an [&mut self] method. The depth [dd] at which the trait object owns its concrete
      value is chosen by the rule. *)
  Lemma type_unsize_dyn_gen_own_instr {𝔐 ℭ 𝔄 𝔄'} (Tr: trait_spec 𝔐) α mk (tyc: type ℭ) vw
      (ty: type 𝔄) (ty': type 𝔄') f `{!UnsizeDyn Tr α mk tyc vw ty ty' f} n p q E L I :
    n = ty_bsize ty → lctx_lft_incl E L α (ty_lft tyc) → elctx_sat E L tyc.(ty_E) →
    (mk_send mk → Send tyc) → (mk_sync mk → Sync tyc) → (tr_uniq Tr → view_proph_inj vw) →
    typed_instr E L I +[p ◁ᵥ own_ty n ty; q ◁ᵥ vtable_ptr_ty Tr tyc vw]
      (BinOp (ConstructWideOp (syn_ptr_type (boxₛ 𝔄'))) p q)
      (λ v, +[v ◁ᵥ own_ty 0 ty'])
      (λ post '-[a; v], λ mask π, ∀ dd, post -[(a.1, f v.1 dd a.2)] mask π).
  Proof.
    have ? : Sized 𝔄 by eapply unsize_dyn_sized; apply _.
    have Hus : ¬ syn_sized 𝔄'.
    { intros Hs'. have := syn_kind_sized _ Hs'. by rewrite (unsize_dyn_kind (f:=f)). }
    intros -> Hα HE Hs Hy HA.
    iIntros (tid post mask iκs [[[l bs] x] [[vtable []] []]]) "#LFT _ #TIME _ _ #E L $ (p & q & _) Obs".
    iDestruct (Hα with "L") as "#Hα". iDestruct (HE with "L") as "#HE". iFrame "L".
    iDestruct ("Hα" with "E") as "#Hα'". iDestruct ("HE" with "E") as "#HE'".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    inv_ptr_val Hw. cbn [of_val].
    wp_bind q. iApply (wp_val with "q"). iIntros (wq dq Hq Hwq) "_ #Vtable".
    have [-> Hvtable] : wq = VPtr vtable ∧ ptr_valid vtable.
    { rewrite -ty_val_eq in Hwq. by apply syn_val_vtable_ptr in Hwq. }
    destruct d as [|d]; [done|].
    iAssert (dyn_impl Tr α mk tyc vw vtable tid) as "#Im".
    { iFrame "Vtable Hα' HE'". iPureIntro. done. }
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 (S (S d)) with "⧗") as "[⧗c ⧗]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (S (S (S (S d)))) with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗ ⧖") as "#⧖'"; [solve_ndisj|].
    iEval (rewrite /= vbytes_frz_sized own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & Gho)".
    iAssert ⌜is_Some (syn_fval x)⌝%I as %Hfv.
    { iDestruct "Bytes" as "[_ (%R & %fv & _ & %HB & _)]". destruct HB as (_ & _ & ?).
      iPureIntro. rewrite (ty_fval_eq ty). by eexists. }
    set y := f vtable (d, S d) x.
    have Hval : (own_ty 0 ty').(ty_val) ((l, bs), y) = Some (VWPtr l (VMVtable vtable)).
    { rewrite -ty_val_eq. by apply (unsize_dyn_box_val Tr α mk tyc vw ty ty' f). }
    iAssert ((own_ty 0 ty').(ty_gho_own) ((l, bs), y) (S (S (S d))) (S (S (S d))) tid)%I
      with "[Bytes Free Gho]" as "Own'".
    { rewrite /= (unsize_dyn_vbytes_frz Tr α mk tyc vw ty ty' f) // own_blk_unsized //.
      rewrite own_al_vmty (unsize_dyn_vmty_ty Tr α mk tyc vw ty ty' f)
        (unsize_dyn_vsize Tr α mk tyc vw ty ty' f).
      iFrame "Bytes Free".
      iSplitR; [iSplit; [iPureIntro; by apply (unsize_dyn_vvalid Tr α mk tyc vw ty ty' f)|]|].
      { by iApply (unsize_dyn_vptr_ok Tr α mk tyc vw ty ty' f with "Vtable Vp"). }
      iNext. iDestruct (unsize_dyn_own with "[$Im $Gho]") as "Gho"; [done|].
      iDestruct (ty_gho_own_depth_mono _ _ _ (S (S d)) (S (S (S d))) with "Gho") as "[$ _]"; lia. }
    (* The check of the constructed pointer, from the law of the box. *)
    iApply (wp_wand with "[£ Own']").
    { iApply (wp_construct_wide_ty (own_ty 0 ty') _ _ _ _ _ tid True%I
        with "LFT [] [//] £ Own'"); [solve_ndisj|done|exact Hval|done|].
      iIntros (H). exfalso. by apply H. }
    iIntros (v) "(-> & _ & Own')".
    iExists -[((l, bs), y)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π Hpost. apply Hpost. }
    iSplit; [|done]. rewrite tctx_val_val. iExists (S (S (S d))). iSplit; [done|].
    iSplit; [iApply (persistent_time_receipt_mono with "⧖'"); lia|]. done.
  Qed.

  (** The trait-object rules: the [unsize_dyn_base] instances. *)
  (** [Box<T>] to [Box<dyn Tr + α>] ([ConstructWidePointer], [ConstructWideOp], with the
      vtable pointer [q] of an impl [ty], [vw] of [Tr]): the box keeps its bytes and its
      block. The impl must outlive [α], satisfy its implied bounds and the markers, and have
      a prophecy-injective view if [Tr] has an [&mut self] method. The depth [dd] at which
      the concrete value is owned is chosen by the rule. *)
  Lemma type_unsize_dyn_own_instr {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} `{!Sized ℭ} (ty: type ℭ)
      (vw: ℭ →ₛ 𝔐) n p q E L I :
    n = ty_bsize ty → lctx_lft_incl E L α (ty_lft ty) → elctx_sat E L ty.(ty_E) →
    (mk_send mk → Send ty) → (mk_sync mk → Sync ty) → (tr_uniq Tr → view_proph_inj vw) →
    typed_instr E L I +[p ◁ᵥ own_ty n ty; q ◁ᵥ vtable_ptr_ty Tr ty vw]
      (BinOp (ConstructWideOp (syn_ptr_type (boxₛ (dynₛ 𝔐)))) p q)
      (λ v, +[v ◁ᵥ own_ty 0 (dyn_ty Tr α mk)])
      (λ post '-[a; v], λ mask π, ∀ dd, post -[(a.1, dyn_of ty vw v.1 dd a.2)] mask π).
  Proof. apply (type_unsize_dyn_gen_own_instr Tr α mk ty vw ty (dyn_ty Tr α mk) (λ vtable dd xc, dyn_of ty vw vtable dd xc)). Qed.

  (** [&T] to [&dyn Tr + α] ([ConstructWidePointer], [ConstructWideOp], with the vtable
      pointer [q] of an impl [ty], [vw] of [Tr]): the reference keeps its location and its
      lifetime. The lifetime must be alive: the guard of the bytes is opened at the step, for
      the fancy value of the concrete value. The impl must outlive [α], satisfy its implied
      bounds and the markers, and have a prophecy-injective view if [Tr] has an [&mut self]
      method. *)
  Lemma type_unsize_dyn_shr_instr {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} `{!Sized ℭ} (ty: type ℭ)
      (vw: ℭ →ₛ 𝔐) κ p q E L I :
    lctx_lft_alive E L κ → lctx_lft_incl E L α (ty_lft ty) → elctx_sat E L ty.(ty_E) →
    (mk_send mk → Send ty) → (mk_sync mk → Sync ty) → (tr_uniq Tr → view_proph_inj vw) →
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty; q ◁ᵥ vtable_ptr_ty Tr ty vw]
      (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (dynₛ 𝔐)))) p q)
      (λ v, +[v ◁ᵥ &shr{κ} (dyn_ty Tr α mk)])
      (λ post '-[a; v], post -[(a.1, dyn_of ty vw v.1 (0, 0) a.2)]).
  Proof. apply (type_unsize_dyn_gen_shr_instr Tr α mk ty vw ty (dyn_ty Tr α mk) (λ vtable dd xc, dyn_of ty vw vtable dd xc)). Qed.

  (** The size and the alignment of the referent of a shared reference [p] to a value of an
      unsized type, from the metadata of [p]: MiniRust's [ComputeSize] or [ComputeAlign] of the
      layout of [𝔄] at the metadata, by [wp_size_of_pm] / [wp_align_of_pm]. *)
  Local Lemma type_size_align_of_val_shr {𝔄} (sz_of: bool) (ty: type 𝔄) κ p E L I :
    syn_kind 𝔄 ≠ MKThin →
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty]
      (UnOp ((if sz_of then SizeOfOp else AlignOfOp) (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp p))
      (λ v, +[p ◁ᵥ &shr{κ} ty; v ◁ᵥ int_ty usize])
      (if sz_of then λ post '-[a], post -[a; Z.of_nat (ty_vsize ty a.2)]
       else λ post '-[a], λ mask π, int_in_range usize (Z.of_nat (mty_align (ty_vmty ty a.2))) ∧
        post -[a; Z.of_nat (mty_align (ty_vmty ty a.2))] mask π).
  Proof.
    iIntros (Hk tid post mask iκs [[l x] []]) "_ _ _ #PROPH _ _ $ $ [p _] #Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_at_thin_ptr_gen in Hw as (-> & Hl & Hn).
    destruct d as [|d']; [done|].
    iPoseProof "Own" as "Own'". iDestruct "Own'" as "(%Hvv & #Vp & _ & _)".
    have Hvs := ty_vvalid_vsized ty l x Hvv.
    have Hkm := syn_kind_pmeta x.
    have Hrange : ptr_valid_range l (syn_msize 𝔄 (syn_pmeta x)).
    { rewrite syn_msize_vmty // -/(syn_vmty x) (ty_vmty_eq ty) -/(ty_vsize ty x).
      by apply ty_vvalid_range in Hvv. }
    set n := (if sz_of then ty_vsize ty x else mty_align (ty_vmty ty x)).
    iAssert (WP UnOp ((if sz_of then SizeOfOp else AlignOfOp) (lm_strategy (syn_meta 𝔄)))
      (UnOp MetaOp (MLit (ptr_value l (syn_pmeta x)))) {{ v, ⌜v = #n⌝ }})%I as "WP".
    { iAssert (WP MLit (ptr_value l (syn_pmeta x)) {{ w, ⌜w = MLitV (ptr_value l (syn_pmeta x))⌝ ∗
          True ∗ ▷ pm_vtable_own (syn_pmeta x) }})%I as "HWP".
      { iApply wp_value. iSplit; [done|]. iSplit; [done|]. iNext. by iApply vptr_ok_vtable. }
      destruct sz_of.
      - iApply (wp_wand with "[HWP]"); [iApply (wp_size_of_pm _ _ l l); [done..|iApply "HWP"]|].
        iIntros (v) "[-> _]". iPureIntro. rewrite /n syn_msize_vmty // -/(syn_vmty x) (ty_vmty_eq ty) //.
      - iApply (wp_wand with "[HWP]"); [iApply (wp_align_of_pm _ _ l l); [done..|iApply "HWP"]|].
        iIntros (v) "[-> _]". iPureIntro. rewrite /n -/(syn_vmty x) (ty_vmty_eq ty) //. }
    iAssert (|={⊤}=> ⌜int_in_range usize (Z.of_nat n)⌝ ∗ ⟨π, post -[(l, x); Z.of_nat n] mask π⟩)%I
      with "[]" as ">[%Hr Obs']".
    { destruct sz_of.
      - iModIntro. iSplit; [|done]. iPureIntro. apply ty_vvalid_range in Hvv. move: Hvv.
        rewrite /ptr_valid_range /int_in_range /n /=. lia.
      - iMod (proph_obs_sat with "PROPH Obs") as %(π0 & Hr & _); [done|]. iModIntro. iSplit; [done|].
        iApply (proph_obs_impl with "Obs"). by intros ? [_ ?]. }
    iApply (wp_wand with "WP"). iIntros (v) "->".
    iExists -[(l, x); Z.of_nat n]. iFrame "Obs'". iSplitR; [|iSplitR; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ (S d')); [|done|done].
      by iFrame "⧖ Own".
    - rewrite tctx_val_val. iExists (S d'). iFrame "⧖". iPureIntro. by apply int_ty_val.
  Qed.

  (** [size_of_val(&*r)] for [r: &T] of an unsized [T] (MiniRust's [ComputeSize] of the layout
      of [T] at the metadata of [r]: from the length of a slice, or from the size in the vtable
      of a trait object, also at the tail of a struct): the size of the value. *)
  Lemma type_size_of_val_shr_instr {𝔄} (ty: type 𝔄) κ p E L I :
    syn_kind 𝔄 ≠ MKThin →
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty] (UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp p))
      (λ v, +[p ◁ᵥ &shr{κ} ty; v ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (ty_vsize ty a.2)]).
  Proof. apply (type_size_align_of_val_shr true). Qed.

  (** [align_of_val(&*r)] for [r: &T] of an unsized [T] (MiniRust's [ComputeAlign] of the layout
      of [T] at the metadata of [r]): the alignment of the value, as a [usize] (a
      precondition). *)
  Lemma type_align_of_val_shr_instr {𝔄} (ty: type 𝔄) κ p E L I :
    syn_kind 𝔄 ≠ MKThin →
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty] (UnOp (AlignOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp p))
      (λ v, +[p ◁ᵥ &shr{κ} ty; v ◁ᵥ int_ty usize])
      (λ post '-[a], λ mask π, int_in_range usize (Z.of_nat (mty_align (ty_vmty ty a.2))) ∧
        post -[a; Z.of_nat (mty_align (ty_vmty ty a.2))] mask π).
  Proof. apply (type_size_align_of_val_shr false). Qed.
End unsize_dyn.
