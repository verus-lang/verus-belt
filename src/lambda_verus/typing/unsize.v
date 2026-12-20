From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout type_context programs value_ctx int
  gmb_cells freeable_util.
From lrust.typing Require Export type own slice_ty slice tstruct_ty shr_bor.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Unsizing

[Unsize ty ty' n f] ([design_docs/layout-meta-and-slices.md], §13.6): a value
[x] of the sized type [ty] is laid out as the value [f x] of the unsized type [ty'], whose
pointers have the length [n] as metadata. The instances are an array as a slice
([unsize_array]: [[T; n]] as [[T]]) and, recursively, the last field of a struct with a tail
([unsize_tail]: [S<T>] as [S<U>] if [T] unsizes to [U]; [S<[T; n]>] is
[tstruct_ty L (tyl h++ +[array_ty n ty])]). The unsizing rules build the fat pointer [MkTuple
[p; #n]] of a thin pointer [p] to a value of [ty]: [type_unsize_shr_gen_instr] (a shared
reference), [type_unsize_own_gen_instr] (a box), and their [_path] forms with a runtime length.
The slice rules ([type_unsize_shr_instr] …) are their [unsize_array] instances. *)

Implicit Type 𝔄 𝔅: syn_type.

Class Unsize `{!typeG Σ} {𝔄 𝔄'} (ty: type 𝔄) (ty': type 𝔄') (n: nat) (f: ~~𝔄 → ~~𝔄') : Prop := {
  unsize_sized : syn_sized 𝔄;
  unsize_len : ArrayLen n;
  unsize_pmeta x : syn_pmeta (f x) = PMLen n;
  unsize_kind : syn_kind 𝔄' = MKLen;
  unsize_vmty x : syn_vmty (f x) = syn_mty 𝔄;
  unsize_fval x : syn_fval (f x) = syn_fval x;
  unsize_align : syn_align 𝔄' = syn_align 𝔄;
  unsize_gho_own x d g tid : ty_gho_own ty' (f x) d g tid ⊣⊢ ty_gho_own ty x d g tid;
  unsize_shr κ x d g tid : ty_shr ty' κ (f x) d g tid ⊣⊢ ty_shr ty κ x d g tid;
  unsize_pers x d g tid : ty_gho_pers ty' (f x) d g tid ⊣⊢ ty_gho_pers ty x d g tid;
}.
Global Arguments unsize_sized {_ _ _ _ _ _ _ _} _.
Global Arguments unsize_len {_ _ _ _ _ _ _ _} _.

Section unsize.
  Context `{!typeG Σ}.

  Set Default Proof Using "All".
  Section laws.
    Context {𝔄 𝔄'} (ty: type 𝔄) (ty': type 𝔄') n f `{!Unsize ty ty' n f}.

    Lemma unsize_vmty_ty x : ty_vmty ty' (f x) = ty_mty ty.
    Proof. by rewrite -ty_vmty_eq -ty_mty_eq unsize_vmty. Qed.

    Lemma unsize_vsize x : ty_vsize ty' (f x) = ty_bsize ty.
    Proof. by rewrite /ty_vsize unsize_vmty_ty. Qed.

    Lemma unsize_vvalid l x : ty_vvalid ty' l (f x) ↔ ptr_valid_range l (ty_bsize ty).
    Proof.
      have Hl : ArrayLen n by eapply unsize_len; apply _.
      have Hpm : syn_pmeta (f x) = PMLen n by apply unsize_pmeta.
      have Hs : ¬ syn_sized 𝔄'.
      { intros Hs. rewrite (syn_pmeta_sized (f x) Hs) in Hpm. discriminate Hpm. }
      rewrite ty_vvalid_unsized // unsize_vsize Hpm /=. have := array_len_range n. naive_solver.
    Qed.

    Lemma unsize_vptr_ok l x : vptr_ok l (f x) ⊣⊢ vptr_ok l x.
    Proof.
      have ? : Sized 𝔄 by eapply unsize_sized.
      rewrite vptr_ok_Sized /vptr_ok /vptr_okm -/(syn_vmty (f x)) unsize_vmty unsize_pmeta.
      rewrite /pm_vt_own /= right_id. done.
    Qed.

    Lemma unsize_vbytes_frz l x fbs : vbytes_frz ty' l (f x) fbs ⊣⊢ bytes_frz ty l x fbs.
    Proof.
      have Hk : syn_kind 𝔄' ≠ MKVt by rewrite unsize_kind.
      rewrite vbytes_frz_nodyn // /bytes_frz. setoid_rewrite ty_vfbytes_nodyn; [|done].
      rewrite /ty_fbytes /ty_vsize /ty_bsize unsize_vmty_ty -!ty_fval_eq unsize_fval //.
    Qed.

    Lemma unsize_vbytes_own l x : vbytes_own ty' l (f x) ⊣⊢ bytes_own ty l x.
    Proof. rewrite vbytes_own_frz bytes_own_frz. by setoid_rewrite unsize_vbytes_frz. Qed.

    Lemma unsize_vbytes_grd G E k l x : vbytes_grd G E k ty' l (f x) ⊣⊢ bytes_grd G E k ty l x.
    Proof. rewrite /vbytes_grd /bytes_grd unsize_vvalid. by setoid_rewrite unsize_vbytes_frz. Qed.

    Lemma unsize_ptr_val l x :
      ty_vvalid ty' l (f x) →
      syn_val (𝔄:=at_locₛ 𝔄') (l, f x) = Some (VTuple [VPtr l; VInt (Z.of_nat n)]).
    Proof.
      intros Hv. have := ptr_val_vvalid ty' l (f x) Hv. rewrite unsize_pmeta.
      change (syn_val (𝔄:=at_locₛ 𝔄') (l, f x)) with (ptr_val l (syn_pmeta (f x))).
      by rewrite unsize_pmeta.
    Qed.
  End laws.
  Set Default Proof Using "Type".

  (** The instances. *)
  Global Instance unsize_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
    Unsize (array_ty n ty) (slice_ty ty) n array_to_list.
  Proof.
    split; [done|done|..].
    - intros xs. by rewrite /= length_array_to_list.
    - done.
    - intros xs. by rewrite syn_vmty_slice // length_array_to_list syn_mty_array.
    - intros xs. apply syn_fval_array_to_list.
    - by rewrite syn_align_slice // syn_align_array.
    - intros. by rewrite (array_ty_own_slice n).
    - intros. by rewrite (array_ty_shr_slice n).
    - intros. by rewrite (array_ty_pers_slice n).
  Qed.

  Global Instance unsize_tail {𝔄l 𝔄 𝔄'} L (tyl: typel 𝔄l) (ty: type 𝔄) (ty': type 𝔄') n f :
    Unsize ty ty' n f →
    Unsize (tstruct_ty L (tyl h++ +[ty])) (tstruct_ty L (tyl h++ +[ty'])) n (plast_map f).
  Proof.
    intros Hu. have Hs : Sized 𝔄 := unsize_sized Hu. split.
    - by apply tstruct_sized.
    - apply (unsize_len Hu).
    - intros x. by rewrite syn_pmeta_tstruct /plast_map plast_psnoc unsize_pmeta.
    - rewrite syn_kind_meta /= /gtail_meta fmap_app /= last_snoc.
      have Hk := unsize_kind (Unsize:=Hu). rewrite syn_kind_meta in Hk.
      have Hd : lm_hasdyn (syn_meta 𝔄') = false by apply syn_kind_nodyn; rewrite syn_kind_meta Hk.
      destruct (syn_meta 𝔄'); simpl in *; rewrite ?Hd; done.
    - intros x. rewrite syn_vmty_tstruct; [|apply syn_kind_nodyn; by rewrite (unsize_kind (Unsize:=Hu))].
      rewrite /plast_map plast_psnoc unsize_vmty. by rewrite syn_mty_tstruct_sized.
    - intros x. rewrite !syn_fval_tstruct_eq /plast_map psepl_psnoc plast_psnoc unsize_fval //.
    - have Hk := unsize_kind (Unsize:=Hu).
      rewrite !syn_align_tstruct ?unsize_align //;
        first [by apply syn_sized_nodyn|by apply syn_kind_nodyn; rewrite Hk].
    - intros. rewrite /= !fields_ty_gho_own_app /plast_map psepl_psnoc /psnoc papp_sepr !psepr_last /=.
      by rewrite unsize_gho_own.
    - intros. rewrite /= !fields_ty_shr_app /plast_map psepl_psnoc /psnoc papp_sepr !psepr_last /=.
      by rewrite unsize_shr.
    - intros. rewrite /= !fields_ty_gho_pers_app /plast_map psepl_psnoc /psnoc papp_sepr !psepr_last /=.
      by rewrite unsize_pers.
  Qed.

  (** Unsizing a shared reference: the (fat) value is the pair of the address and the length. *)
  Lemma type_unsize_shr_gen_instr {𝔄 𝔄'} κ (ty: type 𝔄) (ty': type 𝔄') n f `{!Unsize ty ty' n f}
      p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty] (MkTuple [p; MLit (VInt (Z.of_nat n))])
      (λ v, +[v ◁ᵥ &shr{κ} ty']) (λ post '-[a], post -[(a.1, f a.2)]).
  Proof.
    have ? : Sized 𝔄 by eapply unsize_sized; apply _.
    iIntros (tid post mask iκs [[l xs] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    inv_ptr_val Hw. cbn [of_val].
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr l; VInt (Z.of_nat n)])|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[(l, f xs)]. iFrame "Obs". iSplit; [|done].
    destruct d as [|d]; [done|]. rewrite /= /by_succ.
    iDestruct "Own" as "(%Hv & #Vp & #Pt & #Shr)".
    rewrite ty_vvalid_sized in Hv. iEval (rewrite shr_ty_own_sized) in "Pt".
    have Hvs : ty_vvalid ty' l (f xs) by apply (unsize_vvalid ty ty' n f).
    rewrite tctx_val_val. iExists (S d). iFrame "⧖". iSplit.
    { iPureIntro. rewrite -ty_val_eq. by apply (unsize_ptr_val ty ty' n f). }
    rewrite /= /by_succ. iSplit; [done|]. iSplit; [by rewrite (unsize_vptr_ok ty ty' n f)|]. iSplit.
    - by rewrite /shr_ty_own (unsize_vbytes_grd ty ty' n f).
    - by rewrite unsize_shr.
  Qed.

  (** With the length given by a runtime value [q] (equal to [n], a precondition). *)
  Lemma type_unsize_shr_path_gen_instr {𝔄 𝔄'} κ (ty: type 𝔄) (ty': type 𝔄') n f
      `{!Unsize ty ty' n f} p q E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty; q ◁ᵥ int_ty usize] (MkTuple [p; q])
      (λ v, +[v ◁ᵥ &shr{κ} ty'])
      (λ post '-[a; i], λ mask π, i = Z.of_nat n ∧ post -[(a.1, f a.2)] mask π).
  Proof.
    have ? : Sized 𝔄 by eapply unsize_sized; apply _.
    iIntros (tid post mask iκs [[l xs] [i []]]) "_ _ _ #PROPH _ _ $ $ (p & q & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %(π0 & -> & _); [done|].
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    inv_ptr_val Hw. cbn [of_val].
    wp_bind q. iApply (wp_val with "q"). iIntros (wq dq Hq Hwq) "_ _".
    rewrite -ty_val_eq /= in Hwq. case_decide; [|done]. injection Hwq as <-.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr l; VInt (Z.of_nat n)])|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[(l, f xs)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). by intros ? [_ ?]. }
    iSplit; [|done].
    destruct d as [|d]; [done|]. rewrite /= /by_succ.
    iDestruct "Own" as "(%Hv & #Vp & #Pt & #Shr)".
    rewrite ty_vvalid_sized in Hv. iEval (rewrite shr_ty_own_sized) in "Pt".
    have Hvs : ty_vvalid ty' l (f xs) by apply (unsize_vvalid ty ty' n f).
    rewrite tctx_val_val. iExists (S d). iFrame "⧖". iSplit.
    { iPureIntro. rewrite -ty_val_eq. by apply (unsize_ptr_val ty ty' n f). }
    rewrite /= /by_succ. iSplit; [done|]. iSplit; [by rewrite (unsize_vptr_ok ty ty' n f)|]. iSplit.
    - by rewrite /shr_ty_own (unsize_vbytes_grd ty ty' n f).
    - by rewrite unsize_shr.
  Qed.

  (** Unsizing a box (owning its whole block). *)
  Lemma type_unsize_own_gen_instr {𝔄 𝔄'} m (ty: type 𝔄) (ty': type 𝔄') n f `{!Unsize ty ty' n f}
      p E L I :
    m = ty_bsize ty →
    typed_instr E L I +[p ◁ᵥ own_ty m ty] (MkTuple [p; MLit (VInt (Z.of_nat n))])
      (λ v, +[v ◁ᵥ own_ty 0 ty']) (λ post '-[a], post -[(a.1, f a.2)]).
  Proof.
    have ? : Sized 𝔄 by eapply unsize_sized; apply _.
    intros ->. iIntros (tid post mask iκs [[[l bs] xs] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    inv_ptr_val Hw. cbn [of_val].
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr l; VInt (Z.of_nat n)])|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[((l, bs), f xs)]. iFrame "Obs". iSplit; [|done].
    destruct d as [|d]; [done|].
    iEval (rewrite /= vbytes_frz_sized own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & Gho)".
    have Hvs : ty_vvalid ty' l (f xs) by apply (unsize_vvalid ty ty' n f).
    rewrite tctx_val_val. iExists (S d). iFrame "⧖". iSplit.
    { iPureIntro. rewrite -ty_val_eq. by apply (unsize_ptr_val ty ty' n f). }
    have Hs' : ¬ syn_sized 𝔄'.
    { intros Hs'. have : syn_pmeta (f xs) = PMLen n by apply unsize_pmeta. rewrite (syn_pmeta_sized (f xs) Hs'). intros Heq; discriminate Heq. }
    rewrite /=. iSplitL "Bytes"; [by rewrite (unsize_vbytes_frz ty ty' n f)|]. iSplitL "Free".
    - rewrite own_blk_unsized // own_al_vmty unsize_vmty_ty (unsize_vsize ty ty' n f).
      iFrame "Free". iSplit; [done|]. by rewrite (unsize_vptr_ok ty ty' n f).
    - iNext. by rewrite unsize_gho_own.
  Qed.

  Lemma type_unsize_own_path_gen_instr {𝔄 𝔄'} m (ty: type 𝔄) (ty': type 𝔄') n f
      `{!Unsize ty ty' n f} p q E L I :
    m = ty_bsize ty →
    typed_instr E L I +[p ◁ᵥ own_ty m ty; q ◁ᵥ int_ty usize] (MkTuple [p; q])
      (λ v, +[v ◁ᵥ own_ty 0 ty'])
      (λ post '-[a; i], λ mask π, i = Z.of_nat n ∧ post -[(a.1, f a.2)] mask π).
  Proof.
    have ? : Sized 𝔄 by eapply unsize_sized; apply _.
    intros ->. iIntros (tid post mask iκs [[[l bs] xs] [i []]]) "_ _ _ #PROPH _ _ $ $ (p & q & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %(π0 & -> & _); [done|].
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    inv_ptr_val Hw. cbn [of_val].
    wp_bind q. iApply (wp_val with "q"). iIntros (wq dq Hq Hwq) "_ _".
    rewrite -ty_val_eq /= in Hwq. case_decide; [|done]. injection Hwq as <-.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr l; VInt (Z.of_nat n)])|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[((l, bs), f xs)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). by intros ? [_ ?]. }
    iSplit; [|done].
    destruct d as [|d]; [done|].
    iEval (rewrite /= vbytes_frz_sized own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & Gho)".
    have Hvs : ty_vvalid ty' l (f xs) by apply (unsize_vvalid ty ty' n f).
    rewrite tctx_val_val. iExists (S d). iFrame "⧖". iSplit.
    { iPureIntro. rewrite -ty_val_eq. by apply (unsize_ptr_val ty ty' n f). }
    have Hs' : ¬ syn_sized 𝔄'.
    { intros Hs'. have : syn_pmeta (f xs) = PMLen n by apply unsize_pmeta. rewrite (syn_pmeta_sized (f xs) Hs'). intros Heq; discriminate Heq. }
    rewrite /=. iSplitL "Bytes"; [by rewrite (unsize_vbytes_frz ty ty' n f)|]. iSplitL "Free".
    - rewrite own_blk_unsized // own_al_vmty unsize_vmty_ty (unsize_vsize ty ty' n f).
      iFrame "Free". iSplit; [done|]. by rewrite (unsize_vptr_ok ty ty' n f).
    - iNext. by rewrite unsize_gho_own.
  Qed.

  (** The slice rules: the [unsize_array] instances. *)
  Lemma type_unsize_shr_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (array_ty n ty)] (MkTuple [p; MLit (VInt (Z.of_nat n))])
      (λ v, +[v ◁ᵥ &shr{κ} (slice_ty ty)])
      (λ post '-[a], post -[(a.1, array_to_list a.2)]).
  Proof. apply (type_unsize_shr_gen_instr κ (array_ty n ty) (slice_ty ty) n array_to_list). Qed.

  Lemma type_unsize_shr_path_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p q E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (array_ty n ty); q ◁ᵥ int_ty usize] (MkTuple [p; q])
      (λ v, +[v ◁ᵥ &shr{κ} (slice_ty ty)])
      (λ post '-[a; i], λ mask π, i = Z.of_nat n ∧ post -[(a.1, array_to_list a.2)] mask π).
  Proof. apply (type_unsize_shr_path_gen_instr κ (array_ty n ty) (slice_ty ty) n array_to_list). Qed.

  Lemma type_unsize_own_instr {𝔄} `{!Sized 𝔄} m n `{!ArrayLen n} (ty: type 𝔄) p E L I :
    m = ty_bsize (array_ty n ty) →
    typed_instr E L I +[p ◁ᵥ own_ty m (array_ty n ty)] (MkTuple [p; MLit (VInt (Z.of_nat n))])
      (λ v, +[v ◁ᵥ own_slice ty])
      (λ post '-[a], post -[(a.1, array_to_list a.2)]).
  Proof. apply (type_unsize_own_gen_instr m (array_ty n ty) (slice_ty ty) n array_to_list). Qed.

  Lemma type_unsize_own_path_instr {𝔄} `{!Sized 𝔄} m n `{!ArrayLen n} (ty: type 𝔄) p q E L I :
    m = ty_bsize (array_ty n ty) →
    typed_instr E L I +[p ◁ᵥ own_ty m (array_ty n ty); q ◁ᵥ int_ty usize] (MkTuple [p; q])
      (λ v, +[v ◁ᵥ own_slice ty])
      (λ post '-[a; i], λ mask π, i = Z.of_nat n ∧ post -[(a.1, array_to_list a.2)] mask π).
  Proof. apply (type_unsize_own_path_gen_instr m (array_ty n ty) (slice_ty ty) n array_to_list). Qed.
End unsize.
