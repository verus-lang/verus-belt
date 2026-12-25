From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Export dyn own.
From lrust.typing Require Import uniq_util bytes_layout value_ctx int programs gmb_cells
  freeable_util place_resolve pbrel_nodes.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
From iris.base_logic.lib Require Import saved_prop ghost_map.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ 𝔐: syn_type.

(** * Trait objects: the typing rules

(See [design_docs/vtables.md], §7.) The allocation of a vtable ([type_vtable_alloc_instr]), the
unsizing of a box to a trait object ([type_unsize_dyn_own_instr]), the size and the alignment
of a trait object ([type_size_of_val_dyn_instr], [type_align_of_val_dyn_instr]), the free
of a box of a trait object ([type_delete_own_dyn_instr]) and the call of a method through a
shared reference ([type_letcall_dyn_shr]) or a unique borrow ([type_letcall_dyn_uniq]) of a
trait object. *)

(** A method call through a trait object ([design_docs/vtables.md], §7.3): the method [i] is
    looked up in the vtable of the metadata of the value of [p] (MiniRust's
    [VTableMethodLookup] of [GetMetadata]), and called through its function pointer with the
    thin pointer of [p] as the receiver. *)
Notation "letcalldyn: x := p .{ i } args 'in' e" :=
  (let: "_p" := p in
   let: "_m" := UnOp (VtableMethodOp i) (UnOp MetaOp (Var "_p")) in
   let: "_s" := UnOp ThinPtrOp (Var "_p") in
   letcallptr: x := (Var "_m") ((Var "_s") :: args) in e)%E
  (at level 102, x, p, i, args at level 1, e at level 150) : expr_scope.

(** ** The value of a trait object of an impl *)
Section dyn_of.
  Context `{!typeG Σ}.

  (** The value of the trait object of the impl [ty], [vw] at the vtable [vtable], whose concrete
      value is [xc], owned at the depth [dd]. *)
  Definition dyn_of {𝔐 ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (vtable: thin_ptr) (dd: nat * nat) (xc: ~~ℭ)
      : ~~(dynₛ 𝔐) :=
    ((vtable, ty_mty ty), default (FVTuple []) (ty.(ty_fval) xc), dd, vw ~~$ₛ xc).

  Lemma dyn_of_match {𝔐 ℭ} `{!Sized ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) vtable dd xc :
    is_Some (ty.(ty_fval) xc) → dyn_match ty vw (dyn_of ty vw vtable dd xc) xc.
  Proof.
    intros [fv Hfv]. rewrite /dyn_match /dyn_mty /dyn_fv /dyn_model /= Hfv.
    split_and!; [apply sized|done..].
  Qed.

  (** The value-dependent MiniRust type of a trait object is that of its concrete value. *)
  Lemma dyn_vmty {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} (ty: type ℭ) vw x xc :
    dyn_match ty vw x xc → ty_vmty (dyn_ty Tr α mk) x = ty_mty ty.
  Proof.
    intros (_ & Hm & _). rewrite /ty_vmty /=. change x.1.1.1.2 with (dyn_mty x).
    rewrite /vtable_mty Hm (_ : mty_wfb (ty_mty ty) = true) //.
    apply Is_true_true_1, mty_wfb_correct, ty_mty_wf.
  Qed.

  (** The bytes of a trait object are those of its concrete value. *)
  Lemma dyn_vbytes_frz {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} (ty: type ℭ) vw x xc l fbs :
    dyn_match ty vw x xc → vbytes_frz (dyn_ty Tr α mk) l x fbs ⊣⊢ bytes_frz ty l xc fbs.
  Proof.
    intros HM. have Hv := dyn_vmty Tr α mk ty vw x xc HM. destruct HM as (_ & _ & Hfv & _).
    rewrite /dyn_fv in Hfv.
    rewrite /vbytes_frz /bytes_frz /ty_vfbytes /ty_fbytes /ty_vsize Hv /ty_align /ty_bsize /=.
    iSplit.
    - iIntros "[$ (%R & %fv & Hfb & ((%Hl & %fv' & %Hfv' & %Hr) & %HR & %Hfv'') & C)]".
      simplify_eq. iExists R, x.1.1.2. iFrame "Hfb C". iPureIntro. split_and!; [done| |done|done].
      by exists x.1.1.2.
    - iIntros "[$ (%R & %fv & Hfb & ((%Hl & %fv' & %Hfv' & %Hr) & %HR & %Hfv'') & C)]".
      rewrite Hfv in Hfv' Hfv''. simplify_eq. iExists R, (FVDyn x.1.1.1.1 x.1.1.1.2 x.1.1.2).
      iFrame "Hfb C". iPureIntro. split_and!; [done| |done|done]. by eexists.
  Qed.

  (** The vtable of a trait object has the size and the alignment of its concrete value. *)
  Lemma dyn_impl_vtable {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} (ty: type ℭ) vw x xc tid :
    dyn_match ty vw x xc → dyn_impl Tr α mk ty vw (dyn_vtable x) tid -∗
    ∃ ps, dyn_vtable x ↦ᵛᵗ VTable (mty_size (dyn_mty x)) (mty_align (dyn_mty x)) ps.
  Proof.
    iIntros ((_ & Hm & _)) "(((%ps & Hvtable & _) & _) & _)". iExists ps. by rewrite Hm.
  Qed.

  (** A trait object at a location aligned for its concrete value, with the vtable of its
      impl, has the alignment fact of its metadata. *)
  Lemma vtable_impl_vptr_ok {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) {ℭ} (ty: type ℭ) vw x xc tid l :
    dyn_match ty vw x xc → thin_ptr_aligned l (ty_align ty) →
    vtable_impl Tr ty vw (dyn_vtable x) tid -∗ vptr_ok l x.
  Proof.
    iIntros (HM Hal) "[(%ps & Hvtable & _) _]". have HM' := HM. destruct HM' as (_ & Hm & _).
    iApply (vptr_ok_intro (dyn_ty Tr α mk)); [rewrite (dyn_vmty Tr α mk ty vw x xc HM); exact Hal|].
    rewrite dyn_pmeta /pm_vtable_own /= right_id /vtable_own /= Hm. iSplit; [iPureIntro; apply ty_mty_wf|].
    iExists ps. by rewrite /ty_bsize /ty_align.
  Qed.
End dyn_of.

(** ** The closedness and the substitutions of a method call through a trait object *)
Local Lemma letcalldyn_closed b (i: nat) (ql: list expr) e :
  TCForall (Closed []) ql → Closed (b :b: []) e →
  Closed ("_p" :b: []) (let: "_m" := UnOp (VtableMethodOp i) (UnOp MetaOp (Var "_p")) in
   let: "_s" := UnOp ThinPtrOp (Var "_p") in letcallptr: b := (Var "_m") ((Var "_s") :: ql) in e)%E.
Proof.
  intros Hql He. rewrite /Closed /= !andb_True. split_and!; [|eapply is_closed_weaken; [done|set_solver]|done..].
  eapply Is_true_eq_left, forallb_forall, List.Forall_forall, Forall_impl; [by apply TCForall_Forall|]=> ??.
  eapply Is_true_eq_true, is_closed_weaken=>//. set_solver+.
Qed.

Local Lemma subst_closed_list x v (ql: list expr) :
  TCForall (Closed []) ql → map (subst x v) ql = ql.
Proof. induction 1; [done|]. by rewrite /= is_closed_nil_subst // IHTCForall. Qed.

Local Lemma subst_rec_k x v b e : Closed (b :b: []) e → subst x v (Rec "_k" [b] e) = Rec "_k" [b] e.
Proof. intros. apply is_closed_nil_subst. simpl. eapply is_closed_weaken; [done|set_solver]. Qed.

Local Lemma letcalldyn_subst_p w b (i: nat) ql e : TCForall (Closed []) ql → Closed (b :b: []) e →
  subst "_p" (MLit w) (let: "_m" := UnOp (VtableMethodOp i) (UnOp MetaOp (Var "_p")) in
    let: "_s" := UnOp ThinPtrOp (Var "_p") in letcallptr: b := (Var "_m") ((Var "_s") :: ql) in e)%E =
  (let: "_m" := UnOp (VtableMethodOp i) (UnOp MetaOp (MLit w)) in
    let: "_s" := UnOp ThinPtrOp (MLit w) in letcallptr: b := (Var "_m") ((Var "_s") :: ql) in e)%E.
Proof.
  intros Hql He. have Hm := subst_closed_list "_p" (MLit w) ql Hql.
  have He' := subst_rec_k "_p" (MLit w) b e He. symmetry. rewrite -{1}Hm -{1}He'. done.
Qed.

Local Lemma letcalldyn_subst_m w wm b ql e : TCForall (Closed []) ql → Closed (b :b: []) e →
  subst "_m" (MLit wm) (let: "_s" := UnOp ThinPtrOp (MLit w) in
    letcallptr: b := (Var "_m") ((Var "_s") :: ql) in e)%E =
  (let: "_s" := UnOp ThinPtrOp (MLit w) in letcallptr: b := (MLit wm) ((Var "_s") :: ql) in e)%E.
Proof.
  intros Hql He. have Hm := subst_closed_list "_m" (MLit wm) ql Hql.
  have He' := subst_rec_k "_m" (MLit wm) b e He. symmetry. rewrite -{1}Hm -{1}He'. done.
Qed.

Local Lemma letcalldyn_subst_s wm ws b ql e : TCForall (Closed []) ql → Closed (b :b: []) e →
  subst "_s" (MLit ws) (letcallptr: b := (MLit wm) ((Var "_s") :: ql) in e)%E =
  (letcallptr: b := (MLit wm) ((MLit ws) :: ql) in e)%E.
Proof.
  intros Hql He. have Hm := subst_closed_list "_s" (MLit ws) ql Hql.
  have He' := subst_rec_k "_s" (MLit ws) b e He. symmetry. rewrite -{1}Hm -{1}He'. done.
Qed.

Local Lemma letcalldyn_closed_m w b ql e : TCForall (Closed []) ql → Closed (b :b: []) e →
  Closed ("_m" :b: []) (let: "_s" := UnOp ThinPtrOp (MLit w) in
    letcallptr: b := (Var "_m") ((Var "_s") :: ql) in e)%E.
Proof.
  intros Hql He. rewrite /Closed /= !andb_True. split_and!; [|eapply is_closed_weaken; [done|set_solver]|done..].
  eapply Is_true_eq_left, forallb_forall, List.Forall_forall, Forall_impl; [by apply TCForall_Forall|]=> ??.
  eapply Is_true_eq_true, is_closed_weaken=>//. set_solver+.
Qed.

Local Lemma letcalldyn_closed_s wm b ql e : TCForall (Closed []) ql → Closed (b :b: []) e →
  Closed ("_s" :b: []) (letcallptr: b := (MLit wm) ((Var "_s") :: ql) in e)%E.
Proof.
  intros Hql He. rewrite /Closed /= !andb_True. split_and!; [|eapply is_closed_weaken; [done|set_solver]|done..].
  eapply Is_true_eq_left, forallb_forall, List.Forall_forall, Forall_impl; [by apply TCForall_Forall|]=> ??.
  eapply Is_true_eq_true, is_closed_weaken=>//. set_solver+.
Qed.

Local Lemma letcalldyn_closed_f wl b ql e : TCForall (Closed []) ql → Closed (b :b: []) e →
  Closed ("_f" :b: []) (letcall: b := (Var "_f") ((MLit wl) :: ql) in e)%E.
Proof.
  intros Hql He. rewrite /Closed /= !andb_True. split_and!; [|eapply is_closed_weaken; [done|set_solver]|done..].
  eapply Is_true_eq_left, forallb_forall, List.Forall_forall, Forall_impl; [by apply TCForall_Forall|]=> ??.
  eapply Is_true_eq_true, is_closed_weaken=>//. set_solver+.
Qed.

Local Lemma letcalldyn_subst_f (f: val) wl b ql e : TCForall (Closed []) ql → Closed (b :b: []) e →
  subst "_f" f (letcall: b := (Var "_f") ((MLit wl) :: ql) in e)%E =
  (letcall: b := f ((MLit wl) :: ql) in e)%E.
Proof.
  intros Hql He. have Hm := subst_closed_list "_f" f ql Hql.
  have He' := subst_rec_k "_f" f b e He. symmetry. rewrite -{1}Hm -{1}He'. done.
Qed.

(** The implied bounds of a list of types. *)
Section tyl_E_lemmas.
  Context `{!typeG Σ}.
  Local Lemma tyl_E_cons {𝔄 𝔄l} (t: type 𝔄) (tl: typel 𝔄l) : tyl_E (t +:: tl) = ty_E t ++ tyl_E tl.
  Proof. done. Qed.
  Local Lemma tyl_outlives_E_cons {𝔄 𝔄l} (t: type 𝔄) (tl: typel 𝔄l) κ :
    tyl_outlives_E (t +:: tl) κ = ty_outlives_E t κ ++ tyl_outlives_E tl κ.
  Proof. done. Qed.
  Local Lemma shr_ty_E {𝔄} κ (ty: type 𝔄) : ty_E (&shr{κ} ty) = ty_E ty ++ ty_outlives_E ty κ.
  Proof. done. Qed.
  Local Lemma uniq_ty_E {𝔄} κ (ty: type 𝔄) : ty_E (&uniq{κ} ty) = ty_E ty ++ ty_outlives_E ty κ.
  Proof. done. Qed.
End tyl_E_lemmas.

(** ** Rules: vtables, the size of a trait object *)
Section dyn_rules.
  Context `{!typeG Σ}.

  Local Lemma wp_impl_fn_ptrs {𝔐} (msl: list (method_sig 𝔐)) {ℭ} (ty: type ℭ) vw
      (pl: plistc path (replicate (length msl) (at_thin_ptrₛ (exec_funₛ unitₛ)))) ws al tid E Φ :
    tctx_interp tid (hzip_with (λ _ ty q, q ◁ᵥ ty) (impl_fn_ptrs msl ty vw) pl) al -∗
    (∀ ps, ([∗ list] p; ms ∈ ps; msl, ∃ f, p ↦ᶠ f ∗ □ fun_own (impl_fn ms ty vw) (f, ()) tid f) -∗
      WP MkTuple (MLit <$> (ws ++ (VPtr <$> ps))) @ E {{ Φ }}) -∗
    WP MkTuple ((MLit <$> ws) ++ pl) @ E {{ Φ }}.
  Proof.
    revert ws. induction msl as [|ms msl IH]; intros ws.
    { iIntros "_ Wp". iSpecialize ("Wp" $! [] with "[//]"). by rewrite /= !app_nil_r. }
    destruct pl as [p pl], al as [a al]. iIntros "[p pl] Wp".
    have ->: MkTuple ((MLit <$> ws) ++ p :: pl) = fill_item (MkTupleCtx (MLitV <$> ws) pl) p.
    { by rewrite /= -list_fmap_compose. }
    iApply wp_bind. iApply (wp_val with "p"). iIntros (w d Hp Hw) "_ [Hf #Fun]".
    have [-> _] := fn_ptr_ty_val_inv _ _ _ Hw.
    have ->: fill_item (MkTupleCtx (MLitV <$> ws) pl) (MLitV (VPtr a.1)) =
      MkTuple ((MLit <$> (ws ++ [VPtr a.1])) ++ pl).
    { by rewrite /= -list_fmap_compose fmap_app -assoc. }
    iApply (IH with "pl"). iIntros (ps) "Ms". rewrite -assoc /=.
    iApply ("Wp" $! (a.1 :: ps)). iFrame "Ms". iExists a.2.1. iFrame "Hf".
    by destruct a as [? [? []]].
  Qed.

  (** [VtableAlloc]: a new vtable of the impl [ty], [vw] of [Tr], from the function pointers of
      its methods ([Constant::VTablePointer], allocated once). The vtable pins the impl
      ([vtable_pin]). The location is chosen by the machine (demonically). *)
  Lemma type_vtable_alloc_instr {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
      (ql: list expr) (pl: plistc path _) E L I :
    IntoPlistc ql pl →
    typed_instr E L I (hzip_with (λ _ ty q, q ◁ᵥ ty) (impl_fn_ptrs Tr.(tr_methods) ty vw) pl)
      (VtableAlloc (ty_bsize ty) (ty_align ty) (MkTuple ql))
      (λ v, +[v ◁ᵥ vtable_ptr_ty Tr ty vw]) (λ post _, λ mask π, ∀ l, post -[(l, ())] mask π).
  Proof.
    move=> ->. iIntros (tid post mask iκs al) "_ _ _ _ _ _ L I T Obs".
    iDestruct (invctx_interp_gcells with "I") as "[[_ #VP] I]".
    iMod persistent_time_receipt_0 as "#⧖".
    wp_bind (MkTuple _). iApply (wp_impl_fn_ptrs _ _ _ _ [] with "T"). iIntros (ps) "#Ms".
    eapply (tac_wp_pure []); [apply (pure_mk_tuple (VPtr <$> ps))|done|tc_solve|simpl; iApply wp_value].
    have Hwf := ty_mty_wf ty.
    iApply (wp_vtable_alloc_inv _ vtpinN _ (λ l, vtable_pin ty vw l));
      [solve_ndisj|by apply mty_align_pow2|by apply mty_align_divide|..].
    { iFrame "VP". iIntros "!>" (X l) "(%mp & %Hdom & Auth) %Hl #Hvtable".
      iMod (saved_pred_alloc (ty_preds ty) DfracDiscarded) as (γ) "#S"; [done|].
      iMod (ghost_map_insert_persist l.1 (existT (P:=λ p: syn_type * syn_type, p.1 →ₛ p.2) (ℭ, 𝔐) vw, γ)
        with "Auth") as "[Auth #K]".
      { apply not_elem_of_dom. by rewrite Hdom. }
      iModIntro. iSplitL "Auth".
      { iExists _. iFrame "Auth". iPureIntro. by rewrite dom_insert_L Hdom. }
      iExists γ. by iFrame "K S". }
    iIntros "!>" (l) "(%Hv & #Hvtable & #Pin)".
    iExists -[(l, ())]. iFrame "L I". iSplitR "Obs".
    - iSplitL; [|done]. iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ (VPtr l) 0); [|done|by rewrite -ty_val_eq /= /ptr_val decide_True].
      iSplit; [done|]. simpl. iFrame "Pin". iExists ps. by iFrame "Hvtable Ms".
    - iApply (proph_obs_impl with "Obs"). auto.
  Qed.

  (** [size_of_val(&*r)] for [r: &dyn Tr] (MiniRust's [ComputeSize] of a trait object): the
      size in the vtable, that of the concrete MiniRust type. *)
  Lemma type_size_of_val_dyn_instr {𝔐} (Tr: trait_spec 𝔐) α mk κ p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)] (UnOp (SizeOfOp LSDyn) (UnOp MetaOp p))
      (λ v, +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk); v ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (mty_size (dyn_mty a.2))]).
  Proof.
    iIntros (tid post mask iκs [[l x] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_at_thin_ptr_gen in Hw as (-> & Hl & Hn).
    destruct d as [|d']; [done|].
    iPoseProof "Own" as "Own'". iDestruct "Own'" as "(%Hvv & _ & _ & Shr)".
    iDestruct "Shr" as (ℭ ty vw xc) "((((%ps & Hvtable & _) & _) & _) & %M & _)".
    destruct M as (_ & Hm & _ & _).
    wp_bind (UnOp MetaOp _).
    eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    wp_bind (UnOp (SizeOfOp LSDyn) _). iApply (wp_vtable_size with "Hvtable"). iIntros "!> _".
    have Hsz : vtable_size (VTable (ty_bsize ty) (ty_align ty) ps) = mty_size (dyn_mty x).
    { by rewrite /= Hm. }
    rewrite Hsz.
    iExists -[(l, x); Z.of_nat (mty_size (dyn_mty x))]. iFrame "Obs". iSplitR; [|iSplitR; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ (S d')); [|done|done].
      by iFrame "⧖ Own".
    - rewrite tctx_val_val. iExists (S d'). iFrame "⧖". iPureIntro. apply int_ty_val.
      move: Hvv. rewrite /ty_vvalid /= /ty_vsize -ty_vmty_eq /syn_vmty /=.
      change x.1.1.1.2 with (dyn_mty x). rewrite /vtable_mty Hm.
      rewrite (_ : mty_wfb (ty_mty ty) = true); [|apply Is_true_true_1, mty_wfb_correct, ty_mty_wf].
      rewrite /ptr_valid_range /int_in_range /=. lia.
  Qed.
  (** [align_of_val(&*r)] for [r: &dyn Tr] (MiniRust's [ComputeAlign] of a trait object): the
      alignment in the vtable, that of the concrete MiniRust type, as a [usize]
      (a precondition). *)
  Lemma type_align_of_val_dyn_instr {𝔐} (Tr: trait_spec 𝔐) α mk κ p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)] (UnOp (AlignOfOp LSDyn) (UnOp MetaOp p))
      (λ v, +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk); v ◁ᵥ int_ty usize])
      (λ post '-[a], λ mask π, int_in_range usize (Z.of_nat (mty_align (dyn_mty a.2))) ∧
        post -[a; Z.of_nat (mty_align (dyn_mty a.2))] mask π).
  Proof.
    iIntros (tid post mask iκs [[l x] []]) "_ _ _ #PROPH _ _ $ $ [p _] #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %(π0 & Hr & _); [done|].
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_at_thin_ptr_gen in Hw as (-> & Hl & Hn).
    destruct d as [|d']; [done|].
    iPoseProof "Own" as "Own'". iDestruct "Own'" as "(_ & _ & _ & Shr)".
    iDestruct "Shr" as (ℭ ty vw xc) "(I & %M & _)".
    iDestruct (dyn_impl_vtable with "I") as (ps) "Hvtable"; [done|].
    wp_bind (UnOp MetaOp _).
    eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    iApply (wp_vtable_align with "Hvtable"). iIntros "!> _". simpl.
    iExists -[(l, x); Z.of_nat (mty_align (dyn_mty x))]. iSplitR; [iSplitR; [|iSplitR; [|done]]|].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ (S d')); [|done|done].
      by iFrame "⧖ Own".
    - rewrite tctx_val_val. iExists (S d'). iFrame "⧖". iPureIntro. by apply int_ty_val.
    - iApply (proph_obs_impl with "Obs"). by intros ? [_ ?].
  Qed.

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
  Proof.
    intros -> Hα HE Hs Hy HA.
    iIntros (tid post mask iκs [[[l bs] xc] [[vtable []] []]]) "#LFT _ #TIME _ _ #E L $ (p & q & _) Obs".
    iDestruct (Hα with "L") as "#Hα". iDestruct (HE with "L") as "#HE". iFrame "L".
    iDestruct ("Hα" with "E") as "#Hα'". iDestruct ("HE" with "E") as "#HE'".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    inv_ptr_val Hw. cbn [of_val].
    wp_bind q. iApply (wp_val with "q"). iIntros (wq dq Hq Hwq) "_ #Vtable".
    have [-> Hvtable] : wq = VPtr vtable ∧ ptr_valid vtable.
    { rewrite -ty_val_eq in Hwq. by apply syn_val_vtable_ptr in Hwq. }
    destruct d as [|d]; [done|].
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 (S (S d)) with "⧗") as "[⧗c ⧗]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (S (S (S (S d)))) with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗ ⧖") as "#⧖'"; [solve_ndisj|].
    iEval (rewrite /= vbytes_frz_sized own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & Gho)".
    iDestruct (vptr_ok_salign with "Vp") as %Hal.
    iAssert ⌜is_Some (ty.(ty_fval) xc)⌝%I as %Hfv.
    { iDestruct "Bytes" as "[_ (%R & %fv & _ & %HB & _)]". destruct HB as (_ & _ & ?).
      iPureIntro. by eexists. }
    set xd := dyn_of ty vw vtable (d, S d) xc.
    have HM : dyn_match ty vw xd xc by apply dyn_of_match.
    have Hval : (own_ty 0 (dyn_ty Tr α mk)).(ty_val) ((l, bs), xd) = Some (VWPtr l (VMVtable vtable)).
    { rewrite -ty_val_eq. apply syn_val_box_gen. split_and!; [done|done|done]. }
    iAssert ((own_ty 0 (dyn_ty Tr α mk)).(ty_gho_own) ((l, bs), xd) (S (S (S d))) (S (S (S d))) tid)%I
      with "[Bytes Free Gho]" as "Own'".
    { rewrite /= (dyn_vbytes_frz Tr α mk ty vw xd xc) // own_blk_unsized; [|intros H; exact H].
      rewrite own_al_vmty /ty_vvalid /= /ty_vsize (dyn_vmty Tr α mk ty vw xd xc HM).
      iFrame "Bytes Free".
      iSplitR; [iSplit; [done|iApply (vtable_impl_vptr_ok Tr α mk ty vw xd xc with "Vtable");
        [done|by rewrite ty_align_eq]]|].
      iNext. iSplit; [iPureIntro; simpl; lia|]. iExists ℭ, ty, vw, xc. iSplitR "Gho"; [|by iSplit].
      iFrame "Vtable Hα' HE'". iPureIntro. done. }
    (* The check of the constructed pointer, from the law of the box. *)
    iApply (wp_wand with "[£ Own']").
    { iApply (wp_construct_wide_ty (own_ty 0 (dyn_ty Tr α mk)) _ _ _ _ _ tid True%I
        with "LFT [] [//] £ Own'"); [solve_ndisj|done|exact Hval|done|].
      iIntros (H). exfalso. by apply H. }
    iIntros (v) "(-> & _ & Own')".
    iExists -[((l, bs), xd)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π Hpost. apply Hpost. }
    iSplit; [|done]. rewrite tctx_val_val. iExists (S (S (S d))). iSplit; [done|].
    iSplit; [iApply (persistent_time_receipt_mono with "⧖'"); lia|]. done.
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
  Proof.
    intros Alv Hα HE Hs Hy HA.
    iIntros (tid post mask iκs [[l xc] [[vtable []] []]]) "#LFT #LCNT #TIME _ _ #E L $ (p & q & _) Obs".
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
    iDestruct "Own" as "(%Hv & #Vp & #Bytes & #Shr)".
    iDestruct (vptr_ok_salign with "Vp") as %Hal.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken ((S d + 1) + S (S d)) with "£") as "[£ £c]";
      [rewrite /advance_credits; nia|].
    iDestruct (vbytes_grd_trans_r with "Alv Bytes") as "BytesL".
    iMod (vbytes_grd_fval with "BytesL L £") as "[$ %Hfv]"; [solve_ndisj|].
    set xd := dyn_of ty vw vtable (0, 0) xc.
    have HM : dyn_match ty vw xd xc by apply dyn_of_match.
    have Hvs : ty_vsize (dyn_ty Tr α mk) xd = ty_bsize ty.
    { by rewrite /ty_vsize (dyn_vmty Tr α mk ty vw xd xc HM). }
    have Hval : (shr_ty κ (dyn_ty Tr α mk)).(ty_val) (l, xd) = Some (VWPtr l (VMVtable vtable)).
    { rewrite -ty_val_eq. apply syn_val_at_thin_ptr_gen. split_and!; [done|done|done]. }
    iAssert ((shr_ty κ (dyn_ty Tr α mk)).(ty_gho_own) (l, xd) (S d) (S d) tid)%I as "#Own'".
    { rewrite /= /by_succ. iSplit.
      { iPureIntro. rewrite ty_vvalid_unsized; [|intros H; exact H]. rewrite Hvs.
        rewrite ty_vvalid_sized in Hv. by split. }
      iSplit; [iApply (vtable_impl_vptr_ok Tr α mk ty vw xd xc with "Vtable"); [done|by rewrite ty_align_eq]|].
      iSplit.
      - rewrite /shr_ty_own /vbytes_grd. iDestruct "Bytes" as "[_ (%fbs & G)]". iSplit.
        { iPureIntro. rewrite ty_vvalid_unsized; [|intros H; exact H]. rewrite Hvs.
          rewrite ty_vvalid_sized in Hv. by split. }
        iExists fbs. rewrite (dyn_vbytes_frz Tr α mk ty vw xd xc) // -vbytes_frz_sized //.
      - iExists ℭ, ty, vw, xc. iFrame "Vtable Hα' HE'". iSplit; [done|]. iSplit; [done|].
        iExists d, (S d). by iFrame "Shr". }
    (* The check of the constructed pointer, from the law of the reference (a trait object is
       not [Freeze]: no guard). *)
    iApply (wp_wand with "[£c]").
    { iApply (wp_construct_wide_ty (shr_ty κ (dyn_ty Tr α mk)) _ _ _ _ _ tid True%I
        with "LFT [] [//] £c Own'"); [solve_ndisj|done|exact Hval|done|].
      iIntros (H). exfalso. by apply H. }
    iIntros (v) "(-> & _ & _)".
    iExists -[(l, xd)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π Hpost. apply Hpost. }
    iSplit; [|done]. rewrite tctx_val_val. iExists (S d). by iFrame "⧖ Own'".
  Qed.

  (** Freeing a box of a trait object: its block has the size of the vtable, and it is
      aligned to the alignment of the vtable (MiniRust's [ComputeSize] and [ComputeAlign] of
      the metadata of the box, as Rust's drop of a [Box<dyn Tr>]). The concrete value is
      dropped without being resolved. *)
  Lemma type_delete_own_dyn_instr {𝔐} (Tr: trait_spec 𝔐) α mk n p E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n (dyn_ty Tr α mk)]
      (new_delete.delete [UnOp (SizeOfOp LSDyn) (UnOp MetaOp p);
        UnOp (AlignOfOp LSDyn) (UnOp MetaOp p); UnOp ThinPtrOp p])%E
      (λ _, +[]) (λ post _, post -[]).
  Proof.
    iIntros (tid post mask iκs [[[l bs] x] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [p _] Obs".
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    rewrite -ty_val_eq in Hw. apply syn_val_box_gen in Hw as (-> & Hl & Hn).
    cbn [fst snd] in Hn, Hp |- *.
    destruct d as [|d]; [done|]. iEval (rewrite /=) in "Own".
    iDestruct "Own" as "(Bytes & (Free & %Hvv & _) & Gho)".
    wp_bind (UnOp MetaOp _).
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + 1) with "£") as "(£1 & £2)"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£1 Gho") as "[_ (%ℭ & %ty & %vw & %xc & #Im & %M & _)]".
    iDestruct (dyn_impl_vtable with "Im") as (ps) "#Hvtable"; [done|]. rewrite /dyn_vtable.
    iDestruct "Hvtable" as "#Hvtable".
    iEval (rewrite (dyn_vbytes_frz Tr α mk ty vw x xc) //) in "Bytes".
    iDestruct (bytes_frz_own with "Bytes") as "Bytes".
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    iMod (bytes_own_forget with "GC £2 Bytes") as (bs') "[Hbs %Hlen]"; [solve_ndisj|].
    eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    wp_bind (UnOp (SizeOfOp LSDyn) _). iApply (wp_vtable_size with "Hvtable"). iIntros "!> _".
    wp_bind (UnOp MetaOp _). wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    wp_bind (UnOp (AlignOfOp LSDyn) _). iApply (wp_vtable_align with "Hvtable"). iIntros "!> _".
    wp_bind (UnOp ThinPtrOp _). wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    have Hm : dyn_mty x = ty_mty ty by apply M.
    have Hs : ty_vsize (dyn_ty Tr α mk) x = mty_size (dyn_mty x).
    { by rewrite /ty_vsize (dyn_vmty Tr α mk ty vw x xc M) Hm. }
    rewrite own_blk_unsized; [|intros H; exact H].
    rewrite own_al_vmty (dyn_vmty Tr α mk ty vw x xc M) Hs freeable_sz_full /=.
    iApply (wp_delete_bytes bs' with "[Hbs Free]");
      [solve_ndisj|by rewrite Hlen /ty_bsize Hm|rewrite Hm; apply (mty_align_pow2 _ (ty_mty_wf ty))|..].
    { iFrame "Hbs". rewrite Hlen /ty_bsize -Hm. iDestruct "Free" as "[$|%Hz]"; iRight; iPureIntro; done. }
    iIntros "!> _". iExists -[]. iFrame "L I". iSplit; [done|]. done.
  Qed.

  (** A call of the method [i] (with a receiver [&self]) of a trait object [p: &dyn Tr]:
      the function of the method in the vtable is called at the concrete receiver, whose type
      is hidden. Its specification is that of the method at the model of the trait object.
      The implied bounds of the call are those of the signature of the method at
      [Self = dyn Tr + α]; the ones of the concrete type come from the impl ([dyn_impl]). *)
  Lemma type_letcall_dyn_shr {𝔐 ℭl 𝔇l 𝔈} (Tr: trait_spec 𝔐) α mk i 𝔄l 𝔅
      (ityl: lft → typel 𝔄l) (oty: lft → type 𝔅) spec κ p ql ql' Il ϝ'
      (T: tctx ℭl) (T': tctx 𝔇l) b e trx tr E L (C: cctx 𝔈)
      `{!IntoPlistc ql ql', !Closed (b :b: []) e} :
    Tr.(tr_methods) !! i = Some (MSig RShr 𝔄l 𝔅 ityl oty spec) →
    TCForall (Closed []) ql → Forall (lctx_lft_alive E L) L.*1.*1 →
    lctx_ictx_alive E L (InvCtx Il ϝ' AtomicClosed) →
    (∀ ϝ, elctx_sat (map (λ κ', ϝ ⊑ₑ κ') L.*1.*1 ++ E) L
      (fp_E (FP (λ ϝ, [ϝ ⊑ₑ κ]) (&shr{κ} (dyn_ty Tr α mk) +:: ityl κ)%T (oty κ) AtomicClosed) ϝ)) →
    tctx_extract_ctx E L (p ◁ᵥ &shr{κ} (dyn_ty Tr α mk) +::
      hzip_with (λ _ ty q, q ◁ᵥ ty) (ityl κ) ql') T T' trx →
    (∀ ret: val, typed_body E L (InvCtx Il ϝ' AtomicClosed) C (ret ◁ᵥ oty κ +:: T')
      (subst' b ret e) tr) -∗
    typed_body E L (InvCtx Il ϝ' AtomicClosed) C T (letcalldyn: b := p .{ i } ql in e)
      (trx ∘ (λ post '(r -:: adl) mask π, let '(al, dl) := psep adl in
        spec (λ v, tr post (v -:: dl)) (λ _ _, False%type) (dyn_model r.2) al mask π)).
  Proof.
    move=> Hi Clql HL Hictx Hϝ Ex. iIntros "e". iApply (typed_body_tctx_incl trx); [done|].
    iIntros (tid [[l x] adl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [p T] #Obs".
    move: (papp_ex adl) => [al [dl ->]]. iDestruct "T" as "[Targs T']".
    have ? := letcalldyn_closed b i ql e _ _.
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    rewrite -ty_val_eq in Hw. apply syn_val_at_thin_ptr_gen in Hw as (-> & Hl & Hn).
    destruct d as [|d']; [done|].
    iDestruct "Own" as "(%Hvv & #Vpd & #Bytes & Shr)".
    iDestruct "Shr" as (ℭ ty vw xc) "(#Im & %M & %d0 & %g0 & %Hle & #Shr)".
    iDestruct "Im" as "(#Vtable & #Hα & #HE & %Hs & %Hy & _)".
    iDestruct "Vtable" as "[(%ps & #Hvtable & #Ms) #Pin]".
    iDestruct (big_sepL2_length with "Ms") as %Hlen.
    have [m Hm] : is_Some (ps !! i).
    { apply lookup_lt_is_Some_2. rewrite Hlen. by eapply lookup_lt_Some. }
    iDestruct (big_sepL2_lookup with "Ms") as (f) "[#Hf #Fun]"; [done|done|].
    cbn [fst snd]. rewrite dyn_pmeta /=. wp_let. rewrite letcalldyn_subst_p //.
    have ? := letcalldyn_closed_m (VWPtr l (VMVtable (dyn_vtable x))) b ql e _ _.
    wp_bind (UnOp MetaOp _). eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    wp_bind (UnOp (VtableMethodOp i) _). iApply (wp_vtable_method with "Hvtable"); [done|]. iIntros "!> _".
    wp_let. rewrite letcalldyn_subst_m //.
    have ? := letcalldyn_closed_s (VPtr m) b ql e _ _.
    wp_bind (UnOp ThinPtrOp _). eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value. wp_let. rewrite letcalldyn_subst_s //.
    have ? := letcalldyn_closed_f (VPtr l) b ql e _ _.
    wp_bind (FnLoad _). iApply (wp_fn_load with "Hf"). iIntros "!> _". wp_let.
    rewrite letcalldyn_subst_f //.
    have ? : Sized ℭ by apply M.
    have Hmod : dyn_model x = vw ~~$ₛ xc by apply M.
    have Hmty : dyn_mty x = ty_mty ty by apply M.
    set fp := (λ κ', FP (λ ϝ, [ϝ ⊑ₑ κ']) (shr_ty κ' ty +:: ityl κ') (oty κ') AtomicClosed).
    set fp' := (λ κ', FPg (λ ϝ, fp_E (FP (λ ϝ, [ϝ ⊑ₑ κ']) (shr_ty κ' (dyn_ty Tr α mk) +:: ityl κ')
      (oty κ') AtomicClosed) ϝ) (shr_ty κ' ty +:: ityl κ') (oty κ') AtomicClosed (Some [])).
    set spec' := (λ (_: ~~unitₛ) post pu (al: plist (~~) (at_thin_ptrₛ ℭ :: 𝔄l)),
      let '(r -:: al') := al in spec post pu (vw ~~$ₛ r.2) al').
    iAssert (□ ∀ κ' ϝ, elctx_interp (fp_E (fp' κ') ϝ) -∗ elctx_interp (fp_E (fp κ') ϝ))%I as "#Weak".
    { iIntros "!>" (κ' ϝ) "H". rewrite /fp_E. cbn [fp_E_ex fp_live fp_ityl fp_oty].
      rewrite app_nil_r !tyl_E_cons !tyl_outlives_E_cons !shr_ty_E !big_sepL_app.
      iDestruct "H" as "($ & ((_ & Hκα) & $) & (Hϝd & $) & $ & $)". iFrame "HE".
      rewrite !elctx_interp_ty_outlives_E.
      iAssert (κ' ⊑ ty_lft ty)%I as "#Hκ".
      { iApply (llftl_incl_trans with "Hκα"). iApply (llftl_incl_trans with "[] Hα").
        iApply llftl_intersect_incl_l. }
      iAssert (ϝ ⊑ κ')%I as "#Hϝκ".
      { iApply (llftl_incl_trans with "Hϝd"). iApply llftl_intersect_incl_l. }
      iSplit; [done|]. iApply (llftl_incl_glb with "Hϝκ"). by iApply (llftl_incl_trans with "Hϝκ"). }
    iAssert (tctx_elt_interp tid (of_val f ◁ᶠ fn false fp' spec') (f, ())) as "Pf".
    { rewrite tctx_fun_val. iDestruct "Fun" as (d1) "(_ & ⧖1 & G)". iExists d1. iFrame "⧖1".
      iSplit; [done|]. rewrite /= /tc_opaque.
      iDestruct "G" as "(%fb & %kb & %kub & %bl & %e' & %H & %Hx & #Body)".
      iExists fb, kb, kub, bl, e', H. iSplit; [done|]. iIntros "!> !>" (y ϝ k ku wl).
      iIntros (tid' xl' mask' post' iκs') "LFT' LCNT' TIME' PROPH' UNIQ' #E'".
      iApply ("Body" with "LFT' LCNT' TIME' PROPH' UNIQ' [E']"). iApply ("Weak" $! y ϝ with "E'"). }
    iPoseProof (type_letcall (A:=lft) κ fp' spec' (of_val f) (MLit (VPtr l) :: ql)
      (MLit (VPtr l) -:: ql') Il ϝ' ((of_val f ◁ᶠ fn false fp' spec') +::
        hzip_with (λ _ ty q, q ◁ᵥ ty) (fp' κ).(fp_ityl) (MLit (VPtr l) -:: ql') h++ T') T' b e id tr
      E L C with "e") as "Hb"; [exact HL|exact Hictx|apply tctx_incl_refl| |].
    { intros ϝ. rewrite /fp_E /= app_nil_r. apply Hϝ. }
    iAssert (tctx_elt_interp tid (MLitV (VPtr l) ◁ᵥ &shr{κ} ty) (l, xc)) as "Pl".
    { rewrite tctx_val_val. iExists (S d'). iFrame "⧖". iSplit.
      { iPureIntro. rewrite -ty_val_eq. by apply syn_val_at_thin_ptr. }
      have Hvs : ty_vsize (dyn_ty Tr α mk) x = ty_bsize ty.
      { by rewrite /ty_vsize (dyn_vmty Tr α mk ty vw x xc M). }
      have Hv : ty_vvalid ty l xc.
      { rewrite ty_vvalid_sized. move: Hvv. rewrite ty_vvalid_unsized; [|intros H; exact H].
        rewrite Hvs. by intros []. }
      rewrite /= /by_succ. iSplit; [done|]. iSplit.
      { iDestruct (vptr_ok_aligned (dyn_ty Tr α mk) with "Vpd") as %Ha.
        rewrite (dyn_vmty Tr α mk ty vw x xc M) in Ha.
        rewrite (vptr_ok_sized (𝔄:=ℭ) l xc); [|exact (proj1 M)]. rewrite -(ty_align_eq ty). by iPureIntro. }
      iSplit.
      - rewrite /shr_ty_own /vbytes_grd. iDestruct "Bytes" as "[_ (%fbs & G)]". iSplit; [done|].
        iExists fbs. rewrite vbytes_frz_sized -(dyn_vbytes_frz Tr α mk ty vw x xc) //.
      - iApply (ty_shr_depth_mono with "Shr"); lia. }
    rewrite /typed_body.
    iApply ("Hb" $! tid ((f, ()) -:: (l, xc) -:: al -++ dl) with "LFT LCNT TIME PROPH UNIQ E L I C [Pf Pl Targs T']").
    { iFrame "Pf Pl Targs T'". }
    iApply (proph_obs_impl with "Obs") => π /=. rewrite !papp_sepl !papp_sepr Hmod. done.
  Qed.

  (** A call of the method [i] (with a receiver [&mut self]) of a trait object
      [p: &mut dyn Tr]: the unique borrow of the trait object is replaced by a unique borrow
      of the concrete value at the concrete type (whose final value gives the final value of
      the trait object back through the view, which is prophecy-injective, [dyn_impl]), and
      the function of the method in the vtable is called at it. Its specification is that of
      the method at the current model of the trait object and at any final model that is the
      final model of the trait object (at the prophecy assignment of the specification).
      The lifetime of the borrow must be alive. *)
  Lemma type_letcall_dyn_uniq {𝔐 ℭl 𝔇l 𝔈} (Tr: trait_spec 𝔐) α mk i 𝔄l 𝔅
      (ityl: lft → typel 𝔄l) (oty: lft → type 𝔅) spec κ p ql ql' Il ϝ'
      (T: tctx ℭl) (T': tctx 𝔇l) b e trx tr E L (C: cctx 𝔈)
      `{!IntoPlistc ql ql', !Closed (b :b: []) e} :
    Tr.(tr_methods) !! i = Some (MSig RUniq 𝔄l 𝔅 ityl oty spec) →
    TCForall (Closed []) ql → Forall (lctx_lft_alive E L) L.*1.*1 →
    lctx_ictx_alive E L (InvCtx Il ϝ' AtomicClosed) → lctx_lft_alive E L κ →
    (∀ ϝ, elctx_sat (map (λ κ', ϝ ⊑ₑ κ') L.*1.*1 ++ E) L
      (fp_E (FP (λ ϝ, [ϝ ⊑ₑ κ]) (&uniq{κ} (dyn_ty Tr α mk) +:: ityl κ)%T (oty κ) AtomicClosed) ϝ)) →
    tctx_extract_ctx E L (p ◁ᵥ &uniq{κ} (dyn_ty Tr α mk) +::
      hzip_with (λ _ ty q, q ◁ᵥ ty) (ityl κ) ql') T T' trx →
    (∀ ret: val, typed_body E L (InvCtx Il ϝ' AtomicClosed) C (ret ◁ᵥ oty κ +:: T')
      (subst' b ret e) tr) -∗
    typed_body E L (InvCtx Il ϝ' AtomicClosed) C T (letcalldyn: b := p .{ i } ql in e)
      (trx ∘ (λ post '(r -:: adl) mask π, let '(al, dl) := psep adl in
        ∀ fut: proph_asn → 𝔐, fut π = (uniq_bor_future r π).2 →
        spec (λ v, tr post (v -:: dl)) (λ _ _, False)
          (dyn_model (uniq_bor_current r), fut) al mask π)%type).
  Proof.
    move=> Hi Clql HL Hictx Alv Hϝ Ex. iIntros "e". iApply (typed_body_tctx_incl trx); [done|].
    iIntros (tid [[[[[[l x] ξi] d] g] idx] adl] mask post iκs)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [p T] #Obs".
    move: (papp_ex adl) => [al [dl ->]]. iDestruct "T" as "[Targs T']".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    have ? := letcalldyn_closed b i ql e _ _.
    iDestruct (tctx_val_elim with "p") as (vp Hp w D [-> Hw]) "[#⧖ Uniq]".
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor_gen in Hw as (-> & Hl & _).
    iDestruct "Uniq" as "(#Incl & %Hvv & #Vp & [%Hle1 %Hle2] & Body)".
    wp_bind p. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    rewrite dyn_pmeta /=. wp_let. rewrite letcalldyn_subst_p //.
    have ? := letcalldyn_closed_m (VWPtr l (VMVtable (dyn_vtable x))) b ql e _ _.
    wp_bind (UnOp MetaOp _).
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    iDestruct (cumulative_time_receipt_mono 3 with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep 1 2 with "⧗") as "[⧗1 ⧗2]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖") as "(_ & £)"; [solve_ndisj|].
    iDestruct (lc_weaken (1 + 1) with "£") as "[£1 £2]"; [rewrite /advance_credits; nia|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γ)
      "(H1 & H2 & #Ghalf & #Gκ & #Halfback)"; [solve_ndisj|].
    iAssert (fractional.half γ &&{↑NllftG}&&> @[ty_lft (dyn_ty Tr α mk)])%I as "#Gα".
    { iApply (guards_transitive with "Gκ Incl"). }
    (* The impl, from the current value of the borrow. *)
    iMod (uniq_body_acc_lazy with "LFT UNIQ Gκ Body H1") as "(P & ⧗b & Close)"; [solve_ndisj..|].
    iMod (uniq_payload_force with "Gα H2 £1 P") as "(H2 & #⧖x & Own & Pt)"; [solve_ndisj|].
    iDestruct "Own" as "[%Hdd (%ℭ & %ty & %vw & %xc0 & #Im & %M0 & Oc)]".
    iSpecialize ("Close" $! x d g with "[//] [⧖x Oc Pt] ⧗b").
    { iApply uniq_payload_intro_later. iNext. iFrame "⧖x Pt". iSplit; [done|].
      iExists ℭ, ty, vw, xc0. by iFrame "Im Oc". }
    iMod (fupd_mask_mono with "Close") as "[Body H1]"; [solve_ndisj|].
    have ? : Sized ℭ by apply M0.
    have Hmty : dyn_mty x = ty_mty ty by apply M0.
    iDestruct "Im" as "#(Vtable & Hα & HE & %Hs & %Hy & %HA)".
    have HA' : view_proph_inj vw by apply HA; eapply tr_uniq_lookup.
    iDestruct "Vtable" as "[(%ps & #Hvtable & #Ms) #Pin]".
    (* The borrow of the concrete value. *)
    set vtable := dyn_vtable x.
    iMod (uniq_body_transform_gen (dyn_ty Tr α mk) ty x xc0 PMThin d g ξi idx κ tid l l _
      (fractional.half γ)
      (λ y _ d1 g1, dyn_of ty vw vtable (d1, g1) y) (λ v _, ((vtable, dyn_mty x), vw $ₛ v)) id
      (λ d1 g1, (S (S d1), g1)) (λ _ w' w, ⌜w = FVDyn vtable (dyn_mty x) w'⌝)%I
      (λ y, ⌜dyn_match ty vw x y⌝)%I
      with "LFT PROPH UNIQ [] [⧗2 £2] Gκ H1 Body") as (xc ζi ζidx) "(%M & _ & #Obs2 & _ & Body & H1)".
    { solve_ndisj. }
    { intros v bs Hv Hb. rewrite /= /vtable_mty Hmty.
      rewrite (_ : mty_wfb (ty_mty ty) = true); [|apply Is_true_true_1, mty_wfb_correct, ty_mty_wf].
      rewrite (pbrel_length v bs Hb). by rewrite -(ty_bsize_eq ty). }
    { done. }
    { intros. change (PMVtable vtable (ty_mty ty) = syn_pmeta x). by rewrite dyn_pmeta Hmty. }
    { iApply (llftl_incl_trans with "[] Hα"). iApply llftl_intersect_incl_l. }
    { iIntros (G' ?) "#G'κ G' P".
      iMod (uniq_payload_force with "[] G' £2 P") as "(G' & #⧖' & Own & Pt)";
        [rewrite /lazyE; solve_ndisj| |].
      { iApply (guards_transitive with "G'κ Incl"). }
      iDestruct "Own" as "[%Hdd' (%ℭ' & %ty' & %vw' & %xc & #Im' & %M' & Oc)]".
      iDestruct "Im'" as "#([_ Pin'] & _)".
      iDestruct (vtable_pin_synty with "Pin Pin'") as %->.
      iDestruct (vtable_pin_agree with "Pin Pin'") as "[-> _]".
      iDestruct (vtable_pin_own with "Pin Pin' Oc") as "Oc".
      have M : dyn_match ty vw x xc.
      { destruct M' as (Hsz & Hm & Hf & Hmod). split_and!; [done| | |done].
        - by rewrite Hm -!ty_mty_eq.
        - by rewrite -(ty_fval_eq ty) (ty_fval_eq ty'). }
      iModIntro. iExists xc. iFrame "G'". iSplit; [iPureIntro; by apply syn_pmeta_sized|].
      iSplit; [done|]. iSplitL "Oc Pt".
      { iApply uniq_payload_intro_later. iNext. iFrame "⧖'".
        iDestruct (ty_gho_own_depth_mono _ _ _ d g with "Oc") as "[$ _]"; [lia|lia|].
        rewrite /rbytes !vbytes_own_frz. iDestruct "Pt" as (fbs) "Pt". iExists fbs.
        by rewrite (dyn_vbytes_frz Tr α mk ty vw x xc) // vbytes_frz_sized. }
      iSplitL "⧗2".
      { iIntros (d1 g1) "⧖1".
        iMod (cumulative_persistent_time_receipt with "TIME ⧗2 ⧖1") as "#⧖2";
          [rewrite /lazyE; solve_ndisj|].
        iModIntro. iApply (persistent_time_receipt_mono with "⧖2"). simpl. lia. }
      iSplitR.
      { iIntros (w' fbs') "(%y & %Hyf & %Hpm & B)". iModIntro.
        iExists (FVDyn vtable (dyn_mty x) w'). iSplitL; [|done].
        have My : dyn_match ty vw (dyn_of ty vw vtable (0, 0) y) y by apply dyn_of_match; eexists.
        iExists (dyn_of ty vw vtable (0, 0) y). iSplit.
        { iPureIntro. rewrite /= Hyf /= Hmty. done. }
        iSplit; [iPureIntro; change (PMVtable vtable (ty_mty ty) = syn_pmeta x); by rewrite dyn_pmeta Hmty|].
        by rewrite (dyn_vbytes_frz Tr α mk ty vw _ y) // -vbytes_frz_sized. }
      iIntros (y1 fbs1 d1 g1 w' w Hy1 _) "-> Gho". iModIntro.
      have My : dyn_match ty vw (dyn_of ty vw vtable (d1, g1) y1) y1 by apply dyn_of_match; eexists.
      iSplit. { iPureIntro. rewrite /= Hy1 /= Hmty. done. }
      iSplit. { iPureIntro. intros π. rewrite dyn_vπ /= Hmty. f_equal.
        symmetry. apply syn_type_morphism_commutes. }
      iSplit. { iPureIntro. destruct (HA' y1) as [gp Hgp]. exists (λ q, gp q.2). intros π. apply Hgp. }
      iSplit; [iPureIntro; simpl; lia|]. iExists ℭ, ty, vw, y1.
      iSplit; [by iFrame "Hvtable Ms Pin Hα HE"|]. iSplit; [done|]. by iNext. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    have Hmod : dyn_model x = vw ~~$ₛ xc by apply M.
    iDestruct (big_sepL2_length with "Ms") as %Hlen.
    have [m Hm] : is_Some (ps !! i).
    { apply lookup_lt_is_Some_2. rewrite Hlen. by eapply lookup_lt_Some. }
    iDestruct (big_sepL2_lookup with "Ms") as (f) "[#Hf #Fun]"; [done|done|].
    wp_bind (UnOp (VtableMethodOp i) _). iApply (wp_vtable_method with "Hvtable"); [done|]. iIntros "!> _".
    wp_let. rewrite letcalldyn_subst_m //.
    have ? := letcalldyn_closed_s (VPtr m) b ql e _ _.
    wp_bind (UnOp ThinPtrOp _). eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value. wp_let. rewrite letcalldyn_subst_s //.
    have ? := letcalldyn_closed_f (VPtr l) b ql e _ _.
    wp_bind (FnLoad _). iApply (wp_fn_load with "Hf"). iIntros "!> _". wp_let.
    rewrite letcalldyn_subst_f //.
    set fp := (λ κ', FP (λ ϝ, [ϝ ⊑ₑ κ']) (uniq_ty κ' ty +:: ityl κ') (oty κ') AtomicClosed).
    set fp' := (λ κ', FPg (λ ϝ, fp_E (FP (λ ϝ, [ϝ ⊑ₑ κ']) (uniq_ty κ' (dyn_ty Tr α mk) +:: ityl κ')
      (oty κ') AtomicClosed) ϝ) (uniq_ty κ' ty +:: ityl κ') (oty κ') AtomicClosed (Some [])).
    set spec' := (λ (_: ~~unitₛ) post pu (al: plist (~~) (uniq_borₛ ℭ :: 𝔄l)),
      let '(r -:: al') := al in spec post pu (recv_view RUniq vw r) al').
    iAssert (□ ∀ κ' ϝ, elctx_interp (fp_E (fp' κ') ϝ) -∗ elctx_interp (fp_E (fp κ') ϝ))%I as "#Weak".
    { iIntros "!>" (κ' ϝ) "H". rewrite /fp_E. cbn [fp_E_ex fp_live fp_ityl fp_oty].
      rewrite app_nil_r !tyl_E_cons !tyl_outlives_E_cons !uniq_ty_E !big_sepL_app.
      iDestruct "H" as "($ & ((_ & Hκα) & $) & (Hϝd & $) & $ & $)". iFrame "HE".
      rewrite !elctx_interp_ty_outlives_E.
      iAssert (κ' ⊑ ty_lft ty)%I as "#Hκ".
      { iApply (llftl_incl_trans with "Hκα"). iApply (llftl_incl_trans with "[] Hα").
        iApply llftl_intersect_incl_l. }
      iAssert (ϝ ⊑ κ')%I as "#Hϝκ".
      { iApply (llftl_incl_trans with "Hϝd"). iApply llftl_intersect_incl_l. }
      iSplit; [done|]. iApply (llftl_incl_glb with "Hϝκ"). by iApply (llftl_incl_trans with "Hϝκ"). }
    iAssert (tctx_elt_interp tid (of_val f ◁ᶠ fn false fp' spec') (f, ())) as "Pf".
    { rewrite tctx_fun_val. iDestruct "Fun" as (d1) "(_ & ⧖1 & G)". iExists d1. iFrame "⧖1".
      iSplit; [done|]. rewrite /= /tc_opaque.
      iDestruct "G" as "(%fb & %kb & %kub & %bl & %e' & %H & %Hx & #Body)".
      iExists fb, kb, kub, bl, e', H. iSplit; [done|]. iIntros "!> !>" (y ϝ k ku wl).
      iIntros (tid' xl' mask' post' iκs') "LFT' LCNT' TIME' PROPH' UNIQ' #E'".
      iApply ("Body" with "LFT' LCNT' TIME' PROPH' UNIQ' [E']"). iApply ("Weak" $! y ϝ with "E'"). }
    iPoseProof (type_letcall (A:=lft) κ fp' spec' (of_val f) (MLit (VPtr l) :: ql)
      (MLit (VPtr l) -:: ql') Il ϝ' ((of_val f ◁ᶠ fn false fp' spec') +::
        hzip_with (λ _ ty q, q ◁ᵥ ty) (fp' κ).(fp_ityl) (MLit (VPtr l) -:: ql') h++ T') T' b e id tr
      E L C with "e") as "Hb"; [exact HL|exact Hictx|apply tctx_incl_refl| |].
    { intros ϝ. rewrite /fp_E /= app_nil_r. apply Hϝ. }
    iAssert (tctx_elt_interp tid (MLitV (VPtr l) ◁ᵥ &uniq{κ} ty) (l, xc, ζi, d, g, ζidx))
      with "[Body]" as "Pl".
    { have Hvs : ty_vsize (dyn_ty Tr α mk) x = ty_bsize ty.
      { by rewrite /ty_vsize (dyn_vmty Tr α mk ty vw x xc M). }
      have Hv : ty_vvalid ty l xc.
      { rewrite ty_vvalid_sized. move: Hvv. rewrite ty_vvalid_unsized; [|intros H; exact H].
        rewrite Hvs. by intros []. }
      rewrite tctx_val_val. iExists D. iFrame "⧖". iSplit.
      { iPureIntro. rewrite -ty_val_eq. by apply syn_val_uniq_bor. }
      iAssert (vptr_ok l xc) as "#Vpc".
      { iDestruct (vptr_ok_aligned (dyn_ty Tr α mk) with "Vp") as %Ha.
        rewrite (dyn_vmty Tr α mk ty vw x xc M) in Ha.
        rewrite (vptr_ok_sized (𝔄:=ℭ) l xc); [|exact (proj1 M)]. rewrite -(ty_align_eq ty). by iPureIntro. }
      iFrame "Body Vpc". iSplit; [|iPureIntro; split; [done|lia]].
      iApply (llftl_incl_trans with "Incl"). iApply (llftl_incl_trans with "[] Hα").
      iApply llftl_intersect_incl_l. }
    rewrite /typed_body.
    iApply ("Hb" $! tid ((f, ()) -:: (l, xc, ζi, d, g, ζidx) -:: al -++ dl)
      with "LFT LCNT TIME PROPH UNIQ E L I C [Pf Pl Targs T']").
    { iFrame "Pf Pl Targs T'". }
    iCombine "Obs Obs2" as "Obs3".
    iApply (proph_obs_impl with "Obs3") => π /= [Hpost Ho]. rewrite !papp_sepl !papp_sepr in Hpost |- *.
    rewrite Hmod in Hpost. apply Hpost. rewrite /uniq_bor_future /= Ho. done.
  Qed.
End dyn_rules.
