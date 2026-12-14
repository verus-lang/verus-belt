From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type function fn_ptr shr_bor uniq_bor.
From lrust.typing Require Import uniq_util bytes_layout value_ctx int programs.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ 𝔐: syn_type.

(** * Trait objects

(See [design_docs/vtables.md].) A trait [Tr : trait_spec 𝔐] is a list of method signatures
whose specifications are stated on the _model_ [𝔐] of the implementing types
([method_sig]). An impl of [Tr] is a sized type [ty : type ℭ] with a view [vw : ℭ →ₛ 𝔐];
its vtable [vt_impl] is a vtable of the function heap, of the size and alignment of [ty],
whose methods are function pointers to functions of the types [impl_fn ms ty vw].

The trait object [dyn_ty Tr α mk] ([dyn Tr + 'α], with the marker traits [mk]) has the
syntactic type [dynₛ 𝔐]: its value is the metadata of its pointers (the vtable pointer and
the MiniRust type of the concrete value), the fancy value of the concrete value, the depth
at which the concrete value is owned ([dyn_depth]) and the model. Its ownership is an
existential over the impl: a type [ty], a view [vw] and a value [xc] of [ty] such that the
vtable is an impl of [Tr] at [ty] and [vw] ([dyn_impl]), the value matches [xc]
([dyn_match]: the MiniRust type, the fancy value and the model [vw xc]), and [ty] owns [xc]
at the depth recorded in the value. (Recording the depth in the value makes the depth
monotonicity of the ownership hold whatever the witness of the existential.) *)

(** ** The values of a trait object *)
Section dyn_val.
  Context {𝔐: syn_type}.
  Implicit Type x: ~~(dynₛ 𝔐).

  Definition dyn_vt x : loc := x.1.1.1.1.
  Definition dyn_mty x : mty := x.1.1.1.2.
  Definition dyn_fv x : FValue := x.1.1.2.
  Definition dyn_depth x : nat * nat := x.1.2.
  Definition dyn_model x : ~~𝔐 := x.2.

  Lemma dyn_pmeta x : syn_pmeta x = PMVt (dyn_vt x) (dyn_mty x).
  Proof. done. Qed.
  Lemma dyn_fval x : syn_fval x = Some (FVDyn (dyn_vt x) (dyn_mty x) (dyn_fv x)).
  Proof. done. Qed.
  Lemma dyn_vπ x π : vπ x π = ((dyn_vt x, dyn_mty x), vπ (dyn_model x) π).
  Proof. by destruct x as [[[[??]?]?]?]. Qed.
End dyn_val.

(** ** Traits, methods and impls *)

(** The receiver of a method: [&self] or [&mut self]. *)
Inductive recv := RShr | RUniq.

(** The syntactic type of the receiver of a method of [Self = ℭ]. *)
Definition recv_synty (r: recv) ℭ : syn_type :=
  match r with RShr => at_locₛ ℭ | RUniq => uniq_borₛ ℭ end.

(** The receiver, as seen by the specification of a method: the current model for [&self];
    the current model and the final model (a prophecy) for [&mut self]. *)
Definition recv_arg (r: recv) 𝔐 : Type :=
  match r with RShr => ~~𝔐 | RUniq => ~~𝔐 * (proph_asn → 𝔐) end.

(** The view of a receiver. *)
Definition recv_view {ℭ 𝔐} (r: recv) (vw: ℭ →ₛ 𝔐) : ~~(recv_synty r ℭ) → recv_arg r 𝔐 :=
  match r return ~~(recv_synty r ℭ) → recv_arg r 𝔐 with
  | RShr => λ x, vw ~~$ₛ x.2
  | RUniq => λ b, (vw ~~$ₛ uniq_bor_current b, λ π, vw $ₛ uniq_bor_future b π)
  end.

Section traits.
  Context `{!typeG Σ}.

  (** A method signature over the model [𝔐]: the receiver, the arguments and the result
      (whose types are given at the lifetime of the receiver; they do not mention [Self],
      Rust's object safety), and the specification, on the receiver as seen by the
      specification ([recv_arg]) and the arguments. *)
  Record method_sig 𝔐 := MSig {
    ms_recv: recv;
    ms_args: syn_typel;
    ms_ret: syn_type;
    ms_ityl: lft → typel ms_args;
    ms_oty: lft → type ms_ret;
    ms_spec: pred' (~~ms_ret) → (Mask → proph_asn → Prop) → recv_arg ms_recv 𝔐 →
      plist indep_interp_of_syn_type ms_args → Mask → proph_asn → Prop;
  }.
  Global Arguments MSig {_} _ _ _ _ _ _.
  Global Arguments ms_recv {_} _.
  Global Arguments ms_args {_} _.
  Global Arguments ms_ret {_} _.
  Global Arguments ms_ityl {_} _ _.
  Global Arguments ms_oty {_} _ _.
  Global Arguments ms_spec {_} _ _ _ _ _.

  (** A trait: the list of its methods, indexed by position. *)
  Record trait_spec 𝔐 := TraitSpec { tr_methods: list (method_sig 𝔐) }.
  Global Arguments TraitSpec {_} _.
  Global Arguments tr_methods {_} _.

  (** The type of the receiver of a method of [Self = ty], at the lifetime [κ]. *)
  Definition recv_ty (r: recv) (κ: lft) {ℭ} (ty: type ℭ) : type (recv_synty r ℭ) :=
    match r return type (recv_synty r ℭ) with
    | RShr => &shr{κ} ty
    | RUniq => &uniq{κ} ty
    end.

  (** The function type of the method [ms] at the impl [ty], [vw]: a function generic in the
      lifetime [κ] of the receiver, that does not unwind. *)
  Definition impl_fn {𝔐} (ms: method_sig 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
      : type (exec_funₛ unitₛ) :=
    fn (A:=lft) false
      (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) (recv_ty ms.(ms_recv) κ ty +:: ms.(ms_ityl) κ) (ms.(ms_oty) κ)
        AtomicClosed)
      (λ _ post pu '(r -:: al), ms.(ms_spec) post pu (recv_view ms.(ms_recv) vw r) al).

  (** The vtable [vt] is an impl of [Tr] at [ty] and [vw]: a vtable of the size and the
      alignment of [ty], whose methods are function pointers to functions of the types
      [impl_fn]. It is persistent. *)
  Definition vt_impl {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (vt: loc)
      (tid: thread_id) : iProp Σ :=
    ∃ ps, vt ↦ᵛᵗ VTable (ty_bsize ty) (ty_align ty) ps ∗
      [∗ list] p; ms ∈ ps; Tr.(tr_methods),
        ∃ f, p ↦ᶠ f ∗ □ fun_own (impl_fn ms ty vw) (f, ()) tid f.

  Global Instance vt_impl_persistent {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw vt tid :
    Persistent (vt_impl Tr ty vw vt tid).
  Proof. apply _. Qed.

  Global Instance impl_fn_send {𝔐} (ms: method_sig 𝔐) {ℭ} (ty: type ℭ) vw :
    Send (impl_fn ms ty vw).
  Proof. apply fn_send. Qed.

  Lemma vt_impl_tid {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw vt tid tid' :
    vt_impl Tr ty vw vt tid ⊢ vt_impl Tr ty vw vt tid'.
  Proof.
    iIntros "(%ps & V & #M)". iExists ps. iFrame "V".
    iApply (big_sepL2_impl with "M"). iIntros "!>" (k p ms _ _) "(%f & P & #F)".
    iExists f. iFrame "P". iDestruct "F" as (d) "(% & T & O)". iModIntro. iExists d.
    iFrame "T". iSplit; [done|]. by rewrite (send_change_tid tid' tid).
  Qed.

  (** A vtable pointer of an impl of [Tr] at [ty] and [vw] (MiniRust's
      [Constant::VTablePointer]): a plain, [Copy] pointer value whose ownership is
      [vt_impl]. *)
  Program Definition vt_ptr_ty {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
      : type (at_locₛ unitₛ) :=
    {| pt_gho (x: ~~ (at_locₛ unitₛ)) tid := vt_impl Tr ty vw x.1 tid |}%I.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.

  Global Instance vt_ptr_copy {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Copy (vt_ptr_ty Tr ty vw).
  Proof.
    split. - apply _. - typeclasses eauto.
    - intros. by apply copy_shr_st.
  Qed.

  Global Instance vt_ptr_send {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Send (vt_ptr_ty Tr ty vw).
  Proof. intros tid tid' x d g. simpl. iSplit; iIntros "#V"; by iApply vt_impl_tid. Qed.

  Global Instance vt_ptr_sync {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Sync (vt_ptr_ty Tr ty vw).
  Proof. apply sync_st. intros tid tid' x d g. apply (vt_ptr_send Tr ty vw). Qed.

  Lemma vt_ptr_resolve {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw E L :
    resolve E L (vt_ptr_ty Tr ty vw) (const (const True)).
  Proof. apply resolve_just. Qed.
End traits.

Global Hint Resolve vt_ptr_resolve : lrust_typing.

(** ** The trait object *)

(** The marker traits of a trait object. *)
Record markers := Markers { mk_send: bool; mk_sync: bool }.

Section dyn_ty.
  Context `{!typeG Σ}.

  (** The value [x] of a trait object is the value [xc] of [ty]. *)
  Definition dyn_match {𝔐 ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (x: ~~(dynₛ 𝔐)) (xc: ~~ℭ) : Prop :=
    syn_sized ℭ ∧ dyn_mty x = ty_mty ty ∧ ty.(ty_fval) xc = Some (dyn_fv x) ∧
    dyn_model x = vw ~~$ₛ xc.

  (** The impl of a trait object of [Tr + α] with the markers [mk]: the vtable, the lifetime
      bound and the implied bounds of [ty], and the markers. It is persistent. *)
  Definition dyn_impl {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) {ℭ} (ty: type ℭ)
      (vw: ℭ →ₛ 𝔐) (vt: loc) (tid: thread_id) : iProp Σ :=
    vt_impl Tr ty vw vt tid ∗ α ⊑ ty_lft ty ∗ elctx_interp ty.(ty_E) ∗
    ⌜mk_send mk → Send ty⌝ ∗ ⌜mk_sync mk → Sync ty⌝.

  Global Instance dyn_impl_persistent {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} (ty: type ℭ) vw vt tid :
    Persistent (dyn_impl Tr α mk ty vw vt tid).
  Proof. apply _. Qed.

  (** The witness of a trait object, with a predicate [P] of the concrete type and value. *)
  Definition dyn_wit {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) (x: ~~(dynₛ 𝔐)) tid
      (P: ∀ ℭ, type ℭ → ~~ℭ → iProp Σ) : iProp Σ :=
    ∃ ℭ (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (xc: ~~ℭ),
      dyn_impl Tr α mk ty vw (dyn_vt x) tid ∗ ⌜dyn_match ty vw x xc⌝ ∗ P ℭ ty xc.

  Lemma dyn_wit_mono {𝔐} (Tr: trait_spec 𝔐) α mk x tid P Q :
    (∀ ℭ ty xc, P ℭ ty xc -∗ Q ℭ ty xc) -∗ dyn_wit Tr α mk x tid P -∗ dyn_wit Tr α mk x tid Q.
  Proof.
    iIntros "HPQ (%ℭ & %ty & %vw & %xc & I & M & P)". iExists ℭ, ty, vw, xc. iFrame "I M".
    by iApply "HPQ".
  Qed.

  Program Definition dyn_ty {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) : type (dynₛ 𝔐) := {|
    ty_lfts := [α]; ty_E := [];
    ty_gho_own x d g tid := ⌜S (dyn_depth x).1 ≤ d ∧ (dyn_depth x).2 ≤ g⌝ ∗
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ty.(ty_gho_own) xc (dyn_depth x).1 (dyn_depth x).2 tid);
    ty_gho_res x d g tid := ⌜S (dyn_depth x).1 ≤ d ∧ (dyn_depth x).2 ≤ g⌝ ∗
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ty.(ty_gho_res) xc (dyn_depth x).1 (dyn_depth x).2 tid);
    ty_gho_pers x d g tid :=
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ty.(ty_gho_pers) xc d' g' tid);
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid :=
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ty.(ty_shr) κ xc d' g' tid);
  |}%I.
  Next Obligation.
    intros. iIntros "[%Hd W]". iSplitL "W"; [iSplit; [iPureIntro; lia|iExact "W"]|].
    iIntros "[_ W]". iSplit; [done|]. iExact "W".
  Qed.
  Next Obligation.
    intros. iIntros "W". iApply (dyn_wit_mono with "[] W"). iIntros (ℭ ty xc) "(%d0 & %g0 & % & P)". iExists d0, g0.
    iFrame "P". iPureIntro. lia.
  Qed.
  Next Obligation.
    intros. iIntros "[%Hd W]". iApply (dyn_wit_mono with "[] W"). iIntros (ℭ ty xc) "O".
    iExists (dyn_depth x).1, (dyn_depth x).2. iSplit; [iPureIntro; lia|]. by iApply ty_gho_pers_impl.
  Qed.
  Next Obligation.
    intros 𝔐 Tr α mk κ κ' x n d g tid. iIntros "#Incl W". iApply (dyn_wit_mono with "[] W").
    iIntros (ℭ ty xc) "(%d0 & %g0 & % & S)". iExists d0, (g0 + n). iSplit; [iPureIntro; lia|].
    by iApply (ty_shr_lft_mono with "Incl S").
  Qed.
  Next Obligation.
    intros. iIntros "W". iApply (dyn_wit_mono with "[] W"). iIntros (ℭ ty xc) "(%d0 & %g0 & % & P)". iExists d0, g0.
    iFrame "P". iPureIntro. lia.
  Qed.
  Next Obligation.
    intros 𝔐 Tr α mk E κ x d g tid G HE ?. iIntros "#LFT #Incl _ #Gκ G Bor".
    iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[P Back]"; [solve_ndisj|].
    iDestruct "P" as "[>%Hd P]".
    iMod (bi.later_exist_except_0 with "P") as (ℭ) "P".
    iMod (bi.later_exist_except_0 with "P") as (ty) "P".
    iMod (bi.later_exist_except_0 with "P") as (vw) "P".
    iMod (bi.later_exist_except_0 with "P") as (xc) "(#I & >%M & O)".
    set D := (dyn_depth x).1. set Gd := (dyn_depth x).2.
    iAssert (▷ ty.(ty_gho_pers) xc D Gd tid)%I as "#Pers".
    { iNext. by iApply ty_gho_pers_impl. }
    iMod (fupd_mask_subseteq (↑Nllft)) as "Cl"; [solve_ndisj|].
    iMod ("Back" $! (ty.(ty_gho_own) xc D Gd tid) with "[O]") as "[Bor G]".
    { iFrame "O". iIntros "!> O !> !>". iSplit; [done|]. iExists ℭ, ty, vw, xc. by iFrame "I O". }
    iMod "Cl" as "_".
    destruct d as [|d']; [lia|]. iModIntro. iModIntro. iNext.
    iDestruct "I" as "(#Vt & #Hα & #E & #Ms)".
    iAssert (κ ⊑ lft_intersect_list ty.(ty_lfts))%I as "#Incl'".
    { iApply (llftl_incl_trans with "[] Hα"). iApply (llftl_incl_trans with "Incl").
      iApply llftl_intersect_incl_l. }
    iMod (ty_share with "LFT Incl' Pers Gκ G Bor") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_le D d'); [lia|done|].
    iApply (step_fupdN_wand with "Shr"). iIntros ">[$ Shr] !>".
    iExists ℭ, ty, vw, xc. iFrame "Vt Hα E Ms". iSplit; [done|].
    iExists D, Gd. iFrame "Shr". iPureIntro. lia.
  Qed.
  Next Obligation.
    intros 𝔐 Tr α mk κ x n d g tid R. iIntros "#LFT #Incl (%ℭ & %ty & %vw & %xc & #I & %M & %d0 & %g0 & %Hle & #Shr)".
    iDestruct "I" as "(_ & #Hα & _)".
    iAssert (κ ⊑ lft_intersect_list ty.(ty_lfts))%I as "#Incl'".
    { iApply (llftl_incl_trans with "[] Hα"). iApply (llftl_incl_trans with "Incl").
      iApply llftl_intersect_incl_l. }
    iDestruct (ty_shr_guard_proph ty κ xc n d0 g0 tid R with "LFT Incl' Shr") as "GP".
    destruct M as (_ & _ & _ & Hm).
    iDestruct (proph_grd_laterN_map _ _ _ _ (λ a, ((dyn_vt x, dyn_mty x), vw $ₛ a)) _ (vπ x)
      with "GP") as "GP2".
    { intros π. rewrite dyn_vπ Hm. f_equal. symmetry. apply syn_type_morphism_commutes. }
    iApply (bi.laterN_le (d0 * (g0 + 2))); [nia|]. iNext. iIntros "G".
    iApply proph_grd_mono; [|by iApply ("GP2" with "G")]. nia.
  Qed.
  Next Obligation.
    intros. iIntros "[$ W]". iApply (dyn_wit_mono with "[] W"). iIntros (ℭ ty xc) "O".
    by iApply ty_gho_res_of_own.
  Qed.
  Next Obligation.
    intros. iIntros "[%Hd W]". iApply (dyn_wit_mono with "[] W"). iIntros (ℭ ty xc) "O".
    iExists (dyn_depth x).1, (dyn_depth x).2. iSplit; [iPureIntro; lia|]. by iApply ty_gho_pers_of_res.
  Qed.
  Next Obligation.
    intros 𝔐 Tr α mk E κ x d g tid G ??. iIntros "#LFT #Incl #Gκ G [%Hd (%ℭ & %ty & %vw & %xc & #I & %M & R)]".
    set D := (dyn_depth x).1. set Gd := (dyn_depth x).2.
    iDestruct "I" as "(#Vt & #Hα & #E & #Ms)".
    iAssert (κ ⊑ lft_intersect_list ty.(ty_lfts))%I as "#Incl'".
    { iApply (llftl_incl_trans with "[] Hα"). iApply (llftl_incl_trans with "Incl").
      iApply llftl_intersect_incl_l. }
    iMod (ty_share_res with "LFT Incl' Gκ G R") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_le D d); [lia|done|].
    iApply (step_fupdN_wand with "Shr"). iIntros ">($ & Shr & Inh) !>".
    iSplitL "Shr".
    { iExists ℭ, ty, vw, xc. iFrame "Vt Hα E Ms". iSplit; [done|].
      iExists D, Gd. iFrame "Shr". iPureIntro. lia. }
    iIntros "#†". iMod ("Inh" with "†") as "R". iModIntro. iNext. iSplit; [done|].
    iExists ℭ, ty, vw, xc. by iFrame "Vt Hα E Ms R".
  Qed.

  (** The ownership and the sharing predicate of a trait object at the witness [ty]. *)
  Lemma dyn_ty_own {𝔐} (Tr: trait_spec 𝔐) α mk x d g tid :
    (dyn_ty Tr α mk).(ty_gho_own) x d g tid ⊣⊢ ⌜S (dyn_depth x).1 ≤ d ∧ (dyn_depth x).2 ≤ g⌝ ∗
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ty.(ty_gho_own) xc (dyn_depth x).1 (dyn_depth x).2 tid).
  Proof. done. Qed.

  Lemma dyn_ty_shr {𝔐} (Tr: trait_spec 𝔐) α mk κ x d g tid :
    (dyn_ty Tr α mk).(ty_shr) κ x d g tid ⊣⊢
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ty.(ty_shr) κ xc d' g' tid).
  Proof. done. Qed.

  Lemma dyn_wit_tid {𝔐} (Tr: trait_spec 𝔐) α mk x tid tid' P P' :
    (∀ ℭ (ty: type ℭ) xc, (mk_send mk → Send ty) → (mk_sync mk → Sync ty) →
      P ℭ ty xc ⊢ P' ℭ ty xc) →
    dyn_wit Tr α mk x tid P ⊢ dyn_wit Tr α mk x tid' P'.
  Proof.
    iIntros (HP) "(%ℭ & %ty & %vw & %xc & (#V & #Hα & #E & %Hsd & %Hsy) & %M & P)".
    iExists ℭ, ty, vw, xc. iSplitR "P".
    { iSplit; [by iApply vt_impl_tid|]. by iFrame "Hα E". }
    iSplit; [done|]. by iApply HP.
  Qed.

  Global Instance dyn_send {𝔐} (Tr: trait_spec 𝔐) α mk :
    mk_send mk → Send (dyn_ty Tr α mk).
  Proof.
    intros Hs tid tid' x d g. rewrite /=.
    iSplit; iIntros "[$ W]"; iApply (dyn_wit_tid with "W"); iIntros (ℭ ty xc Hsd _) "O";
      have ? := Hsd Hs; by rewrite (send_change_tid tid tid').
  Qed.

  Global Instance dyn_sync {𝔐} (Tr: trait_spec 𝔐) α mk :
    mk_sync mk → Sync (dyn_ty Tr α mk).
  Proof.
    intros Hs tid tid' x d g. rewrite /=. split; [|split; [|intros κ]].
    - iSplit; iIntros "[$ W]"; iApply (dyn_wit_tid with "W"); iIntros (ℭ ty xc _ Hsy) "O";
        destruct (Hsy Hs tid tid' xc (dyn_depth x).1 (dyn_depth x).2) as (Ho & _);
        first [by rewrite -Ho|by rewrite Ho].
    - iSplit; iIntros "W"; iApply (dyn_wit_tid with "W");
        iIntros (ℭ ty xc _ Hsy) "(%d' & %g' & % & P)"; iExists d', g'; (iSplit; [done|]);
        destruct (Hsy Hs tid tid' xc d' g') as (_ & Hp & _); first [by rewrite -Hp|by rewrite Hp].
    - iSplit; iIntros "W"; iApply (dyn_wit_tid with "W");
        iIntros (ℭ ty xc _ Hsy) "(%d' & %g' & % & P)"; iExists d', g'; (iSplit; [done|]);
        destruct (Hsy Hs tid tid' xc d' g') as (_ & _ & Hsh);
        first [by rewrite -(Hsh κ)|by rewrite (Hsh κ)].
  Qed.

  Lemma dyn_resolve {𝔐} (Tr: trait_spec 𝔐) α mk E L :
    resolve E L (dyn_ty Tr α mk) (const (const True)).
  Proof. apply resolve_just. Qed.
End dyn_ty.

Global Hint Resolve dyn_resolve : lrust_typing.

(** ** Rules: the size of a trait object *)
Section dyn_rules.
  Context `{!typeG Σ}.

  (** [size_of_val(&*r)] for [r: &dyn Tr] (MiniRust's [ComputeSize] of a trait object): the
      size in the vtable, that of the concrete MiniRust type. *)
  Lemma type_size_of_val_dyn_instr {𝔐} (Tr: trait_spec 𝔐) α mk κ p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)] (UnOp VtSizeOp (UnOp MetaOp p))
      (λ v, +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk); v ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (mty_size (dyn_mty a.2))]).
  Proof.
    iIntros (tid post mask iκs [[l x] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_at_loc_gen in Hw as (-> & Hl & Hn).
    destruct d as [|d']; [done|].
    iPoseProof "Own" as "Own'". iDestruct "Own'" as "(%Hvv & _ & Shr)".
    iDestruct "Shr" as (ℭ ty vw xc) "((Vt & _) & %M & _)".
    iDestruct "Vt" as (ps) "[Hvt _]". destruct M as (_ & Hm & _ & _).
    wp_bind (UnOp MetaOp _).
    eapply (tac_wp_pure []); [by apply pure_un_op|done|tc_solve|].
    simpl. iApply wp_value.
    iApply (wp_vt_size with "Hvt"). iIntros "!> _".
    have Hsz : vt_size (VTable (ty_bsize ty) (ty_align ty) ps) = mty_size (dyn_mty x).
    { by rewrite /= Hm. }
    rewrite Hsz.
    iExists -[(l, x); Z.of_nat (mty_size (dyn_mty x))]. iFrame "Obs". iSplitR; [|iSplitR; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ (S d')); [|done|done].
      by iFrame "⧖ Own".
    - rewrite tctx_val_val. iExists (S d'). iFrame "⧖". iPureIntro. apply int_ty_val.
      move: Hvv. rewrite /ty_vvalid /= /ty_vsize -ty_vmty_eq /syn_vmty /=.
      change x.1.1.1.2 with (dyn_mty x). rewrite /vt_mty Hm.
      rewrite (_ : mty_wfb (ty_mty ty) = true); [|apply Is_true_true_1, mty_wfb_correct, ty_mty_wf].
      rewrite /ptr_valid_range /int_in_range /=. lia.
  Qed.
End dyn_rules.
