From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type function fn_ptr shr_bor uniq_bor.
From lrust.typing Require Import uniq_util bytes_layout value_ctx int programs.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
From iris.base_logic.lib Require Import saved_prop ghost_map.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ 𝔐: syn_type.

(** * Trait objects

(See [design_docs/vtables.md].) A trait [Tr : trait_spec 𝔐] is a list of method signatures
whose specifications are stated on the _model_ [𝔐] of the implementing types
([method_sig]). An impl of [Tr] is a sized type [ty : type ℭ] with a view [vw : ℭ →ₛ 𝔐];
its vtable [vtable_impl] is a vtable of the function heap, of the size and alignment of [ty],
whose methods are function pointers to functions of the types [impl_fn ms ty vw].

The trait object [dyn_ty Tr α mk] ([dyn Tr + 'α], with the marker traits [mk]) has the
syntactic type [dynₛ 𝔐]: its value is the metadata of its pointers (the vtable pointer and
the MiniRust type of the concrete value), the fancy value of the concrete value, the depth
at which the concrete value is owned ([dyn_depth]) and the model. Its ownership is an
existential over the impl: a type [ty], a view [vw] and a value [xc] of [ty] such that the
vtable is an impl of [Tr] at [ty] and [vw] ([dyn_impl]), the value matches [xc]
([dyn_match]: the MiniRust type, the fancy value and the model [vw xc]), and [ty] owns [xc]
(under a later) at the depth recorded in the value. (Recording the depth in the value makes
the depth monotonicity of the ownership hold whatever the witness of the existential.)

A vtable pins its impl ([vtable_pin], allocated by [type_vtable_alloc_instr]): the syntactic type and
the view exactly, and the predicates of the semantic type through a saved predicate, which
agrees under a later ([vtable_pin_agree]). So two witnesses of the same vtable have the same
syntactic type and view, and the ownership of one gives the ownership of the other under a
later ([vtable_pin_own]). *)

(** ** The values of a trait object *)
Section dyn_val.
  Context {𝔐: syn_type}.
  Implicit Type x: ~~(dynₛ 𝔐).

  Definition dyn_vtable x : thin_ptr := x.1.1.1.1.
  Definition dyn_mty x : mty := x.1.1.1.2.
  Definition dyn_fv x : FValue := x.1.1.2.
  Definition dyn_depth x : nat * nat := x.1.2.
  Definition dyn_model x : ~~𝔐 := x.2.

  Lemma dyn_pmeta x : syn_pmeta x = PMVtable (dyn_vtable x) (dyn_mty x).
  Proof. done. Qed.
  Lemma dyn_vπ x π : vπ x π = ((dyn_vtable x, dyn_mty x), vπ (dyn_model x) π).
  Proof. by destruct x as [[[[??]?]?]?]. Qed.
End dyn_val.

(** ** Traits, methods and impls *)

(** The receiver of a method: [&self] or [&mut self]. *)
Inductive recv := RShr | RUniq.

(** The syntactic type of the receiver of a method of [Self = ℭ]. *)
Definition recv_synty (r: recv) ℭ : syn_type :=
  match r with RShr => at_thin_ptrₛ ℭ | RUniq => uniq_borₛ ℭ end.

(** The receiver, as seen by the specification of a method: the current model for [&self];
    the current model and the final model (a prophecy) for [&mut self]. *)
Definition recv_arg (r: recv) 𝔐 : Type :=
  match r with RShr => ~~𝔐 | RUniq => ~~𝔐 * (proph_asn → 𝔐) end.

(** A view is _prophecy-injective_: the prophetic value of every value of the concrete type
    is determined by its view (a left inverse on the values of its prophecy). This holds for
    every injective view, and for every view of a type whose values carry no prophecy
    variable ([view_proph_inj_noproph]). *)
Definition view_proph_inj {ℭ 𝔐} (vw: ℭ →ₛ 𝔐) : Prop :=
  ∀ xc: ~~ℭ, ∃ gp: 𝔐 → ℭ, ∀ π, gp (vw $ₛ vπ xc π) = vπ xc π.

Lemma view_proph_inj_noproph {ℭ 𝔐} (vw: ℭ →ₛ 𝔐) : (∀ xc: ~~ℭ, ξl xc = []) → view_proph_inj vw.
Proof.
  intros Hn xc. exists (λ _, vπ xc inhabitant). intros π.
  have Hd := syn_indep xc. rewrite Hn in Hd. apply Hd. intros ? Hξ. by apply not_elem_of_nil in Hξ.
Qed.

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

  (** The trait has a method with an [&mut self] receiver. *)
  Definition tr_uniq {𝔐} (Tr: trait_spec 𝔐) : Prop :=
    Exists (λ ms, ms.(ms_recv) = RUniq) Tr.(tr_methods).

  Lemma tr_uniq_lookup {𝔐} (Tr: trait_spec 𝔐) i ms :
    Tr.(tr_methods) !! i = Some ms → ms.(ms_recv) = RUniq → tr_uniq Tr.
  Proof. intros Hi Hr. apply Exists_exists. exists ms. split; [by eapply elem_of_list_lookup_2|done]. Qed.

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

  (** The predicates of the semantic type [ty], as one predicate on [vtpin_arg]: the
      ownership ([0]), the resolved ownership ([1]), the persistent predicate ([2]) and the
      sharing predicate (otherwise) of a value of the syntactic type [ℭ]. *)
  Definition ty_preds {ℭ} (ty: type ℭ) : vtpin_arg → iProp Σ :=
    λ a, let '(k, κ, existT ℭ' x, d, g, tid) := a in
      (∃ e: ℭ' = ℭ, let xc := eq_rect ℭ' (~~) x ℭ e in
        match k with
        | 0 => ty.(ty_gho_own) xc d g tid
        | 1 => ty.(ty_gho_res) xc d g tid
        | 2 => ty.(ty_gho_pers) xc d g tid
        | _ => ty.(ty_shr) κ xc d g tid
        end%nat)%I.

  Lemma ty_preds_eq {ℭ} (ty: type ℭ) k κ (xc: ~~ℭ) d g tid :
    ty_preds ty (k, κ, existT ℭ xc, d, g, tid) ⊣⊢
      match k with
      | 0 => ty.(ty_gho_own) xc d g tid
      | 1 => ty.(ty_gho_res) xc d g tid
      | 2 => ty.(ty_gho_pers) xc d g tid
      | _ => ty.(ty_shr) κ xc d g tid
      end%nat.
  Proof.
    rewrite /ty_preds. iSplit.
    - iIntros "[%e H]". by rewrite (Eqdep_dec.UIP_dec (λ a b, decide (a = b)) e eq_refl).
    - iIntros "H". by iExists eq_refl.
  Qed.

  (** The pin of the vtable [vtable] to the impl [ty], [vw]: the entry of the registry
      ([vtpin_name]) at the block of [vtable], with the syntactic type, the model and the view,
      and the saved predicate of [ty_preds ty]. *)
  Definition vtable_pin {𝔐 ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (vtable: thin_ptr) : iProp Σ :=
    ∃ γ, vtable.1 ↪[vtpin_name]□ (existT (P:=λ p: syn_type * syn_type, p.1 →ₛ p.2) (ℭ, 𝔐) vw, γ) ∗
      saved_pred_own γ DfracDiscarded (ty_preds ty).

  Global Instance vtable_pin_persistent {𝔐 ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) vtable :
    Persistent (vtable_pin ty vw vtable).
  Proof. apply _. Qed.

  (** Two pins of the same vtable have the same syntactic type, ... *)
  Lemma vtable_pin_synty {𝔐 ℭ ℭ'} (ty: type ℭ) (ty': type ℭ') (vw: ℭ →ₛ 𝔐) (vw': ℭ' →ₛ 𝔐) vtable :
    vtable_pin ty vw vtable -∗ vtable_pin ty' vw' vtable -∗ ⌜ℭ' = ℭ⌝.
  Proof.
    iIntros "(%γ & K & _) (%γ' & K' & _)". iDestruct (ghost_map_elem_agree with "K K'") as %Heq.
    apply (f_equal (λ p: vtpin_key * gname, (projT1 p.1).1)) in Heq. done.
  Qed.

  (** ... the same view, and predicates that agree under a later. *)
  Lemma vtable_pin_agree {𝔐 ℭ} (ty ty': type ℭ) (vw vw': ℭ →ₛ 𝔐) vtable :
    vtable_pin ty vw vtable -∗ vtable_pin ty' vw' vtable -∗ ⌜vw' = vw⌝ ∗
      □ (∀ k κ xc d g tid,
        ▷ (ty_preds ty' (k, κ, existT ℭ xc, d, g, tid) ≡ ty_preds ty (k, κ, existT ℭ xc, d, g, tid))).
  Proof.
    iIntros "(%γ & K & #S) (%γ' & K' & #S')". iDestruct (ghost_map_elem_agree with "K K'") as %Heq.
    have Hγ : γ = γ' by apply (f_equal snd) in Heq.
    apply (f_equal fst), (Eqdep_dec.inj_pair2_eq_dec _ (λ a b, decide (a = b))) in Heq.
    subst. iSplit; [done|]. iIntros "!>" (k κ xc d g tid). iApply (saved_pred_agree with "S' S").
  Qed.

  Lemma vtable_pin_own {𝔐 ℭ} (ty ty': type ℭ) (vw vw': ℭ →ₛ 𝔐) vtable xc d g tid :
    vtable_pin ty vw vtable -∗ vtable_pin ty' vw' vtable -∗
    ▷ ty'.(ty_gho_own) xc d g tid -∗ ▷ ty.(ty_gho_own) xc d g tid.
  Proof.
    iIntros "P P' O". iDestruct (vtable_pin_agree with "P P'") as "[_ #Eq]".
    iDestruct ("Eq" $! 0%nat static xc d g tid) as "E". rewrite !ty_preds_eq /=.
    iNext. by iRewrite -"E".
  Qed.

  (** The vtable [vtable] is an impl of [Tr] at [ty] and [vw]: a vtable of the size and the
      alignment of [ty], whose methods are function pointers to functions of the types
      [impl_fn], and that pins [ty] and [vw]. It is persistent. *)
  Definition vtable_impl {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (vtable: thin_ptr)
      (tid: thread_id) : iProp Σ :=
    (∃ ps, vtable ↦ᵛᵗ VTable (ty_bsize ty) (ty_align ty) ps ∗
      [∗ list] p; ms ∈ ps; Tr.(tr_methods),
        ∃ f, p ↦ᶠ f ∗ □ fun_own (impl_fn ms ty vw) (f, ()) tid f) ∗
    vtable_pin ty vw vtable.

  Global Instance vtable_impl_persistent {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw vtable tid :
    Persistent (vtable_impl Tr ty vw vtable tid).
  Proof. apply _. Qed.

  Global Instance impl_fn_send {𝔐} (ms: method_sig 𝔐) {ℭ} (ty: type ℭ) vw :
    Send (impl_fn ms ty vw).
  Proof. apply fn_send. Qed.

  Lemma vtable_impl_tid {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw vtable tid tid' :
    vtable_impl Tr ty vw vtable tid ⊢ vtable_impl Tr ty vw vtable tid'.
  Proof.
    iIntros "[(%ps & V & #M) $]". iExists ps. iFrame "V".
    iApply (big_sepL2_impl with "M"). iIntros "!>" (k p ms _ _) "(%f & P & #F)".
    iExists f. iFrame "P". iDestruct "F" as (d) "(% & T & O)". iModIntro. iExists d.
    iFrame "T". iSplit; [done|]. by rewrite (send_change_tid tid' tid).
  Qed.

  (** A vtable pointer of an impl of [Tr] at [ty] and [vw] (MiniRust's
      [Constant::VTablePointer]): a plain, [Copy] pointer value whose ownership is
      [vtable_impl]. *)
  Program Definition vtable_ptr_ty {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
      : type vtable_ptrₛ :=
    {| pt_gho (x: ~~ vtable_ptrₛ) tid := vtable_impl Tr ty vw x.1 tid |}%I.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  (* The vtable pointer points to the vtable it owns. *)
  Next Obligation.
    intros 𝔐 Tr ℭ ty vw [l []] tid σ fv v' Hfv Hag. iIntros "[(%ps & Hvtable & _) _] σ".
    destruct (syn_fval_agree_nocell _ _ _ Hfv Hag ltac:(done)) as (v & Hv & Hcv).
    apply syn_val_vtable_ptr in Hv as [-> _].
    iDestruct (heap_vtable_lookup with "σ Hvtable") as %Hl. iPureIntro. apply Hcv. simpl. by rewrite Hl.
  Qed.

  Global Instance vtable_ptr_copy {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Copy (vtable_ptr_ty Tr ty vw).
  Proof.
    split. - apply _. - typeclasses eauto.
    - intros. by apply copy_shr_st.
  Qed.

  Global Instance vtable_ptr_send {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Send (vtable_ptr_ty Tr ty vw).
  Proof. intros tid tid' x d g. simpl. iSplit; iIntros "#V"; by iApply vtable_impl_tid. Qed.

  Global Instance vtable_ptr_sync {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Sync (vtable_ptr_ty Tr ty vw).
  Proof. apply sync_st. intros tid tid' x d g. apply (vtable_ptr_send Tr ty vw). Qed.

  Lemma vtable_ptr_resolve {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw E L :
    resolve E L (vtable_ptr_ty Tr ty vw) (const (const True)).
  Proof. apply resolve_just. Qed.

  (** The function pointers of the methods [msl] at the impl [ty], [vw]. *)
  Fixpoint impl_fn_ptrs {𝔐} (msl: list (method_sig 𝔐)) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
      : typel (replicate (length msl) (at_thin_ptrₛ (exec_funₛ unitₛ))) :=
    match msl with
    | [] => +[]
    | ms :: msl' => fn_ptr_ty (impl_fn ms ty vw) +:: impl_fn_ptrs msl' ty vw
    end.
End traits.

Global Hint Resolve vtable_ptr_resolve : lrust_typing.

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
      bound and the implied bounds of [ty], the markers, and, if [Tr] has an [&mut self]
      method, a prophecy-injective view ([view_proph_inj]: the end of a unique borrow of the
      concrete value gives back the trait object). It is persistent. *)
  Definition dyn_impl {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) {ℭ} (ty: type ℭ)
      (vw: ℭ →ₛ 𝔐) (vtable: thin_ptr) (tid: thread_id) : iProp Σ :=
    vtable_impl Tr ty vw vtable tid ∗ α ⊑ ty_lft ty ∗ elctx_interp ty.(ty_E) ∗
    ⌜mk_send mk → Send ty⌝ ∗ ⌜mk_sync mk → Sync ty⌝ ∗ ⌜tr_uniq Tr → view_proph_inj vw⌝.

  Global Instance dyn_impl_persistent {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} (ty: type ℭ) vw vtable tid :
    Persistent (dyn_impl Tr α mk ty vw vtable tid).
  Proof. apply _. Qed.

  (** The witness of a trait object, with a predicate [P] of the concrete type and value. *)
  Definition dyn_wit {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) (x: ~~(dynₛ 𝔐)) tid
      (P: ∀ ℭ, type ℭ → ~~ℭ → iProp Σ) : iProp Σ :=
    ∃ ℭ (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (xc: ~~ℭ),
      dyn_impl Tr α mk ty vw (dyn_vtable x) tid ∗ ⌜dyn_match ty vw x xc⌝ ∗ P ℭ ty xc.

  Lemma dyn_wit_mono {𝔐} (Tr: trait_spec 𝔐) α mk x tid P Q :
    (∀ ℭ ty xc, P ℭ ty xc -∗ Q ℭ ty xc) -∗ dyn_wit Tr α mk x tid P -∗ dyn_wit Tr α mk x tid Q.
  Proof.
    iIntros "HPQ (%ℭ & %ty & %vw & %xc & I & M & P)". iExists ℭ, ty, vw, xc. iFrame "I M".
    by iApply "HPQ".
  Qed.

  Program Definition dyn_ty {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) : type (dynₛ 𝔐) := {|
    ty_lfts := [α]; ty_E := [];
    ty_gho_own x d g tid := ⌜S (S (dyn_depth x).1) ≤ d ∧ (dyn_depth x).2 ≤ g⌝ ∗
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ▷ ty.(ty_gho_own) xc (dyn_depth x).1 (dyn_depth x).2 tid);
    ty_gho_res x d g tid := ⌜S (S (dyn_depth x).1) ≤ d ∧ (dyn_depth x).2 ≤ g⌝ ∗
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ▷ ty.(ty_gho_res) xc (dyn_depth x).1 (dyn_depth x).2 tid);
    ty_gho_pers x d g tid :=
      dyn_wit Tr α mk x tid (λ ℭ ty xc, ∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ▷ ty.(ty_gho_pers) xc d' g' tid);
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
    iExists (dyn_depth x).1, (dyn_depth x).2. iSplit; [iPureIntro; lia|]. iNext.
    by iApply ty_gho_pers_impl.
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
    iAssert (▷ ▷ ty.(ty_gho_pers) xc D Gd tid)%I as "#Pers".
    { iNext. iNext. by iApply ty_gho_pers_impl. }
    (* two steps with the borrow open: the later of the borrow and that of the ownership *)
    destruct d as [|[|d']]; [lia|lia|]. iModIntro. iModIntro. iNext. iModIntro. iModIntro. iNext.
    iMod (fupd_mask_subseteq (↑Nllft)) as "Cl"; [solve_ndisj|].
    iMod ("Back" $! (ty.(ty_gho_own) xc D Gd tid) with "[O]") as "[Bor G]".
    { iFrame "O". iIntros "!> O !> !>". iSplit; [done|]. iExists ℭ, ty, vw, xc.
      iFrame "I". iSplit; [done|]. by iNext. }
    iMod "Cl" as "_".
    iDestruct "I" as "(#Vtable & #Hα & #E & #Ms)".
    iAssert (κ ⊑ lft_intersect_list ty.(ty_lfts))%I as "#Incl'".
    { iApply (llftl_incl_trans with "[] Hα"). iApply (llftl_incl_trans with "Incl").
      iApply llftl_intersect_incl_l. }
    iMod (ty_share with "LFT Incl' Pers Gκ G Bor") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_le D d'); [lia|done|].
    iApply (step_fupdN_wand with "Shr"). iIntros ">[$ Shr] !>".
    iExists ℭ, ty, vw, xc. iFrame "Vtable Hα E Ms". iSplit; [done|].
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
    iDestruct (proph_grd_laterN_map _ _ _ _ (λ a, ((dyn_vtable x, dyn_mty x), vw $ₛ a)) _ (vπ x)
      with "GP") as "GP2".
    { intros π. rewrite dyn_vπ Hm. f_equal. symmetry. apply syn_type_morphism_commutes. }
    iApply (bi.laterN_le (d0 * (g0 + 2))); [nia|]. iNext. iIntros "G".
    iApply proph_grd_mono; [|by iApply ("GP2" with "G")]. nia.
  Qed.
  Next Obligation.
    intros. iIntros "[$ W]". iApply (dyn_wit_mono with "[] W"). iIntros (ℭ ty xc) "O".
    iNext. by iApply ty_gho_res_of_own.
  Qed.
  Next Obligation.
    intros. iIntros "[%Hd W]". iApply (dyn_wit_mono with "[] W"). iIntros (ℭ ty xc) "O".
    iExists (dyn_depth x).1, (dyn_depth x).2. iSplit; [iPureIntro; lia|]. iNext.
    by iApply ty_gho_pers_of_res.
  Qed.
  Next Obligation.
    intros 𝔐 Tr α mk E κ x d g tid G ??. iIntros "#LFT #Incl #Gκ G [%Hd (%ℭ & %ty & %vw & %xc & #I & %M & R)]".
    set D := (dyn_depth x).1. set Gd := (dyn_depth x).2.
    iDestruct "I" as "(#Vtable & #Hα & #E & #Ms)".
    iAssert (κ ⊑ lft_intersect_list ty.(ty_lfts))%I as "#Incl'".
    { iApply (llftl_incl_trans with "[] Hα"). iApply (llftl_incl_trans with "Incl").
      iApply llftl_intersect_incl_l. }
    destruct d as [|d']; [lia|]. iModIntro. iModIntro. iNext.
    iMod (ty_share_res with "LFT Incl' Gκ G R") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_le D d'); [lia|done|].
    iApply (step_fupdN_wand with "Shr"). iIntros ">($ & Shr & Inh) !>".
    iSplitL "Shr".
    { iExists ℭ, ty, vw, xc. iFrame "Vtable Hα E Ms". iSplit; [done|].
      iExists D, Gd. iFrame "Shr". iPureIntro. lia. }
    iIntros "#†". iMod ("Inh" with "†") as "R". iModIntro. iNext. iSplit; [done|].
    iExists ℭ, ty, vw, xc. iFrame "Vtable Hα E Ms". iSplit; [done|]. by iNext.
  Qed.
  Next Obligation.
    intros. iIntros "(%ℭ & %ty & %vw & %xc & (((%ps & #Hvtable & _) & _) & _) & %M & _)".
    destruct M as (_ & Hm & _). rewrite /dyn_mty in Hm.
    rewrite /syn_vtable_own /= /vtable_own /= Hm. iSplit; [|done]. iSplit; [iPureIntro; apply ty_mty_wf|by iExists ps].
  Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  Lemma dyn_wit_tid {𝔐} (Tr: trait_spec 𝔐) α mk x tid tid' P P' :
    (∀ ℭ (ty: type ℭ) xc, (mk_send mk → Send ty) → (mk_sync mk → Sync ty) →
      P ℭ ty xc ⊢ P' ℭ ty xc) →
    dyn_wit Tr α mk x tid P ⊢ dyn_wit Tr α mk x tid' P'.
  Proof.
    iIntros (HP) "(%ℭ & %ty & %vw & %xc & (#V & #Hα & #E & %Hsd & %Hsy & %HA) & %M & P)".
    iExists ℭ, ty, vw, xc. iSplitR "P".
    { iSplit; [by iApply vtable_impl_tid|]. by iFrame "Hα E". }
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

  (** The lifetime bound of a trait object is covariant, and markers can be dropped
      ([dyn Tr + Send + 'α] is a subtype of [dyn Tr + 'β] for [β ⊑ α]). The conversion back
      (the second part of the ownership of [type_incl]) is at the original witness: the
      witness of the converted ownership has the same vtable, which pins the impl
      ([vtable_pin_synty], [vtable_pin_agree], [vtable_pin_own]). *)
  Lemma dyn_subtype {𝔐} (Tr: trait_spec 𝔐) α β mk mk' E L :
    lctx_lft_incl E L β α → (mk_send mk' → mk_send mk) → (mk_sync mk' → mk_sync mk) →
    subtype E L (dyn_ty Tr α mk) (dyn_ty Tr β mk') idₛ.
  Proof.
    intros Hβ Hs Hy. iIntros "L". iDestruct (Hβ with "L") as "#Hβ". iIntros "!> #E".
    iDestruct ("Hβ" with "E") as "#Hβα".
    iAssert (□ ∀ ℭ (ty: type ℭ) vw vtable tid, dyn_impl Tr α mk ty vw vtable tid -∗ dyn_impl Tr β mk' ty vw vtable tid)%I
      as "#Imp".
    { iIntros "!>" (ℭ ty vw vtable tid) "($ & Hα & $ & %Hs' & %Hy' & %HA)". iSplit.
      - by iApply (llftl_incl_trans with "Hβα").
      - iPureIntro. split_and!; [intros ?; apply Hs'; auto|intros ?; apply Hy'; auto|done]. }
    iSplit; [done|]. iSplit.
    { iApply llftl_incl_glb; [|iApply lft_incl_static]. iApply (llftl_incl_trans with "[] Hβα").
      iApply llftl_intersect_incl_l. }
    iSplit; [|iSplit].
    - iIntros "!>" (x d g tid) "[%Hd (%ℭ & %ty & %vw & %xc & #I & %M & O)]". simpl.
      iSplitL "O".
      { iSplit; [done|]. iExists ℭ, ty, vw, xc. iSplit; [by iApply "Imp"|]. by iFrame. }
      iIntros "[_ (%ℭ' & %ty' & %vw' & %xc' & #I' & %M' & O')]". iSplit; [done|].
      iDestruct "I" as "#[[V P] I]". iDestruct "I'" as "#[[V' P'] I']".
      iDestruct (vtable_pin_synty with "P P'") as %->.
      iDestruct (vtable_pin_agree with "P P'") as "[-> _]".
      iExists ℭ, ty, vw, xc'. iFrame "V P I". iSplit.
      { iPureIntro. destruct M' as (Hsz & Hm & Hf & Hmod). split_and!; [done| | |done].
        - by rewrite Hm -!ty_mty_eq.
        - by rewrite -(ty_fval_eq ty) (ty_fval_eq ty'). }
      iApply (vtable_pin_own with "P P' O'").
    - iIntros "!>" (x d g tid) "(%ℭ & %ty & %vw & %xc & #I & %M & O)". simpl.
      iExists ℭ, ty, vw, xc. iSplit; [by iApply "Imp"|]. by iFrame.
    - iIntros "!>" (κ x d g tid) "(%ℭ & %ty & %vw & %xc & #I & %M & O)". simpl.
      iExists ℭ, ty, vw, xc. iSplit; [by iApply "Imp"|]. by iFrame.
  Qed.
End dyn_ty.

Global Hint Resolve dyn_resolve : lrust_typing.
