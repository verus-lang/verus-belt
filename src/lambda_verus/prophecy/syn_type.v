From iris.prelude Require Import prelude.
From lrust.util Require Import basic vector fancy_lists.
From lrust.lang Require Import lang heap.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Syntax for Coq type *)

Definition Mask := coPset.

(** The metadata of a pointer ([ptr_meta]), its kind ([meta_kind]) and the layout metadata
    ([layout_meta]) are in [lang/minirust.v]. *)

Inductive syn_type := intₛ (_: IntType) | boolₛ | unitₛ | Propₛ | positiveₛ
| optionₛ (_: syn_type) | listₛ (_: syn_type) | vecₛ (_: syn_type) (_: nat)
| prodₛ (_ _: syn_type) | sumₛ (_ _: syn_type)
| xprodₛ (_: list syn_type) | xsumₛ (_: list syn_type)
| at_thin_ptrₛ (_: syn_type)
| uniq_borₛ (_: syn_type)
| blockedₛ (_: syn_type)
| ghostₛ (_: syn_type)
| trackedₛ (_: syn_type)
| storableₛ (_: syn_type)
| invₛ (_: syn_type)
| local_invₛ (_: syn_type)
| pcellₛ (_: wf_lm)
| namespaceₛ
| uninit_lmₛ (_: wf_ulm)
| thin_ptrₛ
| funₛ (_: syn_type) (_: syn_type)
| exec_funₛ (_: syn_type)
| join_handleₛ (_: syn_type)
| maskₛ
| gstructₛ (_: struct_layout) (_: bool) (_: list syn_type)
| enumₛ (_: enum_layout) (_: list syn_type)
| sliceₛ (_: syn_type)
| rptrₛ (_: meta_kind)
| unionₛ (_: union_layout) (_: list syn_type)
| boxₛ (_: syn_type)
| fbytesₛ
| dynₛ (_: syn_type)
| vtable_ptrₛ
| uniq_dropₛ (_: syn_type)
| proph_ghostₛ (_: syn_type)
.

(** [uniq_dropₛ 𝔄] is the syntactic type of a droppable unique borrow ([typing/uniq_drop.v]):
    its value is that of a shared reference ([at_thin_ptrₛ 𝔄]: the address and the current value
    of the referent), its MiniRust type is that of a mutable reference. [vtable_ptrₛ] is the
    syntactic type of a stand-alone vtable pointer ([vtable_ptr_ty], [typing/dyn.v]): its value
    is that of [at_thin_ptrₛ unitₛ] (the address and a unit), its MiniRust type is
    [MPtr PTVTablePtr]. [proph_ghostₛ 𝔄] is the syntactic type of a prophecy variable of a
    ghost value of [𝔄] ([proph_ghost_ty], [typing/proph_ghost.v]; vstd's [ProphecyGhost]): its
    indep value is a witness of the inhabitation of [~~𝔄] and the id of the variable
    ([proph_ghost_prvar], of the syntactic type [ghostₛ 𝔄]), its value is the value of the
    variable, and it is zero-sized. *)

(** Uninitialized memory of a layout metadata ([uninit_lmₛ lm], [lm : wf_ulm], see
    [uninit_meta] in [lang/minirust.v]); [uninitₛ n a] is [n] bytes aligned to [a]. Its value
    is nothing for a sized layout, the length for a slice or a struct with a slice tail, and
    the metadata of a trait object (its vtable pointer and the MiniRust type of its concrete
    value) for the layout of a trait object ([ulm_car]); it determines the metadata of the
    pointers to it ([ulm_pmeta]). Its fancy value ([ulm_fval]) is that of the value that its
    bytes decode to, tagged with the metadata of a trait object ([fv_tag]). *)
Notation uninitₛ n a := (uninit_lmₛ (ulm_sz n a)).

Definition ulm_car (k: meta_kind) : Type :=
  match k with MKThin => unit | MKLen => nat | MKVtable => thin_ptr * mty end.
Definition ulm_pmeta (k: meta_kind) : ulm_car k → ptr_meta :=
  match k with
  | MKLen => λ n, PMLen n
  | MKVtable => λ x, PMVtable x.1 x.2
  | MKThin => λ _, PMThin
  end.
Definition ulm_fval (lm: layout_meta) (pm: ptr_meta) : FValue := fv_tag pm (fv_lift (ulm_val lm pm)).
Lemma ulm_pmeta_inj lm k (x x': ulm_car k) :
  lm_kind lm = k → ulm_fval lm (ulm_pmeta k x) = ulm_fval lm (ulm_pmeta k x') → x = x'.
Proof.
  intros Hk. rewrite /ulm_fval. destruct k; [by destruct x, x'| |].
  - intros Heq%fv_lift_inj. by eapply ulm_val_len_inj.
  - destruct x as [vtable m], x' as [vtable' m']. simpl. by intros [= -> ->].
Qed.
Lemma ulm_fval_top lm k (x: ulm_car k) :
  k ≠ MKVtable → fv_top (ulm_fval lm (ulm_pmeta k x)) = ulm_fval lm (ulm_pmeta k x).
Proof. rewrite /ulm_fval. destruct k; [intros; apply fv_top_lift..|done]. Qed.
Lemma ulm_fval_lift lm k (x: ulm_car k) :
  k ≠ MKVtable → ulm_fval lm (ulm_pmeta k x) = fv_lift (ulm_val lm (ulm_pmeta k x)).
Proof. rewrite /ulm_fval. by destruct k. Qed.
Global Instance ulm_car_inhabited k : Inhabited (ulm_car k).
Proof. destruct k; [exact (populate ())|exact (populate 0%nat)|exact (populate inhabitant)]. Defined.
Global Instance ulm_car_eq_dec k : EqDecision (ulm_car k).
Proof. destruct k; simpl; apply _. Defined.

(** A struct ([gstructₛ L u 𝔄l], MiniRust's [Type::Tuple]; see
    [design_docs/layout-meta-and-slices.md], §13): the fields [𝔄l] laid out by [L]. If the
    flag [u] is set, the last field is MiniRust's [unsized_field] (the tail, which may be
    dynamically sized) and [L] is the layout of the head (MiniRust's [TupleHeadLayout]: the
    offsets of the other fields, the end of the head and its alignment). A struct without
    an unsized tail is [structₛ L 𝔄l], one with it [tstructₛ L 𝔄l]. *)
Notation structₛ L 𝔄l := (gstructₛ L false 𝔄l).
Notation tstructₛ L 𝔄l := (gstructₛ L true 𝔄l).

(** A box ([boxₛ 𝔄], [design_docs/box-bytes.md]): its value [((l, bs), v)] is the location
    [l] of the pointee, the fancy bytes [bs] of the pointee and the value [v] of the
    pointee. The bytes are the [syn_vbsize v] bytes at the value-dependent MiniRust type of
    [v] (padding included); they are current state, not prophecies ([vπ] keeps them). As a
    MiniRust value a box is the pointer to [l] with the metadata of [v], as [at_thin_ptrₛ 𝔄]. The
    projections are [bx_thin_ptr], [bx_fbs] and [bx_val], the constructor [bx_of]. *)

(** The syntactic type of the integers of an [IntType]. [Zₛ] is the one of [isize]
    (the type of the integer type [int], see [typing/int.v]). *)
Notation Zₛ := (intₛ isize).

Notation syn_typel := (list syn_type).

(** The fancy bytes of the chunks of a union ([unionₛ], [design_docs/unions.md]): a byte-cell
    or a plain byte. *)
Notation fbyte := (positive + AbstractByte)%type.

(** A [plist] of options is inhabited (all [None]). *)
Fixpoint pnone {A} {F : A → Type} (l : list A) : plist (λ a, option (F a)) l :=
  match l with [] => -[] | _ :: l => None -:: pnone l end.
Global Instance plist_option_inhabited {A} (F : A → Type) l :
  Inhabited (plist (λ a, option (F a)) l) := populate (pnone l).

(** The [plist] of options with [o] at [i] and [None] elsewhere. *)
Fixpoint ponly {A} {F : A → Type} {Xl : list A} : ∀ i, option (F (Xl !!ₗ i)) → plist (λ a, option (F a)) Xl :=
  match Xl return ∀ i : fin (length Xl), option (F (Xl !!ₗ i)) → plist (λ a, option (F a)) Xl with
  | [] => fin_0_inv _
  | X :: Xl' => fin_S_inv (λ i, option (F ((X :: Xl') !!ₗ i)) → option (F X) *:: plist (λ a, option (F a)) Xl')
      (λ o, o -:: pnone Xl') (λ j o, None -:: @ponly A F Xl' j o)
  end.



Implicit Type (𝔄 𝔅: syn_type) (𝔄l 𝔅l: syn_typel).

Declare Scope syn_type_scope.
Bind Scope syn_type_scope with syn_type.
Delimit Scope syn_type_scope with ST.
Notation "()" := unitₛ : syn_type_scope.
Infix "*" := prodₛ : syn_type_scope.
Infix "+" := sumₛ : syn_type_scope.
Notation "Π!" := xprodₛ : syn_type_scope.
Notation "Σ!" := xsumₛ : syn_type_scope.
(* We use the following notation because
  [psum proph_interp_of_syn_type []] is equal to [Empty_set] *)
Notation Empty_setₛ := (xsumₛ []).

Global Instance Empty_setₛ_empty: Empty syn_type := Empty_setₛ.

Fixpoint indep_interp_of_syn_type (𝔄: syn_type) : Type :=
  match 𝔄 with
  | intₛ _ => Z | boolₛ => bool | unitₛ => () | Propₛ => Prop | positiveₛ => positive
  | optionₛ 𝔄₀ => option (indep_interp_of_syn_type 𝔄₀) | listₛ 𝔄₀ => list (indep_interp_of_syn_type 𝔄₀)
  | vecₛ 𝔄₀ n => vec (indep_interp_of_syn_type 𝔄₀) n
  | prodₛ 𝔄₀ 𝔄₁ => indep_interp_of_syn_type 𝔄₀ * indep_interp_of_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => indep_interp_of_syn_type 𝔄₀ + indep_interp_of_syn_type 𝔄₁
  | xprodₛ 𝔄l => plist indep_interp_of_syn_type 𝔄l
  | xsumₛ 𝔄l => psum indep_interp_of_syn_type 𝔄l
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => thin_ptr * indep_interp_of_syn_type 𝔄₀
  | uniq_borₛ 𝔄₀  => thin_ptr * indep_interp_of_syn_type 𝔄₀ * positive * nat * nat * Idx
  | blockedₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * positive * positive  (* first elem is only to show inhabitness *)
  | ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | trackedₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | storableₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * (nat * nat) * lft
  | invₛ 𝔄₀ => namespace * gname * indep_interp_of_syn_type 𝔄₀
  | local_invₛ 𝔄₀ => namespace * indep_interp_of_syn_type 𝔄₀
  | namespaceₛ => namespace
  | uninit_lmₛ lm => ulm_car (lm_kind (`lm))
  | pcellₛ _ => positive
  | thin_ptrₛ => thin_ptr
  | funₛ 𝔄₀ 𝔄₁ => (indep_interp_of_syn_type 𝔄₀ → indep_interp_of_syn_type 𝔄₁)
  | exec_funₛ 𝔄₀ => val * indep_interp_of_syn_type 𝔄₀
  | join_handleₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | maskₛ => Mask
  | vtable_ptrₛ => thin_ptr * ()
  | gstructₛ _ _ 𝔄l => plist indep_interp_of_syn_type 𝔄l
  | enumₛ _ 𝔄l => psum indep_interp_of_syn_type 𝔄l
  | sliceₛ 𝔄₀ => list (indep_interp_of_syn_type 𝔄₀)
  | rptrₛ _ => thin_ptr * ptr_meta
  | unionₛ _ 𝔄l => list (list fbyte) * plist (λ 𝔄, option (indep_interp_of_syn_type 𝔄)) 𝔄l
  | boxₛ 𝔄₀ => (thin_ptr * list fbyte) * indep_interp_of_syn_type 𝔄₀
  | fbytesₛ => list fbyte
  (* The metadata, the fancy value of the concrete value, the depth of its ownership and the
     model ([typing/dyn.v]). *)
  | dynₛ 𝔄₀ => (thin_ptr * mty) * FValue * (nat * nat) * indep_interp_of_syn_type 𝔄₀
  | proph_ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * positive
  end.

Notation "~~" := indep_interp_of_syn_type.

Fixpoint proph_interp_of_syn_type (𝔄: syn_type) : Type :=
  match 𝔄 with
  | intₛ _ => Z | boolₛ => bool | unitₛ => () | Propₛ => Prop | positiveₛ => positive
  | optionₛ 𝔄₀ => option (proph_interp_of_syn_type 𝔄₀) | listₛ 𝔄₀ => list (proph_interp_of_syn_type 𝔄₀)
  | vecₛ 𝔄₀ n => vec (proph_interp_of_syn_type 𝔄₀) n
  | prodₛ 𝔄₀ 𝔄₁ => proph_interp_of_syn_type 𝔄₀ * proph_interp_of_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => proph_interp_of_syn_type 𝔄₀ + proph_interp_of_syn_type 𝔄₁
  | xprodₛ 𝔄l => plist proph_interp_of_syn_type 𝔄l
  | xsumₛ 𝔄l => psum proph_interp_of_syn_type 𝔄l
  | at_thin_ptrₛ 𝔄 | uniq_dropₛ 𝔄 => thin_ptr * proph_interp_of_syn_type 𝔄
  | uniq_borₛ 𝔄 => proph_interp_of_syn_type 𝔄 * proph_interp_of_syn_type 𝔄
  | blockedₛ 𝔄₀  => ()
  | ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | trackedₛ 𝔄₀ => proph_interp_of_syn_type 𝔄₀
  | storableₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * (nat * nat) * lft
  | uninit_lmₛ lm => ulm_car (lm_kind (`lm))
  | pcellₛ _ => positive
  | thin_ptrₛ => thin_ptr
  | invₛ 𝔄₀ => namespace * gname * indep_interp_of_syn_type 𝔄₀
  | local_invₛ 𝔄₀ => namespace * indep_interp_of_syn_type 𝔄₀
  | namespaceₛ => namespace
  | funₛ 𝔄₀ 𝔄₁ => indep_interp_of_syn_type 𝔄₀ → indep_interp_of_syn_type 𝔄₁
  | exec_funₛ 𝔄₀ => val * indep_interp_of_syn_type 𝔄₀
  | join_handleₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | maskₛ => Mask
  | vtable_ptrₛ => thin_ptr * ()
  | gstructₛ _ _ 𝔄l => plist proph_interp_of_syn_type 𝔄l
  | enumₛ _ 𝔄l => psum proph_interp_of_syn_type 𝔄l
  | sliceₛ 𝔄₀ => list (proph_interp_of_syn_type 𝔄₀)
  | rptrₛ _ => thin_ptr * ptr_meta
  (* The chunks of the bytes, and the entries ([design_docs/unions.md], §5.5,
     [design_docs/byte-prophecies.md], §7.1): the final value of a [&mut U] determines the
     final chunks of its bytes. *)
  | unionₛ _ 𝔄l => list (list fbyte) * plist (λ 𝔄, option (proph_interp_of_syn_type 𝔄)) 𝔄l
  (* The location and the fancy bytes of the pointee are current state, not prophecies. *)
  | boxₛ 𝔄₀ => (thin_ptr * list fbyte) * proph_interp_of_syn_type 𝔄₀
  | fbytesₛ => list fbyte
  (* The metadata and the model. *)
  | dynₛ 𝔄₀ => (thin_ptr * mty) * proph_interp_of_syn_type 𝔄₀
  | proph_ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  end.
Coercion proph_interp_of_syn_type: syn_type >-> Sortclass.

Fixpoint abstracted_syn_type (𝔄: syn_type) : Type :=
  match 𝔄 with
  | intₛ _ => Z | boolₛ => bool | unitₛ => () | Propₛ => Prop | positiveₛ => positive
  | optionₛ 𝔄₀ => option (abstracted_syn_type 𝔄₀) | listₛ 𝔄₀ => list (abstracted_syn_type 𝔄₀)
  | vecₛ 𝔄₀ n => vec (abstracted_syn_type 𝔄₀) n
  | prodₛ 𝔄₀ 𝔄₁ => abstracted_syn_type 𝔄₀ * abstracted_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => abstracted_syn_type 𝔄₀ + abstracted_syn_type 𝔄₁
  | xprodₛ 𝔄l => plist abstracted_syn_type 𝔄l
  | xsumₛ 𝔄l => psum abstracted_syn_type 𝔄l
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => thin_ptr * abstracted_syn_type 𝔄₀
  | uniq_borₛ 𝔄₀  => thin_ptr * abstracted_syn_type 𝔄₀ * positive
  | blockedₛ 𝔄₀ => ()
  | ghostₛ 𝔄₀ => abstracted_syn_type 𝔄₀
  | trackedₛ 𝔄₀ => abstracted_syn_type 𝔄₀
  | storableₛ 𝔄₀ => abstracted_syn_type 𝔄₀ * (nat * nat) * lft
  | invₛ 𝔄₀ => namespace * gname * abstracted_syn_type 𝔄₀
  | local_invₛ 𝔄₀ => namespace * abstracted_syn_type 𝔄₀
  | namespaceₛ => namespace
  | uninit_lmₛ lm => ulm_car (lm_kind (`lm))
  | pcellₛ _ => positive
  | thin_ptrₛ => thin_ptr
  | funₛ 𝔄₀ 𝔄₁ => (indep_interp_of_syn_type 𝔄₀ → indep_interp_of_syn_type 𝔄₁)
  | exec_funₛ 𝔄₀ => val * abstracted_syn_type 𝔄₀
  | join_handleₛ 𝔄₀ => abstracted_syn_type 𝔄₀
  | maskₛ => Mask
  | vtable_ptrₛ => thin_ptr * ()
  | gstructₛ _ _ 𝔄l => plist abstracted_syn_type 𝔄l
  | enumₛ _ 𝔄l => psum abstracted_syn_type 𝔄l
  | sliceₛ 𝔄₀ => list (abstracted_syn_type 𝔄₀)
  | rptrₛ _ => thin_ptr * ptr_meta
  | unionₛ _ 𝔄l => list (list fbyte) * plist (λ 𝔄, option (abstracted_syn_type 𝔄)) 𝔄l
  | boxₛ 𝔄₀ => (thin_ptr * list fbyte) * abstracted_syn_type 𝔄₀
  | fbytesₛ => list fbyte
  | dynₛ 𝔄₀ => (thin_ptr * mty) * FValue * (nat * nat) * abstracted_syn_type 𝔄₀
  | proph_ghostₛ 𝔄₀ => abstracted_syn_type 𝔄₀ * positive
  end.
  
(** Decidable Equality *)

Fixpoint syn_type_beq 𝔄 𝔅 : bool :=
  match 𝔄, 𝔅 with
  | boolₛ, boolₛ | (), () | Propₛ, Propₛ | positiveₛ, positiveₛ
  | thin_ptrₛ, thin_ptrₛ | namespaceₛ, namespaceₛ | maskₛ, maskₛ | fbytesₛ, fbytesₛ | vtable_ptrₛ, vtable_ptrₛ
    => true
  | intₛ it, intₛ it' => bool_decide (it = it')
  | uninit_lmₛ lm, uninit_lmₛ lm' => bool_decide (lm = lm')
  | pcellₛ m, pcellₛ m' => bool_decide (m = m')
  | rptrₛ k, rptrₛ k' => bool_decide (k = k')
  | optionₛ 𝔄₀, optionₛ 𝔅₀ | listₛ 𝔄₀, listₛ 𝔅₀ | at_thin_ptrₛ 𝔄₀, at_thin_ptrₛ 𝔅₀ | uniq_dropₛ 𝔄₀, uniq_dropₛ 𝔅₀
  | uniq_borₛ 𝔄₀, uniq_borₛ 𝔅₀
  | blockedₛ 𝔄₀, blockedₛ 𝔅₀ | ghostₛ 𝔄₀, ghostₛ 𝔅₀ | invₛ 𝔄₀, invₛ 𝔅₀
  | local_invₛ 𝔄₀, local_invₛ 𝔅₀ | trackedₛ 𝔄₀, trackedₛ 𝔅₀
  | exec_funₛ 𝔄₀, exec_funₛ 𝔅₀ | join_handleₛ 𝔄₀, join_handleₛ 𝔅₀
  | storableₛ 𝔄₀, storableₛ 𝔅₀ | sliceₛ 𝔄₀, sliceₛ 𝔅₀ | boxₛ 𝔄₀, boxₛ 𝔅₀
  | dynₛ 𝔄₀, dynₛ 𝔅₀ | proph_ghostₛ 𝔄₀, proph_ghostₛ 𝔅₀
    => syn_type_beq 𝔄₀ 𝔅₀
  | 𝔄₀ * 𝔄₁, 𝔅₀ * 𝔅₁ | 𝔄₀ + 𝔄₁, 𝔅₀ + 𝔅₁ | funₛ 𝔄₀ 𝔄₁, funₛ 𝔅₀ 𝔅₁
    => syn_type_beq 𝔄₀ 𝔅₀ && syn_type_beq 𝔄₁ 𝔅₁
  | vecₛ 𝔄₀ n, vecₛ 𝔅₀ m => syn_type_beq 𝔄₀ 𝔅₀ && bool_decide (n = m)
  | Π! 𝔄l, Π! 𝔅l | Σ! 𝔄l, Σ! 𝔅l => forall2b syn_type_beq 𝔄l 𝔅l
  | gstructₛ L u 𝔄l, gstructₛ L' u' 𝔅l =>
      bool_decide (L = L') && bool_decide (u = u') && forall2b syn_type_beq 𝔄l 𝔅l
  | enumₛ L 𝔄l, enumₛ L' 𝔅l => bool_decide (L = L') && forall2b syn_type_beq 𝔄l 𝔅l
  | unionₛ L 𝔄l, unionₛ L' 𝔅l => bool_decide (L = L') && forall2b syn_type_beq 𝔄l 𝔅l
  | _, _ => false
  end%ST.

Lemma syn_type_beq_correct 𝔄 𝔅 : syn_type_beq 𝔄 𝔅 ↔ 𝔄 = 𝔅.
Proof.
  move: 𝔄 𝔅. fix FIX 1.
  assert (FIXl : ∀ 𝔄l 𝔅l, forall2b syn_type_beq 𝔄l 𝔅l ↔ 𝔄l = 𝔅l).
  { elim=> [|?? IH][|??]//=. rewrite andb_True IH FIX.
    split; [move=> [??]|move=> [=]]; by subst. }
  move=> 𝔄 𝔅; case 𝔄; case 𝔅=>//= *;
    rewrite ?andb_True ?FIX ?FIXl ?bool_decide_spec;
    try (by split; [move=> ->|move=> [=]]);
    try (by split; [move=> [->->]|move=> [=]]);
    by split; [move=> [[->->]->]|move=> [=]; intros; subst].
Qed.
Global Instance syn_type_beq_dec: EqDecision syn_type.
Proof.
  refine (λ 𝔄 𝔅, cast_if (decide (syn_type_beq 𝔄 𝔅)));
  by rewrite -syn_type_beq_correct.
Qed.

(** Decidable Inhabitedness *)

Fixpoint inh_syn_type' 𝔄 : bool :=
  match 𝔄 with
  | vecₛ 𝔄₀ n => bool_decide (n = 0%nat) || inh_syn_type' 𝔄₀
  | prodₛ 𝔄₀ 𝔄₁ => inh_syn_type' 𝔄₀ && inh_syn_type' 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => inh_syn_type' 𝔄₀ || inh_syn_type' 𝔄₁
  | funₛ 𝔄₀ 𝔄₁ => negb (inh_syn_type' 𝔄₀) || inh_syn_type' 𝔄₁
  | xprodₛ 𝔄l | gstructₛ _ _ 𝔄l => forallb inh_syn_type' 𝔄l
  | xsumₛ 𝔄l | enumₛ _ 𝔄l => existsb inh_syn_type' 𝔄l
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ | uniq_borₛ 𝔄₀ | blockedₛ 𝔄₀ | exec_funₛ 𝔄₀ | ghostₛ 𝔄₀ | trackedₛ 𝔄₀
  | invₛ 𝔄₀ | local_invₛ 𝔄₀ | join_handleₛ 𝔄₀ | storableₛ 𝔄₀ | boxₛ 𝔄₀ | dynₛ 𝔄₀
  | proph_ghostₛ 𝔄₀
    => inh_syn_type' 𝔄₀
  | _ => true
  end.

Fixpoint inh_syn_type 𝔄 : bool :=
  match 𝔄 with
  | vecₛ 𝔄₀ n => bool_decide (n = 0%nat) || inh_syn_type 𝔄₀
  | prodₛ 𝔄₀ 𝔄₁ => inh_syn_type 𝔄₀ && inh_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => inh_syn_type 𝔄₀ || inh_syn_type 𝔄₁
  | funₛ 𝔄₀ 𝔄₁ => negb (inh_syn_type' 𝔄₀) || inh_syn_type' 𝔄₁
  | xprodₛ 𝔄l | gstructₛ _ _ 𝔄l => forallb inh_syn_type 𝔄l
  | xsumₛ 𝔄l | enumₛ _ 𝔄l => existsb inh_syn_type 𝔄l
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ | uniq_borₛ 𝔄₀ | trackedₛ 𝔄₀ | boxₛ 𝔄₀ | dynₛ 𝔄₀ => inh_syn_type 𝔄₀
  | exec_funₛ 𝔄₀ | ghostₛ 𝔄₀ | storableₛ 𝔄₀ | invₛ 𝔄₀ | local_invₛ 𝔄₀ | join_handleₛ 𝔄₀
  | proph_ghostₛ 𝔄₀ => inh_syn_type' 𝔄₀
  | _ => true
  end.

Local Instance namespace_inhabited : Inhabited namespace := populate nroot.

Local Lemma of_just_and_neg_inh_syn_type' {𝔄} :
  (inh_syn_type' 𝔄 → ~~𝔄) * (negb (inh_syn_type' 𝔄) → ~~𝔄 → ∅).
Proof.
  move: 𝔄. fix FIX 1. move=> 𝔄. split.
  - case: 𝔄=>//=; try by (move=> *; exact inhabitant).
    + move=> ? n. case Eq: (bool_decide (n = 0%nat))=>/=.
      * move: Eq=> /bool_decide_eq_true ->?. exact [#].
      * move=> ?. by apply (vreplicate n), FIX.
    + move=> ?? /andb_True[??]. constructor; by apply FIX.
    + move=> 𝔄?. case Eq: (inh_syn_type' 𝔄)=>/= H.
      * apply inl, FIX. by rewrite Eq.
      * by apply inr, FIX.
    + elim; [move=> ?; exact -[]|]=> ?? IH /andb_True [??].
      split; by [apply FIX|apply IH].
    + elim; [done|]=>/= 𝔄 ? IH. case Eq: (inh_syn_type' 𝔄)=>/= H.
      * left. apply FIX. by rewrite Eq.
      * right. by apply IH.
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x, inhabitant, 0, 0, inhabitant).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x, inhabitant, inhabitant).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x, inhabitant, (∅ : lft)).
    + move=> 𝔄 x. exact (inhabitant, inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄?. case Eq: (inh_syn_type' 𝔄)=>/= ??; [by apply FIX|].
      apply (@absurd ∅ _). eapply FIX; [|done]. by rewrite Eq. 
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x).
    + move=> _ _. elim; [move=> ?; exact -[]|]=> ?? IH /andb_True [??].
      split; by [apply FIX|apply IH].
    + move=> _. elim; [done|]=>/= 𝔄 ? IH. case Eq: (inh_syn_type' 𝔄)=>/= H.
      * left. apply FIX. by rewrite Eq.
      * right. by apply IH.
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x, inhabitant).
  - case: 𝔄=>//=.
    + move=> ?[|?]; rewrite negb_orb=> /andb_True[/negb_True/bool_decide_spec ??] v;
      [lia|]. by eapply FIX, vhd.
    + move=> 𝔄?. rewrite negb_andb.
      case Eq: (inh_syn_type' 𝔄)=>/= ?[a?]; [by eapply FIX|].
      eapply FIX; [|apply a]. by rewrite Eq.
    + move=> ??. by rewrite negb_orb=> /andb_True[??] [a|b];
      eapply FIX; [|apply a| |apply b].
    + elim; [done|]=> 𝔄 ? IH. rewrite negb_andb. case Eq: (inh_syn_type' 𝔄)
      =>/= ?[??]; [by apply IH|]. eapply FIX; [|done]. by rewrite Eq.
    + move=> l n ps. move: l n ps.
      elim; [move=> ?; by apply absurd|]=> ?? IH.
      rewrite negb_orb=> /andb_True[??] [?|?]; by [eapply FIX|apply IH].
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg [x _]. exact (snd (FIX 𝔄) Hneg (snd (fst (fst (fst x))))).
    + move=> 𝔄 Hneg [x _]. exact (snd (FIX 𝔄) Hneg (fst x)).
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg x.1.1).
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg (snd x)).
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg (snd x)).
    + move=> ??. rewrite negb_negb_orb=> /andb_True[??] f. eapply FIX; [done|].
      by apply f, FIX. 
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg (snd x)).
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg x).
    + move=> _ _. elim; [done|]=> 𝔄 ? IH. rewrite negb_andb. case Eq: (inh_syn_type' 𝔄)
      =>/= ?[??]; [by apply IH|]. eapply FIX; [|done]. by rewrite Eq.
    + move=> _ l n x. move: l n x.
      elim; [move=> ?; by apply absurd|]=> ?? IH.
      rewrite negb_orb=> /andb_True[??] [?|?]; by [eapply FIX|apply IH].
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg [x _]. exact (snd (FIX 𝔄) Hneg x).
Qed.

Local Lemma of_just_and_neg_inh_syn_type {𝔄} :
  (inh_syn_type 𝔄 → 𝔄) * (negb (inh_syn_type 𝔄) → 𝔄 → ∅).
Proof.
  move: 𝔄. fix FIX 1. move=> 𝔄. split.
  - case: 𝔄=>//=; try by (move=> *; exact inhabitant).
    + move=> ? n. case Eq: (bool_decide (n = 0%nat))=>/=.
      * move: Eq=> /bool_decide_eq_true ->?. exact [#].
      * move=> ?. by apply (vreplicate n), FIX.
    + move=> ?? /andb_True[??]. constructor; by apply FIX.
    + move=> 𝔄?. case Eq: (inh_syn_type 𝔄)=>/= H.
      * apply inl, FIX. by rewrite Eq.
      * by apply inr, FIX.
    + elim; [move=> ?; exact -[]|]=> ?? IH /andb_True [??].
      split; by [apply FIX|apply IH].
    + elim; [done|]=>/= 𝔄 ? IH. case Eq: (inh_syn_type 𝔄)=>/= H.
      * left. apply FIX. by rewrite Eq.
      * right. by apply IH.
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (@of_just_and_neg_inh_syn_type' 𝔄) x).
    + move=> 𝔄 x. exact (fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (@of_just_and_neg_inh_syn_type' 𝔄) x, inhabitant, (∅ : lft)).
    + move=> 𝔄 x. exact (inhabitant, inhabitant, fst (@of_just_and_neg_inh_syn_type' 𝔄) x).
    + move=> 𝔄 x. exact (inhabitant, fst (@of_just_and_neg_inh_syn_type' 𝔄) x).
    + move=> 𝔄?. case Eq: (inh_syn_type' 𝔄)=>/= ??; [by apply @of_just_and_neg_inh_syn_type'|].
      apply (@absurd ∅ _). eapply @of_just_and_neg_inh_syn_type'; [|done]. by rewrite Eq. 
    + move=> 𝔄 x. exact (inhabitant, fst (@of_just_and_neg_inh_syn_type' 𝔄) x).
    + move=> 𝔄 x. exact (fst (@of_just_and_neg_inh_syn_type' 𝔄) x).
    + move=> _ _. elim; [move=> ?; exact -[]|]=> ?? IH /andb_True [??].
      split; by [apply FIX|apply IH].
    + move=> _. elim; [done|]=>/= 𝔄 ? IH. case Eq: (inh_syn_type 𝔄)=>/= H.
      * left. apply FIX. by rewrite Eq.
      * right. by apply IH.
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (inhabitant, fst (FIX 𝔄) x).
    + move=> 𝔄 x. exact (fst (@of_just_and_neg_inh_syn_type' 𝔄) x).
  - case: 𝔄=>//=.
    + move=> ?[|?]; rewrite negb_orb=> /andb_True[/negb_True/bool_decide_spec ??] v;
      [lia|]. by eapply FIX, vhd.
    + move=> 𝔄?. rewrite negb_andb.
      case Eq: (inh_syn_type 𝔄)=>/= ?[a?]; [by eapply FIX|].
      eapply FIX; [|apply a]. by rewrite Eq.
    + move=> ??. by rewrite negb_orb=> /andb_True[??] [a|b];
      eapply FIX; [|apply a| |apply b].
    + elim; [done|]=> 𝔄 ? IH. rewrite negb_andb. case Eq: (inh_syn_type 𝔄)
      =>/= ?[??]; [by apply IH|]. eapply FIX; [|done]. by rewrite Eq.
    + move=> l n x. move: l n x.
      elim; [move=> ?; by apply absurd|]=> ?? IH.
      rewrite negb_orb=> /andb_True[??] [?|?]; by [eapply FIX|apply IH].
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg [x _]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg x. exact (snd (@of_just_and_neg_inh_syn_type' 𝔄) Hneg x).
    + move=> 𝔄 Hneg x. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg x. exact (snd (@of_just_and_neg_inh_syn_type' 𝔄) Hneg x.1.1).
    + move=> 𝔄 Hneg x. exact (snd (@of_just_and_neg_inh_syn_type' 𝔄) Hneg (snd x)).
    + move=> 𝔄 Hneg x. exact (snd (@of_just_and_neg_inh_syn_type' 𝔄) Hneg (snd x)).
    + move=> ??. rewrite negb_negb_orb=> /andb_True[??] f. eapply @of_just_and_neg_inh_syn_type'; [done|].
      by apply f, @of_just_and_neg_inh_syn_type'.
    + move=> 𝔄 Hneg x. exact (snd (@of_just_and_neg_inh_syn_type' 𝔄) Hneg (snd x)).
    + move=> 𝔄 Hneg x. exact (snd (@of_just_and_neg_inh_syn_type' 𝔄) Hneg x).
    + move=> _ _. elim; [done|]=> 𝔄 ? IH. rewrite negb_andb. case Eq: (inh_syn_type 𝔄)
      =>/= ?[??]; [by apply IH|]. eapply FIX; [|done]. by rewrite Eq.
    + move=> _ l n x. move: l n x.
      elim; [move=> ?; by apply absurd|]=> ?? IH.
      rewrite negb_orb=> /andb_True[??] [?|?]; by [eapply FIX|apply IH].
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg [_ x]. exact (snd (FIX 𝔄) Hneg x).
    + move=> 𝔄 Hneg x. exact (snd (@of_just_and_neg_inh_syn_type' 𝔄) Hneg x).
Qed.
  
Lemma of_inh_syn_type {𝔄} : inh_syn_type 𝔄 → 𝔄.
Proof. apply of_just_and_neg_inh_syn_type. Qed.
Lemma of_neg_inh_syn_type {𝔄} : negb (inh_syn_type 𝔄) → 𝔄 → ∅.
Proof. apply of_just_and_neg_inh_syn_type. Qed.
Lemma to_inh_syn_type {𝔄} (x: 𝔄) : inh_syn_type 𝔄.
Proof.
  case Eq: (inh_syn_type 𝔄); [done|]. apply (absurd (A:=∅)).
  eapply of_neg_inh_syn_type; [|done]. by rewrite Eq.
Qed.
Lemma to_neg_inh_syn_type {𝔄} (f: 𝔄 → ∅) : negb (inh_syn_type 𝔄).
Proof.
  case Eq: (inh_syn_type 𝔄); [|done].
  apply (absurd (A:=∅)), f, of_inh_syn_type. by rewrite Eq.
Qed.

Definition syn_typei: Type := {𝔄 | inh_syn_type 𝔄}.
Implicit Type 𝔄i 𝔅i: syn_typei.

Definition of_syn_typei 𝔄i : Type := `𝔄i.
Coercion of_syn_typei: syn_typei >-> Sortclass.


Record proph_var := PrVar { pv_ty: syn_typei; pv_id: positive }.
Add Printing Constructor proph_var.

Global Instance proph_var_eq_dec: EqDecision proph_var.
Proof. solve_decision. Qed.

Definition indep_interp_of_syn_typei 𝔄i : Type := indep_interp_of_syn_type (`𝔄i).

Definition proph_asn := ∀ξ: proph_var, ξ.(pv_ty).
Notation proph A := (proph_asn → A).

Global Instance syn_typei_inhabited 𝔄i : Inhabited 𝔄i.
Proof. apply populate. case 𝔄i=> ??. by apply of_inh_syn_type. Qed.

Global Instance proph_asn_inhabited: Inhabited proph_asn.
Proof. apply populate. case=> ??. apply inhabitant. Qed.

(** The prophecy variable backing a unique borrow. It ranges over the borrow's
    value together with its fancy bytes ([fbytesₛ], [design_docs/byte-prophecies.md]: the
    fancy bytes of the referent when the borrow ends), a pair of depth indices and a ghost
    name: the depth indices are tracked at the type-system level by embedding [positiveₛ]
    into the variable's type (a depth [d] is encoded as [Pos.of_succ_nat d]); the ghost name
    is the name of the ghost variable holding the state of the borrow's pinned body (see
    [typing/uniq_util.v]). [uniq_cell_dflt v] is a value of it with the value [v] (it
    witnesses that the type of the variable is inhabited). *)
Definition uniq_cellₛ (𝔄: syn_type) : syn_type := (𝔄 * (fbytesₛ * (positiveₛ * (positiveₛ * positiveₛ))))%ST.
Definition uniq_cell_dflt {𝔄} (v: 𝔄) : uniq_cellₛ 𝔄 := (v, ([], (1%positive, (1%positive, 1%positive)))).

(** The prophecy variable of a value [(x₀, ξi)] of [proph_ghostₛ 𝔄]: the variable of id [ξi]
    of the syntactic type [ghostₛ 𝔄] (whose values are the indep values of [𝔄]); [x₀]
    witnesses that this type is inhabited. *)
Definition proph_ghost_tyi {𝔄} (x₀: ~~𝔄) : syn_typei :=
  ghostₛ 𝔄 ↾ to_inh_syn_type (𝔄:=ghostₛ 𝔄) x₀.
Definition proph_ghost_prvar {𝔄} (x₀: ~~𝔄) (ξi: positive) : proph_var :=
  PrVar (proph_ghost_tyi x₀) ξi.

Lemma proph_ghost_prvar_irrel {𝔄} (x₀ x₀': ~~𝔄) ξi :
  proph_ghost_prvar x₀ ξi = proph_ghost_prvar x₀' ξi.
Proof. rewrite /proph_ghost_prvar /proph_ghost_tyi. do 2 f_equal. apply proof_irrel. Qed.

Fixpoint vπ {𝔄} : ~~𝔄 → proph_asn → 𝔄 :=
  match 𝔄 return ~~𝔄 → proph_asn → 𝔄 with
  | intₛ _ => λ x π , x
  | boolₛ => λ x π , x
  | unitₛ => λ x π , x
  | Propₛ => λ x π , x
  | positiveₛ => λ x π , x
  | thin_ptrₛ => λ x π , x
  | optionₛ 𝔄₀ => λ x π , (match x with Some x0 => Some (@vπ 𝔄₀ x0 π) | None => None end)
  | listₛ 𝔄₀ => λ x π , fmap (λ x0 , @vπ 𝔄₀ x0 π) x
  | vecₛ 𝔄₀ n => λ x π , vmap (λ x0 , @vπ 𝔄₀ x0 π) x
  | prodₛ 𝔄₀ 𝔄₁ => λ x π , (@vπ 𝔄₀ (fst x) π, @vπ 𝔄₁ (snd x) π)
  | sumₛ 𝔄₀ 𝔄₁ => λ x π , match x with inl x0 => inl (@vπ 𝔄₀ x0 π) | inr x1 => inr (@vπ 𝔄₁ x1 π) end
  | xprodₛ 𝔄l => λ x π , pmap (λ _ x0 , vπ x0 π) x
  | xsumₛ 𝔄l => λ x π , psum_map1 (λ _ x0, vπ x0 π) x
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => λ x π , (fst x, @vπ 𝔄₀ (snd x) π)
  | invₛ 𝔄₀  => λ x π , (fst (fst x), snd (fst x), snd x)
  | local_invₛ 𝔄₀  => λ x π , (fst x, snd x)
  | uniq_borₛ 𝔄₀  => λ x π ,
      (match x with
        (l, x₀, ξi, d', g', idx) =>
          (@vπ 𝔄₀ x₀ π,
           (π (PrVar (uniq_cellₛ 𝔄₀ ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄₀ x₀ inhabitant))) ξi)).1)
      end)
  | blockedₛ 𝔄₀ => λ '(x₀, ξi, ζi) π , ()
  (*| blockedₛ 𝔄₀  => λ '(x₀, ξi) π , π (PrVar (𝔄₀ ↾ to_inh_syn_type (@vπ 𝔄₀ x₀ inhabitant)) ξi)*)
  | ghostₛ 𝔄₀ => λ x π, x
  | trackedₛ 𝔄₀ => λ x π, (@vπ 𝔄₀ x π)
  | storableₛ 𝔄₀ => λ x π, x
  | uninit_lmₛ _ => λ x π, x
  | pcellₛ _ => λ x π, x
  | funₛ 𝔄₀ 𝔄₁ => λ x π, x
  | join_handleₛ 𝔄₀  => λ x π , x
  | exec_funₛ 𝔄₀  => λ x π , x
  | maskₛ => λ x π, x
  | vtable_ptrₛ => λ x π, x
  | namespaceₛ => λ x π, x
  | gstructₛ _ _ 𝔄l => λ x π , pmap (λ _ x0 , vπ x0 π) x
  | enumₛ _ 𝔄l => λ x π , psum_map1 (λ _ x0, vπ x0 π) x
  | sliceₛ 𝔄₀ => λ x π , fmap (λ x0 , @vπ 𝔄₀ x0 π) x
  | rptrₛ _ => λ x π , x
  | unionₛ _ 𝔄l => λ x π ,
      (x.1, pmap (λ _ o, match o with Some y => Some (vπ y π) | None => None end) x.2)
  | boxₛ 𝔄₀ => λ x π, (x.1, @vπ 𝔄₀ x.2 π)
  | fbytesₛ => λ x π, x
  | dynₛ 𝔄₀ => λ x π, (x.1.1.1, @vπ 𝔄₀ x.2 π)
  | proph_ghostₛ 𝔄₀ => λ x π, π (proph_ghost_prvar x.1 x.2)
  end.
  
Fixpoint plist_to_list {A: Type} {U: Type} {Xl} (xl: plist (λ (_ : A), U) Xl) : list U :=
  match Xl, xl with [], _ => [] | _::_, x -:: xl' => x :: (plist_to_list xl') end.

Lemma length_plist_to_list {A: Type} {U: Type} {Xl} (xl: plist (λ (_ : A), U) Xl) :
  length (plist_to_list xl) = length Xl.
Proof. induction Xl as [|X Xl IH]; [done|]. destruct xl as [x xl]. by rewrite /= IH. Qed.

Lemma plist_to_list_pmap_lookup {A} {F: A → Type} {B} (h: ∀ X, F X → B) {Xl: list A}
    (xl: plist F Xl) (i: fin (length Xl)) :
  plist_to_list (pmap h xl) !! fin_to_nat i = Some (h _ (xl -!! i)).
Proof.
  induction Xl as [|X Xl IH] in xl, i |- *; [inv_fin i|]. destruct xl as [x xl].
  inv_fin i; [done|]. intros j. apply IH.
Qed.

Lemma plist_to_list_pmap_opt_Some {A} {F : A → Type} {B} (h : ∀ X, F X → B) {Xl : list A}
    (xl : plist (λ X, option (F X)) Xl) j w :
  plist_to_list (pmap (λ X (o : option (F X)), match o with Some y => Some (h X y) | None => None end) xl)
    !! j = Some (Some w) →
  ∃ i : fin (length Xl), j = fin_to_nat i ∧ ∃ y, xl -!! i = Some y ∧ h _ y = w.
Proof.
  induction Xl as [|X Xl IH] in xl, j |- *; [done|]. destruct xl as [o xl], j as [|j]; simpl.
  - destruct o as [y|]; [|done]. intros [= <-]. exists 0%fin. split; [done|]. by exists y.
  - intros (i & -> & Hy)%IH. by exists (FS i).
Qed.

Lemma plist_to_list_pmap_pnone {A} {F : A → Type} {B} (h : ∀ X, F X → B) (Xl : list A) :
  plist_to_list (pmap (λ X (o : option (F X)), match o with Some y => Some (h X y) | None => None end)
    (pnone (F:=F) Xl)) = replicate (length Xl) None.
Proof. induction Xl as [|X Xl IH]; [done|]. by rewrite /= IH. Qed.

Lemma ponly_lookup {A} {F: A → Type} {Xl: list A} (i: fin (length Xl)) (o: option (F (Xl !!ₗ i))) :
  ponly i o -!! i = o.
Proof. induction Xl as [|X Xl IH]; [inv_fin i|]. inv_fin i; [done|]. intros j o. apply IH. Qed.

Lemma plist_to_list_pmap_ponly {A} {F : A → Type} {B} (h : ∀ X, F X → B) (Xl : list A) i o :
  plist_to_list (pmap (λ X (o : option (F X)), match o with Some y => Some (h X y) | None => None end)
    (ponly (F:=F) (Xl:=Xl) i o)) =
  <[fin_to_nat i := match o with Some y => Some (h _ y) | None => None end]> (replicate (length Xl) None).
Proof.
  induction Xl as [|X Xl IH]; [inv_fin i|]. inv_fin i.
  - intros o. by rewrite /= plist_to_list_pmap_pnone.
  - intros j o. by rewrite /= IH.
Qed.
  
Fixpoint ξl {𝔄} : ~~𝔄 → list proph_var :=
  match 𝔄 return ~~𝔄 → list proph_var with
  | intₛ _ => λ x , []
  | boolₛ => λ x , []
  | unitₛ => λ x , []
  | Propₛ => λ x , []
  | positiveₛ => λ x , []
  | thin_ptrₛ => λ x , []
  | optionₛ 𝔄₀ => λ x , (match x with Some x0 => (@ξl 𝔄₀ x0) | None => [] end)
  | listₛ 𝔄₀ => λ x , List.concat (fmap (λ x0 , @ξl 𝔄₀ x0) x)
  | vecₛ 𝔄₀ n => λ x , List.concat (fmap (λ x0 , @ξl 𝔄₀ x0) (vec_to_list x))
  | prodₛ 𝔄₀ 𝔄₁ => λ x , (@ξl 𝔄₀ (fst x) ++ @ξl 𝔄₁ (snd x))
  | sumₛ 𝔄₀ 𝔄₁ => λ x , match x with inl x0 => (@ξl 𝔄₀ x0) | inr x1 => (@ξl 𝔄₁ x1) end
  | xprodₛ 𝔄l => λ x , List.concat (plist_to_list (pmap (λ _ x0 , ξl x0) x))
  | xsumₛ 𝔄l => λ x ,
      match to_xsum (psum_map1 (λ _ x0, ξl x0) x) return (list proph_var) with
          xinj _ l => l
      end
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => λ x , (@ξl 𝔄₀ (snd x))
  | invₛ 𝔄₀  => λ x , []
  | local_invₛ 𝔄₀  => λ x , []
  | uniq_borₛ 𝔄₀  => λ x ,
      (match x with
        (l, x₀, ξi, d', g', idx) =>
          let ξ := PrVar (uniq_cellₛ 𝔄₀ ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄₀ x₀ inhabitant))) ξi in
          ξ :: @ξl 𝔄₀ x₀
      end)
  | blockedₛ 𝔄₀ => λ '(x₀, ξi, ζi) , []
  (*| blockedₛ 𝔄₀  => λ '(x₀, ξi) π , π (PrVar (𝔄₀ ↾ to_inh_syn_type (@vπ 𝔄₀ x₀ inhabitant)) ξi)*)
  | ghostₛ 𝔄₀ => λ x, []
  | trackedₛ 𝔄₀ => λ x, (@ξl 𝔄₀ x)
  | storableₛ 𝔄₀ => λ x , []
  | uninit_lmₛ _ => λ x , []
  | pcellₛ _ => λ x , []
  | funₛ 𝔄₀ 𝔄₁ => λ x , []
  | join_handleₛ 𝔄₀  => λ x , []
  | exec_funₛ 𝔄₀  => λ x , []
  | maskₛ => λ x , []
  | vtable_ptrₛ => λ x , []
  | namespaceₛ => λ x , []
  | gstructₛ _ _ 𝔄l => λ x , List.concat (plist_to_list (pmap (λ _ x0 , ξl x0) x))
  | enumₛ _ 𝔄l => λ x ,
      match to_xsum (psum_map1 (λ _ x0, ξl x0) x) return (list proph_var) with
          xinj _ l => l
      end
  | sliceₛ 𝔄₀ => λ x , List.concat (fmap (λ x0 , @ξl 𝔄₀ x0) x)
  | rptrₛ _ => λ x , []
  | unionₛ _ 𝔄l => λ x ,
      List.concat (plist_to_list (pmap (λ _ o, match o with Some y => ξl y | None => [] end) x.2))
  | boxₛ 𝔄₀ => λ x, @ξl 𝔄₀ x.2
  | fbytesₛ => λ x, []
  | dynₛ 𝔄₀ => λ x, @ξl 𝔄₀ x.2
  | proph_ghostₛ 𝔄₀ => λ x, [proph_ghost_prvar x.1 x.2]
  end.
  
  
Definition blockedπ {𝔄} : ~~(blockedₛ 𝔄) → proph_asn → 𝔄 :=
  match 𝔄 return ~~(blockedₛ 𝔄) → proph_asn → 𝔄 with
    | uniq_borₛ 𝔄₀ => λ '(x, ξi, ζi) π ,
      (match x with
        (l, x₀, ξi', d', g', idx) =>
          ((π (PrVar (uniq_cellₛ 𝔄₀ ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄₀ x₀ inhabitant))) ξi')).1,
           (π (PrVar (uniq_cellₛ 𝔄₀ ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄₀ x₀ inhabitant))) ζi)).1)
      end)
    | 𝔄₀ => λ '(x, ξi, ζi) π , π (PrVar (𝔄₀ ↾ to_inh_syn_type (@vπ 𝔄₀ x inhabitant)) ξi)
  end.

(** The type of the prophecy variable of a unique borrow of current value [x₀]. *)
Definition uniq_cell_tyi {𝔄} (x₀: ~~𝔄) : syn_typei :=
  uniq_cellₛ 𝔄 ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄 x₀ inhabitant)).
Definition uniq_prvar {𝔄} (x₀: ~~𝔄) (ξi: positive) : proph_var :=
  PrVar (uniq_cell_tyi x₀) ξi.

Lemma uniq_cell_tyi_irrel {𝔄} (x₀ x₀': ~~𝔄) : uniq_cell_tyi x₀ = uniq_cell_tyi x₀'.
Proof. rewrite /uniq_cell_tyi. f_equal. apply proof_irrel. Qed.

Lemma uniq_prvar_irrel {𝔄} (x₀ x₀': ~~𝔄) ξi : uniq_prvar x₀ ξi = uniq_prvar x₀' ξi.
Proof. rewrite /uniq_prvar. f_equal. apply uniq_cell_tyi_irrel. Qed.

Lemma vπ_uniq_bor {𝔄} l (x₀: ~~𝔄) ξi d' g' idx :
  @vπ (uniq_borₛ 𝔄) (l, x₀, ξi, d', g', idx) =
    λ π, (vπ x₀ π, (π (uniq_prvar x₀ ξi)).1).
Proof. done. Qed.

Lemma ξl_uniq_bor {𝔄} l (x₀: ~~𝔄) ξi d' g' idx :
  @ξl (uniq_borₛ 𝔄) (l, x₀, ξi, d', g', idx) = uniq_prvar x₀ ξi :: ξl x₀.
Proof. done. Qed.

Fixpoint syn_abstract {𝔄} : ~~𝔄 → abstracted_syn_type 𝔄 :=
  match 𝔄 return ~~𝔄 → abstracted_syn_type 𝔄 with
  | intₛ _ => λ x , x
  | boolₛ => λ x , x
  | unitₛ => λ x , x
  | Propₛ => λ x , x
  | positiveₛ => λ x , x
  | thin_ptrₛ => λ x , x
  | optionₛ 𝔄₀ => λ x , (match x with Some x0 => Some (@syn_abstract 𝔄₀ x0) | None => None end)
  | listₛ 𝔄₀ => λ x , fmap (λ x0 , @syn_abstract 𝔄₀ x0) x
  | vecₛ 𝔄₀ n => λ x , vmap (λ x0 , @syn_abstract 𝔄₀ x0) x
  | prodₛ 𝔄₀ 𝔄₁ => λ x , (@syn_abstract 𝔄₀ (fst x), @syn_abstract 𝔄₁ (snd x))
  | sumₛ 𝔄₀ 𝔄₁ => λ x , match x with inl x0 => inl (@syn_abstract 𝔄₀ x0) | inr x1 => inr (@syn_abstract 𝔄₁ x1) end
  | xprodₛ 𝔄l => λ x , pmap (λ _ x0 , syn_abstract x0) x
  | xsumₛ 𝔄l => λ x , psum_map1 (λ _ x0, syn_abstract x0) x
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => λ x , (fst x, @syn_abstract 𝔄₀ (snd x))
  | invₛ 𝔄₀  => λ x , (fst (fst x), snd (fst x), @syn_abstract 𝔄₀ (snd x))
  | local_invₛ 𝔄₀  => λ x , (fst x, @syn_abstract 𝔄₀ (snd x))
  | uniq_borₛ 𝔄₀  => λ x ,
      (match x with (l, x₀, ξi, d', g', idx) => (l, @syn_abstract 𝔄₀ x₀, ξi) end)
  | blockedₛ 𝔄₀ => λ '(x₀, ξi, ζi) , ()
  | ghostₛ 𝔄₀ => λ x , @syn_abstract 𝔄₀ x
  | trackedₛ 𝔄₀ => λ x , @syn_abstract 𝔄₀ x
  | storableₛ 𝔄₀ => λ x , (@syn_abstract 𝔄₀ x.1.1, x.1.2, x.2)
  | uninit_lmₛ _ => λ x , x
  | pcellₛ _ => λ x , x
  | funₛ 𝔄₀ 𝔄₁ => λ x , x
  | join_handleₛ 𝔄₀  => λ x , @syn_abstract 𝔄₀ x
  | exec_funₛ 𝔄₀  => λ x  , (fst x, @syn_abstract 𝔄₀ (snd x))
  | maskₛ => λ x , x
  | vtable_ptrₛ => λ x , x
  | namespaceₛ => λ x , x
  | gstructₛ _ _ 𝔄l => λ x , pmap (λ _ x0 , syn_abstract x0) x
  | enumₛ _ 𝔄l => λ x , psum_map1 (λ _ x0, syn_abstract x0) x
  | sliceₛ 𝔄₀ => λ x , fmap (λ x0 , @syn_abstract 𝔄₀ x0) x
  | rptrₛ _ => λ x , x
  | unionₛ _ 𝔄l => λ x ,
      (x.1, pmap (λ _ o, match o with Some y => Some (syn_abstract y) | None => None end) x.2)
  | boxₛ 𝔄₀ => λ x, (x.1, @syn_abstract 𝔄₀ x.2)
  | fbytesₛ => λ x, x
  | dynₛ 𝔄₀ => λ x, (x.1, @syn_abstract 𝔄₀ x.2)
  | proph_ghostₛ 𝔄₀ => λ x, (@syn_abstract 𝔄₀ x.1, x.2)
  end.

(** ** Boxes

The projections of a box value [((l, bs), v)] ([boxₛ 𝔄]), for its value ([~~(boxₛ 𝔄)]) and
for its prophetic value ([boxₛ 𝔄]): the location [bx_thin_ptr], the fancy bytes of the pointee
[bx_fbs] and the pointee [bx_val]; [bx_lv] is the location and the pointee (a value of
[at_thin_ptrₛ 𝔄]), and [bx_of l bs v] is the box value [((l, bs), v)]. *)
Definition bx_thin_ptr {A} (x: (thin_ptr * list fbyte) * A) : thin_ptr := x.1.1.
Definition bx_fbs {A} (x: (thin_ptr * list fbyte) * A) : list fbyte := x.1.2.
Definition bx_val {A} (x: (thin_ptr * list fbyte) * A) : A := x.2.
Definition bx_lv {A} (x: (thin_ptr * list fbyte) * A) : thin_ptr * A := (x.1.1, x.2).
Definition bx_of {A} (l: thin_ptr) (bs: list fbyte) (v: A) : (thin_ptr * list fbyte) * A := ((l, bs), v).
Global Arguments bx_thin_ptr {_} _ /.
Global Arguments bx_fbs {_} _ /.
Global Arguments bx_val {_} _ /.
Global Arguments bx_lv {_} _ /.
Global Arguments bx_of {_} _ _ _ /.

(** The final value of a unique borrow does not depend on the current value in the type of
    its prophecy variable. *)
Lemma uniq_prvar_fst_irrel {𝔄} (x₀ x₀': ~~𝔄) ξi (π: proph_asn) :
  (π (uniq_prvar x₀ ξi)).1 = (π (uniq_prvar x₀' ξi)).1.
Proof.
  rewrite /uniq_prvar /uniq_cell_tyi.
  generalize (to_inh_syn_type (uniq_cell_dflt (vπ x₀ inhabitant))) as p.
  generalize (to_inh_syn_type (uniq_cell_dflt (vπ x₀' inhabitant))) as p'.
  intros p' p. by rewrite (proof_irrel p p').
Qed.

(** * MiniRust types and values of syntactic types

The MiniRust type [syn_mty 𝔄] (see [lang/minirust.v]) of a syntactic type, and the
MiniRust value [syn_val x] (if any) of [x : ~~𝔄]. They
are determined by the syntactic type: every semantic type [ty : type 𝔄] has
[ty_mty ty = syn_mty 𝔄] and [ty_val ty = syn_val] (see [typing/type.v]). A pointer is
[MPtr] of its pointer type (MiniRust's [PtrType]): a shared reference ([at_thin_ptrₛ 𝔄],
[at_thin_ptr_pt]), a mutable reference ([uniq_borₛ 𝔄], [uniq_dropₛ 𝔄]) and a box ([boxₛ 𝔄]) have
the pointee information of [𝔄] ([syn_pointee]); the value and the representation of a
pointer depend only on the metadata kind of its type ([decode_value_ptr]).

Layouts (sizes are abstract):
- [intₛ it] is [MInt it], [boolₛ] is [MBool], and the pointer-like types ([thin_ptrₛ],
  [at_thin_ptrₛ], [uniq_dropₛ], [boxₛ], [uniq_borₛ], [exec_funₛ], [rptrₛ], [vtable_ptrₛ]) are [MPtr];
- a struct [structₛ L 𝔄l] is laid out by its explicit layout [L] ([struct_mty]);
- an enum [enumₛ EL 𝔄l] is laid out by its explicit layout [EL] ([enum_mty]): the payload
  of each variant at its offset, its tagger, and the discriminator of [EL] (or of
  [tagged_layout] if [EL] is ill formed);
- [uninitₛ n a] is [n] bytes of padding aligned to [a] ([MTuple [] n a]; to [1] if [a] is
  not a power of two dividing [n], [uninit_align]), the layout of [MaybeUninit<T>] for a [T]
  of size [n] and alignment [a]; more generally, uninitialized memory [uninit_lmₛ lm] has
  the metadata [lm] (of the form [uninit_meta _], [wf_ulm]), e.g. the layout of a slice
  for uninitialized memory of the layout of a slice;
- a cell [pcellₛ lm] (a multi-byte cell, whose value [~~(pcellₛ lm)] is its id, see
  [typing/pcell.v]) has the metadata [lm] (a well-formed cell metadata, [wf_lm]), i.e. the
  MiniRust type of its contents;
- every other syntactic type is zero-sized ([zst_mty]); in particular the products
  [prodₛ] and [Π!] and the sums [Σ!] are logical (they have no bytes; the data types with
  fields are structs and enums).

[syn_val x] is [None] for the values that have no MiniRust representation: integers
out of the range of their [IntType], closures ([exec_funₛ]) and cells
([pcellₛ]); so is a struct or enum with such a component. A pointer has a MiniRust value
if its address is valid ([ptr_valid]: non-null and in the range of [usize], MiniRust's
validity of references); the semantic types of pointers record that the addresses of the
bytes of their referents are valid ([ptr_valid_range], see [own_ty] in [typing/own.v]),
so that the pointers to the fields of a referent are valid too. *)

Fixpoint layout_fields (o : nat) (ms : list mty) : list (nat * mty) :=
  match ms with [] => [] | m :: ms => (o, m) :: layout_fields (o + mty_size m) ms end.
Definition seq_size (ms : list mty) : nat := list_sum (mty_size <$> ms).
Definition seq_tuple (ms : list mty) : mty := MTuple (layout_fields 0 ms) (seq_size ms) 1.

Definition zst_mty : mty := MTuple [] 0 1.


(** ** Layout metadata

The layout facts of a syntactic type are computed by one fixpoint, [syn_meta 𝔄 :
layout_meta] ([lang/minirust.v]; see [design_docs/layout-meta-and-slices.md], §2): a sized
type has a [sized_meta]: its MiniRust type [sm_mty] (which gives its size and its alignment),
its cell region [sm_cells] (see [syn_cells] below) and its possible bytes [sm_pbytes]
([pbytes], [lang/minirust.v]: those of its MiniRust type, except that a cell has any
bytes, since its contents change while it is shared; so no niche of an enum is in a cell).
[LMSlice em] is the metadata of a slice [sliceₛ 𝔄] of elements of metadata [em] (§3: it
has no size, no possible bytes and no MiniRust type of its own, [never_mty]); [LMTail H hms
tm] is that of a struct with an unsized tail ([tstructₛ L 𝔄l] with an unsized last field, §11,
§13: MiniRust's [Type::Tuple] with an [unsized_field]): its effective head layout, the MiniRust
types of its head fields and the metadata of its tail ([gtail_meta]); [LMInvalid k] is that of a slice of unsized elements (or of a struct
with a sized "tail"), which is not a valid pointee. A cell [pcellₛ lm] has the
metadata [lm] (a cell metadata, [cell_meta]).
[syn_mty], [syn_cells] and [syn_pbytes] are its projections. An unsized component of a
struct or an enum counts as a field of type [never_mty] (of size 0), so that the
struct or the variant has no value (no bytes represent it); this keeps the convertibility
below, which a decision on the sizedness of the components would break. The metadata of a
struct or an enum is computed from the projections of the metadata of its components
([struct_meta], [enum_meta]), so that [syn_mty (structₛ L 𝔄l)] is convertible to
[struct_mty L (syn_mty <$> 𝔄l)] (and so for the cells and the possible bytes). *)
Definition cells_shift (o : nat) (r : cell_region) : cell_region :=
  (λ c, ((o + c.1)%nat, c.2)) <$> r.

(** The regions of the fields of a tuple type, at their offsets. *)
Definition tuple_cells (m : mty) (rs : list cell_region) : cell_region :=
  match m with
  | MTuple fs _ _ => concat (zip_with (λ f r, cells_shift f.1 r) fs rs)
  | _ => []
  end.
(** The regions of the payloads of an enum type, at their offsets. *)
Definition variant_cells (m : mty) (rs : list cell_region) : cell_region :=
  match m with
  | MEnum vars _ _ _ => concat (zip_with (λ v r, cells_shift v.1.2 r) vars rs)
  | _ => []
  end.

(** ** Pointer metadata

A pointer to a value of [𝔄] is fat if [𝔄] is a slice ([syn_kind]): its metadata
([syn_pmeta], a function of the value of the pointee) is then the length of the
slice. The runtime value of a fat pointer is the pair of its address and its length
([ptr_value]), a wide pointer of MiniRust ([VWPtr], at a pointer type with metadata). *)

Fixpoint syn_kind (𝔄 : syn_type) : meta_kind :=
  match 𝔄 with
  | sliceₛ _ => MKLen | pcellₛ lm => lm_kind (`lm) | uninit_lmₛ lm => lm_kind (`lm)
  | dynₛ _ => MKVtable
  | gstructₛ _ u 𝔄l => if u then default MKThin (last ((λ 𝔅, syn_kind 𝔅) <$> 𝔄l)) else MKThin
  | _ => MKThin
  end.

(** The metadata of a cell of unsized contents ([pcellₛ lm] with [lm] unsized,
    [typing/pcell.v]) is encoded in its id [g] (a key of the registry of the cells,
    [typing/gcont.v]), its key [pcell_key g]: the length of a slice ([pcell_slice_len]) or the
    metadata of a trait object ([pcell_vtable]). Its fancy value [FVCell g] then determines its
    metadata, as for every type ([syn_fval_pmeta]). A new cell gets a fresh id of the key of
    its contents ([pcell_key_fresh], [cell_key]): a sized cell an id whose length is the number
    of fields of its MiniRust type ([pcell_ty]), so that the id of a cell of an array [[T; n]]
    is that of a cell of a slice of length [n]. *)
Definition pcell_key (g : positive) : nat * (thin_ptr * mty) :=
  match decode (A:=positive * (nat * (thin_ptr * mty))) g with
  | Some (_, k) => k | None => (0%nat, ((1%positive, 0%Z), MBool)) end.
Definition pcell_slice_len (g : positive) : nat := (pcell_key g).1.
Definition pcell_vtable (g : positive) : thin_ptr * mty := (pcell_key g).2.

Lemma pcell_key_fresh (X : gset positive) k : ∃ g, g ∉ X ∧ pcell_key g = k.
Proof.
  set D : gset positive := set_map (λ g, match decode (A:=positive * (nat * (thin_ptr * mty))) g with
    Some (a, _) => a | None => 1%positive end) X.
  exists (encode (fresh D, k)). split; [|by rewrite /pcell_key decode_encode].
  intros Hin. apply (is_fresh D), elem_of_map. eexists. split; [|exact Hin].
  by rewrite decode_encode.
Qed.

(** The metadata of a cell of id [g] whose pointers have the kind [k]. *)
Definition pcell_pmeta (k : meta_kind) (g : positive) : ptr_meta :=
  match k with
  | MKLen => PMLen (pcell_slice_len g)
  | MKVtable => PMVtable (pcell_vtable g).1 (pcell_vtable g).2
  | MKThin => PMThin
  end.

(** The length encoded in the id of a cell of contents of metadata [lm] and [pm]: the
    length of an unsized value, the number of fields of the MiniRust type of a sized one. *)
Definition lm_cell_len (lm : layout_meta) (pm : ptr_meta) : nat :=
  if pm is PMLen n then n else mty_nfields (lm_mty lm).

(** The metadata of a struct with an unsized tail is that of its tail, the last field
    (MiniRust: the [meta_kind] of a tuple is that of its unsized field, §11, §13). *)
Fixpoint syn_pmeta {𝔄} : ~~𝔄 → ptr_meta :=
  match 𝔄 return ~~𝔄 → ptr_meta with
  | sliceₛ _ => λ xs, PMLen (length xs)
  | pcellₛ lm => λ g, pcell_pmeta (lm_kind (`lm)) g
  | uninit_lmₛ lm => ulm_pmeta (lm_kind (`lm))
  | dynₛ _ => λ x, PMVtable x.1.1.1.1 x.1.1.1.2
  | gstructₛ _ u 𝔄l => λ x,
      if u then default PMThin (last (plist_to_list (pmap (λ 𝔅 x0, @syn_pmeta 𝔅 x0) x)))
      else PMThin
  | _ => λ _, PMThin
  end.

(** The trait-object metadata of a value at the positions that are not behind a pointer
    ([design_docs/vtables.md], §11): the metadata of a trait object, of uninitialized memory
    or of a cell of the layout of a trait object, and those of the fields of a struct. The
    ownership of a value owns their vtables ([ty_gho_pers_vtable], [typing/type.v]). *)
Definition pm_vtables (pm : ptr_meta) : list (thin_ptr * mty) := if pm is PMVtable vtable m then [(vtable, m)] else [].

Fixpoint syn_vtables {𝔄} : ~~𝔄 → list (thin_ptr * mty) :=
  match 𝔄 return ~~𝔄 → list (thin_ptr * mty) with
  | pcellₛ lm => λ g, pm_vtables (pcell_pmeta (lm_kind (`lm)) g)
  | uninit_lmₛ lm => λ x, pm_vtables (ulm_pmeta (lm_kind (`lm)) x)
  | dynₛ _ => λ x, [(x.1.1.1.1, x.1.1.1.2)]
  | xprodₛ 𝔄l => λ x, concat (plist_to_list (pmap (λ 𝔅 x0, @syn_vtables 𝔅 x0) x))
  | gstructₛ _ _ 𝔄l => λ x, concat (plist_to_list (pmap (λ 𝔅 x0, @syn_vtables 𝔅 x0) x))
  | _ => λ _, []
  end.

(** The MiniRust type of the pointers of metadata kind [k]: thin, wide with a length, wide
    with a vtable pointer ([design_docs/vtables.md], §4). *)
Definition ptr_mty (k : meta_kind) : mty := MPtr (PTRaw k).

(** The MiniRust value of a pointer (the MiniRust type of the concrete value of a trait object
    is not part of it). *)
Definition ptr_value (l : thin_ptr) (pm : ptr_meta) : Value :=
  match pm with
  | PMThin => VPtr l
  | PMLen n => VWPtr l (VMLen (Z.of_nat n))
  | PMVtable vtable _ => VWPtr l (VMVtable vtable)
  end.

(** The MiniRust value of a pointer: its address is valid, and so is its length or its vtable
    pointer. *)
Definition ptr_val (l : thin_ptr) (pm : ptr_meta) : option Value :=
  if decide (ptr_valid l) then
    match pm with
    | PMThin => Some (VPtr l)
    | PMLen n => if decide (int_in_range usize (Z.of_nat n)) then Some (ptr_value l pm) else None
    | PMVtable vtable _ => if decide (ptr_valid vtable) then Some (ptr_value l pm) else None
    end
  else None.

(** The metadata of a slice: [LMSlice] of the element's metadata, if the element is sized. *)
Definition slice_meta (lm : layout_meta) : layout_meta :=
  match lm with LMSized em => LMSlice em | _ => LMInvalid MKLen end.

(** A type without cells whose possible bytes are those of its MiniRust type. *)
Definition plain_meta (m : mty) : layout_meta := LMSized (SM m [] (mty_pbytes m)).

Definition struct_meta (L : struct_layout) (ms : list mty) (cs : list cell_region)
    (pbs : list pbytes) : layout_meta :=
  let L' := struct_lay L ms in
  LMSized (SM (struct_mty L ms) (tuple_cells (struct_mty L ms) cs)
    (PBTuple (zip L'.(sl_offsets) pbs) L'.(sl_size))).

(** The metadata of a struct with a tail ([tstructₛ L 𝔄l], §11, §13) whose fields have the
    metadata [lms]: the tail is the last field, the others are the head, laid out by the
    head layout [L] (or the [repr(C)] head, [struct_hlay]). An unsized tail (a slice, a
    trait object, a nested struct with an unsized tail, or an invalid type [LMInvalid _],
    which gives a struct without values) gives [LMTail] of the effective head layout, the MiniRust types of the head fields and
    the metadata of the tail. A sized tail gives the sized struct
    whose last field is at the tail offset ([tail_sized_layout]; this is Rust's
    layout of a [?Sized] generic struct at a sized instance, e.g. [S<[T; n]>] for the
    struct [S<[T]>]). Without fields the struct is the empty sized struct. *)
Definition gtail_meta (L : struct_layout) (lms : list layout_meta) : layout_meta :=
  let hms := lm_mty <$> removelast lms in
  match last lms with
  | Some (LMSized sm) =>
      struct_meta (tail_sized_layout (struct_hlay L hms) sm.(sm_mty)) (lm_mty <$> lms)
        (lm_cells <$> lms) (lm_pbytes <$> lms)
  | Some tm => LMTail (struct_hlay L hms) hms tm
  | None => struct_meta L [] [] []
  end.

Definition enum_meta (EL : enum_layout) (ms : list mty) (cs : list cell_region)
    (pbs : list pbytes) : layout_meta :=
  let EL' := enum_lay EL ms pbs in
  LMSized (SM (enum_mty EL ms pbs) (variant_cells (enum_mty EL ms pbs) cs)
    (PBEnum EL'.(el_discr) (zip EL'.(el_vars).*1 pbs) EL'.(el_size))).

(** The metadata of a union whose fields have the MiniRust types [ms] and the cell regions
    [cs]: the cell region is the union of the regions of the fields at their offsets (Rust's
    conservative [!Freeze] for unions, see
    [design_docs/union-cells-and-byte-prophecies.md]), and any bytes (no validity). *)
Definition union_meta (UL : union_layout) (ms : list mty) (cs : list cell_region) : layout_meta :=
  LMSized (SM (union_mty UL ms)
    (concat (zip_with cells_shift (union_lay UL ms).(ul_offsets) cs))
    (PBAny (mty_size (union_mty UL ms)))).

(** MiniRust's [PointeeInfo.inhabited] of a syntactic type: [false] for an enum without
    variants and for a struct (a tuple, an array of positive length) with an uninhabited
    field, [true] otherwise. A type with a value is inhabited ([syn_inhabited_of]). *)
Fixpoint syn_inhabited (𝔄: syn_type) : bool :=
  match 𝔄 with
  | gstructₛ _ _ 𝔄l => forallb syn_inhabited 𝔄l
  | enumₛ _ 𝔄l => existsb syn_inhabited 𝔄l
  | _ => true
  end.

(** MiniRust's [PointeeInfo.freeze] of a syntactic type: [false] for a cell ([pcellₛ]), a
    trait object ([dynₛ]: its concrete value may have cells) and a struct, an enum, a union
    or a slice with such a field or element, [true] otherwise (a pointer or a box is
    [Freeze] whatever its pointee). The values of a [Freeze] type embed no cells
    ([syn_freeze_cells]). *)
Fixpoint syn_freeze (𝔄: syn_type) : bool :=
  match 𝔄 with
  | pcellₛ _ | dynₛ _ => false
  | gstructₛ _ _ 𝔄l | enumₛ _ 𝔄l | unionₛ _ 𝔄l => forallb syn_freeze 𝔄l
  | sliceₛ 𝔄 => syn_freeze 𝔄
  | _ => true
  end.

(** The pointee information of the safe pointers to a type of metadata [lm] (MiniRust's
    [PointeeInfo]): its layout ([lm_pointee_ls]), whether it is inhabited and whether it is
    [Freeze]. *)
Definition syn_pointee (lm: layout_meta) (inh frz: bool) : pointee_info :=
  PointeeInfo (lm_pointee_ls lm) inh frz.

(** The pointer type of [at_thin_ptrₛ 𝔄] (MiniRust's [PtrType]): a function pointer
    ([fn_ptr_ty], [typing/fn_ptr.v]), a raw pointer for a join handle ([typing/spawn.v]), and
    otherwise a shared reference with the pointee information [pi]. *)
Definition at_thin_ptr_pt (𝔄: syn_type) (pi: pointee_info) : ptr_type :=
  match 𝔄 with
  | exec_funₛ _ => PTFnPtr
  | join_handleₛ _ => PTRaw MKThin
  | _ => PTRef Immutable pi
  end.

Fixpoint syn_meta (𝔄: syn_type) : layout_meta :=
  match 𝔄 with
  | intₛ it => plain_meta (MInt it)
  | boolₛ => plain_meta MBool
  | thin_ptrₛ | exec_funₛ _ => plain_meta (ptr_mty MKThin)
  | at_thin_ptrₛ 𝔄 =>
      plain_meta (MPtr (at_thin_ptr_pt 𝔄 (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄))))
  | uniq_borₛ 𝔄 | uniq_dropₛ 𝔄 =>
      plain_meta (MPtr (PTRef Mutable (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄))))
  | boxₛ 𝔄 => plain_meta (MPtr (PTBox (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄))))
  | rptrₛ k => plain_meta (ptr_mty k)
  | vtable_ptrₛ => plain_meta (MPtr PTVTablePtr)
  | gstructₛ L u 𝔄l => if u then gtail_meta L ((λ 𝔄, syn_meta 𝔄) <$> 𝔄l) else
      struct_meta L ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l)
      ((λ 𝔄, lm_cells (syn_meta 𝔄)) <$> 𝔄l) ((λ 𝔄, lm_pbytes (syn_meta 𝔄)) <$> 𝔄l)
  | enumₛ EL 𝔄l => enum_meta EL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l)
      ((λ 𝔄, lm_cells (syn_meta 𝔄)) <$> 𝔄l) ((λ 𝔄, lm_pbytes (syn_meta 𝔄)) <$> 𝔄l)
  | uninit_lmₛ lm => `lm
  | pcellₛ lm => `lm
  | sliceₛ 𝔄 => slice_meta (syn_meta 𝔄)
  | dynₛ _ => LMDyn false
  | unionₛ UL 𝔄l => union_meta UL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l)
      ((λ 𝔄, lm_cells (syn_meta 𝔄)) <$> 𝔄l)
  | _ => plain_meta zst_mty
  end.

Definition syn_mty (𝔄: syn_type) : mty := lm_mty (syn_meta 𝔄).

(** The pointer type of a syntactic type [𝔄] of pointers (e.g. [at_thin_ptrₛ 𝔅], [uniq_borₛ 𝔅],
    [boxₛ 𝔅]): the argument of [ConstructWideOp] that builds their wide pointers. *)
Definition syn_ptr_type (𝔄: syn_type) : ptr_type :=
  match syn_mty 𝔄 with MPtr pt => pt | _ => PTRaw MKThin end.
Arguments syn_mty !_ /.
(** The possible bytes (refining the MiniRust type, [syn_pbytes_le_mty]); they describe the fancy
    bytes of the values, with the cells erased ([syn_pbytes_sound] in
    [typing/bytes_layout.v]). *)
Definition syn_pbytes (𝔄: syn_type) : pbytes := lm_pbytes (syn_meta 𝔄).
Arguments syn_pbytes !_ /.

(** The plain byte of a fancy byte. *)
Definition fb_plain (fb : fbyte) : option AbstractByte :=
  match fb with inl _ => None | inr b => Some b end.

(** The value of a union with the chunks [cs] whose entry [i] has the value [ovs !! i]
    ([None] for a [None] entry, [Some (syn_val y)] for a [Some y] entry): [VUnion cs] if the
    chunks have the shape of the layout and each [Some] entry is valid, i.e. is the value
    that the bytes of the union value ([Uninit] outside the chunks) decode to at its field
    ([design_docs/unions.md], §3.2). *)
Definition ufield_okb (bs : list AbstractByte) (o : nat) (m : mty) (oov : option (option Value)) : bool :=
  match oov with
  | Some (Some v) => bool_decide (decode_value m (list_slice o (mty_size m) bs) = Some v)
  | Some None => false
  | None => true
  end.
Definition union_val (UL : union_layout) (ms : list mty) (cs : list (list AbstractByte))
    (ovs : list (option (option Value))) : option Value :=
  let L := union_lay UL ms in
  let bs := encode_value (union_mty UL ms) (VUnion cs) in
  if bool_decide (Forall2 (λ c ch, length c = ch.2) cs L.(ul_chunks)) &&
     forallb (λ e, ufield_okb bs e.1.1 e.1.2 e.2) (zip (zip L.(ul_offsets) ms) ovs)
  then Some (VUnion cs) else None.

(** The fancy value of a union ([design_docs/union-cells-and-byte-prophecies.md], §3.4): the
    entries [ovs] are given by their fancy values and their MiniRust values ([None] for a
    [None] entry). Its _cell entries_ ([ucell_entries]) are the [Some] entries whose fancy
    values embed cells, with their field indices; the others are checked as by [union_val],
    on the erased chunks ([uentry_okb]). The labels of the chunks lie in the fields of the
    cell entries ([ulabels_okb]), which are pairwise disjoint and apart from the fields of the
    cell-free [Some] entries. *)
Fixpoint ucell_go (j : nat) (ovs : list (option (option FValue)))
    : option (list (nat * FValue)) :=
  match ovs with
  | [] => Some []
  | None :: ovs => ucell_go (S j) ovs
  | Some None :: ovs => None
  | Some (Some fv) :: ovs =>
      if decide (fv_cells fv = []) then ucell_go (S j) ovs else cons (j, fv) <$> ucell_go (S j) ovs
  end.
Definition ucell_entries (ovs : list (option (option FValue)))
    : option (list (nat * FValue)) := ucell_go 0 ovs.

(** The field [f] lies apart from the fields [ufs]. *)
Definition fields_apart (f : nat * mty) (ufs : list (nat * mty)) : Prop :=
  Forall (λ f', f.1 + mty_size f.2 ≤ f'.1 ∨ f'.1 + mty_size f'.2 ≤ f.1)%nat ufs.

Definition uentry_okb (ebs : list AbstractByte) (ufs : list (nat * mty)) (f : nat * mty)
    (oe : option (option FValue)) : bool :=
  match oe with
  | None => true
  | Some (Some fv) =>
      bool_decide (fv_cells fv ≠ []) ||
      (ufield_okb ebs f.1 f.2 (Some (fv_unlift fv)) && bool_decide (fields_apart f ufs))
  | Some None => false
  end.

Definition ulabels_okb (chs : list (nat * nat)) (cs : list (list fbyte)) (ufs : list (nat * mty)) : bool :=
  forallb (λ p, forallb id (imap (λ k (fb : fbyte),
    match fb with inl _ => bool_decide (in_field ufs (p.1.1 + k)) | inr _ => true end) p.2))
    (zip chs cs).

Definition union_fok (UL : union_layout) (ms : list mty) (cs : list (list fbyte))
    (ovs : list (option (option FValue))) (ces : list (nat * FValue)) : bool :=
  let L := union_lay UL ms in
  let ebs := encode_value (union_mty UL ms) (VUnion (map (map fb_erase) cs)) in
  let ufs := omap (λ e, zip L.(ul_offsets) ms !! e.1) ces in
  bool_decide (Forall2 (λ c ch, length c = ch.2) cs L.(ul_chunks)) &&
  forallb (λ e, uentry_okb ebs ufs e.1 e.2) (zip (zip L.(ul_offsets) ms) ovs) &&
  ulabels_okb L.(ul_chunks) cs ufs && bool_decide (fields_disjoint ufs).

Definition union_fval (UL : union_layout) (ms : list mty) (cs : list (list fbyte))
    (ovs : list (option (option FValue))) : option FValue :=
  ces ← ucell_entries ovs;
  if union_fok UL ms cs ovs ces then Some (FVUnion cs ces) else None.

Fixpoint syn_val {𝔄} : ~~𝔄 → option Value :=
  match 𝔄 return ~~𝔄 → option Value with
  | intₛ it => λ z, if decide (int_in_range it z) then Some (VInt z) else None
  | boolₛ => λ b, Some (VBool b)
  | thin_ptrₛ => λ l, if decide (ptr_valid l) then Some (VPtr l) else None
  | at_thin_ptrₛ _ | uniq_dropₛ _ => λ x, ptr_val x.1 (syn_pmeta x.2)
  | vtable_ptrₛ => λ x, ptr_val x.1 PMThin
  | boxₛ _ => λ x, ptr_val x.1.1 (syn_pmeta x.2)
  | uniq_borₛ _ => λ x, match x with (l, x0, _, _, _, _) => ptr_val l (syn_pmeta x0) end
  | exec_funₛ _ => λ _, None
  | pcellₛ _ => λ _, None
  | sliceₛ _ | dynₛ _ => λ _, None
  | uninit_lmₛ lm => λ _, if lm_sized (`lm) then Some (VTuple []) else None
  | rptrₛ k => λ x, if decide (pm_kind x.2 = k) then ptr_val x.1 x.2 else None
  | gstructₛ _ _ 𝔄l => λ x, VTuple <$> mapM id (plist_to_list (pmap (λ _ x0, syn_val x0) x))
  | enumₛ _ 𝔄l => λ x,
      match to_xsum (psum_map1 (λ _ x0, syn_val x0) x) return option Value with
        xinj i ov => VVariant (Z.of_nat (fin_to_nat i)) <$> ov
      end
  | unionₛ UL 𝔄l => λ x,
      cs ← mapM (mapM fb_plain) x.1;
      union_val UL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) cs
        (plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_val y) | None => None end) x.2))
  | _ => λ _, Some (VTuple [])
  end.

(** [syn_fval x] is the fancy value of [x] (see [lang/fvalue.v]): its MiniRust value,
    where a cell is its group. So [syn_fval (x: ~~(pcellₛ lm)) = Some (FVCell x)]; it is
    structural on products and sums (as [syn_val]), except that a struct is the tuple of the
    untagged ([fv_top]) fancy values of its fields, tagged with the metadata of the struct
    ([fv_tag]): a struct with a trait-object tail is tagged as the trait object, and
    [fv_tag] and [fv_top] are the identity on every other struct; a slice, which has no MiniRust value,
    has the tuple of the fancy values of its elements (the representation of its bytes,
    which are those of an array); on every other type it is
    [fv_lift <$> syn_val x]. It agrees with [syn_val] on the types without cells
    ([syn_fval_nocell]). *)
Fixpoint syn_fval {𝔄} : ~~𝔄 → option FValue :=
  match 𝔄 return ~~𝔄 → option FValue with
  | pcellₛ _ => λ g, Some (FVCell g)
  | uninit_lmₛ lm => λ x, Some (ulm_fval (`lm) (ulm_pmeta _ x))
  | dynₛ _ => λ x, Some (FVDyn x.1.1.1.1 x.1.1.1.2 x.1.1.2)
  | sliceₛ 𝔄₀ => λ xs, FVTuple <$> mapM (@syn_fval 𝔄₀) xs
  | gstructₛ L u 𝔄l => λ x,
      (λ fvs, fv_tag (@syn_pmeta (gstructₛ L u 𝔄l) x) (FVTuple (fv_top <$> fvs))) <$>
        mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) x))
  | enumₛ _ 𝔄l => λ x,
      match to_xsum (psum_map1 (λ _ x0, syn_fval x0) x) return option FValue with
        xinj i ofv => FVVariant (Z.of_nat (fin_to_nat i)) <$> ofv
      end
  | unionₛ UL 𝔄l => λ x,
      union_fval UL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) x.1
        (plist_to_list (pmap (λ _ o, match o with
           Some y => Some (syn_fval y) | None => None end) x.2))
  | 𝔄 => λ x, fv_lift <$> @syn_val 𝔄 x
  end.

Lemma pm_kind_pcell_pmeta k g : pm_kind (pcell_pmeta k g) = k.
Proof. by destruct k. Qed.

Lemma pm_kind_ulm_pmeta k x : pm_kind (ulm_pmeta k x) = k.
Proof. by destruct k. Qed.

(** The kind of the pointers to [𝔄] is that of the metadata of every value. *)
Lemma syn_kind_pmeta {𝔄} (x: ~~𝔄) : pm_kind (syn_pmeta x) = syn_kind 𝔄.
Proof.
  move: 𝔄 x. fix FIX 1. intros 𝔄; destruct 𝔄; intros x; try (clear FIX; done).
  - clear FIX. apply pm_kind_pcell_pmeta.
  - clear FIX. apply pm_kind_ulm_pmeta.
  - destruct b; [|clear FIX; done]. simpl.
    assert (pm_kind <$> plist_to_list (pmap (λ 𝔅 x0, @syn_pmeta 𝔅 x0) x) = (λ 𝔅, syn_kind 𝔅) <$> l)
      as <-.
    { induction l as [|𝔅 l IH]; [done|]. destruct x as [y x]. simpl. f_equal; [apply FIX|apply IH]. }
    rewrite fmap_last. by destruct (last _).
Qed.

Lemma fv_top_tag_tuple pm fvs : fv_top (fv_tag pm (FVTuple fvs)) = FVTuple fvs.
Proof. by destruct pm. Qed.
Lemma fv_tag_nvt pm fv : pm_kind pm ≠ MKVtable → fv_tag pm fv = fv.
Proof. by destruct pm. Qed.
Lemma fv_cells_tag pm fv : fv_cells (fv_tag pm fv) = fv_cells fv.
Proof. by destruct pm. Qed.
Lemma fv_cells_top fv : fv_cells (fv_top fv) = fv_cells fv.
Proof. by destruct fv. Qed.
Lemma fv_top_map_lift vs : fv_top <$> map fv_lift vs = map fv_lift vs.
Proof. induction vs as [|v vs IH]; [done|]. simpl. f_equal; [apply fv_top_lift|exact IH]. Qed.

Lemma Forall2_last_default {A B} (R : A → B → Prop) l l' a b :
  R a b → Forall2 R l l' → R (default a (last l)) (default b (last l')).
Proof.
  intros Hab. induction 1 as [|x y l l' Hxy Hl IH]; [done|].
  destruct Hl; [done|]. exact IH.
Qed.

(** The fancy value of a value has no tag ([fv_top]), unless the value has the metadata of a
    trait object. *)
Lemma syn_fval_top_or {𝔄} (x: ~~𝔄) fv :
  syn_fval x = Some fv → fv_top fv = fv ∨ pm_kind (syn_pmeta x) = MKVtable.
Proof.
  intros Hx. destruct (decide (pm_kind (syn_pmeta x) = MKVtable)) as [|Hk]; [by right|left].
  destruct 𝔄; cbn [syn_fval] in Hx;
    try (apply fmap_Some in Hx as (? & _ & ->); cbv beta;
      first [apply fv_top_lift|done|by rewrite fv_tag_nvt]).
  - by injection Hx as <-.
  - injection Hx as <-. rewrite /ulm_fval fv_tag_nvt //. apply fv_top_lift.
  - destruct (to_xsum _) as [? [?|]]; simpl in Hx; [by injection Hx as <-|done].
  - rewrite /union_fval in Hx. destruct (ucell_entries _); simpl in Hx; [|done].
    destruct (union_fok _ _ _ _ _); [by injection Hx as <-|done].
  - by exfalso.
Qed.

(** The fancy value of a value is not tagged ([fv_top]), except for a trait object. *)
Lemma syn_fval_top {𝔄} (x: ~~𝔄) fv : syn_kind 𝔄 ≠ MKVtable → syn_fval x = Some fv → fv_top fv = fv.
Proof.
  intros Hk Hx. destruct (syn_fval_top_or x fv Hx) as [|Hm]; [done|].
  by rewrite syn_kind_pmeta in Hm.
Qed.

(** Values whose untagged fancy values are the same have the same metadata, or both have
    the metadata of a trait object. *)
Lemma syn_fval_pmeta_top {𝔄} (x x': ~~𝔄) fv fv' :
  syn_fval x = Some fv → syn_fval x' = Some fv' → fv_top fv = fv_top fv' →
  syn_pmeta x = syn_pmeta x' ∨ (pm_kind (syn_pmeta x) = MKVtable ∧ pm_kind (syn_pmeta x') = MKVtable).
Proof.
  move: 𝔄 x x' fv fv'. fix FIX 1. intros 𝔄; destruct 𝔄; intros x x' fv fv';
    try (clear FIX; intros; by left).
  - clear FIX. simpl. intros [= <-] [= <-] [= ->]. by left.
  - clear FIX. cbn [syn_fval]. intros [= <-] [= <-]. rename select wf_ulm into lm.
    destruct (decide (lm_kind (`lm) = MKVtable)) as [Hk|Hk].
    { intros _. right. by rewrite /= !pm_kind_ulm_pmeta. }
    rewrite !ulm_fval_top // => Heq. left. cbn [syn_pmeta]. f_equal.
    exact (ulm_pmeta_inj _ _ _ _ eq_refl Heq).
  - destruct b; [|clear FIX; intros; by left].
    cbn [syn_fval]. intros (fvs & H1 & ->)%fmap_Some (fvs' & H2 & ->)%fmap_Some.
    cbv beta. rewrite !fv_top_tag_tuple. intros [= Heq]. cbn [syn_pmeta].
    apply (Forall2_last_default
      (λ pm pm', pm = pm' ∨ (pm_kind pm = MKVtable ∧ pm_kind pm' = MKVtable))); [by left|].
    apply mapM_Some in H1, H2.
    revert x x' fvs fvs' H1 H2 Heq. induction l as [|𝔅 l IH]; intros x x' fvs fvs' H1 H2 Heq;
      [constructor|].
    destruct x as [y x], x' as [y' x']. simpl in *.
    apply Forall2_cons_inv_l in H1 as (fv0 & fvs0 & Hy & H1 & ->).
    apply Forall2_cons_inv_l in H2 as (fv0' & fvs0' & Hy' & H2 & ->).
    injection Heq as Heq0 Heq.
    constructor; [exact (FIX _ y y' fv0 fv0' Hy Hy' Heq0)|exact (IH x x' fvs0 fvs0' H1 H2 Heq)].
  - clear FIX. simpl. intros (fvs & H1 & ->)%fmap_Some (fvs' & H2 & ->)%fmap_Some [= Heq].
    left. apply mapM_Some in H1, H2. f_equal.
    by rewrite (Forall2_length _ _ _ H1) (Forall2_length _ _ _ H2) Heq.
  - clear FIX. intros. by right.
Qed.

(** Values with the same fancy value have the same metadata (a slice: the same length). *)
Lemma syn_fval_pmeta {𝔄} (x x': ~~𝔄) fv :
  syn_fval x = Some fv → syn_fval x' = Some fv → syn_pmeta x = syn_pmeta x'.
Proof.
  intros Hx Hx'. destruct (syn_fval_pmeta_top x x' fv fv Hx Hx' eq_refl) as [|[Hk Hk']]; [done|].
  revert Hx Hx' Hk Hk'. destruct 𝔄; intros Hx Hx' Hk Hk'; try done.
  - simpl in Hx, Hx'. by simplify_eq.
  - cbn [syn_fval] in Hx, Hx'. injection Hx as <-. injection Hx' as Heq. symmetry in Heq.
    cbn [syn_pmeta]. by rewrite (ulm_pmeta_inj _ _ _ _ eq_refl Heq).
  - cbn [syn_fval] in Hx, Hx'. apply fmap_Some in Hx as (fvs & _ & ->), Hx' as (fvs' & _ & Heq).
    revert Heq. cbv beta. destruct (syn_pmeta x), (syn_pmeta x'); simpl; try done.
    by intros [= -> -> _].
  - destruct x as [[[vtable m] f] xm], x' as [[[vtable' m'] f'] xm']. simpl in Hx, Hx' |- *.
    simplify_eq. by f_equal.
Qed.

(** The syntactic types whose values embed no cells ([pcellₛ]): those with no
    [pcellₛ] in a product or sum component. A slice ([sliceₛ]) counts as a cell here: its
    fancy value is not that of a MiniRust value ([syn_fval_nocell]). (A cell under another type constructor, e.g.
    [ghostₛ (pcellₛ lm)], is not part of the MiniRust value.) *)
Fixpoint syn_nocell (𝔄: syn_type) : bool :=
  match 𝔄 with
  | pcellₛ _ | sliceₛ _ | dynₛ _ => false
  | uninit_lmₛ lm => lm_sized (`lm)
  | enumₛ _ 𝔄l | gstructₛ _ _ 𝔄l | unionₛ _ 𝔄l => forallb syn_nocell 𝔄l
  | _ => true
  end.

(** The size in bytes and the alignment of a syntactic type. *)
Definition syn_bsize (𝔄: syn_type) : nat := mty_size (syn_mty 𝔄).
Definition syn_align (𝔄: syn_type) : nat := mty_align (syn_mty 𝔄).

(** The layout of a syntactic type: its size and its alignment. The layout of a struct or
    an enum depends only on the layouts of its fields ([struct_lay_layouts]). *)
Definition syn_layout (𝔄: syn_type) : nat * nat := (syn_bsize 𝔄, syn_align 𝔄).

(** ** The effective layout of a union

    The offsets of the fields and the chunks of the effective layout of [unionₛ UL 𝔄l]
    ([union_lay] applies the layout [UL] to the MiniRust types of the fields, and falls back
    to a canonical layout if [UL] does not fit them). *)
Definition union_offsets (UL: union_layout) (𝔄l: list syn_type) : list nat :=
  (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets).
Definition union_chs (UL: union_layout) (𝔄l: list syn_type) : list (nat * nat) :=
  (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks).

(** The chunks of a union are part of its prophetic value ([design_docs/unions.md],
    §5.5); [fchunks] is in [lang/fvalue.v]. *)
Definition union_fchunks (UL: union_layout) (𝔄l: list syn_type) (fbs: list fbyte)
    : list (list fbyte) := fchunks (union_chs UL 𝔄l) fbs.

Lemma length_union_fchunks UL 𝔄l fbs : length (union_fchunks UL 𝔄l fbs) = length (union_chs UL 𝔄l).
Proof. apply length_fmap. Qed.

Lemma gtail_meta_pbytes_size L lms :
  pb_size (lm_pbytes (gtail_meta L lms)) = mty_size (lm_mty (gtail_meta L lms)).
Proof. rewrite /gtail_meta. destruct (last lms) as [[]|]; simpl; try done; by case_match. Qed.

Lemma syn_pbytes_size 𝔄 : pb_size (syn_pbytes 𝔄) = syn_bsize 𝔄.
Proof.
  destruct 𝔄; try done; rewrite /syn_bsize /syn_pbytes /syn_mty /=; try (by rewrite pb_size_mty);
    try (by apply pb_size_pt); try (by case_match);
    first [by destruct b; [apply gtail_meta_pbytes_size|]|by destruct (syn_meta 𝔄)
      |by rewrite -wf_lm_cell lm_pbytes_size_cell|by rewrite -wf_ulm_uninit lm_pbytes_size_uninit].
Qed.

(** The sized syntactic types: those with a [sized_meta] (all but the slices). An unsized
    type has no MiniRust type ([never_mty]), so no bytes represent its values (the pointers
    to it are uninhabited). *)
Definition syn_sized (𝔄: syn_type) : bool := lm_sized (syn_meta 𝔄).

Lemma syn_mty_unsized 𝔄 : ¬ syn_sized 𝔄 → ∃ a, syn_mty 𝔄 = never_mty a.
Proof. rewrite /syn_sized /syn_mty. destruct (syn_meta 𝔄); intros Hs; [done|by eexists..]. Qed.

(** The facts about the metadata of a struct with a tail ([gtail_meta]): it is sized iff
    its tail is, and its kind is that of its tail. *)
Lemma gtail_meta_sized L lms : lm_sized (gtail_meta L lms) = default true (lm_sized <$> last lms).
Proof. rewrite /gtail_meta. destruct (last lms) as [[]|]; simpl; try done; by case_match. Qed.

Lemma lm_hasdyn_kind lm : lm_hasdyn lm = true → lm_kind lm = MKVtable.
Proof. induction lm; simpl; done. Qed.

Lemma gtail_meta_kind L lms : lm_kind (gtail_meta L lms) = default MKThin (lm_kind <$> last lms).
Proof.
  rewrite /gtail_meta. by destruct (last lms) as [[|?|H hms tm| |]|].
Qed.

(** The metadata of a struct with the tail [𝔗]: that of the sized struct with [𝔗] at the
    tail offset if [𝔗] is sized, else [LMTail] of the head and the tail. *)
Lemma syn_meta_tstruct L 𝔄l 𝔗 :
  syn_meta (tstructₛ L (𝔄l ++ [𝔗])) =
    if syn_sized 𝔗 then
      syn_meta (structₛ (tail_sized_layout (struct_hlay L (syn_mty <$> 𝔄l)) (syn_mty 𝔗)) (𝔄l ++ [𝔗]))
    else LMTail (struct_hlay L (syn_mty <$> 𝔄l)) (syn_mty <$> 𝔄l) (syn_meta 𝔗).
Proof.
  rewrite /= /gtail_meta fmap_app /= last_snoc removelast_last.
  rewrite /syn_sized /syn_mty. destruct (syn_meta 𝔗) as [sm| | | |] eqn:E; simpl; try done.
  - rewrite !fmap_app -!list_fmap_compose /= E. done.
  - rewrite -!list_fmap_compose. done.
  - rewrite -!list_fmap_compose. done.
  - rewrite -!list_fmap_compose. done.
  - rewrite -!list_fmap_compose. done.
Qed.

(** The only unsized types are the slices, the unsized cells, the structs with a
    tail (whose tail is then unsized), unsized uninitialized memory and the trait objects. *)
Lemma syn_unsized 𝔄 : ¬ syn_sized 𝔄 →
  (∃ 𝔅, 𝔄 = sliceₛ 𝔅) ∨ (∃ lm, 𝔄 = pcellₛ lm) ∨ (∃ L 𝔄l, 𝔄 = tstructₛ L 𝔄l) ∨
  (∃ lm, 𝔄 = uninit_lmₛ lm) ∨ (∃ 𝔅, 𝔄 = dynₛ 𝔅).
Proof.
  destruct 𝔄; try done; intros Hs; try (left; by eexists); try (right; left; by eexists);
    try (right; right; right; left; by eexists); try (right; right; right; right; by eexists).
  destruct b; [right; right; left; by do 2 eexists|done].
Qed.

Lemma syn_sized_slice 𝔄 : ¬ syn_sized (sliceₛ 𝔄).
Proof. rewrite /syn_sized /=. intros H. by destruct (syn_meta 𝔄). Qed.

(** A struct with a tail is sized iff its tail is. *)
Lemma syn_sized_tstruct L 𝔄l 𝔗 : syn_sized (tstructₛ L (𝔄l ++ [𝔗])) = syn_sized 𝔗.
Proof.
  rewrite /syn_sized /= /gtail_meta fmap_app /= last_snoc.
  destruct (syn_meta 𝔗); simpl; try done; by case_match.
Qed.

Lemma syn_sized_pcell lm : syn_sized (pcellₛ lm) = lm_sized (`lm).
Proof. done. Qed.

(** An unsized type has no MiniRust value, and its fancy value is not a cell, except for an
    unsized cell ([pcellₛ]). *)
Lemma syn_val_unsized {𝔄} (x: ~~𝔄) : ¬ syn_sized 𝔄 → syn_val x = None.
Proof.
  move: 𝔄 x. fix FIX 1. intros 𝔄 x Hs. destruct 𝔄; try (clear FIX; done);
    try (clear FIX; rewrite /syn_sized /= in Hs; simpl; by destruct (lm_sized _)).
  destruct b; [|clear FIX; done]. rewrite /syn_sized /= gtail_meta_sized in Hs. simpl.
  enough (mapM id (plist_to_list (pmap (λ _ x0, syn_val x0) x)) = None) as -> by done.
  revert x Hs. induction l as [|𝔅 l IH]; intros x Hs; [done|]. destruct x as [y x].
  destruct l as [|𝔅' l'].
  - simpl. rewrite (FIX 𝔅 y Hs). done.
  - simpl. rewrite (IH x Hs). by destruct (syn_val y).
Qed.

Lemma syn_fval_unsized {𝔄} (x: ~~𝔄) g :
  ¬ syn_sized 𝔄 → syn_fval x = Some (FVCell g) → ∃ lm, 𝔄 = pcellₛ lm.
Proof.
  intros Hs. destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(?&?&->)|[[m ->]|[𝔅 ->]]]]]; simpl.
  - intros (? & _ & ?)%fmap_Some_1. done.
  - by eexists.
  - intros (? & _ & Heq)%fmap_Some_1. revert Heq. rewrite /fv_tag. by repeat case_match.
  - rewrite /ulm_fval. by destruct (ulm_pmeta _ _), (ulm_val _ _).
  - done.
Qed.

Lemma syn_nocell_unsized 𝔄 : ¬ syn_sized 𝔄 → syn_nocell 𝔄 = false.
Proof.
  move: 𝔄. fix FIX 1. intros 𝔄 Hs. destruct 𝔄; try (clear FIX; done);
    try (clear FIX; rewrite /syn_sized /= in Hs; simpl; by destruct (lm_sized _)).
  destruct b; [|clear FIX; done]. rewrite /syn_sized /= gtail_meta_sized in Hs. simpl.
  induction l as [|𝔅 l IH]; [done|]. destruct l as [|𝔅' l'].
  - simpl. rewrite (FIX 𝔅 Hs). done.
  - change (syn_nocell 𝔅 && forallb syn_nocell (𝔅' :: l') = false). rewrite (IH Hs).
    by destruct (syn_nocell 𝔅).
Qed.

Lemma syn_mty_slice 𝔄 : ∃ a, syn_mty (sliceₛ 𝔄) = never_mty a.
Proof. apply syn_mty_unsized, syn_sized_slice. Qed.

(** The kind of the pointers to [𝔄] is that of its metadata. *)
Lemma syn_kind_meta 𝔄 : syn_kind 𝔄 = lm_kind (syn_meta 𝔄).
Proof.
  move: 𝔄. fix FIX 1. intros 𝔄; destruct 𝔄; try (clear FIX; done).
  - destruct b; [|clear FIX; done]. simpl. rewrite gtail_meta_kind -fmap_last -list_fmap_compose.
    do 2 f_equal. induction l as [|𝔅 l IH]; [done|]. simpl. f_equal; [apply FIX|apply IH].
  - clear FIX. simpl. by destruct (syn_meta 𝔄).
Qed.

(** A type whose pointers are not of the kind of a trait object has no trait-object tail. *)
Lemma syn_kind_nodyn 𝔄 : syn_kind 𝔄 ≠ MKVtable → lm_hasdyn (syn_meta 𝔄) = false.
Proof.
  intros Hk. destruct (lm_hasdyn (syn_meta 𝔄)) eqn:E; [|done]. exfalso. apply Hk.
  rewrite syn_kind_meta. by apply lm_hasdyn_kind.
Qed.

Lemma syn_sized_nodyn 𝔄 : syn_sized 𝔄 → lm_hasdyn (syn_meta 𝔄) = false.
Proof. rewrite /syn_sized. by destruct (syn_meta 𝔄). Qed.

(** A metadata of the kind of a trait object without a trait object is not valid (an invalid
    tail). *)
Lemma lm_kind_vtable_invalid lm : lm_kind lm = MKVtable → lm_hasdyn lm = false → ¬ lm_valid lm.
Proof. induction lm as [| |H hms tm IH|k|]; simpl; try done. by intros -> _ []. Qed.

(** The fancy value of a value of a valid type other than a trait object has no tag. *)
Lemma syn_fval_top_valid {𝔄} (x: ~~𝔄) fv :
  lm_hasdyn (syn_meta 𝔄) = false → lm_valid (syn_meta 𝔄) → syn_fval x = Some fv → fv_top fv = fv.
Proof.
  intros Hd Hv. apply syn_fval_top. rewrite syn_kind_meta. intros Hk.
  exact (lm_kind_vtable_invalid _ Hk Hd Hv).
Qed.

Lemma lm_kind_sized lm : lm_sized lm → lm_kind lm = MKThin.
Proof. by destruct lm. Qed.

(** The pointers to a sized type are thin. *)
(** The safe pointers have the metadata kind of their pointee. *)
Lemma pt_kind_pointee 𝔄 m b c : pt_kind (PTRef m (syn_pointee (syn_meta 𝔄) b c)) = syn_kind 𝔄.
Proof. by rewrite /= ls_kind_pointee -syn_kind_meta. Qed.
Lemma pt_kind_box_pointee 𝔄 b c : pt_kind (PTBox (syn_pointee (syn_meta 𝔄) b c)) = syn_kind 𝔄.
Proof. by rewrite /= ls_kind_pointee -syn_kind_meta. Qed.
Lemma pt_kind_at_thin_ptr 𝔄 b c : pt_kind (at_thin_ptr_pt 𝔄 (syn_pointee (syn_meta 𝔄) b c)) = syn_kind 𝔄.
Proof. destruct 𝔄; try done; apply pt_kind_pointee. Qed.

(** The decoding of a pointer depends only on the metadata kind of its type. *)
Lemma decode_value_ptr pt bs : decode_value (MPtr pt) bs = decode_value (ptr_mty (pt_kind pt)) bs.
Proof. done. Qed.
Lemma syn_decode_at_thin_ptr 𝔄 bs :
  decode_value (syn_mty (at_thin_ptrₛ 𝔄)) bs = decode_value (ptr_mty (syn_kind 𝔄)) bs.
Proof.
  change (syn_mty (at_thin_ptrₛ 𝔄))
    with (MPtr (at_thin_ptr_pt 𝔄 (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
  by rewrite decode_value_ptr pt_kind_at_thin_ptr.
Qed.
Lemma syn_decode_uniq_drop 𝔄 bs :
  decode_value (syn_mty (uniq_dropₛ 𝔄)) bs = decode_value (ptr_mty (syn_kind 𝔄)) bs.
Proof.
  change (syn_mty (uniq_dropₛ 𝔄))
    with (MPtr (PTRef Mutable (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
  by rewrite decode_value_ptr pt_kind_pointee.
Qed.
Lemma syn_decode_uniq_bor 𝔄 bs :
  decode_value (syn_mty (uniq_borₛ 𝔄)) bs = decode_value (ptr_mty (syn_kind 𝔄)) bs.
Proof.
  change (syn_mty (uniq_borₛ 𝔄))
    with (MPtr (PTRef Mutable (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
  by rewrite decode_value_ptr pt_kind_pointee.
Qed.
Lemma syn_decode_box 𝔄 bs :
  decode_value (syn_mty (boxₛ 𝔄)) bs = decode_value (ptr_mty (syn_kind 𝔄)) bs.
Proof.
  change (syn_mty (boxₛ 𝔄))
    with (MPtr (PTBox (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
  by rewrite decode_value_ptr pt_kind_box_pointee.
Qed.

(** A type with a value is inhabited. *)
Lemma syn_inhabited_of 𝔄 (x: ~~𝔄) : syn_inhabited 𝔄 = true.
Proof.
  move: 𝔄 x. fix FIX 1. intros 𝔄 x. destruct 𝔄; try (clear FIX; done).
  - simpl. revert x. induction l as [|𝔅 l IH]; intros x; [done|]. destruct x as [y x].
    simpl. rewrite (FIX 𝔅 y) /=. by apply IH.
  - simpl. revert x. induction l as [|𝔅 l IH]; intros x; [done|]. destruct x as [y|x].
    + simpl. by rewrite (FIX 𝔅 y).
    + simpl. rewrite (IH x). apply orb_true_r.
Qed.

Lemma syn_kind_sized 𝔄 : syn_sized 𝔄 → syn_kind 𝔄 = MKThin.
Proof. rewrite syn_kind_meta. apply lm_kind_sized. Qed.

(** A value with a MiniRust value has no trait-object metadata. *)
Lemma syn_val_kind {𝔄} (x: ~~𝔄) v : syn_val x = Some v → pm_kind (syn_pmeta x) ≠ MKVtable.
Proof.
  intros Hv. rewrite syn_kind_pmeta. intros Hk. rewrite syn_val_unsized in Hv; [done|].
  intros Hs. by rewrite syn_kind_sized in Hk.
Qed.

Lemma syn_pmeta_sized {𝔄} (x: ~~𝔄) : syn_sized 𝔄 → syn_pmeta x = PMThin.
Proof.
  intros Hs. have Hk := syn_kind_pmeta x. rewrite syn_kind_sized // in Hk.
  by destruct (syn_pmeta x).
Qed.

(** The metadata of a prophetic value, as [syn_pmeta] of a value ([sem_pmeta_vπ]): the length
    of a slice, that of the tail of a struct with a tail, the metadata of a cell of unsized
    contents; [PMThin] otherwise. *)
Fixpoint sem_pmeta {𝔄} : 𝔄 → ptr_meta :=
  match 𝔄 return 𝔄 → ptr_meta with
  | sliceₛ _ => λ xs, PMLen (length xs)
  | pcellₛ lm => λ g, pcell_pmeta (lm_kind (`lm)) g
  | uninit_lmₛ lm => ulm_pmeta (lm_kind (`lm))
  | dynₛ _ => λ x, PMVtable x.1.1 x.1.2
  | gstructₛ _ u 𝔄l => λ x,
      if u then default PMThin (last (plist_to_list (pmap (λ 𝔅 x0, @sem_pmeta 𝔅 x0) x)))
      else PMThin
  | _ => λ _, PMThin
  end.

Lemma sem_pmeta_vπ {𝔄} (x: ~~𝔄) π : sem_pmeta (vπ x π) = syn_pmeta x.
Proof.
  move: 𝔄 x. fix FIX 1. intros 𝔄; destruct 𝔄; intros x; try (clear FIX; done).
  - destruct b; [|clear FIX; done]. simpl. do 2 f_equal.
    induction l as [|𝔅 l IH]; [done|]. destruct x as [y x]. simpl. f_equal; [apply FIX|apply IH].
  - clear FIX. by rewrite /= length_fmap.
Qed.

Lemma sem_kind_pmeta {𝔄} (v: 𝔄) : pm_kind (sem_pmeta v) = syn_kind 𝔄.
Proof.
  move: 𝔄 v. fix FIX 1. intros 𝔄; destruct 𝔄; intros x; try (clear FIX; done).
  - clear FIX. apply pm_kind_pcell_pmeta.
  - clear FIX. apply pm_kind_ulm_pmeta.
  - destruct b; [|clear FIX; done]. simpl.
    assert (pm_kind <$> plist_to_list (pmap (λ 𝔅 x0, @sem_pmeta 𝔅 x0) x) = (λ 𝔅, syn_kind 𝔅) <$> l)
      as <-.
    { induction l as [|𝔅 l IH]; [done|]. destruct x as [y x]. simpl. f_equal; [apply FIX|apply IH]. }
    rewrite fmap_last. by destruct (last _).
Qed.

Lemma sem_pmeta_sized {𝔄} (v: 𝔄) : syn_sized 𝔄 → sem_pmeta v = PMThin.
Proof.
  intros Hs. have Hk := sem_kind_pmeta v. rewrite syn_kind_sized // in Hk.
  by destruct (sem_pmeta v).
Qed.

(** The metadata of the fields of a struct. *)
Definition fields_pmeta {𝔄l} (x: plist (~~) 𝔄l) : list ptr_meta :=
  plist_to_list (pmap (λ 𝔅 x0, @syn_pmeta 𝔅 x0) x).

Lemma fields_pmeta_last {𝔄l 𝔗} (x: plist (~~) (𝔄l ++ [𝔗])) :
  last (fields_pmeta x) = Some (syn_pmeta (plast x)).
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [by destruct x as [y []]|]. destruct x as [y x].
  rewrite /fields_pmeta /= -/(fields_pmeta x) last_cons IH. done.
Qed.

(** The metadata of a struct with a tail is that of its tail. *)
Lemma syn_pmeta_tstruct {L 𝔄l 𝔗} (x: ~~(tstructₛ L (𝔄l ++ [𝔗]))) : syn_pmeta x = syn_pmeta (plast x).
Proof. change (default PMThin (last (fields_pmeta x)) = syn_pmeta (plast x)). by rewrite fields_pmeta_last. Qed.

Lemma sem_fields_pmeta_last {𝔄l 𝔗} (x: plist proph_interp_of_syn_type (𝔄l ++ [𝔗])) :
  last (plist_to_list (pmap (λ 𝔅 x0, @sem_pmeta 𝔅 x0) x)) = Some (sem_pmeta (plast x)).
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [by destruct x as [y []]|]. destruct x as [y x].
  simpl. rewrite last_cons IH. done.
Qed.

(** The semantic metadata of a struct with a tail is that of its tail. *)
Lemma sem_pmeta_tstruct {L 𝔄l 𝔗} (x: tstructₛ L (𝔄l ++ [𝔗])) : sem_pmeta x = sem_pmeta (plast x).
Proof.
  change (default PMThin (last (plist_to_list (pmap (λ 𝔅 x0, @sem_pmeta 𝔅 x0) x))) =
    sem_pmeta (plast x)).
  by rewrite sem_fields_pmeta_last.
Qed.

(** ** Value-dependent MiniRust types

The bytes of a value of an unsized type are determined by its value: a slice of [n]
elements is laid out as the array [[T; n]] ([lm_vmty], §4.2). For a sized type,
[syn_vmty x] is [syn_mty 𝔄] ([syn_vmty_sized]). *)
Definition syn_vmty {𝔄} (x: ~~𝔄) : mty := lm_vmty (syn_meta 𝔄) (syn_pmeta x).

Lemma syn_vmty_sized {𝔄} (x: ~~𝔄) : syn_sized 𝔄 → syn_vmty x = syn_mty 𝔄.
Proof. rewrite /syn_vmty /syn_mty /syn_sized. by destruct (syn_meta 𝔄). Qed.

Lemma syn_vmty_slice {𝔄} (xs: ~~(sliceₛ 𝔄)) :
  syn_sized 𝔄 → syn_vmty xs = array_mty (syn_mty 𝔄) (length xs).
Proof. rewrite /syn_vmty /syn_mty /syn_sized /=. by destruct (syn_meta 𝔄). Qed.


(** The alignment does not depend on the value, except for a trait object. *)
Lemma syn_vmty_align {𝔄} (x: ~~𝔄) :
  lm_hasdyn (syn_meta 𝔄) = false → mty_align (syn_vmty x) = syn_align 𝔄.
Proof. intros Hd. by rewrite /syn_vmty lm_vmty_align // /syn_align /syn_mty lm_align_mty. Qed.

(** The metadata of a pointer only depends on the abstracted value of its pointee. *)
Lemma syn_abstract_pmeta {𝔄} (x x': ~~𝔄) : syn_abstract x = syn_abstract x' → syn_pmeta x = syn_pmeta x'.
Proof.
  move: 𝔄 x x'. fix FIX 1. intros 𝔄; destruct 𝔄; try (clear FIX; done); simpl;
    try (clear FIX; by intros ?? ->).
  - destruct b; [|clear FIX; done]. intros x x' H.
    enough (fields_pmeta x = fields_pmeta x') as Heq.
    { rewrite /fields_pmeta in Heq. by rewrite Heq. }
    revert x x' H. induction l as [|𝔅 l IH]; [done|]. intros [y x] [y' x'] [= Hy Hx].
    rewrite /fields_pmeta /=. f_equal; [exact (FIX _ y y' Hy)|exact (IH x x' Hx)].
  - intros x x' H. f_equal.
    by rewrite -(length_fmap syn_abstract x) -(length_fmap syn_abstract x') H.
  - clear FIX. intros x x' [= Heq _]. by rewrite Heq.
Qed.

Lemma ptr_mty_wf k : mty_wf (ptr_mty k).
Proof. constructor. Qed.


Lemma syn_layout_eq 𝔄 𝔅 :
  syn_layout 𝔄 = syn_layout 𝔅 ↔ syn_bsize 𝔄 = syn_bsize 𝔅 ∧ syn_align 𝔄 = syn_align 𝔅.
Proof. rewrite /syn_layout. split; [by intros [= ??]|by intros [-> ->]]. Qed.

Lemma syn_layouts_eq 𝔄l 𝔅l :
  syn_layout <$> 𝔄l = syn_layout <$> 𝔅l ↔
    mty_size <$> (syn_mty <$> 𝔄l) = mty_size <$> (syn_mty <$> 𝔅l) ∧
    mty_align <$> (syn_mty <$> 𝔄l) = mty_align <$> (syn_mty <$> 𝔅l).
Proof.
  revert 𝔅l. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|𝔅 𝔅l]; rewrite ?fmap_cons ?fmap_nil;
    [done|split; [discriminate|intros [H _]; discriminate H]..|].
  rewrite /syn_layout. split.
  - intros H. injection H as Hs Ha Hl. apply IH in Hl as [Hl1 Hl2].
    rewrite /syn_bsize /syn_align in Hs Ha. split; f_equal; done.
  - intros [H1 H2]. injection H1 as Hs Hl1. injection H2 as Ha Hl2.
    rewrite /syn_bsize /syn_align Hs Ha. f_equal. by apply IH.
Qed.


Lemma uninit_align_cases n a : uninit_align n a = a ∨ uninit_align n a = 1%nat.
Proof. rewrite /uninit_align. destruct (_ && _); auto. Qed.

Lemma uninit_align_1 n : uninit_align n 1 = 1%nat.
Proof. rewrite /uninit_align. by destruct (_ && _). Qed.

Lemma uninit_align_eq n a : is_pow2 a → Nat.divide a n → uninit_align n a = a.
Proof.
  intros Ha Hn. rewrite /uninit_align (proj2 (is_pow2b_spec a) Ha) /=.
  by rewrite (proj2 (Nat.eqb_eq _ _) (proj2 (Nat.Lcm0.mod_divide _ _) Hn)).
Qed.

(** ** Layout lemmas *)

Lemma layout_fields_snd o ms : (layout_fields o ms).*2 = ms.
Proof. revert o. induction ms as [|m ms IH]; intros o; [done|]. simpl. f_equal. apply IH. Qed.

Lemma seq_size_cons m ms : seq_size (m :: ms) = (mty_size m + seq_size ms)%nat.
Proof. done. Qed.

Lemma seq_size_nil : seq_size [] = 0%nat.
Proof. done. Qed.
Lemma mty_size_seq_tuple ms : mty_size (seq_tuple ms) = seq_size ms.
Proof. done. Qed.

Lemma layout_fields_bounds o ms :
  Forall (λ f, o ≤ f.1 ∧ f.1 + mty_size f.2 ≤ o + seq_size ms)%nat (layout_fields o ms).
Proof.
  revert o. induction ms as [|m ms IH]; intros o; constructor; rewrite ?seq_size_cons /=; [lia|].
  eapply Forall_impl; [apply IH|]. intros [o' m'] ?. simpl in *. lia.
Qed.

Lemma layout_fields_disjoint o ms : fields_disjoint (layout_fields o ms).
Proof.
  revert o. induction ms as [|m ms IH]; intros o i j o1 m1 o2 m2 Hij Hi Hj; [done|].
  have Hb := layout_fields_bounds (o + mty_size m) ms. rewrite Forall_lookup in Hb.
  destruct i as [|i], j as [|j]; simplify_eq/=.
  all: first [ left; by destruct (Hb _ _ Hj) | right; by destruct (Hb _ _ Hi)
             | apply (IH (o + mty_size m) i j o1 m1 o2 m2); [congruence|done..] ].
Qed.

Lemma layout_fields_wf o ms : Forall mty_wf ms → Forall (λ f, mty_wf f.2) (layout_fields o ms).
Proof.
  intros Hms. revert o. induction Hms as [|m ms ?? IH]; intros o; constructor; [done|]. apply IH.
Qed.

Lemma Forall2_layout_fields {A} (P : mty → A → Prop) o ms xs :
  Forall2 (λ f x, P f.2 x) (layout_fields o ms) xs ↔ Forall2 P ms xs.
Proof.
  revert o xs. induction ms as [|m ms IH]; intros o [|x xs]; simpl;
    rewrite ?Forall2_cons ?IH; split; inversion 1; by constructor.
Qed.

Lemma llookup_lookup {A} (xl : list A) (i : fin (length xl)) : xl !! fin_to_nat i = Some (xl !!ₗ i).
Proof.
  induction xl as [|x xl IH]; [inv_fin i|]. inv_fin i; [done|]. intros i. apply IH.
Qed.

Lemma gtail_meta_mty_wf L lms :
  Forall (λ lm, mty_wf (lm_mty lm)) lms → mty_wf (lm_mty (gtail_meta L lms)).
Proof.
  intros Hl. rewrite /gtail_meta.
  destruct (last lms) as [tm|] eqn:E; [|apply struct_mty_wf; constructor].
  apply last_Some in E as [l' ->]. rewrite removelast_last.
  apply Forall_app in Hl as [Hh Ht]. apply Forall_cons_1 in Ht as [Ht _].
  have Hh' : Forall mty_wf (lm_mty <$> l') by apply Forall_fmap.
  destruct tm; simpl.
  - apply struct_mty_wf. rewrite fmap_app. apply Forall_app. split; [done|by constructor].
  - apply never_mty_wf. apply (hl_full_align_pow2 _ (lm_mty <$> l')); [by apply struct_hlay_wf|].
    exact (mty_align_pow2 _ Ht).
  - apply never_mty_wf. apply (hl_full_align_pow2 _ (lm_mty <$> l')); [by apply struct_hlay_wf|].
    exact (mty_align_pow2 _ Ht).
  - apply never_mty_wf. apply (hl_full_align_pow2 _ (lm_mty <$> l')); [by apply struct_hlay_wf|].
    exact (mty_align_pow2 _ Ht).
  - apply never_mty_wf. apply (hl_full_align_pow2 _ (lm_mty <$> l')); [by apply struct_hlay_wf|].
    exact (mty_align_pow2 _ Ht).
Qed.

Lemma syn_mty_wf 𝔄 : mty_wf (syn_mty 𝔄).
Proof.
  move: 𝔄. fix FIX 1. move=> 𝔄. destruct 𝔄; simpl;
    try (clear FIX; by apply mty_wf_tuple_nil; [apply is_pow2_1|apply Nat.divide_0_r]);
    try (clear FIX; by repeat constructor);
    try (clear FIX; apply ptr_mty_wf).
  - clear FIX. apply lm_wf_mty, wf_lm_wf.
  - clear FIX. apply lm_wf_mty, wf_ulm_wf.
  - destruct b; [apply gtail_meta_mty_wf|apply struct_mty_wf];
      induction l as [|𝔄 l IH]; constructor; [apply FIX|apply IH|apply FIX|apply IH].
  - apply enum_mty_wf. induction l as [|𝔄 l IH]; constructor; [apply FIX|apply IH].
  - have Hw := FIX 𝔄. clear FIX. move: Hw. rewrite /syn_mty.
    destruct (syn_meta 𝔄); intros Hw; apply never_mty_wf; [by apply mty_align_pow2|apply is_pow2_1..].
  - apply union_mty_wf. induction l as [|𝔄 l IH]; constructor; [apply FIX|apply IH].
  - clear FIX. apply never_mty_wf, is_pow2_1.
Qed.

Lemma syn_mty_wf_list 𝔄l : Forall mty_wf (syn_mty <$> 𝔄l).
Proof. apply Forall_fmap, Forall_true. intros. apply syn_mty_wf. Qed.

Lemma lm_wf_sized lm : lm_sized lm → mty_wf (lm_mty lm) → lm_wf lm.
Proof. by destruct lm. Qed.

Lemma gtail_meta_wf L lms :
  Forall lm_wf lms → Forall (λ lm, mty_wf (lm_mty lm)) lms → lm_wf (gtail_meta L lms).
Proof.
  intros Hw Hm. destruct (lm_sized (gtail_meta L lms)) eqn:Hs.
  - apply lm_wf_sized; [by rewrite Hs|by apply gtail_meta_mty_wf].
  - move: Hs. rewrite /gtail_meta. destruct (last lms) as [tm|] eqn:E; [|done].
    apply last_Some in E as [l' ->]. rewrite removelast_last.
    apply Forall_app in Hw as [_ Ht]. apply Forall_cons_1 in Ht as [Ht _].
    apply Forall_app in Hm as [Hh _].
    destruct tm; simpl; try done; try (case_match; [done|]); intros _;
      (split; [apply struct_hlay_wf; by apply Forall_fmap|by split]).
Qed.

(** The metadata of every syntactic type is well formed. *)
Lemma syn_meta_wf 𝔄 : lm_wf (syn_meta 𝔄).
Proof.
  move: 𝔄. fix FIX 1. intros 𝔄.
  destruct (decide (syn_sized 𝔄)) as [Hs|Hs]; [clear FIX; apply lm_wf_sized; [done|apply (syn_mty_wf 𝔄)]|].
  destruct 𝔄; try (clear FIX; done).
  - clear FIX. apply wf_lm_wf.
  - clear FIX. apply wf_ulm_wf.
  - destruct b; [|clear FIX; done]. simpl. clear Hs. apply gtail_meta_wf.
    + induction l as [|𝔅 l IH]; constructor; [apply FIX|apply IH].
    + clear FIX. apply Forall_fmap, Forall_true. intros. apply syn_mty_wf.
  - clear FIX. have Hw := syn_mty_wf 𝔄; move: Hw; rewrite /syn_mty /=; by destruct (syn_meta 𝔄).
Qed.

(** No pointer to an unsized type is at a valid range of its static size. *)
Lemma ptr_valid_range_sized l 𝔄 : ptr_valid_range l (syn_bsize 𝔄) → syn_sized 𝔄.
Proof.
  intros Hv. destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|]. exfalso.
  destruct (syn_mty_unsized _ Hs) as [a Ha]. have Hw := syn_mty_wf 𝔄. rewrite Ha in Hw.
  have Hp := mty_align_pow2 _ Hw. have ? := is_pow2_pos _ Hp.
  rewrite /syn_bsize Ha /= in Hv. by apply (never_size_invalid l a); [simpl in *; lia|].
Qed.

Lemma syn_vmty_wf {𝔄} (x: ~~𝔄) : mty_wf (syn_vmty x).
Proof. apply lm_wf_vmty, syn_meta_wf. Qed.

(** The value of a struct with a tail is laid out as the struct with the value-dependent
    MiniRust type of its tail, at the tail offset (MiniRust's [compute_size_and_align] of
    [LayoutStrategy::Tuple]; for a sized tail, the layout of the sized struct). *)
Lemma syn_vmty_tstruct {L 𝔄l 𝔗} (x: ~~(tstructₛ L (𝔄l ++ [𝔗]))) :
  syn_vmty x = sl_mty (tail_sized_layout (struct_hlay L (syn_mty <$> 𝔄l)) (syn_vmty (plast x)))
    ((syn_mty <$> 𝔄l) ++ [syn_vmty (plast x)]).
Proof.
  rewrite {1}/syn_vmty syn_pmeta_tstruct syn_meta_tstruct.
  destruct (syn_sized 𝔗) eqn:Hs; [|done].
  rewrite /= /struct_mty syn_vmty_sized; [|by rewrite Hs]. rewrite fmap_app.
  apply (f_equal (λ L', sl_mty L' _)), struct_lay_tail; [apply struct_hlay_wf|].
  - apply syn_mty_wf_list.
  - apply syn_mty_wf.
Qed.

Lemma struct_meta_pbytes_le L ms cs pbs :
  Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_le p p') pbs (mty_pbytes <$> ms) →
  pb_read_le (lm_pbytes (struct_meta L ms cs pbs)) (mty_pbytes (lm_mty (struct_meta L ms cs pbs))).
Proof.
  intros H. unfold struct_meta. cbn [lm_pbytes lm_mty sm_mty sm_pbytes].
  rewrite /struct_mty /sl_mty mty_pbytes_zip. by apply pb_read_le_tuple.
Qed.

(** The valid reads of the possible bytes are valid reads of the MiniRust type. *)
Lemma syn_pbytes_le_mty 𝔄 : pb_read_le (syn_pbytes 𝔄) (mty_pbytes (syn_mty 𝔄)).
Proof.
  move: 𝔄. fix FIX 1. move=> 𝔄. destruct 𝔄;
    try (clear FIX; apply pb_read_le_refl); try (clear FIX; intros ??? Hr; done).
  1: { clear FIX. cbn [syn_mty syn_pbytes syn_meta]. rewrite -wf_lm_cell.
       destruct (proj1_sig _); intros ??? Hr; done. }
  1: { clear FIX. cbn [syn_mty syn_pbytes syn_meta]. rewrite -wf_ulm_uninit.
       destruct (proj1_sig _); intros ??? Hr; done. }
  2: { clear FIX. cbn [syn_mty syn_pbytes syn_meta]. by destruct (syn_meta 𝔄). }
  destruct b; cbn [syn_mty syn_pbytes syn_meta].
  - rewrite /gtail_meta. destruct (last _) as [[sm| | | |]|]; try (clear FIX; intros ??? Hr; done);
      try (clear FIX; cbn [lm_hasdyn]; case_match; intros ??? Hr; done).
    + apply struct_meta_pbytes_le.
      rewrite -!list_fmap_compose. induction l as [|𝔄 l IH]; constructor; [|apply IH].
      split; [rewrite pb_size_mty; apply syn_pbytes_size|apply FIX].
    + clear FIX. apply struct_meta_pbytes_le. constructor.
  - rewrite /struct_mty /sl_mty mty_pbytes_zip. apply pb_read_le_tuple.
    induction l as [|𝔄 l IH]; constructor; [|apply IH].
    split; [rewrite pb_size_mty; apply syn_pbytes_size|apply FIX].
Qed.

Lemma syn_pbytes_sizes 𝔄l : pb_size <$> (syn_pbytes <$> 𝔄l) = mty_size <$> (syn_mty <$> 𝔄l).
Proof. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. by rewrite !fmap_cons IH syn_pbytes_size. Qed.

Lemma syn_pbytes_le_mtys 𝔄l :
  Forall2 (λ p m, pb_read_le p (mty_pbytes m)) (syn_pbytes <$> 𝔄l) (syn_mty <$> 𝔄l).
Proof. induction 𝔄l as [|𝔄 𝔄l IH]; constructor; [apply syn_pbytes_le_mty|done]. Qed.

Lemma Forall2_zip_snd {A B C} (P : B → C → Prop) (xs : list A) (ys : list B) (zs : list C) :
  length xs = length ys → Forall2 (λ p z, P p.2 z) (zip xs ys) zs ↔ Forall2 P ys zs.
Proof.
  revert ys zs. induction xs as [|x xs IH]; intros [|y ys] [|z zs] Hlen; simpl in *;
    try lia; split; inversion 1; try constructor; try done; apply IH; [lia|done|lia|done].
Qed.

(** The cell metadata of a syntactic type, as a [wf_lm]: the index of the type of a cell of
    contents of type [𝔄] ([pcell_ty], [typing/pcell.v]). *)
Definition syn_wlm 𝔄 : wf_lm :=
  mk_wf_lm (cell_meta (syn_meta 𝔄)) (Is_true_true_1 _ (lm_wf_cell_meta _ (syn_meta_wf 𝔄))).

Lemma syn_wlm_meta 𝔄 : proj1_sig (syn_wlm 𝔄) = cell_meta (syn_meta 𝔄).
Proof. done. Qed.

(** A sized struct with a tail has the metadata of a struct without a tail. *)
Lemma syn_meta_tstruct_sized L 𝔄l :
  syn_sized (tstructₛ L 𝔄l) → ∃ L', syn_meta (tstructₛ L 𝔄l) = syn_meta (structₛ L' 𝔄l).
Proof.
  rewrite /syn_sized /= /gtail_meta. destruct (last _) as [[sm| | | |]|] eqn:E; try done;
    try (cbn [lm_hasdyn]; by case_match); intros _.
  - eexists. rewrite -!list_fmap_compose. done.
  - apply last_None, fmap_nil_inv in E as ->. by exists L.
Qed.

Lemma gtail_meta_sized_mty L lms :
  lm_sized (gtail_meta L lms) → ∃ L', lm_mty (gtail_meta L lms) = struct_mty L' (lm_mty <$> lms).
Proof.
  rewrite /gtail_meta. destruct (last lms) as [[]|] eqn:E; try done;
    try (cbn [lm_hasdyn]; by case_match); intros _; [by eexists|].
  apply last_None in E as ->. by exists L.
Qed.

(** The value of a pointer to [𝔄] has the MiniRust type of the pointers to [𝔄] (any pointer
    type of the metadata kind of [𝔄]). *)
Lemma ptr_val_wf {𝔄} l (x: ~~𝔄) v pt :
  pt_kind pt = syn_kind 𝔄 → ptr_val l (syn_pmeta x) = Some v → val_wf (MPtr pt) v.
Proof.
  rewrite -(syn_kind_pmeta x) /ptr_val. intros Hk. case_decide; [|done].
  destruct (syn_pmeta x); simpl; [intros [= <-]; by constructor| |];
    case_decide; [|done| |done]; intros [= <-]; by constructor.
Qed.

Lemma syn_val_wf 𝔄 (x: ~~𝔄) v : syn_val x = Some v → val_wf (syn_mty 𝔄) v.
Proof.
  move: 𝔄 x v. fix FIX 1. move=> 𝔄 x v. destruct 𝔄; simpl;
    try (clear FIX; intros; simplify_eq; by repeat constructor);
    try (clear FIX; case_decide; intros; simplify_eq; by constructor);
    try (clear FIX; apply ptr_val_wf;
      first [apply pt_kind_at_thin_ptr|apply pt_kind_pointee|apply pt_kind_box_pointee]);
    try (clear FIX; apply (ptr_val_wf (𝔄:=unitₛ) _ ()); done);
    try (clear FIX; rename select wf_ulm into lm; rewrite -(wf_ulm_uninit lm);
      destruct (proj1_sig lm); simpl; intros; simplify_eq; by repeat constructor).
  - clear FIX. destruct x as [[[[[??]?]?]?]?]. apply ptr_val_wf. apply pt_kind_pointee.
  - intros (vs&Hvs&->)%fmap_Some_1.
    assert (Forall2 (λ m v, val_wf m v) ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> l) vs) as Hall.
    { revert x vs Hvs. induction l as [|𝔄 l IH]; [intros []|intros [x xl]]; simpl.
      + intros vs [= <-]. constructor.
      + intros vs. destruct (syn_val x) as [w|] eqn:Hw; [|done]. simpl.
        destruct (mapM _ _) as [ws|] eqn:Hws; [|done]. intros [= <-].
        constructor; [by apply (FIX _ x w Hw)|]. by apply (IH xl). }
    clear FIX.
    assert (∀ L', val_wf (struct_mty L' ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> l)) (VTuple vs)) as HL.
    { intros L'. constructor. apply Forall2_zip_snd; [|done].
      rewrite length_struct_lay; [done|apply syn_mty_wf_list]. }
    destruct b; [|apply HL].
    destruct (lm_sized (gtail_meta s ((λ 𝔄, syn_meta 𝔄) <$> l))) eqn:Hs.
    + destruct (gtail_meta_sized_mty s ((λ 𝔄, syn_meta 𝔄) <$> l)) as [L' ->]; [by rewrite Hs|].
      rewrite -list_fmap_compose. apply HL.
    + have Hn : syn_val (𝔄:=tstructₛ s l) x = None.
      { apply syn_val_unsized. rewrite /syn_sized /= Hs. by intros []. }
      move: Hn. rewrite /= Hvs. done.
  - assert (∀ (i: fin (length l)) (x0 : ~~ (l !!ₗ i)) v0,
      syn_val x0 = Some v0 → val_wf (syn_mty (l !!ₗ i)) v0) as Hall.
    { clear x v. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      inv_fin i; [apply FIX|apply IH]. }
    clear FIX.
    replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
    destruct (to_xsum x) as [i x0]. simpl. rewrite psum_map1_pinj to_xsum_pinj.
    intros (d&Hd&->)%fmap_Some_1.
    have Hlen := length_enum_lay e (syn_mty <$> l) (syn_pbytes <$> l) (syn_mty_wf_list l).
    destruct (lookup_lt_is_Some_2 (enum_lay e (syn_mty <$> l) (syn_pbytes <$> l)).(el_vars) i)
      as [[o tg] Hv].
    { rewrite Hlen length_fmap. apply fin_to_nat_lt. }
    econstructor; [lia| |by eapply Hall, Hd].
    rewrite Nat2Z.id lookup_zip_with list_lookup_fmap llookup_lookup /= Hv //.
  - clear FIX. destruct x as [l pm]. simpl. case_decide as Hk; [|done]. subst m.
    rewrite /ptr_val. case_decide; [|done].
    destruct pm; simpl; [intros [= <-]; by constructor| |];
      case_decide; [|done| |done]; intros [= <-]; by constructor.
  - clear FIX. intros (cs & _ & Hu)%bind_Some. rewrite /union_val in Hu.
    destruct (bool_decide _ && _) eqn:Hb; [|done]. injection Hu as <-.
    apply andb_prop in Hb as [Hb _]. apply bool_decide_eq_true in Hb. by constructor.
Qed.

Lemma mapM_fmap_fv_lift (ovs : list (option Value)) :
  mapM id (fmap fv_lift <$> ovs) = fmap fv_lift <$> mapM id ovs.
Proof.
  induction ovs as [|[v|] ovs IH]; [done| |done]. simpl. rewrite IH.
  by destruct (mapM id ovs).
Qed.

(** *** The fancy value of a union without cell entries *)
Lemma mapM_fb_plain_inv (c: list fbyte) c' : mapM fb_plain c = Some c' → c = inr <$> c'.
Proof.
  induction c as [|fb c IH] in c' |- *; [by intros [= <-]|].
  destruct fb as [g|b]; [done|]. simpl. destruct (mapM fb_plain c) as [c0|] eqn:Hc; [|done].
  intros [= <-]. by rewrite /= (IH c0 eq_refl).
Qed.

Lemma mapM_mapM_fb_plain_inv (cs: list (list fbyte)) cs' :
  mapM (mapM fb_plain) cs = Some cs' → cs = map (map inr) cs'.
Proof.
  induction cs as [|c cs IH] in cs' |- *; [by intros [= <-]|]. simpl.
  destruct (mapM fb_plain c) as [c0|] eqn:Hc; [|done].
  destruct (mapM (mapM fb_plain) cs) as [cs0|] eqn:Hcs; [|done].
  intros [= <-]. by rewrite /= -(IH cs0 eq_refl) (mapM_fb_plain_inv c c0 Hc).
Qed.

Lemma mapM_mapM_fb_plain_inr (cs: list (list AbstractByte)) :
  mapM (mapM fb_plain) (map (map inr) cs) = Some cs.
Proof.
  induction cs as [|c cs IH]; [done|]. simpl.
  assert (mapM fb_plain (map inr c) = Some c) as ->.
  { induction c as [|b c IHc]; [done|]. by rewrite /= IHc. }
  by rewrite IH.
Qed.

Lemma map_map_erase_inr (cs: list (list AbstractByte)) :
  map (map fb_erase) (map (map (inr: AbstractByte → fbyte)) cs) = cs.
Proof.
  induction cs as [|c cs IH]; [done|]. rewrite /= IH. f_equal.
  induction c as [|b c IHc]; [done|]. by rewrite /= IHc.
Qed.

Lemma forallb_imap_labels (P: nat → bool) (c: list fbyte) :
  (∀ k, P k = false) →
  forallb id (imap (λ k (fb: fbyte), match fb with inl _ => P k | inr _ => true end) c) ↔
  is_Some (mapM fb_plain c).
Proof.
  revert P. induction c as [|[g|b] c IH]; intros P HP; simpl.
  - split; [by eexists|done].
  - rewrite HP /=. split; [done|]. by intros [? ?].
  - assert ((λ k (fb: fbyte), match fb with inl _ => P k | inr _ => true end) ∘ S =
      λ k (fb: fbyte), match fb with inl _ => (P ∘ S) k | inr _ => true end) as -> by done.
    rewrite (IH (P ∘ S)); [|intros k; apply HP]. destruct (mapM fb_plain c); simpl.
    + split; intros _; by eexists.
    + split; by intros [? ?].
Qed.

Lemma ulabels_okb_nil chs cs :
  length cs = length chs → ulabels_okb chs cs [] ↔ is_Some (mapM (mapM fb_plain) cs).
Proof.
  revert cs. induction chs as [|ch chs IH]; intros [|c cs] Hlen; simpl in Hlen; try lia.
  - split; [by eexists|done].
  - change (ulabels_okb (ch :: chs) (c :: cs) []) with
      (forallb id (imap (λ k (fb : fbyte), match fb with inl _ => bool_decide (in_field [] (ch.1 + k))
         | inr _ => true end) c) && ulabels_okb chs cs []).
    change (mapM (mapM fb_plain) (c :: cs)) with
      (y ← mapM fb_plain c; k ← mapM (mapM fb_plain) cs; mret (y :: k)).
    rewrite andb_True (forallb_imap_labels (λ k, bool_decide (in_field [] (ch.1 + k)))); last first.
    { intros k. apply bool_decide_eq_false. by intros (f & ?%elem_of_nil & _). }
    rewrite (IH cs); [|lia]. destruct (mapM fb_plain c), (mapM (mapM fb_plain) cs); simpl;
      rewrite /is_Some; naive_solver.
Qed.

Definition ulift_entry (o : option (option Value)) : option (option FValue) :=
  (λ ov : option Value, fv_lift <$> ov) <$> o.

Lemma ucell_entries_lift (ovs : list (option (option Value))) :
  ucell_entries (ulift_entry <$> ovs) =
  if forallb (λ o : option (option Value), if o is Some None then false else true) ovs
  then Some [] else None.
Proof.
  rewrite /ucell_entries. generalize 0%nat. induction ovs as [|[[v|]|] ovs IH]; intros j; simpl; try done.
  rewrite decide_True; [apply IH|apply fv_cells_lift].
Qed.

Lemma forallb_zip_pointwise {A B} (f g : A * B → bool) (xs : list A) (ys : list B) :
  (∀ k x y, xs !! k = Some x → ys !! k = Some y → f (x, y) = g (x, y)) →
  forallb f (zip xs ys) = forallb g (zip xs ys).
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Hfg; simpl; try done.
  rewrite (Hfg 0%nat x y) //. f_equal. apply IH. intros k ???. by apply (Hfg (S k)).
Qed.

Lemma forallb_zip_fmap_r {A B C} (f : A * C → bool) (g : B → C) (xs : list A) (ys : list B) :
  forallb f (zip xs (g <$> ys)) = forallb (λ p, f (p.1, g p.2)) (zip xs ys).
Proof. revert ys. induction xs as [|x xs IH]; intros [|y ys]; simpl; try done. by rewrite IH. Qed.

Lemma union_fval_lift UL ms cs (ovs : list (option (option Value))) :
  length (union_lay UL ms).(ul_offsets) = length ovs → length ms = length ovs →
  union_fval UL ms cs (ulift_entry <$> ovs) =
  fv_lift <$> (cs' ← mapM (mapM fb_plain) cs; union_val UL ms cs' ovs).
Proof.
  intros Hlo Hlm. rewrite /union_fval ucell_entries_lift.
  set L := union_lay UL ms.
  have Hentries : ∀ bs, forallb (λ e, uentry_okb bs [] e.1 e.2)
      (zip (zip L.(ul_offsets) ms) (ulift_entry <$> ovs)) =
    forallb (λ e, ufield_okb bs e.1.1 e.1.2 e.2) (zip (zip L.(ul_offsets) ms) ovs).
  { intros bs. rewrite forallb_zip_fmap_r. apply forallb_zip_pointwise.
    intros i0 [o m] [[v|]|] _ _; rewrite /ulift_entry /=; try done.
    rewrite fv_cells_lift fv_unlift_lift bool_decide_false; [|naive_solver]. simpl. by rewrite andb_true_r. }
  destruct (forallb _ ovs) eqn:Hall; simpl.
  - destruct (mapM (mapM fb_plain) cs) as [cs'|] eqn:Hcs; simpl.
    + have -> := mapM_mapM_fb_plain_inv _ _ Hcs. rewrite /union_fok /union_val -/L map_map_erase_inr Hentries.
      have Hsh : Forall2 (λ (c : list fbyte) ch, length c = ch.2) (map (map inr) cs') L.(ul_chunks) ↔
        Forall2 (λ c ch, length c = ch.2) cs' L.(ul_chunks).
      { clear. generalize L.(ul_chunks). induction cs' as [|c cs' IH]; intros [|ch chs]; simpl.
        - split; constructor.
        - split; intros H; inversion H.
        - split; intros H; inversion H.
        - by rewrite !Forall2_cons length_map IH. }
      rewrite (bool_decide_ext _ _ Hsh).
      destruct (bool_decide _) eqn:Hb1; simpl; [|done].
      destruct (forallb _ _); simpl; [|done].
      apply bool_decide_eq_true in Hb1.
      have Hl : ulabels_okb L.(ul_chunks) (map (map inr) cs') [] = true.
      { apply Is_true_eq_true, ulabels_okb_nil;
          [by rewrite length_map (Forall2_length _ _ _ Hb1)|by rewrite mapM_mapM_fb_plain_inr]. }
      rewrite /= Hl !andb_true_r. by destruct (forallb _ _).
    + rewrite /union_fok. destruct (bool_decide (Forall2 _ cs _)) eqn:Hb1; simpl; [|done].
      apply bool_decide_eq_true in Hb1.
      destruct (ulabels_okb _ _ _) eqn:Hl; [|by rewrite !andb_false_r].
      exfalso. apply Is_true_true_2 in Hl. apply ulabels_okb_nil in Hl; [|by apply Forall2_length in Hb1].
      rewrite Hcs in Hl. by destruct Hl.
  - destruct (mapM (mapM fb_plain) cs) as [cs'|]; simpl; [|done].
    rewrite /union_val -/L. destruct (bool_decide _); simpl; [|done].
    destruct (forallb _ (zip (zip _ _) ovs)) eqn:Hf; [|done]. exfalso.
    apply not_true_iff_false in Hall. apply Hall.
    apply forallb_forall. intros o Ho. apply elem_of_list_In, elem_of_list_lookup in Ho as [k Hk].
    destruct o as [[v|]|]; [done| |done]. exfalso.
    have Hk' : (k < length (zip L.(ul_offsets) ms))%nat.
    { rewrite length_zip_with. apply lookup_lt_Some in Hk. rewrite /L. lia. }
    destruct (lookup_lt_is_Some_2 _ _ Hk') as [om Hom].
    have Hin : (om, Some None) ∈ zip (zip L.(ul_offsets) ms) ovs.
    { apply elem_of_list_lookup. exists k. by rewrite lookup_zip_with Hom /= Hk. }
    apply elem_of_list_In in Hin. have := proj1 (forallb_forall _ _) Hf _ Hin. done.
Qed.

(** *** The cell entries and the checks of a fancy union value *)
Lemma ucell_go_spec n ovs ces :
  ucell_go n ovs = Some ces →
  (∀ k e, ces !! k = Some e → (n ≤ e.1)%nat ∧
     ovs !! (e.1 - n)%nat = Some (Some (Some e.2)) ∧ fv_cells e.2 ≠ []) ∧
  (∀ j fv, ovs !! j = Some (Some (Some fv)) → fv_cells fv ≠ [] → ((n + j)%nat, fv) ∈ ces) ∧
  (∀ j o, ovs !! j = Some (Some o) → is_Some o) ∧
  NoDup ces.*1.
Proof.
  revert n ces. induction ovs as [|o ovs IH]; intros n ces; simpl.
  { intros [= <-]. split_and!; [by intros ??|by intros ????|by intros ??|constructor]. }
  have Hshift : ∀ ces' : list (nat * FValue), (∀ k e, ces' !! k = Some e → (S n ≤ e.1)%nat ∧
      ovs !! (e.1 - S n)%nat = Some (Some (Some e.2)) ∧ fv_cells e.2 ≠ []) →
    ∀ k e, ces' !! k = Some e → (n ≤ e.1)%nat ∧
      (o :: ovs) !! (e.1 - n)%nat = Some (Some (Some e.2)) ∧ fv_cells e.2 ≠ [].
  { intros ces' Hp k e Hk. destruct (Hp k e Hk) as [Hle Hov]. split; [lia|].
    rewrite (_ : (e.1 - n = S (e.1 - S n))%nat); [done|lia]. }
  destruct o as [[fv|]|].
  - case_decide as Hc.
    + intros (H1 & H2 & H3 & H4)%IH. split_and!; [by apply Hshift| | |done].
      * intros [|j] fv' Hj Hc'; simplify_eq/=; try done.
        rewrite (_ : (n + S j = S n + j)%nat); [|lia]. by eapply H2.
      * intros [|j] o' Hj; simplify_eq/=; [by eexists|by eapply H3].
    + intros (ces' & Hces & ->)%fmap_Some_1. destruct (IH _ _ Hces) as (H1 & H2 & H3 & H4).
      split_and!.
      * intros [|k] e Hk; simplify_eq/=.
        { split; [lia|]. by rewrite Nat.sub_diag /=. }
        by apply (Hshift ces' H1 k).
      * intros [|j] fv' Hj Hc'; simplify_eq/=.
        { rewrite Nat.add_0_r. by left. }
        right. rewrite (_ : (n + S j = S n + j)%nat); [|lia]. by eapply H2.
      * intros [|j] o' Hj; simplify_eq/=; [by eexists|by eapply H3].
      * rewrite fmap_cons. constructor; [|done]. intros (e & He1 & He)%elem_of_list_fmap.
        apply elem_of_list_lookup in He as [k Hk]. destruct (H1 k e Hk). simpl in *. lia.
  - done.
  - intros (H1 & H2 & H3 & H4)%IH. split_and!; [by apply Hshift| | |done].
    + intros [|j] fv' Hj Hc'; simplify_eq/=.
      rewrite (_ : (n + S j = S n + j)%nat); [|lia]. by eapply H2.
    + intros [|j] o' Hj; simplify_eq/=. by eapply H3.
Qed.

Lemma ucell_entries_spec ovs ces :
  ucell_entries ovs = Some ces →
  (∀ k e, ces !! k = Some e → ovs !! e.1 = Some (Some (Some e.2)) ∧ fv_cells e.2 ≠ []) ∧
  (∀ j fv, ovs !! j = Some (Some (Some fv)) → fv_cells fv ≠ [] → (j, fv) ∈ ces) ∧
  (∀ j o, ovs !! j = Some (Some o) → is_Some o) ∧
  NoDup ces.*1.
Proof.
  intros (H1 & H2 & H3 & H4)%ucell_go_spec. split_and!; [|done|done|done].
  intros k e Hk. destruct (H1 k e Hk) as [_ Hov]. by rewrite Nat.sub_0_r in Hov.
Qed.

Lemma union_fok_spec UL ms cs ovs ces :
  union_fok UL ms cs ovs ces →
  let L := union_lay UL ms in
  let ebs := encode_value (union_mty UL ms) (VUnion (map (map fb_erase) cs)) in
  let ufs := omap (λ e, zip L.(ul_offsets) ms !! e.1) ces in
  Forall2 (λ c ch, length c = ch.2) cs L.(ul_chunks) ∧
  (∀ j f fv, zip L.(ul_offsets) ms !! j = Some f → ovs !! j = Some (Some (Some fv)) →
     fv_cells fv = [] → ∃ v, fv = fv_lift v ∧
       decode_value f.2 (list_slice f.1 (mty_size f.2) ebs) = Some v ∧ fields_apart f ufs) ∧
  (∀ j f, zip L.(ul_offsets) ms !! j = Some f → ovs !! j = Some (Some None) → False) ∧
  (∀ k c ch p g, cs !! k = Some c → L.(ul_chunks) !! k = Some ch → c !! p = Some (inl g) →
     in_field ufs (ch.1 + p)) ∧
  fields_disjoint ufs.
Proof.
  intros Hok. intro L. intro ebs. intro ufs. unfold union_fok in Hok. fold L ebs ufs in Hok.
  apply andb_True in Hok as [Hok Hdisj]. apply andb_True in Hok as [Hok Hlab].
  apply andb_True in Hok as [Hsh Hent]. apply bool_decide_unpack in Hsh, Hdisj.
  have Hent' : ∀ j f oe, zip L.(ul_offsets) ms !! j = Some f → ovs !! j = Some oe →
    uentry_okb ebs ufs f oe.
  { intros j f oe Hf Ho. apply Is_true_true_1 in Hent. apply forallb_forall with (x := (f, oe)) in Hent;
      [by apply Is_true_true_2|]. apply elem_of_list_In, elem_of_list_lookup. exists j.
    by rewrite lookup_zip_with Hf /= Ho. }
  refine (conj Hsh (conj _ (conj _ (conj _ Hdisj)))).
  - intros j f fv Hf Ho Hc. have := Hent' _ _ _ Hf Ho. rewrite /uentry_okb.
    rewrite bool_decide_false; [|naive_solver]. simpl. rewrite andb_True. intros [Hd Ha].
    apply bool_decide_unpack in Ha. destruct (fv_unlift fv) as [v|] eqn:Hv; [|done]. exists v.
    split; [by apply fv_unlift_Some|].
    split; [|done]. by apply bool_decide_unpack in Hd.
  - intros j f Hf Ho. by have := Hent' _ _ _ Hf Ho.
  - intros k c ch p g Hc Hch Hp. apply Is_true_true_1 in Hlab.
    have Hin : (ch, c) ∈ zip L.(ul_chunks) cs.
    { apply elem_of_list_lookup. exists k. by rewrite lookup_zip_with Hch /= Hc. }
    apply elem_of_list_In in Hin. have := proj1 (forallb_forall _ _) Hlab _ Hin.
    intros Hc'. apply Is_true_true_2 in Hc'. apply forallb_True in Hc'. simpl in Hc'.
    have Hl : imap (λ k (fb : fbyte), match fb with inl _ => bool_decide (in_field ufs (ch.1 + k))
      | inr _ => true end) c !! p = Some (bool_decide (in_field ufs (ch.1 + p))).
    { rewrite list_lookup_imap Hp //. }
    have := Forall_lookup_1 _ _ _ _ Hc' Hl. simpl. by intros ?%bool_decide_unpack.
Qed.

Lemma union_fval_spec UL ms cs ovs fv :
  union_fval UL ms cs ovs = Some fv →
  ∃ ces, fv = FVUnion cs ces ∧ ucell_entries ovs = Some ces ∧ union_fok UL ms cs ovs ces.
Proof.
  rewrite /union_fval. intros (ces & Hces & Hok)%bind_Some. exists ces.
  destruct (union_fok _ _ _ _ _) eqn:Hb; [|done]. injection Hok as <-. split_and!; [done|done|].
  by apply Is_true_true_2.
Qed.

(** A type without cells has no trait-object metadata. *)
Lemma syn_nocell_kind 𝔄 : syn_nocell 𝔄 → syn_kind 𝔄 ≠ MKVtable.
Proof.
  move: 𝔄. fix FIX 1. intros 𝔄; destruct 𝔄; simpl; try (clear FIX; done).
  - clear FIX. intros Hs. by rewrite lm_kind_sized.
  - intros Hl. destruct b; [|clear FIX; done].
    assert (Forall (λ 𝔅, syn_kind 𝔅 ≠ MKVtable) l) as Hall.
    { induction l as [|𝔅 l IH]; [constructor|]. move: Hl => /= /andb_True[H Hl].
      constructor; [by apply FIX|by apply IH]. }
    clear FIX. rewrite fmap_last. destruct (last l) eqn:Hlast; [|done]. simpl.
    apply last_Some_elem_of in Hlast. rewrite Forall_forall in Hall. by apply Hall.
Qed.

Lemma syn_fval_nocell 𝔄 (x: ~~𝔄) : syn_nocell 𝔄 → syn_fval x = fv_lift <$> syn_val x.
Proof.
  move: 𝔄 x. fix FIX 1. move=> 𝔄 x. destruct 𝔄; simpl; try (clear FIX; done);
    try (clear FIX; rename select wf_ulm into lm; generalize (ulm_pmeta _ x);
      destruct (proj1_sig lm); done).
  - clear FIX. rename select wf_ulm into lm. rewrite /ulm_fval.
    have Hk := pm_kind_ulm_pmeta (lm_kind (`lm)) x. revert Hk.
    generalize (ulm_pmeta (lm_kind (`lm)) x). destruct (proj1_sig lm); simpl; try done.
    by intros [] [=].
  - move=> Hl. have Hk : pm_kind (@syn_pmeta (gstructₛ s b l) x) ≠ MKVtable.
    { rewrite syn_kind_pmeta. by apply syn_nocell_kind. }
    simpl in Hk. rewrite -option_fmap_compose.
    assert (plist_to_list (pmap (λ _ x0, syn_fval x0) x) =
      fmap fv_lift <$> plist_to_list (pmap (λ _ x0, syn_val x0) x)) as ->.
    { clear Hk. induction l as [|𝔄 l IH]; [done|]. destruct x as [x xl].
      move: Hl=> /= /andb_True[H Hl]. by rewrite (FIX _ x H) (IH xl Hl). }
    clear FIX. rewrite mapM_fmap_fv_lift -option_fmap_compose.
    destruct (mapM id _) as [vs|]; [|done]. simpl. rewrite fv_tag_nvt //. do 2 f_equal.
    rewrite -list_fmap_compose. apply list_fmap_ext. intros. apply fv_top_lift.
  - move=> Hl.
    assert (∀ (i: fin (length l)) (x0 : ~~ (l !!ₗ i)),
      syn_fval x0 = fv_lift <$> syn_val x0) as Hall.
    { clear x. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      move: Hl=> /= /andb_True[H Hl]. inv_fin i; [intros x0; by apply (FIX _ x0)|by apply IH]. }
    clear FIX.
    replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
    destruct (to_xsum x) as [i x0]. simpl. rewrite !psum_map1_pinj !to_xsum_pinj Hall.
    by destruct (syn_val x0).
  - move=> Hl. destruct x as [cs ovs]. simpl.
    assert (plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_fval y) | None => None end) ovs) =
      ulift_entry <$>
        plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_val y) | None => None end) ovs)) as ->.
    { induction l as [|𝔄 l IH]; [done|]. destruct ovs as [o ovs].
      move: Hl=> /= /andb_True[H Hl]. rewrite (IH ovs Hl). f_equal. destruct o as [y|]; [|done].
      by rewrite /= (FIX _ y H). }
    clear FIX. apply union_fval_lift; rewrite length_plist_to_list.
    + rewrite length_union_lay; [by rewrite length_fmap|apply syn_mty_wf_list].
    + by rewrite length_fmap.
Qed.

(** ** Decoding tuples laid out by [seq_tuple] *)
Section decode_seq.
  Implicit Types bs : list (AbstractByte).

  Fixpoint decode_seq (ms : list mty) bs : option (list Value) :=
    match ms with
    | [] => Some []
    | m :: ms =>
        v ← decode_value m (take (mty_size m) bs);
        vs ← decode_seq ms (drop (mty_size m) bs); Some (v :: vs)
    end.

  Lemma decode_seq_tuple ms bs :
    decode_value (seq_tuple ms) bs =
    if decide (length bs = seq_size ms) then VTuple <$> decode_seq ms bs else None.
  Proof.
    rewrite /seq_tuple decode_value_tuple. case_decide as Hlen; [|done]. f_equal. clear Hlen.
    rewrite -{2}(drop_0 bs). generalize 0%nat as o. induction ms as [|m ms IH]; intros o; [done|].
    simpl. rewrite IH drop_drop. done.
  Qed.

  Lemma decode_zst bs : decode_value zst_mty bs = if decide (bs = []) then Some (VTuple []) else None.
  Proof.
    rewrite /zst_mty decode_value_tuple.
    destruct bs; simpl; [done|]. done.
  Qed.

  Lemma decode_value_length_None m bs :
    length bs ≠ mty_size m → decode_value m bs = None.
  Proof.
    intros Hlen. destruct (decode_value m bs) eqn:Hd; [|done].
    by apply decode_value_length in Hd.
  Qed.
End decode_seq.

(** [n] bytes of padding. *)
Lemma decode_pad n al (bs : list (AbstractByte)) :
  decode_value (MTuple [] n al) bs = if decide (length bs = n) then Some (VTuple []) else None.
Proof. rewrite decode_value_tuple. by case_decide. Qed.

(** The MiniRust value only depends on the abstracted value. *)
Lemma syn_abstract_val_eq 𝔄 x x' :
  @syn_abstract 𝔄 x = @syn_abstract 𝔄 x' → (@syn_val 𝔄 x = @syn_val 𝔄 x').
Proof.
  move: 𝔄 x x'. fix FIX 1. move=> 𝔄 x x' Hab. destruct 𝔄;
    try (clear FIX; done);
    try (clear FIX; simpl in Hab; subst; done).
  - inversion Hab as [[Ha Hb]]. simpl. rewrite Ha (syn_abstract_pmeta _ _ Hb). clear FIX. trivial.
  - destruct x as [[[[[[? ?] ?] ?] ?] ?] ?].
    destruct x' as [[[[[[? ?] ?] ?] ?] ?] ?].
    simpl in Hab. injection Hab as <- <- Hx <-. clear FIX. simpl. by rewrite (syn_abstract_pmeta _ _ Hx).
  - simpl. f_equal. f_equal. induction l; first by (clear FIX; destruct x, x'; trivial).
    destruct x as [x xl]. destruct x' as [x' xl'].
    simpl. inversion Hab. f_equal.
      * apply FIX. clear FIX. trivial.
      * apply IHl. clear FIX. trivial.
  - assert (∀ (i: fin (length l)) (x1 x2 : ~~ (l !!ₗ i)),
        syn_abstract x1 = syn_abstract x2 → syn_val x1 = syn_val x2
    ) as Hall.
    {
       clear Hab. clear x. clear x'. induction l as [|𝔄0 𝔄l].
        - clear FIX. intros i. inversion i.
        - intros i. dependent destruction i. + apply FIX. + apply IH𝔄l.
    }
    clear FIX.
    simpl. simpl in Hab. rename Hab into Ha.
    replace x with (of_xsum (to_xsum x)) in Ha; last by rewrite semi_iso'.
    replace x' with (of_xsum (to_xsum x')) in Ha; last by rewrite semi_iso'.
    replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
    replace x' with (of_xsum (to_xsum x')); last by rewrite semi_iso'.
    destruct (to_xsum x). destruct (to_xsum x'). simpl in Ha.
    do 2 (rewrite psum_map1_pinj in Ha).
    destruct (pinj_inj _ _ _ _ Ha) as [Hb Hc]. subst i1.
    have Hd := JMeq_eq Hc.
    have He := Hall _ _ _ Hd.
    simpl. do 2 (rewrite psum_map1_pinj). do 2 (rewrite to_xsum_pinj).
    rewrite He. trivial.
  - destruct x as [cs os], x' as [cs' os']. simpl in Hab |- *. injection Hab as <- Hos.
    destruct (mapM _ cs) as [ds|]; simpl; [|done]. f_equal.
    revert os os' Hos. induction l as [|𝔄0 l IH]; intros os os' Hos; [done|].
    destruct os as [o os], os' as [o' os']. simpl in Hos |- *. injection Hos as Ho Hos.
    f_equal; [|by apply IH].
    destruct o as [y|], o' as [y'|]; try discriminate; [|done]. injection Ho as Ho.
    by rewrite (FIX _ y y' Ho).
  - clear FIX. destruct x as [[l bs] v], x' as [[l' bs'] v']. simpl in Hab |- *.
    injection Hab as <- _ Hv. by rewrite (syn_abstract_pmeta _ _ Hv).
  - inversion Hab as [[Ha Hb]]. simpl. rewrite Ha (syn_abstract_pmeta _ _ Hb). clear FIX. trivial.
Qed.

(** So does the fancy value. *)
Lemma syn_abstract_fval_eq 𝔄 x x' :
  @syn_abstract 𝔄 x = @syn_abstract 𝔄 x' → (@syn_fval 𝔄 x = @syn_fval 𝔄 x').
Proof.
  move: 𝔄 x x'. fix FIX 1. move=> 𝔄 x x' Hab. destruct 𝔄;
    try (clear FIX; match goal with |- @syn_fval ?A _ = _ =>
      change (fv_lift <$> @syn_val A x = fv_lift <$> @syn_val A x') end;
      by rewrite (syn_abstract_val_eq _ _ _ Hab)).
  - clear FIX. simpl in Hab. by subst.
  - clear FIX. simpl in Hab. by subst.
  - cbn [syn_fval]. rewrite (syn_abstract_pmeta _ _ Hab). f_equal. f_equal.
    induction l; first by (clear FIX; destruct x, x'; trivial).
    destruct x as [x xl]. destruct x' as [x' xl'].
    simpl. inversion Hab. f_equal.
      * apply FIX. clear FIX. trivial.
      * apply IHl. clear FIX. trivial.
  - assert (∀ (i: fin (length l)) (x1 x2 : ~~ (l !!ₗ i)),
        syn_abstract x1 = syn_abstract x2 → syn_fval x1 = syn_fval x2
    ) as Hall.
    {
       clear Hab. clear x. clear x'. induction l as [|𝔄0 𝔄l].
        - clear FIX. intros i. inversion i.
        - intros i. dependent destruction i. + apply FIX. + apply IH𝔄l.
    }
    clear FIX.
    simpl. simpl in Hab. rename Hab into Ha.
    replace x with (of_xsum (to_xsum x)) in Ha; last by rewrite semi_iso'.
    replace x' with (of_xsum (to_xsum x')) in Ha; last by rewrite semi_iso'.
    replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
    replace x' with (of_xsum (to_xsum x')); last by rewrite semi_iso'.
    destruct (to_xsum x). destruct (to_xsum x'). simpl in Ha.
    do 2 (rewrite psum_map1_pinj in Ha).
    destruct (pinj_inj _ _ _ _ Ha) as [Hb Hc]. subst i1.
    have Hd := JMeq_eq Hc.
    have He := Hall _ _ _ Hd.
    simpl. do 2 (rewrite psum_map1_pinj). do 2 (rewrite to_xsum_pinj).
    rewrite He. trivial.
  - simpl. simpl in Hab. f_equal. revert x' Hab.
    induction x as [|y x IH]; intros [|y' x'] Hab; try discriminate; [done|].
    simpl in Hab. injection Hab as Hy Hx. simpl. rewrite (FIX _ y y' Hy).
    destruct (syn_fval y'); [|done]. simpl. by rewrite (IH x' Hx).
  - destruct x as [cs os], x' as [cs' os']. simpl in Hab |- *. injection Hab as <- Hos.
    f_equal. revert os os' Hos. induction l as [|𝔄0 l IH]; intros os os' Hos; [done|].
    destruct os as [o os], os' as [o' os']. simpl in Hos |- *. injection Hos as Ho Hos.
    f_equal; [|by apply IH].
    destruct o as [y|], o' as [y'|]; try discriminate; [|done]. injection Ho as Ho.
    by rewrite (FIX _ y y' Ho).
  - clear FIX. simpl in Hab. injection Hab as Heq _. simpl. by rewrite Heq.
Qed.

Record syn_type_morphism (𝔄 𝔅 : syn_type) := {
    syn_type_morphism_fn : ~~𝔄 → ~~𝔅;
    syn_type_morphism_proph_fn : 𝔄 → 𝔅;
    syn_type_morphism_commutes : ∀ x π ,
        syn_type_morphism_proph_fn (@vπ 𝔄 x π) = @vπ 𝔅 (syn_type_morphism_fn x) π;
    syn_type_morphism_ξl : ∀ x , @ξl 𝔄 x = @ξl 𝔅 (syn_type_morphism_fn x);
}. 

Arguments syn_type_morphism_fn {_ _} _ _.
Arguments syn_type_morphism_proph_fn {_ _} _ _.

Infix "→ₛ" := (syn_type_morphism) (at level 50).
Infix "$ₛ" := (syn_type_morphism_proph_fn) (at level 50).
Infix "~~$ₛ" := (syn_type_morphism_fn) (at level 50).

Notation "!ₛ" := (syn_type_morphism_proph_fn) (at level 50).
Notation "~~!ₛ" := (syn_type_morphism_fn) (at level 50).

Program Definition idₛ {𝔄} : 𝔄 →ₛ 𝔄 := {|
  syn_type_morphism_fn := id;
  syn_type_morphism_proph_fn := id;
|}.
Next Obligation. done. Qed.
Next Obligation. done. Qed.

Program Definition composeₛ {𝔄 𝔅 ℭ} (g : 𝔅 →ₛ ℭ) (f : 𝔄 →ₛ 𝔅) : (𝔄 →ₛ ℭ) := {|
  syn_type_morphism_fn := (syn_type_morphism_fn g) ∘ (syn_type_morphism_fn f);
  syn_type_morphism_proph_fn := (syn_type_morphism_proph_fn g) ∘ (syn_type_morphism_proph_fn f)
|}.
Next Obligation.
  intros 𝔄 𝔅 ℭ f g x π. simpl.
  rewrite syn_type_morphism_commutes.
  rewrite syn_type_morphism_commutes. trivial.
Qed.
Next Obligation.
  intros. simpl. rewrite (syn_type_morphism_ξl _ _ f). by rewrite (syn_type_morphism_ξl _ _ g).
Qed.

Program Definition at_thin_ptr_mapₛ {𝔄 𝔄'} (f : 𝔄 →ₛ 𝔄') : ((at_thin_ptrₛ 𝔄) →ₛ (at_thin_ptrₛ 𝔄')) := {|
  syn_type_morphism_fn :=       λ (x : ~~ (at_thin_ptrₛ 𝔄)), match x with (l, v) => (l, (~~!ₛ f) v) : (~~ (at_thin_ptrₛ 𝔄')) end ;
  syn_type_morphism_proph_fn := λ (x : (at_thin_ptrₛ 𝔄)), match x with (l, v) => (l, (!ₛ f) v) : ((at_thin_ptrₛ 𝔄')) end ;
|}.
Next Obligation.
  intros 𝔄 𝔄' f x π. simpl.
  rewrite syn_type_morphism_commutes. destruct x. done.
Qed.
Next Obligation.
  intros. simpl. rewrite (syn_type_morphism_ξl _ _ f). destruct x; trivial.
Qed.

(** The map of the pointee of a box; the location and the bytes are kept. *)
Program Definition box_mapₛ {𝔄 𝔄'} (f : 𝔄 →ₛ 𝔄') : (boxₛ 𝔄 →ₛ boxₛ 𝔄') := {|
  syn_type_morphism_fn := λ (x : ~~ (boxₛ 𝔄)), (x.1, (~~!ₛ f) x.2) : ~~ (boxₛ 𝔄') ;
  syn_type_morphism_proph_fn := λ (x : boxₛ 𝔄), (x.1, (!ₛ f) x.2) : boxₛ 𝔄' ;
|}.
Next Obligation. intros 𝔄 𝔄' f x π. simpl. by rewrite syn_type_morphism_commutes. Qed.
Next Obligation. intros. simpl. by rewrite (syn_type_morphism_ξl _ _ f). Qed.

Program Definition tracked_mapₛ {𝔄 𝔄'} (f: 𝔄 →ₛ 𝔄') : (trackedₛ 𝔄 →ₛ trackedₛ 𝔄') := {|
  syn_type_morphism_fn := (λ x, (f ~~$ₛ x)) ;
  syn_type_morphism_proph_fn := (λ x, (f $ₛ x)) ;
|}.
Next Obligation. intros. simpl. by rewrite syn_type_morphism_commutes. Qed.
Next Obligation. intros. simpl. by rewrite <- syn_type_morphism_ξl. Qed.

Program Definition pair_with_thin_ptrₛ {𝔄} (l: thin_ptr) : 𝔄 →ₛ (at_thin_ptrₛ 𝔄) := {|
  syn_type_morphism_fn := (λ x, (l, x)) ;
  syn_type_morphism_proph_fn := (λ x, (l, x)) ;
|}.
Next Obligation. intros 𝔄 x π. done. Qed.
Next Obligation. intros. done. Qed.

Program Definition cons_prodₛ {𝔄 𝔄l 𝔅 𝔅l} (f: 𝔄 →ₛ 𝔅) (fl: Π! 𝔄l →ₛ Π! 𝔅l)
      : (Π! (𝔄 :: 𝔄l) →ₛ Π! (𝔅 :: 𝔅l)) := {|
    syn_type_morphism_fn := λ '(x -:: xl), (f ~~$ₛ x) -:: (fl ~~$ₛ xl) ;
    syn_type_morphism_proph_fn := λ '(x -:: xl), (f $ₛ x) -:: (fl $ₛ xl) ;
|}.
Next Obligation. 
  intros 𝔄 𝔄l 𝔅 𝔅l f fl [x xl] π. simpl. do 2 rewrite syn_type_morphism_commutes. trivial.
Qed.
Next Obligation. 
  intros 𝔄 𝔄l 𝔅 𝔅l f fl [x xl]. simpl.
    rewrite (syn_type_morphism_ξl _ _ f). by setoid_rewrite (syn_type_morphism_ξl _ _ fl).
Qed.

Fixpoint plist_mapₛ {𝔄l 𝔅l} :
  (plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) → (Π! 𝔄l →ₛ Π! 𝔅l) :=
  match 𝔄l, 𝔅l with
  | [], [] => λ _, idₛ
  | _::_, _::_ => λ '(f -:: fl'), cons_prodₛ f (plist_mapₛ fl')
  | _, _ => absurd
  end.

(** The field-wise maps of structs (at the same layout parameter). *)
Program Definition struct_consₛ {𝔄 𝔄l 𝔅 𝔅l} (L: struct_layout) (f: 𝔄 →ₛ 𝔅)
    (fl: structₛ L 𝔄l →ₛ structₛ L 𝔅l) : (structₛ L (𝔄 :: 𝔄l) →ₛ structₛ L (𝔅 :: 𝔅l)) := {|
    syn_type_morphism_fn := λ '(x -:: xl), (f ~~$ₛ x) -:: (fl ~~$ₛ xl) ;
    syn_type_morphism_proph_fn := λ '(x -:: xl), (f $ₛ x) -:: (fl $ₛ xl) ;
|}.
Next Obligation.
  intros 𝔄 𝔄l 𝔅 𝔅l L f fl [x xl] π. simpl. do 2 rewrite syn_type_morphism_commutes. trivial.
Qed.
Next Obligation.
  intros 𝔄 𝔄l 𝔅 𝔅l L f fl [x xl]. simpl.
    rewrite (syn_type_morphism_ξl _ _ f). by setoid_rewrite (syn_type_morphism_ξl _ _ fl).
Qed.

Fixpoint struct_mapₛ {𝔄l 𝔅l} (L: struct_layout) :
  (plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) → (structₛ L 𝔄l →ₛ structₛ L 𝔅l) :=
  match 𝔄l, 𝔅l with
  | [], [] => λ _, idₛ
  | _::_, _::_ => λ '(f -:: fl'), struct_consₛ L f (struct_mapₛ L fl')
  | _, _ => absurd
  end.

(** A struct seen at another layout parameter (the identity on the values; it preserves
    the bytes when the layouts are equal, [syn_bincl_struct_relay]). *)
Program Definition struct_relayₛ {𝔄l} (L L': struct_layout) : structₛ L 𝔄l →ₛ structₛ L' 𝔄l := {|
    syn_type_morphism_fn := id ;
    syn_type_morphism_proph_fn := id ;
|}.
Next Obligation. done. Qed.
Next Obligation. done. Qed.

Lemma extensₛ {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) (f': 𝔄 →ₛ 𝔅) :
  (!ₛ f) = (!ₛ f') →
  (~~!ₛ f) = (~~!ₛ f') →
  f = f'.
Proof.
  intros Ha Hb. destruct f, f'. simpl in Ha. simpl in Hb. 
  destruct Ha. destruct Hb.
  f_equal; repeat fun_ext_dep=> ?; apply Eqdep.EqdepTheory.UIP.
Qed.

Program Definition psum_mapₛ {𝔄l 𝔅l} (fl : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) : ((xsumₛ 𝔄l) →ₛ (xsumₛ 𝔅l)) := {|
  syn_type_morphism_fn := psum_map (p2map (@syn_type_morphism_fn) fl) ;
  syn_type_morphism_proph_fn := psum_map (p2map (@syn_type_morphism_proph_fn) fl) ;
|}.
Next Obligation. induction 𝔄l; intros 𝔅l fl x π.
  - destruct 𝔅l; trivial. contradiction.
  - destruct 𝔅l; first by contradiction.
    simpl. simpl in IH𝔄l.
    destruct fl, x; trivial.
    + simpl. rewrite <- syn_type_morphism_commutes. trivial.
    + simpl. simpl in IH𝔄l. have j := IH𝔄l 𝔅l ptl p π. simpl in j.
      inversion j as [j1]. rewrite j1. trivial.
Qed.
Next Obligation. induction 𝔄l; intros 𝔅l fl x.
  - destruct 𝔅l; contradiction.
  - destruct 𝔅l; first by contradiction.
    simpl. simpl in IH𝔄l.
    destruct fl, x; trivial.
    + simpl. rewrite <- syn_type_morphism_ξl. trivial.
    + simpl. simpl in IH𝔄l. have j := IH𝔄l 𝔅l ptl p.
      destruct (to_xsum (psum_map1 (λ (A : syn_type) (x0 : ~~ A), ξl x0) p)).
      destruct (to_xsum (psum_map1 (λ (A : syn_type) (x0 : ~~ A), ξl x0)
           (psum_map (@syn_type_morphism_fn -2<$> ptl) p))).
      apply j.
Qed.

Infix "∘ₛ" := (composeₛ) (at level 50).

(** The variant-wise maps of enums (at the same layout parameter), as [psum_mapₛ]. *)
Program Definition enum_mapₛ {𝔄l 𝔅l} (EL: enum_layout) (fl : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l)
    : enumₛ EL 𝔄l →ₛ enumₛ EL 𝔅l := {|
  syn_type_morphism_fn := psum_map (p2map (@syn_type_morphism_fn) fl) ;
  syn_type_morphism_proph_fn := psum_map (p2map (@syn_type_morphism_proph_fn) fl) ;
|}.
Next Obligation. intros. exact (syn_type_morphism_commutes _ _ (psum_mapₛ fl) x π). Qed.
Next Obligation. intros. exact (syn_type_morphism_ξl _ _ (psum_mapₛ fl) x). Qed.

(** An enum seen at another layout parameter (the identity on the values). *)
Program Definition enum_relayₛ {𝔄l} (EL EL': enum_layout) : enumₛ EL 𝔄l →ₛ enumₛ EL' 𝔄l := {|
    syn_type_morphism_fn := id ;
    syn_type_morphism_proph_fn := id ;
|}.
Next Obligation. done. Qed.
Next Obligation. done. Qed.

(** The field-wise maps of unions (at the same layout parameter): the chunks are unchanged,
    and each [Some] entry is mapped by the map of its field. *)
Definition popt_map {𝔄l 𝔅l} (fl : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l)
    : plist (λ 𝔄, option (~~𝔄)) 𝔄l → plist (λ 𝔅, option (~~𝔅)) 𝔅l :=
  plist_map_with (F:=λ 𝔄, option (~~𝔄)) (λ _ _ f, option_map (syn_type_morphism_fn f)) fl.
Definition popt_map_proph {𝔄l 𝔅l} (fl : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l)
    : plist (λ 𝔄, option (proph_interp_of_syn_type 𝔄)) 𝔄l →
      plist (λ 𝔅, option (proph_interp_of_syn_type 𝔅)) 𝔅l :=
  plist_map_with (F:=λ 𝔄, option (proph_interp_of_syn_type 𝔄))
    (λ _ _ f, option_map (syn_type_morphism_proph_fn f)) fl.

Program Definition union_mapₛ {𝔄l 𝔅l} (UL: union_layout) (fl : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l)
    : unionₛ UL 𝔄l →ₛ unionₛ UL 𝔅l := {|
  syn_type_morphism_fn := λ x, (x.1, popt_map fl x.2) ;
  syn_type_morphism_proph_fn := λ x, (x.1, popt_map_proph fl x.2) ;
|}.
Next Obligation.
  intros 𝔄l 𝔅l UL fl [cs os] π. simpl. f_equal. clear cs.
  induction 𝔄l as [|𝔄 𝔄l IH] in 𝔅l, fl, os |- *; destruct 𝔅l as [|𝔅 𝔅l]; try by destruct fl.
  destruct fl as [f fl], os as [o os]. rewrite /popt_map_proph /popt_map /=. f_equal; [|apply IH].
  destruct o; [|done]. simpl. by rewrite syn_type_morphism_commutes.
Qed.
Next Obligation.
  intros 𝔄l 𝔅l UL fl [cs os]. simpl. clear cs.
  induction 𝔄l as [|𝔄 𝔄l IH] in 𝔅l, fl, os |- *; destruct 𝔅l as [|𝔅 𝔅l]; try by destruct fl.
  destruct fl as [f fl], os as [o os]. rewrite /popt_map /=. f_equal; [|apply IH].
  destruct o; [|done]. simpl. apply syn_type_morphism_ξl.
Qed.

(** ** The layout of the cells of a fancy value

[mcells m fv]: the cells embedded in [fv] at the MiniRust type [m], with their offsets and
their MiniRust types (following the structure of [m], as [gcells]). *)
Definition mshift (o : nat) (cl : list (nat * positive * mty)) : list (nat * positive * mty) :=
  (λ c, ((o + c.1.1)%nat, c.1.2, c.2)) <$> cl.

Fixpoint mcells (m : mty) (fv : FValue) {struct fv} : list (nat * positive * mty) :=
  match fv with
  | FVCell g => [(0%nat, g, m)]
  | FVTuple fvs =>
      match m with
      | MTuple fs _ _ =>
          (fix go (k : nat) (fvs : list FValue) : list (nat * positive * mty) :=
             match fvs with
             | [] => []
             | fv :: fvs =>
                 match fs !! k with Some (o, fm) => mshift o (mcells fm fv) | None => [] end ++
                 go (S k) fvs
             end) 0%nat fvs
      | _ => []
      end
  | FVVariant t d =>
      match m with
      | MEnum vars _ _ _ =>
          match vars !! Z.to_nat t with
          | Some (vm, o, _) => mshift o (mcells vm d) | None => []
          end
      | _ => []
      end
  | FVUnion _ ces =>
      match m with
      | MUnion fs _ _ _ =>
          (fix go (ces : list (nat * FValue)) : list (nat * positive * mty) :=
             match ces with
             | [] => []
             | (k, fv) :: ces =>
                 match fs !! k with Some (o, fm) => mshift o (mcells fm fv) | None => [] end ++ go ces
             end) ces
      | _ => []
      end
  | _ => []
  end.

Lemma mshift_0 cl : mshift 0 cl = cl.
Proof. rewrite /mshift -{2}(list_fmap_id cl). apply list_fmap_ext=> ? [[??]?] _. done. Qed.

Lemma mshift_mshift o o' cl : mshift o (mshift o' cl) = mshift (o + o') cl.
Proof.
  rewrite /mshift -list_fmap_compose. apply list_fmap_ext=> ? [[??]?] _ /=. f_equal. f_equal. lia.
Qed.

Lemma mshift_app o cl1 cl2 : mshift o (cl1 ++ cl2) = mshift o cl1 ++ mshift o cl2.
Proof. by rewrite /mshift fmap_app. Qed.

Lemma mcells_tuple fs sz al fvs :
  mcells (MTuple fs sz al) (FVTuple fvs) =
  concat (imap (λ k fv, match fs !! k with Some (o, fm) => mshift o (mcells fm fv) | None => [] end) fvs).
Proof.
  assert (∀ k1, (fix go (k : nat) (fvs : list FValue) : list (nat * positive * mty) :=
             match fvs with
             | [] => []
             | fv :: fvs =>
                 match fs !! k with Some (o, fm) => mshift o (mcells fm fv) | None => [] end ++
                 go (S k) fvs
             end) k1 fvs =
    concat (imap (λ k fv, match fs !! (k1 + k)%nat with
      Some (o, fm) => mshift o (mcells fm fv) | None => [] end) fvs)) as Hgo.
  { induction fvs as [|fv fvs IH]; intros k1; simpl; [done|].
    rewrite Nat.add_0_r IH. do 2 f_equal. apply imap_ext=> ? ? _ /=. by rewrite Nat.add_succ_r. }
  exact (Hgo 0%nat).
Qed.

Lemma mcells_enum vars dc sz al t d :
  mcells (MEnum vars dc sz al) (FVVariant t d) =
  match vars !! Z.to_nat t with Some (vm, o, _) => mshift o (mcells vm d) | None => [] end.
Proof. done. Qed.

Lemma mcells_union fs chs sz al cs ces :
  mcells (MUnion fs chs sz al) (FVUnion cs ces) =
  concat ((λ e, match fs !! e.1 with Some (o, fm) => mshift o (mcells fm e.2) | None => [] end) <$> ces).
Proof. induction ces as [|[k fv] ces IH]; [done|]. by rewrite /= -IH. Qed.

Lemma concat_imap_nil {A B} (h : nat → A → list B) (xs : list A) :
  (∀ k x, xs !! k = Some x → h k x = []) → concat (imap h xs) = [].
Proof.
  revert h. induction xs as [|x xs IH]; intros h Hh; [done|]. rewrite imap_cons /= Hh //.
  apply (IH (h ∘ S)). intros k y Hy. by apply (Hh (S k)).
Qed.

Lemma concat_imap_mshift {A} n (h : nat → A → list (nat * positive * mty)) (xs : list A) :
  concat (imap (λ k x, mshift n (h k x)) xs) = mshift n (concat (imap h xs)).
Proof.
  revert h. induction xs as [|x xs IH]; intros h; [done|]. rewrite !imap_cons /= mshift_app.
  f_equal. apply (IH (h ∘ S)).
Qed.

Lemma mcells_lift m v : mcells m (fv_lift v) = [].
Proof.
  revert m. induction v as [z|b|lp|lp pm|vs IH|t d IH|cs] using Value_ind'; intros m; try done; try (by destruct m).
  - destruct m as [| | |fs sz al| |]; try done. rewrite /fv_lift -/fv_lift mcells_tuple.
    apply concat_imap_nil=> k fv Hk. rewrite list_lookup_fmap in Hk.
    destruct (vs !! k) as [vk|] eqn:Hvk; [|done]. simpl in Hk. injection Hk as <-.
    destruct (fs !! k) as [[o fm]|]; [|done]. by rewrite (Forall_lookup_1 _ _ _ _ IH Hvk).
  - destruct m as [| | | |vars dc sz al|]; try done. rewrite /fv_lift -/fv_lift mcells_enum.
    destruct (vars !! _) as [[[??]?]|]; [by rewrite IH|done].
Qed.

(** The cells of a tuple laid out in sequence ([seq_tuple]), field by field. *)
Lemma layout_fields_shift0 o ms : layout_fields o ms = (λ f, ((o + f.1)%nat, f.2)) <$> layout_fields 0 ms.
Proof.
  revert o. induction ms as [|m ms IH]; intros o; [done|]. simpl. f_equal; [by rewrite Nat.add_0_r|].
  rewrite (IH (o + mty_size m)%nat) (IH (0 + mty_size m)%nat).
  change (list_fmap _ _ ?f ?l) with (fmap f l). rewrite -list_fmap_compose.
  apply list_fmap_ext=> ? [??] _ /=. f_equal. lia.
Qed.

Lemma mcells_seq_tuple_cons m ms fv fvs :
  mcells (seq_tuple (m :: ms)) (FVTuple (fv :: fvs)) =
  mcells m fv ++ mshift (mty_size m) (mcells (seq_tuple ms) (FVTuple fvs)).
Proof.
  rewrite /seq_tuple !mcells_tuple imap_cons /= mshift_0. f_equal.
  rewrite -concat_imap_mshift. f_equal. apply imap_ext=> k fvk _.
  rewrite /= layout_fields_shift0 list_lookup_fmap.
  destruct (layout_fields 0 ms !! k) as [[o fm]|]; simpl; [|done].
  by rewrite mshift_mshift.
Qed.

Lemma mcells_seq_tuple_nil fvs : mcells (seq_tuple []) (FVTuple fvs) = [].
Proof. rewrite /seq_tuple mcells_tuple /=. by apply concat_imap_nil. Qed.

(** ** Byte-preserving maps *)

(** [syn_fbytes R x fbs]: the fancy bytes [fbs] represent the value [x] of the syntactic
    type [𝔄] (so [ty_fbytes R ty x fbs ↔ syn_fbytes R x fbs], [typing/bytes_layout.v]). *)
Definition syn_fbytes {𝔄} (R: gmap positive (mty * list positive)) (x: ~~𝔄)
    (fbs: list (positive + abyte)) : Prop :=
  length fbs = syn_bsize 𝔄 ∧ ∃ fv, syn_fval x = Some fv ∧ frepr R (syn_mty 𝔄) fbs fv.

(** The fancy bytes of a value depend only on the metadata of its type and on its fancy
    value. *)
Lemma syn_fbytes_meta_eq {𝔄 𝔅} R (x: ~~𝔄) (y: ~~𝔅) fbs :
  syn_meta 𝔄 = syn_meta 𝔅 → syn_fval x = syn_fval y → syn_fbytes R x fbs ↔ syn_fbytes R y fbs.
Proof. intros Hm Hf. by rewrite /syn_fbytes /syn_bsize /syn_mty Hm Hf. Qed.

(** No fancy bytes represent a value of an unsized type (in a well-formed registry, or
    for a type other than an unsized cell). *)
Lemma syn_fbytes_unsized {𝔄} R (x: ~~𝔄) fbs :
  ¬ syn_sized 𝔄 → reg_wf R ∨ (∀ lm, 𝔄 ≠ pcellₛ lm) → ¬ syn_fbytes R x fbs.
Proof.
  intros Hs HR (_ & fv & Hfv & Hrep). destruct (syn_mty_unsized _ Hs) as [a Ha].
  rewrite Ha in Hrep. destruct HR as [HR|HR]; [by eapply frepr_never_false|].
  apply frepr_never in Hrep as [g ->]. destruct (syn_fval_unsized _ _ Hs Hfv) as [m ->].
  by apply (HR m).
Qed.

(** ** The cell region of a syntactic type

[syn_cells 𝔄]: the byte ranges [(offset, length)] of the cells ([pcellₛ]) that the values
of [𝔄] embed, in the bytes of [syn_mty 𝔄]: empty for the primitive types and the pointers,
the whole value for [pcellₛ], the regions of the fields at their offsets for a struct, and
the union of the regions of the payloads at their offsets for an enum. Outside it, the
fancy bytes of a value are plain ([syn_fbytes_plain]). (Like [syn_nocell], a cell under
another type constructor is not part of the MiniRust value.) *)
Definition syn_cells (𝔄: syn_type) : cell_region := lm_cells (syn_meta 𝔄).
Arguments syn_cells !_ /.

(** [simpl] shows the projections of the metadata of the components of a struct or an
    enum as [lm_mty (syn_meta 𝔄)] (and [(λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l]);
    [fold_syn_meta] folds them back into [syn_mty 𝔄] (and [syn_mty <$> 𝔄l]), and so for
    the cells and the possible bytes. *)
Ltac fold_syn_meta :=
  fold syn_mty syn_cells syn_pbytes in *;
  repeat match goal with
  | H : context [lm_mty (syn_meta ?A)] |- _ => change (lm_mty (syn_meta A)) with (syn_mty A) in H
  | H : context [lm_cells (syn_meta ?A)] |- _ => change (lm_cells (syn_meta A)) with (syn_cells A) in H
  | H : context [lm_pbytes (syn_meta ?A)] |- _ => change (lm_pbytes (syn_meta A)) with (syn_pbytes A) in H
  | |- context [lm_mty (syn_meta ?A)] => change (lm_mty (syn_meta A)) with (syn_mty A)
  | |- context [lm_cells (syn_meta ?A)] => change (lm_cells (syn_meta A)) with (syn_cells A)
  | |- context [lm_pbytes (syn_meta ?A)] => change (lm_pbytes (syn_meta A)) with (syn_pbytes A)
  end.


(** The position [i] is in the region [r]. *)
Definition in_cells (r : cell_region) (i : nat) : Prop :=
  Exists (λ c, (c.1 ≤ i < c.1 + c.2)%nat) r.
Global Instance in_cells_dec r i : Decision (in_cells r i).
Proof. rewrite /in_cells. apply _. Defined.

Lemma in_cells_shift o r i : in_cells (cells_shift o r) i ↔ (o ≤ i)%nat ∧ in_cells r (i - o).
Proof.
  rewrite /in_cells /cells_shift Exists_fmap !Exists_exists /=. split.
  - intros (c & Hc & ?). split; [lia|]. exists c. split; [done|lia].
  - intros [? (c & Hc & ?)]. exists c. split; [done|lia].
Qed.

Lemma in_cells_concat rs i : in_cells (concat rs) i ↔ Exists (λ r, in_cells r i) rs.
Proof.
  rewrite /in_cells. induction rs as [|r rs IH]; simpl; [split; inversion 1|].
  by rewrite Exists_app Exists_cons IH.
Qed.

Lemma in_cells_zip_with {A B} (g : A → B → cell_region) xs ys k x y i :
  xs !! k = Some x → ys !! k = Some y → in_cells (g x y) i →
  in_cells (concat (zip_with g xs ys)) i.
Proof.
  intros Hx Hy Hi. apply in_cells_concat, Exists_exists. exists (g x y). split; [|done].
  apply elem_of_list_lookup. exists k. by rewrite lookup_zip_with Hx Hy.
Qed.

Lemma concat_zip_with_nil {A} (g : A → cell_region → cell_region) xs rs :
  (∀ x, g x [] = []) → Forall (λ r, r = []) rs → concat (zip_with g xs rs) = [].
Proof.
  intros Hg Hrs. revert xs. induction Hrs as [|r rs -> _ IH]; intros [|x xs]; [done..|].
  by rewrite /= Hg IH.
Qed.

(** A type without cells has an empty cell region. *)
Lemma syn_cells_nocell 𝔄 : syn_nocell 𝔄 → syn_cells 𝔄 = [].
Proof.
  move: 𝔄. fix FIX 1. move=> 𝔄. destruct 𝔄; simpl; try (clear FIX; done);
    try (clear FIX; rename select wf_ulm into lm; rewrite -(wf_ulm_uninit lm);
      by destruct (proj1_sig lm)).
  - intros Hl.
    assert (Forall (λ r, r = []) ((λ 𝔄, lm_cells (syn_meta 𝔄)) <$> l)) as Hc.
    { induction l as [|𝔄 l IH]; [constructor|]. move: Hl=> /= /andb_True[H Hl].
      constructor; [by apply FIX|by apply IH]. }
    clear FIX. destruct b.
    + rewrite /gtail_meta. destruct (last _) as [[]|]; try done; try (cbn [lm_hasdyn]; by case_match).
      unfold struct_meta; cbn [lm_cells sm_cells]. rewrite /struct_mty /sl_mty /=.
      apply concat_zip_with_nil; [done|]. by rewrite -list_fmap_compose.
      unfold struct_meta; cbn [lm_cells sm_cells]. rewrite /struct_mty /sl_mty /=. by apply concat_zip_with_nil.
    + rewrite /struct_mty /sl_mty /=. by apply concat_zip_with_nil.
  - intros Hl. rewrite /enum_mty /el_mty /=. apply concat_zip_with_nil; [done|].
    induction l as [|𝔄 l IH]; [constructor|]. move: Hl=> /= /andb_True[H Hl].
    constructor; [by apply FIX|by apply IH].
  - intros Hl. apply concat_zip_with_nil; [done|].
    induction l as [|𝔄 l IH]; [constructor|]. move: Hl=> /= /andb_True[H Hl].
    constructor; [by apply FIX|by apply IH].
Qed.

(** ** The effective layout of a union: offsets and fields *)
(** The offset of field [i] in the effective layout. *)
Definition union_offset (UL: union_layout) (𝔄l: syn_typel) (i: nat) : nat :=
  nth i (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) 0%nat.

(** The chunks of the union value of field [i] with value [a] (MiniRust's [ValueExpr::Union]:
    the encoding of the value at the offset of the field over [Uninit], at the union type),
    as fancy bytes. *)
Definition ucanon (UL: union_layout) (𝔄l: syn_typel) (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i))
    : list (list fbyte) :=
  match syn_val a with
  | Some v => map (map inr) (union_chunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks)
      (list_inserts (union_offset UL 𝔄l i) (encode_value (syn_mty (𝔄l !!ₗ i)) v)
        (replicate (union_lay UL (syn_mty <$> 𝔄l)).(ul_size) Uninit)))
  | None => []
  end.

Lemma syn_mty_union UL 𝔄l :
  syn_mty (unionₛ UL 𝔄l) = MUnion (zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l))
    (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks) (union_lay UL (syn_mty <$> 𝔄l)).(ul_size)
    (union_lay UL (syn_mty <$> 𝔄l)).(ul_align).
Proof. done. Qed.

Lemma union_lay_offsets_lookup UL 𝔄l (i: fin (length 𝔄l)) :
  (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) !! fin_to_nat i = Some (union_offset UL 𝔄l i).
Proof.
  rewrite /union_offset.
  destruct (lookup_lt_is_Some_2 (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) i) as [o Ho].
  { rewrite length_union_lay; [|apply syn_mty_wf_list]. rewrite length_fmap. apply fin_to_nat_lt. }
  rewrite Ho. by erewrite nth_lookup_Some.
Qed.

Lemma union_fields_lookup UL 𝔄l (i: fin (length 𝔄l)) :
  zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l) !! fin_to_nat i =
    Some (union_offset UL 𝔄l i, syn_mty (𝔄l !!ₗ i)).
Proof.
  rewrite lookup_zip_with union_lay_offsets_lookup /= list_lookup_fmap llookup_lookup //.
Qed.

Section syn_cells_plain.
  Implicit Types (R : gmap positive (mty * list positive)).

  (** [cells_plain R 𝔄 fv]: the fancy bytes of [fv] at [𝔄] are plain outside the cell
      region of [𝔄]. *)
  Definition cells_plain R 𝔄 (fv : FValue) : Prop :=
    ∀ fbs i fb, length fbs = syn_bsize 𝔄 → frepr R (syn_mty 𝔄) fbs fv → fbs !! i = Some fb →
      ¬ in_cells (syn_cells 𝔄) i → is_plain fb.

  Lemma cells_plain_dyn R 𝔄 vtable m fv : cells_plain R 𝔄 (FVDyn vtable m fv).
  Proof. intros fbs i fb _ Hrep. by apply frepr_nodyn in Hrep. Qed.

  (** The contents of a value tagged as a trait object are not represented. *)
  Lemma cells_plain_top R 𝔄 (x: ~~𝔄) fv :
    reg_wf R → syn_fval x = Some fv → cells_plain R 𝔄 fv → cells_plain R 𝔄 (fv_top fv).
  Proof.
    intros HR Hx Hc. destruct (syn_fval_top_or x fv Hx) as [->|Hk]; [done|].
    intros fbs i fb _ Hrep. exfalso. rewrite syn_kind_pmeta in Hk.
    destruct (syn_mty_unsized 𝔄) as [a Ha]. { intros Hs. by rewrite syn_kind_sized in Hk. }
    rewrite Ha in Hrep. by eapply frepr_never_false.
  Qed.

  Lemma cells_plain_tag R 𝔄 pm fv : cells_plain R 𝔄 fv → cells_plain R 𝔄 (fv_tag pm fv).
  Proof. destruct pm; [done|done|intros _; apply cells_plain_dyn]. Qed.

  Lemma cells_plain_lift R 𝔄 v : cells_plain R 𝔄 (fv_lift v).
  Proof.
    intros fbs i fb _ Hrep Hi _. apply (frepr_plain_of_nocells _ _ _ _ Hrep (fv_cells_lift v)).
    by eapply elem_of_list_lookup_2.
  Qed.

  Lemma length_list_slice_le {A} o n (l : list A) :
    (o + n ≤ length l)%nat → length (list_slice o n l) = n.
  Proof. intros. rewrite /list_slice length_take length_drop. lia. Qed.

  Lemma struct_cells_plain R L 𝔄l fvs :
    Forall2 (cells_plain R) 𝔄l fvs → cells_plain R (structₛ L 𝔄l) (FVTuple fvs).
  Proof.
    intros Hall fbs i fb Hlen Hrep Hi Hnc.
    have Hwf := syn_mty_wf (structₛ L 𝔄l).
    move: Hlen Hrep Hnc Hwf. rewrite /syn_bsize /= /struct_mty /sl_mty /=. fold_syn_meta.
    set fs := zip _ _. intros Hlen Hrep Hnc Hwf.
    inversion Hrep as [|? bs v Hdec Hfbs Hv|? sz' al' ? ? Hl Hlf Hfs Hpad| |]; subst.
    - apply list_lookup_fmap_Some in Hi as (b & _ & ->). by eexists.
    - destruct (decide (in_field fs i)) as [(f & Hf & Hfi)|]; [|by eapply Hpad].
      apply elem_of_list_lookup in Hf as [k Hk].
      have Hk' := Hk. apply lookup_zip_with_Some in Hk' as (o & m & -> & Hko & Hkm).
      apply list_lookup_fmap_Some in Hkm as (𝔄k & Hk𝔄 & ->).
      destruct (Forall2_lookup_l _ _ _ _ _ Hall Hk𝔄) as (fvk & Hfvk & Hc).
      inversion Hwf as [| | |? ? ? _ Hbd _ _| |]; subst.
      have Hb := Forall_lookup_1 _ _ _ _ Hbd Hk. simpl in Hb, Hfi.
      apply (Hc (list_slice o (mty_size (syn_mty 𝔄k)) fbs) (i - o)%nat).
      + rewrite length_list_slice_le; [done|lia].
      + by apply (Hfs k (o, syn_mty 𝔄k) fvk).
      + rewrite lookup_list_slice decide_True; [|lia]. rewrite -Hi. f_equal. lia.
      + intros Hin. apply Hnc. eapply (in_cells_zip_with _ fs _ k);
          [done|by rewrite list_lookup_fmap Hk𝔄|]. apply in_cells_shift. simpl. split; [lia|done].
  Qed.

  Lemma enum_cells_plain R EL 𝔄l (k : fin (length 𝔄l)) w :
    cells_plain R (𝔄l !!ₗ k) w →
    cells_plain R (enumₛ EL 𝔄l) (FVVariant (Z.of_nat (fin_to_nat k)) w).
  Proof.
    intros Hc fbs i fb Hlen Hrep Hi Hnc.
    have Hwf := syn_mty_wf (enumₛ EL 𝔄l).
    move: Hlen Hrep Hnc Hwf. rewrite /syn_bsize /= /enum_mty /el_mty /=. fold_syn_meta.
    set vars := zip_with _ _ _. intros Hlen Hrep Hnc Hwf.
    inversion Hrep as [|? bs v Hdec Hfbs Hv| |? ? sz' al' ? t vm o tg w' Hl Hd Ht0 Hvm Hw Hpad|];
      subst.
    - apply list_lookup_fmap_Some in Hi as (b & _ & ->). by eexists.
    - rewrite Nat2Z.id in Hvm.
      have Hvm' := Hvm. rewrite /vars lookup_zip_with in Hvm'.
      apply bind_Some in Hvm' as (vm' & Hms & Hvm'). apply bind_Some in Hvm' as ([o' tg'] & Hv & ?).
      simplify_eq/=. rewrite list_lookup_fmap llookup_lookup in Hms. simplify_eq/=.
      destruct (decide (o ≤ i < o + mty_size (syn_mty (𝔄l !!ₗ k))))%nat; [|by eapply Hpad].
      inversion Hwf as [| | | |? ? ? ? [Hvb _] _ _|]; subst.
      have Hb := Forall_lookup_1 _ _ _ _ Hvb Hvm. simpl in Hb. fold_syn_meta.
      apply (Hc (list_slice o (mty_size (syn_mty (𝔄l !!ₗ k))) fbs) (i - o)%nat).
      + rewrite length_list_slice_le; [done|lia].
      + done.
      + rewrite lookup_list_slice decide_True; [|lia]. rewrite -Hi. f_equal. lia.
      + intros Hin. apply Hnc. eapply (in_cells_zip_with _ vars _ k);
          [done|by rewrite list_lookup_fmap llookup_lookup|]. apply in_cells_shift. simpl. split; [lia|done].
  Qed.

  Lemma union_cells_plain R UL 𝔄l cs ces :
    (∀ k e, ces !! k = Some e →
       ∃ i : fin (length 𝔄l), e.1 = fin_to_nat i ∧ cells_plain R (𝔄l !!ₗ i) e.2) →
    cells_plain R (unionₛ UL 𝔄l) (FVUnion cs ces).
  Proof.
    intros Hall fbs i fb Hlen Hrep Hi Hnc.
    have Hwf := syn_mty_wf (unionₛ UL 𝔄l). rewrite syn_mty_union in Hwf Hrep.
    apply mty_wf_union_inv in Hwf as ((Hbd & _) & _ & _).
    inversion Hrep as [|? bs v Hdec Hfbs Hv| | |? ? ? ? ? ? ufs Hl Hnd Hufs Hdisj Hce Hfs Hpad];
      subst.
    - apply list_lookup_fmap_Some in Hi as (b & _ & ->). by eexists.
    - destruct (decide (in_field ufs i)) as [(f & Hf & Hfi)|]; [|by eapply Hpad].
      apply elem_of_list_lookup in Hf as [j Hj].
      destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hj) as (e & He & Hef).
      destruct (Hall j e He) as (i0 & Hi0 & Hc).
      rewrite Hi0 union_fields_lookup in Hef. injection Hef as <-. simpl in Hfi.
      have Hb := Forall_lookup_1 _ _ _ _ Hbd (union_fields_lookup UL 𝔄l i0). simpl in Hb.
      apply (Hc (list_slice (union_offset UL 𝔄l i0) (syn_bsize (𝔄l !!ₗ i0)) fbs)
        (i - union_offset UL 𝔄l i0)%nat).
      + rewrite length_list_slice_le; [done|]. rewrite /syn_bsize. lia.
      + by apply (Hfs j e (union_offset UL 𝔄l i0, syn_mty (𝔄l !!ₗ i0))).
      + rewrite lookup_list_slice decide_True; [|rewrite /syn_bsize; lia]. rewrite -Hi. f_equal. lia.
      + intros Hin. apply Hnc. rewrite /syn_cells /=. fold_syn_meta.
        eapply (in_cells_zip_with _ _ _ i0);
          [apply union_lay_offsets_lookup|by rewrite list_lookup_fmap llookup_lookup|].
        apply in_cells_shift. split; [lia|done].
  Qed.

  Lemma syn_fval_cells_plain R 𝔄 (x : ~~𝔄) fv :
    reg_wf R → syn_fval x = Some fv → cells_plain R 𝔄 fv.
  Proof.
    intros HR. move: 𝔄 x fv. fix FIX 1. move=> 𝔄 x fv. destruct 𝔄;
      try (clear FIX; rewrite syn_fval_nocell; [|done];
        intros (v & _ & ->)%fmap_Some_1; by apply cells_plain_lift);
      try (clear FIX; simpl; intros [= <-]; first [by apply cells_plain_lift|by apply cells_plain_dyn
        |rewrite /ulm_fval; destruct (ulm_pmeta _ _); [apply cells_plain_lift..|apply cells_plain_dyn]]).
    - clear FIX. intros [= <-] fbs i fb Hlen Hrep Hi Hnc. exfalso.
      move: Hlen Hrep Hnc. rewrite /syn_bsize /syn_mty /syn_cells /= -wf_lm_cell.
      destruct (proj1_sig _); simpl; intros Hlen Hrep Hnc;
        [|by eapply frepr_never_false..].
      apply Hnc. apply lookup_lt_Some in Hi. rewrite Hlen in Hi.
      rewrite /in_cells /= Exists_cons /=. left. rewrite mty_size_erase in Hi. lia.
    - cbn [syn_fval]. intros (fvs & Hfvs & ->)%fmap_Some_1. cbv beta.
      assert (Forall2 (cells_plain R) l (fv_top <$> fvs)) as Hall.
      { apply mapM_Some in Hfvs.
        induction l as [|𝔄 l IH] in x, fvs, Hfvs |- *.
        + inversion Hfvs. constructor.
        + destruct x as [x0 xl]. simpl in Hfvs.
          inversion Hfvs as [|? fv0 ? fvs' Hx0 Hxl]; subst.
          constructor; [eapply cells_plain_top; [done|done|by apply (FIX _ x0)]|by eapply IH]. }
      clear FIX. apply cells_plain_tag. destruct b; [|by apply struct_cells_plain].
      destruct (decide (syn_sized (tstructₛ s l))) as [Hs|Hs].
      + destruct (syn_meta_tstruct_sized _ _ Hs) as [L' HL].
        intros fbs i fb. move: (struct_cells_plain R L' l _ Hall fbs i fb).
        rewrite /syn_bsize /syn_mty /syn_cells HL. done.
      + intros fbs i fb _ Hrep. exfalso. destruct (syn_mty_unsized _ Hs) as [a Ha].
        rewrite Ha in Hrep. by eapply frepr_never_false.
    - simpl. assert (∀ (i: fin (length l)) (x0 : ~~ (l !!ₗ i)) w,
        syn_fval x0 = Some w → cells_plain R (l !!ₗ i) w) as Hall.
      { clear x. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
        inv_fin i; [intros x0 w; by apply (FIX _ x0)|by apply IH]. }
      clear FIX.
      replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
      destruct (to_xsum x) as [i x0]. simpl. rewrite psum_map1_pinj to_xsum_pinj.
      intros (w & Hw & ->)%fmap_Some_1. apply enum_cells_plain. by eapply Hall.
    - clear FIX. simpl. intros (fvs & _ & ->)%fmap_Some_1 fbs i fb _ Hrep. exfalso.
      move: Hrep. rewrite /syn_mty /=. by destruct (syn_meta 𝔄); intros (g & ?)%frepr_never.
    - assert (∀ (i: fin (length l)) (y : ~~ (l !!ₗ i)) w,
        syn_fval y = Some w → cells_plain R (l !!ₗ i) w) as Hall.
      { clear x. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
        inv_fin i; [intros y w; by apply (FIX _ y)|by apply IH]. }
      clear FIX. destruct x as [cs ovs]. simpl. intros (ces & -> & Hces & _)%union_fval_spec.
      apply union_cells_plain. intros k e Hk.
      destruct (ucell_entries_spec _ _ Hces) as (H1 & _). destruct (H1 k e Hk) as (Hov & _).
      apply (plist_to_list_pmap_opt_Some (λ X (y : ~~X), syn_fval y)) in Hov
        as (i & Hi & y & Hy & Hfy).
      exists i. split; [done|]. by apply (Hall i y).
  Qed.
End syn_cells_plain.

(** The fancy bytes of a value are plain outside the cell region of its type. *)
Lemma syn_fbytes_plain {𝔄} R (x: ~~𝔄) fbs i fb : reg_wf R →
  syn_fbytes R x fbs → fbs !! i = Some fb → ¬ in_cells (syn_cells 𝔄) i → is_plain fb.
Proof. intros HR (Hlen & fv & Hx & Hrep). by eapply (syn_fval_cells_plain R 𝔄 x fv). Qed.

(** [syn_cells_pres f]: the map [f] preserves the layout of the cells of the values that
    have a representation ([mcells]: their offsets, ids and MiniRust types). *)
Definition syn_cells_pres {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : Prop :=
  ∀ x R fbs fv fv', syn_fbytes R x fbs → syn_fval x = Some fv → syn_fval (f ~~$ₛ x) = Some fv' →
    mcells (syn_mty 𝔄) fv = mcells (syn_mty 𝔅) fv'.

(** [syn_bincl f]: the map [f] preserves the byte representation: the sizes agree,
    fancy bytes represent [x] iff they represent [f x], the cells of [x] and [f x] are
    at the same offsets, and the alignments agree. A subtyping along [f] needs it, since
    the parents of a value (boxes, borrows) own its bytes and the move rights of its cells,
    and know that it is aligned; and the layout of a struct or enum depends on the sizes and
    the alignments of its fields ([struct_lay_layouts]), and for an enum on the valid
    reads of their possible bytes ([enum_lay_layouts]), which agree too. *)
Definition syn_bincl {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : Prop :=
  syn_bsize 𝔄 = syn_bsize 𝔅 ∧ (∀ x R fbs, syn_fbytes R x fbs ↔ syn_fbytes R (f ~~$ₛ x) fbs) ∧
  syn_cells_pres f ∧ syn_align 𝔄 = syn_align 𝔅 ∧ pb_read_eq (syn_pbytes 𝔄) (syn_pbytes 𝔅).

Lemma syn_bincl_id {𝔄} : syn_bincl (idₛ (𝔄:=𝔄)).
Proof.
  split; [done|]. split; [done|]. split; [|done].
  intros x R fbs fv fv' _ Hx Hx'. simpl in Hx'. rewrite Hx in Hx'. by injection Hx' as ->.
Qed.

(** The valid reads of the possible bytes agree (the layout of an enum depends on them,
    [enum_lay_layouts]). *)
Lemma syn_bincl_pbytes {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : syn_bincl f → pb_read_eq (syn_pbytes 𝔄) (syn_pbytes 𝔅).
Proof. by intros (_ & _ & _ & _ & ?). Qed.
Global Hint Resolve syn_bincl_id : core.

Lemma syn_bincl_align {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : syn_bincl f → syn_align 𝔄 = syn_align 𝔅.
Proof. by intros (_ & _ & _ & ? & _). Qed.

Lemma syn_bincl_compose {𝔄 𝔅 ℭ} (f: 𝔄 →ₛ 𝔅) (g: 𝔅 →ₛ ℭ) :
  syn_bincl f → syn_bincl g → syn_bincl (g ∘ₛ f).
Proof.
  intros [Hs [Hf [Hc [Ha Hv]]]] [Hs' [Hg [Hc' [Ha' Hv']]]]. split; [lia|].
  split; [intros; by rewrite Hf Hg|].
  split; [|split; [congruence|intros ??; by rewrite Hv Hv']].
  intros x R fbs fv fv'' Hb Hx Hx''. have Hb' := proj1 (Hf x R fbs) Hb.
  destruct Hb' as [Hl (fv' & Hx' & Hrep)].
  transitivity (mcells (syn_mty 𝔅) fv'); [by eapply Hc|].
  apply (Hc' (f ~~$ₛ x) R fbs); [by apply Hf|done..].
Qed.

(** A map between two syntactic types of the same MiniRust type and the same valid reads
    of their possible bytes that preserves the fancy value preserves the bytes (e.g. on
    pointers, on zero-sized types). *)
Lemma syn_bincl_same {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) :
  syn_mty 𝔄 = syn_mty 𝔅 → pb_read_eq (syn_pbytes 𝔄) (syn_pbytes 𝔅) →
  (∀ x, syn_fval (f ~~$ₛ x) = syn_fval x) → syn_bincl f.
Proof.
  intros Hm Hp Hv. split; [by rewrite /syn_bsize Hm|]. split.
  - intros x R fbs. by rewrite /syn_fbytes /syn_bsize Hm Hv.
  - split; [|split; [by rewrite /syn_align Hm|done]].
    intros x R fbs fv fv' _ Hx Hx'. rewrite Hv Hx in Hx'. injection Hx' as <-. by rewrite Hm.
Qed.

(** The inverse of a byte-preserving bijection preserves the bytes. *)
Lemma syn_bincl_inv {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) (g: 𝔅 →ₛ 𝔄) :
  (∀ y, f ~~$ₛ (g ~~$ₛ y) = y) → syn_bincl f → syn_bincl g.
Proof.
  intros Hfg [Hs [Hf [Hc [Ha Hv]]]]. split; [done|].
  split; [|split; [|split; [done|intros ??; by rewrite Hv]]].
  - intros y R fbs. by rewrite (Hf (g ~~$ₛ y)) Hfg.
  - intros y R fbs fv fv' Hb Hy Hy'. symmetry. apply (Hc (g ~~$ₛ y) R fbs); [|done|].
    + apply Hf. by rewrite Hfg.
    + by rewrite Hfg.
Qed.

(** [syn_bytes_pres f]: the plain bytes that decode to the MiniRust value of [x] at [𝔄]
    are exactly those that decode to the value of [f x] at [𝔅]. *)
Definition syn_bytes_pres {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : Prop :=
  ∀ (x: ~~𝔄) (bs: list abyte),
    decode_value (syn_mty 𝔄) bs = syn_val x ↔
    decode_value (syn_mty 𝔅) bs = syn_val (syn_type_morphism_fn f x).

(** An isomorphism of syntactic types. It preserves the byte representations: bytes that
    decode to the MiniRust value of [x] at [𝔄] are exactly those that decode to the value
    of [f x] at [𝔅] ([syn_iso_bytes]; the MiniRust types and values themselves may differ,
    e.g. [() * 𝔄] and [𝔄]), and so do the fancy bytes, with the cells at the same offsets
    ([syn_iso_bincl]; so the sizes agree, [syn_iso_bsize_eq]). Hence a subtyping along an
    isomorphism needs no extra hypothesis ([mod_ty_in], [eqtype_unfold]). The validity check
    ([check_value]) of a MiniRust value that agrees with the fancy value of [f x] at [𝔅]
    ([fv_agree]) follows from that of a value that agrees with the fancy value of [x] at [𝔄]
    ([syn_iso_check]), and
    [𝔅] has at least as many references whose check reads the referent
    ([syn_iso_nsafe]), so that [mod_ty] keeps the law [ty_check] of [typing/type.v]. *)
Class Isoₛ {𝔄 𝔅 : syn_type} (f : 𝔄 →ₛ 𝔅) (g : 𝔅 →ₛ 𝔄) := {
    syn_iso : Iso (syn_type_morphism_fn f) (syn_type_morphism_fn g) ;
    syn_iso_proph : Iso (syn_type_morphism_proph_fn f) (syn_type_morphism_proph_fn g) ;
    syn_iso_bytes : syn_bytes_pres f ;
    syn_iso_bincl : syn_bincl f ;
    (* An isomorphism keeps the trait-object metadata of a value. *)
    syn_iso_vtables x : syn_vtables (f ~~$ₛ x) = syn_vtables x ;
    syn_iso_check σ x fv' w :
      syn_fval (f ~~$ₛ x) = Some fv' → fv_agree (syn_mty 𝔅) fv' w →
      ∃ fv v, syn_fval x = Some fv ∧ fv_agree (syn_mty 𝔄) fv v ∧
        (check_value σ (syn_mty 𝔄) v → check_value σ (syn_mty 𝔅) w) ;
    syn_iso_nsafe : mty_nsafe (syn_mty 𝔄) ≤ mty_nsafe (syn_mty 𝔅) ;
}.
Global Existing Instance syn_iso.
Global Existing Instance syn_iso_proph.

Lemma syn_iso_bsize_eq {𝔄 𝔅} {f: 𝔄 →ₛ 𝔅} {g} `{!Isoₛ f g} : syn_bsize 𝔄 = syn_bsize 𝔅.
Proof. apply syn_iso_bincl. Qed.

Lemma syn_bincl_iso {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) g `{!Isoₛ f g} : syn_bincl g.
Proof. apply (syn_bincl_inv f g); [|apply syn_iso_bincl]. intros y. destruct Isoₛ0. by rewrite semi_iso'. Qed.

Global Instance isoₛ_id_id {𝔄} : @Isoₛ 𝔄 𝔄 idₛ idₛ.
Proof. split; try apply _; try done. intros σ x fv w ??. by exists fv, w. Qed.

Global Instance isoₛ_compose {𝔄 𝔅 ℭ} `{!@Isoₛ 𝔄 𝔅 f f'} `{!@Isoₛ 𝔅 ℭ g g'}
    : Isoₛ (g ∘ₛ f) (f' ∘ₛ g').
Proof.
  inversion H. inversion H0. split.
    - typeclasses eauto. - typeclasses eauto.
    - intros x bs. simpl. by rewrite syn_iso_bytes0 syn_iso_bytes1.
    - by apply syn_bincl_compose.
    - intros x. simpl. by rewrite syn_iso_vtables1 syn_iso_vtables0.
    - intros σ x fv'' w Hx Hw.
      destruct (syn_iso_check1 σ (f ~~$ₛ x) fv'' w Hx Hw) as (fv' & v' & Hx' & Hv' & Hc').
      destruct (syn_iso_check0 σ x fv' v' Hx' Hv') as (fv & v & ? & ? & Hc).
      exists fv, v. naive_solver.
    - by etrans.
Qed.

Lemma syn_iso_vtables_inv {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) g `{!Isoₛ f g} y : syn_vtables (g ~~$ₛ y) = syn_vtables y.
Proof. rewrite -{2}(semi_iso' (syn_type_morphism_fn g) (syn_type_morphism_fn f) y). by rewrite syn_iso_vtables. Qed.

(** A value with a MiniRust value has no cells: its fancy value is the MiniRust value. *)
Lemma syn_fval_val {𝔄} (x: ~~𝔄) v : syn_val x = Some v → syn_fval x = Some (fv_lift v).
Proof.
  move: 𝔄 x v. fix FIX 1. move=> 𝔄 x v. destruct 𝔄; simpl;
    try (clear FIX; intros H; first [by rewrite H|destruct x; by simplify_eq/=
      |case_decide; by simplify_eq/=|by simplify_eq/=]);
    try (clear FIX; rename select wf_ulm into lm; generalize (ulm_pmeta _ x);
      destruct (proj1_sig lm); simpl; intros; by simplify_eq/=).
  - clear FIX. rename select wf_ulm into lm. rewrite /ulm_fval.
    have Hk := pm_kind_ulm_pmeta (lm_kind (`lm)) x. revert Hk.
    generalize (ulm_pmeta (lm_kind (`lm)) x). destruct (proj1_sig lm); simpl; try done.
    intros [] [=]; by intros [= <-].
  - intros Hv. have Hk := syn_val_kind x _ Hv. simpl in Hk.
    apply fmap_Some_1 in Hv as (vs & Hvs & ->).
    assert (∀ vs, mapM id (plist_to_list (pmap (λ _ x0, syn_val x0) x)) = Some vs →
      mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) x)) = Some (map fv_lift vs)) as Hall.
    { clear Hk Hvs vs. induction l as [|𝔄 l IH]; intros vs.
      { simpl. by intros [= <-]. }
      destruct x as [x xl]. simpl.
      destruct (syn_val x) as [w|] eqn:Hw; [|done]. simpl.
      destruct (mapM id (plist_to_list (pmap (λ _ x0, syn_val x0) xl))) as [ws|] eqn:Hws;
        [|done].
      simpl. intros [= <-]. by rewrite (FIX _ _ _ Hw) (IH xl ws Hws). }
    clear FIX. rewrite (Hall vs Hvs) /= fv_tag_nvt // fv_top_map_lift //.
  - assert (∀ (i: fin (length l)) (x0 : ~~ (l !!ₗ i)) w,
      syn_val x0 = Some w → syn_fval x0 = Some (fv_lift w)) as Hall.
    { clear x. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      inv_fin i; [intros x0 w; by apply (FIX _ x0)|by apply IH]. }
    clear FIX.
    replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
    destruct (to_xsum x) as [i x0]. simpl. rewrite !psum_map1_pinj !to_xsum_pinj.
    intros (w & Hw & ->)%fmap_Some_1. by rewrite (Hall i x0 w Hw).
  - destruct x as [cs ovs]. cbn [syn_val syn_fval fst snd].
    intros (cs' & Hcs & Hu)%bind_Some.
    have Hsome : ∀ (i : fin (length l)) y, ovs -!! i = Some y → is_Some (syn_val y).
    { intros i y Hy. move: Hu. rewrite /union_val. destruct (_ && _) eqn:Hb; [|done]. intros _.
      apply andb_prop in Hb as [_ Hb].
      have Hin : (((union_offset u l i, syn_mty (l !!ₗ i)), Some (syn_val y)) ∈
        zip (zip (union_lay u (syn_mty <$> l)).(ul_offsets) (syn_mty <$> l))
          (plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_val y) | None => None end) ovs))).
      { apply elem_of_list_lookup. exists (fin_to_nat i).
        rewrite lookup_zip_with union_fields_lookup /= plist_to_list_pmap_lookup Hy //. }
      apply elem_of_list_In in Hin. have := proj1 (forallb_forall _ _) Hb _ Hin. simpl.
      destruct (syn_val y); [by eexists|done]. }
    assert (∀ ovs : plist (λ 𝔄, option (~~𝔄)) l,
      (∀ (i : fin (length l)) y, ovs -!! i = Some y → is_Some (syn_val y)) →
      plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_fval y) | None => None end) ovs) =
      ulift_entry <$> plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_val y) | None => None end) ovs))
      as Heq.
    { clear Hu Hsome ovs. induction l as [|𝔄0 l IH]; intros ovs Hs; [done|]. destruct ovs as [o ovs].
      simpl. f_equal.
      - destruct o as [y|]; [|done]. destruct (Hs 0%fin y eq_refl) as [w Hw].
        rewrite /ulift_entry /= Hw (FIX _ y w Hw) //.
      - apply IH. intros i y Hy. by apply (Hs (FS i)). }
    clear FIX. rewrite (Heq ovs Hsome) union_fval_lift; rewrite ?length_plist_to_list.
    + by rewrite Hcs /= Hu.
    + rewrite length_union_lay; [by rewrite length_fmap|apply syn_mty_wf_list].
    + by rewrite length_fmap.
Qed.

Lemma fv_lift_tuple_of fvs :
  Forall (λ fv, fv_cells fv = [] → ∃ v, fv = fv_lift v) fvs →
  fv_cells (FVTuple fvs) = [] → ∃ v, FVTuple fvs = fv_lift v.
Proof.
  induction 1 as [|fv fvs Hfv _ IH]; [by exists (VTuple [])|].
  simpl. intros [Hc1 Hc2]%app_eq_nil. destruct (Hfv Hc1) as [v ->].
  destruct (IH Hc2) as [w Hw]. destruct w as [| | | |ws| |]; simplify_eq/=. by exists (VTuple (v :: ws)).
Qed.

(** * Union values and the effective layout of a union

    (These are here, not in [typing/union.v], because the byte relation [pbrel] of
    [prophecy/pbrel.v] needs the bytes of the fields of a union.) *)


Lemma forallb_zip_insert_replicate {X Y} (f : X → option Y → bool) (xs : list X) n k y :
  (∀ x, f x None = true) → length xs = n →
  forallb (λ e, f e.1 e.2) (zip xs (<[k := y]> (replicate n None))) =
    match xs !! k with Some x => f x y | None => true end.
Proof.
  intros Hn <-. revert k. induction xs as [|x xs IH]; intros [|k]; simpl; [done|done| |].
  - clear IH. induction xs as [|x' xs IH]; [by destruct (f x y)|].
    rewrite /= Hn /=. done.
  - rewrite Hn /= IH. done.
Qed.

(** The value of the union of field [i] with value [a]. *)
Lemma syn_val_ucanon UL 𝔄l (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i)) v :
  syn_val a = Some v →
  syn_val (𝔄:=unionₛ UL 𝔄l) (ucanon UL 𝔄l i a, ponly i (Some a)) =
    Some (VUnion (union_chunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks)
      (list_inserts (union_offset UL 𝔄l i) (encode_value (syn_mty (𝔄l !!ₗ i)) v)
        (replicate (union_lay UL (syn_mty <$> 𝔄l)).(ul_size) Uninit)))).
Proof.
  intros Hv. rewrite /= /ucanon Hv mapM_mapM_fb_plain_inr /=.
  rewrite (plist_to_list_pmap_ponly (λ X y, syn_val y)) Hv.
  set L := union_lay UL (syn_mty <$> 𝔄l).
  have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l). fold L in HL.
  destruct HL as (Hlen & Hwf & Hcov).
  set bs0 := list_inserts _ _ _.
  have Hlen0 : length bs0 = L.(ul_size) by rewrite /bs0 length_inserts length_replicate.
  rewrite /union_val -/L. rewrite bool_decide_true; last first.
  { apply mty_wf_union_inv in Hwf as ((_ & _ & Hin) & _ & _).
    rewrite /union_chunks. apply Forall2_fmap_l, Forall_Forall2_diag, Forall_lookup.
    intros k [o n] Hk. have := Forall_lookup_1 _ _ _ _ Hin Hk. simpl.
    rewrite /list_slice length_take length_drop. lia. }
  have Hzl : length (zip L.(ul_offsets) (syn_mty <$> 𝔄l)) = length 𝔄l.
  { rewrite length_zip_with Hlen length_fmap. lia. }
  rewrite (forallb_zip_insert_replicate (λ e o, ufield_okb _ e.1 e.2 o) _ (length 𝔄l)); [|done|done].
  rewrite union_fields_lookup /= bool_decide_true //.
  rewrite (ul_covered_decode L (syn_mty <$> 𝔄l) i (union_offset UL 𝔄l i) (syn_mty (𝔄l !!ₗ i)) _ bs0);
    [| done | apply union_lay_offsets_lookup | by rewrite list_lookup_fmap llookup_lookup
     | by rewrite length_fill_fields length_replicate Hlen0 | ].
  - rewrite /bs0 -(length_encode_value (syn_mty (𝔄l !!ₗ i)) v) list_slice_inserts.
    + apply decode_encode_value; [apply syn_mty_wf|by eapply syn_val_wf].
    + rewrite length_replicate length_encode_value.
      apply mty_wf_union_inv in Hwf as ((Hb & _) & _ & _).
      have := Forall_lookup_1 _ _ _ _ Hb (union_fields_lookup UL 𝔄l i). simpl. lia.
  - intros j Hj. apply (encode_union_chunks (zip L.(ul_offsets) (syn_mty <$> 𝔄l)) _ _ L.(ul_align)); [done|done|done].
Qed.

(** ** The bytes of a union and of its fields (for the place layer, [design_docs/unions.md],
    §5.2, §5.3) *)

(** The size of the effective layout. *)
Definition union_size (UL: union_layout) (𝔄l: syn_typel) : nat :=
  (union_lay UL (syn_mty <$> 𝔄l)).(ul_size).

Lemma syn_bsize_union UL 𝔄l : syn_bsize (unionₛ UL 𝔄l) = union_size UL 𝔄l.
Proof. done. Qed.

(** The chunks of the bytes [bs] of a union, as fancy bytes. *)
Definition ubytes (UL: union_layout) (𝔄l: syn_typel) (bs: list AbstractByte) : list (list fbyte) :=
  map (map inr) (union_chunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks) bs).

Lemma union_offset_bound UL 𝔄l (i: fin (length 𝔄l)) :
  (union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i) ≤ union_size UL 𝔄l)%nat.
Proof.
  have Hwf := syn_mty_wf (unionₛ UL 𝔄l). rewrite syn_mty_union in Hwf.
  apply mty_wf_union_inv in Hwf as ((Hb & _) & _ & _).
  exact (Forall_lookup_1 _ _ _ _ Hb (union_fields_lookup UL 𝔄l i)).
Qed.

Lemma union_offset_aligned UL 𝔄l (i: fin (length 𝔄l)) :
  Nat.divide (syn_align (𝔄l !!ₗ i)) (union_offset UL 𝔄l i) ∧
  Nat.divide (syn_align (𝔄l !!ₗ i)) (syn_align (unionₛ UL 𝔄l)).
Proof.
  have Hwf := syn_mty_wf (unionₛ UL 𝔄l). rewrite syn_mty_union in Hwf.
  apply mty_wf_union_inv in Hwf as (_ & _ & _ & _ & Hfa).
  exact (Forall_lookup_1 _ _ _ _ Hfa (union_fields_lookup UL 𝔄l i)).
Qed.

Lemma thin_ptr_aligned_union_field UL 𝔄l (i: fin (length 𝔄l)) l :
  thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l)) →
  thin_ptr_aligned (l +ₗ union_offset UL 𝔄l i) (syn_align (𝔄l !!ₗ i)).
Proof. intros. destruct (union_offset_aligned UL 𝔄l i). by eapply thin_ptr_aligned_field. Qed.

Lemma decode_value_union UL 𝔄l bs :
  decode_value (syn_mty (unionₛ UL 𝔄l)) bs =
    if decide (length bs = union_size UL 𝔄l)
    then Some (VUnion (union_chunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks) bs)) else None.
Proof. done. Qed.


(** ** Union values with cells and their fancy bytes *)
Lemma map_list_fmap {A B} (f : A → B) (l : list A) : map f l = f <$> l.
Proof. induction l as [|x l IH]; [done|]. by rewrite /= IH. Qed.

Lemma fchunks_erase chs (fbs : list fbyte) :
  map (map fb_erase) (fchunks chs fbs) = union_chunks chs (fb_erase <$> fbs).
Proof.
  rewrite map_list_fmap /fchunks /union_chunks -list_fmap_compose. apply list_fmap_ext=> k ch _ /=.
  by rewrite map_list_fmap /list_slice fmap_take fmap_drop.
Qed.

Lemma omap_Forall2 {A B} (g : A → option B) xs ys :
  Forall2 (λ x y, g x = Some y) xs ys → omap g xs = ys.
Proof.
  induction 1 as [|x y xs ys Hxy _ IH]; [done|].
  change (omap g (x :: xs)) with (match g x with Some y => y :: omap g xs | None => omap g xs end).
  by rewrite Hxy IH.
Qed.

(** The chunks and the size of the fancy bytes of a union value. *)
Lemma union_frepr_chunks R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) fv fbs :
  syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv →
  x.1 = union_fchunks UL 𝔄l fbs ∧ length fbs = union_size UL 𝔄l ∧ ∃ ces, fv = FVUnion x.1 ces.
Proof.
  destruct x as [cs ovs]. intros Hx Hr. cbn [syn_fval fst snd] in Hx |- *.
  apply union_fval_spec in Hx as (ces & -> & _ & _). rewrite syn_mty_union in Hr.
  destruct (frepr_union_inv _ _ _ _ _ _ _ _ Hr) as (Hfc & Hlen & _). eauto.
Qed.

(** The field of a [Some] entry of a represented union value represents its value. *)
Lemma union_frepr_field R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) fv fbs (i: fin (length 𝔄l)) y :
  syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv → x.2 -!! i = Some y →
  ∃ fvy, syn_fval y = Some fvy ∧
    frepr R (syn_mty (𝔄l !!ₗ i)) (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs) fvy ∧
    ∃ ces, fv = FVUnion x.1 ces ∧ (fv_cells fvy = [] ∨ (fin_to_nat i, fvy) ∈ ces).
Proof.
  destruct x as [cs ovs]. intros Hx Hr Hy. cbn [syn_fval fst snd] in Hx, Hy.
  apply union_fval_spec in Hx as (ces & -> & Hces & Hok). rewrite syn_mty_union in Hr.
  destruct (frepr_union_inv _ _ _ _ _ _ _ _ Hr)
    as (Hfc & Hlen & ufs & Hnd & Hufs & Hdisj & Hce & Hfs & Hpad).
  have Hov : plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_fval y)
      | None => None end) ovs) !! fin_to_nat i = Some (Some (syn_fval y)).
  { by rewrite plist_to_list_pmap_lookup Hy. }
  destruct (ucell_entries_spec _ _ Hces) as (H1 & H2 & H3 & H4).
  destruct (H3 _ _ Hov) as [fvy Hfvy]. exists fvy. split; [done|].
  rewrite Hfvy in Hov.
  cut (frepr R (syn_mty (𝔄l !!ₗ i))
    (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs) fvy).
  { intros ?. split; [done|]. exists ces. split; [done|].
    destruct (decide (fv_cells fvy = [])) as [|Hc]; [by left|right]. by apply (H2 _ _ Hov Hc). }
  set L := union_lay UL (syn_mty <$> 𝔄l).
  have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l). fold L in HL.
  destruct HL as (HlenL & Hwf & Hcov).
  destruct (decide (fv_cells fvy = [])) as [Hnc|Hc].
  - destruct (union_fok_spec _ _ _ _ _ Hok) as (Hsh & Hent & _ & _ & _).
    destruct (Hent _ _ _ (union_fields_lookup UL 𝔄l i) Hov Hnc) as (v & -> & Hdec & Hap).
    rewrite (omap_Forall2 _ _ _ Hufs) in Hap.
    have Hb := union_offset_bound UL 𝔄l i. rewrite /union_size in Hb.
    destruct (plain_inr (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs)) as [bsi Hbsi].
    { intros fb (p & Hp)%elem_of_list_lookup. rewrite lookup_list_slice in Hp. case_decide; [|done].
      apply (Hpad _ _ Hp). intros (f & Hf & Hpf). apply elem_of_list_lookup in Hf as [j Hj].
      have Hapf := Forall_lookup_1 _ _ _ _ Hap Hj. rewrite /syn_bsize in H. simpl in Hapf. lia. }
    rewrite Hbsi. apply frepr_plain. rewrite -Hdec.
    have -> : bsi = list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) (fb_erase <$> fbs).
    { rewrite /list_slice -fmap_drop -fmap_take -/(list_slice _ _ fbs) Hbsi fb_erase_plain //. }
    apply (ul_covered_decode L (syn_mty <$> 𝔄l) i); [done|apply union_lay_offsets_lookup|
      by rewrite list_lookup_fmap llookup_lookup| |].
    + by rewrite length_fmap length_fill_fields length_replicate Hlen.
    + intros j Hj. rewrite Hfc /union_chs fchunks_erase.
      symmetry. apply (encode_union_chunks (zip L.(ul_offsets) (syn_mty <$> 𝔄l)) _ _ L.(ul_align));
        [done|by rewrite length_fmap|done].
  - have Hin := H2 _ _ Hov Hc. apply elem_of_list_lookup in Hin as [j Hj].
    destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hj) as (f & Hf & Hef).
    rewrite /= union_fields_lookup in Hef. injection Hef as <-.
    exact (Hfs j _ _ Hj Hf).
Qed.

(** The fancy bytes of a represented union value are plain outside the fields of the
    entries with cells. *)
Lemma union_frepr_plain R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) fv fbs p fb :
  syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv → fbs !! p = Some fb →
  is_plain fb ∨ ∃ (i: fin (length 𝔄l)) y fvy, x.2 -!! i = Some y ∧ syn_fval y = Some fvy ∧
    fv_cells fvy ≠ [] ∧ (union_offset UL 𝔄l i ≤ p < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat.
Proof.
  destruct x as [cs ovs]. intros Hx Hr Hp. cbn [syn_fval fst snd] in Hx |- *.
  apply union_fval_spec in Hx as (ces & -> & Hces & Hok). rewrite syn_mty_union in Hr.
  destruct (frepr_union_inv _ _ _ _ _ _ _ _ Hr)
    as (Hfc & Hlen & ufs & Hnd & Hufs & Hdisj & Hce & Hfs & Hpad).
  destruct (decide (in_field ufs p)) as [(f & Hf & Hpf)|]; [|left; by eapply Hpad].
  right. apply elem_of_list_lookup in Hf as [j Hj].
  destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hj) as (e & He & Hef).
  destruct (ucell_entries_spec _ _ Hces) as (H1 & _).
  destruct (H1 _ _ He) as (Hov & Hc).
  apply (plist_to_list_pmap_opt_Some (λ X (y : ~~X), syn_fval y)) in Hov
    as (i & Hi & y & Hy & Hfy).
  rewrite Hi union_fields_lookup in Hef. injection Hef as <-.
  exists i, y, e.2. simpl in Hpf. rewrite /syn_bsize. split_and!; done || lia.
Qed.

(** ** Unfolding and folding a union value with cells at a field
    ([design_docs/union-cells-and-byte-prophecies.md], §4) *)

(** The valid entries other than [i] have types without cells (a precondition of
    the rules that drop or overwrite them). *)
Definition uothers_nocell {UL 𝔄l} (i: fin (length 𝔄l)) (x: ~~(unionₛ UL 𝔄l)) : Prop :=
  ∀ j : fin (length 𝔄l), j ≠ i → is_Some (x.2 -!! j) → syn_nocell (𝔄l !!ₗ j).
(** No valid entry has a type with cells. *)
Definition uall_nocell {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) : Prop :=
  ∀ j : fin (length 𝔄l), is_Some (x.2 -!! j) → syn_nocell (𝔄l !!ₗ j).

Global Instance uothers_nocell_dec {UL 𝔄l} i (x: ~~(unionₛ UL 𝔄l)) : Decision (uothers_nocell i x).
Proof. rewrite /uothers_nocell. apply _. Defined.
Global Instance uall_nocell_dec {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) : Decision (uall_nocell x).
Proof. rewrite /uall_nocell. apply _. Defined.

Lemma pnone_lookup {A} {F: A → Type} {Xl: list A} (j: fin (length Xl)) : pnone (F:=F) Xl -!! j = None.
Proof. induction Xl as [|X Xl IH]; [inv_fin j|]. inv_fin j; [done|]. intros j. apply IH. Qed.

Lemma ponly_lookup_ne {A} {F: A → Type} {Xl: list A} (i j: fin (length Xl)) (o: option (F (Xl !!ₗ i))) :
  j ≠ i → ponly i o -!! j = None.
Proof.
  induction Xl as [|X Xl IH]; [inv_fin i|]. revert o j. inv_fin i.
  - intros o j. inv_fin j; [done|]. intros j _. simpl. apply (pnone_lookup (F:=F) (Xl:=Xl) j).
  - intros i o j. inv_fin j; [done|]. intros j Hne. apply IH. intros ->. done.
Qed.

Lemma uothers_nocell_ponly {UL 𝔄l} (i: fin (length 𝔄l)) cs o :
  uothers_nocell (UL:=UL) i ((cs, ponly i o) : ~~(unionₛ UL 𝔄l)).
Proof. intros j Hne [y Hy]. by rewrite /= ponly_lookup_ne in Hy. Qed.

Lemma uall_of_others {UL 𝔄l} (i: fin (length 𝔄l)) (x: ~~(unionₛ UL 𝔄l)) :
  syn_nocell (𝔄l !!ₗ i) → uothers_nocell i x → uall_nocell x.
Proof. intros Hn Ho j Hj. destruct (decide (j = i)) as [->|Hne]; [done|]. by apply Ho. Qed.

(** For a union whose fields have no cells, by computation. *)
Lemma uall_nocell_of_l {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) : forallb syn_nocell 𝔄l → uall_nocell x.
Proof.
  intros Hl j _. clear x. induction 𝔄l as [|𝔄 𝔄l IH]; [inv_fin j|].
  move: Hl=> /= /andb_True[H Hl]. inv_fin j; [done|]. intros j. by apply IH.
Qed.
Lemma uothers_nocell_of_l {UL 𝔄l} i (x: ~~(unionₛ UL 𝔄l)) : forallb syn_nocell 𝔄l → uothers_nocell i x.
Proof. intros Hl j _ Hj. by apply (uall_nocell_of_l x Hl). Qed.

Lemma uall_nocell_ponly {UL 𝔄l} (i: fin (length 𝔄l)) cs o :
  syn_nocell (𝔄l !!ₗ i) → uall_nocell (UL:=UL) ((cs, ponly i o) : ~~(unionₛ UL 𝔄l)).
Proof.
  intros Hn j [y Hy]. destruct (decide (j = i)) as [->|Hne]; [done|].
  by rewrite /= ponly_lookup_ne in Hy.
Qed.

Lemma uall_nocell_pnone {UL 𝔄l} cs : uall_nocell (UL:=UL) ((cs, pnone 𝔄l) : ~~(unionₛ UL 𝔄l)).
Proof. intros j [y Hy]. by rewrite /= pnone_lookup in Hy. Qed.

(** A union value whose valid entries have types without cells: its fancy value is that of
    its MiniRust value (as [syn_fval_nocell]). *)
Lemma syn_fval_union_uall {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) :
  uall_nocell x → syn_fval x = fv_lift <$> syn_val x.
Proof.
  destruct x as [cs ovs]. intros Hall. cbn [syn_fval syn_val fst snd].
  assert (plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_fval y) | None => None end) ovs) =
    ulift_entry <$> plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_val y) | None => None end) ovs))
    as ->.
  { move: Hall. rewrite /uall_nocell /=. clear cs. induction 𝔄l as [|𝔄 𝔄l IH]; [done|].
    destruct ovs as [o ovs]. intros Hall. simpl. f_equal.
    - destruct o as [y|]; [|done]. rewrite /ulift_entry /= syn_fval_nocell //.
      by apply (Hall 0%fin).
    - apply IH. intros j Hj. by apply (Hall (FS j)). }
  apply union_fval_lift; rewrite length_plist_to_list.
  - rewrite length_union_lay; [by rewrite length_fmap|apply syn_mty_wf_list].
  - by rewrite length_fmap.
Qed.

Lemma union_val_of_fval {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) :
  uall_nocell x → is_Some (syn_fval x) → is_Some (syn_val x).
Proof. intros Hall. rewrite syn_fval_union_uall //. intros [? (v & Hv & _)%fmap_Some_1]. rewrite Hv. by eexists. Qed.

Lemma syn_fval_nocell_cells {𝔄} (y: ~~𝔄) fv : syn_nocell 𝔄 → syn_fval y = Some fv → fv_cells fv = [].
Proof. intros Hn. rewrite syn_fval_nocell //. intros (w & _ & ->)%fmap_Some_1. apply fv_cells_lift. Qed.

(** The values of a [Freeze] type ([syn_freeze]) embed no cells. *)
Lemma syn_freeze_cells {𝔄} (x: ~~𝔄) fv : syn_freeze 𝔄 → syn_fval x = Some fv → fv_cells fv = [].
Proof.
  move: 𝔄 x fv. fix FIX 1. intros 𝔄 x fv; destruct 𝔄; cbn [syn_freeze syn_fval];
    try (clear FIX; intros _ (w & _ & ->)%fmap_Some_1; apply fv_cells_lift); try done.
  - clear FIX. intros _ [= <-]. rewrite /ulm_fval. destruct (ulm_pmeta _ x); apply fv_cells_lift.
  - intros Hl (fvs & Hfvs & ->)%fmap_Some_1. apply mapM_Some in Hfvs. cbv beta.
    rewrite fv_cells_tag. simpl.
    revert x fvs Hfvs. induction l as [|𝔅 l IH]; intros x fvs Hfvs; [by inversion Hfvs|].
    destruct x as [y x]. move: Hl=> /= /andb_True[Hy Hl].
    apply Forall2_cons_inv_l in Hfvs as (fv0 & fvs0 & Hy0 & Hfvs & ->).
    by rewrite /= fv_cells_top (FIX _ y fv0 Hy Hy0) (IH Hl x fvs0 Hfvs).
  - intros Hl.
    assert (∀ (i: fin (length l)) (y : ~~ (l !!ₗ i)) fv,
      syn_fval y = Some fv → fv_cells fv = []) as Hall.
    { clear x. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      move: Hl=> /= /andb_True[H Hl]. inv_fin i; [intros y fv0; by apply (FIX _ y)|by apply IH]. }
    clear FIX.
    replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
    destruct (to_xsum x) as [i y]. rewrite !psum_map1_pinj !to_xsum_pinj.
    intros (fv0 & Hfv0 & ->)%fmap_Some_1. simpl. by apply (Hall i y).
  - intros Hl (fvs & Hfvs & ->)%fmap_Some_1. apply mapM_Some in Hfvs. simpl.
    induction Hfvs as [|y fv' ys fvs' Hy _ IH]; [done|]. by rewrite /= (FIX _ y fv' Hl Hy).
  - intros Hl.
    assert (∀ (i: fin (length l)) (y : ~~ (l !!ₗ i)) fv,
      syn_fval y = Some fv → fv_cells fv = []) as Hall.
    { clear x. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      move: Hl=> /= /andb_True[H Hl]. inv_fin i; [intros y fv0; by apply (FIX _ y)|by apply IH]. }
    clear FIX. intros (ces & -> & Hces & _)%union_fval_spec.
    destruct (ucell_entries_spec _ _ Hces) as (H1 & _ & _ & _).
    destruct ces as [|e ces]; [done|]. exfalso.
    destruct (H1 0%nat e eq_refl) as (Hov & Hc).
    apply (plist_to_list_pmap_opt_Some (λ X (y : ~~X), syn_fval y)) in Hov as (j & _ & y & _ & Hfy).
    by apply Hc, (Hall j y).
Qed.

(** The cell entries of a represented union value are valid entries with cells. *)
Lemma union_frepr_entries R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) fv fbs :
  syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv →
  ∃ ces, fv = FVUnion x.1 ces ∧ NoDup ces.*1 ∧
    ∀ e, e ∈ ces → ∃ (j: fin (length 𝔄l)) y, e.1 = fin_to_nat j ∧ x.2 -!! j = Some y ∧
      syn_fval y = Some e.2 ∧ fv_cells e.2 ≠ [].
Proof.
  destruct x as [cs ovs]. intros Hx _. cbn [syn_fval fst snd] in Hx |- *.
  apply union_fval_spec in Hx as (ces & -> & Hces & _). exists ces. split; [done|].
  destruct (ucell_entries_spec _ _ Hces) as (H1 & _ & _ & H4). split; [done|].
  intros e (k & Hk)%elem_of_list_lookup. destruct (H1 k e Hk) as (Hov & Hc).
  apply (plist_to_list_pmap_opt_Some (λ X (y : ~~X), syn_fval y)) in Hov as (j & Hj & y & Hy & Hfy).
  by exists j, y.
Qed.

(** Unfolding at a valid field [i] when the other valid entries have no cells: the field
    represents the entry, the rest is plain, and the only cell entry is the field's. *)
Lemma union_frepr_unfold R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) fv fbs (i: fin (length 𝔄l)) y :
  syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv → x.2 -!! i = Some y →
  uothers_nocell i x →
  ∃ fvy, syn_fval y = Some fvy ∧
    frepr R (syn_mty (𝔄l !!ₗ i)) (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs) fvy ∧
    (∀ p fb, fbs !! p = Some fb →
       ¬ (union_offset UL 𝔄l i ≤ p < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat → is_plain fb) ∧
    (fv = FVUnion x.1 [] ∧ fv_cells fvy = [] ∨ fv = FVUnion x.1 [(fin_to_nat i, fvy)]).
Proof.
  intros Hx Hr Hy Hoth.
  destruct (union_frepr_field _ _ _ _ _ _ _ _ Hx Hr Hy) as (fvy & Hfy & Hry & ces & -> & Hor).
  exists fvy. split; [done|]. split; [done|]. split.
  - intros p fb Hp Hnin.
    destruct (union_frepr_plain _ _ _ _ _ _ _ _ Hx Hr Hp) as [?|(j & y' & fvy' & Hy' & Hfy' & Hc & Hpj)];
      [done|]. exfalso. destruct (decide (j = i)) as [->|Hne]; [done|].
    apply Hc. eapply syn_fval_nocell_cells; [|done]. apply Hoth; [done|by eexists].
  - destruct (union_frepr_entries _ _ _ _ _ _ Hx Hr) as (ces' & Hces' & Hnd & Hent).
    injection Hces' as <-.
    have Hall : ∀ e, e ∈ ces → e = (fin_to_nat i, fvy).
    { intros e He. destruct (Hent e He) as (j & y' & Hej & Hy' & Hfy' & Hc).
      destruct (decide (j = i)) as [->|Hne].
      - rewrite Hy in Hy'. injection Hy' as <-. rewrite Hfy in Hfy'. injection Hfy' as Hfe.
        destruct e. simpl in *. by subst.
      - exfalso. apply Hc. eapply syn_fval_nocell_cells; [|done]. apply Hoth; [done|by eexists]. }
    destruct ces as [|e [|e' ces]].
    + left. split; [done|]. destruct Hor as [?|?%elem_of_nil]; done.
    + right. by rewrite (Hall e); [|by left].
    + exfalso. rewrite (Hall e) in Hnd; [|by left]. rewrite (Hall e') in Hnd; [|by right; left].
      inversion Hnd as [|? ? Hn _]. apply Hn. by left.
Qed.

(** A union value whose valid entries have types without cells has no cell entries. *)
Lemma union_frepr_nocells R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) fv fbs :
  syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv → uall_nocell x →
  fv = FVUnion x.1 [].
Proof.
  intros Hx Hr Hall. destruct (union_frepr_entries _ _ _ _ _ _ Hx Hr) as (ces & -> & _ & Hent).
  destruct ces as [|e ces]; [done|]. exfalso.
  destruct (Hent e (elem_of_list_here _ _)) as (j & y & _ & Hy & Hfy & Hc).
  apply Hc. eapply syn_fval_nocell_cells; [|done]. apply Hall. by eexists.
Qed.

Lemma fields_disjoint_le1 (fs : list (nat * mty)) : (length fs ≤ 1)%nat → fields_disjoint fs.
Proof. intros Hl i j ???? Hne Hi Hj. apply lookup_lt_Some in Hi, Hj. lia. Qed.

Lemma ucell_go_replicate n m : ucell_go m (replicate n None) = Some [].
Proof. revert m. induction n as [|n IH]; intros m; [done|]. by rewrite /= IH. Qed.

Lemma ucell_go_insert_replicate n m k fv :
  (k < n)%nat →
  ucell_go m (<[k := Some (Some fv)]> (replicate n None)) =
  Some (if decide (fv_cells fv = []) then [] else [((m + k)%nat, fv)]).
Proof.
  revert m k. induction n as [|n IH]; intros m [|k] Hk; simpl; try lia.
  - rewrite ucell_go_replicate Nat.add_0_r. by case_decide.
  - rewrite IH; [|lia]. by rewrite (_ : (m + S k = S m + k)%nat); [|lia].
Qed.

Lemma ulabels_okb_intro chs cs ufs :
  (∀ k c ch p g, cs !! k = Some c → chs !! k = Some ch → c !! p = Some (inl g) →
     in_field ufs (ch.1 + p)) →
  ulabels_okb chs cs ufs = true.
Proof.
  intros H. apply forallb_forall. intros [ch c] Hin.
  apply elem_of_list_In, elem_of_list_lookup in Hin as [k Hk].
  apply lookup_zip_with_Some in Hk as (ch' & c' & [= <- <-] & Hch & Hc).
  apply forallb_forall. intros b Hb. apply elem_of_list_In, elem_of_list_lookup in Hb as [p Hp].
  apply list_lookup_imap_Some in Hp as ([g|b'] & Hfb & ->); [|done].
  apply bool_decide_eq_true. by eapply H.
Qed.

(** The fancy value of the union of field [i] with the value [y] at the fancy bytes [fbi] and a
    plain rest: its only valid entry is [y], and its cell entries are [ucell_of i fvy]. *)
Lemma union_fval_ponly UL 𝔄l (i: fin (length 𝔄l)) y fvy b1 fbi b2 :
  length b1 = union_offset UL 𝔄l i → length fbi = syn_bsize (𝔄l !!ₗ i) →
  (length b1 + syn_bsize (𝔄l !!ₗ i) + length b2 = union_size UL 𝔄l)%nat →
  syn_fval y = Some fvy →
  (fv_cells fvy = [] → ∃ v bsi, fvy = fv_lift v ∧ fbi = inr <$> bsi ∧
     decode_value (syn_mty (𝔄l !!ₗ i)) bsi = Some v) →
  let fbs := (inr <$> b1) ++ fbi ++ (inr <$> b2) in
  syn_fval (𝔄:=unionₛ UL 𝔄l) (union_fchunks UL 𝔄l fbs, ponly i (Some y)) =
    Some (FVUnion (union_fchunks UL 𝔄l fbs) (ucell_of (fin_to_nat i) fvy)).
Proof.
  intros H1 Hi H2 Hfy Hlift fbs. rewrite /ucell_of.
  set L := union_lay UL (syn_mty <$> 𝔄l).
  have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l). fold L in HL.
  destruct HL as (HlenL & Hwf & Hcov).
  have Hwf' := Hwf. apply mty_wf_union_inv in Hwf' as ((Hbd & _ & Hchb) & _ & _).
  have Hfl := union_fields_lookup UL 𝔄l i. fold L in Hfl.
  set f := (union_offset UL 𝔄l i, syn_mty (𝔄l !!ₗ i)).
  set ces : list (nat * FValue) := if decide (fv_cells fvy = []) then [] else [(fin_to_nat i, fvy)].
  set ufs : list (nat * mty) := if decide (fv_cells fvy = []) then [] else [f].
  have Hlen : length fbs = L.(ul_size).
  { rewrite /fbs !length_app !length_fmap Hi. rewrite /union_size in H2. rewrite /L. lia. }
  have Hsl : list_slice f.1 (mty_size f.2) fbs = fbi.
  { rewrite /fbs /= -H1 /list_slice drop_app_length'; [|by rewrite length_fmap].
    rewrite (_ : mty_size (syn_mty (𝔄l !!ₗ i)) = length fbi); [by rewrite take_app_length|done]. }
  have Hpl : ∀ p fb, fbs !! p = Some fb → ¬ (f.1 ≤ p < f.1 + mty_size f.2)%nat → is_plain fb.
  { intros p fb Hp Hnin. rewrite /fbs in Hp. apply lookup_app_Some in Hp as [Hp|[Hp1 Hp]].
    { apply list_lookup_fmap_Some in Hp as (b & _ & ->). by eexists. }
    rewrite length_fmap in Hp1 Hp. apply lookup_app_Some in Hp as [Hp|[Hp2 Hp]].
    - exfalso. apply Hnin. apply lookup_lt_Some in Hp. rewrite /= -H1. rewrite /syn_bsize in Hi. lia.
    - apply list_lookup_fmap_Some in Hp as (b & _ & ->). by eexists. }
  have Hplain_nc : fv_cells fvy = [] → ∀ p fb, fbs !! p = Some fb → is_plain fb.
  { intros Hnc p fb Hp. destruct (decide (f.1 ≤ p < f.1 + mty_size f.2)%nat); [|by eapply Hpl].
    have Hp' : fbi !! (p - f.1)%nat = Some fb.
    { rewrite -Hsl lookup_list_slice decide_True; [|lia]. by rewrite (_ : (f.1 + (p - f.1) = p)%nat); [|lia]. }
    destruct (Hlift Hnc) as (v & bsi & _ & -> & _). apply list_lookup_fmap_Some in Hp' as (b & _ & ->).
    by eexists. }
  have Hufs : Forall2 (λ e f, zip L.(ul_offsets) (syn_mty <$> 𝔄l) !! e.1 = Some f) ces ufs.
  { rewrite /ces /ufs. case_decide; repeat constructor. done. }
  cbn [syn_fval fst snd]. rewrite (plist_to_list_pmap_ponly (λ X (y0 : ~~X), syn_fval y0)) Hfy.
  rewrite /union_fval /ucell_entries ucell_go_insert_replicate; [|apply fin_to_nat_lt].
  rewrite Nat.add_0_l /=. fold ces. rewrite /union_fok -/L.
  change ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) with (syn_mty <$> 𝔄l). fold L.
  rewrite (omap_Forall2 _ _ _ Hufs).
  rewrite bool_decide_true; last first.
  { rewrite /union_fchunks /union_chs /fchunks -/L. apply Forall2_fmap_l, Forall_Forall2_diag, Forall_lookup.
    intros k [o n] Hk. have := Forall_lookup_1 _ _ _ _ Hchb Hk. simpl.
    rewrite /list_slice length_take length_drop. lia. }
  rewrite (forallb_zip_insert_replicate (λ e o, uentry_okb _ ufs e o) _ (length 𝔄l)); [|done|].
  2:{ rewrite length_zip_with HlenL length_fmap. lia. }
  rewrite Hfl /uentry_okb. rewrite ulabels_okb_intro; last first.
  { intros k c ch p g Hc Hch Hp. rewrite /union_fchunks /union_chs /fchunks -/L list_lookup_fmap Hch in Hc.
    injection Hc as <-. rewrite lookup_list_slice in Hp. case_decide; [|done].
    destruct (decide (fv_cells fvy = [])) as [Hnc|Hc].
    - exfalso. by destruct (Hplain_nc Hnc _ _ Hp).
    - exists f. split; [by left|].
      destruct (decide (f.1 ≤ ch.1 + p < f.1 + mty_size f.2)%nat); [done|].
      exfalso. by destruct (Hpl _ _ Hp n). }
  rewrite (bool_decide_true (fields_disjoint ufs)); last first.
  { apply fields_disjoint_le1. rewrite /ufs. case_decide; simpl; lia. }
  unfold ces, ufs. destruct (decide (fv_cells fvy = [])) as [Hnc|Hnc].
  + destruct (Hlift Hnc) as (v & bsi & -> & -> & Hd). rewrite fv_unlift_lift fv_cells_lift.
    rewrite bool_decide_false; [|naive_solver]. simpl. rewrite !andb_true_r.
    rewrite bool_decide_true //.
    rewrite -Hd. simpl. symmetry.
    have -> : bsi = list_slice f.1 (mty_size f.2) (fb_erase <$> fbs).
    { rewrite /list_slice -fmap_drop -fmap_take -/(list_slice _ _ fbs) Hsl fb_erase_plain //. }
    apply (ul_covered_decode L (syn_mty <$> 𝔄l) i); [done|apply union_lay_offsets_lookup|
      by rewrite list_lookup_fmap llookup_lookup| |].
    * by rewrite length_fmap length_fill_fields length_replicate Hlen.
    * intros j Hj. rewrite /union_fchunks /union_chs fchunks_erase.
      symmetry. apply (encode_union_chunks (zip L.(ul_offsets) (syn_mty <$> 𝔄l)) _ _ L.(ul_align));
        [done|by rewrite length_fmap|done].
  + rewrite bool_decide_true //.
Qed.

(** Folding a field with any value [y] (that the bytes [fbi] represent) and a plain rest:
    the union value whose only valid entry is [y], at the chunks of the bytes. *)
Lemma union_frepr_ponly R UL 𝔄l (i: fin (length 𝔄l)) y fvy b1 fbi b2 :
  length b1 = union_offset UL 𝔄l i → length fbi = syn_bsize (𝔄l !!ₗ i) →
  (length b1 + syn_bsize (𝔄l !!ₗ i) + length b2 = union_size UL 𝔄l)%nat →
  syn_fval y = Some fvy → frepr R (syn_mty (𝔄l !!ₗ i)) fbi fvy →
  let fbs := (inr <$> b1) ++ fbi ++ (inr <$> b2) in
  ∃ ces, syn_fval (𝔄:=unionₛ UL 𝔄l) (union_fchunks UL 𝔄l fbs, ponly i (Some y)) =
      Some (FVUnion (union_fchunks UL 𝔄l fbs) ces) ∧
    frepr R (syn_mty (unionₛ UL 𝔄l)) fbs (FVUnion (union_fchunks UL 𝔄l fbs) ces) ∧
    (fv_cells fvy = [] ∧ ces = [] ∨ fv_cells fvy ≠ [] ∧ ces = [(fin_to_nat i, fvy)]).
Proof.
  intros H1 Hi H2 Hfy Hr fbs.
  set L := union_lay UL (syn_mty <$> 𝔄l).
  have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l). fold L in HL.
  destruct HL as (HlenL & Hwf & Hcov).
  have Hwf' := Hwf. apply mty_wf_union_inv in Hwf' as ((Hbd & _ & Hchb) & _ & _).
  have Hfl := union_fields_lookup UL 𝔄l i. fold L in Hfl.
  set f := (union_offset UL 𝔄l i, syn_mty (𝔄l !!ₗ i)).
  set ces : list (nat * FValue) := if decide (fv_cells fvy = []) then [] else [(fin_to_nat i, fvy)].
  set ufs : list (nat * mty) := if decide (fv_cells fvy = []) then [] else [f].
  have Hlen : length fbs = L.(ul_size).
  { rewrite /fbs !length_app !length_fmap Hi. rewrite /union_size in H2. rewrite /L. lia. }
  have Hsl : list_slice f.1 (mty_size f.2) fbs = fbi.
  { rewrite /fbs /= -H1 /list_slice drop_app_length'; [|by rewrite length_fmap].
    rewrite (_ : mty_size (syn_mty (𝔄l !!ₗ i)) = length fbi); [by rewrite take_app_length|done]. }
  have Hpl : ∀ p fb, fbs !! p = Some fb → ¬ (f.1 ≤ p < f.1 + mty_size f.2)%nat → is_plain fb.
  { intros p fb Hp Hnin. rewrite /fbs in Hp. apply lookup_app_Some in Hp as [Hp|[Hp1 Hp]].
    { apply list_lookup_fmap_Some in Hp as (b & _ & ->). by eexists. }
    rewrite length_fmap in Hp1 Hp. apply lookup_app_Some in Hp as [Hp|[Hp2 Hp]].
    - exfalso. apply Hnin. apply lookup_lt_Some in Hp. rewrite /= -H1. rewrite /syn_bsize in Hi. lia.
    - apply list_lookup_fmap_Some in Hp as (b & _ & ->). by eexists. }
  have Hplain_nc : fv_cells fvy = [] → ∀ p fb, fbs !! p = Some fb → is_plain fb.
  { intros Hnc p fb Hp. destruct (decide (f.1 ≤ p < f.1 + mty_size f.2)%nat); [|by eapply Hpl].
    have Hp' : fbi !! (p - f.1)%nat = Some fb.
    { rewrite -Hsl lookup_list_slice decide_True; [|lia]. by rewrite (_ : (f.1 + (p - f.1) = p)%nat); [|lia]. }
    apply (frepr_plain_of_nocells _ _ _ _ Hr Hnc). by eapply elem_of_list_lookup_2. }
  have Hufs : Forall2 (λ e f, zip L.(ul_offsets) (syn_mty <$> 𝔄l) !! e.1 = Some f) ces ufs.
  { rewrite /ces /ufs. case_decide; repeat constructor. done. }
  exists ces. split.
  - apply union_fval_ponly; [done..|]. intros Hnc.
    destruct (fv_nocells_lift _ _ _ _ Hr Hnc) as [v ->].
    destruct (frepr_lift _ _ _ _ Hr) as (bsi & -> & Hd). by exists v, bsi.
  - split; [|rewrite /ces; case_decide; [by left|by right]].
    rewrite syn_mty_union -/L. apply (frepr_union _ _ _ _ _ _ _ ufs).
    + done.
    + rewrite /ces. case_decide; repeat constructor. by intros ?%elem_of_nil.
    + done.
    + apply fields_disjoint_le1. rewrite /ufs. case_decide; simpl; lia.
    + rewrite /ces /ufs. intros j e f' He Hf'. case_decide; [done|].
      destruct j as [|]; simplify_eq/=. split; [done|].
      exact (Forall2_lookup_lr _ _ _ _ _ _ Hcov (union_lay_offsets_lookup UL 𝔄l i)
        (proj2 (list_lookup_fmap_Some _ _ _ _) (ex_intro _ _ (conj (llookup_lookup _ _) eq_refl)))).
    + rewrite /ces /ufs. intros j e f' He Hf'. case_decide; [done|].
      destruct j as [|]; simplify_eq/=. by rewrite Hsl.
    + intros p fb Hp Hnin. destruct (decide (fv_cells fvy = [])) as [Hnc|Hc].
      * by eapply Hplain_nc.
      * apply (Hpl p fb Hp). intros Hin. apply Hnin. exists f.
        split; [by left|done].
Qed.

Lemma list_inserts_mid {A} (l1 l2 l3 k: list A) :
  length k = length l2 → list_inserts (length l1) k (l1 ++ l2 ++ l3) = l1 ++ k ++ l3.
Proof.
  intros Hk. apply list_eq=> j.
  destruct (decide (j < length l1)).
  { rewrite list_lookup_inserts_lt // !lookup_app_l //. }
  destruct (decide (j < length l1 + length k)).
  { rewrite list_lookup_inserts; [|lia|rewrite !length_app; lia].
    rewrite lookup_app_r; [|lia]. rewrite lookup_app_l; [done|lia]. }
  rewrite list_lookup_inserts_ge; [|lia].
  rewrite !lookup_app_r; [|lia..]. by rewrite Hk.
Qed.

(** ** The union value of one field with cells ([MkUnion]) *)

(** The canonical fancy bytes of a value ([fv_fbytes] of its fancy value): the bytes that a
    typed store writes, with the canonical labels of its cells. *)
Definition syn_cfbytes {𝔄} (x: ~~𝔄) : list fbyte :=
  match syn_fval x with
  | Some fv => fv_fbytes (syn_mty 𝔄) fv
  | None => replicate (syn_bsize 𝔄) (inr Uninit)
  end.

Lemma length_syn_cfbytes {𝔄} (x: ~~𝔄) : length (syn_cfbytes x) = syn_bsize 𝔄.
Proof. rewrite /syn_cfbytes. destruct (syn_fval x); [apply length_fv_fbytes|apply length_replicate]. Qed.

(** The chunks of the union value of field [i] with value [a] (MiniRust's [ValueExpr::Union]),
    for any value: the canonical fancy bytes of [a] at the offset of the field over [Uninit].
    For a value with a MiniRust value, they are [ucanon] ([ucanon_f_val]). *)
Definition ucanon_f (UL: union_layout) (𝔄l: syn_typel) (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i))
    : list (list fbyte) :=
  union_fchunks UL 𝔄l
    (list_inserts (union_offset UL 𝔄l i) (syn_cfbytes a) (replicate (union_size UL 𝔄l) (inr Uninit))).

Lemma ucanon_f_val UL 𝔄l (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i)) v :
  syn_val a = Some v → ucanon_f UL 𝔄l i a = ucanon UL 𝔄l i a.
Proof.
  intros Hv. rewrite /ucanon_f /syn_cfbytes (syn_fval_val _ _ Hv) /ucanon Hv fv_fbytes_lift.
  rewrite -fmap_replicate -fmap_list_inserts /union_fchunks /union_chs fchunks_plain //.
Qed.

(** The fancy value of the union of field [i] with value [a]. *)
Lemma syn_fval_union_mk UL 𝔄l (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i)) fv :
  syn_fval a = Some fv → (fv_cells fv = [] → ∃ v, fv = fv_lift v ∧ val_wf (syn_mty (𝔄l !!ₗ i)) v) →
  syn_fval (𝔄:=unionₛ UL 𝔄l) (ucanon_f UL 𝔄l i a, ponly i (Some a)) =
    Some (FVUnion (ucanon_f UL 𝔄l i a) (ucell_of (fin_to_nat i) fv)).
Proof.
  intros Hfv Hlift. have Hb := union_offset_bound UL 𝔄l i.
  set rest := (union_size UL 𝔄l - union_offset UL 𝔄l i - syn_bsize (𝔄l !!ₗ i))%nat.
  have Hl : list_inserts (union_offset UL 𝔄l i) (syn_cfbytes a)
      (replicate (union_size UL 𝔄l) (inr Uninit)) =
    (inr <$> replicate (union_offset UL 𝔄l i) Uninit) ++ syn_cfbytes a ++ (inr <$> replicate rest Uninit).
  { rewrite !fmap_replicate.
    rewrite (_ : union_size UL 𝔄l = union_offset UL 𝔄l i + (syn_bsize (𝔄l !!ₗ i) + rest))%nat; [|lia].
    rewrite !replicate_add -{1}(length_replicate (union_offset UL 𝔄l i) (inr Uninit : fbyte)).
    apply list_inserts_mid. by rewrite length_syn_cfbytes length_replicate. }
  rewrite /ucanon_f Hl. apply union_fval_ponly.
  - by rewrite length_replicate.
  - apply length_syn_cfbytes.
  - rewrite !length_replicate. lia.
  - done.
  - intros Hnc. destruct (Hlift Hnc) as (v & -> & Hw). exists v, (encode_value (syn_mty (𝔄l !!ₗ i)) v).
    rewrite /syn_cfbytes Hfv fv_fbytes_lift. split; [done|]. split; [done|].
    apply decode_encode_value; [apply syn_mty_wf|done].
Qed.

Lemma union_chunks_shape UL 𝔄l bs :
  length bs = union_size UL 𝔄l →
  Forall2 (λ c ch, length c = ch.2) (union_chunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks) bs)
    (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks).
Proof.
  intros Hlen. have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l).
  destruct HL as (_ & Hwf & _).
  apply mty_wf_union_inv in Hwf as ((_ & _ & Hin) & _ & _).
  rewrite /union_chunks. apply Forall2_fmap_l, Forall_Forall2_diag, Forall_lookup.
  intros k [o n] Hk. have := Forall_lookup_1 _ _ _ _ Hin Hk. simpl.
  rewrite /list_slice length_take length_drop. rewrite /union_size in Hlen. lia.
Qed.

Lemma forallb_zip_replicate_None {X Y} (f : X → option Y → bool) (xs : list X) n :
  (∀ x, f x None = true) → forallb (λ e, f e.1 e.2) (zip xs (replicate n None)) = true.
Proof.
  intros Hn. revert n. induction xs as [|x xs IH]; intros [|n]; [done..|]. by rewrite /= Hn IH.
Qed.

(** The union with the bytes [bs] and no valid entry. *)
Lemma union_bytes_pnone UL 𝔄l bs :
  length bs = union_size UL 𝔄l →
  syn_val (𝔄:=unionₛ UL 𝔄l) (ubytes UL 𝔄l bs, pnone 𝔄l) =
    decode_value (syn_mty (unionₛ UL 𝔄l)) bs ∧
  is_Some (decode_value (syn_mty (unionₛ UL 𝔄l)) bs).
Proof.
  intros Hlen. rewrite decode_value_union decide_True //. split; [|done].
  rewrite /= /ubytes mapM_mapM_fb_plain_inr /=.
  rewrite (plist_to_list_pmap_pnone (λ X y, syn_val y)).
  rewrite /union_val. change ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) with (syn_mty <$> 𝔄l).
  rewrite bool_decide_true; [|by apply union_chunks_shape].
  by rewrite (forallb_zip_replicate_None (λ e o, ufield_okb _ e.1 e.2 o)).
Qed.

Lemma ponly_inj {A} {F: A → Type} {Xl: list A} (i: fin (length Xl)) (a b: F (Xl !!ₗ i)) :
  ponly (F:=F) i (Some a) = ponly i (Some b) → a = b.
Proof.
  induction Xl as [|X Xl IH]; [inv_fin i|]. inv_fin i; simpl; [by intros ?? [= ->]|].
  intros j a b [= Heq]. by apply IH.
Qed.

Lemma pmap_pnone {A} {F G: A → Type} (f: ∀ X, F X → G X) (Xl: list A) :
  pmap (λ X (o: option (F X)), match o with Some y => Some (f X y) | None => None end)
    (pnone (F:=F) Xl) = pnone Xl.
Proof. induction Xl as [|X Xl IH]; [done|]. by rewrite /= IH. Qed.
