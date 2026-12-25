(** * A MiniRust-style fragment of values, types and abstract bytes

This file defines, following MiniRust
(https://github.com/minirust/minirust, [spec/mem/interface.md],
[spec/lang/values.md], [spec/lang/types.md], [spec/lang/representation.md]):

- [AbstractByte]: the contents of one byte of memory;
- [Value]: the values at the "root" (integers, Booleans, pointers, tuples and
  variants and unions);
- [mty]: a shallow fragment of the MiniRust types ("MiniRust types"), which
  parameterise the representation relation;
- [encode_value] and [decode_value], and their laws: the round trip
  [decode_value m (encode_value m v) = Some v] for well-formed [v], the length law
  [length (encode_value m v) = mty_size m], and monotonicity of [decode_value] with respect
  to the "less defined" order on bytes ([Uninit] is below everything), and well-formedness
  of decoded values ([decode_value_wf]).

Deviations from MiniRust (see [design_docs/minirust-memory-model.md]):
- A location [l : thin_ptr] is a pair of a block [l.1] (the provenance of a pointer, MiniRust's
  [Provenance]) and an integer address [l.2]. A byte is [Uninit] or [Init b p], with
  [b] in [[0, 256)] and an optional provenance fragment [p : option provenance_frag] (MiniRust's
  [AbstractByte] and [ProvenanceFrag]: the block of a pointer and the position of the byte
  in it). A
  pointer [l] is encoded as the [PTR_SIZE] little-endian bytes of its address, the byte at
  position [i] with the provenance fragment [(l.1, i)] ([encode_ptr], [ptr_frag]; MiniRust's
  [ProvenanceFrag { provenance, position }]). A pointer without provenance (MiniRust's
  [provenance: None], e.g. an address cast from an integer) is a location [addr_ptr a] in
  the reserved block [no_provenance], which is never allocated, so that every access of non-zero
  size through it is UB; its bytes have no provenance. Decoding a pointer needs a non-null
  address; its provenance is that of the bytes if they all have the same one, each at its
  position, otherwise (no provenance, mixed provenances, or fragments at the wrong
  positions, e.g. permuted bytes) the pointer has no provenance ([decode_ptr],
  [ptr_provenance]), as in MiniRust. Decoding an integer or a Boolean ignores the provenance of
  the bytes (as in MiniRust, it strips the provenance).
- A pointer type [MPtr pt] records MiniRust's [PtrType] ([ptr_type]: references and boxes
  with their pointee, raw pointers with their metadata kind, function pointers, vtable
  pointers). A pointer value is thin ([VPtr l]) or wide ([VWPtr l m], with a length or a
  vtable pointer, MiniRust's [PointerMeta]); its encoding is that of the thin pointer
  followed by the metadata ([encode_pval]). A pointer value is well formed ([val_wf]) if its
  address is non-null and in the range of [usize] ([ptr_valid]), and so is its metadata
  (a [usize] length, a valid vtable pointer). The decoding does not depend on the pointee.
- [PTR_SIZE] is abstract: it is sealed, and only [PTR_SIZE_pos] is exported.
- Integers of [n] bytes are encoded as [n] little-endian [Init] bytes of the
  two's complement representation.
- [decode_int] fails on an integer out of the range of its type. This only happens for a
  signed type of size 0, which MiniRust does not have; it makes every decoded value
  well-formed.
- A variant of an enum is its payload type at an offset, with a tagger (MiniRust's
  [Variant { ty, tagger }], with [ty] the one-field tuple of the payload). The discriminator
  is a decision tree ([discr]) that reads integers (the bytes of a pointer read as an
  integer give its address). It may read bytes of a payload (a _niche_: the integers that
  no valid value of the payload type has there), if it is _uniform_ ([discr_uniform]):
  every read that meets a payload is inside it, at a valid read of its type
  ([mty_vread]), and goes to the same child for every valid payload.
- Alignments are part of the layouts ([mty_align]). They are powers of two
  ([is_pow2]); a well-formed type has its fields, payloads, taggers and discriminator
  reads at offsets that are multiples of their alignments, which divide its alignment,
  which divides its size ([tuple_align_ok], [enum_align_ok]). Misaligned accesses are UB
  ([thin_ptr_aligned] in [lang.v]). The alignment of an integer type is its size if that is a
  power of two, else 1 ([int_align]: MiniRust only has integers of size 1 to 16). *)

From stdpp Require Export strings gmap list.
From stdpp Require Import ssreflect.
Set Default Proof Using "Type".

Local Open Scope Z_scope.

(** ** Locations *)
Definition block : Set := positive.
Definition thin_ptr : Set := block * Z.

Declare Scope thin_ptr_scope.
Bind Scope thin_ptr_scope with thin_ptr.
Delimit Scope thin_ptr_scope with L.

(** A pointer without provenance (MiniRust's [ThinPointer { addr, provenance: None }]) is a
    location in the reserved block [no_provenance], which is never allocated ([AllocS] in
    [lang.v]): every access of non-zero size through it is UB. *)
Definition no_provenance : block := 1%positive.
Notation addr_ptr a := ((no_provenance, a%Z) : thin_ptr).

(** The provenance of a pointer: none for a pointer without provenance. *)
Definition provenance_of (l : thin_ptr) : option block := if decide (l.1 = no_provenance) then None else Some l.1.

Lemma provenance_of_default l : default no_provenance (provenance_of l) = l.1.
Proof. rewrite /provenance_of. by case_decide. Qed.

(** ** Powers of two *)
Definition is_pow2 (n : nat) : Prop := ∃ k, n = (2 ^ k)%nat.
Definition is_pow2b (n : nat) : bool := Nat.eqb (2 ^ Nat.log2 n) n.

Lemma is_pow2b_spec n : is_pow2b n = true ↔ is_pow2 n.
Proof.
  rewrite /is_pow2b Nat.eqb_eq. split.
  - intros <-. by eexists.
  - intros [k ->]. rewrite Nat.log2_pow2; [done|lia].
Qed.

Global Instance is_pow2_dec n : Decision (is_pow2 n).
Proof. refine (cast_if (decide (is_pow2b n = true))); by rewrite -is_pow2b_spec. Defined.

Lemma is_pow2_1 : is_pow2 1.
Proof. by exists 0%nat. Qed.

Lemma is_pow2_pos n : is_pow2 n → (0 < n)%nat.
Proof. intros [k ->]. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.

(** Of two powers of two, one divides the other. *)
Lemma is_pow2_divide_total a b : is_pow2 a → is_pow2 b → Nat.divide a b ∨ Nat.divide b a.
Proof.
  intros [i ->] [j ->]. destruct (Nat.le_ge_cases i j).
  - left. exists (2 ^ (j - i))%nat. rewrite -Nat.pow_add_r. f_equal. lia.
  - right. exists (2 ^ (i - j))%nat. rewrite -Nat.pow_add_r. f_equal. lia.
Qed.

Lemma lcm_divide_r a b : Nat.divide a b → Nat.lcm a b = b.
Proof.
  intros H. apply Nat.divide_antisym; [|apply Nat.divide_lcm_r].
  apply Nat.lcm_least; [done|apply Nat.divide_refl].
Qed.

Lemma lcm_divide_l a b : Nat.divide b a → Nat.lcm a b = a.
Proof. intros. rewrite Nat.lcm_comm. by apply lcm_divide_r. Qed.

(** The least common multiple of two powers of two is their maximum. *)
Lemma is_pow2_lcm a b : is_pow2 a → is_pow2 b → is_pow2 (Nat.lcm a b).
Proof.
  intros Ha Hb. destruct (is_pow2_divide_total a b Ha Hb) as [H|H].
  - by rewrite lcm_divide_r.
  - by rewrite lcm_divide_l.
Qed.

(** ** Sizes *)

(** The size of a pointer, in bytes. It is sealed, so that no proof depends on
    its value; only [PTR_SIZE_pos] is known. *)
Local Definition PTR_SIZE_def : nat := 8.
Local Definition PTR_SIZE_aux : seal (@PTR_SIZE_def). Proof. by eexists. Qed.
Definition PTR_SIZE : nat := PTR_SIZE_aux.(unseal).
Local Definition PTR_SIZE_unseal : PTR_SIZE = PTR_SIZE_def := PTR_SIZE_aux.(seal_eq).

Lemma PTR_SIZE_pos : (0 < PTR_SIZE)%nat.
Proof. rewrite PTR_SIZE_unseal /PTR_SIZE_def. lia. Qed.

(** The alignment of a pointer. It is sealed too; only [PTR_ALIGN_pow2] (so
    [PTR_ALIGN_pos]) and [PTR_ALIGN_divide] are known. *)
Local Definition PTR_ALIGN_def : nat := 8.
Local Definition PTR_ALIGN_aux : seal (@PTR_ALIGN_def). Proof. by eexists. Qed.
Definition PTR_ALIGN : nat := PTR_ALIGN_aux.(unseal).
Local Definition PTR_ALIGN_unseal : PTR_ALIGN = PTR_ALIGN_def := PTR_ALIGN_aux.(seal_eq).

Lemma PTR_ALIGN_pos : (0 < PTR_ALIGN)%nat.
Proof. rewrite PTR_ALIGN_unseal /PTR_ALIGN_def. lia. Qed.

Lemma PTR_ALIGN_divide : Nat.divide PTR_ALIGN PTR_SIZE.
Proof. rewrite PTR_ALIGN_unseal PTR_SIZE_unseal /PTR_ALIGN_def /PTR_SIZE_def. by exists 1%nat. Qed.

Lemma PTR_ALIGN_pow2 : is_pow2 PTR_ALIGN.
Proof. rewrite PTR_ALIGN_unseal /PTR_ALIGN_def. by exists 3%nat. Qed.

(** Integer types: signedness and size in bytes. *)
Record IntType := IntTy { int_signed : bool; int_size : nat }.

Global Instance IntType_eq_dec : EqDecision IntType.
Proof. solve_decision. Defined.

Definition usize : IntType := IntTy false PTR_SIZE.
Definition isize : IntType := IntTy true PTR_SIZE.
Definition i8 : IntType := IntTy true 1.
Definition i16 : IntType := IntTy true 2.
Definition i32 : IntType := IntTy true 4.
Definition i64 : IntType := IntTy true 8.
Definition u8 : IntType := IntTy false 1.
Definition u16 : IntType := IntTy false 2.
Definition u32 : IntType := IntTy false 4.
Definition u64 : IntType := IntTy false 8.

(** The alignment of an integer type: its size if it is a power of two (as for every
    MiniRust integer type), else 1. *)
Definition int_align (it : IntType) : nat :=
  if is_pow2b (int_size it) then int_size it else 1%nat.

Lemma int_align_pow2 it : is_pow2 (int_align it).
Proof.
  rewrite /int_align. destruct (is_pow2b (int_size it)) eqn:H; [|apply is_pow2_1].
  by apply is_pow2b_spec.
Qed.

Lemma int_align_divide it : Nat.divide (int_align it) (int_size it).
Proof. rewrite /int_align. destruct (is_pow2b _); [apply Nat.divide_refl|apply Nat.divide_1_l]. Qed.

(** The alignment of [usize] is that of a pointer (an exported fact about the sealed
    [PTR_SIZE] and [PTR_ALIGN]). *)
Lemma PTR_ALIGN_usize : int_align usize = PTR_ALIGN.
Proof. rewrite /int_align /usize /= PTR_ALIGN_unseal PTR_SIZE_unseal. done. Qed.

(** [2 ^ (8 * int_size it)] *)
Definition int_modulus (it : IntType) : Z := 256 ^ (Z.of_nat (int_size it)).

Definition int_in_range (it : IntType) (z : Z) : Prop :=
  if int_signed it then - (int_modulus it / 2) ≤ z < int_modulus it / 2
  else 0 ≤ z < int_modulus it.

Global Instance int_in_range_dec it z : Decision (int_in_range it z).
Proof. rewrite /int_in_range. destruct (int_signed it); apply _. Defined.

Lemma int_modulus_pos it : 0 < int_modulus it.
Proof. apply Z.pow_pos_nonneg; lia. Qed.

(** The sizes below [2 ^ 31] are [isize]s (an allocation of such a size is not UB). *)
Lemma int_in_range_isize_small (z : Z) : 0 ≤ z < 2 ^ 31 → int_in_range isize z.
Proof.
  rewrite /int_in_range /int_modulus /isize /= PTR_SIZE_unseal /PTR_SIZE_def.
  rewrite (_ : 256 ^ Z.of_nat 8 / 2 = 2 ^ 63); [|done]. intros. split; [lia|].
  apply (Z.lt_le_trans _ (2 ^ 31)); [lia|]. apply Z.pow_le_mono_r; lia.
Qed.

(** ** Valid addresses
A pointer is _valid_ if its address is non-null and in the range of [usize]
([ptr_valid]); the [n] bytes at [l] are at valid addresses, and so is the address right
after them, if [ptr_valid_range l n]. Allocations are at valid ranges ([AllocS] in
[lang.v]), so every pointer into an allocation (or right after it) is valid. *)
Definition ptr_valid_range (l : thin_ptr) (n : nat) : Prop :=
  0 < l.2 ∧ l.2 + Z.of_nat n < int_modulus usize.
Definition ptr_valid (l : thin_ptr) : Prop := ptr_valid_range l 0.

Global Instance ptr_valid_range_dec l n : Decision (ptr_valid_range l n).
Proof. rewrite /ptr_valid_range. apply _. Defined.

(** A sub-range of a valid range is valid. *)
Lemma ptr_valid_range_sub l n (o m : nat) :
  ptr_valid_range l n → (o + m ≤ n)%nat → ptr_valid_range (l.1, l.2 + Z.of_nat o) m.
Proof. rewrite /ptr_valid_range /=. lia. Qed.

Lemma ptr_valid_range_le l n m : ptr_valid_range l n → (m ≤ n)%nat → ptr_valid_range l m.
Proof. rewrite /ptr_valid_range. lia. Qed.

Lemma ptr_valid_range_valid l n : ptr_valid_range l n → ptr_valid l.
Proof. intros. by eapply ptr_valid_range_le; [|lia]. Qed.

(** ** Abstract bytes *)

(** A fragment of the provenance of a pointer (MiniRust's [ProvenanceFrag]): the block of
    the pointer and the position of the byte in the pointer. *)
Definition provenance_frag : Set := block * nat.

Inductive AbstractByte :=
| Uninit
| Init (b : Z) (p : option provenance_frag).  (* a byte, in [0, 256), with an optional provenance fragment *)

Global Instance AbstractByte_eq_dec : EqDecision AbstractByte.
Proof. solve_decision. Defined.
Global Instance AbstractByte_inhabited : Inhabited AbstractByte := populate Uninit.

(** The "less defined" order on bytes: [Uninit] is below everything. *)
Definition byte_le (b1 b2 : AbstractByte) : Prop := b1 = Uninit ∨ b1 = b2.
Definition bytes_le : list (AbstractByte) → list (AbstractByte) → Prop :=
  Forall2 byte_le.

(** ** Values *)

(** The metadata of a wide pointer value (MiniRust's [PointerMeta]): the number of elements of
    a slice, or the vtable pointer of a trait object. *)
Inductive ptr_vmeta : Set :=
| VMLen (n : Z)
| VMVtable (vtable : thin_ptr).

Global Instance ptr_vmeta_eq_dec : EqDecision ptr_vmeta.
Proof. solve_decision. Defined.

(** A pointer value is [VPtr l] (a thin pointer, MiniRust's [Pointer] without metadata) or
    [VWPtr l m] (a wide pointer, with the metadata [m]). *)
Inductive Value : Set :=
| VInt (z : Z)
| VBool (b : bool)
| VPtr (l : thin_ptr)
| VWPtr (l : thin_ptr) (m : ptr_vmeta)
| VTuple (vs : list Value)
| VVariant (tag : Z) (data : Value)
| VUnion (cs : list (list AbstractByte)).  (* MiniRust's [Union]: one byte list per chunk *)

Lemma Value_ind' (P : Value → Prop) :
  (∀ z, P (VInt z)) → (∀ b, P (VBool b)) → (∀ l, P (VPtr l)) → (∀ l m, P (VWPtr l m)) →
  (∀ vs, Forall P vs → P (VTuple vs)) →
  (∀ t d, P d → P (VVariant t d)) →
  (∀ cs, P (VUnion cs)) →
  ∀ v, P v.
Proof.
  intros Hi Hb Hp Hw Ht Hv Hu.
  refine (fix FIX v := match v with
    | VInt z => Hi z | VBool b => Hb b | VPtr l => Hp l | VWPtr l m => Hw l m
    | VTuple vs => Ht vs ((fix go vs := match vs return Forall P vs with
        | [] => @List.Forall_nil _ P | v :: vs => @List.Forall_cons _ P v vs (FIX v) (go vs) end) vs)
    | VVariant t d => Hv t d (FIX d)
    | VUnion cs => Hu cs
    end).
Qed.

Fixpoint Value_beq (v1 v2 : Value) : bool :=
  match v1, v2 with
  | VInt z1, VInt z2 => bool_decide (z1 = z2)
  | VBool b1, VBool b2 => bool_decide (b1 = b2)
  | VPtr l1, VPtr l2 => bool_decide (l1 = l2)
  | VWPtr l1 m1, VWPtr l2 m2 => bool_decide (l1 = l2) && bool_decide (m1 = m2)
  | VTuple vs1, VTuple vs2 =>
      (fix go vs1 vs2 := match vs1, vs2 with
        | [], [] => true
        | v1 :: vs1, v2 :: vs2 => Value_beq v1 v2 && go vs1 vs2
        | _, _ => false end) vs1 vs2
  | VVariant t1 d1, VVariant t2 d2 => bool_decide (t1 = t2) && Value_beq d1 d2
  | VUnion cs1, VUnion cs2 => bool_decide (cs1 = cs2)
  | _, _ => false
  end.

Lemma Value_beq_correct v1 v2 : Value_beq v1 v2 ↔ v1 = v2.
Proof.
  revert v2. induction v1 as [| | | |vs1 IH|t1 d1 IH|cs1] using Value_ind';
    intros [| | | |vs2|t2 d2|cs2]; simpl;
    rewrite ?andb_True ?bool_decide_spec; try naive_solver.
  revert vs2. induction IH as [|v1 vs1 Hv1 _ IH]; intros [|v2 vs2]; try naive_solver.
Qed.

Global Instance Value_eq_dec : EqDecision Value.
Proof.
  refine (λ v1 v2, cast_if (decide (Value_beq v1 v2))); by rewrite -Value_beq_correct.
Defined.

Global Instance Value_inhabited : Inhabited Value := populate (VTuple []).

(** ** MiniRust types *)

(** A discriminator (MiniRust's [Discriminator]): a decision tree that computes the
    discriminant of an enum from its bytes. [DBranch offset it fallback children] reads an
    integer of type [it] at offset [offset], and goes to the first child whose range [[lo, hi)]
    contains it, or else to [fallback]. *)
Inductive discr : Set :=
| DKnown (t : Z)
| DInvalid
| DBranch (offset : nat) (it : IntType) (fallback : discr) (children : list ((Z * Z) * discr)).

Lemma discr_ind' (P : discr → Prop) :
  (∀ t, P (DKnown t)) → P DInvalid →
  (∀ offset it fb ch, P fb → Forall (λ c, P c.2) ch → P (DBranch offset it fb ch)) →
  ∀ d, P d.
Proof.
  intros Hk Hi Hb.
  refine (fix FIX d := match d with
    | DKnown t => Hk t | DInvalid => Hi
    | DBranch offset it fb ch => Hb offset it fb ch (FIX fb)
        ((fix go ch := match ch return Forall (λ c, P c.2) ch with
          | [] => @List.Forall_nil _ _
          | (r, c) :: ch => @List.Forall_cons _ (λ c, P c.2) (r, c) ch (FIX c) (go ch) end) ch)
    end).
Qed.

Fixpoint discr_beq (d1 d2 : discr) : bool :=
  match d1, d2 with
  | DKnown t1, DKnown t2 => bool_decide (t1 = t2)
  | DInvalid, DInvalid => true
  | DBranch o1 it1 fb1 ch1, DBranch o2 it2 fb2 ch2 =>
      bool_decide (o1 = o2) && bool_decide (it1 = it2) && discr_beq fb1 fb2 &&
      (fix go ch1 ch2 := match ch1, ch2 with
        | [], [] => true
        | (r1, c1) :: ch1, (r2, c2) :: ch2 => bool_decide (r1 = r2) && discr_beq c1 c2 && go ch1 ch2
        | _, _ => false end) ch1 ch2
  | _, _ => false
  end.

Lemma discr_beq_correct d1 d2 : discr_beq d1 d2 ↔ d1 = d2.
Proof.
  revert d2. induction d1 as [t1| |o1 it1 fb1 ch1 IHfb IH] using discr_ind';
    intros [t2| |o2 it2 fb2 ch2]; simpl; rewrite ?andb_True ?bool_decide_spec; try naive_solver.
  cut ((fix go (ch1 ch2 : list ((Z * Z) * discr)) := match ch1, ch2 with
        | [], [] => true
        | (r1, c1) :: ch1, (r2, c2) :: ch2 => bool_decide (r1 = r2) && discr_beq c1 c2 && go ch1 ch2
        | _, _ => false end) ch1 ch2 ↔ ch1 = ch2).
  { rewrite IHfb. naive_solver. }
  revert ch2. induction IH as [|[r1 c1] ch1 Hc _ IH]; intros [|[r2 c2] ch2]; simpl;
    rewrite ?andb_True ?bool_decide_spec ?Hc ?IH; naive_solver.
Qed.

Global Instance discr_eq_dec : EqDecision discr.
Proof.
  refine (λ d1 d2, cast_if (decide (discr_beq d1 d2))); by rewrite -discr_beq_correct.
Defined.

(** The integers that a tagger writes to mark a variant (MiniRust's [Variant.tagger]):
    offset, type and value. *)
Definition tagger : Set := list (nat * IntType * Z).

(** *** Pointer types

The kind of the metadata of a pointer (MiniRust's [PointerMetaKind]): none (a thin pointer),
the length of a slice, or a vtable pointer (MiniRust's [VTablePointer(trait_name)] without
the trait name: vtables record no trait, [design_docs/vtables.md]). *)
Inductive meta_kind := MKThin | MKLen | MKVtable.

Global Instance meta_kind_eq_dec : EqDecision meta_kind.
Proof. solve_decision. Defined.

(** The layout of a struct (see [sl_mty] below): the offsets of its fields, its size and its
    alignment. *)
Record struct_layout := SL { sl_offsets : list nat; sl_size : nat; sl_align : nat }.

Global Instance struct_layout_eq_dec : EqDecision struct_layout.
Proof. solve_decision. Defined.

(** MiniRust's [LayoutStrategy] (the size and alignment of a type, as a function of the
    pointer metadata): sized, a slice (element size and alignment), a trait object (its size
    and alignment are those of its vtable), or a struct with an unsized tail (its head
    [struct_layout]). Its evaluation is [ls_size_align] in [minirust_ops.v]. *)
Inductive lay_strategy : Set :=
| LSSized (sz al : nat)
| LSSlice (esz al : nat)
| LSDyn
| LSTail (H : struct_layout) (t : lay_strategy).

Global Instance lay_strategy_eq_dec : EqDecision lay_strategy.
Proof. solve_decision. Defined.

(** The metadata kind of the pointers to a type of layout [ls] (MiniRust's
    [LayoutStrategy::meta_kind]). *)
Fixpoint ls_kind (ls : lay_strategy) : meta_kind :=
  match ls with
  | LSSized _ _ => MKThin
  | LSSlice _ _ => MKLen
  | LSDyn => MKVtable
  | LSTail _ t => ls_kind t
  end.

(** MiniRust's [Mutability] of a reference. *)
Inductive mutability := Immutable | Mutable.

Global Instance mutability_eq_dec : EqDecision mutability.
Proof. solve_decision. Defined.

(** MiniRust's [PointeeInfo] (without [unsafe_cells] and [unpin], which only the aliasing
    models use): the layout of the pointee, whether it is inhabited, and whether it is
    [Freeze] (it has no cell outside indirection). *)
Record pointee_info :=
  PointeeInfo { pi_layout : lay_strategy; pi_inhabited : bool; pi_freeze : bool }.

Global Instance pointee_info_eq_dec : EqDecision pointee_info.
Proof. solve_decision. Defined.

(** MiniRust's [PtrType]: references and boxes ("safe pointers", with their pointee), raw
    pointers (with their metadata kind), function pointers and stand-alone vtable pointers
    (without the trait name). *)
Inductive ptr_type :=
| PTRef (mutbl : mutability) (pointee : pointee_info)
| PTBox (pointee : pointee_info)
| PTRaw (k : meta_kind)
| PTFnPtr
| PTVTablePtr.

Global Instance ptr_type_eq_dec : EqDecision ptr_type.
Proof. solve_decision. Defined.

(** MiniRust's [PtrType::meta_kind] and [PtrType::safe_pointee]. *)
Definition pt_kind (pt : ptr_type) : meta_kind :=
  match pt with
  | PTRef _ pi | PTBox pi => ls_kind pi.(pi_layout)
  | PTRaw k => k
  | PTFnPtr | PTVTablePtr => MKThin
  end.
Arguments pt_kind !_ /.
Definition pt_safe_pointee (pt : ptr_type) : option pointee_info :=
  match pt with PTRef _ pi | PTBox pi => Some pi | _ => None end.

(** A tuple lists its fields with their offsets, and has a size and an alignment; the bytes
    not covered by a field are padding. An enum lists its variants: the MiniRust type of the
    payload, the offset of the payload, and the tagger; its discriminator reads the
    discriminant. This is MiniRust's [Variant { ty, tagger }] with [ty] the one-field tuple
    of the payload at its offset. *)
Inductive mty : Set :=
| MInt (it : IntType)
| MBool
| MPtr (pt : ptr_type)
| MTuple (fields : list (nat * mty)) (size align : nat)
| MEnum (variants : list (mty * nat * tagger)) (d : discr) (size align : nat)
| MUnion (fields : list (nat * mty)) (chunks : list (nat * nat)) (size align : nat).

Lemma mty_ind' (P : mty → Prop) :
  (∀ it, P (MInt it)) → P MBool → (∀ pt, P (MPtr pt)) →
  (∀ fs sz al, Forall (λ f, P f.2) fs → P (MTuple fs sz al)) →
  (∀ vars d sz al, Forall (λ v, P v.1.1) vars → P (MEnum vars d sz al)) →
  (∀ fs chs sz al, Forall (λ f, P f.2) fs → P (MUnion fs chs sz al)) →
  ∀ m, P m.
Proof.
  intros Hi Hb Hp Ht He Hu.
  refine (fix FIX m := match m with
    | MInt it => Hi it | MBool => Hb | MPtr pt => Hp pt
    | MTuple fs sz al => Ht fs sz al ((fix go fs := match fs return Forall (λ f, P f.2) fs with
        | [] => @List.Forall_nil _ _
        | (o, fm) :: fs => @List.Forall_cons _ (λ f, P f.2) (o, fm) fs (FIX fm) (go fs) end) fs)
    | MEnum vars d sz al => He vars d sz al ((fix go vars := match vars return Forall (λ v, P v.1.1) vars with
        | [] => @List.Forall_nil _ _
        | (vm, o, tg) :: vars => @List.Forall_cons _ (λ v, P v.1.1) (vm, o, tg) vars (FIX vm) (go vars) end) vars)
    | MUnion fs chs sz al => Hu fs chs sz al ((fix go fs := match fs return Forall (λ f, P f.2) fs with
        | [] => @List.Forall_nil _ _
        | (o, fm) :: fs => @List.Forall_cons _ (λ f, P f.2) (o, fm) fs (FIX fm) (go fs) end) fs)
    end).
Qed.

Fixpoint mty_beq (m1 m2 : mty) : bool :=
  match m1, m2 with
  | MInt it1, MInt it2 => bool_decide (it1 = it2)
  | MBool, MBool => true
  | MPtr pt1, MPtr pt2 => bool_decide (pt1 = pt2)
  | MTuple fs1 sz1 al1, MTuple fs2 sz2 al2 =>
      bool_decide (sz1 = sz2) && bool_decide (al1 = al2) &&
      (fix go fs1 fs2 := match fs1, fs2 with
        | [], [] => true
        | (o1, f1) :: fs1, (o2, f2) :: fs2 =>
            bool_decide (o1 = o2) && mty_beq f1 f2 && go fs1 fs2
        | _, _ => false end) fs1 fs2
  | MEnum vs1 d1 sz1 al1, MEnum vs2 d2 sz2 al2 =>
      bool_decide (d1 = d2) && bool_decide (sz1 = sz2) && bool_decide (al1 = al2) &&
      (fix go vs1 vs2 := match vs1, vs2 with
        | [], [] => true
        | (v1, o1, tg1) :: vs1, (v2, o2, tg2) :: vs2 =>
            mty_beq v1 v2 && bool_decide (o1 = o2) && bool_decide (tg1 = tg2) && go vs1 vs2
        | _, _ => false end) vs1 vs2
  | MUnion fs1 chs1 sz1 al1, MUnion fs2 chs2 sz2 al2 =>
      bool_decide (chs1 = chs2) && bool_decide (sz1 = sz2) && bool_decide (al1 = al2) &&
      (fix go fs1 fs2 := match fs1, fs2 with
        | [], [] => true
        | (o1, f1) :: fs1, (o2, f2) :: fs2 =>
            bool_decide (o1 = o2) && mty_beq f1 f2 && go fs1 fs2
        | _, _ => false end) fs1 fs2
  | _, _ => false
  end.

Lemma mty_beq_correct m1 m2 : mty_beq m1 m2 ↔ m1 = m2.
Proof.
  revert m2. induction m1 as [| | |fs1 sz1 al1 IH|vs1 d1 sz1 al1 IH|fs1 chs1 sz1 al1 IH] using mty_ind';
    intros [| | |fs2 sz2 al2|vs2 d2 sz2 al2|fs2 chs2 sz2 al2]; simpl;
    rewrite ?andb_True ?bool_decide_spec; try naive_solver.
  - cut ((fix go (fs1 fs2 : list (nat * mty)) := match fs1, fs2 with
        | [], [] => true
        | (o1, f1) :: fs1, (o2, f2) :: fs2 =>
            bool_decide (o1 = o2) && mty_beq f1 f2 && go fs1 fs2
        | _, _ => false end) fs1 fs2 ↔ fs1 = fs2); [naive_solver|].
    revert fs2. induction IH as [|[o1 f1] fs1 Hf1 _ IH]; intros [|[o2 f2] fs2]; try naive_solver.
  - cut ((fix go (vs1 vs2 : list (mty * nat * tagger)) := match vs1, vs2 with
        | [], [] => true
        | (v1, o1, tg1) :: vs1, (v2, o2, tg2) :: vs2 =>
            mty_beq v1 v2 && bool_decide (o1 = o2) && bool_decide (tg1 = tg2) && go vs1 vs2
        | _, _ => false end) vs1 vs2 ↔ vs1 = vs2); [naive_solver|].
    revert vs2. induction IH as [|[[v1 o1] tg1] vs1 Hv1 _ IH]; intros [|[[v2 o2] tg2] vs2];
      simpl; rewrite ?andb_True ?bool_decide_spec; try naive_solver.
  - cut ((fix go (fs1 fs2 : list (nat * mty)) := match fs1, fs2 with
        | [], [] => true
        | (o1, f1) :: fs1, (o2, f2) :: fs2 =>
            bool_decide (o1 = o2) && mty_beq f1 f2 && go fs1 fs2
        | _, _ => false end) fs1 fs2 ↔ fs1 = fs2); [naive_solver|].
    revert fs2. induction IH as [|[o1 f1] fs1 Hf1 _ IH]; intros [|[o2 f2] fs2]; try naive_solver.
Qed.

Global Instance mty_eq_dec : EqDecision mty.
Proof.
  refine (λ m1 m2, cast_if (decide (mty_beq m1 m2))); by rewrite -mty_beq_correct.
Defined.
Global Instance mty_inhabited : Inhabited mty := populate MBool.

(** Integer types, discriminators and MiniRust types are countable, the last two through
    trees ([gen_tree]): the id of a cell of a trait object encodes the MiniRust type of its
    contents ([pcell_key], [prophecy/syn_type.v]). *)
Global Instance IntType_countable : Countable IntType.
Proof.
  refine (inj_countable' (λ it, (int_signed it, int_size it)) (λ p, IntTy p.1 p.2) _).
  by intros [].
Qed.

Global Instance meta_kind_countable : Countable meta_kind.
Proof.
  refine (inj_countable' (λ k, match k with MKThin => 0 | MKLen => 1 | MKVtable => 2 end)%nat
    (λ n, match n with 0 => MKThin | 1 => MKLen | _ => MKVtable end)%nat _).
  by intros [].
Qed.

Global Instance struct_layout_countable : Countable struct_layout.
Proof.
  refine (inj_countable' (λ L, (L.(sl_offsets), L.(sl_size), L.(sl_align)))
    (λ p, SL p.1.1 p.1.2 p.2) _).
  by intros [].
Qed.

Fixpoint ls_to_tree (ls : lay_strategy) : gen_tree (nat + struct_layout) :=
  match ls with
  | LSSized sz al => GenNode 0 [GenLeaf (inl sz); GenLeaf (inl al)]
  | LSSlice esz al => GenNode 1 [GenLeaf (inl esz); GenLeaf (inl al)]
  | LSDyn => GenNode 2 []
  | LSTail H t => GenNode 3 [GenLeaf (inr H); ls_to_tree t]
  end.

Fixpoint tree_to_ls (t : gen_tree (nat + struct_layout)) : lay_strategy :=
  match t with
  | GenNode 0 [GenLeaf (inl sz); GenLeaf (inl al)] => LSSized sz al
  | GenNode 1 [GenLeaf (inl esz); GenLeaf (inl al)] => LSSlice esz al
  | GenNode 3 [GenLeaf (inr H); t] => LSTail H (tree_to_ls t)
  | _ => LSDyn
  end.

Global Instance lay_strategy_countable : Countable lay_strategy.
Proof.
  refine (inj_countable' ls_to_tree tree_to_ls _).
  induction x as [| | |H t IH]; simpl; by rewrite ?IH.
Qed.

Global Instance ptr_type_countable : Countable ptr_type.
Proof.
  refine (inj_countable'
    (λ pt, match pt with
      | PTRef m pi => inl (inl (inl (bool_decide (m = Mutable), pi.(pi_layout), pi.(pi_inhabited),
          pi.(pi_freeze))))
      | PTBox pi => inl (inl (inr (pi.(pi_layout), pi.(pi_inhabited), pi.(pi_freeze))))
      | PTRaw k => inl (inr k)
      | PTFnPtr => inr true
      | PTVTablePtr => inr false
      end)
    (λ c, match c with
      | inl (inl (inl (b, ls, inh, frz))) =>
          PTRef (if b then Mutable else Immutable) (PointeeInfo ls inh frz)
      | inl (inl (inr (ls, inh, frz))) => PTBox (PointeeInfo ls inh frz)
      | inl (inr k) => PTRaw k
      | inr true => PTFnPtr
      | inr false => PTVTablePtr
      end) _).
  by intros [[] []|[]| | |].
Qed.

Fixpoint discr_to_tree (d : discr) : gen_tree (Z + nat + IntType) :=
  match d with
  | DKnown t => GenNode 0 [GenLeaf (inl (inl t))]
  | DInvalid => GenNode 1 []
  | DBranch offset it fb ch => GenNode 2 (GenLeaf (inl (inr offset)) :: GenLeaf (inr it) :: discr_to_tree fb ::
      (fix go ch := match ch with
        | [] => [] | (r, c) :: ch => GenNode 0 [GenLeaf (inl (inl r.1)); GenLeaf (inl (inl r.2)); discr_to_tree c] :: go ch
        end) ch)
  end.

Fixpoint tree_to_discr (t : gen_tree (Z + nat + IntType)) : discr :=
  match t with
  | GenNode 0 [GenLeaf (inl (inl z))] => DKnown z
  | GenNode 2 (GenLeaf (inl (inr offset)) :: GenLeaf (inr it) :: fb :: ch) =>
      DBranch offset it (tree_to_discr fb) ((fix go ch := match ch with
        | GenNode _ [GenLeaf (inl (inl lo)); GenLeaf (inl (inl hi)); c] :: ch => ((lo, hi), tree_to_discr c) :: go ch
        | _ => [] end) ch)
  | _ => DInvalid
  end.

Global Instance discr_countable : Countable discr.
Proof.
  refine (inj_countable' discr_to_tree tree_to_discr _).
  induction x as [| |offset it fb ch IHfb IH] using discr_ind'; [done|done|]. simpl. rewrite IHfb. f_equal.
  induction IH as [|[[lo hi] c] ch Hc _ IH]; [done|]. simpl. by rewrite Hc IH.
Qed.

Definition mty_leaf : Type := nat + IntType + discr + tagger + list (nat * nat).

Fixpoint mty_to_tree (m : mty) : gen_tree mty_leaf :=
  match m with
  | MInt it => GenNode 0 [GenLeaf (inl (inl (inl (inr it))))]
  | MBool => GenNode 1 []
  | MPtr pt => GenNode 2 [GenLeaf (inl (inl (inl (inl (encode_nat pt)))))]
  | MTuple fs sz al => GenNode 3 (GenLeaf (inl (inl (inl (inl sz)))) :: GenLeaf (inl (inl (inl (inl al)))) ::
      (fix go fs := match fs with
        | [] => [] | (o, f) :: fs => GenNode 0 [GenLeaf (inl (inl (inl (inl o)))); mty_to_tree f] :: go fs
        end) fs)
  | MEnum vs d sz al => GenNode 4 (GenLeaf (inl (inl (inl (inl sz)))) :: GenLeaf (inl (inl (inl (inl al)))) ::
      GenLeaf (inl (inl (inr d))) ::
      (fix go vs := match vs with
        | [] => [] | (v, o, tg) :: vs =>
            GenNode 0 [mty_to_tree v; GenLeaf (inl (inl (inl (inl o)))); GenLeaf (inl (inr tg))] :: go vs
        end) vs)
  | MUnion fs chs sz al => GenNode 5 (GenLeaf (inl (inl (inl (inl sz)))) :: GenLeaf (inl (inl (inl (inl al)))) ::
      GenLeaf (inr chs) ::
      (fix go fs := match fs with
        | [] => [] | (o, f) :: fs => GenNode 0 [GenLeaf (inl (inl (inl (inl o)))); mty_to_tree f] :: go fs
        end) fs)
  end.

Fixpoint tree_to_mty (t : gen_tree mty_leaf) : mty :=
  match t with
  | GenNode 0 [GenLeaf (inl (inl (inl (inr it))))] => MInt it
  | GenNode 2 [GenLeaf (inl (inl (inl (inl n))))] =>
      match decode_nat n with Some pt => MPtr pt | None => MBool end
  | GenNode 3 (GenLeaf (inl (inl (inl (inl sz)))) :: GenLeaf (inl (inl (inl (inl al)))) :: fs) =>
      MTuple ((fix go fs := match fs with
        | GenNode _ [GenLeaf (inl (inl (inl (inl o)))); f] :: fs => (o, tree_to_mty f) :: go fs
        | _ => [] end) fs) sz al
  | GenNode 4 (GenLeaf (inl (inl (inl (inl sz)))) :: GenLeaf (inl (inl (inl (inl al)))) ::
      GenLeaf (inl (inl (inr d))) :: vs) =>
      MEnum ((fix go vs := match vs with
        | GenNode _ [v; GenLeaf (inl (inl (inl (inl o)))); GenLeaf (inl (inr tg))] :: vs =>
            (tree_to_mty v, o, tg) :: go vs
        | _ => [] end) vs) d sz al
  | GenNode 5 (GenLeaf (inl (inl (inl (inl sz)))) :: GenLeaf (inl (inl (inl (inl al)))) ::
      GenLeaf (inr chs) :: fs) =>
      MUnion ((fix go fs := match fs with
        | GenNode _ [GenLeaf (inl (inl (inl (inl o)))); f] :: fs => (o, tree_to_mty f) :: go fs
        | _ => [] end) fs) chs sz al
  | _ => MBool
  end.

Global Instance mty_countable : Countable mty.
Proof.
  refine (inj_countable' mty_to_tree tree_to_mty _).
  induction x as [| | |fs sz al IH|vs d sz al IH|fs chs sz al IH] using mty_ind'; try done; simpl.
  - by rewrite decode_encode_nat.
  - f_equal. induction IH as [|[o f] fs Hf _ IH]; [done|]. simpl in *. by rewrite Hf IH.
  - f_equal. induction IH as [|[[v o] tg] vs Hv _ IH]; [done|]. simpl in *. by rewrite Hv IH.
  - f_equal. induction IH as [|[o f] fs Hf _ IH]; [done|]. simpl in *. by rewrite Hf IH.
Qed.

(** The size of a pointer: one or (wide pointers) two machine words. *)
Definition pt_size (pt : ptr_type) : nat := if pt_kind pt is MKThin then PTR_SIZE else 2 * PTR_SIZE.
Arguments pt_size !_ /.

Definition mty_size (m : mty) : nat :=
  match m with
  | MInt it => int_size it
  | MBool => 1
  | MPtr pt => pt_size pt
  | MTuple _ sz _ | MEnum _ _ sz _ | MUnion _ _ sz _ => sz
  end.

Definition mty_align (m : mty) : nat :=
  match m with
  | MInt it => int_align it
  | MBool => 1
  | MPtr _ => PTR_ALIGN
  | MTuple _ _ al | MEnum _ _ _ al | MUnion _ _ _ al => al
  end.

(** *** Discriminators *)

(** Running a discriminator with a reader [rd] of the integers at given offsets. [None]
    (a failing read, or [DInvalid]) is UB. *)
Fixpoint discr_eval (rd : nat → IntType → option Z) (d : discr) : option Z :=
  match d with
  | DKnown t => Some t
  | DInvalid => None
  | DBranch offset it fb ch =>
      z ← rd offset it;
      (fix go ch := match ch with
        | [] => discr_eval rd fb
        | ((lo, hi), c) :: ch => if decide (lo ≤ z < hi) then discr_eval rd c else go ch
        end) ch
  end.

(** The reads of all the branches of a discriminator (on any path). *)
Fixpoint discr_reads (d : discr) : list (nat * IntType) :=
  match d with
  | DBranch offset it fb ch =>
      (offset, it) :: discr_reads fb ++
      (fix go ch := match ch with [] => [] | (_, c) :: ch => discr_reads c ++ go ch end) ch
  | _ => []
  end.

(** The length of the longest path. *)
Fixpoint discr_depth (d : discr) : nat :=
  match d with
  | DBranch _ _ fb ch =>
      S (Nat.max (discr_depth fb)
        ((fix go ch : nat := match ch with [] => 0%nat | (_, c) :: ch => Nat.max (discr_depth c) (go ch) end) ch))
  | _ => 0%nat
  end.

Lemma discr_eval_branch rd offset it fb ch :
  discr_eval rd (DBranch offset it fb ch) =
    z ← rd offset it;
    match list_find (λ c, c.1.1 ≤ z < c.1.2) ch with
    | Some (_, (_, c)) => discr_eval rd c | None => discr_eval rd fb end.
Proof.
  simpl. destruct (rd offset it) as [z|]; simpl; [|done].
  induction ch as [|[[lo hi] c] ch IH]; simpl; [done|]. case_decide; [done|].
  rewrite IH. by destruct (list_find _ ch) as [[??]|].
Qed.

Lemma elem_of_discr_reads_branch offset it fb ch r :
  r ∈ discr_reads (DBranch offset it fb ch) ↔
    r = (offset, it) ∨ r ∈ discr_reads fb ∨ ∃ c, c ∈ ch ∧ r ∈ discr_reads c.2.
Proof.
  simpl. rewrite elem_of_cons elem_of_app. f_equiv. f_equiv.
  induction ch as [|[rc c] ch IH]; simpl.
  - split; [by intros ?%elem_of_nil|]. intros (? & ?%elem_of_nil & _). done.
  - rewrite elem_of_app IH. split.
    + intros [Hr|(c' & Hc' & Hr)]; [exists (rc, c); split; [left|]; done|].
      exists c'. split; [by right|done].
    + intros (c' & [->|Hc']%elem_of_cons & Hr); [by left|]. right. by exists c'.
Qed.

Lemma discr_eval_branch_child rd offset it fb ch :
  discr_eval rd (DBranch offset it fb ch) =
    z ← rd offset it;
    discr_eval rd (match list_find (λ c, c.1.1 ≤ z < c.1.2) ch with
      | Some (_, (_, c)) => c | None => fb end).
Proof.
  rewrite discr_eval_branch. destruct (rd offset it); simpl; [|done].
  by destruct (list_find _ ch) as [[?[??]]|].
Qed.

(** Two readers that agree on the reads of a discriminator give the same result. *)
Lemma discr_eval_agree rd rd' d :
  (∀ offset it, (offset, it) ∈ discr_reads d → rd offset it = rd' offset it) →
  discr_eval rd d = discr_eval rd' d.
Proof.
  induction d as [t| |offset it fb ch IHfb IH] using discr_ind'; intros Hag; [done|done|].
  rewrite !discr_eval_branch Hag; [|apply elem_of_discr_reads_branch; by left].
  destruct (rd' offset it) as [z|]; simpl; [|done].
  destruct (list_find _ ch) as [[k [r c]]|] eqn:Hf.
  - apply list_find_Some in Hf as (Hk & _ & _).
    apply (Forall_lookup_1 _ _ _ _ IH Hk). intros offset' it' Hr. apply Hag.
    apply elem_of_discr_reads_branch. right. right. exists (r, c).
    split; [by eapply elem_of_list_lookup_2|done].
  - apply IHfb. intros offset' it' Hr. apply Hag, elem_of_discr_reads_branch. by right; left.
Qed.

(** A reader that extends [rd] (on the reads where [rd] succeeds) gives the same result
    when [rd] gives one. *)
Lemma discr_eval_ext rd rd' d t :
  (∀ offset it z, rd offset it = Some z → rd' offset it = Some z) →
  discr_eval rd d = Some t → discr_eval rd' d = Some t.
Proof.
  intros Hext. induction d as [t'| |offset it fb ch IHfb IH] using discr_ind'; [done|done|].
  rewrite !discr_eval_branch. destruct (rd offset it) as [z|] eqn:Hz; simpl; [|done].
  rewrite (Hext _ _ _ Hz) /=.
  destruct (list_find _ ch) as [[k [r c]]|] eqn:Hf; [|apply IHfb].
  apply list_find_Some in Hf as (Hk & _ & _). apply (Forall_lookup_1 _ _ _ _ IH Hk).
Qed.

(** The reader of the integers written by a tagger. *)
Fixpoint tagger_reader (tg : tagger) (offset : nat) (it : IntType) : option Z :=
  match tg with
  | [] => None
  | (o, it', z) :: tg => if decide (o = offset ∧ it' = it) then Some z else tagger_reader tg offset it
  end.

Lemma tagger_reader_Some tg offset it z :
  tagger_reader tg offset it = Some z → (offset, it, z) ∈ tg.
Proof.
  induction tg as [|[[o it'] z'] tg IH]; simpl; [done|].
  case_decide as Heq; [destruct Heq as [-> ->]; intros [= ->]; by left|].
  intros ?. right. by apply IH.
Qed.

(** ** Possible bytes and valid reads

A possible-bytes description [p : pbytes] describes a set of byte lists ([pb_sem], in
[lang/pbytes.v]): [PBAny n] any [n] bytes (cells, padding, uninitialized bytes);
[PBInt it lo hi] the encoding of an integer of [it] in [[lo, hi)]; [PBBool] a Boolean;
[PBPtr] a valid pointer; [PBTuple fs sz] [sz] bytes with the field descriptions [fs] at
their offsets (any bytes elsewhere); [PBEnum d vs sz] [sz] bytes from which the
discriminator [d] reads some variant [i], whose payload description [vs !! i] holds at its
offset. The syntactic types have descriptions ([syn_pbytes] in [prophecy/syn_type.v]), and
so do the MiniRust types ([mty_pbytes]). The descriptions are data, so the checks on them
(the niche checks of the discriminators of enums) are decidable.

[pb_read p offset it = Some (lo, hi)]: in every byte list of [p], the integer of type [it] at
the offset [offset] is in [[lo, hi)] ([pb_read_sound]; an over-approximation: [None] is
unknown). The niches of a payload are the integers outside these ranges: the null address
of a pointer, the integers [2..] at a Boolean. The bytes of an enum, of padding and of a
cell have no valid reads (no niche of a niche, no niche in a cell). The valid reads of a
MiniRust type are those of its description ([mty_vread]). *)
Definition int_lo (it : IntType) : Z := if int_signed it then - (int_modulus it / 2) else 0.
Definition int_hi (it : IntType) : Z :=
  if int_signed it then int_modulus it / 2 else int_modulus it.

Inductive pbytes : Set :=
| PBAny (n : nat)
| PBInt (it : IntType) (lo hi : Z)
| PBBool
| PBPtr
| PBTuple (fs : list (nat * pbytes)) (sz : nat)
| PBEnum (d : discr) (vs : list (nat * pbytes)) (sz : nat).

Lemma pbytes_ind' (P : pbytes → Prop) :
  (∀ n, P (PBAny n)) → (∀ it lo hi, P (PBInt it lo hi)) → P PBBool → P PBPtr →
  (∀ fs sz, Forall (λ f, P f.2) fs → P (PBTuple fs sz)) →
  (∀ d vs sz, Forall (λ v, P v.2) vs → P (PBEnum d vs sz)) →
  ∀ p, P p.
Proof.
  intros Ha Hi Hb Hp Ht He.
  refine (fix FIX p := match p with
    | PBAny n => Ha n | PBInt it lo hi => Hi it lo hi | PBBool => Hb | PBPtr => Hp
    | PBTuple fs sz => Ht fs sz ((fix go fs := match fs return Forall (λ f, P f.2) fs with
        | [] => @List.Forall_nil _ _
        | (o, f) :: fs => @List.Forall_cons _ (λ f, P f.2) (o, f) fs (FIX f) (go fs) end) fs)
    | PBEnum d vs sz => He d vs sz ((fix go vs := match vs return Forall (λ v, P v.2) vs with
        | [] => @List.Forall_nil _ _
        | (o, v) :: vs => @List.Forall_cons _ (λ v, P v.2) (o, v) vs (FIX v) (go vs) end) vs)
    end).
Qed.

Definition pb_size (p : pbytes) : nat :=
  match p with
  | PBAny n => n
  | PBInt it _ _ => int_size it
  | PBBool => 1
  | PBPtr => PTR_SIZE
  | PBTuple _ sz | PBEnum _ _ sz => sz
  end.

Fixpoint pb_read (p : pbytes) (offset : nat) (it : IntType) : option (Z * Z) :=
  match p with
  | PBInt it' lo hi =>
      if decide (offset = 0%nat ∧ it' = it ∧ (0 < int_size it)%nat) then Some (lo, hi) else None
  | PBBool => if decide (offset = 0%nat ∧ int_size it = 1%nat) then Some (0, 2) else None
  | PBPtr => if decide (offset = 0%nat ∧ it = usize) then Some (1, int_modulus usize) else None
  | PBTuple fs _ =>
      (fix go fs := match fs with
        | [] => None
        | (o, f) :: fs =>
            if decide (o ≤ offset ∧ offset + int_size it ≤ o + pb_size f)%nat
            then pb_read f (offset - o) it else go fs
        end) fs
  | PBAny _ | PBEnum _ _ _ => None
  end.

(** Two descriptions with the same valid reads. *)
Definition pb_read_eq (p p' : pbytes) : Prop := ∀ offset it, pb_read p offset it = pb_read p' offset it.
(** The valid reads of [p] are valid reads of [p']. *)
Definition pb_read_le (p p' : pbytes) : Prop :=
  ∀ offset it r, pb_read p offset it = Some r → pb_read p' offset it = Some r.

Lemma pb_read_tuple fs sz offset it r :
  pb_read (PBTuple fs sz) offset it = Some r →
  ∃ k o f, fs !! k = Some (o, f) ∧ (o ≤ offset ∧ offset + int_size it ≤ o + pb_size f)%nat ∧
    pb_read f (offset - o) it = Some r.
Proof.
  simpl. induction fs as [|[o f] fs IH]; [done|]. case_decide.
  - intros Hr. by exists 0%nat, o, f.
  - intros (k & o' & f' & ? & ? & ?)%IH. by exists (S k), o', f'.
Qed.

(** A valid read reads some bytes. *)
Lemma pb_read_pos p offset it r : pb_read p offset it = Some r → (0 < int_size it)%nat.
Proof.
  revert offset. induction p as [n|it' lo hi| | |fs sz IH|d vs sz IH] using pbytes_ind'; intros offset.
  - done.
  - simpl. case_decide as H; [|done]. lia.
  - simpl. case_decide as H; [|done]. lia.
  - simpl. case_decide as H; [|done]. destruct H as [_ ->]. intros _. apply PTR_SIZE_pos.
  - intros (k & o & f & Hk & Hin & Hr)%pb_read_tuple.
    exact (Forall_lookup_1 _ _ _ _ IH Hk _ Hr).
  - done.
Qed.

Lemma pb_read_le_refl p : pb_read_le p p.
Proof. by intros ???. Qed.

(** The valid reads of a tuple are those of its fields. *)
Lemma pb_read_le_tuple offsets ps ps' sz sz' :
  Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_le p p') ps ps' →
  pb_read_le (PBTuple (zip offsets ps) sz) (PBTuple (zip offsets ps') sz').
Proof.
  intros Hps offset it r. simpl. revert offsets.
  induction Hps as [|p p' ps ps' [Hs Hr] _ IH]; intros [|o offsets]; [done..|]. simpl.
  rewrite Hs. case_decide; [apply Hr|apply IH].
Qed.

Lemma pb_read_eq_tuple offsets ps ps' sz sz' :
  Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_eq p p') ps ps' →
  pb_read_eq (PBTuple (zip offsets ps) sz) (PBTuple (zip offsets ps') sz').
Proof.
  intros Hps offset it. simpl. revert offsets.
  induction Hps as [|p p' ps ps' [Hs Hr] _ IH]; intros [|o offsets]; [done..|]. simpl.
  rewrite Hs. case_decide; [apply Hr|apply IH].
Qed.

(** The description of a pointer: a valid address, and for a wide pointer the metadata at
    the offset [PTR_SIZE] (a [usize] length or a valid vtable pointer). *)
Definition pt_pbytes (pt : ptr_type) : pbytes :=
  match pt_kind pt with
  | MKThin => PBPtr
  | MKLen => PBTuple [(0%nat, PBPtr); (PTR_SIZE, PBInt usize (int_lo usize) (int_hi usize))] (2 * PTR_SIZE)
  | MKVtable => PBTuple [(0%nat, PBPtr); (PTR_SIZE, PBPtr)] (2 * PTR_SIZE)
  end.
Arguments pt_pbytes !_ /.

(** The description of a MiniRust type: the payloads of an enum at their offsets. *)
Fixpoint mty_pbytes (m : mty) : pbytes :=
  match m with
  | MInt it => PBInt it (int_lo it) (int_hi it)
  | MBool => PBBool
  | MPtr pt => pt_pbytes pt
  | MTuple fs sz _ =>
      PBTuple ((fix go fs := match fs with
        | [] => [] | (o, f) :: fs => (o, mty_pbytes f) :: go fs end) fs) sz
  | MEnum vars d sz _ =>
      PBEnum d ((fix go vars := match vars with
        | [] => [] | (vm, o, _) :: vars => (o, mty_pbytes vm) :: go vars end) vars) sz
  | MUnion _ _ sz _ => PBAny sz  (* no validity, so no valid read and no niche *)
  end.

Lemma mty_pbytes_tuple fs sz al :
  mty_pbytes (MTuple fs sz al) = PBTuple ((λ f, (f.1, mty_pbytes f.2)) <$> fs) sz.
Proof. simpl. f_equal. induction fs as [|[o f] fs IH]; [done|]. by rewrite /= IH. Qed.

Lemma mty_pbytes_enum vars d sz al :
  mty_pbytes (MEnum vars d sz al) = PBEnum d ((λ v, (v.1.2, mty_pbytes v.1.1)) <$> vars) sz.
Proof. simpl. f_equal. induction vars as [|[[vm o] tg] vars IH]; [done|]. by rewrite /= IH. Qed.

Lemma mty_pbytes_zip offsets ms sz al :
  mty_pbytes (MTuple (zip offsets ms) sz al) = PBTuple (zip offsets (mty_pbytes <$> ms)) sz.
Proof.
  rewrite mty_pbytes_tuple. f_equal. revert ms. induction offsets as [|o offsets IH]; intros [|m ms];
    [done..|]. simpl. f_equal. apply IH.
Qed.

Lemma pb_size_pt pt : pb_size (pt_pbytes pt) = pt_size pt.
Proof. rewrite /pt_pbytes /pt_size. by destruct (pt_kind pt). Qed.

Lemma pb_size_mty m : pb_size (mty_pbytes m) = mty_size m.
Proof. destruct m; try done. apply pb_size_pt. Qed.

(** The valid reads of a MiniRust type. *)
Definition mty_vread (m : mty) (offset : nat) (it : IntType) : option (Z * Z) :=
  pb_read (mty_pbytes m) offset it.

(** The child of a branch for the integers in [[lo, hi)]: the first child whose range meets
    [[lo, hi)], if it contains it, or the fallback if no child meets it; [None] if the
    integers in [[lo, hi)] do not all go to the same child. *)
Fixpoint vr_pick (fb : discr) (ch : list ((Z * Z) * discr)) (lo hi : Z) : option discr :=
  match ch with
  | [] => Some fb
  | ((clo, chi), c) :: ch =>
      if decide (hi ≤ clo ∨ chi ≤ lo) then vr_pick fb ch lo hi
      else if decide (clo ≤ lo ∧ hi ≤ chi) then Some c else None
  end.

(** The discriminator checks are stated over the descriptions of the payloads: a variant is
    the description of its payload, the offset of the payload and its tagger. The checks
    of the MiniRust types ([discr_uniform], [discr_ok]) are those of the descriptions of
    their payloads ([vars_pb]); those of the syntactic types are against their possible
    bytes ([discr_valid]). *)

(** The read [(offset, it)] of a branch (with fallback [fb] and children [ch]) is _uniform_
    for the variant [v]: it is disjoint from its payload, or it is at a valid read of the
    payload whose child does not depend on the payload. *)
Definition read_uniform_pb (offset : nat) (it : IntType) (fb : discr) (ch : list ((Z * Z) * discr))
    (v : pbytes * nat * tagger) : Prop :=
  (offset + int_size it ≤ v.1.2 ∨ v.1.2 + pb_size v.1.1 ≤ offset)%nat ∨
  (v.1.2 ≤ offset)%nat ∧
  match pb_read v.1.1 (offset - v.1.2) it with
  | Some (lo, hi) => is_Some (vr_pick fb ch lo hi)
  | None => False
  end.

Global Instance read_uniform_pb_dec offset it fb ch v : Decision (read_uniform_pb offset it fb ch v).
Proof. rewrite /read_uniform_pb. destruct (pb_read _ _ _) as [[lo hi]|]; apply _. Defined.

(** Every read of every branch of the discriminator is of a positive size (as MiniRust's
    integer types, [IntType::check_wf] in [spec/lang/well-formed.md]), within the size and
    uniform for every variant. *)
Fixpoint discr_uniform_pbb (vars : list (pbytes * nat * tagger)) (sz : nat) (d : discr) : bool :=
  match d with
  | DBranch offset it fb ch =>
      bool_decide (0 < int_size it)%nat && bool_decide (offset + int_size it ≤ sz)%nat &&
      bool_decide (Forall (read_uniform_pb offset it fb ch) vars) && discr_uniform_pbb vars sz fb &&
      (fix go ch := match ch with [] => true | (_, c) :: ch => discr_uniform_pbb vars sz c && go ch end) ch
  | _ => true
  end.
Definition discr_uniform_pb (vars : list (pbytes * nat * tagger)) (sz : nat) (d : discr) : Prop :=
  discr_uniform_pbb vars sz d.
Global Instance discr_uniform_pb_dec vars sz d : Decision (discr_uniform_pb vars sz d).
Proof. rewrite /discr_uniform_pb. apply _. Defined.

Lemma discr_uniform_pb_branch vars sz offset it fb ch :
  discr_uniform_pb vars sz (DBranch offset it fb ch) ↔
    (0 < int_size it)%nat ∧ (offset + int_size it ≤ sz)%nat ∧ Forall (read_uniform_pb offset it fb ch) vars ∧
    discr_uniform_pb vars sz fb ∧ Forall (λ c, discr_uniform_pb vars sz c.2) ch.
Proof.
  rewrite /discr_uniform_pb /= !andb_True !bool_decide_spec.
  match goal with |- context [Is_true (?F ch)] =>
    assert (HF : Is_true (F ch) ↔ Forall (λ c, Is_true (discr_uniform_pbb vars sz c.2)) ch) end.
  { induction ch as [|[r c] ch IH]; simpl; [split; [constructor|done]|].
    rewrite andb_True IH Forall_cons. done. }
  rewrite HF. tauto.
Qed.

(** The reads of a uniform discriminator are within the size. *)
Lemma discr_uniform_pb_reads vars sz d offset it :
  discr_uniform_pb vars sz d → (offset, it) ∈ discr_reads d → (offset + int_size it ≤ sz)%nat.
Proof.
  induction d as [t| |offset' it' fb ch IHfb IH] using discr_ind'; simpl;
    [by intros _ ?%elem_of_nil|by intros _ ?%elem_of_nil|].
  rewrite discr_uniform_pb_branch. intros (_ & Hb & _ & Hufb & Huch).
  intros [[= -> ->]|[Hr|(c & Hc & Hr)]]%elem_of_discr_reads_branch; [done|by apply IHfb|].
  apply elem_of_list_lookup in Hc as [k Hk].
  by apply (Forall_lookup_1 _ _ _ _ IH Hk); [apply (Forall_lookup_1 _ _ _ _ Huch Hk)|].
Qed.

(** The reads of a uniform discriminator are of a positive size. *)
Lemma discr_uniform_pb_reads_pos vars sz d offset it :
  discr_uniform_pb vars sz d → (offset, it) ∈ discr_reads d → (0 < int_size it)%nat.
Proof.
  induction d as [t| |offset' it' fb ch IHfb IH] using discr_ind'; simpl;
    [by intros _ ?%elem_of_nil|by intros _ ?%elem_of_nil|].
  rewrite discr_uniform_pb_branch. intros (Hb & _ & _ & Hufb & Huch).
  intros [[= -> ->]|[Hr|(c & Hc & Hr)]]%elem_of_discr_reads_branch; [done|by apply IHfb|].
  apply elem_of_list_lookup in Hc as [k Hk].
  by apply (Forall_lookup_1 _ _ _ _ IH Hk); [apply (Forall_lookup_1 _ _ _ _ Huch Hk)|].
Qed.

(** A read of a uniform discriminator is disjoint from each payload, or at a valid read of
    it. *)
Lemma discr_uniform_pb_read vars sz d offset it v :
  discr_uniform_pb vars sz d → (offset, it) ∈ discr_reads d → v ∈ vars →
  (offset + int_size it ≤ v.1.2 ∨ v.1.2 + pb_size v.1.1 ≤ offset)%nat ∨
  (v.1.2 ≤ offset)%nat ∧ is_Some (pb_read v.1.1 (offset - v.1.2) it).
Proof.
  intros Hu Hr Hv. induction d as [t| |offset' it' fb ch IHfb IH] using discr_ind';
    [by apply elem_of_nil in Hr|by apply elem_of_nil in Hr|].
  apply discr_uniform_pb_branch in Hu as (_ & _ & Hru & Hufb & Huch).
  apply elem_of_discr_reads_branch in Hr as [[= -> ->]|[Hr|(c & Hc & Hr)]].
  - have := proj1 (Forall_forall _ _) Hru v Hv. rewrite /read_uniform_pb.
    destruct (pb_read _ _ _); naive_solver.
  - by apply IHfb.
  - apply elem_of_list_lookup in Hc as [k Hk].
    by apply (Forall_lookup_1 _ _ _ _ IH Hk); [apply (Forall_lookup_1 _ _ _ _ Huch Hk)|].
Qed.

(** The abstract reader of a variant: its tagger gives exact integers, and its payload its
    valid reads. *)
Definition variant_reader_pb (v : pbytes * nat * tagger) (offset : nat) (it : IntType) :
    option (Z * Z) :=
  match tagger_reader v.2 offset it with
  | Some z => Some (z, z + 1)
  | None => if decide (v.1.2 ≤ offset)%nat then pb_read v.1.1 (offset - v.1.2) it else None
  end.

(** Running a discriminator with a reader of ranges of integers: a branch goes to the child
    that [vr_pick] gives. *)
Fixpoint discr_eval_r (rd : nat → IntType → option (Z * Z)) (d : discr) : option Z :=
  match d with
  | DKnown t => Some t
  | DInvalid => None
  | DBranch offset it fb ch =>
      '(lo, hi) ← rd offset it;
      (fix go ch := match ch with
        | [] => discr_eval_r rd fb
        | ((clo, chi), c) :: ch =>
            if decide (hi ≤ clo ∨ chi ≤ lo) then go ch
            else if decide (clo ≤ lo ∧ hi ≤ chi) then discr_eval_r rd c else None
        end) ch
  end.

Lemma discr_eval_r_branch rd offset it fb ch :
  discr_eval_r rd (DBranch offset it fb ch) =
    '(lo, hi) ← rd offset it; c ← vr_pick fb ch lo hi; discr_eval_r rd c.
Proof.
  simpl. destruct (rd offset it) as [[lo hi]|]; simpl; [|done].
  induction ch as [|[[clo chi] c] ch IH]; simpl; [done|].
  case_decide; [done|]. by case_decide.
Qed.

(** The concrete child of an integer in [[lo, hi)] is the one of [vr_pick]. *)
Lemma vr_pick_sound fb ch lo hi c z :
  vr_pick fb ch lo hi = Some c → lo ≤ z < hi →
  match list_find (λ c, c.1.1 ≤ z < c.1.2) ch with
  | Some (_, (_, c')) => c' | None => fb end = c.
Proof.
  intros Hp Hz. induction ch as [|[[clo chi] c'] ch IH]; simpl in *; [by injection Hp|].
  case_decide as Hd.
  - rewrite decide_False /=; [|lia]. specialize (IH Hp).
    destruct (list_find _ ch) as [[??]|]; simpl; [by destruct p|done].
  - case_decide as Hc; [|done]. injection Hp as <-. rewrite decide_True //. lia.
Qed.

Lemma vr_pick_elem fb ch lo hi c :
  vr_pick fb ch lo hi = Some c → c = fb ∨ ∃ r, (r, c) ∈ ch.
Proof.
  induction ch as [|[[clo chi] c'] ch IH]; simpl; [intros [= ->]; by left|].
  case_decide.
  - intros Hp. destruct (IH Hp) as [?|[r Hr]]; [by left|]. right. exists r. by right.
  - case_decide; [|done]. intros [= <-]. right. exists (clo, chi). by left.
Qed.

(** A reader that gives an integer in each range of an abstract reader gives the
    discriminant of the abstract run. *)
Lemma discr_eval_r_sound rd rd' d t :
  (∀ offset it lo hi, rd offset it = Some (lo, hi) → ∃ z, rd' offset it = Some z ∧ lo ≤ z < hi) →
  discr_eval_r rd d = Some t → discr_eval rd' d = Some t.
Proof.
  intros Hrd. induction d as [t'| |offset it fb ch IHfb IH] using discr_ind'; [done|done|].
  rewrite discr_eval_r_branch discr_eval_branch.
  destruct (rd offset it) as [[lo hi]|] eqn:Hr; simpl; [|done].
  destruct (vr_pick fb ch lo hi) as [c|] eqn:Hp; simpl; [|done].
  destruct (Hrd _ _ _ _ Hr) as (z & -> & Hz). simpl. intros Hc.
  have Hs := vr_pick_sound _ _ _ _ _ _ Hp Hz.
  destruct (list_find _ ch) as [[k [r c']]|] eqn:Hf; subst.
  - apply list_find_Some in Hf as (Hk & _ & _). by apply (Forall_lookup_1 _ _ _ _ IH Hk).
  - by apply IHfb.
Qed.

(** ** Layout well-formedness

Fields and variant payloads lie within the type's size, the fields of a tuple do not
overlap, and the tagger entries of a variant lie within the size and outside its payload
and do not overlap. The discriminator of an enum gives each variant from its tagger and its
payload ([discr_ok], by an abstract run with [variant_reader]), and is uniform
([discr_uniform]), so that the discriminant of a value does not depend on its payload, as
long as the payload is valid ([decode_discr_payload]). *)
Definition fields_disjoint (fs : list (nat * mty)) : Prop :=
  ∀ i j o1 m1 o2 m2, i ≠ j → fs !! i = Some (o1, m1) → fs !! j = Some (o2, m2) →
    (o1 + mty_size m1 ≤ o2 ∨ o2 + mty_size m2 ≤ o1)%nat.

Lemma fields_disjoint_cons f fs :
  fields_disjoint (f :: fs) ↔
    Forall (λ f', f.1 + mty_size f.2 ≤ f'.1 ∨ f'.1 + mty_size f'.2 ≤ f.1)%nat fs ∧
    fields_disjoint fs.
Proof.
  destruct f as [o m]. split.
  - intros H. split.
    + apply Forall_lookup=> k [o' m'] Hk. by apply (H 0%nat (S k) o m o' m').
    + intros i j ???? Hij Hi Hj. by apply (H (S i) (S j)); [lia| |].
  - intros [Hf Hfs] [|i] [|j] o1 m1 o2 m2 Hij Hi Hj; simplify_eq/=.
    + by apply (Forall_lookup_1 _ _ _ _ Hf Hj).
    + apply (Forall_lookup_1 _ _ _ _ Hf) in Hi. simpl in Hi. lia.
    + by apply (Hfs i j); [lia| |].
Qed.

Global Instance fields_disjoint_dec fs : Decision (fields_disjoint fs).
Proof.
  induction fs as [|f fs IH].
  - left. intros i ?????? Hi. by rewrite lookup_nil in Hi.
  - refine (cast_if (decide (Forall (λ f', f.1 + mty_size f.2 ≤ f'.1 ∨
      f'.1 + mty_size f'.2 ≤ f.1)%nat fs ∧ fields_disjoint fs)));
      by rewrite fields_disjoint_cons.
Defined.

(** The ranges [(offset, length)] do not overlap. *)
Definition ranges_disjoint (rs : list (nat * nat)) : Prop :=
  ∀ i j o1 n1 o2 n2, i ≠ j → rs !! i = Some (o1, n1) → rs !! j = Some (o2, n2) →
    (o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1)%nat.

Lemma ranges_disjoint_cons r rs :
  ranges_disjoint (r :: rs) ↔
    Forall (λ r', r.1 + r.2 ≤ r'.1 ∨ r'.1 + r'.2 ≤ r.1)%nat rs ∧ ranges_disjoint rs.
Proof.
  destruct r as [o n]. split.
  - intros H. split.
    + apply Forall_lookup=> k [o' n'] Hk. by apply (H 0%nat (S k) o n o' n').
    + intros i j ???? Hij Hi Hj. by apply (H (S i) (S j)); [lia| |].
  - intros [Hf Hrs] [|i] [|j] o1 n1 o2 n2 Hij Hi Hj; simplify_eq/=.
    + by apply (Forall_lookup_1 _ _ _ _ Hf Hj).
    + apply (Forall_lookup_1 _ _ _ _ Hf) in Hi. simpl in Hi. lia.
    + by apply (Hrs i j); [lia| |].
Qed.

Global Instance ranges_disjoint_dec rs : Decision (ranges_disjoint rs).
Proof.
  induction rs as [|r rs IH].
  - left. intros i ?????? Hi. by rewrite lookup_nil in Hi.
  - refine (cast_if (decide (Forall (λ r', r.1 + r.2 ≤ r'.1 ∨ r'.1 + r'.2 ≤ r.1)%nat rs ∧
      ranges_disjoint rs))); by rewrite ranges_disjoint_cons.
Defined.

(** The ranges of the entries of a tagger. *)
Definition tagger_ranges (tg : tagger) : list (nat * nat) := (λ e, (e.1.1, int_size e.1.2)) <$> tg.

(** The tagger [tg] of a variant whose payload is at [[o, o + n)], in an enum of size [sz]. *)
Definition tagger_wf (tg : tagger) (o n sz : nat) : Prop :=
  Forall (λ e, e.1.1 + int_size e.1.2 ≤ sz ∧ (e.1.1 + int_size e.1.2 ≤ o ∨ o + n ≤ e.1.1) ∧
    int_in_range e.1.2 e.2)%nat tg ∧
  ranges_disjoint (tagger_ranges tg).

(** The discriminator gives each variant from its tagger and its payload. *)
Definition discr_ok_pb (vars : list (pbytes * nat * tagger)) (d : discr) : Prop :=
  Forall2 (λ i v, discr_eval_r (variant_reader_pb v) d = Some (Z.of_nat i))
    (seq 0 (length vars)) vars.

(** The checks of a MiniRust enum are those of the descriptions of its payloads. *)
Definition vars_pb (vars : list (mty * nat * tagger)) : list (pbytes * nat * tagger) :=
  (λ v, (mty_pbytes v.1.1, v.1.2, v.2)) <$> vars.
Definition discr_uniform (vars : list (mty * nat * tagger)) (sz : nat) (d : discr) : Prop :=
  discr_uniform_pb (vars_pb vars) sz d.
Definition discr_ok (vars : list (mty * nat * tagger)) (d : discr) : Prop :=
  discr_ok_pb (vars_pb vars) d.

(** The layout conditions of an enum (not recursive). *)
Definition enum_layout_ok (vars : list (mty * nat * tagger)) (d : discr) (sz : nat) : Prop :=
  Forall (λ v, v.1.2 + mty_size v.1.1 ≤ sz ∧ tagger_wf v.2 v.1.2 (mty_size v.1.1) sz)%nat vars ∧
  discr_uniform vars sz d ∧ discr_ok vars d.

Global Instance enum_layout_ok_dec vars d sz : Decision (enum_layout_ok vars d sz).
Proof. rewrite /enum_layout_ok /discr_uniform /discr_ok /discr_ok_pb /tagger_wf. apply _. Defined.

(** The alignment conditions of a tuple: its alignment is a power of two that divides its
    size, and each field is at a multiple of its alignment, which divides the alignment of
    the tuple. *)
Definition fields_aligned (fs : list (nat * mty)) (al : nat) : Prop :=
  Forall (λ f, Nat.divide (mty_align f.2) f.1 ∧ Nat.divide (mty_align f.2) al) fs.
Definition tuple_align_ok (fs : list (nat * mty)) (sz al : nat) : Prop :=
  is_pow2 al ∧ Nat.divide al sz ∧ fields_aligned fs al.

Global Instance tuple_align_ok_dec fs sz al : Decision (tuple_align_ok fs sz al).
Proof. rewrite /tuple_align_ok /fields_aligned. apply _. Defined.

(** The alignment conditions of an enum: as for a tuple, for the payloads, the tagger
    entries and the reads of the discriminator (each a typed integer access). *)
Definition int_aligned (o : nat) (it : IntType) (al : nat) : Prop :=
  Nat.divide (int_align it) o ∧ Nat.divide (int_align it) al.
Definition enum_align_ok (vars : list (mty * nat * tagger)) (d : discr) (sz al : nat) : Prop :=
  is_pow2 al ∧ Nat.divide al sz ∧
  Forall (λ v, Nat.divide (mty_align v.1.1) v.1.2 ∧ Nat.divide (mty_align v.1.1) al ∧
    Forall (λ e, int_aligned e.1.1 e.1.2 al) v.2) vars ∧
  Forall (λ r, int_aligned r.1 r.2 al) (discr_reads d).

Global Instance enum_align_ok_dec vars d sz al : Decision (enum_align_ok vars d sz al).
Proof. rewrite /enum_align_ok /int_aligned. apply _. Defined.

(** The layout conditions of a union (MiniRust's [Type::Union] checks, not recursive): the
    fields lie within the size (they may overlap each other), and the chunks are disjoint
    and lie within the size. (MiniRust also asks the chunks to be sorted, which no proof
    needs.) The alignment conditions are those of a tuple ([tuple_align_ok]); they are not
    in MiniRust, but are VerusBelt's condition for the loads of a field. *)
Definition union_layout_ok (fs : list (nat * mty)) (chs : list (nat * nat)) (sz : nat) : Prop :=
  Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs ∧ ranges_disjoint chs ∧
  Forall (λ c, c.1 + c.2 ≤ sz)%nat chs.

Global Instance union_layout_ok_dec fs chs sz : Decision (union_layout_ok fs chs sz).
Proof. rewrite /union_layout_ok. apply _. Defined.

Inductive mty_wf : mty → Prop :=
| MInt_wf it : mty_wf (MInt it)
| MBool_wf : mty_wf MBool
| MPtr_wf pt : mty_wf (MPtr pt)
| MTuple_wf fs sz al :
    fields_disjoint fs →
    Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs →
    Forall (λ f, mty_wf f.2) fs →
    tuple_align_ok fs sz al →
    mty_wf (MTuple fs sz al)
| MEnum_wf vars d sz al :
    enum_layout_ok vars d sz →
    Forall (λ v, mty_wf v.1.1) vars →
    enum_align_ok vars d sz al →
    mty_wf (MEnum vars d sz al)
| MUnion_wf fs chs sz al :
    union_layout_ok fs chs sz →
    Forall (λ f, mty_wf f.2) fs →
    tuple_align_ok fs sz al →
    mty_wf (MUnion fs chs sz al).

(** Well-formedness of MiniRust types is decidable ([mty_wfb_correct]). *)
Fixpoint mty_wfb (m : mty) : bool :=
  match m with
  | MInt _ | MBool | MPtr _ => true
  | MTuple fs sz al =>
      bool_decide (fields_disjoint fs) &&
      bool_decide (Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs) &&
      (fix go fs := match fs with [] => true | (_, f) :: fs => mty_wfb f && go fs end) fs &&
      bool_decide (tuple_align_ok fs sz al)
  | MEnum vars d sz al =>
      bool_decide (enum_layout_ok vars d sz) &&
      (fix go vars := match vars with [] => true | (vm, _, _) :: vars => mty_wfb vm && go vars end) vars &&
      bool_decide (enum_align_ok vars d sz al)
  | MUnion fs chs sz al =>
      bool_decide (union_layout_ok fs chs sz) &&
      (fix go fs := match fs with [] => true | (_, f) :: fs => mty_wfb f && go fs end) fs &&
      bool_decide (tuple_align_ok fs sz al)
  end.

Lemma mty_wfb_correct m : mty_wfb m ↔ mty_wf m.
Proof.
  induction m as [| | |fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; simpl.
  - split; [constructor|done].
  - split; [constructor|done].
  - split; [constructor|done].
  - rewrite !andb_True !bool_decide_spec.
    cut ((fix go (fs : list (nat * mty)) := match fs with [] => true
      | (_, f) :: fs => mty_wfb f && go fs end) fs ↔ Forall (λ f, mty_wf f.2) fs).
    { intros ->. split; [intros [[[??]?]?]; by constructor|by inversion 1]. }
    induction IH as [|[o f] fs Hf _ IH']; simpl; [split; [constructor|done]|].
    rewrite andb_True Hf IH' Forall_cons. done.
  - rewrite !andb_True !bool_decide_spec.
    cut ((fix go (vars : list (mty * nat * tagger)) := match vars with [] => true
      | (vm, _, _) :: vars => mty_wfb vm && go vars end) vars ↔ Forall (λ v, mty_wf v.1.1) vars).
    { intros ->. split; [intros [[??]?]; by constructor|by inversion 1]. }
    induction IH as [|[[vm o] tg] vars Hv _ IH']; simpl; [split; [constructor|done]|].
    rewrite andb_True Hv IH' Forall_cons. done.
  - rewrite !andb_True !bool_decide_spec.
    cut ((fix go (fs : list (nat * mty)) := match fs with [] => true
      | (_, f) :: fs => mty_wfb f && go fs end) fs ↔ Forall (λ f, mty_wf f.2) fs).
    { intros ->. split; [intros [[??]?]; by constructor|by inversion 1]. }
    induction IH as [|[o f] fs Hf _ IH']; simpl; [split; [constructor|done]|].
    rewrite andb_True Hf IH' Forall_cons. done.
Qed.

Global Instance mty_wf_dec m : Decision (mty_wf m).
Proof. refine (cast_if (decide (mty_wfb m))); by rewrite -mty_wfb_correct. Defined.

Lemma discr_ok_pb_lookup vars d t v :
  discr_ok_pb vars d → vars !! t = Some v →
  discr_eval_r (variant_reader_pb v) d = Some (Z.of_nat t).
Proof.
  intros Hok Hv. have Ht : seq 0 (length vars) !! t = Some t.
  { apply lookup_seq. split; [lia|]. by eapply lookup_lt_Some. }
  by apply (Forall2_lookup_lr _ _ _ _ _ _ Hok Ht Hv).
Qed.

Lemma lookup_vars_pb vars t vm o tg :
  vars !! t = Some (vm, o, tg) → vars_pb vars !! t = Some (mty_pbytes vm, o, tg).
Proof. intros Hv. by rewrite /vars_pb list_lookup_fmap Hv. Qed.

Lemma discr_ok_lookup vars d t vm o tg :
  discr_ok vars d → vars !! t = Some (vm, o, tg) →
  discr_eval_r (variant_reader_pb (mty_pbytes vm, o, tg)) d = Some (Z.of_nat t).
Proof. intros Hok Hv. by eapply discr_ok_pb_lookup, lookup_vars_pb. Qed.

Lemma mty_wf_enum_inv vars d sz al :
  mty_wf (MEnum vars d sz al) → enum_layout_ok vars d sz ∧ Forall (λ v, mty_wf v.1.1) vars ∧
    enum_align_ok vars d sz al.
Proof. by inversion 1. Qed.

Lemma mty_wf_union_inv fs chs sz al :
  mty_wf (MUnion fs chs sz al) → union_layout_ok fs chs sz ∧ Forall (λ f, mty_wf f.2) fs ∧
    tuple_align_ok fs sz al.
Proof. by inversion 1. Qed.

Lemma mty_wf_tuple_inv fs sz al :
  mty_wf (MTuple fs sz al) → fields_disjoint fs ∧
    Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs ∧ Forall (λ f, mty_wf f.2) fs ∧
    tuple_align_ok fs sz al.
Proof. by inversion 1. Qed.

(** ** The erasure of the pointer types

[mty_erase m]: [m] with every pointer type replaced by the raw pointer type of its metadata
kind. It has the size, the alignment, the possible bytes and the representation of [m]
([mty_size_erase], [mty_pbytes_erase], [encode_value_erase], [decode_value_erase]); it is the
MiniRust type of the contents of a cell ([cell_sm]), whose loads check no pointer
([check_value]). *)
Fixpoint mty_erase (m : mty) : mty :=
  match m with
  | MPtr pt => MPtr (PTRaw (pt_kind pt))
  | MTuple fs sz al =>
      MTuple ((fix go fs := match fs with
        | [] => [] | (o, f) :: fs => (o, mty_erase f) :: go fs end) fs) sz al
  | MEnum vars d sz al =>
      MEnum ((fix go vars := match vars with
        | [] => [] | (vm, o, tg) :: vars => (mty_erase vm, o, tg) :: go vars end) vars) d sz al
  | MUnion fs chs sz al =>
      MUnion ((fix go fs := match fs with
        | [] => [] | (o, f) :: fs => (o, mty_erase f) :: go fs end) fs) chs sz al
  | m => m
  end.

Definition fields_erase (fs : list (nat * mty)) : list (nat * mty) := (λ f, (f.1, mty_erase f.2)) <$> fs.
Definition vars_erase (vars : list (mty * nat * tagger)) : list (mty * nat * tagger) :=
  (λ v, (mty_erase v.1.1, v.1.2, v.2)) <$> vars.

Lemma mty_erase_tuple fs sz al : mty_erase (MTuple fs sz al) = MTuple (fields_erase fs) sz al.
Proof. simpl. f_equal. induction fs as [|[o f] fs IH]; [done|]. by rewrite /= IH. Qed.
Lemma mty_erase_enum vars d sz al : mty_erase (MEnum vars d sz al) = MEnum (vars_erase vars) d sz al.
Proof. simpl. f_equal. induction vars as [|[[vm o] tg] vars IH]; [done|]. by rewrite /= IH. Qed.
Lemma mty_erase_union fs chs sz al :
  mty_erase (MUnion fs chs sz al) = MUnion (fields_erase fs) chs sz al.
Proof. simpl. f_equal. induction fs as [|[o f] fs IH]; [done|]. by rewrite /= IH. Qed.

Lemma pt_size_erase pt : pt_size (PTRaw (pt_kind pt)) = pt_size pt.
Proof. done. Qed.
Lemma mty_size_erase m : mty_size (mty_erase m) = mty_size m.
Proof. by destruct m. Qed.
Lemma mty_align_erase m : mty_align (mty_erase m) = mty_align m.
Proof. by destruct m. Qed.

Lemma mty_pbytes_erase m : mty_pbytes (mty_erase m) = mty_pbytes m.
Proof.
  induction m as [| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; try done.
  - rewrite mty_erase_tuple !mty_pbytes_tuple /fields_erase -list_fmap_compose. f_equal.
    apply list_fmap_ext=> k [o f] Hk /=. by rewrite (Forall_lookup_1 _ _ _ _ IH Hk).
  - rewrite mty_erase_enum !mty_pbytes_enum /vars_erase -list_fmap_compose. f_equal.
    apply list_fmap_ext=> k [[vm o] tg] Hk /=. by rewrite (Forall_lookup_1 _ _ _ _ IH Hk).
Qed.

Lemma vars_pb_erase vars : vars_pb (vars_erase vars) = vars_pb vars.
Proof.
  rewrite /vars_pb /vars_erase -list_fmap_compose. apply list_fmap_ext=> k v _ /=.
  by rewrite mty_pbytes_erase.
Qed.

Lemma fields_disjoint_erase fs : fields_disjoint (fields_erase fs) ↔ fields_disjoint fs.
Proof.
  rewrite /fields_disjoint /fields_erase. split.
  - intros H i j o1 m1 o2 m2 Hij Hi Hj. rewrite -(mty_size_erase m1) -(mty_size_erase m2).
    apply (H i j); [done|by rewrite list_lookup_fmap Hi|by rewrite list_lookup_fmap Hj].
  - intros H i j o1 m1 o2 m2 Hij. rewrite !list_lookup_fmap.
    destruct (fs !! i) as [[o1' m1']|] eqn:Hi, (fs !! j) as [[o2' m2']|] eqn:Hj; try done.
    intros [= <- <-] [= <- <-]. rewrite !mty_size_erase. by apply (H i j _ _ _ _ Hij Hi Hj).
Qed.

Lemma mty_wf_erase m : mty_wf m → mty_wf (mty_erase m).
Proof.
  induction m as [| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; intros Hwf;
    try done; [constructor| | |].
  - apply mty_wf_tuple_inv in Hwf as (Hd & Hin & Hfs & Hal & Hsz & Hfal).
    rewrite mty_erase_tuple. constructor.
    + by apply fields_disjoint_erase.
    + unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap. eapply Forall_impl; [exact Hin|]. intros f. by rewrite /= mty_size_erase.
    + unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap, Forall_lookup=> k f Hk /=.
      exact (Forall_lookup_1 _ _ _ _ IH Hk (Forall_lookup_1 _ _ _ _ Hfs Hk)).
    + split_and!; [done|done|]. unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap. eapply Forall_impl; [exact Hfal|].
      intros f. by rewrite /= mty_align_erase.
  - apply mty_wf_enum_inv in Hwf as ((Hvars & Hu & Hok) & Hws & (Hp & Hsz & Hva & Hr)).
    rewrite mty_erase_enum. constructor.
    + split_and!.
      * unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap. eapply Forall_impl; [exact Hvars|]. intros v. by rewrite /= mty_size_erase.
      * by rewrite /discr_uniform vars_pb_erase.
      * by rewrite /discr_ok vars_pb_erase.
    + unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap, Forall_lookup=> k v Hk /=.
      exact (Forall_lookup_1 _ _ _ _ IH Hk (Forall_lookup_1 _ _ _ _ Hws Hk)).
    + split_and!; [done|done| |done]. unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap. eapply Forall_impl; [exact Hva|].
      intros v. by rewrite /= mty_align_erase.
  - apply mty_wf_union_inv in Hwf as ((Hin & Hdc & Hc) & Hfs & (Hp & Hsz & Hfal)).
    rewrite mty_erase_union. constructor.
    + split_and!; [|done|done]. unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap. eapply Forall_impl; [exact Hin|].
      intros f. by rewrite /= mty_size_erase.
    + unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap, Forall_lookup=> k f Hk /=.
      exact (Forall_lookup_1 _ _ _ _ IH Hk (Forall_lookup_1 _ _ _ _ Hfs Hk)).
    + split_and!; [done|done|]. unfold fields_erase, vars_erase, fields_aligned; apply Forall_fmap. eapply Forall_impl; [exact Hfal|].
      intros f. by rewrite /= mty_align_erase.
Qed.

(** A tuple without fields (padding) is well formed if its alignment is a power of two that
    divides its size. *)
Lemma mty_wf_tuple_nil sz al : is_pow2 al → Nat.divide al sz → mty_wf (MTuple [] sz al).
Proof. intros. constructor; [|by constructor|by constructor|split_and!; [done|done|by constructor]].
  intros ?????? _ Hi. by rewrite lookup_nil in Hi. Qed.

(** The alignment of a well-formed type is a power of two that divides its size. *)
Lemma mty_align_pow2 m : mty_wf m → is_pow2 (mty_align m).
Proof.
  destruct 1 as [it| | |fs sz al _ _ _ [? _]|vars d sz al _ _ [? _]|fs chs sz al _ _ [? _]]; simpl;
    [apply int_align_pow2|apply is_pow2_1|apply PTR_ALIGN_pow2|done|done|done].
Qed.

Lemma mty_align_pos m : mty_wf m → (0 < mty_align m)%nat.
Proof. intros. by apply is_pow2_pos, mty_align_pow2. Qed.

Lemma mty_align_divide m : mty_wf m → Nat.divide (mty_align m) (mty_size m).
Proof.
  destruct 1 as [it| | |fs sz al _ _ _ [_ [? _]]|vars d sz al _ _ [_ [? _]]|fs chs sz al _ _ [_ [? _]]];
    simpl; [apply int_align_divide|apply Nat.divide_1_l| |done|done|done].
  rewrite /pt_size. destruct (pt_kind _); [|apply Nat.divide_mul_r..]; apply PTR_ALIGN_divide.
Qed.

(** ** Well-formed MiniRust types

[wf_mty] packs a MiniRust type with a proof that it is well formed, as a boolean equality
[mty_wfb m = true]. Two proofs of an equality of booleans are equal without axioms
([eq_pi]), so [wf_mty] has decidable equality, and two [wf_mty]s are equal when their types
are ([wf_mty_eq]). The type of the contents of a cell ([pcellₛ] in [prophecy/syn_type.v]) is
a [wf_mty].

The proofs are kept canonical ([wfb_canon]): a proof built from any proof [H] of
[b = true] computes to [eq_refl] as soon as [b] computes to [true]. So for a concrete [m],
every [wf_mty] built on [m] (with [wfm], [mk_wf_mty] or [mty_to_wf]) is _convertible_ to
[wfm m], and cell types built by the typing rules match the ones written in examples. *)
Definition wf_mty : Type := { m : mty | mty_wfb m = true }.

Definition wfb_canon {b : bool} : b = true → b = true :=
  match b with true => λ _, eq_refl | false => λ H, H end.

Definition mk_wf_mty (m : mty) (H : mty_wfb m = true) : wf_mty := m ↾ wfb_canon H.

(** A [wf_mty] from a proof of [mty_wf m]. *)
Definition mty_to_wf (m : mty) (H : mty_wf m) : wf_mty :=
  mk_wf_mty m (Is_true_true_1 _ (proj2 (mty_wfb_correct m) H)).

(** The [wf_mty] of a concrete MiniRust type: [wfm (MInt i32)] checks [mty_wfb (MInt i32)]
    by computation. *)
Notation wfm m := (exist (λ m', mty_wfb m' = true) m eq_refl).

Global Instance wf_mty_eq_dec : EqDecision wf_mty.
Proof. apply _. Defined.

Lemma wf_mty_wf (m : wf_mty) : mty_wf (`m).
Proof. apply mty_wfb_correct, Is_true_true_2, (proj2_sig m). Qed.

Lemma wf_mty_eq (m m' : wf_mty) : `m = `m' → m = m'.
Proof. apply sig_eq_pi, _. Qed.

(** Well-formed values of a MiniRust type (MiniRust's [check_wf]). *)
Inductive val_wf : mty → Value → Prop :=
| VInt_wf it z : int_in_range it z → val_wf (MInt it) (VInt z)
| VBool_wf b : val_wf MBool (VBool b)
| VPtr_wf pt l : pt_kind pt = MKThin → ptr_valid l → val_wf (MPtr pt) (VPtr l)
| VWPtr_len_wf pt l n :
    pt_kind pt = MKLen → ptr_valid l → int_in_range usize n → val_wf (MPtr pt) (VWPtr l (VMLen n))
| VWPtr_vtable_wf pt l vtable :
    pt_kind pt = MKVtable → ptr_valid l → ptr_valid vtable → val_wf (MPtr pt) (VWPtr l (VMVtable vtable))
| VTuple_wf fs sz al vs :
    Forall2 (λ f v, val_wf f.2 v) fs vs → val_wf (MTuple fs sz al) (VTuple vs)
| VVariant_wf vars d sz al t vm o tg v :
    0 ≤ t → vars !! Z.to_nat t = Some (vm, o, tg) → val_wf vm v →
    val_wf (MEnum vars d sz al) (VVariant t v)
| VUnion_wf fs chs sz al cs :
    Forall2 (λ c ch, length c = ch.2) cs chs → val_wf (MUnion fs chs sz al) (VUnion cs).

(** The well-formed values of a type and of its erasure ([mty_erase]) are the same. *)
Lemma val_wf_erase m v : val_wf (mty_erase m) v ↔ val_wf m v.
Proof.
  revert v. induction m as [| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
    intros v; try done.
  - split; inversion 1; subst; by constructor.
  - rewrite mty_erase_tuple. split; intros Hw; inversion Hw as [| | | | |? ? ? vs Hvs| |];
      subst; constructor; clear Hw; revert vs Hvs;
      (induction IH as [|[o f] fs Hf _ IH']; intros vs Hvs; inversion Hvs; subst; constructor;
        [by apply Hf|by apply IH']).
  - rewrite mty_erase_enum. split; inversion 1 as [| | | | | |? ? ? ? t vm o tg w Ht Hk Hw|]; subst.
    + rewrite /vars_erase list_lookup_fmap in Hk.
      destruct (vars !! Z.to_nat t) as [[[vm' o'] tg']|] eqn:Hk'; simplify_eq/=.
      econstructor; [done|done|]. by apply (Forall_lookup_1 _ _ _ _ IH Hk').
    + econstructor; [done|by rewrite /vars_erase list_lookup_fmap Hk|].
      by apply (Forall_lookup_1 _ _ _ _ IH Hk).
  - rewrite mty_erase_union. split; inversion 1; subst; by constructor.
Qed.

(** MiniRust's "less defined" order on values ([le_defined], [representation.md]): equality
    except on the chunks of unions, which are ordered by [bytes_le] pointwise. *)
Inductive value_le : Value → Value → Prop :=
| VInt_le z : value_le (VInt z) (VInt z)
| VBool_le b : value_le (VBool b) (VBool b)
| VPtr_le l : value_le (VPtr l) (VPtr l)
| VWPtr_le l m : value_le (VWPtr l m) (VWPtr l m)
| VTuple_le vs1 vs2 : Forall2 value_le vs1 vs2 → value_le (VTuple vs1) (VTuple vs2)
| VVariant_le t v1 v2 : value_le v1 v2 → value_le (VVariant t v1) (VVariant t v2)
| VUnion_le cs1 cs2 : Forall2 bytes_le cs1 cs2 → value_le (VUnion cs1) (VUnion cs2).

Lemma bytes_le_refl bs : bytes_le bs bs.
Proof. induction bs; constructor; [by right|done]. Qed.

Lemma value_le_refl v : value_le v v.
Proof.
  induction v as [| | | |vs IH| |cs] using Value_ind'; constructor; [|done|].
  - induction IH; by constructor.
  - induction cs; constructor; [apply bytes_le_refl|done].
Qed.

(** The slice of [len] elements starting at [offset]. *)
Definition list_slice {A} (offset len : nat) (l : list A) : list A := take len (drop offset l).

Section repr.
  Implicit Types bs : list (AbstractByte).

  (** *** Integers *)
  Fixpoint le_digits (n : nat) (u : Z) : list Z :=
    match n with O => [] | S n => u `mod` 256 :: le_digits n (u `div` 256) end.
  Fixpoint le_value (ds : list Z) : Z :=
    match ds with [] => 0 | d :: ds => d + 256 * le_value ds end.

  (** The integer of a byte, ignoring its provenance. *)
  Definition byte_of (b : AbstractByte) : option Z :=
    match b with Init z _ => if bool_decide (0 ≤ z < 256) then Some z else None | _ => None end.

  Definition encode_int (it : IntType) (z : Z) : list (AbstractByte) :=
    (λ d, Init d None) <$> le_digits (int_size it) (z `mod` int_modulus it).

  Definition decode_int (it : IntType) bs : option Z :=
    if decide (length bs = int_size it) then
      ds ← mapM byte_of bs;
      let u := le_value ds in
      let z := if int_signed it && bool_decide (int_modulus it / 2 ≤ u)
               then u - int_modulus it else u in
      if decide (int_in_range it z) then Some z else None
    else None.

  (** *** Booleans *)
  Definition encode_bool (b : bool) : list (AbstractByte) := [Init (if b then 1 else 0) None].
  Definition decode_bool bs : option bool :=
    match bs with
    | [b] => z ← byte_of b;
             if bool_decide (z = 0) then Some false
             else if bool_decide (z = 1) then Some true else None
    | _ => None
    end.

  (** *** Pointers *)

  (** The provenance fragment of the byte at position [i] of a pointer [l]: none for a
      pointer without provenance. *)
  Definition ptr_frag (l : thin_ptr) (i : nat) : option provenance_frag := (λ b, (b, i)) <$> provenance_of l.

  (** A pointer is the little-endian bytes of its address, the byte at position [i] with
      the provenance fragment [ptr_frag l i] (MiniRust's [encode_ptr]). *)
  Definition encode_ptr (l : thin_ptr) : list (AbstractByte) :=
    zip_with Init (le_digits PTR_SIZE l.2) (ptr_frag l <$> seq 0 PTR_SIZE).

  (** The provenance fragment of a byte. *)
  Definition byte_provenance (ab : AbstractByte) : option provenance_frag :=
    match ab with Init _ p => p | Uninit => None end.

  (** The provenance of the bytes of a pointer (MiniRust's [decode_ptr]): the block [b] of
      the first byte if every byte [i] has the fragment [(b, i)] (the same provenance, at
      the right position), else none. *)
  Definition ptr_provenance bs : option block :=
    match bs with
    | Init _ (Some (b, _)) :: _ =>
        if decide (byte_provenance <$> bs = (λ i, Some (b, i)) <$> seq 0 (length bs)) then Some b
        else None
    | _ => None
    end.

  (** Decoding a pointer: [PTR_SIZE] initialized bytes, at a non-null address (MiniRust's
      [PtrType::addr_valid] for references and boxes); its provenance is [ptr_provenance]: bytes
      without provenance, with mixed provenances or with fragments at the wrong positions
      give a pointer without provenance, as in MiniRust. *)
  Definition decode_ptr bs : option thin_ptr :=
    if decide (length bs = PTR_SIZE) then
      ds ← mapM byte_of bs;
      if decide (le_value ds = 0) then None
      else Some (default no_provenance (ptr_provenance bs), le_value ds)
    else None.

  (** A wide pointer is its thin pointer followed by its metadata, a [usize] length or a
      thin vtable pointer (MiniRust's encoding of [Value::Ptr] with metadata,
      [representation.md]). The pointer type only determines the metadata kind; its pointee
      is checked by [check_value], not by the decoding. *)
  Definition encode_pval (pt : ptr_type) (v : Value) : list (AbstractByte) :=
    match pt_kind pt, v with
    | MKThin, VPtr l => encode_ptr l
    | MKLen, VWPtr l (VMLen n) => encode_ptr l ++ encode_int usize n
    | MKVtable, VWPtr l (VMVtable vtable) => encode_ptr l ++ encode_ptr vtable
    | _, _ => replicate (pt_size pt) Uninit
    end.

  Definition decode_pval (pt : ptr_type) bs : option Value :=
    match pt_kind pt with
    | MKThin => VPtr <$> decode_ptr bs
    | MKLen =>
        if decide (length bs = 2 * PTR_SIZE)%nat then
          l ← decode_ptr (list_slice 0 PTR_SIZE bs);
          n ← decode_int usize (list_slice PTR_SIZE PTR_SIZE bs);
          Some (VWPtr l (VMLen n))
        else None
    | MKVtable =>
        if decide (length bs = 2 * PTR_SIZE)%nat then
          l ← decode_ptr (list_slice 0 PTR_SIZE bs);
          vtable ← decode_ptr (list_slice PTR_SIZE PTR_SIZE bs);
          Some (VWPtr l (VMVtable vtable))
        else None
    end.

  (** *** Encoding and decoding *)

  (** Write the field encodings [ins] (offset, bytes) over [base]. *)
  Definition fill_fields {A} (ins : list (nat * list A)) (base : list A) : list A :=
    foldr (λ p acc, list_inserts p.1 p.2 acc) base ins.

  (** Write the integers of a tagger over [base]. *)
  Definition write_tagger (tg : tagger) base :=
    fill_fields ((λ e, (e.1.1, encode_int e.1.2 e.2)) <$> tg) base.

  (** The reader of the integers of the bytes [bs], and the discriminant that the
      discriminator [d] reads from [bs]. *)
  Definition bytes_reader bs (offset : nat) (it : IntType) : option Z :=
    decode_int it (list_slice offset (int_size it) bs).
  Definition decode_discr (d : discr) bs : option Z := discr_eval (bytes_reader bs) d.

  (** The chunks of the bytes of a union (MiniRust's union [decode]). *)
  Definition union_chunks (chs : list (nat * nat)) bs : list (list AbstractByte) :=
    (λ ch, list_slice ch.1 ch.2 bs) <$> chs.

  Fixpoint encode_value (m : mty) (v : Value) : list (AbstractByte) :=
    match m, v with
    | MInt it, VInt z => encode_int it z
    | MBool, VBool b => encode_bool b
    | MPtr pt, v => encode_pval pt v
    | MTuple fs sz _, VTuple vs =>
        (fix go fs vs := match fs, vs with
          | (offset, fm) :: fs, fv :: vs => list_inserts offset (encode_value fm fv) (go fs vs)
          | _, _ => replicate sz Uninit end) fs vs
    | MEnum vars _ sz _, VVariant t d =>
        (fix pick vars n := match vars, n with
          | [], _ => replicate sz Uninit
          | (vm, o, tg) :: _, O =>
              write_tagger tg (list_inserts o (encode_value vm d) (replicate sz Uninit))
          | _ :: vars, S n => pick vars n end) vars (Z.to_nat t)
    | MUnion _ chs sz _, VUnion cs => fill_fields (zip chs.*1 cs) (replicate sz Uninit)
    | _, _ => replicate (mty_size m) Uninit
    end.

  Fixpoint decode_value (m : mty) bs : option Value :=
    match m with
    | MInt it => VInt <$> decode_int it bs
    | MBool => VBool <$> decode_bool bs
    | MPtr pt => decode_pval pt bs
    | MTuple fs sz _ =>
        if decide (length bs = sz) then
          VTuple <$> (fix go fs := match fs with
            | [] => Some []
            | (offset, fm) :: fs =>
                v ← decode_value fm (list_slice offset (mty_size fm) bs);
                vs ← go fs; Some (v :: vs) end) fs
        else None
    | MEnum vars d sz _ =>
        if decide (length bs = sz) then
          t ← decode_discr d bs;
          if decide (0 ≤ t) then
            (fix pick vars n := match vars, n with
              | [], _ => None
              | (vm, o, _) :: _, O =>
                  VVariant t <$> decode_value vm (list_slice o (mty_size vm) bs)
              | _ :: vars, S n => pick vars n end) vars (Z.to_nat t)
          else None
        else None
    | MUnion _ chs sz _ =>
        if decide (length bs = sz) then Some (VUnion (union_chunks chs bs)) else None
    end.

  (** *** Unfolding lemmas *)
  Lemma encode_value_tuple fs sz al vs :
    encode_value (MTuple fs sz al) (VTuple vs) =
    fill_fields (zip_with (λ f v, (f.1, encode_value f.2 v)) fs vs) (replicate sz Uninit).
  Proof.
    simpl. revert vs. induction fs as [|[o f] fs IH]; intros [|v vs]; simpl; try done.
    by rewrite IH.
  Qed.

  Lemma encode_value_enum vars d sz al t v :
    encode_value (MEnum vars d sz al) (VVariant t v) =
    match vars !! Z.to_nat t with
    | Some (vm, o, tg) => write_tagger tg (list_inserts o (encode_value vm v) (replicate sz Uninit))
    | None => replicate sz Uninit
    end.
  Proof.
    simpl. generalize (Z.to_nat t). induction vars as [|[[vm o] tg] vars IH]; intros [|n]; simpl; auto.
  Qed.

  Lemma decode_value_tuple fs sz al bs :
    decode_value (MTuple fs sz al) bs =
    if decide (length bs = sz) then
      VTuple <$> mapM (λ f, decode_value f.2 (list_slice f.1 (mty_size f.2) bs)) fs
    else None.
  Proof.
    simpl. case_decide; [|done]. f_equal.
    induction fs as [|[o f] fs IH]; simpl; [done|]. by rewrite IH.
  Qed.

  Lemma decode_value_enum vars d sz al bs :
    decode_value (MEnum vars d sz al) bs =
    if decide (length bs = sz) then
      t ← decode_discr d bs;
      if decide (0 ≤ t) then
        v ← vars !! Z.to_nat t;
        VVariant t <$> decode_value v.1.1 (list_slice v.1.2 (mty_size v.1.1) bs)
      else None
    else None.
  Proof.
    simpl. case_decide; [|done]. destruct (decode_discr d bs) as [t|]; simpl; [|done].
    case_decide; [|done]. generalize (Z.to_nat t).
    induction vars as [|[[vm o] tg] vars IH]; intros [|n]; simpl; auto.
  Qed.

  (** *** The length law *)
  Lemma length_fill_fields {A} (ins : list (nat * list A)) (base : list A) :
    length (fill_fields ins base) = length base.
  Proof. induction ins as [|[o e] ins IH]; simpl; [done|]. by rewrite length_inserts. Qed.

  Lemma length_le_digits n u : length (le_digits n u) = n.
  Proof. revert u. induction n as [|n IH]; intros u; simpl; [done|]. by rewrite IH. Qed.

  Lemma length_encode_int it z : length (encode_int it z) = int_size it.
  Proof.
    rewrite /encode_int length_fmap. generalize (z `mod` int_modulus it).
    induction (int_size it); simpl; auto.
  Qed.

  Lemma length_encode_ptr l : length (encode_ptr l) = PTR_SIZE.
  Proof. rewrite /encode_ptr length_zip_with length_le_digits length_fmap length_seq. lia. Qed.

  Lemma length_encode_pval pt v : length (encode_pval pt v) = pt_size pt.
  Proof.
    rewrite /encode_pval /pt_size.
    destruct (pt_kind pt), v as [| | | l [n|vtable]| | |]; rewrite ?length_app ?length_replicate
      ?length_encode_ptr ?length_encode_int //=; lia.
  Qed.

  Lemma length_encode_value m v : length (encode_value m v) = mty_size m.
  Proof.
    destruct m as [it| |pt|fs sz al|vars d sz al|fs chs sz al]; [..|by apply length_encode_pval| | |];
      destruct v as [z|b|l|l pm|vs|t w|cs];
      rewrite ?encode_value_tuple ?encode_value_enum /=;
      rewrite ?length_replicate ?length_encode_int ?length_encode_ptr ?length_fill_fields
        ?length_replicate //.
    destruct (vars !! _) as [[[??]?]|];
      by rewrite /write_tagger ?length_fill_fields ?length_inserts length_replicate.
  Qed.

  (** *** Integer round trip *)
  Lemma le_digits_range n u : Forall (λ d, 0 ≤ d < 256) (le_digits n u).
  Proof.
    revert u. induction n as [|n IH]; intros u; simpl; constructor; [|done].
    apply Z.mod_pos_bound. lia.
  Qed.

  Lemma le_value_digits n u : 0 ≤ u < 256 ^ Z.of_nat n → le_value (le_digits n u) = u.
  Proof.
    revert u. induction n as [|n IH]; intros u Hu; simpl.
    - rewrite Z.pow_0_r in Hu. lia.
    - rewrite Nat2Z.inj_succ Z.pow_succ_r in Hu; [|lia].
      rewrite IH.
      + have := Z.div_mod u 256. lia.
      + split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
  Qed.

  Lemma mapM_byte_of_Init ds p :
    Forall (λ d, 0 ≤ d < 256) ds → mapM byte_of ((λ d, Init d p) <$> ds) = Some ds.
  Proof.
    induction 1 as [|d ds Hd _ IH]; simpl; [done|].
    rewrite bool_decide_true //. by rewrite IH.
  Qed.
  Lemma le_value_range ds :
    Forall (λ d, 0 ≤ d < 256) ds → 0 ≤ le_value ds < 256 ^ Z.of_nat (length ds).
  Proof.
    induction 1 as [|d ds Hd _ IH]; simpl; [lia|].
    rewrite Nat2Z.inj_succ Z.pow_succ_r; [|lia]. lia.
  Qed.

  Lemma decode_encode_int it z : int_in_range it z → decode_int it (encode_int it z) = Some z.
  Proof.
    intros Hz. rewrite /decode_int length_encode_int decide_True //.
    rewrite /encode_int mapM_byte_of_Init; [|apply le_digits_range]. simpl.
    have HM := int_modulus_pos it.
    have Hu := Z.mod_pos_bound z (int_modulus it) HM.
    rewrite le_value_digits; [|done].
    assert ((if int_signed it && bool_decide (int_modulus it / 2 ≤ z `mod` int_modulus it)
             then z `mod` int_modulus it - int_modulus it else z `mod` int_modulus it) = z) as ->;
      [|by rewrite /= decide_True].
    have Hdiv := Z.div_mod (int_modulus it) 2.
    have Hmod2 := Z.mod_pos_bound (int_modulus it) 2.
    rewrite /int_in_range in Hz. destruct (int_signed it); simpl.
    - destruct (decide (0 ≤ z)).
      + rewrite Z.mod_small; [|lia]. rewrite bool_decide_false //; lia.
      + rewrite -(Z_mod_plus_full z 1) Z.mod_small; [|lia].
        rewrite bool_decide_true; lia.
    - rewrite Z.mod_small //.
  Qed.

  (** *** Pointer round trip *)
  Lemma mapM_byte_of_zip ds ps :
    length ds = length ps → Forall (λ d, 0 ≤ d < 256) ds →
    mapM byte_of (zip_with Init ds ps) = Some ds.
  Proof.
    intros Hlen Hr. revert ps Hlen. induction Hr as [|d ds Hd _ IH]; intros [|p ps] Hlen;
      simpl in *; try done.
    rewrite bool_decide_true //. rewrite IH //. lia.
  Qed.

  Lemma byte_provenance_zip ds ps : length ds = length ps → byte_provenance <$> zip_with Init ds ps = ps.
  Proof.
    revert ps. induction ds as [|d ds IH]; intros [|p ps] Hlen; simpl in *; try done.
    f_equal. apply IH. lia.
  Qed.

  Lemma length_ptr_frags l : length (ptr_frag l <$> seq 0 PTR_SIZE) = PTR_SIZE.
  Proof. by rewrite length_fmap length_seq. Qed.

  Lemma mapM_byte_of_encode_ptr l : mapM byte_of (encode_ptr l) = Some (le_digits PTR_SIZE l.2).
  Proof.
    apply mapM_byte_of_zip; [by rewrite length_le_digits length_ptr_frags|apply le_digits_range].
  Qed.

  Lemma byte_provenance_encode_ptr l : byte_provenance <$> encode_ptr l = ptr_frag l <$> seq 0 PTR_SIZE.
  Proof. apply byte_provenance_zip. by rewrite length_le_digits length_ptr_frags. Qed.

  Lemma ptr_provenance_encode l : ptr_provenance (encode_ptr l) = provenance_of l.
  Proof.
    have Hb := byte_provenance_encode_ptr l. have Hlen := length_encode_ptr l.
    have [n Hn] : ∃ n, PTR_SIZE = S n by exists (pred PTR_SIZE); have := PTR_SIZE_pos; lia.
    destruct (encode_ptr l) as [|ab bs]; [rewrite Hn in Hlen; done|].
    rewrite Hn /= in Hb. injection Hb as Hab Hbs. rewrite /ptr_frag in Hab Hbs.
    destruct (provenance_of l) as [b|]; destruct ab as [|z [[b' i]|]]; simpl in Hab; try done.
    injection Hab as Hb1 Hi. subst. cbn [ptr_provenance]. rewrite decide_True //.
    rewrite Hlen Hn fmap_cons /=. f_equal. etrans; [apply Hbs|done].
  Qed.

  Lemma decode_encode_ptr l : ptr_valid l → decode_ptr (encode_ptr l) = Some l.
  Proof.
    destruct l as [b a]. rewrite /ptr_valid /ptr_valid_range /int_modulus /=. intros Ha.
    have Hv := le_value_digits PTR_SIZE a ltac:(lia).
    rewrite /decode_ptr length_encode_ptr decide_True // mapM_byte_of_encode_ptr.
    cbn [mbind option_bind]. rewrite Hv decide_False; [|lia].
    by rewrite ptr_provenance_encode provenance_of_default.
  Qed.

  (** *** Fields *)
  Lemma lookup_fill_fields_out {A} (ins : list (nat * list A)) (base : list A) j :
    (∀ k o e, ins !! k = Some (o, e) → (j < o ∨ o + length e ≤ j)%nat) →
    fill_fields ins base !! j = base !! j.
  Proof.
    induction ins as [|[o e] ins IH]; intros Hout; simpl; [done|].
    destruct (Hout 0%nat o e) as [Hj|Hj]; [done| |];
      [rewrite list_lookup_inserts_lt //|rewrite list_lookup_inserts_ge //];
      apply IH; intros k; apply (Hout (S k)).
  Qed.

  Lemma lookup_fill_fields_in {A} (ins : list (nat * list A)) (base : list A) k o e j :
    ins !! k = Some (o, e) →
    (∀ k' o' e', k' ≠ k → ins !! k' = Some (o', e') →
       (o' + length e' ≤ o ∨ o + length e ≤ o')%nat) →
    (o ≤ j < o + length e)%nat → (j < length base)%nat →
    fill_fields ins base !! j = e !! (j - o)%nat.
  Proof.
    revert k. induction ins as [|[o0 e0] ins IH]; intros k Hk Hdisj Hj Hlen; [done|].
    simpl. destruct k as [|k].
    - simpl in Hk. simplify_eq. rewrite list_lookup_inserts //.
      rewrite length_fill_fields //.
    - simpl in Hk. destruct (Hdisj 0%nat o0 e0) as [Hd|Hd]; [done|done| |].
      + rewrite list_lookup_inserts_ge; [|lia].
        apply (IH k); [done| |done|done]. intros k' ???. apply (Hdisj (S k')). congruence.
      + rewrite list_lookup_inserts_lt; [|lia].
        apply (IH k); [done| |done|done]. intros k' ???. apply (Hdisj (S k')). congruence.
  Qed.

  Lemma list_slice_eq {A} (l e : list A) o :
    (o + length e ≤ length l)%nat →
    (∀ j, (o ≤ j < o + length e)%nat → l !! j = e !! (j - o)%nat) →
    list_slice o (length e) l = e.
  Proof.
    intros Hlen Hj. apply list_eq. intros i. rewrite /list_slice.
    destruct (decide (i < length e)%nat).
    - rewrite lookup_take // lookup_drop Hj; [|lia]. f_equal. lia.
    - rewrite lookup_take_ge; [|lia]. rewrite lookup_ge_None_2 //. lia.
  Qed.

  Lemma list_slice_fill_fields {A} (ins : list (nat * list A)) (base : list A) k o e :
    ins !! k = Some (o, e) →
    (∀ k' o' e', k' ≠ k → ins !! k' = Some (o', e') →
       (o' + length e' ≤ o ∨ o + length e ≤ o')%nat) →
    (o + length e ≤ length base)%nat →
    list_slice o (length e) (fill_fields ins base) = e.
  Proof.
    intros Hk Hdisj Hlen. apply list_slice_eq; [by rewrite length_fill_fields|].
    intros j Hj. eapply lookup_fill_fields_in; [done..|lia].
  Qed.

  Lemma list_slice_inserts (l e : list (AbstractByte)) o :
    (o + length e ≤ length l)%nat → list_slice o (length e) (list_inserts o e l) = e.
  Proof.
    intros Hlen. apply list_slice_eq; [by rewrite length_inserts|].
    intros j Hj. apply list_lookup_inserts; lia.
  Qed.

  Lemma list_slice_inserts_disjoint (l e : list (AbstractByte)) o o' len :
    (o' + length e ≤ o)%nat → list_slice o len (list_inserts o' e l) = list_slice o len l.
  Proof.
    intros Ho. apply list_eq. intros i. rewrite /list_slice.
    destruct (decide (i < len)%nat).
    - rewrite !lookup_take // !lookup_drop list_lookup_inserts_ge //. lia.
    - rewrite !lookup_take_ge //; lia.
  Qed.

  Lemma take_inserts_0 (l e : list (AbstractByte)) :
    (length e ≤ length l)%nat → take (length e) (list_inserts 0 e l) = e.
  Proof. intros. have := list_slice_inserts l e 0. rewrite /list_slice drop_0. auto. Qed.

  (** A slice outside all the insertions of [fill_fields]. *)
  Lemma list_slice_fill_fields_out {A} (ins : list (nat * list A)) (base : list A) o n :
    (∀ k o' e, ins !! k = Some (o', e) → (o' + length e ≤ o ∨ o + n ≤ o')%nat) →
    list_slice o n (fill_fields ins base) = list_slice o n base.
  Proof.
    intros Hout. apply list_eq. intros i. rewrite /list_slice.
    destruct (decide (i < n)%nat).
    - rewrite !lookup_take // !lookup_drop. apply lookup_fill_fields_out.
      intros k o' e Hk. destruct (Hout k o' e Hk); lia.
    - rewrite !lookup_take_ge //; lia.
  Qed.

  (** The bytes of an entry of a tagger. *)
  Lemma list_slice_write_tagger tg base offset it z :
    ranges_disjoint (tagger_ranges tg) →
    Forall (λ e, e.1.1 + int_size e.1.2 ≤ length base)%nat tg →
    (offset, it, z) ∈ tg →
    list_slice offset (int_size it) (write_tagger tg base) = encode_int it z.
  Proof.
    intros Hdisj Hin (k & Hk)%elem_of_list_lookup.
    rewrite -{1}(length_encode_int it z). apply (list_slice_fill_fields _ _ k).
    - by rewrite list_lookup_fmap Hk.
    - intros k' o' e' Hk' He'. rewrite list_lookup_fmap in He'.
      apply fmap_Some in He' as ([[o'' it'] z'] & Hk'' & [= -> ->]).
      rewrite !length_encode_int.
      apply (Hdisj k' k o'' (int_size it') offset (int_size it)); [done| |];
        by rewrite /tagger_ranges list_lookup_fmap ?Hk ?Hk''.
    - rewrite length_encode_int. apply (Forall_lookup_1 _ _ _ _ Hin Hk).
  Qed.

  Lemma list_slice_write_tagger_out tg base o n :
    Forall (λ e, e.1.1 + int_size e.1.2 ≤ o ∨ o + n ≤ e.1.1)%nat tg →
    list_slice o n (write_tagger tg base) = list_slice o n base.
  Proof.
    intros Hout. apply list_slice_fill_fields_out. intros k o' e Hk.
    rewrite list_lookup_fmap in Hk. apply fmap_Some in Hk as ([[o'' it] z] & Hk' & [= -> ->]).
    rewrite length_encode_int.
    apply (Forall_lookup_1 _ _ _ _ Hout Hk').
  Qed.

  (** The digits of the value of digits are the digits. *)
  Lemma le_digits_value ds :
    Forall (λ d, 0 ≤ d < 256) ds → le_digits (length ds) (le_value ds) = ds.
  Proof.
    induction 1 as [|d ds Hd Hds IH]; [done|]. simpl.
    have Hv := le_value_range ds Hds.
    have Hm : (d + 256 * le_value ds) `mod` 256 = d.
    { symmetry. apply (Z.mod_unique _ _ (le_value ds)); lia. }
    have Hq : (d + 256 * le_value ds) `div` 256 = le_value ds.
    { symmetry. apply (Z.div_unique _ _ _ d); lia. }
    by rewrite Hm Hq IH.
  Qed.

  Lemma mapM_byte_of_Some bs ds :
    mapM byte_of bs = Some ds →
    length bs = length ds ∧ Forall (λ d, 0 ≤ d < 256) ds ∧ Forall (λ b, b ≠ Uninit) bs.
  Proof.
    intros Hds%mapM_Some. induction Hds as [|ab d abs ds Hab _ (IH1 & IH2 & IH3)]; [done|].
    destruct ab as [|z p]; [done|]. simpl in Hab. case_bool_decide; [|done].
    injection Hab as <-. split_and!; [by rewrite /= IH1|by constructor|by constructor].
  Qed.

  (** The bytes of a pointer with provenance [b]: the byte at position [i] has the fragment
      [(b, i)]. *)
  Lemma ptr_provenance_Some bs b :
    ptr_provenance bs = Some b → byte_provenance <$> bs = (λ i, Some (b, i)) <$> seq 0 (length bs).
  Proof.
    rewrite /ptr_provenance. destruct bs as [|[|z [[b' i]|]] bs']; try done.
    case_decide; [|done]. by intros [= <-].
  Qed.

  Lemma mapM_byte_of_inv bs ds : mapM byte_of bs = Some ds → bs = zip_with Init ds (byte_provenance <$> bs).
  Proof.
    intros Hds%mapM_Some. induction Hds as [|ab d abs ds Hab _ IH]; [done|].
    destruct ab as [|z p']; [done|]. simpl in Hab. case_bool_decide; [|done].
    injection Hab as <-. by rewrite fmap_cons /= -IH.
  Qed.

  (** Pointer bytes with provenance are canonical: the bytes that decode to a pointer with
      provenance are its encoding (the provenance of every byte is that of the pointer).
      (This is not so for a pointer without provenance, which bytes without provenance and
      bytes with mixed provenances both decode to, nor for the bytes of a fat pointer: the
      provenance of the bytes of its metadata, an integer, is free.) *)
  Lemma decode_ptr_canon bs l : l.1 ≠ no_provenance → decode_ptr bs = Some l → bs = encode_ptr l.
  Proof.
    destruct l as [b a]. simpl. intros Hb. rewrite /decode_ptr. case_decide as Hlen; [|done].
    destruct (mapM byte_of bs) as [ds|] eqn:Hds; simpl; [|done].
    case_decide as H0; [done|]. intros [= Hp <-].
    destruct (ptr_provenance bs) as [b'|] eqn:Hpp; simpl in Hp; [|by subst].
    subst b'. apply ptr_provenance_Some in Hpp.
    have [Hlds [Hr _]] := mapM_byte_of_Some _ _ Hds.
    rewrite {1}(mapM_byte_of_inv _ _ Hds) Hpp /encode_ptr -Hlen Hlds le_digits_value //.
    f_equal. apply list_fmap_ext. intros k i _. by rewrite /ptr_frag /provenance_of /= decide_False.
  Qed.

  (** A decoded pointer: [PTR_SIZE] defined bytes, at a valid address. *)
  Lemma decode_ptr_Some bs l :
    decode_ptr bs = Some l →
    length bs = PTR_SIZE ∧ Forall (λ b, b ≠ Uninit) bs ∧ ptr_valid l.
  Proof.
    rewrite /decode_ptr. case_decide as Hlen; [|done].
    destruct (mapM byte_of bs) as [ds|] eqn:Hds; simpl; [|done].
    case_decide as H0; [done|]. intros [= <-].
    have [Hlds [Hr Hdef]] := mapM_byte_of_Some _ _ Hds.
    split_and!; [done|done|].
    have := le_value_range ds Hr. rewrite -Hlds Hlen /ptr_valid /ptr_valid_range /int_modulus /=. lia.
  Qed.

  (** *** Monotonicity *)
  Lemma bytes_le_defined bs1 bs2 :
    Forall (λ b, b ≠ Uninit) bs1 → bytes_le bs1 bs2 → bs2 = bs1.
  Proof.
    intros Hdef Hle. induction Hle as [|b1 b2 bs1 bs2 [->| ->] _ IH]; [done| |].
    - by inversion Hdef.
    - inversion Hdef. f_equal. by apply IH.
  Qed.

  Lemma mapM_byte_of_defined bs ds : mapM byte_of bs = Some ds → Forall (λ b, b ≠ Uninit) bs.
  Proof.
    intros Hds%mapM_Some. induction Hds as [|b d bs ds Hb _ IH]; constructor; [|done].
    by destruct b.
  Qed.

  Lemma decode_int_defined it bs z : decode_int it bs = Some z → Forall (λ b, b ≠ Uninit) bs.
  Proof.
    rewrite /decode_int. case_decide; [|done].
    destruct (mapM byte_of bs) eqn:Hds; [|done]. intros _. by eapply mapM_byte_of_defined.
  Qed.

  Lemma decode_int_in_range it bs z : decode_int it bs = Some z → int_in_range it z.
  Proof.
    rewrite /decode_int. case_decide; [|done]. destruct (mapM byte_of bs); simpl; [|done].
    case_decide; [|done]. by intros [= <-].
  Qed.

  Lemma int_in_range_lo_hi it z : int_in_range it z ↔ int_lo it ≤ z < int_hi it.
  Proof. rewrite /int_in_range /int_lo /int_hi. by destruct (int_signed it). Qed.

  (** *** Pointer values *)
  Lemma list_slice_app_l {A} (l k : list A) n : n = length l → list_slice 0 n (l ++ k) = l.
  Proof. intros ->. by rewrite /list_slice drop_0 take_app_length. Qed.

  Lemma list_slice_app_r {A} (l k : list A) o n :
    o = length l → n = length k → list_slice o n (l ++ k) = k.
  Proof. intros -> ->. rewrite /list_slice drop_app_length take_ge //. Qed.

  Lemma decode_pval_Some pt bs v :
    decode_pval pt bs = Some v →
    length bs = pt_size pt ∧ Forall (λ b, b ≠ Uninit) bs ∧ val_wf (MPtr pt) v.
  Proof.
    rewrite /decode_pval /pt_size. destruct (pt_kind pt) eqn:Hk.
    - intros (l & Hl & ->)%fmap_Some_1. apply decode_ptr_Some in Hl as (? & ? & ?).
      split_and!; [done|done|]. by constructor.
    - case_decide as Hlen; [|done].
      destruct (decode_ptr _) as [l|] eqn:Hl; [|done]. simpl.
      destruct (decode_int _ _) as [n|] eqn:Hn; [|done]. simpl. intros [= <-].
      apply decode_ptr_Some in Hl as (Hl1 & Hd1 & Hv).
      have Hd2 := decode_int_defined _ _ _ Hn. have Hr := decode_int_in_range _ _ _ Hn.
      split_and!; [done| |by constructor].
      rewrite -(take_drop PTR_SIZE bs). apply Forall_app. split.
      + move: Hd1. by rewrite /list_slice drop_0.
      + move: Hd2. rewrite /list_slice take_ge //. rewrite length_drop. lia.
    - case_decide as Hlen; [|done].
      destruct (decode_ptr (list_slice 0 _ _)) as [l|] eqn:Hl; [|done]. simpl.
      destruct (decode_ptr (list_slice PTR_SIZE _ _)) as [vtable|] eqn:Hvtable; [|done]. simpl.
      intros [= <-].
      apply decode_ptr_Some in Hl as (Hl1 & Hd1 & Hv). apply decode_ptr_Some in Hvtable as (_ & Hd2 & Hvtable).
      split_and!; [done| |by constructor].
      rewrite -(take_drop PTR_SIZE bs). apply Forall_app. split.
      + move: Hd1. by rewrite /list_slice drop_0.
      + move: Hd2. rewrite /list_slice take_ge //. rewrite length_drop. lia.
  Qed.

  Lemma decode_encode_pval pt v : val_wf (MPtr pt) v → decode_pval pt (encode_pval pt v) = Some v.
  Proof.
    inversion 1 as [| |? ? Hk Hl|? ? n Hk Hl Hn|? ? vtable Hk Hl Hvtable| | |]; simplify_eq;
      rewrite /decode_pval /encode_pval Hk.
    - by rewrite decode_encode_ptr.
    - rewrite length_app length_encode_ptr length_encode_int decide_True; [|simpl; lia].
      rewrite list_slice_app_l ?length_encode_ptr // list_slice_app_r ?length_encode_ptr
        ?length_encode_int //.
      by rewrite decode_encode_ptr //= decode_encode_int.
    - rewrite length_app !length_encode_ptr decide_True; [|lia].
      rewrite list_slice_app_l ?length_encode_ptr // list_slice_app_r ?length_encode_ptr //.
      by rewrite !decode_encode_ptr.
  Qed.


  (** *** Decoding determines the length *)
  Lemma decode_value_length m bs v : decode_value m bs = Some v → length bs = mty_size m.
  Proof.
    destruct m as [it| |pt|fs sz al|vars d sz al|fs chs sz al]; simpl; intros Hd.
    - rewrite /decode_int in Hd. case_decide; [done|]. by simplify_eq/=.
    - destruct bs as [|? [|]]; by simplify_eq/=.
    - by apply decode_pval_Some in Hd as [? _].
    - case_decide; [done|]. by simplify_eq/=.
    - by case_decide.
    - by case_decide.
  Qed.

  Lemma decode_defined_leaf m bs v :
    (match m with MInt _ | MBool | MPtr _ => True | _ => False end) →
    decode_value m bs = Some v → Forall (λ b, b ≠ Uninit) bs.
  Proof.
    destruct m as [it| |pt| | |]; simpl; try done; intros _ Hd.
    - apply fmap_Some_1 in Hd as (w&Hw&_). by eapply decode_int_defined.
    - apply fmap_Some_1 in Hd as (w&Hw&_).
      destruct bs as [|b [|]]; try done. constructor; [|done]. by destruct b.
    - by apply decode_pval_Some in Hd as (_ & ? & _).
  Qed.

  Lemma decode_int_mono it bs1 bs2 z :
    bytes_le bs1 bs2 → decode_int it bs1 = Some z → decode_int it bs2 = Some z.
  Proof. intros Hle Hz. rewrite (bytes_le_defined bs1 bs2) //. by eapply decode_int_defined. Qed.

  Lemma decode_discr_mono d bs1 bs2 t :
    bytes_le bs1 bs2 → decode_discr d bs1 = Some t → decode_discr d bs2 = Some t.
  Proof.
    intros Hle. apply discr_eval_ext. intros offset it z. rewrite /bytes_reader.
    apply decode_int_mono. by apply Forall2_take, Forall2_drop.
  Qed.

  (** Decoding is monotone: more defined bytes decode to a more defined value (MiniRust's
      [decode] monotonicity; equal values except for the chunks of unions). *)
  Theorem decode_value_mono m bs1 bs2 v1 :
    bytes_le bs1 bs2 → decode_value m bs1 = Some v1 →
    ∃ v2, decode_value m bs2 = Some v2 ∧ value_le v1 v2.
  Proof.
    revert bs1 bs2 v1. induction m as [it| | |fs sz al IH|vars d sz al IH|fs chs sz al _] using mty_ind';
      intros bs1 bs2 v Hle Hdec.
    1-3: exists v; split; [|apply value_le_refl];
      rewrite (bytes_le_defined bs1 bs2) //; [eapply (decode_defined_leaf _ _ v)]; [|exact Hdec]; done.
    - rewrite decode_value_tuple in Hdec. rewrite decode_value_tuple. have Hlen := Forall2_length _ _ _ Hle.
      destruct (decide (length bs1 = sz)); [|done]. rewrite decide_True; [|lia].
      apply fmap_Some_1 in Hdec as (vs&Hvs&->).
      cut (∃ vs2, mapM (λ f, decode_value f.2 (list_slice f.1 (mty_size f.2) bs2)) fs = Some vs2 ∧
        Forall2 value_le vs vs2).
      { intros (vs2 & -> & ?). eexists. split; [done|]. by constructor. }
      revert vs Hvs. induction IH as [|[o f] fs Hf _ IHfs]; intros vs Hvs.
      { injection Hvs as <-. exists []. split; [done|constructor]. }
      simpl in *. destruct (decode_value f _) as [w|] eqn:Hw; [|done]. simpl in Hvs.
      destruct (mapM _ fs) as [ws|] eqn:Hws; [|done]. injection Hvs as <-.
      destruct (Hf (list_slice o (mty_size f) bs1) (list_slice o (mty_size f) bs2) w)
        as (w2 & -> & Hw2); [by apply Forall2_take, Forall2_drop|done|].
      destruct (IHfs ws) as (ws2 & -> & Hws2); [done|]. eexists. split; [done|]. by constructor.
    - rewrite decode_value_enum in Hdec. rewrite decode_value_enum. have Hlen := Forall2_length _ _ _ Hle.
      destruct (decide (length bs1 = sz)); [|done]. rewrite decide_True; [|lia].
      destruct (decode_discr d bs1) as [t|] eqn:Ht; [|done]. simpl in Hdec.
      rewrite (decode_discr_mono d bs1 bs2 t) //=. case_decide; [|done].
      destruct (vars !! Z.to_nat t) as [vv|] eqn:Hvm; [|done]. simpl in *.
      apply fmap_Some_1 in Hdec as (w&Hw&->).
      destruct (Forall_lookup_1 _ _ _ _ IH Hvm (list_slice vv.1.2 (mty_size vv.1.1) bs1)
        (list_slice vv.1.2 (mty_size vv.1.1) bs2) w) as (w2 & -> & Hw2);
        [by apply Forall2_take, Forall2_drop|done|].
      eexists. split; [done|]. by constructor.
    - simpl in *. have Hlen := Forall2_length _ _ _ Hle.
      destruct (decide (length bs1 = sz)); [|done]. rewrite decide_True; [|lia]. simplify_eq.
      eexists. split; [done|]. constructor. rewrite /union_chunks. apply Forall2_fmap, Forall_Forall2_diag, Forall_true.
      intros ch. by apply Forall2_take, Forall2_drop.
  Qed.

  (** *** Valid reads *)


  Lemma mty_vread_tuple fs sz al offset it r :
    mty_vread (MTuple fs sz al) offset it = Some r →
    ∃ k o f, fs !! k = Some (o, f) ∧ (o ≤ offset ∧ offset + int_size it ≤ o + mty_size f)%nat ∧
      mty_vread f (offset - o) it = Some r.
  Proof.
    rewrite /mty_vread mty_pbytes_tuple. intros (k & o & p & Hk & Hin & Hr)%pb_read_tuple.
    rewrite list_lookup_fmap in Hk. destruct (fs !! k) as [[o' f]|] eqn:Hf; simplify_eq/=.
    exists k, o, f. by rewrite pb_size_mty in Hin.
  Qed.

  (** A valid read reads some bytes. *)
  Lemma mty_vread_pos m offset it r : mty_vread m offset it = Some r → (0 < int_size it)%nat.
  Proof. apply pb_read_pos. Qed.

  (** A valid read is a non-empty range. *)
  Lemma mty_vread_nonempty m offset it lo hi : mty_vread m offset it = Some (lo, hi) → lo < hi.
  Proof.
    have Hm : ∀ it', (0 < int_size it')%nat → 256 ≤ int_modulus it'.
    { intros it' ?. rewrite /int_modulus -{1}(Z.pow_1_r 256). apply Z.pow_le_mono_r; lia. }
    revert offset. induction m as [it'| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; intros offset.
    - rewrite /mty_vread /=. case_decide as H; [|done]. destruct H as (_ & -> & Hp). intros [= <- <-].
      have := Hm it Hp. rewrite /int_lo /int_hi. destruct (int_signed it).
      + have := Z.div_le_mono 256 (int_modulus it) 2. have : 256 `div` 2 = 128 by done. lia.
      + lia.
    - rewrite /mty_vread /=. case_decide; [|done]. intros [= <- <-]. lia.
    - have := Hm usize PTR_SIZE_pos. rewrite /mty_vread /= /pt_pbytes.
      destruct (pt_kind pt); simpl; repeat case_decide; try done; intros ? [= <- <-];
        rewrite /int_lo /int_hi /=; lia.
    - intros (k & o & f & Hk & Hin & Hr)%mty_vread_tuple.
      exact (Forall_lookup_1 _ _ _ _ IH Hk _ Hr).
    - done.
    - done.
  Qed.

  (** A valid read is within the size. *)
  Lemma mty_vread_bound m offset it r :
    mty_wf m → mty_vread m offset it = Some r → (offset + int_size it ≤ mty_size m)%nat.
  Proof.
    revert offset. induction m as [it'| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; intros offset Hm.
    - rewrite /mty_vread /=. case_decide as H; [|done]. destruct H as [-> [-> _]]. simpl. lia.
    - rewrite /mty_vread /=. case_decide as H; [|done]. destruct H as [-> H]. simpl. lia.
    - rewrite /mty_vread /= /pt_pbytes /pt_size.
      destruct (pt_kind pt); simpl; repeat case_decide; try done; intros _; destruct_and?;
        subst; simpl in *; lia.
    - intros (k & o & f & Hk & Hin & Hr)%mty_vread_tuple.
      apply mty_wf_tuple_inv in Hm as (_ & Hb & _). have := Forall_lookup_1 _ _ _ _ Hb Hk.
      simpl. lia.
    - done.
    - done.
  Qed.

  Lemma list_slice_slice' {A} o n offset k (l : list A) :
    (offset + k ≤ n)%nat → list_slice offset k (list_slice o n l) = list_slice (o + offset) k l.
  Proof.
    intros Hk. apply list_eq. intros i. rewrite /list_slice. destruct (decide (i < k)%nat).
    - rewrite lookup_take // lookup_drop lookup_take; [|lia].
      rewrite lookup_drop lookup_take // lookup_drop. f_equal. lia.
    - rewrite !lookup_take_ge //; lia.
  Qed.

  (** *** Possible bytes

  [pb_sem p bs]: the bytes [bs] are possible for the description [p]. *)
  Fixpoint pb_sem (p : pbytes) bs : Prop :=
    match p with
    | PBAny n => length bs = n
    | PBInt it lo hi => ∃ z, decode_int it bs = Some z ∧ lo ≤ z < hi
    | PBBool => is_Some (decode_bool bs)
    | PBPtr => ∃ l, decode_ptr bs = Some l ∧ ptr_valid l
    | PBTuple fs sz => length bs = sz ∧
        (fix go fs := match fs with
          | [] => True | (o, f) :: fs => pb_sem f (list_slice o (pb_size f) bs) ∧ go fs end) fs
    | PBEnum d vs sz => length bs = sz ∧ ∃ i, decode_discr d bs = Some (Z.of_nat i) ∧
        (fix pick vs i := match vs, i with
          | [], _ => False
          | (o, f) :: _, O => pb_sem f (list_slice o (pb_size f) bs)
          | _ :: vs, S i => pick vs i end) vs i
    end.

  Lemma pb_sem_tuple fs sz bs :
    pb_sem (PBTuple fs sz) bs ↔
      length bs = sz ∧ Forall (λ f, pb_sem f.2 (list_slice f.1 (pb_size f.2) bs)) fs.
  Proof.
    simpl. f_equiv. induction fs as [|[o f] fs IH]; simpl; [split; [constructor|done]|].
    by rewrite IH Forall_cons.
  Qed.

  Lemma pb_sem_enum d vs sz bs :
    pb_sem (PBEnum d vs sz) bs ↔
      length bs = sz ∧ ∃ i o f, vs !! i = Some (o, f) ∧
        decode_discr d bs = Some (Z.of_nat i) ∧ pb_sem f (list_slice o (pb_size f) bs).
  Proof.
    simpl. f_equiv.
    match goal with |- (∃ i, _ ∧ ?F vs i) ↔ _ => assert (Hp : ∀ i, F vs i ↔
      ∃ o f, vs !! i = Some (o, f) ∧ pb_sem f (list_slice o (pb_size f) bs)) end.
    { induction vs as [|[o f] vs IH]; intros [|i]; simpl; [naive_solver..|]. apply IH. }
    setoid_rewrite Hp. naive_solver.
  Qed.

  (** The soundness of the valid reads: the possible bytes give an integer in the range of
      a valid read. *)
  Lemma pb_read_sound p bs offset it lo hi :
    pb_sem p bs → pb_read p offset it = Some (lo, hi) →
    ∃ z, bytes_reader bs offset it = Some z ∧ lo ≤ z < hi.
  Proof.
    revert bs offset. induction p as [n|it' lo' hi'| | |fs sz IH|d vs sz IH] using pbytes_ind';
      intros bs offset Hs Hr.
    - done.
    - simpl in Hr. case_decide as H; [|done]. destruct H as [-> [-> _]]. injection Hr as <- <-.
      destruct Hs as (z & Hz & Hlo). exists z.
      have Hlen : length bs = int_size it.
      { rewrite /decode_int in Hz. by case_decide. }
      by rewrite /bytes_reader /list_slice drop_0 -Hlen take_ge.
    - simpl in Hr. case_decide as H; [|done]. destruct H as [-> Hs']. injection Hr as <- <-.
      destruct Hs as [b Hb].
      destruct bs as [|ab [|]]; [done| |done]. simpl in Hb.
      destruct (byte_of ab) as [z|] eqn:Hz; simpl in Hb; [|done].
      have Hz01 : z = 0 ∨ z = 1.
      { case_bool_decide; [by left|]. case_bool_decide; [by right|done]. }
      exists z. rewrite /bytes_reader /list_slice /= Hs' /=. split; [|lia].
      rewrite /decode_int decide_True; [|by rewrite /= Hs']. rewrite /= Hz /=.
      destruct it as [sg n]; simpl in Hs'; subst n.
      rewrite /int_in_range /int_modulus. destruct sg; simpl; change (256 ^ Z.of_nat 1) with 256; try change (256 `div` 2) with 128.
      + rewrite bool_decide_false; [|lia]. rewrite decide_True; [f_equal; lia|lia].
      + rewrite decide_True; [f_equal; lia|lia].
    - simpl in Hr. case_decide as H; [|done]. destruct H as [-> ->]. injection Hr as <- <-.
      destruct Hs as (l & Hl & _).
      have [Hlen [_ Hval]] := decode_ptr_Some _ _ Hl.
      rewrite /decode_ptr decide_True in Hl; [|done].
      destruct (mapM byte_of bs) as [ds|] eqn:Hds; simpl in Hl; [|done].
      case_decide as Hz; [done|]. injection Hl as <-.
      exists (le_value ds). rewrite /bytes_reader /list_slice drop_0 take_ge; [|simpl; lia].
      rewrite /decode_int decide_True // Hds /=.
      destruct Hval as [Hv1 Hv2]. simpl in Hv1, Hv2.
      split; [|lia]. rewrite decide_True //. rewrite /int_in_range /=. lia.
    - apply pb_read_tuple in Hr as (k & o & f & Hk & Hin & Hr).
      apply pb_sem_tuple in Hs as [_ Hfs].
      destruct (Forall_lookup_1 _ _ _ _ IH Hk _ _ (Forall_lookup_1 _ _ _ _ Hfs Hk) Hr)
        as (z & Hz & Hlo). simpl in Hz.
      exists z. split; [|done]. rewrite /bytes_reader list_slice_slice' in Hz; [|lia].
      by rewrite /bytes_reader (_ : (o + (offset - o) = offset)%nat) in Hz; [|lia].
    - done.
  Qed.

  Lemma pt_pbytes_sound pt bs v : decode_pval pt bs = Some v → pb_sem (pt_pbytes pt) bs.
  Proof.
    rewrite /decode_pval /pt_pbytes. destruct (pt_kind pt).
    - intros (l & Hl & _)%fmap_Some_1. exists l. split; [done|].
      by apply decode_ptr_Some in Hl as (_ & _ & ?).
    - case_decide as Hlen; [|done].
      destruct (decode_ptr _) as [l|] eqn:Hl; [|done]. simpl.
      destruct (decode_int _ _) as [n|] eqn:Hn; [|done]. intros _.
      split; [done|]. split; [|split; [|done]].
      + exists l. split; [done|]. by apply decode_ptr_Some in Hl as (_ & _ & ?).
      + exists n. split; [done|]. apply int_in_range_lo_hi. by eapply decode_int_in_range.
    - case_decide as Hlen; [|done].
      destruct (decode_ptr (list_slice 0 _ _)) as [l|] eqn:Hl; [|done]. simpl.
      destruct (decode_ptr (list_slice PTR_SIZE _ _)) as [vtable|] eqn:Hvtable; [|done]. intros _.
      split; [done|]. split; [|split; [|done]].
      + exists l. split; [done|]. by apply decode_ptr_Some in Hl as (_ & _ & ?).
      + exists vtable. split; [done|]. by apply decode_ptr_Some in Hvtable as (_ & _ & ?).
  Qed.

  (** The bytes of a value of a MiniRust type are possible for its description. *)
  Lemma mty_pbytes_sound m bs v : decode_value m bs = Some v → pb_sem (mty_pbytes m) bs.
  Proof.
    revert bs v. induction m as [it| | |fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
      intros bs v Hd.
    6: { simpl in *. by case_decide. }
    - apply fmap_Some_1 in Hd as (z & Hz & ->). exists z. split; [done|].
      apply int_in_range_lo_hi. by eapply decode_int_in_range.
    - apply fmap_Some_1 in Hd as (b & Hb & ->). by exists b.
    - by eapply pt_pbytes_sound.
    - rewrite mty_pbytes_tuple pb_sem_tuple. rewrite decode_value_tuple in Hd.
      case_decide as Hlen; [|done]. split; [done|].
      apply fmap_Some_1 in Hd as (vs & Hvs & ->). apply mapM_Some in Hvs.
      apply Forall_fmap, Forall_lookup. intros k [o f] Hk. simpl.
      destruct (Forall2_lookup_l _ _ _ _ _ Hvs Hk) as (vk & _ & Hvk). simpl in Hvk.
      rewrite pb_size_mty. exact (Forall_lookup_1 _ _ _ _ IH Hk _ _ Hvk).
    - rewrite mty_pbytes_enum pb_sem_enum. rewrite decode_value_enum in Hd.
      case_decide as Hlen; [|done]. split; [done|].
      destruct (decode_discr d bs) as [t|] eqn:Ht; simpl in Hd; [|done].
      case_decide as Ht0; [|done].
      destruct (vars !! Z.to_nat t) as [[[vm o] tg]|] eqn:Hvm; simpl in Hd; [|done].
      apply fmap_Some_1 in Hd as (w & Hw & ->).
      exists (Z.to_nat t), o, (mty_pbytes vm). rewrite list_lookup_fmap Hvm Z2Nat.id //.
      split; [done|]. split; [done|]. rewrite pb_size_mty.
      exact (Forall_lookup_1 _ _ _ _ IH Hvm _ _ Hw).
  Qed.

  (** The soundness of the valid reads of MiniRust types. *)
  Lemma decode_vread m bs v offset it lo hi :
    mty_wf m → decode_value m bs = Some v → mty_vread m offset it = Some (lo, hi) →
    ∃ z, bytes_reader bs offset it = Some z ∧ lo ≤ z < hi.
  Proof. intros _ Hd. apply pb_read_sound. by eapply mty_pbytes_sound. Qed.

  (** *** The discriminant does not depend on a valid payload *)

  Lemma bytes_reader_slice bs o n offset it :
    (o ≤ offset)%nat → (offset - o + int_size it ≤ n)%nat →
    bytes_reader (list_slice o n bs) (offset - o) it = bytes_reader bs offset it.
  Proof.
    intros ??. rewrite /bytes_reader list_slice_slice'; [|lia]. do 2 f_equal. lia.
  Qed.

  (** The discriminator of a well-formed enum gives the same discriminant on bytes that
      differ only in the payload of a variant [k], if the reads of the second payload at the
      valid reads of the discriminator are defined and valid wherever those of the first
      are (by uniformity, [discr_uniform]). *)
  Lemma decode_discr_payload_pb vars d sz k p o tg bs bs' t :
    discr_uniform_pb vars sz d → vars !! k = Some (p, o, tg) →
    (∀ i, ¬ (o ≤ i < o + pb_size p)%nat → bs !! i = bs' !! i) →
    (∀ offset it lo hi z, (offset, it) ∈ discr_reads d → (o ≤ offset)%nat →
       pb_read p (offset - o) it = Some (lo, hi) → bytes_reader bs offset it = Some z →
       lo ≤ z < hi ∧ ∃ z', bytes_reader bs' offset it = Some z' ∧ lo ≤ z' < hi) →
    decode_discr d bs = Some t → decode_discr d bs' = Some t.
  Proof.
    intros Hu Hk Hrest Hrd. rewrite /decode_discr.
    assert (∀ d', (∀ r, r ∈ discr_reads d' → r ∈ discr_reads d) → discr_uniform_pb vars sz d' →
      discr_eval (bytes_reader bs) d' = Some t → discr_eval (bytes_reader bs') d' = Some t)
      as Hgen; [|by apply Hgen].
    intros d' Hsub. clear Hu.
    induction d' as [t'| |offset it fb ch IHfb IH] using discr_ind'; [done|done|].
    rewrite discr_uniform_pb_branch. intros (_ & Hb & Hru & Hufb & Huch). rewrite !discr_eval_branch_child.
    have Hin : (offset, it) ∈ discr_reads d by apply Hsub, elem_of_discr_reads_branch; left.
    destruct (bytes_reader bs offset it) as [z|] eqn:Hz; simpl; [|done].
    have Hrk := Forall_lookup_1 _ _ _ _ Hru Hk. rewrite /read_uniform_pb /= in Hrk.
    assert (∃ z', bytes_reader bs' offset it = Some z' ∧
      (match list_find (λ c, c.1.1 ≤ z < c.1.2) ch with Some (_, (_, c)) => c | None => fb end) =
      (match list_find (λ c, c.1.1 ≤ z' < c.1.2) ch with Some (_, (_, c)) => c | None => fb end))
      as (z' & Hz' & Hc).
    { destruct Hrk as [Hdisj|[Ho Hvr]].
      - exists z. split; [|done]. rewrite -Hz /bytes_reader. f_equal. apply list_eq. intros i.
        rewrite /list_slice. destruct (decide (i < int_size it)%nat).
        + rewrite !lookup_take // !lookup_drop. symmetry. apply Hrest. lia.
        + rewrite !lookup_take_ge //; lia.
      - destruct (pb_read p (offset - o) it) as [[lo hi]|] eqn:Hv; [|done].
        destruct Hvr as [c Hp].
        destruct (Hrd offset it lo hi z Hin Ho Hv Hz) as (Hlo & z' & Hz' & Hlo').
        exists z'. split; [done|].
        by rewrite (vr_pick_sound _ _ _ _ _ _ Hp Hlo) (vr_pick_sound _ _ _ _ _ _ Hp Hlo'). }
    rewrite Hz' /= -Hc.
    destruct (list_find _ ch) as [[j [r c]]|] eqn:Hf.
    - apply list_find_Some in Hf as (Hj & _ & _). apply (Forall_lookup_1 _ _ _ _ IH Hj).
      + intros r' Hr'. apply Hsub, elem_of_discr_reads_branch. right. right. exists (r, c).
        split; [by eapply elem_of_list_lookup_2|done].
      + apply (Forall_lookup_1 _ _ _ _ Huch Hj).
    - apply IHfb; [|done]. intros r' Hr'. apply Hsub, elem_of_discr_reads_branch. by right; left.
  Qed.

  Lemma decode_discr_payload vars d sz al k vm o tg bs bs' t :
    mty_wf (MEnum vars d sz al) → vars !! k = Some (vm, o, tg) →
    (∀ i, ¬ (o ≤ i < o + mty_size vm)%nat → bs !! i = bs' !! i) →
    (∀ offset it lo hi z, (offset, it) ∈ discr_reads d → (o ≤ offset)%nat →
       mty_vread vm (offset - o) it = Some (lo, hi) → bytes_reader bs offset it = Some z →
       lo ≤ z < hi ∧ ∃ z', bytes_reader bs' offset it = Some z' ∧ lo ≤ z' < hi) →
    decode_discr d bs = Some t → decode_discr d bs' = Some t.
  Proof.
    intros Hwf Hk Hrest. apply mty_wf_enum_inv in Hwf as [(_ & Hu & _) _].
    apply (decode_discr_payload_pb _ _ _ _ _ _ _ _ _ _ Hu (lookup_vars_pb _ _ _ _ _ Hk)).
    by rewrite pb_size_mty.
  Qed.

  (** For payloads that decode. *)
  Lemma decode_discr_payload_dec vars d sz al k vm o tg bs bs' w w' t :
    mty_wf (MEnum vars d sz al) → vars !! k = Some (vm, o, tg) →
    (∀ i, ¬ (o ≤ i < o + mty_size vm)%nat → bs !! i = bs' !! i) →
    decode_value vm (list_slice o (mty_size vm) bs) = Some w →
    decode_value vm (list_slice o (mty_size vm) bs') = Some w' →
    decode_discr d bs = Some t → decode_discr d bs' = Some t.
  Proof.
    intros Hwf Hk Hrest Hw Hw'. eapply decode_discr_payload; [done|done|done|].
    apply mty_wf_enum_inv in Hwf as [_ [Hwfs _]]. have Hwfvm := Forall_lookup_1 _ _ _ _ Hwfs Hk.
    simpl in Hwfvm. intros offset it lo hi z _ Ho Hv Hz.
    have Hb := mty_vread_bound _ _ _ _ Hwfvm Hv.
    destruct (decode_vread _ _ _ _ _ _ _ Hwfvm Hw Hv) as (z0 & Hz0 & Hlo0).
    destruct (decode_vread _ _ _ _ _ _ _ Hwfvm Hw' Hv) as (z1 & Hz1 & Hlo1).
    rewrite bytes_reader_slice // in Hz0. rewrite bytes_reader_slice // in Hz1.
    rewrite Hz in Hz0. injection Hz0 as <-. split; [done|]. by exists z1.
  Qed.

  (** The discriminator reads the discriminant of a variant from its encoding. *)
  Lemma decode_discr_encode vars d sz al t vm o tg v :
    mty_wf (MEnum vars d sz al) → (0 ≤ t)%Z → vars !! Z.to_nat t = Some (vm, o, tg) →
    decode_value vm (encode_value vm v) = Some v →
    decode_discr d (write_tagger tg (list_inserts o (encode_value vm v) (replicate sz Uninit))) =
      Some t.
  Proof.
    intros Hwf Ht Hvm Hdv. apply mty_wf_enum_inv in Hwf as [(Hvars & _ & Hok) [Hwfs _]].
    have Hd := discr_ok_lookup _ _ _ _ _ _ Hok Hvm. rewrite Z2Nat.id // in Hd.
    destruct (Forall_lookup_1 _ _ _ _ Hvars Hvm) as [Hsz [Htg Hdisj]]. simpl in *.
    have Hwfvm := Forall_lookup_1 _ _ _ _ Hwfs Hvm. simpl in Hwfvm.
    have Hlen : length (list_inserts o (encode_value vm v) (replicate sz Uninit)) = sz.
    { by rewrite length_inserts length_replicate. }
    eapply discr_eval_r_sound; [|exact Hd]. intros offset it lo hi.
    rewrite /variant_reader_pb /=. destruct (tagger_reader tg offset it) as [z|] eqn:Hz.
    - intros [= <- <-]. apply tagger_reader_Some in Hz. exists z. split; [|lia].
      rewrite /bytes_reader (list_slice_write_tagger _ _ _ _ z) //.
      + apply decode_encode_int. rewrite Forall_forall in Htg. by apply (Htg _ Hz).
      + apply Forall_forall. intros e He. rewrite Hlen. rewrite Forall_forall in Htg.
        by apply (Htg _ He).
    - case_decide as Ho; [|done]. intros Hr.
      have Hb := mty_vread_bound _ _ _ _ Hwfvm Hr.
      destruct (decode_vread _ _ _ _ _ _ _ Hwfvm Hdv Hr) as (z & Hz' & Hlo).
      exists z. split; [|done]. rewrite /bytes_reader list_slice_write_tagger_out.
      + rewrite -Hz' /bytes_reader. f_equal.
        have HE := list_slice_inserts (replicate sz Uninit) (encode_value vm v) o.
        rewrite length_replicate length_encode_value in HE.
        transitivity (list_slice (offset - o) (int_size it) (list_slice o (mty_size vm)
          (list_inserts o (encode_value vm v) (replicate sz Uninit))));
          [rewrite list_slice_slice'; [f_equal; lia|lia]|].
        by rewrite HE.
      + eapply Forall_impl; [exact Htg|]. intros e (_ & He & _). lia.
  Qed.

  (** *** The round-trip law *)
  Theorem decode_encode_value m v : mty_wf m → val_wf m v → decode_value m (encode_value m v) = Some v.
  Proof.
    revert v. induction m as [it| |pt|fs sz al IH|vars d sz al IH|fs chs sz al _] using mty_ind';
      intros v Hm Hv.
    3: by apply decode_encode_pval.
    all: inversion Hv as [? z Hz|b| | | |? ? ? vs Hvs|? ? ? ? t vm o tg w Ht Hvm Hw|? ? ? ? cs Hcs];
      simplify_eq.
    5: { apply mty_wf_union_inv in Hm as ((_ & Hdisj & Hin) & _ & _).
      rewrite /= length_fill_fields length_replicate decide_True //. do 2 f_equal.
      have Hlen := Forall2_length _ _ _ Hcs.
      apply list_eq. intros k. rewrite /union_chunks list_lookup_fmap.
      destruct (chs !! k) as [[o n]|] eqn:Hk; simpl; last first.
      { symmetry. apply lookup_ge_None. apply lookup_ge_None in Hk. lia. }
      destruct (Forall2_lookup_r _ _ _ _ _ Hcs Hk) as (c & Hc & Hcn). simpl in Hcn.
      rewrite Hc. f_equal. subst n. apply list_slice_fill_fields with k.
      - by rewrite lookup_zip_with list_lookup_fmap Hk Hc.
      - intros k' o' e' Hk' He'. rewrite lookup_zip_with_Some in He'.
        destruct He' as (o'' & e'' & [= -> ->] & Ho' & He'). rewrite list_lookup_fmap in Ho'.
        destruct (chs !! k') as [[o3 n3]|] eqn:Hk3; simplify_eq/=.
        have := Forall2_lookup_lr _ _ _ _ _ _ Hcs He' Hk3. simpl. intros ->.
        by eapply (Hdisj k' k _ n3 o (length c)).
      - rewrite length_replicate. apply (Forall_lookup_1 _ _ _ _ Hin Hk). }
    - by rewrite /= decode_encode_int.
    - by destruct b.
    - inversion Hm as [| | |? ? ? Hdisj Hin Hwf| |]; simplify_eq.
      rewrite -/(encode_value (MTuple fs sz al) (VTuple vs)) decode_value_tuple encode_value_tuple.
      rewrite length_fill_fields length_replicate decide_True //. apply fmap_Some_2.
      apply mapM_Some, Forall2_lookup. intros k.
      have Hlen := Forall2_length _ _ _ Hvs.
      rewrite Forall2_lookup in Hvs. specialize (Hvs k).
      destruct (fs !! k) as [[o f]|] eqn:Hfk, (vs !! k) as [v|] eqn:Hvk;
        inversion Hvs as [? ? Hvf|]; simplify_eq; constructor. simpl.
      rewrite -(length_encode_value f v) (list_slice_fill_fields _ _ k).
      + apply (Forall_lookup_1 _ _ _ _ IH Hfk); [|done].
        apply (Forall_lookup_1 _ _ _ _ Hwf Hfk).
      + by rewrite lookup_zip_with Hfk Hvk.
      + intros k' o' e' Hk' He'. rewrite lookup_zip_with_Some in He'.
        destruct He' as ([o'' f']&v'&[= -> ->]&Hfk'&Hvk'). simpl.
        rewrite !length_encode_value. by apply (Hdisj k' k o'' f' o f).
      + rewrite length_encode_value length_replicate.
        apply (Forall_lookup_1 _ _ _ _ Hin Hfk).
    - have Hm' := Hm. apply mty_wf_enum_inv in Hm' as ((Hvars & _ & _) & Hwfs & _).
      rewrite -/(encode_value (MEnum vars d sz al) (VVariant t w)) decode_value_enum
        encode_value_enum Hvm.
      destruct (Forall_lookup_1 _ _ _ _ Hvars Hvm) as [Hsz [Htg _]]. simpl in *.
      have Hwf := Forall_lookup_1 _ _ _ _ Hwfs Hvm.
      rewrite /write_tagger length_fill_fields length_inserts length_replicate decide_True //.
      rewrite -/(write_tagger tg _) (decode_discr_encode vars d sz al t vm o tg w);
        [|done|done|done|by apply (Forall_lookup_1 _ _ _ _ IH Hvm)].
      rewrite /= decide_True // Hvm /=.
      rewrite list_slice_write_tagger_out;
        [|by eapply Forall_impl; [exact Htg|]; intros e (_ & ? & _)].
      rewrite -(length_encode_value vm w) list_slice_inserts;
        last by rewrite length_replicate length_encode_value.
      rewrite (Forall_lookup_1 _ _ _ _ IH Hvm) //.
  Qed.

  (** *** Decoded values are well-formed *)
  Theorem decode_value_wf m bs v : mty_wf m → decode_value m bs = Some v → val_wf m v.
  Proof.
    revert bs v. induction m as [it| |pt|fs sz al IH|vars d sz al IH|fs chs sz al _] using mty_ind';
      intros bs v Hm Hd.
    3: by apply decode_pval_Some in Hd as (_ & _ & ?).
    5: { apply mty_wf_union_inv in Hm as ((_ & _ & Hin) & _ & _). simpl in Hd.
      case_decide; [|done]. simplify_eq. constructor.
      rewrite /union_chunks. apply Forall2_fmap_l, Forall_Forall2_diag, Forall_lookup. intros k [o n] Hk.
      have := Forall_lookup_1 _ _ _ _ Hin Hk. simpl. rewrite /list_slice length_take length_drop. lia. }
    - apply fmap_Some_1 in Hd as (z & Hz & ->). constructor. by eapply decode_int_in_range.
    - apply fmap_Some_1 in Hd as (b & _ & ->). constructor.
    - inversion Hm as [| | |? ? ? _ _ Hwf| |]; simplify_eq.
      rewrite decode_value_tuple in Hd. case_decide; [|done].
      apply fmap_Some_1 in Hd as (vs & Hvs & ->). apply mapM_Some in Hvs.
      have Hlen := Forall2_length _ _ _ Hvs.
      constructor. apply Forall2_lookup. intros k.
      destruct (fs !! k) as [f|] eqn:Hf, (vs !! k) as [w|] eqn:Hw; try constructor.
      + eapply (Forall_lookup_1 _ _ _ _ IH Hf); [exact (Forall_lookup_1 _ _ _ _ Hwf Hf)|].
        exact (Forall2_lookup_lr _ _ _ _ _ _ Hvs Hf Hw).
      + exfalso. apply lookup_ge_None in Hw. apply lookup_lt_Some in Hf. lia.
      + exfalso. apply lookup_ge_None in Hf. apply lookup_lt_Some in Hw. lia.
    - apply mty_wf_enum_inv in Hm as (_ & Hwfs & _).
      rewrite decode_value_enum in Hd. case_decide; [|done].
      destruct (decode_discr d bs) as [t|] eqn:Ht; simpl in Hd; [|done].
      case_decide as Ht0; [|done].
      destruct (vars !! Z.to_nat t) as [[[vm o] tg]|] eqn:Hvm; simpl in Hd; [|done].
      apply fmap_Some_1 in Hd as (w & Hw & ->).
      econstructor; [done|done|].
      by eapply (Forall_lookup_1 _ _ _ _ IH Hvm _ _ (Forall_lookup_1 _ _ _ _ Hwfs Hvm)).
  Qed.

  (** *** The erasure of the pointer types keeps the representation *)
  Lemma encode_value_erase m v : encode_value (mty_erase m) v = encode_value m v.
  Proof.
    revert v. induction m as [| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
      intros v; try done.
    - destruct v as [| | | |vs| |]; rewrite mty_erase_tuple; try done.
      rewrite !encode_value_tuple. f_equal. revert vs.
      induction IH as [|[o f] fs Hf _ IH']; intros [|v vs]; [done..|]. cbn. by rewrite Hf IH'.
    - destruct v as [| | | | |t w|]; rewrite mty_erase_enum; try done.
      rewrite !encode_value_enum /vars_erase list_lookup_fmap.
      destruct (vars !! Z.to_nat t) as [[[vm o] tg]|] eqn:Hk; [|done]. simpl.
      by rewrite (Forall_lookup_1 _ _ _ _ IH Hk).
    all: by destruct v; rewrite ?mty_erase_union.
  Qed.

  Lemma decode_value_erase m bs : decode_value (mty_erase m) bs = decode_value m bs.
  Proof.
    revert bs. induction m as [| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
      intros bs; try done.
    - rewrite mty_erase_tuple !decode_value_tuple. case_decide; [|done]. f_equal.
      rewrite /fields_erase. induction IH as [|[o f] fs Hf _ IH']; [done|].
      cbn [fmap list_fmap mapM]. rewrite /= mty_size_erase Hf. by rewrite IH'.
    - rewrite mty_erase_enum !decode_value_enum. case_decide; [|done].
      destruct (decode_discr d bs) as [t|]; simpl; [|done]. case_decide; [|done].
      rewrite /vars_erase list_lookup_fmap.
      destruct (vars !! Z.to_nat t) as [[[vm o] tg]|] eqn:Hk; [|done]. simpl.
      by rewrite mty_size_erase (Forall_lookup_1 _ _ _ _ IH Hk).
    all: by rewrite ?mty_erase_union.
  Qed.
End repr.

(** ** Struct layouts

A struct layout gives the offsets of the fields, the size and the alignment of a struct
(see [design_docs/minirust-layout.md], §7.2). [sl_mty L ms] is the MiniRust tuple type of a
struct with fields of types [ms] laid out by [L]. A layout is well formed for [ms]
([sl_wf]) if it has an offset per field and gives a well-formed tuple type. Ill-formed
layouts are replaced by the [repr(C)] layout [c_layout ms] ([struct_lay]), so that
[struct_mty L ms] is always well formed when the [ms] are ([struct_mty_wf]); the choice
depends only on the sizes and the alignments of the fields ([struct_lay_layouts]). *)
Definition sl_mty (L : struct_layout) (ms : list mty) : mty :=
  MTuple (zip L.(sl_offsets) ms) L.(sl_size) L.(sl_align).
Definition sl_wf (L : struct_layout) (ms : list mty) : Prop :=
  length L.(sl_offsets) = length ms ∧ mty_wf (sl_mty L ms).
Global Instance sl_wf_dec L ms : Decision (sl_wf L ms).
Proof. rewrite /sl_wf. apply _. Defined.

(** [n] rounded up to a multiple of [a] (if [a ≠ 0]). *)
Definition align_up (n a : nat) : nat :=
  if decide (a = 0%nat) then n else (n + (a - n `mod` a) `mod` a)%nat.

Lemma align_up_ge n a : (n ≤ align_up n a)%nat.
Proof. rewrite /align_up. case_decide; lia. Qed.

Lemma align_up_divide n a : (0 < a)%nat → Nat.divide a (align_up n a).
Proof.
  intros Ha. rewrite /align_up decide_False; [|lia].
  have Hd := Nat.div_mod n a ltac:(lia). have Hm := Nat.mod_upper_bound n a ltac:(lia).
  destruct (decide (n `mod` a = 0)%nat) as [H0|H0].
  - rewrite H0 Nat.sub_0_r Nat.Div0.mod_same. exists (n `div` a)%nat. lia.
  - rewrite Nat.mod_small; [|lia]. exists (n `div` a + 1)%nat. lia.
Qed.

(** The [repr(C)] layout: the fields in order, each at the next offset that is a multiple
    of its alignment; the alignment is the least common multiple of those of the fields
    (their maximum, for powers of two); the size is rounded up to the alignment. *)
Fixpoint c_offsets (o : nat) (ms : list mty) : list nat :=
  match ms with
  | [] => []
  | m :: ms => align_up o (mty_align m) :: c_offsets (align_up o (mty_align m) + mty_size m) ms
  end.
Fixpoint c_end (o : nat) (ms : list mty) : nat :=
  match ms with
  | [] => o
  | m :: ms => c_end (align_up o (mty_align m) + mty_size m) ms
  end.
Definition c_align (ms : list mty) : nat := foldr (λ m a, Nat.lcm (mty_align m) a) 1%nat ms.
Definition c_layout (ms : list mty) : struct_layout :=
  SL (c_offsets 0 ms) (align_up (c_end 0 ms) (c_align ms)) (c_align ms).

Lemma length_c_offsets o ms : length (c_offsets o ms) = length ms.
Proof. revert o. induction ms as [|m ms IH]; intros o; simpl; [done|]. by rewrite IH. Qed.

Lemma c_end_ge o ms : (o ≤ c_end o ms)%nat.
Proof.
  revert o. induction ms as [|m ms IH]; intros o; simpl; [lia|].
  have := IH (align_up o (mty_align m) + mty_size m)%nat. have := align_up_ge o (mty_align m). lia.
Qed.

Lemma c_offsets_bounds o ms :
  Forall (λ f, o ≤ f.1 ∧ f.1 + mty_size f.2 ≤ c_end o ms)%nat (zip (c_offsets o ms) ms).
Proof.
  revert o. induction ms as [|m ms IH]; intros o; simpl; constructor.
  - simpl. have := align_up_ge o (mty_align m).
    have := c_end_ge (align_up o (mty_align m) + mty_size m)%nat ms. lia.
  - eapply Forall_impl; [apply IH|]. simpl. intros f Hf. have := align_up_ge o (mty_align m). lia.
Qed.

Lemma c_offsets_disjoint o ms : fields_disjoint (zip (c_offsets o ms) ms).
Proof.
  revert o. induction ms as [|m ms IH]; intros o; simpl.
  - intros ?????? _ Hi. by rewrite lookup_nil in Hi.
  - apply fields_disjoint_cons. split; [|apply IH].
    eapply Forall_impl; [apply c_offsets_bounds|]. simpl. lia.
Qed.

Lemma Forall_zip_snd {A B} (P : B → Prop) (xs : list A) (ys : list B) :
  Forall P ys → Forall (λ p, P p.2) (zip xs ys).
Proof.
  intros Hys. revert xs. induction Hys as [|y ys Hy _ IH]; intros [|x xs]; simpl; constructor; auto.
Qed.

(** The alignment of [c_layout] is a power of two, a multiple of the alignment of each
    field, and each field is at a multiple of its alignment. *)
Lemma c_align_pow2 ms : Forall mty_wf ms → is_pow2 (c_align ms).
Proof.
  induction 1 as [|m ms Hm _ IH]; simpl; [apply is_pow2_1|].
  apply is_pow2_lcm; [by apply mty_align_pow2|done].
Qed.

Lemma c_align_divide ms : Forall (λ m, Nat.divide (mty_align m) (c_align ms)) ms.
Proof.
  induction ms as [|m ms IH]; simpl; constructor; [apply Nat.divide_lcm_l|].
  eapply Forall_impl; [apply IH|]. intros m' Hm'.
  etrans; [apply Hm'|apply Nat.divide_lcm_r].
Qed.

Lemma c_offsets_aligned o ms : Forall mty_wf ms →
  Forall (λ f, Nat.divide (mty_align f.2) f.1) (zip (c_offsets o ms) ms).
Proof.
  intros Hms. revert o. induction Hms as [|m ms Hm _ IH]; intros o; simpl; constructor; [|done].
  apply align_up_divide, mty_align_pos, Hm.
Qed.

Lemma Forall_zip_fmap {A B C} (P : A → C → Prop) (f : B → C) (xs : list A) (ys : list B) :
  Forall (λ p, P p.1 (f p.2)) (zip xs ys) ↔ Forall (λ p, P p.1 p.2) (zip xs (f <$> ys)).
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; simpl; [done..|].
  by rewrite !Forall_cons IH.
Qed.

Lemma c_layout_wf ms : Forall mty_wf ms → sl_wf (c_layout ms) ms.
Proof.
  intros Hms. split; [by rewrite /= length_c_offsets|]. constructor.
  - apply c_offsets_disjoint.
  - eapply Forall_impl; [apply c_offsets_bounds|]. simpl. intros f Hf.
    have := align_up_ge (c_end 0 ms) (c_align ms). lia.
  - by apply Forall_zip_snd.
  - rewrite /tuple_align_ok. have Hp := c_align_pow2 ms Hms. split_and!; [done|by apply align_up_divide, is_pow2_pos|].
    apply Forall_and. split; [by apply c_offsets_aligned|].
    apply (Forall_zip_snd (λ m, Nat.divide (mty_align m) (c_align ms))), c_align_divide.
Qed.

(** [c_layout] depends only on the sizes and the alignments of the fields. *)
Lemma c_layout_layouts ms ms' :
  mty_size <$> ms = mty_size <$> ms' → mty_align <$> ms = mty_align <$> ms' →
  c_layout ms = c_layout ms'.
Proof.
  intros Hs Ha. have Hal : c_align ms = c_align ms'.
  { clear Hs. revert ms' Ha. induction ms as [|m ms IH]; intros [|m' ms'] Ha;
      [done|discriminate|discriminate|].
    simpl in Ha. injection Ha as Ha1 Ha2. simpl. by rewrite Ha1 (IH ms'). }
  have Hoe : ∀ o, c_offsets o ms = c_offsets o ms' ∧ c_end o ms = c_end o ms'.
  { clear Hal. revert ms' Hs Ha. induction ms as [|m ms IH]; intros [|m' ms'] Hs Ha o;
      [done|discriminate|discriminate|].
    simpl in Hs, Ha. injection Hs as Hs1 Hs2. injection Ha as Ha1 Ha2. simpl. rewrite Hs1 Ha1.
    by destruct (IH ms' Hs2 Ha2 (align_up o (mty_align m') + mty_size m')%nat) as [-> ->]. }
  rewrite /c_layout Hal. by destruct (Hoe 0%nat) as [-> ->].
Qed.

(** The effective layout of a struct: [L] if it is well formed, else [c_layout ms]. *)
Definition struct_lay (L : struct_layout) (ms : list mty) : struct_layout :=
  if decide (sl_wf L ms) then L else c_layout ms.
Definition struct_mty (L : struct_layout) (ms : list mty) : mty := sl_mty (struct_lay L ms) ms.

Lemma struct_lay_wf L ms : Forall mty_wf ms → sl_wf (struct_lay L ms) ms.
Proof. intros. rewrite /struct_lay. case_decide; [done|by apply c_layout_wf]. Qed.

Lemma struct_mty_wf L ms : Forall mty_wf ms → mty_wf (struct_mty L ms).
Proof. intros. by apply struct_lay_wf. Qed.

Lemma length_struct_lay L ms : Forall mty_wf ms → length (struct_lay L ms).(sl_offsets) = length ms.
Proof. intros. by apply struct_lay_wf. Qed.

(** For a well-formed layout, the effective layout is the layout itself. *)
Lemma struct_lay_wf_eq L ms : sl_wf L ms → struct_lay L ms = L.
Proof. intros. by rewrite /struct_lay decide_True. Qed.

Lemma struct_lay_c ms : Forall mty_wf ms → struct_lay (c_layout ms) ms = c_layout ms.
Proof. intros. by apply struct_lay_wf_eq, c_layout_wf. Qed.

(** The effective layout depends only on the sizes and the alignments of the (well-formed)
    fields. *)
Definition field_ranges (fs : list (nat * mty)) : list (nat * nat) :=
  (λ f, (f.1, mty_size f.2)) <$> fs.

Lemma field_ranges_zip offsets ms : field_ranges (zip offsets ms) = zip offsets (mty_size <$> ms).
Proof.
  revert ms. induction offsets as [|o offsets IH]; intros [|m ms]; simpl; [done..|]. by rewrite IH.
Qed.

Lemma fields_disjoint_ranges fs fs' :
  field_ranges fs = field_ranges fs' → fields_disjoint fs → fields_disjoint fs'.
Proof.
  intros Heq H i j o1 m1 o2 m2 Hij Hi Hj.
  have Hi' : field_ranges fs' !! i = Some (o1, mty_size m1) by rewrite /field_ranges list_lookup_fmap Hi.
  have Hj' : field_ranges fs' !! j = Some (o2, mty_size m2) by rewrite /field_ranges list_lookup_fmap Hj.
  rewrite -Heq /field_ranges !list_lookup_fmap in Hi' Hj'.
  apply fmap_Some in Hi' as ([o1' m1'] & Hi'' & [= -> Hs1]).
  apply fmap_Some in Hj' as ([o2' m2'] & Hj'' & [= -> Hs2]).
  have := H i j _ _ _ _ Hij Hi'' Hj''. lia.
Qed.

Lemma fields_bounds_ranges fs fs' sz :
  field_ranges fs = field_ranges fs' →
  Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs → Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs'.
Proof.
  intros Heq H. apply Forall_lookup. intros k [o m] Hk.
  have Hk' : field_ranges fs' !! k = Some (o, mty_size m) by rewrite /field_ranges list_lookup_fmap Hk.
  rewrite -Heq /field_ranges list_lookup_fmap in Hk'.
  apply fmap_Some in Hk' as ([o' m'] & Hk'' & [= -> Hs]). have := Forall_lookup_1 _ _ _ _ H Hk''.
  simpl. lia.
Qed.

Lemma fields_aligned_zip offsets ms ms' al :
  mty_align <$> ms = mty_align <$> ms' →
  fields_aligned (zip offsets ms) al → fields_aligned (zip offsets ms') al.
Proof.
  intros Ha. rewrite /fields_aligned.
  rewrite (Forall_zip_fmap (λ o a, Nat.divide a o ∧ Nat.divide a al) mty_align offsets ms).
  by rewrite (Forall_zip_fmap (λ o a, Nat.divide a o ∧ Nat.divide a al) mty_align offsets ms') Ha.
Qed.

Lemma sl_wf_layouts L ms ms' :
  Forall mty_wf ms' → mty_size <$> ms = mty_size <$> ms' → mty_align <$> ms = mty_align <$> ms' →
  sl_wf L ms → sl_wf L ms'.
Proof.
  intros Hw' Hs Ha [Hlen Hwf]. have Hl : length ms = length ms'.
  { by rewrite -(length_fmap mty_size ms) Hs length_fmap. }
  have Hr : field_ranges (zip L.(sl_offsets) ms) = field_ranges (zip L.(sl_offsets) ms').
  { by rewrite !field_ranges_zip Hs. }
  apply mty_wf_tuple_inv in Hwf as (Hd & Hb & _ & Hal & Hdv & Hfa). split; [lia|]. constructor.
  - by eapply fields_disjoint_ranges.
  - by eapply fields_bounds_ranges.
  - by apply Forall_zip_snd.
  - rewrite /tuple_align_ok. split_and!; [done|done|]. by eapply fields_aligned_zip.
Qed.

Lemma struct_lay_layouts L ms ms' :
  Forall mty_wf ms → Forall mty_wf ms' →
  mty_size <$> ms = mty_size <$> ms' → mty_align <$> ms = mty_align <$> ms' →
  struct_lay L ms = struct_lay L ms'.
Proof.
  intros Hw Hw' Hs Ha. rewrite /struct_lay.
  destruct (decide (sl_wf L ms)) as [H|H], (decide (sl_wf L ms')) as [H'|H']; try done.
  - exfalso. apply H'. by apply (sl_wf_layouts L ms ms').
  - exfalso. apply H. by apply (sl_wf_layouts L ms' ms).
  - by apply c_layout_layouts.
Qed.

(** ** Arrays

MiniRust's [Type::Array { elem, count }] (see [design_docs/minirust-layout.md], "Arrays
(constant indices)"): [count] elements, element [i] at offset [i * stride], where the stride
is the size of the element (a multiple of its alignment, [mty_align_divide]); the size is
[count * stride] and the alignment that of the element. An array is the tuple of [count]
copies of the element at these offsets, laid out by [array_layout]: so arrays need no new
[mty] constructor, and their encoding, decoding, valid reads ([mty_vread]) and cells are
those of tuples. [array_layout] is well formed for every well-formed element
([array_layout_wf]), so it is the effective layout of the struct ([struct_lay]). *)
Definition array_offsets (n sz : nat) : list nat := (λ i, i * sz)%nat <$> seq 0 n.
Definition array_layout (n sz al : nat) : struct_layout := SL (array_offsets n sz) (n * sz) al.
(** The array type [[m; n]]. *)
Definition array_mty (m : mty) (n : nat) : mty :=
  sl_mty (array_layout n (mty_size m) (mty_align m)) (replicate n m).

Lemma length_array_offsets n sz : length (array_offsets n sz) = n.
Proof. by rewrite /array_offsets length_fmap length_seq. Qed.

Lemma lookup_array_offsets n sz i : (i < n)%nat → array_offsets n sz !! i = Some (i * sz)%nat.
Proof. intros. rewrite /array_offsets list_lookup_fmap lookup_seq_lt //. Qed.

Lemma lookup_array_fields n sz (m : mty) i (o : nat) (m' : mty) :
  zip (array_offsets n sz) (replicate n m) !! i = Some (o, m') ↔ (i < n)%nat ∧ o = (i * sz)%nat ∧ m' = m.
Proof.
  rewrite lookup_zip_with. destruct (decide (i < n)%nat) as [Hi|Hi].
  - rewrite lookup_array_offsets // /= lookup_replicate_2 //=. naive_solver.
  - rewrite (proj2 (lookup_ge_None (array_offsets n sz) i)); [|rewrite length_array_offsets; lia]. simpl. naive_solver lia.
Qed.

Lemma array_layout_wf m n : mty_wf m → sl_wf (array_layout n (mty_size m) (mty_align m)) (replicate n m).
Proof.
  intros Hm. have Hd := mty_align_divide m Hm.
  split; [by rewrite /= length_array_offsets length_replicate|]. constructor.
  - intros i j o1 m1 o2 m2 Hij (Hi & -> & ->)%lookup_array_fields (Hj & -> & ->)%lookup_array_fields.
    destruct (decide (i < j)%nat); [left|right]; nia.
  - apply Forall_lookup. intros i [o m'] (Hi & -> & ->)%lookup_array_fields. simpl. nia.
  - apply Forall_lookup. intros i [o m'] (Hi & -> & ->)%lookup_array_fields. done.
  - split_and!; [by apply mty_align_pow2|by apply Nat.divide_mul_r|].
    apply Forall_lookup. intros i [o m'] (Hi & -> & ->)%lookup_array_fields. simpl.
    split; [by apply Nat.divide_mul_r|done].
Qed.

Lemma struct_lay_array m n :
  mty_wf m → struct_lay (array_layout n (mty_size m) (mty_align m)) (replicate n m) =
    array_layout n (mty_size m) (mty_align m).
Proof. intros. by apply struct_lay_wf_eq, array_layout_wf. Qed.

Lemma array_mty_struct m n :
  mty_wf m → struct_mty (array_layout n (mty_size m) (mty_align m)) (replicate n m) = array_mty m n.
Proof. intros. by rewrite /struct_mty struct_lay_array. Qed.

Lemma array_mty_wf m n : mty_wf m → mty_wf (array_mty m n).
Proof. intros. by apply array_layout_wf. Qed.

Lemma mty_size_array m n : mty_size (array_mty m n) = (n * mty_size m)%nat.
Proof. done. Qed.

Lemma mty_align_array m n : mty_align (array_mty m n) = mty_align m.
Proof. done. Qed.

(** The number of fields of a tuple type (the length of an array). *)
Definition mty_nfields (m : mty) : nat := if m is MTuple fs _ _ then length fs else 0.

Lemma mty_nfields_array m n : mty_nfields (array_mty m n) = n.
Proof. by rewrite /mty_nfields /array_mty /sl_mty /= length_zip_with length_array_offsets length_replicate Nat.min_id. Qed.

(** ** Head layouts (structs with an unsized tail)

MiniRust's [TupleHeadLayout] (without [packed_align]; see
[design_docs/layout-meta-and-slices.md], §11 and §13) is a [struct_layout] read as a
head: the offsets of the sized fields of a struct whose last field is unsized (its head),
the end of the head ([sl_size], MiniRust's [end]), and the alignment of the head.
The tail is at the end of the head rounded up to the alignment of the tail
([hl_tail_offset]); the alignment of the struct is that of the head and of the tail
([hl_full_align]: their [Nat.lcm], which is MiniRust's maximum for powers of two); its size is
the end of the tail rounded up to that alignment ([tail_sized_layout], MiniRust's
[full_size_and_align]). The end of a head need not be a multiple of its alignment. A head
layout is well formed for the head field types [ms] ([sl_hwf]) if it has an offset per field,
the fields are disjoint, well formed, aligned and end before [sl_size], and its alignment is a
power of two. Ill-formed head layouts are replaced by the [repr(C)] head ([c_hlayout],
[struct_hlay]), as for structs. *)
Definition hl_tail_offset (H : struct_layout) (ta : nat) : nat := align_up H.(sl_size) ta.
Definition hl_full_align (H : struct_layout) (ta : nat) : nat := Nat.lcm H.(sl_align) ta.

(** The layout of the struct of head [H] and a (sized) tail of MiniRust type [mt]: the head
    fields at their offsets and the tail at [hl_tail_offset]. It is the layout of the struct
    with a sized tail ([S<[T; n]>]), and, at the value-dependent MiniRust type of an unsized
    tail, the layout of a value of the unsized struct. *)
Definition tail_sized_layout (H : struct_layout) (mt : mty) : struct_layout :=
  SL (H.(sl_offsets) ++ [hl_tail_offset H (mty_align mt)])
     (align_up (hl_tail_offset H (mty_align mt) + mty_size mt) (hl_full_align H (mty_align mt)))
     (hl_full_align H (mty_align mt)).

Definition sl_hwf (H : struct_layout) (ms : list mty) : Prop :=
  length H.(sl_offsets) = length ms ∧
  mty_wf (MTuple (zip H.(sl_offsets) ms) (align_up H.(sl_size) H.(sl_align)) H.(sl_align)) ∧
  Forall (λ f, f.1 + mty_size f.2 ≤ H.(sl_size))%nat (zip H.(sl_offsets) ms).
Global Instance sl_hwf_dec H ms : Decision (sl_hwf H ms).
Proof. rewrite /sl_hwf. apply _. Defined.

Definition c_hlayout (ms : list mty) : struct_layout := SL (c_offsets 0 ms) (c_end 0 ms) (c_align ms).

Definition struct_hlay (H : struct_layout) (ms : list mty) : struct_layout :=
  if decide (sl_hwf H ms) then H else c_hlayout ms.

Lemma c_hlayout_wf ms : Forall mty_wf ms → sl_hwf (c_hlayout ms) ms.
Proof.
  intros Hms. have [Hl Hw] := c_layout_wf ms Hms. split_and!; [done|done|].
  eapply Forall_impl; [apply c_offsets_bounds|]. simpl. lia.
Qed.

Lemma struct_hlay_wf H ms : Forall mty_wf ms → sl_hwf (struct_hlay H ms) ms.
Proof. intros. rewrite /struct_hlay. case_decide; [done|by apply c_hlayout_wf]. Qed.

Lemma struct_hlay_wf_eq H ms : sl_hwf H ms → struct_hlay H ms = H.
Proof. intros. by rewrite /struct_hlay decide_True. Qed.

Lemma sl_hwf_align_pow2 H ms : sl_hwf H ms → is_pow2 H.(sl_align).
Proof. intros (_ & Hw & _). by apply mty_wf_tuple_inv in Hw as (_ & _ & _ & ? & _). Qed.

Lemma hl_full_align_pow2 H ms ta : sl_hwf H ms → is_pow2 ta → is_pow2 (hl_full_align H ta).
Proof. intros. apply is_pow2_lcm; [by eapply sl_hwf_align_pow2|done]. Qed.

Lemma tail_sized_layout_wf H ms mt :
  sl_hwf H ms → mty_wf mt → sl_wf (tail_sized_layout H mt) (ms ++ [mt]).
Proof.
  intros [Hlen [Hw Hb]] Hmt. apply mty_wf_tuple_inv in Hw as (Hd & _ & Hfw & Hp & _ & Hfa).
  have Hta := mty_align_pow2 _ Hmt. have Hpa := is_pow2_lcm _ _ Hp Hta.
  have Hpos := is_pow2_pos _ Hpa. have Htpos := is_pow2_pos _ Hta.
  set o := hl_tail_offset H (mty_align mt).
  have Ho : (H.(sl_size) ≤ o)%nat by apply align_up_ge.
  have Hz : zip (H.(sl_offsets) ++ [o]) (ms ++ [mt]) = zip H.(sl_offsets) ms ++ [(o, mt)].
  { clear -Hlen. revert ms Hlen. induction H.(sl_offsets) as [|o' os IH]; intros [|m' ms'] Hl;
      simpl in *; try lia; [done|]. f_equal. apply IH. lia. }
  split; [rewrite /= !length_app /=; lia|]. rewrite /sl_mty /= Hz. constructor.
  - intros i j o1 m1 o2 m2 Hij Hi Hj.
    have Hlz : length (zip H.(sl_offsets) ms) = length ms by rewrite /zip length_zip_with; lia.
    apply lookup_app_Some in Hi as [Hi|[Hi1 Hi]], Hj as [Hj|[Hj1 Hj]].
    + by apply (Hd i j o1 m1 o2 m2).
    + apply list_lookup_singleton_Some in Hj as [_ [= <- <-]].
      have := Forall_lookup_1 _ _ _ _ Hb Hi. simpl. lia.
    + apply list_lookup_singleton_Some in Hi as [_ [= <- <-]].
      have := Forall_lookup_1 _ _ _ _ Hb Hj. simpl. lia.
    + apply list_lookup_singleton_Some in Hi as [? _], Hj as [? _]. lia.
  - apply Forall_app. split.
    + eapply Forall_impl; [apply Hb|]. intros f Hf. simpl in Hf. rewrite /= -/o.
      have := align_up_ge (o + mty_size mt) (hl_full_align H (mty_align mt)). lia.
    + constructor; [|done]. simpl. apply align_up_ge.
  - apply Forall_app. split; [done|]. by constructor.
  - split_and!; [done|by apply align_up_divide|]. rewrite /fields_aligned Forall_app. split.
    + eapply Forall_impl; [apply Hfa|]. intros f [Hf1 Hf2]. split; [done|].
      etrans; [apply Hf2|apply Nat.divide_lcm_l].
    + constructor; [|done]. simpl. split; [by apply align_up_divide|apply Nat.divide_lcm_r].
Qed.

Lemma struct_lay_tail H ms mt :
  sl_hwf H ms → mty_wf mt → struct_lay (tail_sized_layout H mt) (ms ++ [mt]) = tail_sized_layout H mt.
Proof. intros. by apply struct_lay_wf_eq, tail_sized_layout_wf. Qed.

Lemma tail_sized_mty_wf H ms mt :
  sl_hwf H ms → mty_wf mt → mty_wf (sl_mty (tail_sized_layout H mt) (ms ++ [mt])).
Proof. intros. by apply tail_sized_layout_wf. Qed.

Lemma mty_align_tail_sized H ms mt :
  mty_align (sl_mty (tail_sized_layout H mt) ms) = hl_full_align H (mty_align mt).
Proof. done. Qed.

(** ** Explicit enum layouts

An enum layout [EL] gives, for each variant, the offset of its payload and its tagger, the
discriminator, the size and the alignment ([el_mty EL ms] for the payload types [ms]).
As for structs, an ill-formed layout is replaced ([enum_lay]): by the tagged layout
[tagged_layout ms] (a tag [enum_tag n] at offset 0, every payload after it at the
first multiple of the payload alignments, the size rounded up to the alignment), so that
[enum_mty EL ms] is always well formed when the [ms] are ([enum_mty_wf]), and the choice
depends only on the sizes and the alignments of the payloads ([enum_lay_layouts]). *)
Record enum_layout := EnumL {
  el_vars : list (nat * tagger); el_discr : discr; el_size : nat; el_align : nat }.

Global Instance enum_layout_eq_dec : EqDecision enum_layout.
Proof. solve_decision. Defined.

Definition el_mty (EL : enum_layout) (ms : list mty) : mty :=
  MEnum (zip_with (λ m v, (m, v.1, v.2)) ms EL.(el_vars)) EL.(el_discr) EL.(el_size)
    EL.(el_align).
Definition el_wf (EL : enum_layout) (ms : list mty) : Prop :=
  length EL.(el_vars) = length ms ∧ mty_wf (el_mty EL ms).
Global Instance el_wf_dec EL ms : Decision (el_wf EL ms).
Proof. rewrite /el_wf. apply _. Defined.

(** A one-byte tag for up to 256 variants. *)
Definition enum_tag (n : nat) : IntType :=
  IntTy false (if decide (n ≤ 256)%nat then 1%nat else n).
Definition seq_discr (n : nat) : discr :=
  DBranch 0 (enum_tag n) DInvalid
    ((λ i, ((Z.of_nat i, (Z.of_nat i + 1)%Z), DKnown (Z.of_nat i))) <$> seq 0 n).

(** The tagged layout ([repr(C, u8)]-like): the tag at offset 0, the payloads after it,
    at the tag size rounded up to the alignment of every payload ([tagged_offset], with the
    [repr(C)] alignment [c_align] of the payloads); the alignment is that of the tag and of
    the payloads, and the size is rounded up to it. *)
Definition tagged_offset (ms : list mty) : nat :=
  align_up (int_size (enum_tag (length ms))) (c_align ms).
Definition tagged_align (ms : list mty) : nat :=
  Nat.lcm (int_align (enum_tag (length ms))) (c_align ms).
Definition tagged_layout (ms : list mty) : enum_layout :=
  EnumL (imap (λ i _, (tagged_offset ms, [(0%nat, enum_tag (length ms), Z.of_nat i)])) ms)
    (seq_discr (length ms))
    (align_up (tagged_offset ms + list_max (mty_size <$> ms)) (tagged_align ms))%nat
    (tagged_align ms).

Lemma list_max_lookup (ns : list nat) i n : ns !! i = Some n → (n ≤ list_max ns)%nat.
Proof.
  intros Hi. have [Hle _] := list_max_le ns (list_max ns).
  have := Hle (le_n _). rewrite Forall_lookup. intros H. by apply (H i).
Qed.

Lemma enum_tag_in_range n i : (i < n)%nat → int_in_range (enum_tag n) (Z.of_nat i).
Proof.
  intros Hi. rewrite /int_in_range /int_modulus /=. case_decide.
  - rewrite Z.pow_1_r. lia.
  - split; [lia|]. have := Z.pow_gt_lin_r 256 (Z.of_nat n). lia.
Qed.

(** The discriminator of the tagged layout reads [i] from the tagger of variant [i]. *)
Lemma seq_discr_eval rd n i :
  (i < n)%nat → rd 0%nat (enum_tag n) = Some (Z.of_nat i) →
  discr_eval rd (seq_discr n) = Some (Z.of_nat i).
Proof.
  intros Hi Hrd. rewrite /seq_discr discr_eval_branch Hrd /=.
  rewrite (_ : list_find _ _ = Some (i, ((Z.of_nat i, (Z.of_nat i + 1)%Z), DKnown (Z.of_nat i)))) //.
  apply list_find_Some. split; [|split].
  - rewrite list_lookup_fmap lookup_seq_lt //.
  - simpl. lia.
  - intros j y Hj Hji. rewrite list_lookup_fmap lookup_seq_lt in Hj; [|lia].
    simplify_eq/=. lia.
Qed.

Lemma seq_discr_eval_r rd n i :
  (i < n)%nat → rd 0%nat (enum_tag n) = Some (Z.of_nat i, (Z.of_nat i + 1)%Z) →
  discr_eval_r rd (seq_discr n) = Some (Z.of_nat i).
Proof.
  intros Hi Hrd. rewrite /seq_discr discr_eval_r_branch Hrd /=.
  rewrite (_ : vr_pick _ _ _ _ = Some (DKnown (Z.of_nat i))) //.
  have : (0 ≤ i < 0 + n)%nat by lia. generalize 0%nat as k. clear Hrd Hi.
  induction n as [|n IH]; intros k Hk; [lia|]. simpl.
  case_decide; [|case_decide].
  - apply IH. lia.
  - assert (i = k) as -> by lia. done.
  - lia.
Qed.

(** The tagged layouts: the discriminator reads only the tag, before every payload, which
    the tagger of variant [i] sets to [i]. *)
Lemma seq_discr_checks (vars : list (pbytes * nat * tagger)) n sz :
  length vars = n →
  (∀ i v, vars !! i = Some v →
    int_size (enum_tag n) ≤ v.1.2 ∧ v.2 = [(0%nat, enum_tag n, Z.of_nat i)])%nat →
  (int_size (enum_tag n) ≤ sz)%nat →
  discr_uniform_pb vars sz (seq_discr n) ∧ discr_ok_pb vars (seq_discr n).
Proof.
  intros <- Hv Hsz. split.
  - rewrite /seq_discr discr_uniform_pb_branch. split_and!; [rewrite /enum_tag /=; case_decide; lia|done| |done|].
    + apply Forall_lookup. intros i v Hi. rewrite /read_uniform_pb. left. left.
      by destruct (Hv i v Hi).
    + apply Forall_fmap, Forall_forall. intros. done.
  - apply Forall2_lookup. intros i. destruct (seq 0 (length vars) !! i) as [i'|] eqn:Hi'.
    + apply lookup_seq in Hi' as [-> Hlt].
      destruct (vars !! i) as [v|] eqn:Hi; [|apply lookup_ge_None in Hi; lia].
      constructor. apply (seq_discr_eval_r _ (length vars) i); [done|].
      destruct (Hv i v Hi) as [_ Htg]. by rewrite /variant_reader_pb Htg /= decide_True.
    + apply lookup_ge_None in Hi'. rewrite length_seq in Hi'.
      rewrite lookup_ge_None_2; [constructor|lia].
Qed.

Lemma discr_reads_seq_discr n : discr_reads (seq_discr n) = [(0%nat, enum_tag n)].
Proof.
  rewrite /seq_discr /=. f_equal. generalize 0%nat. induction n as [|n IH]; intros k; [done|].
  simpl. apply IH.
Qed.

Lemma discr_depth_seq n : discr_depth (seq_discr n) = 1%nat.
Proof. rewrite /seq_discr /=. induction (seq 0 n) as [|i l IH]; simpl in *; [done|exact IH]. Qed.

Lemma el_mty_tagged ms :
  el_mty (tagged_layout ms) ms =
  MEnum (imap (λ i m, (m, tagged_offset ms, [(0%nat, enum_tag (length ms), Z.of_nat i)])) ms)
    (seq_discr (length ms))
    (align_up (tagged_offset ms + list_max (mty_size <$> ms)) (tagged_align ms))%nat
    (tagged_align ms).
Proof.
  rewrite /el_mty /tagged_layout /=. f_equal. apply list_eq=> k.
  rewrite lookup_zip_with !list_lookup_imap. by destruct (ms !! k).
Qed.

Lemma tagged_layout_wf ms : Forall mty_wf ms → el_wf (tagged_layout ms) ms.
Proof.
  intros Hms. split; [by rewrite /= length_imap|]. rewrite el_mty_tagged.
  have Hmax : ∀ i m, ms !! i = Some m → (mty_size m ≤ list_max (mty_size <$> ms))%nat.
  { intros i m Hi. apply (list_max_lookup _ i). by rewrite list_lookup_fmap Hi. }
  have Hcp := c_align_pow2 ms Hms.
  have Hts : (int_size (enum_tag (length ms)) ≤ tagged_offset ms)%nat by apply align_up_ge.
  have Hsz : (tagged_offset ms + list_max (mty_size <$> ms) ≤
    align_up (tagged_offset ms + list_max (mty_size <$> ms)) (tagged_align ms))%nat
    by apply align_up_ge.
  have Hts' := Hts. simpl in Hts'.
  have Hap : is_pow2 (tagged_align ms) by apply is_pow2_lcm; [apply int_align_pow2|].
  have Hoffset : Nat.divide (c_align ms) (tagged_offset ms) by apply align_up_divide, is_pow2_pos.
  have Hcal : Nat.divide (c_align ms) (tagged_align ms) by apply Nat.divide_lcm_r.
  have Htal : int_aligned 0 (enum_tag (length ms)) (tagged_align ms).
  { split; [apply Nat.divide_0_r|apply Nat.divide_lcm_l]. }
  constructor; [split_and!| |].
  - apply Forall_lookup. intros i v. rewrite list_lookup_imap.
    destruct (ms !! i) as [m|] eqn:Hi; simpl; intros Hv; simplify_eq/=.
    have := Hmax _ _ Hi. split; [lia|]. split.
    + constructor; [|done]. simpl. split_and!; [lia|lia|].
      apply enum_tag_in_range. by eapply lookup_lt_Some.
    + rewrite /tagger_ranges /=. apply ranges_disjoint_cons. split; [done|].
      intros ??????? Hk. by rewrite lookup_nil in Hk.
  - eapply proj1, seq_discr_checks; [by rewrite /vars_pb length_fmap length_imap| |lia].
    intros i v. rewrite /vars_pb list_lookup_fmap list_lookup_imap.
    destruct (ms !! i) as [m|]; simpl; intros Hv; simplify_eq/=. split; [lia|done].
  - eapply proj2, (seq_discr_checks _ _ (int_size (enum_tag (length ms))));
      [by rewrite /vars_pb length_fmap length_imap| |done].
    intros i v. rewrite /vars_pb list_lookup_fmap list_lookup_imap.
    destruct (ms !! i) as [m|]; simpl; intros Hv; simplify_eq/=. split; [lia|done].
  - apply Forall_lookup. intros i v. rewrite list_lookup_imap.
    destruct (ms !! i) as [m|] eqn:Hi; simpl; intros Hv; simplify_eq/=.
    by apply (Forall_lookup_1 _ _ _ _ Hms Hi).
  - rewrite /enum_align_ok. split_and!; [done|by apply align_up_divide, is_pow2_pos| |].
    + apply Forall_lookup. intros i v. rewrite list_lookup_imap.
      destruct (ms !! i) as [m|] eqn:Hi; simpl; intros Hv; simplify_eq/=.
      have Hm : Nat.divide (mty_align m) (c_align ms).
      { apply (Forall_lookup_1 _ _ _ _ (c_align_divide ms) Hi). }
      split_and!; [by etrans|by etrans|]. by constructor.
    + rewrite discr_reads_seq_discr. by constructor.
Qed.

(** [tagged_layout] depends only on the sizes and the alignments of the payloads. *)
Lemma c_align_aligns ms ms' : mty_align <$> ms = mty_align <$> ms' → c_align ms = c_align ms'.
Proof.
  revert ms'. induction ms as [|m ms IH]; intros [|m' ms'] Ha; [done|discriminate|discriminate|].
  simpl in Ha. injection Ha as Ha1 Ha2. simpl. by rewrite Ha1 (IH ms').
Qed.

Lemma discr_eval_r_mono rd rd' d t :
  (∀ offset it r, rd offset it = Some r → rd' offset it = Some r) →
  discr_eval_r rd d = Some t → discr_eval_r rd' d = Some t.
Proof.
  intros Hrd. induction d as [t'| |offset it fb ch IHfb IH] using discr_ind'; [done|done|].
  rewrite !discr_eval_r_branch. destruct (rd offset it) as [[lo hi]|] eqn:Hr; simpl; [|done].
  rewrite (Hrd _ _ _ Hr) /=. destruct (vr_pick fb ch lo hi) as [c|] eqn:Hp; simpl; [|done].
  destruct (vr_pick_elem _ _ _ _ _ Hp) as [->|[r Hr']]; [done|].
  apply elem_of_list_lookup in Hr' as [k Hk]. apply (Forall_lookup_1 _ _ _ _ IH Hk).
Qed.

(** The checks of the discriminator depend only on the offsets, the taggers, the sizes and
    the valid reads of the payloads, and hold for payloads with more valid reads. *)
Definition vars_le (vars vars' : list (pbytes * nat * tagger)) : Prop :=
  Forall2 (λ v v', v.1.2 = v'.1.2 ∧ v.2 = v'.2 ∧ pb_size v.1.1 = pb_size v'.1.1 ∧
    pb_read_le v.1.1 v'.1.1) vars vars'.

Lemma discr_uniform_pb_le vars vars' sz d :
  vars_le vars vars' → discr_uniform_pb vars sz d → discr_uniform_pb vars' sz d.
Proof.
  intros Hv. induction d as [t| |offset it fb ch IHfb IH] using discr_ind'; [done|done|].
  rewrite !discr_uniform_pb_branch. intros (Hp & Hb & Hr & Hfb & Hch).
  split_and!; [done|done| |by apply IHfb|].
  - apply Forall_lookup. intros k v' Hk'.
    destruct (Forall2_lookup_r _ _ _ _ _ Hv Hk') as (v & Hk & Ho & _ & Hs & Hle).
    have := Forall_lookup_1 _ _ _ _ Hr Hk. rewrite /read_uniform_pb Ho Hs.
    destruct (pb_read v.1.1 _ _) as [[lo hi]|] eqn:Hvr.
    + by rewrite (Hle _ _ _ Hvr).
    + intros [?|[_ []]]. by left.
  - apply Forall_lookup. intros k c Hk. apply (Forall_lookup_1 _ _ _ _ IH Hk).
    apply (Forall_lookup_1 _ _ _ _ Hch Hk).
Qed.

Lemma discr_ok_pb_le vars vars' d : vars_le vars vars' → discr_ok_pb vars d → discr_ok_pb vars' d.
Proof.
  intros Hv Hok. have Hl := Forall2_length _ _ _ Hv. rewrite /discr_ok_pb -Hl.
  apply Forall2_lookup. intros k. destruct (seq 0 _ !! k) as [k'|] eqn:Hk.
  - have Hlt := lookup_lt_Some _ _ _ Hk. rewrite length_seq in Hlt.
    destruct (lookup_lt_is_Some_2 vars' k) as [v' Hk']; [lia|]. rewrite Hk'. constructor.
    destruct (Forall2_lookup_r _ _ _ _ _ Hv Hk') as (v & Hkv & Ho & Htg & _ & Hle).
    have := Forall2_lookup_lr _ _ _ _ _ _ Hok Hk Hkv. apply discr_eval_r_mono.
    intros offset it r. rewrite /variant_reader_pb Ho Htg.
    destruct (tagger_reader _ _ _); [done|]. case_decide; [apply Hle|done].
  - rewrite lookup_ge_None_2; [constructor|]. apply lookup_ge_None in Hk.
    rewrite length_seq in Hk. lia.
Qed.

(** ** Discriminators checked against possible bytes

[discr_valid EL pbs]: the discriminator of [EL] is uniform and gives each variant (as
[discr_uniform] and [discr_ok]) for payloads with the possible bytes [pbs]
([el_vars_pb]). It is decidable. For the descriptions of MiniRust types it is the check of
[el_wf] ([el_wf_discr_valid]); it holds for payloads with more valid reads
([discr_valid_le]) and for the tagged layouts ([discr_valid_tagged]). The syntactic types
check their enum layouts against their possible bytes ([syn_pbytes] in
[prophecy/syn_type.v]), which see no niche in a cell. *)
Definition el_vars_pb (EL : enum_layout) (pbs : list pbytes) : list (pbytes * nat * tagger) :=
  zip_with (λ p v, (p, v.1, v.2)) pbs EL.(el_vars).
Definition discr_valid (EL : enum_layout) (pbs : list pbytes) : Prop :=
  discr_uniform_pb (el_vars_pb EL pbs) EL.(el_size) EL.(el_discr) ∧
  discr_ok_pb (el_vars_pb EL pbs) EL.(el_discr).
Global Instance discr_valid_dec EL pbs : Decision (discr_valid EL pbs).
Proof. rewrite /discr_valid /discr_ok_pb. apply _. Defined.

Lemma el_vars_pb_mty EL ms :
  el_vars_pb EL (mty_pbytes <$> ms) = vars_pb (zip_with (λ m v, (m, v.1, v.2)) ms EL.(el_vars)).
Proof.
  rewrite /el_vars_pb /vars_pb. generalize EL.(el_vars). induction ms as [|m ms IH]; [done|].
  intros [|v vs]; [done|]. by rewrite /= IH.
Qed.

Lemma el_wf_discr_valid EL ms : el_wf EL ms → discr_valid EL (mty_pbytes <$> ms).
Proof.
  intros [_ (Hok & _)%mty_wf_enum_inv]. destruct Hok as (_ & Hu & Hd).
  rewrite /discr_valid el_vars_pb_mty. done.
Qed.

Lemma discr_valid_le EL pbs pbs' :
  Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_le p p') pbs pbs' →
  discr_valid EL pbs → discr_valid EL pbs'.
Proof.
  intros Hpbs [Hu Hd].
  have Hle : vars_le (el_vars_pb EL pbs) (el_vars_pb EL pbs').
  { clear Hu Hd. rewrite /el_vars_pb. generalize EL.(el_vars).
    induction Hpbs as [|p p' pbs pbs' [Hs Hr] _ IH]; intros [|v vs]; simpl; constructor; [|apply IH].
    done. }
  split; [by eapply discr_uniform_pb_le|by eapply discr_ok_pb_le].
Qed.

Lemma discr_valid_tagged ms pbs : length pbs = length ms → discr_valid (tagged_layout ms) pbs.
Proof.
  intros Hl.
  have Hts : (int_size (enum_tag (length ms)) ≤ tagged_offset ms)%nat by apply align_up_ge.
  have Hsz : (tagged_offset ms ≤ (tagged_layout ms).(el_size))%nat.
  { rewrite /=. etrans; [|apply align_up_ge]. lia. }
  have Hv : ∀ i v, el_vars_pb (tagged_layout ms) pbs !! i = Some v →
    (int_size (enum_tag (length ms)) ≤ v.1.2)%nat ∧
    v.2 = [(0%nat, enum_tag (length ms), Z.of_nat i)].
  { intros i v. rewrite /el_vars_pb lookup_zip_with /= list_lookup_imap.
    destruct (pbs !! i), (ms !! i); intros; simplify_eq/=; done. }
  have Hlen : length (el_vars_pb (tagged_layout ms) pbs) = length ms.
  { by rewrite /el_vars_pb length_zip_with /= length_imap Hl Nat.min_id. }
  split; [apply seq_discr_checks; [done|done|lia]|].
  eapply proj2, (seq_discr_checks _ _ (int_size (enum_tag (length ms)))); [done|done|done].
Qed.

(** The effective layout of an enum: [EL] if it is well formed for the MiniRust types [ms]
    of the payloads and valid for their possible bytes [pbs] ([discr_valid]), else
    [tagged_layout ms]. *)
Definition enum_lay (EL : enum_layout) (ms : list mty) (pbs : list pbytes) : enum_layout :=
  if decide (el_wf EL ms ∧ discr_valid EL pbs) then EL else tagged_layout ms.
Definition enum_mty (EL : enum_layout) (ms : list mty) (pbs : list pbytes) : mty :=
  el_mty (enum_lay EL ms pbs) ms.

Lemma enum_lay_wf EL ms pbs : Forall mty_wf ms → el_wf (enum_lay EL ms pbs) ms.
Proof. intros. rewrite /enum_lay. case_decide as Hd; [by destruct Hd|by apply tagged_layout_wf]. Qed.

Lemma enum_lay_valid EL ms pbs : length pbs = length ms → discr_valid (enum_lay EL ms pbs) pbs.
Proof. intros. rewrite /enum_lay. case_decide as Hd; [by destruct Hd|by apply discr_valid_tagged]. Qed.

Lemma enum_mty_wf EL ms pbs : Forall mty_wf ms → mty_wf (enum_mty EL ms pbs).
Proof. intros. by apply enum_lay_wf. Qed.

Lemma length_enum_lay EL ms pbs :
  Forall mty_wf ms → length (enum_lay EL ms pbs).(el_vars) = length ms.
Proof. intros. by apply enum_lay_wf. Qed.

Lemma enum_lay_wf_eq EL ms pbs : el_wf EL ms → discr_valid EL pbs → enum_lay EL ms pbs = EL.
Proof. intros. by rewrite /enum_lay decide_True. Qed.

Lemma enum_lay_tagged ms pbs :
  Forall mty_wf ms → length pbs = length ms →
  enum_lay (tagged_layout ms) ms pbs = tagged_layout ms.
Proof. intros. apply enum_lay_wf_eq; [by apply tagged_layout_wf|by apply discr_valid_tagged]. Qed.

(** ** The null niche

The layout of [Option<&T>] and [Option<Box<T>>] (Rust guarantees it): the size and the
alignment of a pointer; [None] is the null address (the tagger writes [0] at [usize]), and
[Some] is the pointer at offset 0, whose address is not null: the discriminator reads the
address at [usize] (a niche read in the payload of [Some], uniform: every valid pointer
goes to the fallback). *)
Definition null_niche_layout : enum_layout :=
  EnumL [(0%nat, [(0%nat, usize, 0)]); (0%nat, [])]
    (DBranch 0 usize (DKnown 1) [((0, 1), DKnown 0)]) PTR_SIZE PTR_ALIGN.

Local Lemma null_niche_wf_raw : el_wf null_niche_layout [MTuple [] 0 1; MPtr (PTRaw MKThin)].
Proof.
  have Hs := PTR_SIZE_pos. have Ha := PTR_ALIGN_usize.
  have Hm : 1 < int_modulus usize.
  { rewrite /int_modulus -(Z.pow_0_r 256). apply Z.pow_lt_mono_r; simpl; lia. }
  split; [done|]. rewrite /el_mty /=. constructor.
  - split_and!.
    + constructor; [|constructor; [|done]].
      * simpl. split; [lia|]. split.
        -- constructor; [|done]. simpl. split_and!; [lia|right; lia|].
           rewrite /int_in_range /=. lia.
        -- apply ranges_disjoint_cons. split; [done|]. intros ??????? Hk.
           by rewrite lookup_nil in Hk.
      * simpl. split; [lia|]. split; [done|]. intros ??????? Hk. by rewrite lookup_nil in Hk.
    + apply discr_uniform_pb_branch. split_and!; [simpl; lia|simpl; lia| | |].
      * constructor; [left; right; simpl; lia|]. constructor; [|done]. right.
        split; [simpl; lia|]. rewrite /= decide_True //. rewrite /= decide_True; [by eexists|lia].
      * done.
      * repeat constructor.
    + constructor; [|constructor; [|done]].
      * rewrite discr_eval_r_branch /variant_reader_pb /=.
        repeat (case_decide; simpl; try lia); naive_solver.
      * rewrite discr_eval_r_branch /variant_reader_pb /=.
        repeat (case_decide; simpl; try lia); naive_solver.
  - constructor; [by apply mty_wf_tuple_nil; [apply is_pow2_1|apply Nat.divide_0_r]|].
    constructor; [constructor|done].
  - split_and!; [apply PTR_ALIGN_pow2|apply PTR_ALIGN_divide| |].
    + constructor; [|constructor; [|done]]; simpl.
      * split_and!; [apply Nat.divide_1_l|apply Nat.divide_1_l|].
        constructor; [|done]. rewrite /int_aligned /= Ha. split; [apply Nat.divide_0_r|done].
      * split_and!; [apply Nat.divide_0_r|done|done].
    + constructor; [|done]. rewrite /int_aligned /= Ha. split; [apply Nat.divide_0_r|done].
Qed.

(** The null niche is valid for the possible bytes of [()] and of a pointer. *)
Lemma null_niche_valid : discr_valid null_niche_layout [PBTuple [] 0; PBPtr].
Proof. exact (el_wf_discr_valid _ _ null_niche_wf_raw). Qed.

(** The structural conditions of [el_wf] depend only on the sizes and the alignments of the
    payloads, and its discriminator checks are those of [discr_valid]. *)
Lemma el_wf_layouts EL ms ms' :
  Forall mty_wf ms' → mty_size <$> ms = mty_size <$> ms' → mty_align <$> ms = mty_align <$> ms' →
  discr_valid EL (mty_pbytes <$> ms') → el_wf EL ms → el_wf EL ms'.
Proof.
  intros Hw' Hs Ha [Hu' Hok'] [Hlen Hwf]. rewrite el_vars_pb_mty in Hu', Hok'. have Hl : length ms = length ms'.
  { by rewrite -(length_fmap mty_size ms) Hs length_fmap. }
  split; [lia|]. apply mty_wf_enum_inv in Hwf as [(Hb & Ht & Hd) (_ & Hal & Hdv & Hpa & Hra)].
  have Hsz : ∀ k v, zip_with (λ m v, (m, v.1, v.2)) ms' EL.(el_vars) !! k = Some v →
    ∃ v0, zip_with (λ m v, (m, v.1, v.2)) ms EL.(el_vars) !! k = Some v0 ∧
      v0.1.2 = v.1.2 ∧ v0.2 = v.2 ∧ mty_size v0.1.1 = mty_size v.1.1 ∧ mty_wf v.1.1 ∧
      mty_align v0.1.1 = mty_align v.1.1.
  { intros k v. rewrite !lookup_zip_with.
    destruct (ms' !! k) as [m'|] eqn:Hk'; [|done].
    destruct (el_vars EL !! k) as [[o tg]|]; [|done]. simpl. intros [= <-].
    have Hk : is_Some (ms !! k) by (apply lookup_lt_is_Some_2; apply lookup_lt_Some in Hk'; lia).
    destruct Hk as [m Hk]. exists (m, o, tg). rewrite Hk. split_and!; [done..| | |].
    - have : (mty_size <$> ms) !! k = (mty_size <$> ms') !! k by rewrite Hs.
      rewrite !list_lookup_fmap Hk Hk'. by intros [=].
    - by apply (Forall_lookup_1 _ _ _ _ Hw' Hk').
    - have : (mty_align <$> ms) !! k = (mty_align <$> ms') !! k by rewrite Ha.
      rewrite !list_lookup_fmap Hk Hk'. by intros [=]. }
  constructor; [split_and!| |].
  - apply Forall_lookup. intros k v Hv. destruct (Hsz k v Hv) as (v0 & Hv0 & Ho & Htg & Hs0 & _).
    have := Forall_lookup_1 _ _ _ _ Hb Hv0. rewrite Ho Htg Hs0. done.
  - exact Hu'.
  - exact Hok'.
  - apply Forall_lookup. intros k v Hv. by destruct (Hsz k v Hv) as (? & ? & ? & ? & ? & ? & ?).
  - rewrite /enum_align_ok. split_and!; [done|done| |done].
    apply Forall_lookup. intros k v Hv. destruct (Hsz k v Hv) as (v0 & Hv0 & Ho & Htg & _ & _ & Ha0).
    have := Forall_lookup_1 _ _ _ _ Hpa Hv0. by rewrite Ho Htg Ha0.
Qed.

(** The null niche is the layout of an option of any thin pointer. *)
Lemma null_niche_wf pt : pt_kind pt = MKThin → el_wf null_niche_layout [MTuple [] 0 1; MPtr pt].
Proof.
  intros Hk. apply (el_wf_layouts _ [MTuple [] 0 1; MPtr (PTRaw MKThin)]).
  - constructor; [by apply mty_wf_tuple_nil; [apply is_pow2_1|apply Nat.divide_0_r]|].
    constructor; [constructor|done].
  - by rewrite /= /pt_size Hk.
  - done.
  - rewrite /= /pt_pbytes Hk. apply null_niche_valid.
  - apply null_niche_wf_raw.
Qed.

Lemma tagged_layout_layouts ms ms' :
  mty_size <$> ms = mty_size <$> ms' → mty_align <$> ms = mty_align <$> ms' →
  tagged_layout ms = tagged_layout ms'.
Proof.
  intros Hs Ha. have Hl : length ms = length ms'.
  { by rewrite -(length_fmap mty_size ms) Hs length_fmap. }
  rewrite /tagged_layout /tagged_offset /tagged_align Hl Hs (c_align_aligns ms ms' Ha). f_equal. apply list_eq. intros k. rewrite !list_lookup_imap.
  destruct (ms !! k) eqn:Hk, (ms' !! k) eqn:Hk'; try done.
  - apply lookup_lt_Some in Hk. apply lookup_ge_None in Hk'. lia.
  - apply lookup_lt_Some in Hk'. apply lookup_ge_None in Hk. lia.
Qed.

Lemma Forall2_pb_read_le pbs pbs' :
  pb_size <$> pbs = pb_size <$> pbs' → Forall2 pb_read_le pbs pbs' →
  Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_le p p') pbs pbs'.
Proof.
  intros Hs H. revert Hs. induction H as [|p p' pbs pbs' Hp _ IH]; [constructor|].
  intros [= Hs1 Hs2]. constructor; [done|by apply IH].
Qed.

(** The effective layout depends only on the sizes and the alignments of the (well-formed)
    payloads, and on the valid reads of their possible bytes [pbs], which are valid reads
    of their MiniRust types (as [syn_pbytes_le_mty]). *)
Lemma enum_lay_layouts EL ms ms' pbs pbs' :
  Forall mty_wf ms → Forall mty_wf ms' →
  mty_size <$> ms = mty_size <$> ms' → mty_align <$> ms = mty_align <$> ms' →
  pb_size <$> pbs = mty_size <$> ms → pb_size <$> pbs' = mty_size <$> ms' →
  Forall2 (λ p m, pb_read_le p (mty_pbytes m)) pbs ms →
  Forall2 (λ p m, pb_read_le p (mty_pbytes m)) pbs' ms' →
  Forall2 pb_read_eq pbs pbs' →
  enum_lay EL ms pbs = enum_lay EL ms' pbs'.
Proof.
  intros Hw Hw' Hs Ha Hps Hps' Hle Hle' Heq.
  have Hmty : ∀ ms pbs, pb_size <$> pbs = mty_size <$> ms →
    Forall2 (λ p m, pb_read_le p (mty_pbytes m)) pbs ms →
    Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_le p p') pbs (mty_pbytes <$> ms).
  { intros ms0 pbs0 Hs0 Hl0. apply Forall2_pb_read_le.
    - rewrite Hs0. clear. induction ms0 as [|m ms0 IH]; [done|]. rewrite !fmap_cons pb_size_mty. f_equal. apply IH.
    - by apply Forall2_fmap_r. }
  have Hpp : Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_le p p') pbs pbs'.
  { apply Forall2_pb_read_le; [by rewrite Hps Hps' Hs|].
    eapply Forall2_impl; [exact Heq|]. intros p p' He offset it r. by rewrite He. }
  have Hpp' : Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_le p p') pbs' pbs.
  { apply Forall2_pb_read_le; [by rewrite Hps Hps' Hs|].
    apply Forall2_flip. eapply Forall2_impl; [exact Heq|]. intros p p' He offset it r. by rewrite He. }
  rewrite /enum_lay.
  destruct (decide (el_wf EL ms ∧ discr_valid EL pbs)) as [[H1 H2]|H],
    (decide (el_wf EL ms' ∧ discr_valid EL pbs')) as [H'|H']; try done.
  - exfalso. apply H'. have H2' := discr_valid_le _ _ _ Hpp H2. split; [|done].
    apply (el_wf_layouts EL ms ms'); [done..| |done].
    by eapply discr_valid_le; [apply Hmty|].
  - exfalso. apply H. destruct H' as [H1' H2']. have H2 := discr_valid_le _ _ _ Hpp' H2'.
    split; [|done]. apply (el_wf_layouts EL ms' ms); [done|done|done| |done].
    by eapply discr_valid_le; [apply Hmty|].
  - by apply tagged_layout_layouts.
Qed.

(** ** Union layouts

[mty_used m] over-approximates the bytes that [decode_value m] reads, so that bytes that
agree there decode alike ([decode_used]). A union layout _covers_ its fields when the bytes
that the decoding of each field reads lie in the chunks ([ul_covered]; this is the FIXME of
MiniRust's [well-formed.md] on [Type::Union], adopted): then the chunks of a union
determine the decoding of each of its fields ([ul_covered_decode]). As for structs and
enums, an explicit union layout that is not well formed is replaced by the [repr(C)] layout
([union_lay]), which covers its fields with a single chunk. *)
Definition in_range (r : nat * nat) (j : nat) : Prop := (r.1 ≤ j < r.1 + r.2)%nat.
Definition in_ranges (rs : list (nat * nat)) (j : nat) : Prop := Exists (λ r, in_range r j) rs.
Definition shift_ranges (o : nat) (rs : list (nat * nat)) : list (nat * nat) :=
  (λ r, (o + r.1, r.2)%nat) <$> rs.
(** The ranges [rs] lie in the ranges [rs']. *)
Definition ranges_sub (rs rs' : list (nat * nat)) : Prop :=
  Forall (λ r, Forall (in_ranges rs') (seq r.1 r.2)) rs.

Global Instance in_range_dec r j : Decision (in_range r j).
Proof. rewrite /in_range. apply _. Defined.
Global Instance in_ranges_dec rs j : Decision (in_ranges rs j).
Proof. rewrite /in_ranges. apply _. Defined.
Global Instance ranges_sub_dec rs rs' : Decision (ranges_sub rs rs').
Proof. rewrite /ranges_sub. apply _. Defined.

Lemma ranges_sub_spec rs rs' j : ranges_sub rs rs' → in_ranges rs j → in_ranges rs' j.
Proof.
  rewrite /ranges_sub /in_ranges Forall_forall Exists_exists. intros Hsub (r & Hr & Hj).
  have := Hsub r Hr. rewrite Forall_forall. intros H. apply H, elem_of_seq. done.
Qed.

Lemma in_ranges_shift o rs j : in_ranges (shift_ranges o rs) j ↔ ∃ j', j = (o + j')%nat ∧ in_ranges rs j'.
Proof.
  rewrite /in_ranges /shift_ranges Exists_fmap Exists_exists /in_range /=. split.
  - intros (r & Hr & Hj). exists (j - o)%nat. split; [lia|]. apply Exists_exists.
    exists r. split; [done|lia].
  - intros (j' & -> & Hx). apply Exists_exists in Hx as (r & Hr & Hj). exists r. split; [done|lia].
Qed.

Lemma in_ranges_singleton r j : in_ranges [r] j ↔ in_range r j.
Proof. rewrite /in_ranges Exists_cons Exists_nil. tauto. Qed.

Lemma in_ranges_foldr {A} (g : A → list (nat * nat)) (xs : list A) j :
  in_ranges (foldr (λ x acc, g x ++ acc) [] xs) j ↔ ∃ k x, xs !! k = Some x ∧ in_ranges (g x) j.
Proof.
  rewrite /in_ranges. induction xs as [|x xs IH]; simpl.
  - rewrite Exists_nil. split; [done|]. by intros (? & ? & ? & _).
  - rewrite Exists_app IH. split.
    + intros [H|(k & y & Hk & H)]; [by exists 0%nat, x|by exists (S k), y].
    + intros ([|k] & y & Hk & H); simplify_eq/=; [by left|right; by exists k, y].
Qed.

(** The bytes that decoding reads: the whole value for a leaf; the bytes of the fields of a
    tuple; the reads of the discriminator and the bytes of the payloads of an enum; the
    chunks of a union. *)
Fixpoint mty_used (m : mty) : list (nat * nat) :=
  match m with
  | MInt it => [(0%nat, int_size it)]
  | MBool => [(0%nat, 1%nat)]
  | MPtr pt => [(0%nat, pt_size pt)]
  | MTuple fs _ _ =>
      (fix go fs := match fs with
        | [] => [] | (o, f) :: fs => shift_ranges o (mty_used f) ++ go fs end) fs
  | MEnum vars d _ _ =>
      ((λ r, (r.1, int_size r.2)) <$> discr_reads d) ++
      (fix go vars := match vars with
        | [] => [] | (vm, o, _) :: vars => shift_ranges o (mty_used vm) ++ go vars end) vars
  | MUnion _ chs _ _ => chs
  end.

Lemma mty_used_tuple fs sz al :
  mty_used (MTuple fs sz al) = foldr (λ f acc, shift_ranges f.1 (mty_used f.2) ++ acc) [] fs.
Proof. simpl. induction fs as [|[o f] fs IH]; [done|]. by rewrite /= IH. Qed.

Lemma mty_used_enum vars d sz al :
  mty_used (MEnum vars d sz al) = ((λ r, (r.1, int_size r.2)) <$> discr_reads d) ++
    foldr (λ v acc, shift_ranges v.1.2 (mty_used v.1.1) ++ acc) [] vars.
Proof. simpl. f_equal. induction vars as [|[[vm o] tg] vars IH]; [done|]. by rewrite /= IH. Qed.

Lemma decode_value_None_length m bs : length bs ≠ mty_size m → decode_value m bs = None.
Proof. destruct (decode_value m bs) eqn:H; [|done]. by apply decode_value_length in H. Qed.

Lemma list_slice_agree {A} (bs bs' : list A) o n :
  (∀ j, (j < n)%nat → bs !! (o + j)%nat = bs' !! (o + j)%nat) →
  list_slice o n bs = list_slice o n bs'.
Proof.
  intros H. apply list_eq. intros j. rewrite /list_slice. destruct (decide (j < n)%nat).
  - rewrite !lookup_take // !lookup_drop. by apply H.
  - rewrite !lookup_take_ge //; lia.
Qed.

Lemma length_list_slice_eq {A} (bs bs' : list A) o n :
  length bs = length bs' → length (list_slice o n bs) = length (list_slice o n bs').
Proof. intros. by rewrite /list_slice !length_take !length_drop H. Qed.

Lemma decode_used_leaf m bs bs' :
  length bs = length bs' → (∀ j, (j < mty_size m)%nat → bs !! j = bs' !! j) →
  decode_value m bs = decode_value m bs'.
Proof.
  intros Hlen Hag. destruct (decide (length bs = mty_size m)).
  - f_equal. apply list_eq. intros j. destruct (decide (j < mty_size m)%nat); [by apply Hag|].
    rewrite !lookup_ge_None_2 //; lia.
  - rewrite !decode_value_None_length //; lia.
Qed.

(** Bytes that agree on the used bytes decode alike. *)
Lemma decode_used m bs bs' :
  length bs = length bs' → (∀ j, in_ranges (mty_used m) j → bs !! j = bs' !! j) →
  decode_value m bs = decode_value m bs'.
Proof.
  revert bs bs'. induction m as [it| | |fs sz al IH|vars d sz al IH|fs chs sz al _] using mty_ind';
    intros bs bs' Hlen Hag.
  1-3: apply decode_used_leaf; [done|]; intros j Hj; apply Hag, in_ranges_singleton;
    rewrite /in_range /=; simpl in Hj; lia.
  - rewrite !decode_value_tuple -Hlen. case_decide; [|done]. f_equal.
    rewrite mty_used_tuple in Hag. revert Hag.
    induction IH as [|[o f] fs Hf _ IHfs]; intros Hag; [done|]. simpl.
    rewrite (Hf (list_slice o (mty_size f) bs) (list_slice o (mty_size f) bs')).
    + rewrite IHfs; [done|]. intros j Hj. apply Hag. simpl. rewrite /in_ranges Exists_app. by right.
    + by apply length_list_slice_eq.
    + intros j Hj. rewrite /list_slice. destruct (decide (j < mty_size f)%nat).
      * rewrite !lookup_take // !lookup_drop. apply Hag. simpl. rewrite /in_ranges Exists_app.
        left. apply in_ranges_shift. by exists j.
      * rewrite !lookup_take_ge //; lia.
  - rewrite !decode_value_enum -Hlen. case_decide; [|done].
    rewrite mty_used_enum in Hag.
    have -> : decode_discr d bs = decode_discr d bs'.
    { apply discr_eval_agree. intros offset it Hr. rewrite /bytes_reader. f_equal.
      apply list_slice_agree. intros j Hj. apply Hag. rewrite /in_ranges Exists_app. left.
      rewrite Exists_fmap Exists_exists. exists (offset, it). split; [done|].
      rewrite /in_range /=. lia. }
    destruct (decode_discr d bs') as [t|]; simpl; [|done]. case_decide; [|done].
    destruct (vars !! Z.to_nat t) as [[[vm o] tg]|] eqn:Hvm; simpl; [|done]. f_equal.
    apply (Forall_lookup_1 _ _ _ _ IH Hvm); [by apply length_list_slice_eq|].
    intros j Hj. rewrite /list_slice. destruct (decide (j < mty_size vm)%nat).
    + rewrite !lookup_take // !lookup_drop. apply Hag. rewrite /in_ranges Exists_app. right.
      apply in_ranges_foldr. exists (Z.to_nat t), (vm, o, tg). split; [done|].
      apply in_ranges_shift. by exists j.
    + rewrite !lookup_take_ge //; lia.
  - simpl. rewrite -Hlen. case_decide; [|done]. do 2 f_equal. rewrite /union_chunks.
    apply list_fmap_ext. intros k [o n] Hk. apply list_slice_agree. intros j Hj.
    apply Hag. simpl. rewrite /in_ranges Exists_exists. exists (o, n).
    split; [by eapply elem_of_list_lookup_2|]. rewrite /in_range /=. simpl in Hj. lia.
Qed.

(** The used bytes of a well-formed type lie within its size. *)
Lemma mty_used_bound m j : mty_wf m → in_ranges (mty_used m) j → (j < mty_size m)%nat.
Proof.
  revert j. induction m as [it| | |fs sz al IH|vars d sz al IH|fs chs sz al _] using mty_ind';
    intros j Hm Hj.
  1-3: apply in_ranges_singleton in Hj; rewrite /in_range /= in Hj; simpl; lia.
  - apply mty_wf_tuple_inv in Hm as (_ & Hb & Hwf & _).
    rewrite mty_used_tuple in_ranges_foldr in Hj. destruct Hj as (k & [o f] & Hk & Hj).
    apply in_ranges_shift in Hj as (j' & -> & Hj'). simpl.
    have := Forall_lookup_1 _ _ _ _ Hb Hk. simpl.
    have := Forall_lookup_1 _ _ _ _ IH Hk j' (Forall_lookup_1 _ _ _ _ Hwf Hk) Hj'. simpl. lia.
  - apply mty_wf_enum_inv in Hm as ((Hb & Hu & _) & Hwf & _).
    rewrite mty_used_enum /in_ranges Exists_app in Hj. destruct Hj as [Hj|Hj].
    + rewrite Exists_fmap Exists_exists in Hj. destruct Hj as ([offset it] & Hr & Hj).
      have := discr_uniform_pb_reads _ _ _ _ _ Hu Hr. rewrite /in_range /= in Hj. simpl. lia.
    + apply in_ranges_foldr in Hj as (k & [[vm o] tg] & Hk & Hj).
      apply in_ranges_shift in Hj as (j' & -> & Hj'). simpl.
      destruct (Forall_lookup_1 _ _ _ _ Hb Hk) as [Hs _]. simpl in Hs.
      have := Forall_lookup_1 _ _ _ _ IH Hk j' (Forall_lookup_1 _ _ _ _ Hwf Hk) Hj'. simpl. lia.
  - apply mty_wf_union_inv in Hm as ((_ & _ & Hb) & _ & _).
    rewrite /in_ranges Exists_exists in Hj. destruct Hj as ([o n] & Hr & Hj).
    rewrite Forall_forall in Hb. have := Hb _ Hr. rewrite /in_range /= in Hj. simpl. lia.
Qed.

Record union_layout := UnionL {
  ul_offsets : list nat;              (* the offsets of the fields *)
  ul_chunks : list (nat * nat);    (* the chunks: offset and length *)
  ul_size : nat;
  ul_align : nat }.

Global Instance union_layout_eq_dec : EqDecision union_layout.
Proof. solve_decision. Defined.

Definition ul_mty (UL : union_layout) (ms : list mty) : mty :=
  MUnion (zip UL.(ul_offsets) ms) UL.(ul_chunks) UL.(ul_size) UL.(ul_align).
(** The bytes that the decoding of each field reads lie in the chunks. *)
Definition ul_covered (UL : union_layout) (ms : list mty) : Prop :=
  Forall2 (λ o m, ranges_sub (shift_ranges o (mty_used m)) UL.(ul_chunks)) UL.(ul_offsets) ms.
Definition ul_wf (UL : union_layout) (ms : list mty) : Prop :=
  length UL.(ul_offsets) = length ms ∧ mty_wf (ul_mty UL ms) ∧ ul_covered UL ms.

Global Instance ul_wf_dec UL ms : Decision (ul_wf UL ms).
Proof. rewrite /ul_wf /ul_covered. apply _. Defined.

(** The [repr(C)] union layout: every field at offset 0, the alignment of [c_layout], the
    size of the largest field rounded up to it, and a single chunk covering the union. *)
Definition c_union_size (ms : list mty) : nat := align_up (list_max (mty_size <$> ms)) (c_align ms).
Definition c_union_layout (ms : list mty) : union_layout :=
  UnionL (replicate (length ms) 0%nat) [(0%nat, c_union_size ms)] (c_union_size ms) (c_align ms).

Lemma lookup_zip_replicate_0 (ms : list mty) k f :
  zip (replicate (length ms) 0%nat) ms !! k = Some f → f.1 = 0%nat ∧ ms !! k = Some f.2.
Proof.
  rewrite lookup_zip_with_Some. intros (o & m & -> & Ho & Hm).
  apply lookup_replicate in Ho as [-> _]. done.
Qed.

Lemma c_union_layout_wf ms : Forall mty_wf ms → ul_wf (c_union_layout ms) ms.
Proof.
  intros Hwf. have Hpow := c_align_pow2 ms Hwf. have Hpos := is_pow2_pos _ Hpow.
  have Hmax : ∀ k m, ms !! k = Some m → (mty_size m ≤ c_union_size ms)%nat.
  { intros k m Hk. etrans; [|apply align_up_ge]. apply (list_max_lookup _ k).
    by rewrite list_lookup_fmap Hk. }
  split_and!; [by rewrite /= length_replicate| |].
  - rewrite /ul_mty /=. constructor; [split_and!| | split_and!].
    + apply Forall_lookup. intros k f Hk. apply lookup_zip_replicate_0 in Hk as [-> Hk].
      simpl. by eapply Hmax.
    + apply ranges_disjoint_cons. split; [constructor|].
      intros ?????? _ Hi. by rewrite lookup_nil in Hi.
    + repeat constructor; simpl; lia.
    + apply Forall_lookup. intros k f Hk. apply lookup_zip_replicate_0 in Hk as [_ Hk].
      exact (Forall_lookup_1 _ _ _ _ Hwf Hk).
    + done.
    + by apply align_up_divide.
    + apply Forall_lookup. intros k f Hk. apply lookup_zip_replicate_0 in Hk as [-> Hk].
      split; [apply Nat.divide_0_r|]. exact (Forall_lookup_1 _ _ _ _ (c_align_divide ms) Hk).
  - rewrite /ul_covered /=. apply Forall2_lookup. intros k.
    destruct (decide (k < length ms)%nat); last first.
    { rewrite !lookup_ge_None_2 ?length_replicate; [constructor|lia..]. }
    rewrite lookup_replicate_2 //.
    destruct (lookup_lt_is_Some_2 ms k) as [m Hk]; [done|]. rewrite Hk. constructor.
    rewrite /ranges_sub Forall_forall. intros r Hr. rewrite Forall_forall. intros j Hj.
    apply in_ranges_singleton. rewrite /in_range /=.
    have Hr' : in_ranges (shift_ranges 0 (mty_used m)) j.
    { rewrite /in_ranges Exists_exists. exists r. split; [done|]. by apply elem_of_seq in Hj. }
    apply in_ranges_shift in Hr' as (j' & -> & Hj').
    have := mty_used_bound m j' (Forall_lookup_1 _ _ _ _ Hwf Hk) Hj'. have := Hmax k m Hk. lia.
Qed.

Definition union_lay (UL : union_layout) (ms : list mty) : union_layout :=
  if decide (ul_wf UL ms) then UL else c_union_layout ms.
Definition union_mty (UL : union_layout) (ms : list mty) : mty := ul_mty (union_lay UL ms) ms.

Lemma union_lay_wf UL ms : Forall mty_wf ms → ul_wf (union_lay UL ms) ms.
Proof. intros. rewrite /union_lay. case_decide; [done|]. by apply c_union_layout_wf. Qed.

Lemma union_mty_wf UL ms : Forall mty_wf ms → mty_wf (union_mty UL ms).
Proof. intros. by apply union_lay_wf. Qed.

Lemma length_union_lay UL ms : Forall mty_wf ms → length (union_lay UL ms).(ul_offsets) = length ms.
Proof. intros. by apply union_lay_wf. Qed.

Lemma union_lay_wf_eq UL ms : ul_wf UL ms → union_lay UL ms = UL.
Proof. intros. rewrite /union_lay. by case_decide. Qed.

(** With a covering layout, bytes that agree on the chunks give the same decoding of each
    field. *)
Lemma ul_covered_decode UL ms k o m bs bs' :
  ul_covered UL ms → UL.(ul_offsets) !! k = Some o → ms !! k = Some m →
  length bs = length bs' → (∀ j, in_ranges UL.(ul_chunks) j → bs !! j = bs' !! j) →
  decode_value m (list_slice o (mty_size m) bs) = decode_value m (list_slice o (mty_size m) bs').
Proof.
  intros Hcov Ho Hm Hlen Hag. apply decode_used; [by apply length_list_slice_eq|].
  intros j Hj. rewrite /list_slice. destruct (decide (j < mty_size m)%nat).
  - rewrite !lookup_take // !lookup_drop. apply Hag.
    apply (ranges_sub_spec (shift_ranges o (mty_used m))).
    + exact (Forall2_lookup_lr _ _ _ _ _ _ Hcov Ho Hm).
    + apply in_ranges_shift. by exists j.
  - rewrite !lookup_take_ge //; lia.
Qed.

(** The encoding of the chunks of bytes [bs] agrees with [bs] on the chunks. *)
Lemma encode_union_chunks fs chs sz al bs j :
  mty_wf (MUnion fs chs sz al) → length bs = sz → in_ranges chs j →
  encode_value (MUnion fs chs sz al) (VUnion (union_chunks chs bs)) !! j = bs !! j.
Proof.
  intros (( _ & Hdisj & Hin) & _ & _)%mty_wf_union_inv Hlen
    ([o n] & Hr & Hj)%Exists_exists.
  apply elem_of_list_lookup in Hr as [k Hk]. rewrite /in_range /= in Hj.
  have Hb := Forall_lookup_1 _ _ _ _ Hin Hk. simpl in Hb.
  have Hl : length (list_slice o n bs) = n.
  { rewrite /list_slice length_take length_drop. lia. }
  rewrite /= (lookup_fill_fields_in _ _ k o (list_slice o n bs)).
  - rewrite /list_slice lookup_take; [|lia]. rewrite lookup_drop. f_equal. lia.
  - by rewrite /union_chunks lookup_zip_with list_lookup_fmap Hk /= list_lookup_fmap Hk.
  - intros k' o' e' Hk' He'. rewrite lookup_zip_with_Some in He'.
    destruct He' as (o'' & e'' & [= -> ->] & Ho' & He'). rewrite list_lookup_fmap in Ho'.
    rewrite /union_chunks list_lookup_fmap in He'.
    destruct (chs !! k') as [[o3 n3]|] eqn:Hk3; simplify_eq/=.
    have := Forall_lookup_1 _ _ _ _ Hin Hk3. simpl. intros Hb3.
    rewrite Hl /list_slice length_take length_drop.
    edestruct (Hdisj k' k) as [?|?]; [done|exact Hk3|exact Hk| |]; lia.
  - rewrite Hl. lia.
  - rewrite length_replicate. lia.
Qed.

(** ** The uninhabited MiniRust types *)

(** The uninhabited MiniRust type of alignment [a]: no value has it ([lm_mty] of an unsized
    metadata, with the alignment of the elements of a slice). Its size, [a * never_size], is
    not that of any allocation ([never_size_invalid]): no pointer to a value of an unsized
    type is at a valid range of its static size, so every pointer whose validity is recorded
    at the static size of its pointee ([ptr_valid_range l (syn_bsize 𝔄)]) points to a sized
    type ([ptr_valid_range_sized]). [never_size] is sealed, so that it is never computed. *)
Local Definition never_size_def : nat := Z.to_nat (int_modulus usize).
Local Definition never_size_aux : seal (@never_size_def). Proof. by eexists. Qed.
Definition never_size : nat := never_size_aux.(unseal).
Local Definition never_size_unseal : never_size = never_size_def := never_size_aux.(seal_eq).

Lemma never_size_invalid l (a : nat) : (1 ≤ a)%nat → ¬ ptr_valid_range l (a * never_size).
Proof.
  rewrite /ptr_valid_range never_size_unseal /never_size_def.
  have := int_modulus_pos usize. intros ?? [??]. nia.
Qed.

Definition never_mty (a : nat) : mty := MEnum [] DInvalid (a * never_size) a.

Lemma never_mty_wf a : is_pow2 a → mty_wf (never_mty a).
Proof.
  intros Ha. constructor; [|constructor|].
  - split_and!; [constructor|done|constructor].
  - split_and!; [done|by apply Nat.divide_factor_l|constructor|constructor].
Qed.

(** Nothing decodes at [never_mty], so only a cell is represented there. *)
Lemma decode_never a bs : decode_value (never_mty a) bs = None.
Proof. rewrite decode_value_enum /=. by case_decide. Qed.

(** * Layout metadata

The layout facts of a syntactic type ([syn_meta] in [prophecy/syn_type.v],
[design_docs/layout-meta-and-slices.md], §2): they are defined here, before the syntactic
types, since the type of a cell [pcellₛ lm] is indexed by a well-formed layout metadata
([wf_lm], §15).

The metadata of a pointer (§4.1): none (a thin pointer), the length of a slice, or the
vtable pointer [vtable] of a trait object ([design_docs/vtables.md], §4), with the MiniRust type
[m] of its concrete value (a ghost component: it is not part of the MiniRust value of the
pointer, [ptr_value] of [prophecy/syn_type.v]); and its kind (the kind of the pointers to a
type, [syn_kind], and that of a raw pointer [rptrₛ k]). *)
Inductive ptr_meta := PMThin | PMLen (n : nat) | PMVtable (vtable : thin_ptr) (m : mty).

Global Instance ptr_meta_eq_dec : EqDecision ptr_meta.
Proof. solve_decision. Defined.
Global Instance ptr_meta_inhabited : Inhabited ptr_meta := populate PMThin.
Definition pm_kind (pm : ptr_meta) : meta_kind :=
  match pm with PMThin => MKThin | PMLen _ => MKLen | PMVtable _ _ => MKVtable end.

(** The cell region of a type: the byte ranges [(offset, length)] of its cells. *)
Definition cell_region := list (nat * nat).

(** A sized type has a [sized_meta]: its MiniRust type [sm_mty] (which gives its size and
its alignment), its cell region [sm_cells] and its possible bytes [sm_pbytes] (those of its
MiniRust type, except that a cell has any bytes). [LMSlice em] is the metadata of a slice of
elements of metadata [em] (§3); [LMTail H hms tm] is that of a struct with an unsized tail
(§11): its effective head layout, the MiniRust types of its head fields and the metadata of
its tail; [LMInvalid k] is that of a type that is not a valid pointee: a slice
of unsized elements ([k = MKLen]); [k] is the kind of the pointers
to it, so that the metadata determines the kind of every type ([lm_kind], [syn_kind_meta]).
[LMDyn u] is the metadata of a trait object ([design_docs/vtables.md], §5): its MiniRust type
is that of its concrete value, given by the metadata of its pointers ([lm_vmty]); if [u] is
set, it is uninitialized memory of the layout of a trait object ([uninit_meta]), whose
MiniRust type is the padding of that of the concrete value ([pad_mty]). *)
Record sized_meta := SM { sm_mty : mty; sm_cells : cell_region; sm_pbytes : pbytes }.

Inductive layout_meta :=
| LMSized (sm : sized_meta)
| LMSlice (em : sized_meta)
| LMTail (H : struct_layout) (hms : list mty) (tm : layout_meta)
| LMInvalid (k : meta_kind)
| LMDyn (u : bool).

Fixpoint pbytes_beq (p q : pbytes) : bool :=
  match p, q with
  | PBAny n, PBAny n' => bool_decide (n = n')
  | PBInt it lo hi, PBInt it' lo' hi' =>
      bool_decide (it = it') && bool_decide (lo = lo') && bool_decide (hi = hi')
  | PBBool, PBBool | PBPtr, PBPtr => true
  | PBTuple fs sz, PBTuple fs' sz' =>
      bool_decide (sz = sz') &&
      (fix go fs fs' := match fs, fs' with
        | [], [] => true
        | (o, f) :: fs, (o', f') :: fs' => bool_decide (o = o') && pbytes_beq f f' && go fs fs'
        | _, _ => false end) fs fs'
  | PBEnum d vs sz, PBEnum d' vs' sz' =>
      bool_decide (d = d') && bool_decide (sz = sz') &&
      (fix go vs vs' := match vs, vs' with
        | [], [] => true
        | (o, v) :: vs, (o', v') :: vs' => bool_decide (o = o') && pbytes_beq v v' && go vs vs'
        | _, _ => false end) vs vs'
  | _, _ => false
  end.

Lemma pbytes_beq_correct p q : pbytes_beq p q ↔ p = q.
Proof.
  revert q. induction p as [| | | |fs sz IH|d vs sz IH] using pbytes_ind';
    intros [| | | |fs' sz'|d' vs' sz']; simpl;
    rewrite ?andb_True ?bool_decide_spec; try naive_solver.
  - cut ((fix go (fs fs' : list (nat * pbytes)) := match fs, fs' with
        | [], [] => true
        | (o, f) :: fs, (o', f') :: fs' => bool_decide (o = o') && pbytes_beq f f' && go fs fs'
        | _, _ => false end) fs fs' ↔ fs = fs'); [naive_solver|].
    revert fs'. induction IH as [|[o f] fs Hf _ IH]; intros [|[o' f'] fs']; simpl;
      rewrite ?andb_True ?bool_decide_spec; try naive_solver.
  - cut ((fix go (vs vs' : list (nat * pbytes)) := match vs, vs' with
        | [], [] => true
        | (o, v) :: vs, (o', v') :: vs' => bool_decide (o = o') && pbytes_beq v v' && go vs vs'
        | _, _ => false end) vs vs' ↔ vs = vs'); [naive_solver|].
    revert vs'. induction IH as [|[o v] vs Hv _ IH]; intros [|[o' v'] vs']; simpl;
      rewrite ?andb_True ?bool_decide_spec; try naive_solver.
Qed.

Global Instance pbytes_eq_dec : EqDecision pbytes.
Proof.
  refine (λ p q, cast_if (decide (pbytes_beq p q))); by rewrite -pbytes_beq_correct.
Defined.
Global Instance sized_meta_eq_dec : EqDecision sized_meta.
Proof. solve_decision. Defined.
Global Instance layout_meta_eq_dec : EqDecision layout_meta.
Proof. solve_decision. Defined.

(** The static alignment of a metadata. It does not depend on the value, also for an unsized
    type, except for a trait object, whose static alignment is 1 and whose values have the
    alignment of their concrete MiniRust type ([lm_vmty_align]). *)
Fixpoint lm_align (lm : layout_meta) : nat :=
  match lm with
  | LMSized sm => mty_align sm.(sm_mty) | LMSlice em => mty_align em.(sm_mty)
  | LMTail H _ tm => hl_full_align H (lm_align tm)
  | LMInvalid _ | LMDyn _ => 1
  end.

Definition lm_mty (lm : layout_meta) : mty :=
  match lm with
  | LMSized sm => sm.(sm_mty) | LMSlice em => never_mty (mty_align em.(sm_mty))
  | LMTail H _ tm => never_mty (hl_full_align H (lm_align tm))
  | LMInvalid _ | LMDyn _ => never_mty 1
  end.

Lemma lm_align_mty lm : lm_align lm = mty_align (lm_mty lm).
Proof. by destruct lm. Qed.
Definition lm_cells (lm : layout_meta) : cell_region :=
  match lm with LMSized sm => sm.(sm_cells) | _ => [] end.
Definition lm_pbytes (lm : layout_meta) : pbytes :=
  match lm with LMSized sm => sm.(sm_pbytes) | _ => PBAny (mty_size (lm_mty lm)) end.
(** The metadata of a sized type. *)
Definition lm_sized (lm : layout_meta) : bool := if lm is LMSized _ then true else false.

(** The kind of the pointers to a type of metadata [lm]: thin for a sized type, fat for a
    slice, that of the tail for a struct with an unsized tail. *)
Fixpoint lm_kind (lm : layout_meta) : meta_kind :=
  match lm with
  | LMSized _ => MKThin | LMSlice _ => MKLen | LMTail _ _ tm => lm_kind tm | LMInvalid k => k
  | LMDyn _ => MKVtable
  end.

(** ** Value-dependent MiniRust types

The bytes of a value of an unsized type are determined by its value: a slice of [n]
elements is laid out as the array [[T; n]] (§4.2); a struct with an unsized tail as the
struct with the value-dependent MiniRust type of its tail, at the tail offset (MiniRust's
[compute_size_and_align] of [LayoutStrategy::Tuple]); a trait object as its concrete
MiniRust type, recorded in the metadata of its pointers ([vtable_mty]: a well-formed one), and
uninitialized memory of the layout of a trait object as its padding. *)
Definition pad_mty (m : mty) : mty := MTuple [] (mty_size m) (mty_align m).
Definition vtable_mty (m : mty) : mty := if mty_wfb m then m else never_mty 1.

Fixpoint lm_vmty (lm : layout_meta) (pm : ptr_meta) : mty :=
  match lm with
  | LMSized sm => sm.(sm_mty)
  | LMSlice em => if pm is PMLen n then array_mty em.(sm_mty) n else lm_mty lm
  | LMTail H hms tm =>
      sl_mty (tail_sized_layout H (lm_vmty tm pm)) (hms ++ [lm_vmty tm pm])
  | LMInvalid _ => lm_mty lm
  | LMDyn u => if pm is PMVtable _ m then (if u then pad_mty (vtable_mty m) else vtable_mty m) else lm_mty lm
  end.

(** A metadata whose values are trait objects or structs with a trait-object tail. *)
Fixpoint lm_hasdyn (lm : layout_meta) : bool :=
  match lm with LMDyn _ => true | LMTail _ _ tm => lm_hasdyn tm | _ => false end.

(** The alignment of the value-dependent MiniRust type is the static one, except for a
    trait object (or a struct with a trait-object tail). *)
Lemma lm_vmty_align lm pm : lm_hasdyn lm = false → mty_align (lm_vmty lm pm) = lm_align lm.
Proof.
  induction lm as [| | H hms tm IH| |]; simpl; intros Hk;
    [done|by destruct pm|by rewrite IH|done|done].
Qed.

(** The static alignment divides the alignment of the value-dependent MiniRust type (for a
    trait object, the static alignment is 1). *)
Lemma lm_align_divide_vmty lm pm : Nat.divide (lm_align lm) (mty_align (lm_vmty lm pm)).
Proof.
  induction lm as [| | H hms tm IH| |]; simpl.
  - done.
  - destruct pm; [done|by rewrite mty_align_array|done].
  - rewrite /hl_full_align. apply Nat.lcm_divide_iff. split;
      [apply Nat.divide_lcm_l|]. etrans; [exact IH|apply Nat.divide_lcm_r].
  - apply Nat.divide_1_l.
  - apply Nat.divide_1_l.
Qed.

(** ** The metadata of a cell

A cell ([PCell<T>], MiniRust's [UnsafeCell<T>], [#[repr(transparent)]]) has the layout of its
contents, but every byte of it is a cell: [cell_meta lm] keeps the MiniRust types with their
pointer types erased ([mty_erase]: a load of a cell checks no pointer, unlike MiniRust's
transparent [UnsafeCell], see [design_docs/minirust-ops.md]) and makes the cell region the
whole value and the possible bytes any bytes. So two cells whose contents have the same
MiniRust layout have the same metadata. The metadata of a trait object is its
own cell metadata: its MiniRust type is that of the concrete value, its static cell region is
empty and its possible bytes are any bytes; the cells of a trait object are in its fancy
value. *)
Definition cell_sm (m : mty) : sized_meta :=
  SM (mty_erase m) [(0%nat, mty_size m)] (PBAny (mty_size m)).

Fixpoint cell_meta (lm : layout_meta) : layout_meta :=
  match lm with
  | LMSized sm => LMSized (cell_sm sm.(sm_mty))
  | LMSlice em => LMSlice (cell_sm em.(sm_mty))
  | LMTail H hms tm => LMTail H (mty_erase <$> hms) (cell_meta tm)
  | LMInvalid k => LMInvalid k
  | LMDyn u => LMDyn u
  end.

Lemma mty_erase_idem m : mty_erase (mty_erase m) = mty_erase m.
Proof.
  induction m as [| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; try done.
  - rewrite !mty_erase_tuple /fields_erase -list_fmap_compose. f_equal.
    apply list_fmap_ext=> k [o f] Hk /=. by rewrite (Forall_lookup_1 _ _ _ _ IH Hk).
  - rewrite !mty_erase_enum /vars_erase -list_fmap_compose. f_equal.
    apply list_fmap_ext=> k [[vm o] tg] Hk /=. by rewrite (Forall_lookup_1 _ _ _ _ IH Hk).
  - rewrite !mty_erase_union /fields_erase -list_fmap_compose. f_equal.
    apply list_fmap_ext=> k [o f] Hk /=. by rewrite (Forall_lookup_1 _ _ _ _ IH Hk).
Qed.

Lemma zip_fmap_erase (offsets : list nat) (ms : list mty) :
  zip offsets (mty_erase <$> ms) = fields_erase (zip offsets ms).
Proof.
  revert ms. induction offsets as [|o offsets IH]; intros [|m ms]; [done..|].
  by rewrite /fields_erase /= IH.
Qed.

Lemma mty_erase_sl L ms : mty_erase (sl_mty L ms) = sl_mty L (mty_erase <$> ms).
Proof. by rewrite /sl_mty mty_erase_tuple zip_fmap_erase. Qed.
Lemma mty_erase_array m n : mty_erase (array_mty m n) = array_mty (mty_erase m) n.
Proof. by rewrite /array_mty mty_erase_sl fmap_replicate mty_size_erase mty_align_erase. Qed.
Lemma mty_erase_never a : mty_erase (never_mty a) = never_mty a.
Proof. done. Qed.
Lemma tail_sized_layout_erase H m : tail_sized_layout H (mty_erase m) = tail_sized_layout H m.
Proof. by rewrite /tail_sized_layout mty_size_erase mty_align_erase. Qed.

Lemma lm_align_cell_meta lm : lm_align (cell_meta lm) = lm_align lm.
Proof.
  induction lm as [| | H hms tm IH| |]; simpl; [apply mty_align_erase..|by rewrite IH|done|done].
Qed.
(** A cell has the erased MiniRust type of its contents (except for a trait object, whose
    MiniRust type is that of its concrete value, given by its metadata). *)
Lemma lm_vmty_cell_meta lm pm :
  lm_hasdyn lm = false → lm_vmty (cell_meta lm) pm = mty_erase (lm_vmty lm pm).
Proof.
  induction lm as [| | H hms tm IH| |]; intros Hd; cbn [lm_vmty cell_meta lm_hasdyn] in *.
  - done.
  - destruct pm; [|by rewrite mty_erase_array|]; by rewrite /lm_mty /= mty_align_erase.
  - by rewrite IH // mty_erase_sl fmap_app tail_sized_layout_erase.
  - done.
  - done.
Qed.
Lemma lm_mty_cell_meta lm : lm_mty (cell_meta lm) = mty_erase (lm_mty lm).
Proof. destruct lm; simpl; rewrite ?lm_align_cell_meta ?mty_align_erase; done. Qed.
Lemma lm_sized_cell_meta lm : lm_sized (cell_meta lm) = lm_sized lm.
Proof. by destruct lm. Qed.
Lemma lm_pbytes_size_cell lm : pb_size (lm_pbytes (cell_meta lm)) = mty_size (lm_mty (cell_meta lm)).
Proof. destruct lm; simpl; rewrite ?mty_size_erase; done. Qed.
Lemma lm_kind_cell_meta lm : lm_kind (cell_meta lm) = lm_kind lm.
Proof. induction lm as [| | H hms tm IH| |]; simpl; [done|done|by rewrite IH|done|done]. Qed.
Lemma lm_hasdyn_cell_meta lm : lm_hasdyn (cell_meta lm) = lm_hasdyn lm.
Proof. by induction lm. Qed.

(** ** Well-formed metadata

[lm_wf lm]: the MiniRust types of [lm] are well formed, the head layout of a struct with an
unsized tail is well formed for its head fields, and its tail is unsized (as built by
[syn_meta]). Then the MiniRust types [lm_mty lm] and [lm_vmty lm pm] are well formed
([lm_wf_mty], [lm_wf_vmty]). [lm_wfb lm] decides that [lm] is well formed and a cell
metadata ([cell_meta lm = lm]). *)
Fixpoint lm_wf (lm : layout_meta) : Prop :=
  match lm with
  | LMSized sm | LMSlice sm => mty_wf sm.(sm_mty)
  | LMTail H hms tm => sl_hwf H hms ∧ lm_sized tm = false ∧ lm_wf tm
  | LMInvalid _ | LMDyn _ => True
  end.

Fixpoint lm_wfb (lm : layout_meta) : bool :=
  match lm with
  | LMSized sm | LMSlice sm => mty_wfb sm.(sm_mty) && bool_decide (sm = cell_sm sm.(sm_mty))
  | LMTail H hms tm =>
      bool_decide (sl_hwf H hms) && bool_decide (mty_erase <$> hms = hms) &&
      negb (lm_sized tm) && lm_wfb tm
  | LMInvalid _ | LMDyn _ => true
  end.

Lemma lm_wfb_correct lm : lm_wfb lm ↔ lm_wf lm ∧ cell_meta lm = lm.
Proof.
  induction lm as [sm|sm|H hms tm IH|k|]; simpl.
  - rewrite andb_True bool_decide_spec mty_wfb_correct.
    split; intros [? Heq]; split; try done; [by rewrite -Heq|by injection Heq].
  - rewrite andb_True bool_decide_spec mty_wfb_correct.
    split; intros [? Heq]; split; try done; [by rewrite -Heq|by injection Heq].
  - rewrite !andb_True !bool_decide_spec IH. destruct (lm_sized tm); simpl.
    + split; [by intros [[_ []] _]|by intros [(_ & [=] & _) _]].
    + split.
      * intros [[[? Hh] _] [? ->]]. by rewrite Hh.
      * intros [(? & _ & ?) Heq]. injection Heq as Hh ->. done.
  - naive_solver.
  - naive_solver.
Qed.

Lemma sl_hwf_erase H ms : sl_hwf H ms → sl_hwf H (mty_erase <$> ms).
Proof.
  intros (Hl & Hw & Hin). split_and!.
  - by rewrite length_fmap.
  - rewrite zip_fmap_erase -mty_erase_tuple. by apply mty_wf_erase.
  - rewrite zip_fmap_erase /fields_erase. apply Forall_fmap. eapply Forall_impl; [exact Hin|].
    intros f. by rewrite /= mty_size_erase.
Qed.

Lemma lm_wf_cell_meta lm : lm_wf lm → lm_wfb (cell_meta lm).
Proof.
  intros Hw. apply lm_wfb_correct. split.
  - induction lm as [| | H hms tm IH| |]; simpl in *; try done; [by apply mty_wf_erase..|].
    destruct Hw as (? & ? & ?). rewrite lm_sized_cell_meta.
    split_and!; [by apply sl_hwf_erase|done|naive_solver].
  - induction lm as [| | H hms tm IH| |]; simpl in *; try done.
    + by rewrite /cell_sm /= mty_erase_idem mty_size_erase.
    + by rewrite /cell_sm /= mty_erase_idem mty_size_erase.
    + destruct Hw as (_ & _ & ?). rewrite IH // -list_fmap_compose.
      f_equal. apply list_fmap_ext=> ???. apply mty_erase_idem.
Qed.

Lemma lm_wf_align lm : lm_wf lm → is_pow2 (lm_align lm).
Proof.
  induction lm as [| | H hms tm IH| |]; simpl;
    [apply mty_align_pow2..| |intros; apply is_pow2_1|intros; apply is_pow2_1].
  intros (Hh & _ & Ht). eapply hl_full_align_pow2; [done|by apply IH].
Qed.

Lemma lm_wf_mty lm : lm_wf lm → mty_wf (lm_mty lm).
Proof.
  intros Hw. destruct lm as [sm|em|H hms tm|k|]; simpl;
    [done| | |apply never_mty_wf, is_pow2_1|apply never_mty_wf, is_pow2_1];
    apply never_mty_wf; [by apply mty_align_pow2|].
  by apply (lm_wf_align (LMTail H hms tm)).
Qed.

Lemma vtable_mty_wf m : mty_wf (vtable_mty m).
Proof.
  rewrite /vtable_mty. destruct (mty_wfb m) eqn:Hm; [by apply mty_wfb_correct; rewrite Hm|].
  apply never_mty_wf, is_pow2_1.
Qed.

Lemma pad_mty_wf m : mty_wf m → mty_wf (pad_mty m).
Proof. intros. apply mty_wf_tuple_nil; [by apply mty_align_pow2|by apply mty_align_divide]. Qed.

Lemma lm_wf_vmty lm pm : lm_wf lm → mty_wf (lm_vmty lm pm).
Proof.
  induction lm as [sm|em|H hms tm IH|k|u]; simpl; intros Hw.
  - done.
  - destruct pm; [by apply never_mty_wf, mty_align_pow2|by apply array_mty_wf|
      by apply never_mty_wf, mty_align_pow2].
  - destruct Hw as (Hh & _ & Ht). by apply tail_sized_mty_wf, IH.
  - apply never_mty_wf, is_pow2_1.
  - destruct pm; [apply never_mty_wf, is_pow2_1..|]. destruct u; [apply pad_mty_wf|]; apply vtable_mty_wf.
Qed.

(** A well-formed cell metadata, packed as [wf_mty] (the index of the type of a cell,
    [pcellₛ] in [prophecy/syn_type.v]): the proofs are kept canonical ([wfb_canon]), so
    for a concrete [lm] every [wf_lm] built on it is convertible to [lm ↾ eq_refl]. *)
Definition wf_lm : Type := { lm : layout_meta | lm_wfb lm = true }.

Definition mk_wf_lm (lm : layout_meta) (H : lm_wfb lm = true) : wf_lm := lm ↾ wfb_canon H.

Global Instance wf_lm_eq_dec : EqDecision wf_lm.
Proof. apply _. Defined.

Lemma wf_lm_wf (lm : wf_lm) : lm_wf (`lm).
Proof. apply lm_wfb_correct, Is_true_true_2, (proj2_sig lm). Qed.

Lemma wf_lm_cell (lm : wf_lm) : cell_meta (`lm) = `lm.
Proof. apply lm_wfb_correct, Is_true_true_2, (proj2_sig lm). Qed.

Lemma wf_lm_eq (lm lm' : wf_lm) : `lm = `lm' → lm = lm'.
Proof. apply sig_eq_pi, _. Qed.

(** ** The metadata of uninitialized memory

[uninit_meta lm] is the metadata of uninitialized memory of the layout of [lm]
([MaybeUninit], the type [uninit lm] of [typing/uninit.v]): the same kind, alignment, layout
strategy and value-dependent sizes; no cells, any bytes, and padding-only MiniRust types
([pad_mty]: a tuple without fields), so that any bytes of the right length decode at its
value-dependent MiniRust types. *)
Definition pad_sm (m : mty) : sized_meta := SM (pad_mty m) [] (PBAny (mty_size m)).

Fixpoint uninit_meta (lm : layout_meta) : layout_meta :=
  match lm with
  | LMSized sm => LMSized (pad_sm sm.(sm_mty))
  | LMSlice em => LMSlice (pad_sm em.(sm_mty))
  | LMTail H hms tm => LMTail H (pad_mty <$> hms) (uninit_meta tm)
  | LMInvalid k => LMInvalid k
  | LMDyn _ => LMDyn true
  end.

Lemma pad_mty_idem m : pad_mty (pad_mty m) = pad_mty m.
Proof. done. Qed.

Lemma lm_kind_uninit_meta lm : lm_kind (uninit_meta lm) = lm_kind lm.
Proof. induction lm as [| | H hms tm IH| |]; simpl; [done|done|by rewrite IH|done|done]. Qed.
Lemma lm_align_uninit_meta lm : lm_align (uninit_meta lm) = lm_align lm.
Proof. induction lm as [| | H hms tm IH| |]; simpl; [done|done|by rewrite IH|done|done]. Qed.
Lemma lm_sized_uninit_meta lm : lm_sized (uninit_meta lm) = lm_sized lm.
Proof. by destruct lm. Qed.
Lemma lm_mty_size_uninit_meta lm : mty_size (lm_mty (uninit_meta lm)) = mty_size (lm_mty lm).
Proof. destruct lm; simpl; rewrite ?lm_align_uninit_meta; done. Qed.
Lemma lm_mty_align_uninit_meta lm : mty_align (lm_mty (uninit_meta lm)) = mty_align (lm_mty lm).
Proof. by rewrite -!lm_align_mty lm_align_uninit_meta. Qed.

Lemma lm_hasdyn_uninit_meta lm : lm_hasdyn (uninit_meta lm) = lm_hasdyn lm.
Proof. by induction lm. Qed.

(** The value-dependent alignments and sizes are those of [lm]. *)
Lemma lm_vmty_align_uninit_meta lm pm :
  mty_align (lm_vmty (uninit_meta lm) pm) = mty_align (lm_vmty lm pm).
Proof.
  induction lm as [| |H hms tm IH| |u]; simpl; [done|by destruct pm| |done|by destruct pm, u].
  by rewrite /sl_mty /tail_sized_layout /= IH.
Qed.

Lemma lm_vmty_size_uninit_meta lm pm :
  mty_size (lm_vmty (uninit_meta lm) pm) = mty_size (lm_vmty lm pm).
Proof.
  induction lm as [| |H hms tm IH| |u]; simpl; [done|by destruct pm|..|done|by destruct pm, u].
  by rewrite /tail_sized_layout /= IH lm_vmty_align_uninit_meta.
Qed.

Lemma lm_pbytes_size_uninit lm :
  pb_size (lm_pbytes (uninit_meta lm)) = mty_size (lm_mty (uninit_meta lm)).
Proof. by destruct lm. Qed.

Lemma uninit_meta_idem lm : uninit_meta (uninit_meta lm) = uninit_meta lm.
Proof.
  induction lm as [| |H hms tm IH| |]; simpl; [done|done| |done|done].
  rewrite IH -list_fmap_compose. done.
Qed.

Lemma lookup_zip_pad (os : list nat) ms i o m :
  zip os (pad_mty <$> ms) !! i = Some (o, m) ↔ ∃ m0, zip os ms !! i = Some (o, m0) ∧ m = pad_mty m0.
Proof.
  rewrite !lookup_zip_with list_lookup_fmap.
  destruct (os !! i), (ms !! i); simpl; naive_solver.
Qed.

Lemma sl_hwf_pad H ms : sl_hwf H ms → sl_hwf H (pad_mty <$> ms).
Proof.
  intros (Hl & Hw & Hb). rewrite /sl_hwf length_fmap. split; [done|]. split.
  - inversion Hw as [| | |fs sz al Hd Hfb Hfw Ha| |]; subst. constructor.
    + intros i j o1 m1 o2 m2 Hij (m1' & Hi & ->)%lookup_zip_pad (m2' & Hj & ->)%lookup_zip_pad.
      exact (Hd i j o1 m1' o2 m2' Hij Hi Hj).
    + apply Forall_lookup. intros i [o m] (m0 & Hi & ->)%lookup_zip_pad.
      rewrite Forall_lookup in Hfb. exact (Hfb i (o, m0) Hi).
    + apply Forall_lookup. intros i [o m] (m0 & Hi & ->)%lookup_zip_pad.
      rewrite Forall_lookup in Hfw. apply pad_mty_wf, (Hfw i (o, m0) Hi).
    + destruct Ha as (Hp & Hdv & Hfa). split_and!; [done|done|].
      apply Forall_lookup. intros i [o m] (m0 & Hi & ->)%lookup_zip_pad.
      rewrite /fields_aligned Forall_lookup in Hfa. exact (Hfa i (o, m0) Hi).
  - apply Forall_lookup. intros i [o m] (m0 & Hi & ->)%lookup_zip_pad.
    rewrite Forall_lookup in Hb. exact (Hb i (o, m0) Hi).
Qed.

Lemma lm_wf_uninit_meta lm : lm_wf lm → lm_wf (uninit_meta lm).
Proof.
  induction lm as [sm|sm|H hms tm IH|k|]; simpl; [apply pad_mty_wf|apply pad_mty_wf| |done|done].
  intros (Hh & Hs & Ht).
  split_and!; [by apply sl_hwf_pad|by rewrite lm_sized_uninit_meta|by apply IH].
Qed.

(** [lm_wfb_nc lm] decides [lm_wf lm] (without the cell condition of [lm_wfb]). *)
Fixpoint lm_wfb_nc (lm : layout_meta) : bool :=
  match lm with
  | LMSized sm | LMSlice sm => mty_wfb sm.(sm_mty)
  | LMTail H hms tm => bool_decide (sl_hwf H hms) && negb (lm_sized tm) && lm_wfb_nc tm
  | LMInvalid _ | LMDyn _ => true
  end.

Lemma lm_wfb_nc_correct lm : lm_wfb_nc lm ↔ lm_wf lm.
Proof.
  induction lm as [sm|sm|H hms tm IH|k|]; simpl; [apply mty_wfb_correct..| |done|done].
  rewrite !andb_True bool_decide_spec IH. destruct (lm_sized tm); naive_solver.
Qed.

(** A well-formed metadata of uninitialized memory ([uninit_meta lm = lm]), packed as
    [wf_lm] (the index of the type [uninit_lmₛ] of uninitialized memory,
    [prophecy/syn_type.v]); the proofs are kept canonical ([wfb_canon]). *)
Definition ulm_wfb (lm : layout_meta) : bool := lm_wfb_nc lm && bool_decide (uninit_meta lm = lm).
Definition wf_ulm : Type := { lm : layout_meta | ulm_wfb lm = true }.

Definition mk_wf_ulm (lm : layout_meta) (H : ulm_wfb lm = true) : wf_ulm := lm ↾ wfb_canon H.

Global Instance wf_ulm_eq_dec : EqDecision wf_ulm.
Proof. apply _. Defined.

Lemma ulm_wfb_correct lm : ulm_wfb lm ↔ lm_wf lm ∧ uninit_meta lm = lm.
Proof. by rewrite /ulm_wfb andb_True lm_wfb_nc_correct bool_decide_spec. Qed.

Lemma wf_ulm_wf (lm : wf_ulm) : lm_wf (`lm).
Proof. apply ulm_wfb_correct, Is_true_true_2, (proj2_sig lm). Qed.

Lemma wf_ulm_uninit (lm : wf_ulm) : uninit_meta (`lm) = `lm.
Proof. apply ulm_wfb_correct, Is_true_true_2, (proj2_sig lm). Qed.

Lemma wf_ulm_eq (lm lm' : wf_ulm) : `lm = `lm' → lm = lm'.
Proof. apply sig_eq_pi, _. Qed.

Lemma ulm_wfb_uninit_meta lm : lm_wf lm → ulm_wfb (uninit_meta lm) = true.
Proof.
  intros Hw. apply Is_true_true_1, ulm_wfb_correct. split; [by apply lm_wf_uninit_meta|].
  apply uninit_meta_idem.
Qed.

(** The alignment of [n] uninitialized bytes aligned to [a]: [a] if it is a power of two that
    divides [n], else 1. *)
Definition uninit_align (n a : nat) : nat :=
  if is_pow2b a && Nat.eqb (n `mod` a) 0 then a else 1%nat.

Lemma uninit_align_wf n a : is_pow2 (uninit_align n a) ∧ Nat.divide (uninit_align n a) n.
Proof.
  rewrite /uninit_align. destruct (is_pow2b a) eqn:Ha; simpl;
    [|split; [apply is_pow2_1|apply Nat.divide_1_l]].
  destruct (Nat.eqb_spec (n `mod` a) 0%nat) as [Hm|]; [|split; [apply is_pow2_1|apply Nat.divide_1_l]].
  apply is_pow2b_spec in Ha. split; [done|]. apply Nat.Lcm0.mod_divide. done.
Qed.

Lemma uninit_align_divide n a : is_pow2 a → Nat.divide a n → uninit_align n a = a.
Proof.
  intros Ha Hd. have ? := is_pow2_pos _ Ha. rewrite /uninit_align.
  have -> : is_pow2b a = true by apply is_pow2b_spec.
  have -> : (n `mod` a =? 0)%nat = true; [|done].
  apply Nat.eqb_eq. apply Nat.Lcm0.mod_divide. done.
Qed.

Lemma ulm_sz_wfb n a :
  ulm_wfb (LMSized (SM (MTuple [] n (uninit_align n a)) [] (PBAny n))) = true.
Proof.
  apply Is_true_true_1, ulm_wfb_correct. split; [|done]. simpl.
  apply mty_wf_tuple_nil; apply uninit_align_wf.
Qed.

(** The metadata of [n] uninitialized bytes aligned to [a] ([uninit_align]). *)
Definition ulm_sz (n a : nat) : wf_ulm :=
  mk_wf_ulm (LMSized (SM (MTuple [] n (uninit_align n a)) [] (PBAny n))) (ulm_sz_wfb n a).

(** The value that every byte list of the right length decodes to at the value-dependent
    MiniRust type of [uninit_meta lm] at [pm]: a tuple of empty tuples (one per element of a
    slice, one per head field of a struct with an unsized tail, and the value of the tail). *)
Fixpoint ulm_val (lm : layout_meta) (pm : ptr_meta) : Value :=
  match lm with
  | LMSized _ => VTuple []
  | LMSlice _ | LMInvalid _ => if pm is PMLen n then VTuple (replicate n (VTuple [])) else VTuple []
  | LMTail _ hms tm => VTuple (replicate (length hms) (VTuple []) ++ [ulm_val tm pm])
  | LMDyn _ => VTuple []
  end.

(** It determines the length of a fat pointer. *)
Lemma ulm_val_len_inj lm n n' :
  lm_kind lm = MKLen → ulm_val lm (PMLen n) = ulm_val lm (PMLen n') → n = n'.
Proof.
  induction lm as [| |H hms tm IH| |]; simpl; [done| | | |done];
    [intros _ [= Heq]; by rewrite -(length_replicate n (VTuple [])) Heq length_replicate| |].
  - intros Hk [= Heq]. apply app_inj_tail in Heq as [_ Heq]. by apply IH.
  - intros _ [= Heq]. by rewrite -(length_replicate n (VTuple [])) Heq length_replicate.
Qed.
