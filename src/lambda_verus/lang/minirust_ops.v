(** * MiniRust's operators: syntax and semantics

This file defines, following MiniRust ([spec/lang/syntax.md], [spec/lang/step/operators.md],
[spec/lang/types.md]), the pure parts of the semantics of MiniRust's unary and binary
operators on the values of [minirust.v]:

- [int_wrap]: [IntType::bring_in_bounds] (two's complement wrapping into the range of an
  integer type);
- [int_bin_op] and [int_bin_op_eval]: [BinOp::Int(IntBinOp)] ([eval_int_bin_op]; [None] is
  UB), [int_overflow_op] and [int_overflow_result]: [BinOp::IntWithOverflow];
- [ord_op], [val_cmp] and [ord_result]: the comparisons of [BinOp::Rel(RelOp)]
  ([Lt], [Le], [Gt], [Ge], [Cmp], [Eq], [Ne]) of integers, Booleans, and thin and wide
  pointers (by address, [compare_ptr]);
- [signed_deref]: [signed_dereferenceable], for [PtrOffset { inbounds: true }] and
  [PtrOffsetFrom { inbounds: true }];
- [un_op] and [un_op_eval]: [UnOp] ([IntUnOp], [CastOp::IntToInt], [CastOp::Transmute],
  [GetThinPointer], [GetMetadata], [ComputeSize], [ComputeAlign]) and the
  [PointerExposeProvenance] intrinsic.

The expression language ([lang.v]) integrates them: [BinOp (IntOp op it)],
[BinOp (IntOvfOp op it)], [BinOp CmpOp] and the other comparisons, [BinOp OffsetInbOp],
[BinOp (OffsetFromOp inb nonneg)] ([bin_op_eval]), and [UnOp op e] ([UnOpS]). MiniRust's [Assume]
is the derived form [assume e]; [Abort] is the expression [Abort] ([AbortS]). The coverage of
MiniRust, the deviations and what is blocked are in [design_docs/minirust-ops.md].

MiniRust's binary operators are typed: the type of the left operand decides the wrapping of
an integer result. Here the values are untyped, so the integer operators carry their
[IntType] ([IntOp op it], as [eval_bin_op] reads it from [l_ty]). *)

From stdpp Require Import ssreflect.
From lrust.lang Require Export minirust.
Set Default Proof Using "Type".

Local Open Scope Z_scope.

(** ** Integers *)

(** The number of bits of an integer type. *)
Definition int_bits (it : IntType) : Z := 8 * Z.of_nat (int_size it).

(** MiniRust's [IntType::bring_in_bounds]: the integer of [it] that is equal to [z] modulo
    [2 ^ int_bits it] (the decoding of the encoding of [z], [decode_encode_int_wrap]). *)
Definition int_wrap (it : IntType) (z : Z) : Z :=
  let u := z `mod` int_modulus it in
  if int_signed it && bool_decide (int_modulus it / 2 ≤ u) then u - int_modulus it else u.

Lemma int_modulus_even it : (0 < int_size it)%nat → int_modulus it = 2 * (int_modulus it / 2).
Proof.
  intros Hs. rewrite /int_modulus. destruct (int_size it) as [|n]; [lia|].
  rewrite Nat2Z.inj_succ Z.pow_succ_r; [|lia].
  have -> : 256 * 256 ^ Z.of_nat n = (256 ^ Z.of_nat n * 128) * 2 by lia.
  rewrite Z.div_mul; lia.
Qed.

Lemma int_wrap_in_range it z : (0 < int_size it)%nat → int_in_range it (int_wrap it z).
Proof.
  intros Hs. have HM := int_modulus_pos it. have He := int_modulus_even it Hs.
  have Hu := Z.mod_pos_bound z (int_modulus it) HM.
  rewrite /int_wrap /int_in_range. destruct (int_signed it); simpl; [|lia].
  case_bool_decide; lia.
Qed.

Lemma int_wrap_id it z : int_in_range it z → int_wrap it z = z.
Proof.
  intros Hz. have HM := int_modulus_pos it.
  have Hdiv := Z.div_mod (int_modulus it) 2.
  have Hmod2 := Z.mod_pos_bound (int_modulus it) 2.
  rewrite /int_wrap. rewrite /int_in_range in Hz. destruct (int_signed it); simpl.
  - destruct (decide (0 ≤ z)).
    + rewrite Z.mod_small; [|lia]. rewrite bool_decide_false //; lia.
    + rewrite -(Z_mod_plus_full z 1) Z.mod_small; [|lia].
      rewrite bool_decide_true; lia.
  - rewrite Z.mod_small //.
Qed.

(** The bytes of an integer decode to its wrapping, at every integer type of the same
    (non-zero) size: the transmutation of integers ([TransmuteOp (MInt it1) (MInt it2)]). *)
Lemma decode_encode_int_wrap it1 it2 z :
  int_size it1 = int_size it2 → (0 < int_size it2)%nat →
  decode_int it2 (encode_int it1 z) = Some (int_wrap it2 z).
Proof.
  intros Hsz Hs. have HM : int_modulus it1 = int_modulus it2 by rewrite /int_modulus Hsz.
  rewrite /decode_int length_encode_int decide_True //.
  rewrite /encode_int mapM_byte_of_Init; [|apply le_digits_range]. simpl.
  have Hu := Z.mod_pos_bound z (int_modulus it1) (int_modulus_pos it1).
  rewrite le_value_digits; [|done]. rewrite HM.
  rewrite decide_True; [done|]. by apply int_wrap_in_range.
Qed.

(** *** Binary integer operators *)

(** MiniRust's [IntBinOp]. The unchecked operations are UB on overflow; [IDiv], [IDivExact]
    and [IRem] are UB on a zero divisor and on overflow ([int::MIN / -1]), [IDivExact] also
    on a non-zero remainder; [IShlUnchecked] and [IShrUnchecked] are UB on a shift amount
    out of [[0, int_bits it)]. *)
Inductive int_bin_op : Set :=
| IAdd | IAddUnchecked | ISub | ISubUnchecked | IMul | IMulUnchecked
| IDiv | IDivExact | IRem
| IShl | IShlUnchecked | IShr | IShrUnchecked
| IBitAnd | IBitOr | IBitXor.

Global Instance int_bin_op_eq_dec : EqDecision int_bin_op.
Proof. solve_decision. Defined.

(** MiniRust's [eval_int_bin_op op left right left_ty] ([None] is UB), before
    [bring_in_bounds]. The division and the remainder of [Int] truncate towards zero ([Z.quot],
    [Z.rem]); the shifts of [Int] are arithmetic ([Z.shiftl], [Z.shiftr]); the wrapping
    shifts take the shift amount modulo [int_bits it] ([rem_euclid]). *)
Definition int_bin_op_eval (op : int_bin_op) (it : IntType) (z1 z2 : Z) : option Z :=
  match op with
  | IAdd => Some (z1 + z2)
  | IAddUnchecked => if decide (int_in_range it (z1 + z2)) then Some (z1 + z2) else None
  | ISub => Some (z1 - z2)
  | ISubUnchecked => if decide (int_in_range it (z1 - z2)) then Some (z1 - z2) else None
  | IMul => Some (z1 * z2)
  | IMulUnchecked => if decide (int_in_range it (z1 * z2)) then Some (z1 * z2) else None
  | IDiv => if decide (z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2)) then Some (z1 ÷ z2) else None
  | IDivExact =>
      if decide (z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧ Z.rem z1 z2 = 0) then Some (z1 ÷ z2)
      else None
  | IRem => if decide (z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2)) then Some (Z.rem z1 z2) else None
  | IShl => Some (Z.shiftl z1 (z2 `mod` int_bits it))
  | IShlUnchecked => if decide (0 ≤ z2 < int_bits it) then Some (Z.shiftl z1 z2) else None
  | IShr => Some (Z.shiftr z1 (z2 `mod` int_bits it))
  | IShrUnchecked => if decide (0 ≤ z2 < int_bits it) then Some (Z.shiftr z1 z2) else None
  | IBitAnd => Some (Z.land z1 z2)
  | IBitOr => Some (Z.lor z1 z2)
  | IBitXor => Some (Z.lxor z1 z2)
  end.

(** MiniRust's [IntBinOpWithOverflow]: the wrapped result and whether it overflowed. *)
Inductive int_overflow_op : Set := OAdd | OSub | OMul.

Global Instance int_overflow_op_eq_dec : EqDecision int_overflow_op.
Proof. solve_decision. Defined.

Definition int_overflow_op_eval (op : int_overflow_op) (z1 z2 : Z) : Z :=
  match op with OAdd => z1 + z2 | OSub => z1 - z2 | OMul => z1 * z2 end.

(** The pair (a tuple value) of the wrapped result and the overflow flag. *)
Definition int_overflow_result (op : int_overflow_op) (it : IntType) (z1 z2 : Z) : Value :=
  let r := int_overflow_op_eval op z1 z2 in
  VTuple [VInt (int_wrap it r); VBool (bool_decide (¬ int_in_range it r))].

(** The layout of the result of [IntWithOverflow] (MiniRust's [IntType::with_overflow]): the
    integer at [0] and the Boolean at [int_size it]; the size is [int_size it + int_align it]
    and the alignment that of the integer. *)
Definition int_overflow_layout (it : IntType) : struct_layout :=
  SL [0%nat; int_size it] (int_size it + int_align it) (int_align it).

(** ** Comparisons *)

(** The comparisons of MiniRust's [RelOp]: the orderings [Lt], [Le], [Gt], [Ge], [Cmp],
    and the equalities [Eq], [Ne] (MiniRust's [eval_rel_op] treats them alike: [Eq] is
    [ord.is_eq()]). *)
Inductive ord_op : Set := OrdLt | OrdLe | OrdGt | OrdGe | OrdCmp | OrdEq | OrdNe.

Global Instance ord_op_eq_dec : EqDecision ord_op.
Proof. solve_decision. Defined.

(** MiniRust's [eval_rel_op]: a Boolean, or for [Cmp] an [i8] ([-1], [0] or [1]). *)
Definition ord_result (o : ord_op) (c : comparison) : Value :=
  match o with
  | OrdLt => VBool (bool_decide (c = Lt))
  | OrdLe => VBool (bool_decide (c ≠ Gt))
  | OrdGt => VBool (bool_decide (c = Gt))
  | OrdGe => VBool (bool_decide (c ≠ Lt))
  | OrdCmp => VInt (match c with Lt => -1 | Eq => 0 | Gt => 1 end)
  | OrdEq => VBool (bool_decide (c = Eq))
  | OrdNe => VBool (bool_decide (c ≠ Eq))
  end.

Definition bool_to_Z (b : bool) : Z := if b then 1 else 0.

(** The comparison of the addresses of two pointers. A MiniRust address is a [usize]; the
    offset operations of VerusBelt do not wrap ([BinOpOffset] of [lang.v]), so an address
    out of the range of [usize] has no MiniRust counterpart, and its comparison is stuck. *)
Definition addr_cmp (l1 l2 : thin_ptr) : option comparison :=
  if decide (int_in_range usize l1.2 ∧ int_in_range usize l2.2)
  then Some (Z.compare l1.2 l2.2) else None.

(** The comparison of the metadata of two wide pointers (MiniRust's [compare_ptr]): the
    lengths ([ElementCount]) as integers, the vtable pointers ([VTablePointer]) by their
    addresses. *)
Definition meta_cmp (m1 m2 : ptr_vmeta) : option comparison :=
  match m1, m2 with
  | VMLen n1, VMLen n2 => Some (Z.compare n1 n2)
  | VMVtable l1, VMVtable l2 => addr_cmp l1 l2
  | _, _ => None
  end.

(** The comparison of two integers, two Booleans ([false < true]), two thin pointers or two
    wide pointers (MiniRust's [compare_ptr]: lexicographically by the address and then the
    metadata; the provenance is ignored). Allocations are disjoint ([AllocS] in [lang.v]),
    so two pointers into live allocations are equal iff they are the same location. *)
Definition val_cmp (v1 v2 : Value) : option comparison :=
  match v1, v2 with
  | VInt z1, VInt z2 => Some (Z.compare z1 z2)
  | VBool b1, VBool b2 => Some (Z.compare (bool_to_Z b1) (bool_to_Z b2))
  | VPtr l1, VPtr l2 => addr_cmp l1 l2
  | VWPtr l1 m1, VWPtr l2 m2 =>
      c' ← addr_cmp l1 l2; c ← meta_cmp m1 m2;
      Some (match c' with Eq => c | c' => c' end)
  | _, _ => None
  end.

Lemma addr_cmp_valid l1 l2 :
  ptr_valid l1 → ptr_valid l2 → addr_cmp l1 l2 = Some (Z.compare l1.2 l2.2).
Proof.
  rewrite /addr_cmp /ptr_valid /ptr_valid_range /int_in_range /=. intros. rewrite decide_True //. lia.
Qed.

Lemma ord_result_lt z1 z2 : ord_result OrdLt (Z.compare z1 z2) = VBool (bool_decide (z1 < z2)).
Proof. rewrite /=. f_equal. apply bool_decide_ext, Z.compare_lt_iff. Qed.
Lemma ord_result_le z1 z2 : ord_result OrdLe (Z.compare z1 z2) = VBool (bool_decide (z1 ≤ z2)).
Proof. rewrite /=. f_equal. apply bool_decide_ext, Z.compare_le_iff. Qed.
Lemma ord_result_gt z1 z2 : ord_result OrdGt (Z.compare z1 z2) = VBool (bool_decide (z1 > z2)).
Proof. rewrite /=. f_equal. apply bool_decide_ext. rewrite Z.compare_gt_iff. lia. Qed.
Lemma ord_result_ge z1 z2 : ord_result OrdGe (Z.compare z1 z2) = VBool (bool_decide (z1 >= z2)).
Proof. rewrite /=. f_equal. apply bool_decide_ext. rewrite Z.compare_ge_iff. lia. Qed.

(** The three-way comparison of two integers. *)
Definition cmp_int (z1 z2 : Z) : Z := if decide (z1 < z2) then -1 else if decide (z1 = z2) then 0 else 1.

Lemma ord_result_cmp z1 z2 : ord_result OrdCmp (Z.compare z1 z2) = VInt (cmp_int z1 z2).
Proof.
  rewrite /= /cmp_int. destruct (Z.compare_spec z1 z2); repeat case_decide; f_equal; lia.
Qed.

Lemma ord_result_eq z1 z2 : ord_result OrdEq (Z.compare z1 z2) = VBool (bool_decide (z1 = z2)).
Proof. rewrite /=. f_equal. apply bool_decide_ext. apply Z.compare_eq_iff. Qed.
Lemma ord_result_ne z1 z2 : ord_result OrdNe (Z.compare z1 z2) = VBool (bool_decide (z1 ≠ z2)).
Proof. rewrite /=. f_equal. apply bool_decide_ext. rewrite Z.compare_eq_iff. done. Qed.

(** ** Pointers *)

(** MiniRust's [signed_dereferenceable ptr len]: the [|n|] bytes after [l] (for [n ≥ 0])
    or before [l] (for [n < 0]) are in the live allocation of [l] (its block): they are all
    [alive] (allocations are whole blocks, so a range of live bytes of a block is in one
    allocation). *)
Definition signed_deref (alive : thin_ptr → Prop) (l : thin_ptr) (n : Z) : Prop :=
  ∀ i, 0 ≤ i < Z.abs n → alive (l.1, l.2 + Z.min n 0 + i).

Lemma signed_deref_0 alive l : signed_deref alive l 0.
Proof. intros i ?. lia. Qed.

Lemma signed_deref_impl (alive alive' : thin_ptr → Prop) l n :
  (∀ l', alive l' → alive' l') → signed_deref alive l n → signed_deref alive' l n.
Proof. intros Ha H i ?. apply Ha, H. done. Qed.

(** The distance [l1 - l2] in bytes of [PtrOffsetFrom { inbounds, nonneg }]; without
    [inbounds], it is wrapped into [isize]. *)
Definition ptr_distance (inb : bool) (l1 l2 : thin_ptr) : Z :=
  if inb then l1.2 - l2.2 else int_wrap isize (l1.2 - l2.2).

(** ** Unary operators *)

(** MiniRust's [IntUnOp]. *)
Inductive int_un_op : Set := INeg | IBitNot | ICountOnes.

Global Instance int_un_op_eq_dec : EqDecision int_un_op.
Proof. solve_decision. Defined.

(** MiniRust's [eval_count_ones]: the number of ones among the [int_bits it] low bits of the
    two's complement representation of [z]. *)
Definition count_ones (it : IntType) (z : Z) : Z :=
  foldr (λ i acc, (if Z.testbit z (Z.of_nat i) then 1 else 0) + acc) 0
    (seq 0 (8 * int_size it)).

(** A vtable (MiniRust's [VTable], [design_docs/vtables.md], §3.1): the size and the alignment
    of the concrete type, and the function pointers of the methods, by position. *)
Record vtable := VTable { vtable_size : nat; vtable_align : nat; vtable_methods : list thin_ptr }.

Global Instance vtable_eq_dec : EqDecision vtable.
Proof. solve_decision. Defined.

(** MiniRust's [compute_size_and_align] on the metadata [meta] (a value: [()] for a sized
    type, the [usize] length of a slice, the vtable pointer of a trait object; MiniRust's
    [PointerMetaKind::decode_value]), with the lookup [vtl] of the vtables of the state
    ([vtable_lookup] of [lang.v]). *)
Fixpoint ls_size_align (vtl : thin_ptr → option vtable) (ls : lay_strategy) (meta : Value)
    : option (nat * nat) :=
  match ls with
  | LSSized sz al => if meta is VTuple [] then Some (sz, al) else None
  | LSSlice esz al =>
      match meta with
      | VInt n => if decide (0 ≤ n) then Some (Z.to_nat n * esz, al)%nat else None
      | _ => None
      end
  | LSDyn => if meta is VPtr l then (λ vtable, (vtable.(vtable_size), vtable.(vtable_align))) <$> vtl l else None
  | LSTail H t =>
      '(tsz, tal) ← ls_size_align vtl t meta;
      let al := hl_full_align H tal in
      Some (align_up (hl_tail_offset H tal + tsz) al, al)
  end.

(** The lookup without vtables: [ComputeSize] of a layout without trait objects does not
    read the state. *)
Definition no_vtables : thin_ptr → option vtable := λ _, None.

(** A layout strategy with a trait object (at the top or in a tail). *)
Fixpoint ls_dyn (ls : lay_strategy) : bool :=
  match ls with LSDyn => true | LSTail _ t => ls_dyn t | _ => false end.

Lemma ls_size_align_no_vtables ls meta : ls_dyn ls → ls_size_align no_vtables ls meta = None.
Proof.
  induction ls as [| | |H t IH]; [done|done| |]; cbn [ls_dyn ls_size_align]; intros Hd.
  - by destruct meta.
  - by rewrite IH.
Qed.

Lemma ls_size_align_nodyn vtl ls meta :
  ls_dyn ls = false → ls_size_align vtl ls meta = ls_size_align no_vtables ls meta.
Proof.
  induction ls as [| | |H t IH]; [done|done|done|]; cbn [ls_dyn ls_size_align]; intros Hd.
  by rewrite IH.
Qed.

(** The metadata of a wide pointer as a value (MiniRust's [PointerMetaKind::encode_value]): a
    [usize] length, or a thin vtable pointer; and back ([PointerMetaKind::decode_value]). *)
Definition vmeta_val (m : ptr_vmeta) : Value :=
  match m with VMLen n => VInt n | VMVtable vtable => VPtr vtable end.
Definition val_vmeta (v : Value) : option ptr_vmeta :=
  match v with VInt n => Some (VMLen n) | VPtr vtable => Some (VMVtable vtable) | _ => None end.

Lemma val_vmeta_val m : val_vmeta (vmeta_val m) = Some m.
Proof. by destruct m. Qed.

(** MiniRust's [UnOp] (and the [PointerExposeProvenance] intrinsic, [ExposeOp]):
    - [IntUnOp op it]: [UnOp::Int(op)] at the type [it];
    - [IntCastOp it]: [CastOp::IntToInt(it)];
    - [TransmuteOp m1 m2]: [CastOp::Transmute], from [m1] to [m2];
    - [ThinPtrOp], [MetaOp]: [GetThinPointer], [GetMetadata] (the metadata of a wide pointer
      [VWPtr l m] is a [usize] length or a vtable pointer, that of a thin pointer is [()]);
    - [SizeOfOp ls], [AlignOfOp ls]: [ComputeSize], [ComputeAlign] for the layout [ls]; for a
      layout with a trait object ([ls_dyn]) they read the vtable in the state ([vtable_op_eval],
      [UnOpVtableS] of [lang.v]), and [un_op_eval] is [None] on them;
    - [ExposeOp]: [PointerExposeProvenance] (the address of a thin pointer; stuck on an
      address out of the range of [usize], see [addr_cmp]);
    - [VtableMethodOp i]: [VTableMethodLookup] of the [i]-th method, on a vtable pointer; it reads
      the vtable in the state, and [un_op_eval] is [None] on it. *)
Inductive un_op : Set :=
| IntUnOp (op : int_un_op) (it : IntType)
| IntCastOp (it : IntType)
| TransmuteOp (m1 m2 : mty)
| ThinPtrOp
| MetaOp
| SizeOfOp (ls : lay_strategy)
| AlignOfOp (ls : lay_strategy)
| ExposeOp
| VtableMethodOp (i : nat).

Global Instance un_op_eq_dec : EqDecision un_op.
Proof. solve_decision. Defined.

(** The evaluation of a unary operator ([None] is UB, or an operand of the wrong kind). The
    transmutation is MiniRust's [transmute]: the value is encoded at [m1] and decoded at
    [m2], which must have the same size; it is UB if the bytes are not a valid value of
    [m2]. The operand must be a value of [m1] (MiniRust's operands are values of their
    type): its encoding at [m1] decodes back to it, which for a well-formed [m1] is
    [val_wf m1 v] ([transmute_eval]). *)
Definition un_op_eval (op : un_op) (v : Value) : option Value :=
  match op, v with
  | IntUnOp INeg it, VInt z => Some (VInt (int_wrap it (- z)))
  | IntUnOp IBitNot it, VInt z => Some (VInt (int_wrap it (Z.lnot z)))
  | IntUnOp ICountOnes it, VInt z => Some (VInt (count_ones it z))
  | IntCastOp it, VInt z => Some (VInt (int_wrap it z))
  | TransmuteOp m1 m2, v =>
      if decide (mty_size m1 = mty_size m2 ∧ decode_value m1 (encode_value m1 v) = Some v)
      then decode_value m2 (encode_value m1 v) else None
  | ThinPtrOp, VPtr l => Some (VPtr l)
  | ThinPtrOp, VWPtr l _ => Some (VPtr l)
  | MetaOp, VPtr _ => Some (VTuple [])
  | MetaOp, VWPtr _ m => Some (vmeta_val m)
  | SizeOfOp ls, m => (λ p, VInt (Z.of_nat p.1)) <$> ls_size_align no_vtables ls m
  | AlignOfOp ls, m => (λ p, VInt (Z.of_nat p.2)) <$> ls_size_align no_vtables ls m
  | ExposeOp, VPtr l => if decide (int_in_range usize l.2) then Some (VInt l.2) else None
  | _, _ => None
  end.

(** The transmutation of a well-formed value of a well-formed type. *)
Lemma transmute_eval m1 m2 v :
  mty_wf m1 → val_wf m1 v → mty_size m1 = mty_size m2 →
  un_op_eval (TransmuteOp m1 m2) v = decode_value m2 (encode_value m1 v).
Proof. intros ???. rewrite /= decide_True //. split; [done|]. by apply decode_encode_value. Qed.

(** The evaluation of the unary operators that read a vtable, given the lookup [vtl] of the
    vtables of the state ([vtable_lookup] of [lang.v]). *)
Definition vtable_op_eval (vtl : thin_ptr → option vtable) (op : un_op) (v : Value) : option Value :=
  match op, v with
  | SizeOfOp ls, m =>
      if ls_dyn ls then (λ p, VInt (Z.of_nat p.1)) <$> ls_size_align vtl ls m else None
  | AlignOfOp ls, m =>
      if ls_dyn ls then (λ p, VInt (Z.of_nat p.2)) <$> ls_size_align vtl ls m else None
  | VtableMethodOp i, VPtr l => vtable ← vtl l; VPtr <$> vtable.(vtable_methods) !! i
  | _, _ => None
  end.

Lemma ls_size_align_mono vtl vtl' ls m p :
  (∀ l t, vtl l = Some t → vtl' l = Some t) →
  ls_size_align vtl ls m = Some p → ls_size_align vtl' ls m = Some p.
Proof.
  intros Hv. revert p. induction ls as [| | |H t IH]; intros p; [done|done| |]; cbn [ls_size_align].
  - destruct m; try done. destruct (vtl l) eqn:Hl; [|done]. by rewrite (Hv _ _ Hl).
  - destruct (ls_size_align vtl t m) as [[tsz tal]|]; [|done]. by rewrite (IH _ eq_refl).
Qed.

Lemma vtable_op_eval_mono vtl vtl' op v v' :
  (∀ l t, vtl l = Some t → vtl' l = Some t) →
  vtable_op_eval vtl op v = Some v' → vtable_op_eval vtl' op v = Some v'.
Proof.
  intros Hv. destruct op; try done; cbn [vtable_op_eval].
  - destruct (ls_dyn ls); [|done].
    destruct (ls_size_align vtl ls v) eqn:Hs; [|done]. by rewrite (ls_size_align_mono _ _ _ _ _ Hv Hs).
  - destruct (ls_dyn ls); [|done].
    destruct (ls_size_align vtl ls v) eqn:Hs; [|done]. by rewrite (ls_size_align_mono _ _ _ _ _ Hv Hs).
  - destruct v; try done. destruct (vtl l) eqn:Hl; [|done]. by rewrite (Hv _ _ Hl).
Qed.

Lemma vtable_op_eval_un_op vtl op v v' : vtable_op_eval vtl op v = Some v' → un_op_eval op v = None.
Proof.
  destruct op; try by destruct v.
  - cbn. destruct (ls_dyn ls) eqn:Hd; [|done]. by rewrite ls_size_align_no_vtables ?Hd.
  - cbn. destruct (ls_dyn ls) eqn:Hd; [|done]. by rewrite ls_size_align_no_vtables ?Hd.
Qed.

(** ** The layout strategy of a layout metadata (MiniRust's [ComputeSize])

[lm_strategy lm]: MiniRust's [LayoutStrategy] of a type of metadata [lm] (sized, a slice of
sized elements, or a struct with an unsized tail; an invalid type has the size of an empty
sized type, it has no values). [pm_mval pm]: the metadata of a pointer as a value ([()] for a
thin pointer, the [usize] length of a slice, MiniRust's [PointerMeta]). For a valid metadata
([lm_valid]: no invalid tail) whose kind is that of [pm], [ComputeSize] gives the size of the
value-dependent MiniRust type and the alignment ([ls_size_align_lm]). *)
Fixpoint lm_strategy (lm : layout_meta) : lay_strategy :=
  match lm with
  | LMSized sm => LSSized (mty_size sm.(sm_mty)) (mty_align sm.(sm_mty))
  | LMSlice em => LSSlice (mty_size em.(sm_mty)) (mty_align em.(sm_mty))
  | LMTail H _ tm => LSTail H (lm_strategy tm)
  | LMDyn _ => LSDyn
  | LMInvalid _ => LSSized 0 1
  end.

Definition pm_mval (pm : ptr_meta) : Value :=
  match pm with PMThin => VTuple [] | PMLen n => VInt (Z.of_nat n) | PMVtable vtable _ => VPtr vtable end.

Fixpoint lm_valid (lm : layout_meta) : Prop :=
  match lm with LMInvalid _ => False | LMTail _ _ tm => lm_valid tm | _ => True end.

(** The layout of the pointee of a pointer to a value of metadata [lm] (MiniRust's
    [PointeeInfo.layout]): [lm_strategy lm], except that an invalid type (which has no
    values) gets the empty layout of its metadata kind ([kind_ls]), so that the pointers to it
    have the metadata kind of [lm] ([ls_kind_pointee]). *)
Definition kind_ls (k : meta_kind) : lay_strategy :=
  match k with MKThin => LSSized 0 1 | MKLen => LSSlice 0 1 | MKVtable => LSDyn end.

Fixpoint lm_pointee_ls (lm : layout_meta) : lay_strategy :=
  match lm with
  | LMTail H _ tm => LSTail H (lm_pointee_ls tm)
  | LMInvalid k => kind_ls k
  | _ => lm_strategy lm
  end.

Lemma ls_kind_pointee lm : ls_kind (lm_pointee_ls lm) = lm_kind lm.
Proof. induction lm as [| |H hms tm IH|[]|]; simpl; done. Qed.

Lemma lm_pointee_ls_valid lm : lm_valid lm → lm_pointee_ls lm = lm_strategy lm.
Proof. induction lm as [| |H hms tm IH| |]; simpl; [done|done|intros; by rewrite IH|by intros []|done]. Qed.

Lemma ls_dyn_strategy lm : ls_dyn (lm_strategy lm) = lm_hasdyn lm.
Proof. induction lm; cbn [lm_strategy ls_dyn lm_hasdyn]; done. Qed.

Lemma ls_size_align_lm vtl lm pm :
  lm_kind lm = pm_kind pm → lm_hasdyn lm = false → lm_valid lm →
  ls_size_align vtl (lm_strategy lm) (pm_mval pm) = Some (mty_size (lm_vmty lm pm), lm_align lm).
Proof.
  induction lm as [sm|em|H hms tm IH|k|]; cbn [lm_kind lm_valid]; intros Hk Hnv Hv;
    [..|done|done].
  - by destruct pm.
  - destruct pm as [|n|]; [done| |done]. cbn [lm_strategy pm_mval lm_vmty ls_size_align].
    rewrite decide_True; [|lia]. by rewrite Nat2Z.id mty_size_array.
  - cbn [lm_strategy ls_size_align]. rewrite IH //. cbn [lm_vmty lm_align mbind option_bind].
    by rewrite /sl_mty /tail_sized_layout /= lm_vmty_align.
Qed.

(** MiniRust's [ComputeSize] / [ComputeAlign] of a valid layout at a metadata whose
    trait-object metadata have their vtables at [vtl]: the size and the alignment of the
    value-dependent MiniRust type. *)
Lemma ls_size_align_lm_vtable vtl lm pm :
  lm_kind lm = pm_kind pm → lm_valid lm →
  (∀ vtable m, pm = PMVtable vtable m →
    mty_wf m ∧ ∃ ps, vtl vtable = Some (VTable (mty_size m) (mty_align m) ps)) →
  ls_size_align vtl (lm_strategy lm) (pm_mval pm) =
    Some (mty_size (lm_vmty lm pm), mty_align (lm_vmty lm pm)).
Proof.
  intros Hk Hv Hvtable. destruct (lm_hasdyn lm) eqn:Hd.
  2:{ by rewrite ls_size_align_lm // lm_vmty_align. }
  induction lm as [sm|em|H hms tm IH|k|u]; cbn [lm_hasdyn lm_kind] in *; try done.
  - cbn [lm_strategy ls_size_align]. rewrite IH //.
  - destruct pm as [| |vtable m]; try done. destruct (Hvtable vtable m) as [Hwf [ps Hl]]; [done|].
    cbn [lm_strategy ls_size_align pm_mval lm_vmty]. rewrite Hl /= /vtable_mty.
    have -> : mty_wfb m = true by apply Is_true_true, mty_wfb_correct.
    by destruct u.
Qed.

(** The value-dependent MiniRust type of an invalid metadata is not that of any allocation. *)
Lemma lm_vmty_invalid_size l lm pm :
  ptr_valid_range l (mty_size (lm_vmty lm pm)) → lm_valid lm.
Proof.
  induction lm as [sm|em|H hms tm IH|k|]; cbn [lm_valid lm_vmty]; intros Hr; [done|done| | |done].
  - apply IH. eapply ptr_valid_range_le; [exact Hr|].
    rewrite /sl_mty /tail_sized_layout /=. etrans; [|apply align_up_ge]. lia.
  - apply (never_size_invalid l 1); [done|]. move: Hr. by rewrite /lm_mty /never_mty /=.
Qed.
