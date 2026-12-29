From iris.program_logic Require Export language ectx_language ectxi_language.
From stdpp Require Export strings binders.
From stdpp Require Import gmap.
From lrust.lang Require Export minirust_ops.
Set Default Proof Using "Type".

Open Scope Z_scope.

(** Expressions and vals.

[block], [thin_ptr], the MiniRust values [Value], the MiniRust types [mty] and the
abstract bytes [AbstractByte] are defined in [minirust.v].

The values are the MiniRust values [MLit v] (with [v : Value], see
[design_docs/minirust-memory-model.md]) and closures, which are not MiniRust values
(they have no bytes). Pointers are [VPtr l], integers [VInt z], booleans [VBool b]; the unit
value [VTuple []] is the result of the instructions without a result. Memory holds
[AbstractByte]s; it is accessed by typed loads and stores [Load o m e] and
[Store o m e1 e2] of any [m : mty] (which decode_value and encode_value bytes), a
verbatim, untyped copy [MemCopy o m e1 e2] of [mty_size m] bytes, a typed
compare-and-exchange [MCAS m e0 e1 e2], [GetDiscr m e]
(MiniRust's [GetDiscriminant]: it runs the discriminator of the enum type [m] on the bytes
at [e], with a typed load per branch on the path, [discr_expr]), and the union value
[MkUnion m i e] of field [i] (MiniRust's [ValueExpr::Union]). Every access at the
MiniRust type [m] is UB (stuck) on a location that is not aligned to [mty_align m]
([thin_ptr_aligned]); [Alloc e1 e2] allocates [e1] bytes aligned to [e2] (a power of two), and
[Free e1 e2 e3] frees the [e1] bytes at [e3], which must be aligned to [e2]. *)
Open Scope thin_ptr_scope.

(** The binary operations (MiniRust's [BinOp], see [minirust_ops.v] and
    [design_docs/minirust-ops.md]):
    - [IntOp op it]: [BinOp::Int(op)] on integers of the type [it] (the result is wrapped
      into [it]; the unchecked operations, division and remainder are UB, stuck, on overflow
      or a zero divisor: [int_bin_op_eval]);
    - [IntOvfOp op it]: [BinOp::IntWithOverflow(op)] (the pair of the wrapped result and the
      overflow flag, [int_overflow_result]);
    - the comparisons of MiniRust's [RelOp]: [LtOp], [LeOp], [GtOp], [GeOp], [CmpOp],
      [EqOp], [NeOp] on integers, Booleans, and thin and wide pointers ([val_cmp]: pointers
      are compared by their addresses, deterministically, as MiniRust's [compare_ptr]);
    - [OffsetOp]: [PtrOffset { inbounds: false }] (unbounded: the address is not wrapped);
      [OffsetInbOp]: [PtrOffset { inbounds: true }] (UB unless the range between the pointer
      and the result is in its live allocation, [signed_deref]);
    - [OffsetFromOp inb nonneg]: [PtrOffsetFrom { inbounds, nonneg }];
    - [MultOp]: the multiplication of mathematical integers (unbounded on [Z]), which MiniRust
      uses internally for the offset of an element of an array or a slice
      ([PlaceExpr::Index]); it is not a MiniRust operator;
    - [AlignedOp]: whether the address of a pointer is a multiple of an integer, MiniRust's
      [Align::is_aligned] of the address, which [eval_place] of [Deref] uses internally for
      the [aligned] flag of a place; it is not a MiniRust operator;
    - [ConstructWideOp pt]: [ConstructWidePointer(pt)], the wide pointer of the pointer type
      [pt] of a thin pointer and a metadata value (a [usize] length or a vtable pointer,
      [val_vmeta]; the metadata kind is that of the value); it reads the state: the result
      must pass the check of [MPtr pt] ([check_value]). The place programs use it at raw
      pointer types (not checked) for the pointers of the places with metadata
      ([place_expr.v]). *)
Inductive bin_op : Set :=
| MultOp | LtOp | LeOp | GtOp | GeOp | EqOp | NeOp | CmpOp | OffsetOp
| IntOp (op : int_bin_op) (it : IntType)
| IntOvfOp (op : int_overflow_op) (it : IntType)
| OffsetInbOp
| OffsetFromOp (inb nonneg : bool)
| AlignedOp
| ConstructWideOp (pt : ptr_type).
Inductive order : Set :=
| ScOrd | Na1Ord | Na2Ord.

Notation "[ ]" := (@nil binder) : binder_scope.
Notation "a :: b" := (@cons binder a%binder b%binder)
  (at level 60, right associativity) : binder_scope.
Notation "[ x1 ; x2 ; .. ; xn ]" :=
  (@cons binder x1%binder (@cons binder x2%binder
        (..(@cons binder xn%binder (@nil binder))..))) : binder_scope.
Notation "[ x ]" := (@cons binder x%binder (@nil binder)) : binder_scope.

Inductive expr :=
| Var (x : string)
| Rec (f : binder) (xl : list binder) (e : expr)
| BinOp (op : bin_op) (e1 e2 : expr)
| NdInt
| App (e : expr) (el : list expr)
| Alloc (e1 e2 : expr)
| Free (e1 e2 e3 : expr)
| Case (e : expr) (el : list expr)
| Fork (e : expr)
| GlobalLock
| GlobalUnlock
(* MiniRust layer *)
| MLit (v : Value)
| Load (o : order) (m : mty) (e : expr)
| Store (o : order) (m : mty) (e1 e2 : expr)
| MemCopy (o : order) (m : mty) (e1 e2 : expr)
| MkTuple (el : list expr)
| Proj (i : nat) (e : expr)
| MkVariant (t : Z) (e : expr)
| VariantTag (e : expr)
| VariantData (e : expr)
| MCAS (m : mty) (e0 e1 e2 : expr)
| GetDiscr (m : mty) (e : expr)
| MkUnion (m : mty) (i : nat) (e : expr)
(** MiniRust's unary operators ([minirust_ops.v]) *)
| UnOp (op : un_op) (e : expr)
(** Function pointers ([design_docs/function-pointers.md]): [FnAlloc e] ([&ᶠ e]) is a pointer
    to a new function allocation of the closure [e]; [FnLoad e] ([*ᶠ e]) is the closure of
    the function pointer [e]. *)
| FnAlloc (e : expr)
| FnLoad (e : expr)
(** Vtables ([design_docs/vtables.md]): [VtableAlloc sz al e] is a pointer to a new vtable of
    the size [sz], the alignment [al] and the method pointers of the tuple [e]. *)
| VtableAlloc (sz al : nat) (e : expr)
(** MiniRust's [Abort] intrinsic: the machine stops, without UB ([AbortS], [aborted_cfg] and
    [machine_step] of [adequacy.v]). *)
| Abort.

Arguments App _%E _%E.
Arguments Case _%E _%E.
Arguments MkTuple _%E.

(** A copy of a value of the MiniRust type [m] out of the place at the address [e]: a
    non-atomic typed [Load]. It is the instruction of the unified place read
    ([type_read_place_instr] of [typing/place_read.v]); notation [!ᶜ{m} e]. *)
Definition read_copy (m : mty) (e : expr) : expr := Load Na1Ord m e.

(** A move of a value of the MiniRust type [m] out of the place at the address [e]: a
    non-atomic typed [Load]; the place is left uninitialized. It is the instruction of the
    unified place move ([type_move_place_instr] of [typing/place_own.v]); notation
    [!ᵐ{m} e]. *)
Definition read_move (m : mty) (e : expr) : expr := Load Na1Ord m e.

(** A write of a value [e2] of the MiniRust type [m] to the place at the address [e1]: a
    non-atomic typed [Store]. It is the instruction of the unified place write
    ([type_write_place_instr] of [typing/place_write.v]); notation [e1 <-{m} e2]. *)
Definition write (m : mty) (e1 e2 : expr) : expr := Store Na1Ord m e1 e2.

Fixpoint is_closed (X : list string) (e : expr) : bool :=
  match e with
  | Var x => bool_decide (x ∈ X)
  | NdInt | GlobalLock | GlobalUnlock | MLit _ | Abort => true
  | Rec f xl e => is_closed (f :b: xl +b+ X) e
  | BinOp _ e1 e2 | Alloc e1 e2 | Store _ _ e1 e2 | MemCopy _ _ e1 e2 =>
    is_closed X e1 && is_closed X e2
  | Free e1 e2 e3 => is_closed X e1 && is_closed X e2 && is_closed X e3
  | App e el | Case e el => is_closed X e && forallb (is_closed X) el
  | MkTuple el => forallb (is_closed X) el
  | Fork e | Load _ _ e | Proj _ e | MkVariant _ e
  | VariantTag e | VariantData e | GetDiscr _ e | MkUnion _ _ e | UnOp _ e
  | FnAlloc e | FnLoad e | VtableAlloc _ _ e => is_closed X e
  | MCAS _ e0 e1 e2 => is_closed X e0 && is_closed X e1 && is_closed X e2
  end.

Class Closed (X : list string) (e : expr) := closed : is_closed X e.
Global Instance closed_proof_irrel env e : ProofIrrel (Closed env e).
Proof. rewrite /Closed. apply _. Qed.
Global Instance closed_decision env e : Decision (Closed env e).
Proof. rewrite /Closed. apply _. Qed.

Inductive val :=
| RecV (f : binder) (xl : list binder) (e : expr) `{!Closed (f :b: xl +b+ []) e}
| MLitV (v : Value).

Bind Scope val_scope with val.

Definition of_val (v : val) : expr :=
  match v with
  | RecV f x e => Rec f x e
  | MLitV v => MLit v
  end.

Definition to_val (e : expr) : option val :=
  match e with
  | Rec f xl e =>
    if decide (Closed (f :b: xl +b+ []) e) then Some (RecV f xl e) else None
  | MLit v => Some (MLitV v)
  | _ => None
  end.

(** The state: heaps of abstract bytes*lockstate. *)
Notation abyte := AbstractByte.

Inductive lock_state :=
| WSt | RSt (n : nat).
Definition state' : Type := gmap thin_ptr (lock_state * abyte).

(** An entry of the function heap: a function (its closure) or a vtable. *)
Inductive fn_entry := FEFn (f : val) | FEVtable (vtable : vtable).

(** The machine state: the byte heap, the global lock, the function heap and the alignments
    of the allocations. An entry
    [st_fns !! b = Some (a, FEFn f)] of the function heap is a function allocation with block
    (provenance) [b] at the address [a], with the closure [f] (MiniRust's zero-sized
    allocations of [AllocationKind::Function]); [st_fns !! b = Some (a, FEVtable vtable)] is a vtable
    ([AllocationKind::VTable]); its entries are never changed or removed. An entry
    [st_align !! b = Some a] records that the allocation of the block [b] was made with the
    alignment [a] (MiniRust's [Allocation::align], checked by [Free]); its entries are never
    changed or removed either, so a block is allocated at most once ([alloc_ok]), as
    MiniRust's allocation ids. *)
Record state := State {
  st_mem : state';
  st_lock : bool;
  st_fns : gmap block (Z * fn_entry);
  st_align : gmap block nat;
}.

Definition σ_map : (state' → state') → (state → state) :=
    λ f s, State (f s.(st_mem)) s.(st_lock) s.(st_fns) s.(st_align).
Infix "$σ" := σ_map (at level 70).

(** Evaluation contexts *)
Inductive ectx_item :=
| BinOpLCtx (op : bin_op) (e2 : expr)
| BinOpRCtx (op : bin_op) (v1 : val)
| AppLCtx (e2 : list expr)
| AppRCtx (v : val) (vl : list val) (el : list expr)
| AllocLCtx (e2 : expr)
| AllocRCtx (v1 : val)
| FreeLCtx (e2 e3 : expr)
| FreeMCtx (v1 : val) (e3 : expr)
| FreeRCtx (v1 v2 : val)
| CaseCtx (el : list expr)
| LoadCtx (o : order) (m : mty)
| StoreLCtx (o : order) (m : mty) (e2 : expr)
| StoreRCtx (o : order) (m : mty) (v1 : val)
| MemCopyLCtx (o : order) (m : mty) (e2 : expr)
| MemCopyRCtx (o : order) (m : mty) (v1 : val)
| MkTupleCtx (vl : list val) (el : list expr)
| ProjCtx (i : nat)
| MkVariantCtx (t : Z)
| VariantTagCtx
| VariantDataCtx
| MCasLCtx (m : mty) (e1 e2 : expr)
| MCasMCtx (m : mty) (v0 : val) (e2 : expr)
| MCasRCtx (m : mty) (v0 : val) (v1 : val)
| GetDiscrCtx (m : mty)
| MkUnionCtx (m : mty) (i : nat)
| UnOpCtx (op : un_op)
| FnAllocCtx
| FnLoadCtx
| VtableAllocCtx (sz al : nat).

Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
  match Ki with
  | BinOpLCtx op e2 => BinOp op e e2
  | BinOpRCtx op v1 => BinOp op (of_val v1) e
  | AppLCtx e2 => App e e2
  | AppRCtx v vl el => App (of_val v) ((of_val <$> vl) ++ e :: el)
  | AllocLCtx e2 => Alloc e e2
  | AllocRCtx v1 => Alloc (of_val v1) e
  | FreeLCtx e2 e3 => Free e e2 e3
  | FreeMCtx v1 e3 => Free (of_val v1) e e3
  | FreeRCtx v1 v2 => Free (of_val v1) (of_val v2) e
  | CaseCtx el => Case e el
  | LoadCtx o m => Load o m e
  | StoreLCtx o m e2 => Store o m e e2
  | StoreRCtx o m v1 => Store o m (of_val v1) e
  | MemCopyLCtx o m e2 => MemCopy o m e e2
  | MemCopyRCtx o m v1 => MemCopy o m (of_val v1) e
  | MkTupleCtx vl el => MkTuple ((of_val <$> vl) ++ e :: el)
  | ProjCtx i => Proj i e
  | MkVariantCtx t => MkVariant t e
  | VariantTagCtx => VariantTag e
  | VariantDataCtx => VariantData e
  | MCasLCtx m e1 e2 => MCAS m e e1 e2
  | MCasMCtx m v0 e2 => MCAS m (of_val v0) e e2
  | MCasRCtx m v0 v1 => MCAS m (of_val v0) (of_val v1) e
  | GetDiscrCtx m => GetDiscr m e
  | MkUnionCtx m i => MkUnion m i e
  | UnOpCtx op => UnOp op e
  | FnAllocCtx => FnAlloc e
  | FnLoadCtx => FnLoad e
  | VtableAllocCtx sz al => VtableAlloc sz al e
  end.

(** Substitution *)
Fixpoint subst (x : string) (es : expr) (e : expr)  : expr :=
  match e with
  | Var y => if bool_decide (y = x) then es else Var y
  | Rec f xl e =>
    Rec f xl $ if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es e else e
  | BinOp op e1 e2 => BinOp op (subst x es e1) (subst x es e2)
  | NdInt => NdInt
  | App e el => App (subst x es e) (map (subst x es) el)
  | Alloc e1 e2 => Alloc (subst x es e1) (subst x es e2)
  | Free e1 e2 e3 => Free (subst x es e1) (subst x es e2) (subst x es e3)
  | Case e el => Case (subst x es e) (map (subst x es) el)
  | Fork e => Fork (subst x es e)
  | GlobalLock => GlobalLock
  | GlobalUnlock => GlobalUnlock
  | MLit v => MLit v
  | Load o m e => Load o m (subst x es e)
  | Store o m e1 e2 => Store o m (subst x es e1) (subst x es e2)
  | MemCopy o m e1 e2 => MemCopy o m (subst x es e1) (subst x es e2)
  | MkTuple el => MkTuple (map (subst x es) el)
  | Proj i e => Proj i (subst x es e)
  | MkVariant t e => MkVariant t (subst x es e)
  | VariantTag e => VariantTag (subst x es e)
  | VariantData e => VariantData (subst x es e)
  | MCAS m e0 e1 e2 => MCAS m (subst x es e0) (subst x es e1) (subst x es e2)
  | GetDiscr m e => GetDiscr m (subst x es e)
  | MkUnion m i e => MkUnion m i (subst x es e)
  | UnOp op e => UnOp op (subst x es e)
  | FnAlloc e => FnAlloc (subst x es e)
  | FnLoad e => FnLoad (subst x es e)
  | VtableAlloc sz al e => VtableAlloc sz al (subst x es e)
  | Abort => Abort
  end.

Definition subst' (mx : binder) (es : expr) : expr → expr :=
  match mx with BNamed x => subst x es | BAnon => id end.

Fixpoint subst_l (xl : list binder) (esl : list expr) (e : expr) : option expr :=
  match xl, esl with
  | [], [] => Some e
  | x::xl, es::esl => subst' x es <$> subst_l xl esl e
  | _, _ => None
  end.
Arguments subst_l _%binder _ _%E.

Definition subst_v (xl : list binder) (vsl : vec val (length xl))
                   (e : expr) : expr :=
  Vector.fold_right2 (λ b, subst' b ∘ of_val) e _ (list_to_vec xl) vsl.
Arguments subst_v _%binder _ _%E.

Lemma subst_v_eq (xl : list binder) (vsl : vec val (length xl)) e :
  Some $ subst_v xl vsl e = subst_l xl (of_val <$> vec_to_list vsl) e.
Proof.
  revert vsl. induction xl=>/= vsl; inv_vec vsl=>//=v vsl. by rewrite -IHxl.
Qed.

(** The stepping relation *)
Definition Z_of_bool (b : bool) : Z :=
  if b then 1 else 0.

Definition shift_thin_ptr (l : thin_ptr) (z : Z) : thin_ptr := (l.1, l.2 + z).

Notation "l +ₗ z" := (shift_thin_ptr l%L z%Z)
  (at level 50, left associativity) : thin_ptr_scope.

(** ** Alignment

A location is _aligned_ to [a] if [a] divides its address. An allocation of a size that is
not an [isize] has no step (MiniRust's [valid_size] check of [allocate], UB). Allocation
([AllocS]) picks an
aligned, valid range of addresses ([ptr_valid_range]: non-null, and in the range of
[usize]) in an empty block, nondeterministically, as MiniRust's [allocate(size, align)]:
the addresses must not overlap those of any live allocation ([addr_free], MiniRust's
[overlaps] check), so the live address ranges of different blocks are disjoint. If there
is no such range ([AllocOomS]), the allocation does not return (MiniRust stops the
machine when it runs out of memory). *)
Definition thin_ptr_aligned (l : thin_ptr) (a : nat) : Prop := (Z.of_nat a | l.2).

Lemma thin_ptr_aligned_1 l : thin_ptr_aligned l 1.
Proof. apply Z.divide_1_l. Qed.

Lemma thin_ptr_aligned_divide l a b : Nat.divide b a → thin_ptr_aligned l a → thin_ptr_aligned l b.
Proof. intros Hba Ho. eapply Z.divide_trans; [|exact Ho]. by apply Nat2Z.divide. Qed.

Lemma thin_ptr_aligned_shift l a z : thin_ptr_aligned l a → (Z.of_nat a | z) → thin_ptr_aligned (l +ₗ z) a.
Proof. intros Ho Hz. rewrite /thin_ptr_aligned /=. by apply Z.divide_add_r. Qed.

Lemma thin_ptr_aligned_shift_nat l a (n : nat) :
  thin_ptr_aligned l a → Nat.divide a n → thin_ptr_aligned (l +ₗ n) a.
Proof. intros ? Hn. apply thin_ptr_aligned_shift; [done|]. by apply Nat2Z.divide. Qed.

(** The location of a field at the offset [o] (a multiple of the alignment [a] of the
    field) in a value aligned to [al] (a multiple of [a]). *)
Lemma thin_ptr_aligned_field l al a (o : nat) :
  thin_ptr_aligned l al → Nat.divide a o → Nat.divide a al → thin_ptr_aligned (l +ₗ o) a.
Proof. intros ? Ho Ha. apply thin_ptr_aligned_shift_nat; [|done]. by eapply thin_ptr_aligned_divide. Qed.

(** The [n] addresses from [a] are not used by any block (MiniRust's
    [!any(|a| a.live && a.overlaps(addr, size))]; for [0 < n], the case of equal base
    addresses of [overlaps] is implied). *)
Definition addr_free (σ : state') (a : Z) (n : nat) : Prop :=
  ∀ b i, a ≤ i < a + n → σ !! (b, i) = None.

(** No function allocation is at an address of the [n] addresses from [a] (MiniRust's
    [overlaps] check, against the zero-sized function allocations). *)
Definition fn_addrs_free (σ : state) (a : Z) (n : nat) : Prop :=
  ∀ b a' f, σ.(st_fns) !! b = Some (a', f) → ¬ (a ≤ a' < a + n).

(** [l] is a possible result of an allocation of [n] bytes aligned to [al]: its block is
    not the reserved block of the pointers without provenance ([no_provenance]), is empty and is
    not a function block, it is aligned, its range of addresses is valid and free (of bytes
    and of function addresses), and it has never been allocated (it has no alignment). *)
Definition alloc_ok (σ : state) (n al : Z) (l : thin_ptr) : Prop :=
  l.1 ≠ no_provenance ∧ (∀ m, σ.(st_mem) !! (l +ₗ m) = None) ∧ σ.(st_fns) !! l.1 = None ∧
  thin_ptr_aligned l (Z.to_nat al) ∧ ptr_valid_range l (Z.to_nat n) ∧
  addr_free σ.(st_mem) l.2 (Z.to_nat n) ∧ fn_addrs_free σ l.2 (Z.to_nat n) ∧
  σ.(st_align) !! l.1 = None.

(** The address [a] is available for a function allocation (MiniRust's [allocate] of a
    zero-sized allocation of [AllocationKind::Function], with alignment 1): it is valid,
    it is not the address of an allocated byte, nor that of another function. *)
Definition fn_addr_ok (σ : state) (a : Z) : Prop :=
  ptr_valid (no_provenance, a) ∧
  (∀ b i, is_Some (σ.(st_mem) !! (b, i)) → i ≠ a) ∧
  (∀ b a' f, σ.(st_fns) !! b = Some (a', f) → a' ≠ a).

(** The vtable at the location [l] (its block and its address). *)
Definition vtable_lookup (σ : state) (l : thin_ptr) : option vtable :=
  match σ.(st_fns) !! l.1 with
  | Some (a, FEVtable vtable) => if decide (a = l.2) then Some vtable else None
  | _ => None
  end.

(** A block not used by the byte heap, the function heap, or [no_provenance]. *)
Definition block_unused (σ : state) (b : block) : Prop :=
  b ≠ no_provenance ∧ (∀ i, σ.(st_mem) !! (b, i) = None) ∧ σ.(st_fns) !! b = None.

Fixpoint init_mem (l:thin_ptr) (n:nat) (σ:state') : state' :=
  match n with
  | O => σ
  | S n => <[l:=(RSt 0, Uninit)]>(init_mem (l +ₗ 1) n σ)
  end.

Fixpoint free_mem (l:thin_ptr) (n:nat) (σ:state') : state' :=
  match n with
  | O => σ
  | S n => delete l (free_mem (l +ₗ 1) n σ)
  end.

(** The comparisons ([ord_op] of [minirust_ops.v]). *)
Definition bin_op_ord (op : bin_op) : option ord_op :=
  match op with
  | LtOp => Some OrdLt | LeOp => Some OrdLe | GtOp => Some OrdGt | GeOp => Some OrdGe
  | CmpOp => Some OrdCmp | EqOp => Some OrdEq | NeOp => Some OrdNe
  | _ => None
  end.

(** The byte at [l] is allocated (in a live allocation). *)
Definition thin_ptr_alive (σ : state) (l : thin_ptr) : Prop := is_Some (σ.(st_mem) !! l).

(** MiniRust's [dereferenceable] ([mem/basic.md], [check_ptr] of the memory): the [n] bytes
    at [l] are live (nothing for [n = 0]). VerusBelt frees whole blocks, so live bytes are in a
    live allocation. *)
Definition dereferenceable (σ : state) (l : thin_ptr) (n : nat) : Prop :=
  ∀ i : Z, 0 ≤ i < n → thin_ptr_alive σ (l +ₗ i).

(** The checks of MiniRust's [check_ptr] ([lang/representation.md]) for a safe pointer [l] to
    the pointee [pi], at the metadata value [meta]: the size and the alignment of the pointee
    ([ComputeSize], [ComputeAlign], which read the vtable of a trait object) exist, the
    pointer is non-null and aligned, and the pointee is inhabited; with [full], also the size
    is at most [isize::MAX] and the [size] bytes at [l] are dereferenceable. *)
Definition check_safe_ptr (σ : state) (full : bool) (pi : pointee_info) (l : thin_ptr)
    (meta : Value) : Prop :=
  ∃ sz al, ls_size_align (vtable_lookup σ) pi.(pi_layout) meta = Some (sz, al) ∧
    l.2 ≠ 0 ∧ thin_ptr_aligned l al ∧ pi.(pi_inhabited) = true ∧
    (full = true → int_in_range isize (Z.of_nat sz) ∧ dereferenceable σ l sz).

(** MiniRust's [check_ptr] of a pointer [l] with the metadata value [meta] at the pointer type
    [pt]. A box gets all the checks of a safe pointer; a shared reference gets the size bound
    and dereferenceability only if its pointee is [Freeze] ([pi_freeze]), a mutable reference
    never (MiniRust checks them for every reference); a stand-alone vtable pointer must point
    to a vtable; raw pointers and function pointers are not checked (MiniRust also checks the
    vtable in the metadata of a raw pointer). *)
Definition check_ptr (σ : state) (pt : ptr_type) (l : thin_ptr) (meta : Value) : Prop :=
  match pt with
  | PTBox pi => check_safe_ptr σ true pi l meta
  | PTRef Immutable pi => check_safe_ptr σ pi.(pi_freeze) pi l meta
  | PTRef Mutable pi => check_safe_ptr σ false pi l meta
  | PTVTablePtr => is_Some (vtable_lookup σ l)
  | PTRaw _ | PTFnPtr => True
  end.

(** MiniRust's [check_value] ([lang/representation.md]) of a value [v] decoded at [m]: the
    pointers (outside indirection) pass [check_ptr], at their metadata; the fields of a tuple
    and the payload of the variant of an enum are checked; integers, Booleans and unions need
    no check (their decoding already checks what MiniRust's [check_value] checks). *)
Fixpoint check_value (σ : state) (m : mty) (v : Value) {struct m} : Prop :=
  match m, v with
  | MPtr pt, VPtr l => check_ptr σ pt l (VTuple [])
  | MPtr pt, VWPtr l vm => check_ptr σ pt l (vmeta_val vm)
  | MTuple fs _ _, VTuple vs =>
      (fix go fs vs := match fs, vs with
        | (_, f) :: fs, w :: vs => check_value σ f w ∧ go fs vs
        | _, _ => True end) fs vs
  | MEnum vars _ _ _, VVariant t w =>
      (fix go vars i := match vars, i with
        | (vm, _, _) :: _, O => check_value σ vm w
        | _ :: vars, S i => go vars i
        | [], _ => True end) vars (Z.to_nat t)
  | _, _ => True
  end.

Lemma check_value_enum σ vars d sz al t w :
  check_value σ (MEnum vars d sz al) (VVariant t w) ↔
    match vars !! Z.to_nat t with Some (vm, _, _) => check_value σ vm w | None => True end.
Proof.
  simpl. generalize (Z.to_nat t) as i. induction vars as [|[[vm o] tg] vars IH]; intros [|i];
    simpl; [done..|]. apply IH.
Qed.

(** The number of shared references to [Freeze] pointees in a value of [m] outside
    indirection (a sum over the fields of a tuple, the maximum over the variants of an enum):
    the references whose check reads their referent, so that the check of a typed value
    needs the guard of the lifetimes of its type only if there are such references
    ([ty_check] of [typing/type.v]). *)
Fixpoint mty_nsafe (m : mty) : nat :=
  match m with
  | MPtr (PTRef Immutable pi) => if pi.(pi_freeze) then 1%nat else 0%nat
  | MTuple fs _ _ =>
      (fix go fs := match fs with [] => 0 | (_, f) :: fs => mty_nsafe f + go fs end)%nat fs
  | MEnum vars _ _ _ =>
      (fix go vars := match vars with
        | [] => 0 | (vm, _, _) :: vars => mty_nsafe vm `max` go vars end)%nat vars
  | _ => 0
  end.

Lemma check_value_tuple σ fs sz al vs :
  check_value σ (MTuple fs sz al) (VTuple vs) ↔
    ∀ i o f w, fs !! i = Some (o, f) → vs !! i = Some w → check_value σ f w.
Proof.
  simpl. revert vs. induction fs as [|[o f] fs IH]; intros [|w vs]; simpl;
    [naive_solver..|]. rewrite IH. split.
  - intros [Hw Hr] [|i] o' f' w' Hf Hv; simplify_eq/=; [done|]. by eapply Hr.
  - intros H. split; [by apply (H 0%nat o f w)|]. intros i o' f' w' ??. by apply (H (S i) o' f' w').
Qed.

Lemma mty_nsafe_tuple fs sz al :
  mty_nsafe (MTuple fs sz al) = sum_list ((λ f, mty_nsafe f.2) <$> fs).
Proof. simpl. induction fs as [|[o f] fs IH]; [done|]. by rewrite /= IH. Qed.

Lemma mty_nsafe_enum_le vars d sz al i vm o tg :
  vars !! i = Some (vm, o, tg) → (mty_nsafe vm ≤ mty_nsafe (MEnum vars d sz al))%nat.
Proof.
  simpl. revert i. induction vars as [|[[vm' o'] tg'] vars IH]; intros [|i] Hi; simplify_eq/=;
    [lia|]. etrans; [by eapply IH|lia].
Qed.

(** A value of a type without safe pointers ([mty_erase]) passes the check. *)
Lemma check_value_erase σ m v : check_value σ (mty_erase m) v.
Proof.
  revert v. induction m as [it| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
    intros v; try done.
  - destruct v; done.
  - destruct v as [| | | |vs| |]; try done. simpl. revert vs.
    induction IH as [|[o f] fs Hf _ IHfs]; intros [|w vs]; simpl; try done. split; [done|].
    apply IHfs.
  - destruct v as [| | | | |t w|]; try done. rewrite mty_erase_enum check_value_enum /vars_erase list_lookup_fmap.
    destruct (vars !! Z.to_nat t) as [[[vm o] tg]|] eqn:Hv; [|done]. simpl.
    by eapply (Forall_lookup_1 _ _ _ _ IH Hv).
Qed.

(** A raw pointer passes the check. *)
Lemma check_value_raw σ k v : check_value σ (MPtr (PTRaw k)) v.
Proof. by destruct v. Qed.

(** A value of a MiniRust type that is not a pointer, a tuple or an enum (e.g. an integer),
    or a value that is not a pointer, a tuple or a variant (e.g. the empty tuple of a
    zero-sized type at any MiniRust type) passes the check. *)
Lemma check_value_triv σ m v :
  (match m with MPtr _ | MTuple _ _ _ | MEnum _ _ _ _ => False | _ => True end ∨
   match v with VPtr _ | VWPtr _ _ | VTuple (_ :: _) | VVariant _ _ => False | _ => True end) →
  check_value σ m v.
Proof.
  intros H. destruct m as [| |pt|fs ? ?|vars ? ? ?|], v as [| | | |[|??]| |]; simpl in *;
    try done; try (by destruct H as [[]|[]]).
  by destruct fs as [|[]].
Qed.

(** A value without pointers. *)
Fixpoint val_noptr (v : Value) : bool :=
  match v with
  | VPtr _ | VWPtr _ _ => false
  | VTuple vs => forallb val_noptr vs
  | VVariant _ w => val_noptr w
  | _ => true
  end.

(** A value without pointers passes the check at any MiniRust type. *)
Lemma check_value_noptr σ m v : val_noptr v → check_value σ m v.
Proof.
  revert v. induction m as [it| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
    intros v Hv; destruct v as [| | | |vs|t w|]; simpl in *; try done.
  - clear sz al. revert vs Hv. induction IH as [|[o f] fs Hf _ IHfs]; intros [|w vs] Hv;
      simpl in *; try done.
    apply andb_True in Hv as [Hw Hvs]. split; [by apply Hf|by apply IHfs].
  - clear d sz al. generalize (Z.to_nat t) as i.
    induction IH as [|[[vm o] tg] vars Hvm _ IHv]; intros [|i]; simpl; [done|done|by apply Hvm|apply IHv].
Qed.

(** Discharges a check in every heap ([∀ σ, check_value σ m v]) of a raw pointer, an erased
    type, a value without pointers, or by [check_value_triv]. *)
Ltac solve_check_value_triv :=
  intros ?; first [apply check_value_raw|apply check_value_erase
    |apply check_value_triv; simpl; tauto|apply check_value_noptr; done].

Lemma mty_nsafe_erase m : mty_nsafe (mty_erase m) = 0%nat.
Proof.
  induction m as [it| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; try done.
  - rewrite mty_erase_tuple mty_nsafe_tuple /fields_erase -list_fmap_compose.
    induction IH as [|[o f] fs Hf _ IHfs]; [done|]. by rewrite /= Hf IHfs.
  - rewrite mty_erase_enum /= /vars_erase. induction IH as [|[[vm o] tg] vars Hf _ IHv]; [done|].
    simpl in *. by rewrite Hf IHv.
Qed.

(** The check of the result [v] of a unary operator [op] in the state [σ]: a transmutation
    to [m2] checks its result at [m2] (MiniRust's [transmute] runs [check_value]); the other
    unary operators need no check. *)
Definition un_op_check (σ : state) (op : un_op) (v : Value) : Prop :=
  match op with TransmuteOp _ m2 => check_value σ m2 v | _ => True end.

(** The divisibility of integers is decidable ([AlignedOp]). *)
Global Instance Z_divide_dec : RelDecision Z.divide := Znumtheory.Zdivide_dec.

Inductive bin_op_eval (σ : state) : bin_op → Value → Value → Value → Prop :=
| BinOpMult z1 z2 :
    bin_op_eval σ MultOp (VInt z1) (VInt z2) (VInt (z1 * z2))
| BinOpInt op it z1 z2 r :
    int_bin_op_eval op it z1 z2 = Some r →
    bin_op_eval σ (IntOp op it) (VInt z1) (VInt z2) (VInt (int_wrap it r))
| BinOpIntOvf op it z1 z2 :
    bin_op_eval σ (IntOvfOp op it) (VInt z1) (VInt z2) (int_overflow_result op it z1 z2)
| BinOpOrd op o v1 v2 c :
    bin_op_ord op = Some o → val_cmp v1 v2 = Some c →
    bin_op_eval σ op v1 v2 (ord_result o c)
| BinOpOffset l z :
    bin_op_eval σ OffsetOp (VPtr l) (VInt z) (VPtr $ l +ₗ z)
| BinOpOffsetInb l z :
    signed_deref (thin_ptr_alive σ) l z →
    bin_op_eval σ OffsetInbOp (VPtr l) (VInt z) (VPtr $ l +ₗ z)
(* [PtrOffsetFrom]: with [inbounds], the range between the pointers is in the allocation of
   both (so they are in the same block, unless the distance is 0, since allocations are
   disjoint) and the distance is an [isize] (MiniRust's allocations are smaller than
   [isize::MAX]). *)
| BinOpOffsetFrom (inb nonneg : bool) l1 l2 :
    (inb = true → int_in_range isize (ptr_distance inb l1 l2) ∧
      signed_deref (thin_ptr_alive σ) l1 (- ptr_distance inb l1 l2) ∧
      signed_deref (thin_ptr_alive σ) l2 (ptr_distance inb l1 l2)) →
    (nonneg = true → 0 ≤ ptr_distance inb l1 l2) →
    bin_op_eval σ (OffsetFromOp inb nonneg) (VPtr l1) (VPtr l2) (VInt (ptr_distance inb l1 l2))
| BinOpAligned l a :
    bin_op_eval σ AlignedOp (VPtr l) (VInt a) (VBool (bool_decide (a | l.2)%Z))
| BinOpWide pt l m vm :
    val_vmeta m = Some vm → check_value σ (MPtr pt) (VWPtr l vm) →
    bin_op_eval σ (ConstructWideOp pt) (VPtr l) m (VWPtr l vm).

(** The unit value: the result of the instructions without a result. *)
Notation unitV := (VTuple []) (only parsing).

Notation stuck_term := (App (MLit (VInt 0)) []).

(** Memory ranges, for the MiniRust layer. *)
Definition ls_inc (ls : lock_state) : lock_state :=
  match ls with RSt n => RSt (S n) | WSt => WSt end.
Definition ls_dec (ls : lock_state) : lock_state :=
  match ls with RSt n => RSt (pred n) | WSt => WSt end.
Definition is_reading (ls : lock_state) : Prop := ∃ n, ls = RSt n.
Definition is_reading_S (ls : lock_state) : Prop := ∃ n, ls = RSt (S n).

(** The bytes at [l], [l +ₗ 1], ... are [bs], and their lock states satisfy [P]. *)
Fixpoint mem_range (P : lock_state → Prop) (σ : state') (l : thin_ptr) (bs : list abyte) : Prop :=
  match bs with
  | [] => True
  | b :: bs => (∃ ls, σ !! l = Some (ls, b) ∧ P ls) ∧ mem_range P σ (l +ₗ 1) bs
  end.

(** Change the lock states of the [n] bytes at [l] with [f]. *)
Fixpoint mem_alter (f : lock_state → lock_state) (l : thin_ptr) (n : nat) (σ : state') : state' :=
  match n with
  | O => σ
  | S n => alter (λ p, (f p.1, p.2)) l (mem_alter f (l +ₗ 1) n σ)
  end.

(** Write the bytes [bs] at [l], with lock state [RSt 0]. *)
Fixpoint mem_write (l : thin_ptr) (bs : list abyte) (σ : state') : state' :=
  match bs with
  | [] => σ
  | b :: bs => <[l:=(RSt 0, b)]>(mem_write (l +ₗ 1) bs σ)
  end.

(** The expression that runs the discriminator [d] of an enum at [l] (MiniRust's
    [GetDiscriminant], see [GetDiscrS]). Each branch is a non-atomic typed load of its
    integer at the in-bounds offset of the branch ([OffsetInbOp], MiniRust's
    [ptr_offset_inbounds]), bound to ["z"], followed by the tests of the ranges of its
    children, in order; [DInvalid] is stuck. So only the bytes of the branches on the path are
    read. *)
Definition discr_test (lo hi : Z) : expr :=
  Case (BinOp LeOp (MLit (VInt lo)) (Var "z"))
    [MLit (VBool false); BinOp LeOp (Var "z") (MLit (VInt (hi - 1)))].

Fixpoint discr_expr (d : discr) (l : thin_ptr) : expr :=
  match d with
  | DKnown t => MLit (VInt t)
  | DInvalid => Case (MLit (VInt (-1))) []
  | DBranch offset it fb ch =>
      App (Rec BAnon [BNamed "z"]
        ((fix go ch := match ch with
          | [] => discr_expr fb l
          | ((lo, hi), c) :: ch => Case (discr_test lo hi) [go ch; discr_expr c l]
          end) ch))
        [Load Na1Ord (MInt it) (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt (Z.of_nat offset))))]
  end.

Inductive head_step : expr → state → list Empty_set → expr → state → list expr → Prop :=
| BinOpS op l1 l2 l' σ :
    bin_op_eval σ op l1 l2 l' →
    head_step (BinOp op (MLit l1) (MLit l2)) σ [] (MLit l') σ []
| NdIntS z σ :
    head_step NdInt σ [] (MLit (VInt z)) σ []
| BetaS f xl e e' el σ:
    Forall (λ ei, is_Some (to_val ei)) el →
    Closed (f :b: xl +b+ []) e →
    subst_l (f::xl) (Rec f xl e :: el) e = Some e' →
    head_step (App (Rec f xl e) el) σ [] e' σ []
| AllocS n a l σ :
    0 < n → int_in_range isize n → is_pow2 (Z.to_nat a) → 0 < a → alloc_ok σ n a l →
    head_step (Alloc (MLit $ VInt n) (MLit $ VInt a)) σ
              []
              (MLit $ VPtr l)
              (State (init_mem l (Z.to_nat n) σ.(st_mem)) σ.(st_lock) σ.(st_fns)
                (<[l.1 := Z.to_nat a]> σ.(st_align)))
              []
(** An allocation for which there is no free valid range of [n] addresses aligned to [a]
    (MiniRust's "out of memory") does not return. *)
| AllocOomS n a σ :
    0 < n → int_in_range isize n → is_pow2 (Z.to_nat a) → 0 < a → (¬ ∃ l, alloc_ok σ n a l) →
    head_step (Alloc (MLit $ VInt n) (MLit $ VInt a)) σ
              []
              (Alloc (MLit $ VInt n) (MLit $ VInt a)) σ
              []
(** [Free n a l] deallocates the [n] bytes of the block at [l], allocated with alignment [a]
    (MiniRust's [deallocate(ptr, size, align)]: [l] is the start of the allocation, which
    has the size [n] and was made with the alignment [a]). *)
| FreeS n a l σ :
    0 < n → is_pow2 (Z.to_nat a) → 0 < a → σ.(st_align) !! l.1 = Some (Z.to_nat a) →
    (∀ m, is_Some (σ.(st_mem) !! (l +ₗ m)) ↔ 0 ≤ m < n) →
    head_step (Free (MLit $ VInt n) (MLit $ VInt a) (MLit $ VPtr l)) σ
              []
              (MLit unitV) (free_mem l (Z.to_nat n) $σ σ)
              []
| GlobalLockS σ:
    head_step (GlobalLock) σ
              []
              (MLit (VBool σ.(st_lock))) (State σ.(st_mem) true σ.(st_fns) σ.(st_align))
              []
| GlobalUnlockS σ:
    σ.(st_lock) = true →
    head_step (GlobalUnlock) σ
              []
              (MLit unitV) (State σ.(st_mem) false σ.(st_fns) σ.(st_align))
              []
| CaseS i el e σ :
    0 ≤ i →
    el !! (Z.to_nat i) = Some e →
    head_step (Case (MLit $ VInt i) el) σ [] e σ []
| IfS (b : bool) (el : list expr) e σ :
    el !! (if b then 1 else 0)%nat = Some e →
    head_step (Case (MLit $ VBool b) el) σ [] e σ []
| ForkS e σ:
    head_step (Fork e) σ [] (MLit unitV) σ [e]
(** Typed loads and stores of any size, with a two-phase race detection (as in
    lambda-Rust), over the whole byte range, at aligned locations. A typed load checks the
    loaded value in the current heap ([check_value]); it is stuck if the check fails. *)
| LoadScS l m bs v σ :
    thin_ptr_aligned l (mty_align m) →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v →
    check_value σ m v →
    head_step (Load ScOrd m (MLit $ VPtr l)) σ [] (MLit v) σ []
| LoadNa1S l m bs σ :
    thin_ptr_aligned l (mty_align m) →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Load Na1Ord m (MLit $ VPtr l)) σ
              []
              (Load Na2Ord m (MLit $ VPtr l)) (State (mem_alter ls_inc l (mty_size m) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| LoadNa2S l m bs v σ :
    thin_ptr_aligned l (mty_align m) →
    mem_range is_reading_S σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v →
    check_value σ m v →
    head_step (Load Na2Ord m (MLit $ VPtr l)) σ
              []
              (MLit v) (State (mem_alter ls_dec l (mty_size m) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| StoreScS l m e v bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e = Some (MLitV v) → val_wf m v →
    mem_range (.= RSt 0) σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Store ScOrd m (MLit $ VPtr l) e) σ
              []
              (MLit unitV) (State (mem_write l (encode_value m v) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| StoreNa1S l m e v bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e = Some (MLitV v) → val_wf m v →
    mem_range (.= RSt 0) σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Store Na1Ord m (MLit $ VPtr l) e) σ
              []
              (Store Na2Ord m (MLit $ VPtr l) e) (State (mem_alter (λ _, WSt) l (mty_size m) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| StoreNa2S l m e v bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e = Some (MLitV v) → val_wf m v →
    mem_range (.= WSt) σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Store Na2Ord m (MLit $ VPtr l) e) σ
              []
              (MLit unitV) (State (mem_write l (encode_value m v) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
(** [MemCopy Na1Ord m l1 l2] copies the [mty_size m] bytes at [l2] to [l1], verbatim
    (Rust's [copy_nonoverlapping::<T>(l2, l1, 1)]: both locations aligned to
    [mty_align m]). It is non-atomic: it reads [l2] and writes [l1] in two phases.
    Overlapping ranges get stuck in the second phase. The copy is untyped (MIR's
    [CopyNonOverlapping]): the bytes are not checked at [m], which only gives the size and
    the alignment. *)
| MemCopyNa1S l1 l2 m bs1 bs2 σ :
    thin_ptr_aligned l1 (mty_align m) → thin_ptr_aligned l2 (mty_align m) →
    mem_range (.= RSt 0) σ.(st_mem) l1 bs1 → length bs1 = mty_size m →
    mem_range is_reading σ.(st_mem) l2 bs2 → length bs2 = mty_size m →
    head_step (MemCopy Na1Ord m (MLit $ VPtr l1) (MLit $ VPtr l2)) σ
              []
              (MemCopy Na2Ord m (MLit $ VPtr l1) (MLit $ VPtr l2))
              (State (mem_alter (λ _, WSt) l1 (mty_size m) (mem_alter ls_inc l2 (mty_size m) σ.(st_mem)))
                 σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| MemCopyNa2S l1 l2 m bs1 bs2 σ :
    thin_ptr_aligned l1 (mty_align m) → thin_ptr_aligned l2 (mty_align m) →
    mem_range (.= WSt) σ.(st_mem) l1 bs1 → length bs1 = mty_size m →
    mem_range is_reading_S σ.(st_mem) l2 bs2 → length bs2 = mty_size m →
    head_step (MemCopy Na2Ord m (MLit $ VPtr l1) (MLit $ VPtr l2)) σ
              []
              (MLit unitV)
              (State (mem_write l1 bs2 (mem_alter ls_dec l2 (mty_size m) σ.(st_mem))) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
(** [GetDiscr m l] reads the discriminant of the enum of type [m] at [l], which must be
    aligned to the enum (as MiniRust's [GetDiscriminant], also for a discriminator without
    reads). *)
| GetDiscrS vars d sz al l σ :
    thin_ptr_aligned l al →
    head_step (GetDiscr (MEnum vars d sz al) (MLit $ VPtr l)) σ [] (discr_expr d l) σ []
(** MiniRust's unary operators ([un_op_eval] of [minirust_ops.v]) *)
| UnOpS op v v' σ :
    un_op_eval op v = Some v' → un_op_check σ op v' →
    head_step (UnOp op (MLit v)) σ [] (MLit v') σ []
(** MiniRust layer: values *)
| MkTupleS el vs σ :
    Forall2 (λ e v, to_val e = Some (MLitV v)) el vs →
    head_step (MkTuple el) σ [] (MLit (VTuple vs)) σ []
| ProjS i vs v σ :
    vs !! i = Some v →
    head_step (Proj i (MLit (VTuple vs))) σ [] (MLit v) σ []
| MkVariantS t v σ :
    head_step (MkVariant t (MLit v)) σ [] (MLit (VVariant t v)) σ []
(** MiniRust's [ValueExpr::Union] ([step/expressions.md]): the encoding of the value of
    field [i] at its offset over [Uninit], decoded at the union type (its chunks). *)
| MkUnionS fs chs sz al i o fm v σ :
    fs !! i = Some (o, fm) → val_wf fm v →
    head_step (MkUnion (MUnion fs chs sz al) i (MLit v)) σ []
      (MLit (VUnion (union_chunks chs (list_inserts o (encode_value fm v) (replicate sz Uninit))))) σ []
| VariantTagS t v σ :
    head_step (VariantTag (MLit (VVariant t v))) σ [] (MLit (VInt t)) σ []
| VariantDataS t v σ :
    head_step (VariantData (MLit (VVariant t v))) σ [] (MLit v) σ []
(** A typed compare-and-exchange [MCAS m l e1 e2]. It compares the value
    decoded at [m] from the bytes at [l] with the expected value [e1] (by equality of
    [Value]s, for any [m]; padding is not compared), and if they are equal, writes the
    encoding of the new value [e2]. It is atomic (sequentially consistent). As for the
    [CAS] of lambda-Rust, a failing [MCAS] is a read; a succeeding one is a write, which
    detects concurrent non-atomic reads by reducing to a stuck term (a succeeding and a
    failing [MCAS] are not mutually exclusive, so the racy case has to reduce explicitly
    to a stuck term). *)
| MCasFailS l m e1 v1 e2 v2 bs v σ :
    thin_ptr_aligned l (mty_align m) → to_val e1 = Some (MLitV v1) → to_val e2 = Some (MLitV v2) →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v →
    check_value σ m v → v ≠ v1 →
    head_step (MCAS m (MLit $ VPtr l) e1 e2) σ [] (MLit (VBool false)) σ []
| MCasSucS l m e1 v1 e2 v2 bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e1 = Some (MLitV v1) → to_val e2 = Some (MLitV v2) → val_wf m v2 →
    mem_range (.= RSt 0) σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v1 →
    check_value σ m v1 →
    head_step (MCAS m (MLit $ VPtr l) e1 e2) σ
              []
              (MLit (VBool true)) (State (mem_write l (encode_value m v2) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| MCasStuckS l m e1 v1 e2 v2 bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e1 = Some (MLitV v1) → to_val e2 = Some (MLitV v2) → val_wf m v2 →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v1 →
    check_value σ m v1 → ¬ mem_range (.= RSt 0) σ.(st_mem) l bs →
    head_step (MCAS m (MLit $ VPtr l) e1 e2) σ [] stuck_term σ []
(** [FnAlloc (Rec f xl e)] ([&ᶠ]) makes a new function allocation of the closure: an unused
    block, at an address available for functions ([fn_addr_ok]). *)
| FnAllocS f xl e (H : Closed (f :b: xl +b+ []) e) b a σ :
    block_unused σ b → fn_addr_ok σ a →
    head_step (FnAlloc (Rec f xl e)) σ [] (MLit (VPtr (b, a)))
      (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEFn (@RecV f xl e H))]> σ.(st_fns)) σ.(st_align)) []
(** If there is no address for a function ("out of memory"), [FnAlloc] does not return. *)
| FnAllocOomS f xl e σ :
    Closed (f :b: xl +b+ []) e → (¬ ∃ a, fn_addr_ok σ a) →
    head_step (FnAlloc (Rec f xl e)) σ [] (FnAlloc (Rec f xl e)) σ []
(** [FnLoad #l] ([*ᶠ]) is the closure of the function allocation at [l]: the block and the
    address must both match (MiniRust's [fn_from_ptr]); otherwise it is stuck (UB). *)
| FnLoadS l f σ :
    σ.(st_fns) !! l.1 = Some (l.2, FEFn f) →
    head_step (FnLoad (MLit (VPtr l))) σ [] (of_val f) σ []
(** [VtableAlloc sz al (MkTuple ms)] makes a new vtable of the size [sz], the alignment [al] and
    the method pointers [ms] (MiniRust's vtables of a well-formed program: the alignment is a
    power of two that divides the size), as [FnAlloc]: in an unused block, at an address
    available for functions (MiniRust's zero-sized allocations of [AllocationKind::VTable]). *)
| VtableAllocS sz al ms b a σ :
    is_pow2 al → Nat.divide al sz → block_unused σ b → fn_addr_ok σ a →
    head_step (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ [] (MLit (VPtr (b, a)))
      (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEVtable (VTable sz al ms))]> σ.(st_fns)) σ.(st_align)) []
(** If there is no address for a vtable ("out of memory"), [VtableAlloc] does not return. *)
| VtableAllocOomS sz al ms σ :
    is_pow2 al → Nat.divide al sz → (¬ ∃ a, fn_addr_ok σ a) →
    head_step (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ []
      (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ []
(** The unary operators that read a vtable ([vtable_op_eval]): the vtable at the exact pointer
    (block and address, MiniRust's [vtable_from_ptr]); otherwise they are stuck (UB). *)
| UnOpVtableS op v v' σ :
    vtable_op_eval (vtable_lookup σ) op v = Some v' →
    head_step (UnOp op (MLit v)) σ [] (MLit v') σ []
(** [Abort] (MiniRust's [Abort] intrinsic) stops the machine. A thread at [Abort] steps to
    itself without changing the state, so that it is never stuck (it is not UB); the machine
    ([machine_step] of [adequacy.v]) takes no step from a configuration with a thread at
    [Abort] ([aborted_cfg]): it is a final configuration. *)
| AbortS σ :
    head_step Abort σ [] Abort σ []
    .

(** Basic properties about the language *)
Lemma to_of_val v : to_val (of_val v) = Some v.
Proof.
  by induction v; simplify_option_eq; repeat f_equal; try apply (proof_irrel _).
Qed.

Lemma of_to_val e v : to_val e = Some v → of_val v = e.
Proof.
  revert v; induction e; intros w ?; simplify_option_eq; auto with f_equal.
Qed.

Global Instance of_val_inj : Inj (=) (=) of_val.
Proof. by intros ?? Hv; apply (inj Some); rewrite -!to_of_val Hv. Qed.

Global Instance fill_item_inj Ki : Inj (=) (=) (fill_item Ki).
Proof. destruct Ki; intros ???; simplify_eq/=; auto with f_equal. Qed.

Lemma fill_item_val Ki e :
  is_Some (to_val (fill_item Ki e)) → is_Some (to_val e).
Proof. intros [v ?]. destruct Ki; simplify_option_eq; eauto. Qed.

Lemma val_stuck e1 σ1 κ e2 σ2 ef :
  head_step e1 σ1 κ e2 σ2 ef → to_val e1 = None.
Proof. destruct 1; naive_solver. Qed.

Lemma head_ctx_step_val Ki e σ1 κ e2 σ2 ef :
  head_step (fill_item Ki e) σ1 κ e2 σ2 ef → is_Some (to_val e).
Proof.
  destruct Ki; [..|by inversion 1; simpl; destruct (decide _)| |];
    inversion_clear 1; decompose_Forall_hyps; simplify_option_eq; by eauto.
Qed.

Lemma list_expr_val_eq_inv vl1 vl2 e1 e2 el1 el2 :
  to_val e1 = None → to_val e2 = None →
  map of_val vl1 ++ e1 :: el1 = map of_val vl2 ++ e2 :: el2 →
  vl1 = vl2 ∧ el1 = el2.
Proof.
  revert vl2; induction vl1; destruct vl2; intros H1 H2; inversion 1.
  - done.
  - subst. by rewrite to_of_val in H1.
  - subst. by rewrite to_of_val in H2.
  - destruct (IHvl1 vl2); auto. split; f_equal; auto. by apply (inj of_val).
Qed.

Lemma fill_item_no_val_inj Ki1 Ki2 e1 e2 :
  to_val e1 = None → to_val e2 = None →
  fill_item Ki1 e1 = fill_item Ki2 e2 → Ki1 = Ki2.
Proof.
  destruct Ki1 as [ | | |w1 wl1 el1 | | | | | | | | | | | |wl1 el1 | | | | | | | | | | | | |],
           Ki2 as [ | | |w2 wl2 el2 | | | | | | | | | | | |wl2 el2 | | | | | | | | | | | | |];
  intros He1 He2 EQ; try discriminate; simplify_eq/=;
    repeat match goal with
    | H : to_val (of_val _) = None |- _ => by rewrite to_of_val in H
    end; auto.
  all: destruct (list_expr_val_eq_inv wl1 wl2 e1 e2 el1 el2); auto; congruence.
Qed.

Lemma shift_thin_ptr_assoc l n n' : l +ₗ n +ₗ n' = l +ₗ (n + n').
Proof. rewrite /shift_thin_ptr /=. f_equal. lia. Qed.
Lemma shift_thin_ptr_0 l : l +ₗ 0 = l.
Proof. destruct l as [b o]. rewrite /shift_thin_ptr /=. f_equal. lia. Qed.

Lemma shift_thin_ptr_assoc_nat l (n n' : nat) : l +ₗ n +ₗ n' = l +ₗ (n + n')%nat.
Proof. rewrite /shift_thin_ptr /=. f_equal. lia. Qed.
Lemma shift_thin_ptr_0_nat l : l +ₗ 0%nat = l.
Proof. destruct l as [b o]. rewrite /shift_thin_ptr /=. f_equal. lia. Qed.

Global Instance shift_thin_ptr_inj l : Inj (=) (=) (shift_thin_ptr l).
Proof. destruct l as [b o]; intros n n' [= ?]; lia. Qed.

Lemma shift_thin_ptr_block l n : (l +ₗ n).1 = l.1.
Proof. done. Qed.

Lemma lookup_init_mem σ (l l' : thin_ptr) (n : nat) :
  l.1 = l'.1 → l.2 ≤ l'.2 < l.2 + n →
  init_mem l n σ !! l' = Some (RSt 0, Uninit).
Proof.
  intros ?. destruct l' as [? l']; simplify_eq/=.
  revert l. induction n as [|n IH]=> /= l Hl; [lia|].
  assert (l' = l.2 ∨ l.2 + 1 ≤ l') as [->|?] by lia.
  { by rewrite -surjective_pairing lookup_insert. }
  rewrite lookup_insert_ne; last by destruct l; intros ?; simplify_eq/=; lia.
  rewrite -(shift_thin_ptr_block l 1) IH /=; last lia. done.
Qed.

Lemma lookup_init_mem_ne σ (l l' : thin_ptr) (n : nat) :
  l.1 ≠ l'.1 ∨ l'.2 < l.2 ∨ l.2 + n ≤ l'.2 →
  init_mem l n σ !! l' = σ !! l'.
Proof.
  revert l. induction n as [|n IH]=> /= l Hl; auto.
  rewrite -(IH (l +ₗ 1)); last (simpl; intuition lia).
  apply lookup_insert_ne. intros ->; intuition lia.
Qed.

(** Memory ranges *)
Lemma shift_thin_ptr_S l (i : nat) : l +ₗ S i = l +ₗ 1 +ₗ i.
Proof. rewrite shift_thin_ptr_assoc. f_equal. lia. Qed.

Lemma shift_thin_ptr_ne_S l (i : nat) : l ≠ l +ₗ 1 +ₗ i.
Proof. rewrite shift_thin_ptr_assoc. destruct l as [b o]. intros [=]. lia. Qed.

Lemma thin_ptr_range_dec (l : thin_ptr) (n : nat) (l' : thin_ptr) :
  {i : nat | (i < n)%nat ∧ l' = l +ₗ i} + (∀ i : nat, (i < n)%nat → l' ≠ l +ₗ i).
Proof.
  destruct l as [b o], l' as [b' o'].
  destruct (decide (b' = b ∧ o ≤ o' < o + n)) as [[-> Ho]|Hn].
  - left. exists (Z.to_nat (o' - o)). split; [lia|]. rewrite /shift_thin_ptr /=. f_equal. lia.
  - right. intros i Hi [= -> ->]. apply Hn. split; [done|lia].
Qed.

Lemma mem_range_det P Q σ l bs bs' :
  mem_range P σ l bs → mem_range Q σ l bs' → length bs = length bs' → bs = bs'.
Proof.
  revert l bs'. induction bs as [|b bs IH]; intros l [|b' bs'] H H' Hlen; try done.
  destruct H as [(ls&Hl&_) H], H' as [(ls'&Hl'&_) H'].
  simpl in Hlen. rewrite Hl in Hl'. simplify_eq. f_equal. eapply IH; [done..|lia].
Qed.

Lemma lookup_mem_alter_out f l n σ l' :
  (∀ i : nat, (i < n)%nat → l' ≠ l +ₗ i) → mem_alter f l n σ !! l' = σ !! l'.
Proof.
  revert l. induction n as [|n IH]; intros l Hl'; simpl; [done|].
  rewrite lookup_alter_ne; last first.
  { intros ->. apply (Hl' 0%nat); [lia|]. by rewrite shift_thin_ptr_0. }
  apply IH. intros i ?. rewrite -shift_thin_ptr_S. apply Hl'. lia.
Qed.

Lemma lookup_mem_alter_in f l n σ (i : nat) :
  (i < n)%nat → mem_alter f l n σ !! (l +ₗ i) = (λ p, (f p.1, p.2)) <$> σ !! (l +ₗ i).
Proof.
  revert l i. induction n as [|n IH]; intros l i Hi; simpl; [lia|].
  destruct i as [|i].
  - rewrite shift_thin_ptr_0 lookup_alter lookup_mem_alter_out //.
    intros j _. apply shift_thin_ptr_ne_S.
  - rewrite shift_thin_ptr_S lookup_alter_ne; [|apply shift_thin_ptr_ne_S]. apply IH. lia.
Qed.

Lemma lookup_mem_write_out l bs σ l' :
  (∀ i : nat, (i < length bs)%nat → l' ≠ l +ₗ i) → mem_write l bs σ !! l' = σ !! l'.
Proof.
  revert l. induction bs as [|b bs IH]; intros l Hl'; simpl; [done|].
  rewrite lookup_insert_ne; last first.
  { intros ->. apply (Hl' 0%nat); [simpl; lia|]. by rewrite shift_thin_ptr_0. }
  apply IH. intros i ?. rewrite -shift_thin_ptr_S. apply Hl'. simpl. lia.
Qed.

Lemma lookup_mem_write_in l bs σ (i : nat) b :
  bs !! i = Some b → mem_write l bs σ !! (l +ₗ i) = Some (RSt 0, b).
Proof.
  revert l i. induction bs as [|b' bs IH]; intros l i Hi; simpl; [done|].
  destruct i as [|i]; simplify_eq/=.
  - by rewrite shift_thin_ptr_0 lookup_insert.
  - rewrite shift_thin_ptr_S lookup_insert_ne; [|apply shift_thin_ptr_ne_S]. by apply IH.
Qed.

Lemma mem_range_lookup P σ l bs :
  mem_range P σ l bs ↔
  ∀ (i : nat) b, bs !! i = Some b → ∃ ls, σ !! (l +ₗ i) = Some (ls, b) ∧ P ls.
Proof.
  revert l. induction bs as [|b bs IH]; intros l; simpl; [naive_solver|].
  rewrite IH. split.
  - intros [Hb Hbs] [|i] b'; simpl.
    + intros [= <-]. by rewrite shift_thin_ptr_0.
    + intros Hi. rewrite shift_thin_ptr_S. by apply Hbs.
  - intros H. split.
    + rewrite -(shift_thin_ptr_0_nat l). by apply (H 0%nat).
    + intros i b' Hi. rewrite -shift_thin_ptr_S. by apply (H (S i)).
Qed.

Lemma mem_range_lookup_1 P σ l bs (i : nat) :
  mem_range P σ l bs → (i < length bs)%nat →
  ∃ ls b, σ !! (l +ₗ i) = Some (ls, b) ∧ P ls ∧ bs !! i = Some b.
Proof.
  rewrite mem_range_lookup. intros H Hi.
  destruct (lookup_lt_is_Some_2 bs i Hi) as [b Hb].
  destruct (H i b Hb) as (ls & ? & ?). eauto.
Qed.

Lemma mem_range_impl (P Q : lock_state → Prop) σ l bs :
  (∀ ls, P ls → Q ls) → mem_range P σ l bs → mem_range Q σ l bs.
Proof.
  rewrite !mem_range_lookup. intros HPQ H i b Hb.
  destruct (H i b Hb) as (ls & ? & ?). eauto.
Qed.

Lemma is_Some_mem_alter f l n σ l' : is_Some (mem_alter f l n σ !! l') ↔ is_Some (σ !! l').
Proof.
  revert l. induction n as [|n IH]; intros l; simpl; [done|].
  by rewrite lookup_alter_is_Some IH.
Qed.

(** A block that is used neither by the byte heap nor by the function heap. *)
Definition fresh_block (σ : state) : block :=
  let loclst : list thin_ptr := elements (dom σ.(st_mem) : gset thin_ptr) in
  let blockset : gset block := foldr (λ l, ({[l.1]} ∪.)) ∅ loclst in
  fresh ({[no_provenance]} ∪ blockset ∪ dom σ.(st_fns) ∪ dom σ.(st_align)).

Lemma is_fresh_block σ i : σ.(st_mem) !! (fresh_block σ,i) = None.
Proof.
  assert (∀ (l : thin_ptr) ls (X : gset block),
    l ∈ ls → l.1 ∈ foldr (λ l, ({[l.1]} ∪.)) X ls) as help.
  { induction 1; set_solver. }
  rewrite /fresh_block /shift_thin_ptr /= -(not_elem_of_dom (D := gset thin_ptr)) -elem_of_elements.
  set Y := foldr _ _ _. move=> /(help _ _ ∅) /= Hin.
  apply (is_fresh ({[no_provenance]} ∪ Y ∪ dom σ.(st_fns) ∪ dom σ.(st_align))). set_solver.
Qed.

Lemma fresh_block_fns σ : σ.(st_fns) !! fresh_block σ = None.
Proof.
  apply not_elem_of_dom. rewrite /fresh_block. set X := (_ ∪ dom σ.(st_align) : gset block).
  intros Hin. apply (is_fresh X). set_solver.
Qed.

Lemma fresh_block_align σ : σ.(st_align) !! fresh_block σ = None.
Proof.
  apply not_elem_of_dom. rewrite /fresh_block. set X := (_ ∪ dom σ.(st_align) : gset block).
  intros Hin. apply (is_fresh X). set_solver.
Qed.

Lemma fresh_block_ne σ : fresh_block σ ≠ no_provenance.
Proof.
  rewrite /fresh_block. set X := ({[no_provenance]} ∪ _ ∪ _ ∪ _ : gset block). intros Heq.
  apply (is_fresh X). rewrite Heq. set_solver.
Qed.

Lemma fresh_block_unused σ : block_unused σ (fresh_block σ).
Proof. split_and!; [apply fresh_block_ne|apply is_fresh_block|apply fresh_block_fns]. Qed.

(** A possible allocation can be made in a fresh block, at the same address. *)
Lemma alloc_fresh_ok σ n al l : alloc_ok σ n al l → alloc_ok σ n al (fresh_block σ, l.2).
Proof.
  intros (_ & _ & _ & Hal & Hv & Hf & Hff & _).
  split_and!; [apply fresh_block_ne| |apply fresh_block_fns|done|done|done|done|apply fresh_block_align].
  intros m. apply is_fresh_block.
Qed.

(** Whether an allocation is possible is decidable: it is a bounded existential over the
    valid addresses. *)
Lemma addr_free_alt σ a n :
  addr_free σ a n ↔ Forall (λ k : thin_ptr, ¬ (a ≤ k.2 < a + Z.of_nat n)) (elements (dom σ : gset thin_ptr)).
Proof.
  rewrite Forall_forall. split.
  - intros Hf [b i] Hk Hi. rewrite elem_of_elements elem_of_dom Hf // in Hk. by destruct Hk.
  - intros H b i Hi. rewrite -(not_elem_of_dom (D := gset thin_ptr)) -elem_of_elements.
    intros Hk. by apply (H _ Hk).
Qed.

Global Instance addr_free_dec σ a n : Decision (addr_free σ a n).
Proof.
  destruct (decide (Forall (λ k : thin_ptr, ¬ (a ≤ k.2 < a + Z.of_nat n))
    (elements (dom σ : gset thin_ptr)))) as [H|H]; [left|right]; by rewrite addr_free_alt.
Defined.

Lemma fn_addrs_free_alt σ a n :
  fn_addrs_free σ a n ↔ map_Forall (λ _ af, ¬ (a ≤ af.1 < a + Z.of_nat n)) σ.(st_fns).
Proof.
  split.
  - intros H b [a' f] Hb. by apply (H b a' f).
  - intros H b a' f Hb. by apply (H b (a', f)).
Qed.

Global Instance fn_addrs_free_dec σ a n : Decision (fn_addrs_free σ a n).
Proof.
  destruct (decide (map_Forall (λ _ af, ¬ (a ≤ af.1 < a + Z.of_nat n)) σ.(st_fns)))
    as [H|H]; [left|right]; by rewrite fn_addrs_free_alt.
Defined.

Global Instance alloc_ok_dec σ n al : Decision (∃ l, alloc_ok σ n al l).
Proof.
  set P := λ a, thin_ptr_aligned (fresh_block σ, a) (Z.to_nat al) ∧
    ptr_valid_range (fresh_block σ, a) (Z.to_nat n) ∧ addr_free σ.(st_mem) a (Z.to_nat n) ∧
    fn_addrs_free σ a (Z.to_nat n).
  have HP : (∃ l, alloc_ok σ n al l) ↔ ∃ a, a ∈ seqZ 1 (int_modulus usize - 1) ∧ P a.
  { split.
    - intros [l Hl]. apply alloc_fresh_ok in Hl as (_ & _ & _ & ? & Hv & ? & ? & _). exists l.2.
      split; [|done]. apply elem_of_seqZ. move: Hv. rewrite /ptr_valid_range /=. lia.
    - intros (a & _ & ? & ? & ? & ?). exists (fresh_block σ, a).
      split_and!; [apply fresh_block_ne| |apply fresh_block_fns|done..|apply fresh_block_align].
      intros m. apply is_fresh_block. }
  have ? : ∀ a, Decision (P a).
  { intros a. rewrite /P /thin_ptr_aligned. apply and_dec; [apply Znumtheory.Zdivide_dec|apply _]. }
  destruct (decide (Exists P (seqZ 1 (int_modulus usize - 1)))) as [H|H];
    [left|right]; rewrite HP -Exists_exists //.
Defined.

(** Whether there is an address for a function allocation is decidable: a bounded
    existential over the valid addresses. *)
Global Instance fn_addr_ok_dec σ : Decision (∃ a, fn_addr_ok σ a).
Proof.
  have Halt : ∀ a, fn_addr_ok σ a ↔
    ptr_valid (no_provenance, a) ∧ addr_free σ.(st_mem) a 1 ∧ fn_addrs_free σ a 1.
  { intros a. rewrite /fn_addr_ok /addr_free /fn_addrs_free. split.
    - intros (? & Hm & Hf). split_and!; [done| |].
      + intros b i Hi. apply eq_None_not_Some. intros Hs. apply (Hm b i Hs). lia.
      + intros b a' f Hb ?. apply (Hf b a' f Hb). lia.
    - intros (? & Hm & Hf). split_and!; [done| |].
      + intros b i Hs Heq. rewrite Hm in Hs; [by destruct Hs|lia].
      + intros b a' f Hb Heq. apply (Hf b a' f Hb). lia. }
  set P := λ a, ptr_valid (no_provenance, a) ∧ addr_free σ.(st_mem) a 1 ∧ fn_addrs_free σ a 1.
  have HP : (∃ a, fn_addr_ok σ a) ↔ ∃ a, a ∈ seqZ 1 (int_modulus usize - 1) ∧ P a.
  { split.
    - intros [a Ha]. exists a. split; [|by apply Halt]. apply elem_of_seqZ.
      destruct Ha as [Hv _]. move: Hv. rewrite /ptr_valid /ptr_valid_range /=. lia.
    - intros (a & _ & Ha). exists a. by apply Halt. }
  have ? : ∀ a, Decision (P a). { intros a. rewrite /P /ptr_valid. apply _. }
  destruct (decide (Exists P (seqZ 1 (int_modulus usize - 1)))) as [H|H];
    [left|right]; rewrite HP -Exists_exists //.
Defined.

Lemma lookup_free_mem_ne σ l l' n : l.1 ≠ l'.1 → free_mem l n σ !! l' = σ !! l'.
Proof.
  revert l. induction n as [|n IH]=> l ? //=.
  rewrite lookup_delete_ne; last congruence.
  apply IH. by rewrite shift_thin_ptr_block.
Qed.

Lemma lookup_free_mem σ l l' (n : nat) :
  l.1 = l'.1 → l.2 ≤ l'.2 < l.2 + n → free_mem l n σ !! l' = None.
Proof.
  destruct l' as [b' i']. intros ?; simpl in *; subst. revert l.
  induction n as [|n IH]=> l ? /=; [lia|].
  destruct (decide (i' = l.2)) as [->|?].
  { by rewrite -surjective_pairing lookup_delete. }
  rewrite lookup_delete_ne; [|destruct l; intros [=]; simpl in *; lia].
  apply (IH (l +ₗ 1)). simpl. lia.
Qed.

Lemma delete_free_mem σ l l' n :
  delete l (free_mem l' n σ) = free_mem l' n (delete l σ).
Proof.
  revert l'. induction n as [|n IH]=> l' //=. by rewrite delete_commute IH.
Qed.

(** Closed expressions *)
Lemma is_closed_weaken X Y e : is_closed X e → X ⊆ Y → is_closed Y e.
Proof.
  revert e X Y. fix FIX 1; destruct e=>X Y/=; try naive_solver.
  - naive_solver set_solver.
  - rewrite !andb_True. intros [He Hel] HXY. split. by eauto.
    induction el=>/=; naive_solver.
  - rewrite !andb_True. intros [He Hel] HXY. split. by eauto.
    induction el=>/=; naive_solver.
  - intros Hel HXY. induction el=>/=; naive_solver.
Qed.

Lemma is_closed_weaken_nil X e : is_closed [] e → is_closed X e.
Proof. intros. by apply is_closed_weaken with [], list_subseteq_nil. Qed.

Lemma is_closed_subst X e x es : is_closed X e → x ∉ X → subst x es e = e.
Proof.
  revert e X. fix FIX 1; destruct e=> X /=; rewrite ?bool_decide_spec ?andb_True=> He ?;
    repeat case_bool_decide; simplify_eq/=; f_equal;
    try by intuition eauto with set_solver.
  - case He=> _. clear He. induction el=>//=. rewrite andb_True=>?.
    f_equal; intuition eauto with set_solver.
  - case He=> _. clear He. induction el=>//=. rewrite andb_True=>?.
    f_equal; intuition eauto with set_solver.
  - induction el=>//=. move: He. rewrite /= andb_True=>?.
    f_equal; intuition eauto with set_solver.
Qed.

Lemma is_closed_nil_subst e x es : is_closed [] e → subst x es e = e.
Proof. intros. apply is_closed_subst with []; set_solver. Qed.

Lemma is_closed_of_val X v : is_closed X (of_val v).
Proof. apply is_closed_weaken_nil. induction v; simpl; auto. Qed.

Lemma is_closed_to_val X e v : to_val e = Some v → is_closed X e.
Proof. intros <-%of_to_val. apply is_closed_of_val. Qed.

Lemma subst_is_closed X x es e :
  is_closed X es → is_closed (x::X) e → is_closed X (subst x es e).
Proof.
  revert e X. fix FIX 1; destruct e=>X //=; repeat (case_bool_decide=>//=);
    try naive_solver; rewrite ?andb_True; intros.
  - set_solver.
  - eauto using is_closed_weaken with set_solver.
  - eapply is_closed_weaken; first done.
    destruct (decide (BNamed x = f)), (decide (BNamed x ∈ xl)); set_solver.
  - split; first naive_solver. induction el; naive_solver.
  - split; first naive_solver. induction el; naive_solver.
  - induction el; naive_solver.
Qed.

Lemma subst'_is_closed X b es e :
  is_closed X es → is_closed (b:b:X) e → is_closed X (subst' b es e).
Proof. destruct b; first done. apply subst_is_closed. Qed.


(* Misc *)
Lemma stuck_not_head_step σ e' κ σ' ef :
  ¬head_step stuck_term σ e' κ σ' ef.
Proof. inversion 1. Qed.

(** Equality and other typeclass stuff *)
Global Instance bin_op_dec_eq : EqDecision bin_op.
Proof. solve_decision. Defined.
Global Instance un_op_dec_eq : EqDecision order.
Proof. solve_decision. Defined.

Fixpoint expr_beq (e : expr) (e' : expr) : bool :=
  let fix expr_list_beq el el' :=
    match el, el' with
    | [], [] => true
    | eh::eq, eh'::eq' => expr_beq eh eh' && expr_list_beq eq eq'
    | _, _ => false
    end
  in
  match e, e' with
  | Var x, Var x' => bool_decide (x = x')
  | Rec f xl e, Rec f' xl' e' =>
    bool_decide (f = f') && bool_decide (xl = xl') && expr_beq e e'
  | BinOp op e1 e2, BinOp op' e1' e2' =>
    bool_decide (op = op') && expr_beq e1 e1' && expr_beq e2 e2'
  | NdInt, NdInt => true
  | GlobalLock, GlobalLock => true
  | GlobalUnlock, GlobalUnlock => true
  | App e el, App e' el' | Case e el, Case e' el' =>
    expr_beq e e' && expr_list_beq el el'
  | Fork e, Fork e' => expr_beq e e'
  | Alloc e1 e2, Alloc e1' e2' => expr_beq e1 e1' && expr_beq e2 e2'
  | Free e1 e2 e3, Free e1' e2' e3' => expr_beq e1 e1' && expr_beq e2 e2' && expr_beq e3 e3'
  | MLit v, MLit v' => bool_decide (v = v')
  | Load o m e, Load o' m' e' =>
    bool_decide (o = o') && bool_decide (m = m') && expr_beq e e'
  | Store o m e1 e2, Store o' m' e1' e2' =>
    bool_decide (o = o') && bool_decide (m = m') && expr_beq e1 e1' && expr_beq e2 e2'
  | MemCopy o m e1 e2, MemCopy o' m' e1' e2' =>
    bool_decide (o = o') && bool_decide (m = m') && expr_beq e1 e1' && expr_beq e2 e2'
  | MkTuple el, MkTuple el' => expr_list_beq el el'
  | Proj i e, Proj i' e' => bool_decide (i = i') && expr_beq e e'
  | MkVariant t e, MkVariant t' e' => bool_decide (t = t') && expr_beq e e'
  | VariantTag e, VariantTag e' | VariantData e, VariantData e' => expr_beq e e'
  | MCAS m e0 e1 e2, MCAS m' e0' e1' e2' =>
    bool_decide (m = m') && expr_beq e0 e0' && expr_beq e1 e1' && expr_beq e2 e2'
  | GetDiscr m e, GetDiscr m' e' => bool_decide (m = m') && expr_beq e e'
  | MkUnion m i e, MkUnion m' i' e' => bool_decide (m = m') && bool_decide (i = i') && expr_beq e e'
  | UnOp op e, UnOp op' e' => bool_decide (op = op') && expr_beq e e'
  | FnAlloc e, FnAlloc e' | FnLoad e, FnLoad e' => expr_beq e e'
  | VtableAlloc sz al e, VtableAlloc sz' al' e' =>
    bool_decide (sz = sz') && bool_decide (al = al') && expr_beq e e'
  | Abort, Abort => true
  | _, _ => false
  end.
Lemma expr_beq_correct (e1 e2 : expr) : expr_beq e1 e2 ↔ e1 = e2.
Proof.
  revert e1 e2; fix FIX 1.
    destruct e1 as [ | | | |? el1 | | |? el1 | | | | | | | |el1 | | | | | | | | | | | |],
             e2 as [ | | | |? el2 | | |? el2 | | | | | | | |el2 | | | | | | | | | | | |]; simpl; try done;
  rewrite ?andb_True ?bool_decide_spec ?FIX;
  try (split; intro; [destruct_and?|split_and?]; congruence).
  - match goal with |- context [?F el1 el2] => assert (F el1 el2 ↔ el1 = el2) end.
    { revert el2. induction el1 as [|el1h el1q]; destruct el2; try done.
      specialize (FIX el1h). naive_solver. }
    clear FIX. naive_solver.
  - match goal with |- context [?F el1 el2] => assert (F el1 el2 ↔ el1 = el2) end.
    { revert el2. induction el1 as [|el1h el1q]; destruct el2; try done.
      specialize (FIX el1h). naive_solver. }
    clear FIX. naive_solver.
  - match goal with |- context [?F el1 el2] => assert (F el1 el2 ↔ el1 = el2) end.
    { revert el2. induction el1 as [|el1h el1q]; destruct el2; try done.
      specialize (FIX el1h). naive_solver. }
    clear FIX. naive_solver.
Qed.
Global Instance expr_dec_eq : EqDecision expr.
Proof.
 refine (λ e1 e2, cast_if (decide (expr_beq e1 e2))); by rewrite -expr_beq_correct.
Defined.
Global Instance val_dec_eq : EqDecision val.
Proof.
 refine (λ v1 v2, cast_if (decide (of_val v1 = of_val v2))); abstract naive_solver.
Defined.

Global Instance expr_inhabited : Inhabited expr := populate (MLit unitV).
Global Instance val_inhabited : Inhabited val := populate (MLitV unitV).
Global Instance state_inhabited : Inhabited state := populate (State ∅ false ∅ ∅).

Canonical Structure stateO := leibnizO state.
Canonical Structure valO := leibnizO val.
Canonical Structure exprO := leibnizO expr.

(** Language *)
Lemma lrust_lang_mixin : EctxiLanguageMixin of_val to_val fill_item head_step.
Proof.
  split; apply _ || eauto using to_of_val, of_to_val,
    val_stuck, fill_item_val, fill_item_no_val_inj, head_ctx_step_val.
Qed.
Canonical Structure lrust_ectxi_lang := EctxiLanguage lrust_lang_mixin.
Canonical Structure lrust_ectx_lang := EctxLanguageOfEctxi lrust_ectxi_lang.
Canonical Structure lrust_lang := LanguageOfEctx lrust_ectx_lang.

(* Lemmas about the language. *)
Lemma stuck_irreducible K σ : irreducible (fill K stuck_term) σ.
Proof.
  apply: (irreducible_fill (K:=ectx_language.fill K)); first done.
  apply prim_base_irreducible.
  - inversion 1.
  - apply ectxi_language_sub_redexes_are_values.
    intros [] ??; simplify_eq/=; eauto; discriminate_list.
Qed.

(* Define some derived forms *)
Notation Lam xl e := (Rec BAnon xl e) (only parsing).
Notation Let x e1 e2 := (App (Lam [x] e2) [e1]) (only parsing).
Notation Seq e1 e2 := (Let BAnon e1 e2) (only parsing).
Notation LamV xl e := (RecV BAnon xl e) (only parsing).
Notation LetCtx x e2 := (AppRCtx (LamV [x] e2) [] []).
Notation SeqCtx e2 := (LetCtx BAnon e2).
Notation Skip := (Seq (MLit unitV) (MLit unitV)).
Notation If e0 e1 e2 := (Case e0 (@cons expr e2 (@cons expr e1 (@nil expr))))
  (only parsing).
Notation Newlft := (MLit unitV) (only parsing).
Notation Endlft := (Seq Skip (Seq Skip Skip)) (only parsing).
Notation Share := (Seq Skip Skip) (only parsing).
Notation UniqBor := (Seq Skip Skip) (only parsing).
Notation ReBor := (Seq Skip Skip) (only parsing).
Notation SplitBor := (Seq Skip Skip) (only parsing).

(** The address of a place as a pointer value: the value of the address [e], after one
    step. The instructions on places that need a step before they access the place (for
    later credits and time receipts) take their addresses with it: [share] and [memcpy]. *)
Notation place_addr e := (Let (BNamed "_v") e (Var "_v")) (only parsing).

(** A shared borrow of the place at the address [e]: the pointer value of the address, after
    one step (for the credits and the time receipt of the new reference). It is the
    instruction of the unified shared borrow ([type_share_place_instr] of
    [typing/place_fat.v]); notation [&ˢ e]. *)
Definition share (e : expr) : expr := place_addr e.

(** [k] program steps before [e] (for later credits and time receipts). The shared borrow of
    a compound place takes one step for each leaf and struct node of the place
    ([type_share_place_instr] of [typing/place_fat.v]). *)
Fixpoint skips (k : nat) (e : expr) : expr :=
  match k with O => e | S k => Seq Skip (skips k e) end.

(** A substitution and the closedness of [skips k e] are those of [e], also for a [k] that does
    not compute (e.g. [max_usize]). *)
Lemma subst_skips x es k e : subst x es (skips k e) = skips k (subst x es e).
Proof. induction k as [|k IH]; [done|]. cbn [skips]. by rewrite -IH. Qed.

Lemma is_closed_skips X k e : is_closed X e → is_closed X (skips k e).
Proof. intros He. induction k as [|k IH]; [done|]. cbn [skips is_closed]. by apply andb_True. Qed.

(** A byte copy of the [mty_size m] bytes of the place at the address [e2] to the place at
    the address [e1]: a non-atomic, untyped [MemCopy] (byte-preserving), each address taken
    in one step ([place_addr]). It is the instruction of the unified place copies
    ([type_memcpy_copy_place_instr], [type_memcpy_move_place_instr] of
    [typing/place_memcpy.v]); notation [e1 <-ᵇ{m} e2]. *)
Definition memcpy (m : mty) (e1 e2 : expr) : expr :=
  MemCopy Na1Ord m (place_addr e1) (place_addr e2).

(** A mutable (unique) borrow of the place at the address [e]: two steps (for the credits
    and the time receipts of the new borrow), then the pointer value of the address. It is
    the instruction of the unified mutable borrow ([type_borrow_place_instr] of
    [typing/place_puniq.v]); notation [&ᵘ e]. *)
Definition borrow_uniq (e : expr) : expr := Seq (Seq Skip Skip) e.

(** An array repeat [[e; n]] (MIR's [Rvalue::Repeat]; MiniRust has no repeat expression, the
    MiniRust image is a [ValueExpr::Tuple] of [n] copies of the value): the array of [n]
    copies of the value of [e], which is evaluated once (for [n = 0] its value is dropped without being
    used). It is a derived form, not a language construct: [e] is bound to ["_r"] (one beta
    step), then a tuple of [n] copies of ["_r"] is built ([MkTuple], one step). Its typing
    rules are [type_array_repeat_copy_instr] and [type_array_repeat_one_instr] of
    [typing/array.v]. *)
Definition array_repeat (n : nat) (e : expr) : expr :=
  Let (BNamed "_r") e (MkTuple (replicate n (Var "_r"))).

Lemma is_closed_repeat_body X n : "_r" ∈ X → is_closed X (MkTuple (replicate n (Var "_r"))).
Proof.
  intros HX. induction n as [|n IH]; [done|]. simpl in *. apply andb_True. split; [|done].
  by apply bool_decide_pack.
Qed.

(** ** Intrinsics

MiniRust's [Assume] intrinsic is a derived form; [Abort] is the expression [Abort] (see
[design_docs/minirust-ops.md] for the other intrinsics). *)

(** [assume e] (MiniRust's [IntrinsicOp::Assume]): the unit value if [e] is [true], UB
    (stuck) if it is [false]. *)
Definition assume (e : expr) : expr := If e (MLit unitV) stuck_term.

Global Instance array_repeat_body_closed n :
  Closed (BAnon :b: [BNamed "_r"] +b+ []) (MkTuple (replicate n (Var "_r"))).
Proof. apply is_closed_repeat_body. set_solver. Qed.
