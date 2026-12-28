# MiniRust constants, operators and intrinsics (branch `minirust-ops`, 2026-11-09)

Queue item 6: the semantics of MiniRust's constants, unary and binary operators and intrinsics
(`~/minirust/spec/lang/syntax.md`, `step/expressions.md`, `step/operators.md`,
`step/intrinsics.md`, `types.md`, `representation.md`, `mem/interface.md`, `mem/pointer.md`),
and typing rules for them.

## Files

- `lang/minirust_ops.v` (new, imported by `lang/lang.v`): the syntax and the pure semantics of
  the operators: `int_wrap` (MiniRust's `IntType::bring_in_bounds`), `int_bin_op` /
  `int_bin_op_eval` (`IntBinOp`, `eval_int_bin_op`; `None` is UB), `int_overflow_op` /
  `int_overflow_result` (`IntBinOpWithOverflow`), `ord_op` / `val_cmp` / `ord_result` (the ordering
  comparisons of `RelOp`), `signed_deref` (`signed_dereferenceable`), `ptr_distance`
  (`PtrOffsetFrom`), `int_un_op` / `count_ones`, `lay_strategy` / `ls_size_align`
  (`LayoutStrategy`, `compute_size_and_align`), `un_op` / `un_op_eval` (`UnOp`).
- `lang/lang.v`: `bin_op` gets `IntOp op it`, `IntOvfOp op it`, `CmpOp`, `OffsetInbOp`,
  `OffsetFromOp inb nonneg` (and loses `PlusOp`, `MinusOp`); `bin_op_eval` gets `BinOpInt`,
  `BinOpIntOvf`, `BinOpOrd` / `BinOpOrdNd` (replacing `BinOpLt`, `BinOpLe`, `BinOpGt`,
  `BinOpGe`; they now also compare Booleans and pointers), `BinOpOffsetInb`, `BinOpOffsetFrom`;
  the expression `UnOp op e` with its context `UnOpCtx op` and head step `UnOpS`; the derived
  forms `assume e` and `abort` (intrinsics).
- `lang/lifting.v`: `pure_ord` (with `pure_lt`, `pure_le`, `pure_gt`, `pure_ge` reproved from
  it), `pure_cmp`, `pure_ord_bool`, `pure_int_op`, `pure_int_overflow`, `pure_offset_from`,
  `pure_un_op`, `pure_assume`; the nondeterministic pointer comparisons `wp_ptr_eq`,
  `wp_ptr_ne`, `wp_ptr_ord`. `lang/proofmode.v`: `wp_abort`. `lang/minirust_tests.v`: tests of
  the operators by computation.
- `typing/minirust_ops.v` (was `typing/int_ops.v`, `git mv`): the typing rules.
- `typing/examples/minirust_ops.v` (was `typing/examples/int_ops.v`): the examples.

## Decisions

1. **The integer operators carry their type.** MiniRust's binary operators are typed:
   `eval_bin_op` reads the type of the left operand (`l_ty`) to wrap the result into it, and
   the unchecked operations, the division and the shifts depend on it. The values of the
   expression language are untyped, so the operator records the type: `IntOp op it`,
   `IntOvfOp op it`, `IntUnOp op it` (as `Load o m e` records its `mty`). The result is
   `int_wrap it r` for the result `r` of `int_bin_op_eval op it z1 z2`; for the unchecked
   operations, the division and the remainder it is in range, so the wrapping is the identity.
2. **UB is a stuck step, and a precondition of the typing rule.** As decided earlier for
   `type_plus_instr` (values are unbounded integers; the result of an operation that may
   overflow must be in range): the operations that are UB (`AddUnchecked` on overflow, `Div` by
   zero, ...) have no step (`int_bin_op_eval` is `None`), and their typing rules have the
   absence of UB as a precondition of the specification.
3. **`PlusOp`, `MinusOp` are deleted** (superseded by `IntOp IAddUnchecked it`,
   `IntOp ISubUnchecked it`, which are MiniRust's operations; `PlusOp` was the same as
   `AddUnchecked` except that overflow was not UB but gave an out-of-range integer). With them
   the notations `e1 + e2`, `e1 - e2`, the pure steps `pure_plus`, `pure_minus` and the rules
   `type_plus_instr`, `type_minus_instr`, `type_mult_instr`, `type_plus`, `type_minus`,
   `type_mult` are deleted (superseded by `type_add_unchecked_instr`,
   `type_sub_unchecked_instr`, `type_mul_unchecked_instr`, used with `type_let`). Only the
   example `typing/examples/int_ops.v` used them; it is ported.
4. **`MultOp` stays**, as the multiplication of mathematical integers that MiniRust's
   `PlaceExpr::Index` uses for the offset of an element (`index * elem_size`, before
   `ptr_offset_inbounds`). It is not a MiniRust operator; the slice places
   (`typing/slice.v`, `lpath.v`, `slice_own_place.v`) use it and are not changed.
5. **The ordering comparisons are one constructor.** `LtOp`, `LeOp`, `GtOp`, `GeOp` and the new
   `CmpOp` are evaluated by `BinOpOrd` (`val_cmp`: integers, Booleans with `false < true`,
   pointers into the same block by address) and `BinOpOrdNd` (pointers into different blocks:
   any result). `pure_le` etc. keep their statements. (Superseded on branch `ptr-addr`: see
   "Pointer addresses" below; `BinOpOrdNd` is deleted, and `EqOp`/`NeOp` are cases of
   `BinOpOrd`.)

## Coverage

"Implemented" means: a definition in `lang/minirust_ops.v`, integrated in `bin_op_eval` /
`head_step` (or a derived form), with a pure step or a WP lemma in `lang/lifting.v`. The last
column names the typing rule (`typing/minirust_ops.v` unless noted).

### Constants (`Constant`, `eval_constant`)

| MiniRust | status | typing rule |
|---|---|---|
| `Int(i)` | implemented: `MLit (VInt i)` (`#i`) | `type_val_int_instr` (`value_ctx.v`) |
| `Bool(b)` | implemented: `MLit (VBool b)` (`#b`) | `type_val_bool_instr` (new) |
| `GlobalPointer(reloc)` | blocked: there are no globals (no global allocations in the initial state, no `Program::globals`) | — |
| `FnPointer(f)` | implemented as `&ᶠ` (`FnAlloc`, `design_docs/function-pointers.md`): a function pointer is a pointer to a zero-sized function allocation of the closure in the function heap (`st_fns`); `*ᶠ` (`FnLoad`) reads the closure back, with the exact pointer (MiniRust's `fn_from_ptr`). Function pointers can be stored in memory, passed as `◁ᵥ` values and compared. Deviations: the allocation is made by the instruction, not at machine start (each `&ᶠ` is a fresh address); a body cannot capture a function pointer; function pointers are non-null (`MPtr`); no ABI check at calls | `fn_ptr_ty`, `type_fn_alloc_instr`, `type_fn_load_instr`, `type_letcall_ptr`, `type_fn_ptr_eq_instr`, `tctx_fn_ptr_to_ptr` (`typing/fn_ptr.v`); `fun_own` (function types) |
| `VTablePointer(vtable)` | implemented as `VtableAlloc sz al (MkTuple ql)` (`design_docs/vtables.md` §3): a vtable (size, alignment, the method pointers) allocated in the function heap; deviation: allocated by the instruction, not at machine start (each `VtableAlloc` has a fresh address) | `vtable_ptr_ty`, `type_vtable_alloc_instr` (`typing/dyn_rules.v`; the vtable pins its impl, `vtable_pin`) |
| `PointerWithoutProvenance(addr)` | implemented: the literal `MLit (VPtr (addr_ptr a))`, a location in the reserved block `no_provenance`, which is never allocated (every access of non-zero size through it is UB, as MiniRust's `check_ptr`; ZST accesses succeed). Limitation: the address must be non-null (`MPtr` is non-null) | `type_ptr_without_provenance_instr` (precondition: `ptr_valid (addr_ptr a)`) |

### Unary operators (`UnOp`, `eval_un_op`)

| MiniRust | status | typing rule |
|---|---|---|
| `Int(Neg)` | implemented: `UnOp (IntUnOp INeg it)`, `int_wrap it (- z)` | `type_neg_instr` |
| `Int(BitNot)` | implemented: `IntUnOp IBitNot it`, `int_wrap it (Z.lnot z)` | `type_bitnot_instr` |
| `Int(CountOnes)` | implemented: `IntUnOp ICountOnes it`, `count_ones it z` (a `u32`) | `type_count_ones_instr` (for `int_size it ≤ 16`, as MiniRust's integer types) |
| `Cast(IntToInt(it))` | implemented: `IntCastOp it`, `int_wrap it z` | `type_int_cast_instr` |
| `Cast(Transmute(ty))` | implemented: `TransmuteOp m1 m2`: `decode_value m2 (encode_value m1 v)`, UB if the sizes differ, if `v` is not a value of `m1` (its encoding does not decode back to it; for a well-formed `m1` this is `val_wf m1 v`, `transmute_eval`) or the bytes are not a value of `m2`; the result is checked at `m2` in the current heap (`un_op_check`, MiniRust's `check_value` in `transmute`). An integer transmuted to a pointer is a pointer without provenance (`addr_ptr`), as in MiniRust; bytes with mixed provenances decode to a pointer without provenance too (`ptr_provenance`). Limitation: a null address is UB at `MPtr` (`0 as *const T`) | generic: `type_transmute_instr` (from `ty1` to `ty2` of the same size, whose ghost ownership is trivial and whose values pass the check in every heap: the bytes of the value of `x` must represent `f x` at `ty2`, `ty_bytes`); `type_transmute_int_instr` (integers of the same size), `type_transmute_bool_int_instr` (to an integer of size 1: `0` or `1`), `type_transmute_int_bool_instr` (from an integer of size 1; precondition: `0` or `1`), `type_transmute_ptr_int_instr` (a pointer to an integer of the size of a pointer: its address, wrapped; the integer decoding ignores provenance), `type_transmute_int_ptr_instr` (an integer of the size of a pointer to a pointer without provenance at its address wrapped into `usize`; precondition: non-null) |
| `GetThinPointer` | implemented: `ThinPtrOp` (a wide pointer is the pointer value `VWPtr l m` with its metadata `m : ptr_vmeta`, MiniRust's `Pointer { thin_pointer, metadata }`; `ptr_value`) | `type_thin_ptr_instr` (`rptr_ty k` to `ptr_ty`) |
| `GetMetadata` | implemented: `MetaOp` (`()` for a thin pointer, the metadata of a wide one as a value: a `usize` length or a vtable pointer, `vmeta_val`) | `type_meta_thin_instr` (`ptr_ty` to `()`), `type_meta_rptr_instr` (a fat raw pointer `rptr_ty MKLen` to its length, a `usize`; also `type_rptr_len_instr` of `rptr.v`, which keeps the pointer) |
| `ComputeSize(ty)`, `ComputeAlign(ty)` | implemented for sized types, slices and structs with an unsized tail: `SizeOfOp ls`, `AlignOfOp ls` (`lay_strategy`); trait objects through the vtable lookup of the state (`LSDyn`, `vtable_op_eval`), also at the tail of a struct (`LSTail H LSDyn`, through `compute_size_and_align` of the tail, [MiniRust link, types.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md#L255-L277)); deviation: no `packed` (not in `head_layout`) | generic: `type_size_of_instr`, `type_align_of_instr` (any metadata `p ◁ᵥ ty`; precondition: `ls_size_align ls` succeeds on its value and the result is a `usize`); sized (metadata `()`): `type_size_of_sized_instr`, `type_align_of_sized_instr`; slices: `type_size_of_slice_instr`, `type_align_of_slice_instr`; tails with a length as metadata: `type_size_of_tail_instr`, `type_align_of_tail_instr`; `type_size_of_val_dyn_instr`, `type_align_of_val_dyn_instr` (`typing/dyn_rules.v`, `&dyn Tr`); any unsized referent of a shared reference (slices, trait objects, structs with an unsized tail, e.g. `&S<dyn Tr>`): `type_size_of_val_shr_instr`, `type_align_of_val_shr_instr` (`typing/unsize_dyn.v`) |
| `VTableMethodLookup(m)` | implemented: `VtableMethodOp i` (the method of index `i` of the vtable at the metadata; deviation: methods are indexed by position, the vtable records no trait name) | `letcalldyn` and `type_letcall_dyn_shr` (`typing/dyn_rules.v`) |

### Binary operators (`BinOp`, `eval_bin_op`)

Every integer operation also has the generic rule `type_int_op_instr` (the result is
`int_wrap it r` for some `r` with `int_bin_op_eval op it z1 z2 = Some r`); the rules below are
its specializations with simpler specifications.

| MiniRust | status | typing rule |
|---|---|---|
| `Int(Add)`, `Int(Sub)`, `Int(Mul)` | implemented: `IntOp IAdd it` etc., wrapping | `type_add_instr`, `type_sub_instr`, `type_mul_instr` |
| `Int(AddUnchecked)`, `SubUnchecked`, `MulUnchecked` | implemented: UB (stuck) on overflow | `type_add_unchecked_instr`, `type_sub_unchecked_instr`, `type_mul_unchecked_instr` (precondition: in range) |
| `Int(Div)`, `Int(DivExact)`, `Int(Rem)` | implemented: `Z.quot`, `Z.rem` (libspecr's `Int` truncates: its `/` and `%` are those of `BigInt`, [(libspecr link, ops.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/int/ops.rs?plain=1#L67-L72) [(libspecr link, ops.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/int/ops.rs?plain=1#L80-L85)); UB on a zero divisor, on overflow (`MIN / -1`), and for `DivExact` on a non-zero remainder | `type_div_instr`, `type_div_exact_instr`, `type_rem_instr` (preconditions: the divisor is not zero, the quotient is in range) |
| `Int(Shl)`, `Int(Shr)` | implemented: `Z.shiftl`, `Z.shiftr` (arithmetic) by the amount modulo `int_bits it` (`rem_euclid`), wrapped | `type_shl_instr`, `type_shr_instr` |
| `Int(ShlUnchecked)`, `Int(ShrUnchecked)` | implemented: UB on an amount out of `[0, int_bits it)` | `type_shl_unchecked_instr`, `type_shr_unchecked_instr` (the result of `>>` is shown to be in range, `int_in_range_shiftr`) |
| `Int(BitAnd)`, `Int(BitOr)`, `Int(BitXor)` | implemented: `Z.land`, `Z.lor`, `Z.lxor` (two's complement), wrapped | `type_bitand_instr`, `type_bitor_instr`, `type_bitxor_instr` (the result is stated as `int_wrap it (Z.land z1 z2)`; that this is `Z.land z1 z2` is not proved) |
| `IntWithOverflow(Add / Sub / Mul)` | implemented: `IntOvfOp op it`, the tuple `VTuple [VInt (int_wrap it r); VBool overflow]` | `type_int_overflow_instr` (the tuple, as a struct `struct_ty (int_overflow_layout it) +[int_ty it; bool_ty]` at MiniRust's layout `with_overflow`: the integer at 0, the Boolean at `int_size it`, size `int_size it + int_align it`; the value of a struct is the tuple of its fields); `type_int_overflow_res_instr`, `type_int_overflow_flag_instr` (its two components, `Proj 0` and `Proj 1`, as MIR's `CheckedAdd` uses them) |
| `Rel(Lt / Le / Gt / Ge)` | implemented on integers, Booleans, thin and wide pointers (`BinOpOrd`, `val_cmp`): pointers are compared by address, then (wide pointers) by length, deterministically, ignoring the provenance, as MiniRust's `compare_ptr`; the comparison is stuck on an address out of the range of `usize` (`addr_cmp`; see `PtrOffset`). Allocations are disjoint in the address space (`addr_free` in `AllocS`, MiniRust's `overlaps` check) | integers: `type_lt_instr`, `type_le_instr`, `type_gt_instr`, `type_ge_instr` (and `let` forms); Booleans: `type_bool_lt_instr`, `type_bool_le_instr`, `type_bool_gt_instr`, `type_bool_ge_instr`; thin raw pointers: `type_ptr_lt_instr`, `type_ptr_le_instr`, `type_ptr_gt_instr`, `type_ptr_ge_instr` (the order of the addresses); wide raw pointers (`rptr_ty MKLen`): `type_wptr_rel_instr` (`wptr_cmp`) |
| `Rel(Cmp)` | implemented: `CmpOp`, `-1`/`0`/`1` (`cmp_int` for integers) | `type_cmp_instr` (integers), `type_bool_cmp_instr` (Booleans), `type_ptr_cmp_instr` (thin raw pointers: `cmp_int` of the addresses), `type_wptr_cmp_instr` (wide raw pointers); an `i8` |
| `Rel(Eq)`, `Rel(Ne)` | implemented: `EqOp`, `NeOp` are two more cases of `BinOpOrd` (`OrdEq`, `OrdNe`, as MiniRust's `eval_rel_op`); pointers are compared by address (and length), deterministically, without the state. Since allocations are disjoint, two pointers to allocated bytes are equal iff they are the same location (`heap_ctx_addr_ne`, `wp_eq_thin_ptr`) | `type_int_eq_instr`, `type_int_ne_instr`, `type_bool_eq_instr`, `type_bool_ne_instr`, `type_ptr_eq_instr`, `type_ptr_ne_instr` (the equality of the addresses), `type_wptr_eq_instr`, `type_wptr_ne_instr` (the same address and length) |
| `PtrOffset { inbounds: false }` | implemented (existing `OffsetOp`, `+ₗ`). Deviation: the address is not wrapped modulo `2 ^ (8 * PTR_SIZE)` (`wrapping_offset`); a pointer whose address is out of the range of `usize` has no MiniRust counterpart, and every use of its address is UB in VerusBelt: an access (it is not a valid pointer), a comparison (`addr_cmp` in `val_cmp`) and `ExposeOp` are stuck. So VerusBelt has more UB than MiniRust exactly for the pointers that MiniRust would wrap around (an offset that wraps around the whole address space and comes back into range is UB in VerusBelt, defined in MiniRust) | `type_ptr_offset_instr` (raw pointers: the result must be valid); the place rules use `+ₗ` for fields and elements |
| `PtrOffset { inbounds: true }` | implemented: `OffsetInbOp`, UB unless the range between the pointer and the result is in the live allocation of the pointer (`signed_deref`); `wp_offset_inb` (`lifting.v`) | with ownership of the bytes (the freeable permission of a box shows they are live, `heap_freeable_alive`): `type_offset_inb_own_instr` (a box, kept; offset in `[0, size]`, the result is a raw pointer), `type_offset_inb_perm_instr` (a raw pointer with a permission `points_to_ty ty` of the bytes at `l0`: the pointer and the result in `[l0, l0 + size]`, `thin_ptr_in_range`). The place projections use `+ₗ` (MiniRust: `ptr_offset_inbounds`), which is equivalent there, since the place is in its allocation |
| `PtrOffsetFrom { inbounds, nonneg }` | implemented: `OffsetFromOp inb nonneg`, `ptr_distance` (wrapped into `isize` without `inbounds`); with `inbounds`, UB unless the gap is in the allocation of both pointers (so they are in the same block, or the distance is 0, since allocations are disjoint; as in MiniRust, this is not a separate premise) and the distance is an `isize`; UB for a negative distance with `nonneg` | `type_ptr_offset_from_instr` (without `inbounds`); with `inbounds` (`wp_offset_from_inb`): `type_offset_from_inb_perm_instr`, `type_offset_from_inb_own_instr` (two raw pointers into the bytes of a permission or of a box, which is kept; preconditions: both in the range, the distance an `isize`, non-negative for `nonneg`) |
| `ConstructWidePointer(ptr_ty)` | implemented as `BinOp (ConstructWideOp pt) p meta` (the wide pointer value `VWPtr l m` of the thin pointer and the metadata value, `val_vmeta`; the metadata kind is that of the value), checked at `MPtr pt` in the current heap (`check_value`; stuck if the check fails); the unsizing rules use the pointer type of their result (`syn_ptr_type`) and discharge the check from the law `ty_check` of the result type; the place programs use it at raw pointer types (`PTRaw k`, not checked) for the pointers of places with metadata | `type_unsize_rptr_instr` (`rptr.v`), `type_unsize_shr_instr` etc. (`slice.v`); to a trait object `type_unsize_dyn_shr_instr` (`&T → &dyn Tr`), `type_unsize_dyn_own_instr` (`Box<T> → Box<dyn Tr>`), and to a struct with a trait-object tail along `UnsizeDyn` (`&S<T> → &S<dyn Tr>`, `Box<S<T>> → Box<S<dyn Tr>>`, nested tails) `type_unsize_dyn_gen_shr_instr`, `type_unsize_dyn_gen_own_instr` (`typing/unsize_dyn.v`) |

### Intrinsics (`IntrinsicOp`, `eval_intrinsic`)

| MiniRust | status | typing rule |
|---|---|---|
| `Assume` | implemented: the derived form `assume e := if e then () else stuck` (UB if false) | `type_assume_instr` (precondition: the condition holds) |
| `Abort` | implemented: the expression `Abort` (MiniRust's `throw_abort!`, `TerminationInfo::Abort`): the machine (`machine_step`, `lang/adequacy.v`) takes no step from a configuration with a thread at `Abort` (`aborted_cfg`), a final configuration that is not UB; `type_soundness_machine`. Deviation: in the thread-pool semantics of the program logic, `Abort` steps to itself (`AbortS`), see "Abort as a machine stop" below | `type_abort` (a `typed_body` with the specification `True`) |
| `Exit` | deviation: a program ends by its exit continuation (`adequacy.v`); no leak check (a leak is not UB here) | — |
| `PrintStdout`, `PrintStderr` | blocked: no I/O (the semantics has no observable events) | — |
| `Allocate`, `Deallocate` | handled elsewhere: `Alloc n a`, `Free n a l` (`lang.v`, `AllocS`, `FreeS`, alignment checked); the address range of a new allocation is free (`alloc_ok`, `addr_free`: MiniRust's `overlaps` check), and `AllocOomS` (no return) happens exactly when there is no free range. UB if the size is not an `isize` (MiniRust's `valid_size`). Deviation: a size of 0 is not supported (`0 < n`) | `type_new_bytes_instr` (`subtype.v`), the `delete` rules |
| `Spawn`, `Join` | handled elsewhere: `Fork e` and `lang/lib/spawn.v` (join through a flag); deviation: no thread ids, no `Join` primitive | `spawn.v` |
| `RawEq` | not done (feasible, not trivial): it reads the raw bytes of two places and compares their data; it needs a new memory-reading instruction with the two-phase race detection of `Load` (and its case in `races.v`) and a new typing rule reading through places | — |
| `AtomicLoad`, `AtomicStore` | handled elsewhere: `Load ScOrd m e`, `Store ScOrd m e1 e2` (sequentially consistent; no size/alignment check of `MAX_ATOMIC_SIZE`) | `programs_util_atomic.v`, `atomic_inv.v` |
| `AtomicCompareExchange` | handled elsewhere, deviation: `MCAS m e0 e1 e2` returns whether it succeeded (a `bool`), MiniRust returns the previous value; for any `m`, not only integers | — |
| `AtomicFetchAndOp(op)` | blocked (concurrency): needs a new atomic read-modify-write step and its case in `races.v`; `int_bin_op_eval` is ready for it | — |
| `Lock(Create / Acquire / Release)` | blocked (concurrency): only the global lock `GlobalLock` / `GlobalUnlock` exists | — |
| `PointerExposeProvenance` | implemented, deviation: `UnOp ExposeOp p`, the address of the pointer (stuck on an address out of the range of `usize`, see `PtrOffset`); it does not record the exposed provenance, since nothing can use it (see the next row) | `type_expose_instr` (`ptr_ty` to `usize`) |
| `PointerWithExposedProvenance` | blocked (limitation, deferred: `design_docs/pointer-addresses.md`, D9): no exposed set in the state; MiniRust's angelic choice of an exposed provenance would need an annotation | — |
| `GetUnwindPayload` | blocked: unwinding is a jump to the unwind continuation (`design_docs/unwinding.md`), without a payload | — |

### MIR's `CopyNonOverlapping` (`MemCopy`)

`MemCopy o m e1 e2` (`lang.v`, `MemCopyNa1S`, `MemCopyNa2S`; the place copies `memcpy`,
`type_memcpy_copy_place_instr`, `type_memcpy_move_place_instr`) models MIR's statement
`StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping)` (Rust's
`copy_nonoverlapping::<T>(src, dst, 1)`). MiniRust has no equivalent: its MIR translation,
the minimize tool, rejects the statement
([`tooling/minimize/src/bb.rs` L130-131 at commit 44fa04ec](https://github.com/minirust/minirust/blob/44fa04ec803065dded1d709fceb9d5a59de2b2ec/tooling/minimize/src/bb.rs#L130-L131): "NonDivergingIntrinsic not
supported"). The semantics therefore follows the rustc MIR documentation of
[`NonDivergingIntrinsic::CopyNonOverlapping`](https://doc.rust-lang.org/nightly/nightly-rustc/rustc_middle/mir/enum.NonDivergingIntrinsic.html#variant.CopyNonOverlapping): `count * size_of::<T>()` bytes are
copied from the `src` place to the `dest` place; the documentation leaves open whether the
copy is typed ("Needs clarification: Is this typed or not, ie is there a typed load and store
involved?") and tentatively suggests it is not. `MemCopy` is an untyped copy of abstract
bytes: the `mty_size m` bytes are copied verbatim, with no validity check (no `check_value`,
no decoding); `m` only gives the size and the alignment. UB (stuck): a source or destination
not aligned to `mty_align m`, bytes not allocated, a data race (the two-phase non-atomic
access), and overlapping ranges (the second phase).

### Operators without a typing rule, and why

Item 23 (branch `ops-typing`, 2026-11-11, see below) added the rules of the operators that
had semantics and no rule. What remains:

- `OffsetInbOp`, `OffsetFromOp true _` through a reference (`&shr`, `&uniq`): the bytes of a
  reference are behind the lifetime guard (`vbytes_shr`, the unique-borrow body) and a
  reference owns no freeable permission; showing them live means opening the guard for the
  atomic step with the lifetime token (`lctx_lft_alive`). Feasible, not done: convert to a
  raw pointer with a box or a permission (`typed_pptr_from_own`), or offset in a place.
  Offsets before the start of a box or of a permission (into other bytes of the block) have no
  rule: only the bytes of the pointee are known to be live.
- `MetaOp` on references and boxes (their wide values): only raw pointers (`ptr_ty`,
  `rptr_ty MKLen`); a box or reference of a slice gives a fat raw pointer first.
- Transmutes: the transmutes between types with trivial ghost ownership (tuples, enums, arrays of
  bytes) are instances of the generic `type_transmute_instr`, whose premise (the bytes
  decode to `f x`, `ty_bytes`) is proved case by case; no specialized rule for them.
- `RawEq` (see the intrinsics table).

## Changed existing statements

- `bin_op` (constructors added, `PlusOp` and `MinusOp` deleted), `bin_op_eval` (constructors
  `BinOpPlus`, `BinOpMinus`, `BinOpLt`, `BinOpLe`, `BinOpGt`, `BinOpGe` replaced, see above),
  `expr` (`UnOp`), `ectx_item` (`UnOpCtx`), `head_step` (`UnOpS`).
- Deleted: the notations `+`, `-` on expressions, `pure_plus`, `pure_minus`, and the typing
  rules of decision 3.
- No other statement changed: `pure_lt`, `pure_le`, `pure_gt`, `pure_ge`, `type_lt_instr`, ...,
  `type_int_ne` keep their statements (the comparisons are now in `typing/minirust_ops.v`).

## Item 23: the remaining rules (branch `ops-typing`, 2026-11-11)

- `lang/heap.v`: `heap_freeable_alive` (a fractional freeable permission `†{q}l…n` shows that
  its bytes are live). `lang/lifting.v`: `wp_offset_inb`, `wp_offset_from_inb` (the step of
  `OffsetInbOp` / `OffsetFromOp true`, for a resource `P` that shows the range live in every
  heap: `heap_ctx σ -∗ P -∗ ⌜signed_deref (thin_ptr_alive σ) …⌝`; `P` is kept).
- `typing/minirust_ops.v`: `thin_ptr_in_range l0 n l` (`l` in the block of `l0`, between `l0`
  and `l0 + n`); `own_ty_gho_alive`, `own_ty_gho_valid` (the bytes of a sized box are live,
  from its freeable permission, and at valid addresses); the rules named in the tables
  above. The two inbounds operations are stated for the ownership the repo has for raw
  pointers: a box (`own_ty`) or a permission (`points_to_ty`, whose ownership is that of a
  box); both are kept. The range is a precondition.
- Deleted: `type_transmute_bool_u8_instr` (superseded by `type_transmute_bool_int_instr`,
  for any integer type of size 1). Renamed: the local helper `type_ptr_cmp_instr` became
  `type_ptr_rel_instr`, since `type_ptr_cmp_instr` is now the rule of `CmpOp` on pointers.
- No other statement changed.

## Examples (`typing/examples/minirust_ops.v`)

- `arith` (`(x + y) * 2 - 1` with the unchecked operations, three in-range preconditions),
  `sign`, `abs` (`0 - x` unchecked): the examples of `int_ops.v`, ported.
- `safe_div` (`assume(d != 0); n / d`): `type_int_ne_instr`, `type_assume_instr`,
  `type_div_instr`.
- `checked_add` (`let (r, o) = x.overflowing_add(y); if o { abort() } else { r }`):
  `type_int_overflow_res_instr`, `type_int_overflow_flag_instr`, `type_abort`.
- `byte_sum` (`(x.wrapping_add(y)) as i8` on `u8`): `type_add_instr`, `type_int_cast_instr`.
- Item 23 (typed bodies with a return continuation): `bool_cmp` (`type_bool_cmp_instr`),
  `overflow_pair` (`x.overflowing_add(y)` as a struct, `type_int_overflow_instr`), `box_span` (two
  in-bounds offsets of a box and their in-bounds distance, `type_offset_inb_own_instr`,
  `type_offset_from_inb_own_instr`), `raw_span` (the same with the raw pointer and the
  permission of a box, `typed_pptr_from_own`, `type_offset_inb_perm_instr`,
  `type_offset_from_inb_perm_instr`), `layout_f` (`size_of::<u64>() + align_of::<u64>() +`
  the size of a struct with a `[u16]` tail of length 3: `type_size_of_sized_instr`,
  `type_align_of_sized_instr`, `type_size_of_tail_instr`), `transmutes` (`bool` to `u8` and
  back, a pointer to `usize`: `type_transmute_bool_int_instr`,
  `type_transmute_int_bool_instr`, `type_transmute_ptr_int_instr`).

## Pointer addresses (branch `ptr-addr`, 2026-11-15)

The implementation of `design_docs/pointer-addresses.md` (decisions D1–D11, all as
recommended there).

- Stage 1 (disjoint allocations, comparison by address): `addr_free`, `alloc_ok` (`AllocS`,
  `AllocOomS` exactly when no free range exists, `alloc_ok_dec`); `addr_disjoint` in
  `heap_freeable_rel` (`lang/heap.v`), `heap_ctx_addr_ne`; `ord_op` gets `OrdEq`, `OrdNe`,
  `val_cmp` compares thin pointers and wide pointers `VTuple [VPtr l; VInt n]` by address
  (`meta_cmp`); deleted: `val_eq`, `val_neq`, `BinOpOrdNd`, `BinOpEqTrue/False`,
  `BinOpNeTrue/False`, `val_eq_state`, `wp_ptr_eq`, `wp_ptr_ne`, `wp_ptr_ord`, `alloc_fresh`
  (superseded by `alloc_fresh_ok`), the local `type_ptr_rel_instr`; new pure steps
  `pure_ptr_ord`, `pure_ptr_eq`, `pure_ptr_ne`, `pure_wptr_ord`; `BinOpOffsetFrom` and
  `wp_offset_from_inb` lose the premise `l1.1 = l2.1 ∨ distance = 0` (D11).
- Stage 2 (pointers without provenance): `no_provenance`, `addr_ptr a := (no_provenance, a)`, `provenance_of`
  (`lang/minirust.v`); `encode_ptr` writes bytes without provenance for them; `decode_ptr`
  gives `ptr_provenance` (the common provenance of the bytes, else none, as MiniRust); `AllocS`
  never allocates `no_provenance` (`alloc_ok`, `fresh_block_ne`); `decode_ptr_canon` needs
  `l.1 ≠ no_provenance`; deleted: `byte_provenance_of`, `mapM_byte_provenance_of`, `mapM_byte_provenance_of_byte_of`.
  Rules: `type_transmute_int_ptr_instr`, `type_ptr_without_provenance_instr`; examples
  `int_ptr_type`, `wptr_eq_type` (`typing/examples/minirust_ops.v`), and a ZST access
  through a pointer without provenance (`test_zst_no_provenance`, `lang/minirust_tests.v`).
- Stage 3 (provenance fragment positions): a provenance fragment is `(block, position)`
  (`provenance_frag`, MiniRust's `ProvenanceFrag`); `encode_ptr` writes `(l.1, i)` at byte `i`
  (`ptr_frag`), and `ptr_provenance` needs the fragment `(b, i)` at every byte `i`, so bytes of a
  pointer at the wrong positions (e.g. permuted by byte copies) decode to a pointer without
  provenance, as in MiniRust. (Before, such bytes decoded to a pointer with provenance:
  more defined than MiniRust, the unsound direction.)

### Limitations (deviations from MiniRust)

- **`0 as *const T` is UB** (MPtr non-null; nullable raw pointer deferred). `MPtr` is the type
  of references, boxes and raw pointers alike; its null niche needs non-null values, so a
  null raw pointer (`ptr::null()`, an integer `0` transmuted to a pointer) is not a valid
  value (D2 (a); D2 (b), a separate `MRawPtr`, is deferred).
- **Function pointers** (`design_docs/function-pointers.md` §3.10). (1) Function allocations
  are made by an instruction (`&ᶠ`, `FnAllocS`), not at machine start for each `FnName`: a
  translation of `Constant::FnPointer(name)` allocates each function's pointer once, at the
  start of `main`, and passes it down (each `&ᶠ` gives a fresh address, so `&ᶠ f == &ᶠ f` is
  `false`). (2) A function body cannot capture a function pointer, only receive it as an
  argument (`typed_val` is a Coq `Prop`), so mutual recursion through `FnPointer` needs the
  static table (stage 4, not done). (3) Function pointers are non-null (`MPtr`); MiniRust's
  `FnPtr` values may be null. (4) No ABI-compatibility check at calls (closures are untyped;
  an arity mismatch is stuck); only typed calls are supported. (5) Out of addresses for a
  function, `&ᶠ` does not return (`FnAllocOomS`), as `AllocOomS`.
- **Trait objects** (`design_docs/vtables.md` §12). (1) Vtables are allocated by an
  instruction (`VtableAlloc`), not at machine start. (2) Methods are indexed by position and the
  vtable records no trait name, so there is no trait check on wide pointers; loads of wide
  pointers do not check the vtable (`decode_value` is state-independent; the typing
  establishes it). (3) No cells in vtables. (4) Vtable pointers are non-null (`MPtr`); no ABI check.
- **No exposed provenance** (`PointerWithExposedProvenance` deferred). `ExposeOp` does not
  record the exposed provenance, and there is no int-to-pointer cast that picks an exposed
  provenance (D9 (a)).

## Abort as a machine stop (branch `real-abort`, 2026-11-23)

MiniRust's `Abort` stops the machine immediately (`spec/lang/step/intrinsics.md`,
`throw_abort!`; `TerminationInfo::Abort` of `spec/prelude/main.md`, an end that is neither UB
nor `MachineStop`).

- `lang/lang.v`: the expression `Abort` and its head step `AbortS` (`Abort` steps to itself,
  without changing the state). The derived form `abort` (an infinite loop through a recursive
  function) is deleted.
- `lang/adequacy.v`: `aborted_cfg t` (a thread of `t` is `fill K Abort`), `machine_step`
  (the steps of the thread pool, except from an aborted configuration, which is final),
  `rtc_machine_step_erased`, `machine_progress`.
- `typing/soundness.v`: `type_soundness_machine` (and `_closed`): every configuration of a
  run of the machine is free of data races, and has ended (all threads are values), is
  aborted, or takes a machine step. A run thus ends only by termination or by an abort, never
  by UB; an abort is a final configuration, unlike divergence (an infinite run).
  `type_soundness` is unchanged.
- `lang/lifting.v`: `pure_abort`; `lang/proofmode.v`: `wp_abort` (`WP Abort {{ Φ }}`, for every
  `Φ`, by Löb induction over `AbortS`). `typing/minirust_ops.v`: `type_abort` keeps its
  statement (with the expression `Abort`).
- `lang/minirust_tests.v`: `test_abort_not_stuck` (`Abort` in an evaluation context is
  reducible), `test_abort_final` (a configuration with a thread at `Abort` has no machine
  step, whatever the other threads), `test_abort_run` (the run of the machine from `Abort` has
  only its first configuration), `test_abort_wp`.

Deviation: the program logic (Iris's weakest preconditions, `lrust_adequacy`) needs every
thread that is not a value to be reducible, so in the thread-pool semantics (`erased_step`)
`Abort` steps to itself (`AbortS`); the stop is in `machine_step`, whose runs are runs of the
thread pool (`rtc_machine_step_erased`), so `type_soundness_machine` follows from
`type_soundness`. An allocation that runs out of memory (`AllocOomS`, `FnAllocOomS`) still
does not return (a thread step to itself), as before.


## MiniRust-conformance fixes (branch `minirust-fixes`, 2026-12-16)

The fixes of `design_docs/minirust-audit.md` (status: `design_docs/minirust-fixes-handover.md`).

- `AllocS`, `AllocOomS`: the size must be an `isize` (`int_in_range isize n`, MiniRust's
  `valid_size`); `wp_alloc_bytes`, `wp_new`, `wp_own_ty_new`, `spawn_spec` and the rules
  `type_new_bytes_instr`, `type_new_bytes`, `spawn_type` have it as a premise
  (`int_in_range_isize_small` for sizes below `2 ^ 31`).
- `un_op_eval (TransmuteOp m1 m2) v` checks that `v` is a value of `m1` (see the table).
- `type_int_overflow_instr` types the result at MiniRust's layout `int_overflow_layout it`.
- `lang/lib/storage.v`, `typing/storage.v`: `StorageLive`/`StorageDead` of allocation-backed
  locals (see the interface, "Translation to MiniRust").

### Remaining deviations

- **`INT_MAX_ALIGN`.** MiniRust caps the alignment of integer types at the target's
  `INT_MAX_ALIGN` (`spec/lang/types.md`, `IntType::align`); `int_align` is the size for a power
  of two, uncapped. This is x86_64 (cap 16, no integer type is larger), the target assumed by
  `PTR_SIZE = 8` and `PTR_ALIGN = 8`; a target with a smaller cap differs.
- **The "more defined" order ignores provenance.** `byte_le`/`value_le` only order `Uninit`
  below everything; MiniRust also has `Init(d, None) ≤ Init(d, Some p)` and pointers with
  added provenance (`spec/lang/representation.md`). `decode_value_mono` is therefore weaker
  than MiniRust's monotonicity law. Not a semantic difference.
- **Untyped values.** VerusBelt's values carry no type, and there is no `Program::check_wf`:
  `NdInt`, `MultOp`, `MkVariant` and the value-level `Proj`/`VariantTag`/`VariantData` have no
  MiniRust counterpart, and `encode_value` of an ill-formed value wraps integers and picks
  variant 0 for a negative tag. Only the typing gives MiniRust's well-formedness (and
  `TransmuteOp` checks its operand).
- **`Case` has no fallback.** `Case (MLit (VInt i)) el` is stuck outside `[0, length el)`;
  MiniRust's `Switch` always has an `otherwise` target. A `Switch` is translated with
  comparisons (more UB in VerusBelt, harmless).
- **`GetDiscr`** reads each branch of the discriminator at `BinOp OffsetInbOp #l #offset`
  (`discr_expr`), as MiniRust's `ptr_offset_inbounds`; the reads of a well-formed
  discriminator have a positive size (`discr_uniform_pbb`, MiniRust's `IntType::check_wf`).
  The alignment of `Free` (B2) and the pointer comparisons (B4) are fixed too.
- **Place alignment** (audit B5, fixed on `minirust-fixes-3`): a place evaluates to its
  address and MiniRust's `Place.aligned` (`pe_place_a`), computed at each dereference with
  `AlignedOp` from the layout of the referent (static for sized types and slices, `AlignOfOp`
  of the metadata otherwise) and kept by the projections; accesses use the checked address
  (`pe_addr`), `AddrOf` ignores the flag (`pe_ptr`); the root of a local (`PLocal`, `PEAt`)
  is aligned, as MiniRust's `Local`. Index places with a runtime index use the path
  expression itself (`px_expr`), whose paths are closed (`lty_wf`). Remaining deviations of
  the place layer: the pointer loads inside a place program (`ptr_load_expr`, at the raw
  pointer type) do not check the loaded pointer (MiniRust's `Deref` loads it at its
  `PtrType`, so a place through a dangling reference without an access, e.g.
  `&raw const (*r).f`, is UB in MiniRust and not in VerusBelt); the check is an explicit
  program wrapper (`pe_check`) rather than part of the access steps.
- **Index places** (`PEIndex px sz p`, `typing/place_expr.v`, the step `PSliceAt` of a focused
  slice element in `typing/lpath.v`): MiniRust's `PlaceExpr::Index`
  ([MiniRust link, expressions.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md#L301-L327))
  computes the offset `index * elem_size` and is UB when the index is out of bounds (`index < 0
  || index >= count`, the count from the array type or the slice metadata). VerusBelt's place
  program (`index_ptr`) reads the count from the metadata of the pointer to the slice (the slice
  place of an array has the static count, `PEUnsize n`) and is stuck unless `index < count`; the
  index is a `usize`, so `index < 0` cannot happen. The typing rules that focus an element have the
  precondition `i < length` and the premise that the program has the metadata of the slice at the
  position of the focus (`wp_meta (pctx_pos K) = true`; `lty_wknode` of `SliceAtLty`). Remaining
  deviation: the offset is `OffsetOp`, not `ptr_offset_inbounds` (as the right part of a split,
  `PESubR`).
- **The field of a trait-object tail** (`PETail hend ls p`, `typing/place_expr.v`): MiniRust's
  `PlaceExpr::Field` of the unsized last field of a tuple computes its offset from the metadata
  of the root pointer, `sized_head_layout.tail_offset(compute_align(tail, meta))`
  ([MiniRust link, expressions.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md#L271-L299),
  [MiniRust link, types.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md#L209-L214));
  VerusBelt's place program does the same at a tail of a trait-object kind: `tail_offset` rounds
  the end of the head up to the alignment computed by `AlignOfOp` of the metadata (`pe_align`), by
  `IntOp IAdd`, `ISub`, `IRem` on `usize` (libspecr's `Size::align_to`,
  [libspecr link, size.rs](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/size.rs?plain=1#L72-L76));
  the other fields, and slice tails (whose alignment is static), keep the static offset of
  `PEField`. The drop programs compute the same offset (`field_addr_expr`,
  `tail_offset_of_align`).
- **Calling convention**: the calls substitute the argument values (`BetaS`); the composite
  rules `type_arg_local` (the callee's argument local: `StorageLive` and the store of the
  argument) and `type_letcall_place` (the load of the argument from a place, the call, the
  store of the result into a place) type MiniRust's loads and stores of `create_frame`,
  `eval_argument` and `Return` explicitly (`typing/call_conv.v`, example
  `typing/examples/call_conv.v`). Not modeled: the deinitialization of the caller's return
  place (`prepare_for_inplace_passing`; unobservable without `InPlace` arguments) and the ABI
  check.
- **Safe-pointer validity at loads** (audit B1): (b) done on `minirust-fixes-3`: the read,
  move and projection read rules require the lifetimes of the copied or moved type to be
  alive (`lctx_lft_alive E L (ty_lft ty)`); the memcpy rules (`type_memcpy_copy_place_instr`,
  `type_memcpy_move_place_instr`) do not, since the byte copy is untyped and checks nothing
  (section on `CopyNonOverlapping`); the call rules get no such premise (their
  arguments are loaded by those rules, `type_letcall_place`). (a) on `minirust-fixes-4`:
  `MPtr (pt : ptr_type)` records MiniRust's `PtrType`, wide pointers are pointer values
  (`VWPtr`), and the typed loads (`LoadScS`, `LoadNa2S`) and the compare-and-exchange
  (`MCasFailS`, `MCasSucS`, `MCasStuckS`) run MiniRust's `check_value` on the loaded value
  in the current heap (`check_value`, `check_ptr`: stuck if the check fails); so do a
  transmutation (`UnOpS`, `un_op_check`: the result at the target type) and the
  construction of a wide pointer (`BinOpWide`, at its pointer type); the byte copy
  `MemCopy` is untyped and checks nothing (MIR's `CopyNonOverlapping`, see the section
  above); the typing rules discharge the check from the law `ty_check` of the loaded or
  constructed type (`type_transmute_instr` requires a target type whose values pass the check in every
  heap; the unsizings of shared references require the lifetimes of the result type to be
  alive). Deviations:
  - the pointer loads inside place programs (`ptr_load_expr`, at the raw pointer type) are
    not checked (MiniRust's `Deref` loads the pointer at its `PtrType`; a place through a
    dangling reference without an access, e.g. `&raw const (*r).f`, is UB in MiniRust and
    not in VerusBelt);
  - the MiniRust type of a cell (`PCell<T>`, `cell_sm`) erases the safe pointers of the
    contents (`mty_erase`), so a typed copy or move of a cell does not check the pointers
    inside it (MiniRust's `UnsafeCell` is transparent); `MaybeUninit` (`uninit_lmₛ`) erases
    them too, which is faithful (a union);
  - the boxes of the list encoding (`typing/examples/list.v`) are checked at their zero-sized
    syntactic pointee (only the non-null, aligned address), a weaker check than MiniRust's;
  - mutable references, and references to non-`Freeze` pointees, are not checked for
    dereferenceability or the size bound (`check_safe_ptr` with `full = false`); the
    other checks (non-null, aligned, inhabited, vtable) apply. A split of the ownership of a
    byte into liveness and contents (a queued follow-up) would remove this deviation;
  - `lang/lib/spawn.v`: the join loads the result at the erased type (`mty_erase m`), so the
    result of a thread is not checked at the join.
- The wrapping of `OffsetOp` (B4) is a documented deviation (row `PtrOffset`).
