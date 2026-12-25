# VerusBelt vs MiniRust: audit of the program semantics (read-only)

Status: audit; the fixes are queued (user, 2026-12-16): B1–B5; GetDiscr in-bounds check; storage_live/storage_dead instructions (locals stay values); MiniRust calling convention as a composite rule over the primitive call; the overflow-checked result type; the TransmuteOp premise; the `array_repeat` citation. `Case` without fallback stays as it is.

- VerusBelt: `main` (audited 2026-12-16, at `e82c18be`). Paths `lang/…`, `typing/…` are
  relative to `src/lambda_verus/`.
- MiniRust: https://github.com/minirust/minirust, commit `063d784186d3252bee242217f218223205c0b568`. Paths are relative to
  `spec/`.
- Out of scope: concurrency (races, atomics, locks, threads, `Na1/Na2` phases, `MCAS`,
  `GlobalLock`, `Fork`) and aliasing models (Stacked/Tree Borrows, retag effects, `UnsafeCell`).
- Classes: **S** same; **D-doc** documented deviation; **D-new** undocumented deviation; **B** likely
  bug (VB defines what MiniRust calls UB in a way that can reach verified programs, or computes a
  different result); **M** not modelled.
- "Guess" marks claims that I did not check down to the proof.
- No files in the repo were changed and nothing was built.

## Summary table

| # | Item | VerusBelt | MiniRust | Class | Sev. | Note |
|---|---|---|---|---|---|---|
| 1 | Safe-pointer validity (`check_ptr` for `Ref`/`Box`) on loads, transmutes, `AddrOf`, `Deref`, `Validate` | `decode_ptr` `lang/minirust.v:1395`, `val_wf` `:1295`; `LoadNa2S` `lang/lang.v:562` (decode only); `pe_load` `typing/place_expr.v:91` | `lang/representation.md:505-537`, `:609-619`, `:790-803`; `lang/step/expressions.md:163-178`, `:246-264` | **B** | high | VB checks only non-null. "The typing establishes it" (`design_docs/vtables.md:894-895`) does not hold for references with an ended lifetime. |
| 2 | `Deallocate` alignment | `FreeS` `lang/lang.v:522` checks only `thin_ptr_aligned l a` | `mem/basic.md:171-173` (`align != allocation.align` is UB) | **B** | medium | Concrete typed counterexample: `↯{4} 3` with `type_delete_own_uninit_instr`. |
| 3 | `Allocate` size limit (`valid_size`, `≤ isize::MAX`) | `AllocS` `lang/lang.v:505`, `alloc_ok` `:365`: no bound; `type_new_bytes_instr` `typing/subtype.v:44`: any `n > 0` | `mem/basic.md:100-103`; `prelude/target.md` (`valid_size`) | **B** | low–med | A verified `Alloc #n #a` with `n > isize::MAX` is UB in MiniRust. |
| 4 | Results on out-of-range addresses (no wrapping) | `BinOpOffset` `lang/lang.v:423`; `val_cmp` `lang/minirust_ops.v:185`; `ExposeOp` in `un_op_eval` `:345` | `mem/pointer.md:55-59`; `lang/step/operators.md:342-352`; `lang/step/intrinsics.md:52-53` | **B** | low | `OffsetOp` is documented, but comparisons and `Expose` then give results that differ from MiniRust's. |
| 5 | Place alignment (`Place.aligned`, decided at `Deref`) | Each access checks `mty_align` of the accessed type (`LoadNa1S` `lang/lang.v:555`, etc.); `pe_addr` `typing/place_expr.v:107` | `lang/values.md:35-38`; `lang/step/expressions.md:139-145`, `:257-262`; `statements.md:23-30` | **B**/D-new | low | VB allows a field access through a root pointer that is misaligned for the root type. VB is stricter for packed types. |
| 6 | `GetDiscriminant` in-bounds offsets | `GetDiscrS` `lang/lang.v:616`, `discr_expr` `:481` (`l +ₗ offset`) | `lang/step/expressions.md:118-122` (`ptr_offset_inbounds`) | D-new | low | Same family as the documented `+ₗ` for fields. |
| 7 | Field and index projections: `ptr_offset_inbounds` | `+ₗ` (`pe_addr`) | `lang/step/expressions.md:291`, `:327` | D-doc | — | `design_docs/minirust-ops.md` (PtrOffset inbounds row). |
| 8 | `Index` place, bounds UB | no `Index`; slice steps `PESubL/PESubR/PEElem` and `MultOp` | `lang/step/expressions.md:301-329` | D-doc / M | — | `minirust-ops.md` decision 4; `interface.md` place_expr ("no MiniRust counterpart"). |
| 9 | Locals: stack allocations, `StorageLive/Dead`, dead-local UB, `Local` place | Locals are values (`PELocal e`, "junk: a value root is not in memory", `typing/place_expr.v:109`); addressable data lives in `Alloc` boxes | `lang/step/statements.md:165-200`; `lang/step/expressions.md:228-236`; `terminators.md:197-200` | D-new / M | low | Architectural. The MiniRust image of a VB program must be stated. |
| 10 | Calls: argument passing, ABI, calling convention, return | `BetaS` `lang/lang.v:500` (substitution of values); no ABI check | `lang/step/terminators.md:71-134`, `:179-229`, `:323-373` | D-doc (ABI) / D-new (value passing) | low | No typed store into callee locals, no `prepare_for_inplace_passing`, no `InPlace` arguments. |
| 11 | Start function returning, `Exit`, leak check | Program ends when the thread is a value (`adequacy.v`) | `terminators.md:301-304`; `intrinsics.md:86-101`; `mem/basic.md:283-296` | D-doc | — | `minirust-ops.md` (Exit row). |
| 12 | Allocation address choice, `overlaps` | `alloc_ok`, `addr_free`, `fn_addrs_free`, `fn_addr_ok` `lang/lang.v:353-377` | `mem/basic.md:71-124` | S | — | Includes the equal-address case for zero-sized function and vtable allocations. |
| 13 | Block (AllocId) reuse after free | `alloc_ok` needs only an empty block | ids never reused (`mem/basic.md:137`) | D-doc | — | `pointer-addresses.md:231`, `:341`. Harmless (demonic choice). |
| 14 | Zero-sized allocations | `0 < n` in `AllocS`/`FreeS` | allowed (`intrinsics.md:221`, StorageLive of ZST locals) | D-doc | — | `minirust-ops.md` (Allocate row). |
| 15 | OOM | `AllocOomS` loops | "no behaviour" (`mem/basic.md:104-107`) | D-doc | — | |
| 16 | Deallocation kind (`Stack/Heap/…`) | no kinds | `mem/basic.md:165-167` | M | — | Moot today: VB has no stack allocations, and function and vtable blocks have no bytes. |
| 17 | `check_ptr` / dereferenceable (non-zero size), dead allocation, out of bounds, no provenance | `mem_range`, `thin_ptr_alive`; `no_provenance` never allocated | `mem/basic.md:197-225` | S | — | Per-block allocations are contiguous (`init_mem`). |
| 18 | Zero-sized accesses (any pointer, but aligned) | `mem_range _ _ _ [] = True`; alignment still checked | `mem/basic.md:198-203`, `:234`, `:260` | S | — | |
| 19 | Typed load/store, alignment | `LoadNa2S`, `StoreNa2S` (`val_wf` premise) | `representation.md:600-620`; `mem/basic.md:227-274` | S (except #1, #5) | — | |
| 20 | `AbstractByte`, provenance fragments | `minirust.v:234-238` | `mem/interface.md:23-33` | S | — | `Init b p` needs `0 ≤ b < 256` at decode (`byte_of`). |
| 21 | Integer encode/decode, little-endian | `encode_int`/`decode_int` `minirust.v:1343-1355` | `representation.md:75-87` | S | — | Endianness is fixed (doc header). |
| 22 | Bool encode/decode | `minirust.v:1358-1365` | `representation.md:54-65` | S | — | Provenance ignored. |
| 23 | Thin pointer decode/encode, provenance | `ptr_provenance`, `decode_ptr`, `encode_ptr` `minirust.v:1369-1401` | `representation.md:112-142` | S except null | — | Null is rejected for all pointers: D-doc ("`0 as *const T` is UB", `minirust-ops.md`). |
| 24 | Wide pointers (`as_wide_pair`) | `VTuple [VPtr l; meta]` at `MTuple [(0,MPtr);(PTR_SIZE, MInt usize / MPtr)]` | `representation.md:157-238` | S / D-doc | — | Vtable not checked at decode (`vtables.md` §12). Null thin part is UB (D-doc). |
| 25 | Tuples (padding) | `encode_value`/`decode_value` MTuple `minirust.v:1426-1449` | `representation.md:249-276` | S | — | |
| 26 | Arrays | `array_mty`, `array_layout` `minirust.v:2547-2550` | `representation.md:287-310`; `types.md:208-211` | S | — | Same stride, size and alignment. |
| 27 | Unions (chunks) | `union_chunks`, MUnion case | `representation.md:323-343`; `expressions.md:80-88` | S | — | Chunks need not be sorted (documented in `union_layout_ok`). |
| 28 | Enums: discriminator, tagger, decode/encode | `discr_eval`, `decode_discr`, MEnum case | `representation.md:361-433` | S | — | Payload at an offset is MiniRust's one-field tuple (`minirust-layout.md` §2.1). |
| 29 | Discriminant values `Map<Int, Variant>`, `discriminant_ty` | list indexed by `0..n-1`; no `discriminant_ty` | `types.md:108-128` | D-doc / M | — | `minirust-layout.md` §2.1. Explicit and negative discriminants are not modelled. |
| 30 | Type well-formedness | `mty_wf` `minirust.v:1133`: stricter (aligned fields, taggers and discriminator reads, uniform discriminator) and looser (any int size, unsorted chunks) | `lang/well-formed.md:19-290` | D-doc | — | `minirust.v` header; `minirust-layout.md`. No packed (D-doc). |
| 31 | `IntType::align` capped by `INT_MAX_ALIGN` | `int_align` = size if pow2 `minirust.v:177` | `types.md:177-185` | D-new | trivial | Same on x86_64 (cap 16). Differs for a target with a smaller cap. |
| 32 | `LayoutStrategy`, `compute_size_and_align` | `ls_size_align` `minirust_ops.v:277` | `types.md:239-316` | S / D-doc | — | No `packed_align` (D-doc). A dyn tail is not supported (D-doc). |
| 33 | `GetDiscriminant` | `GetDiscrS`, `discr_expr` (typed `MInt` loads) | `expressions.md:106-129` | S (+#6) | — | Uninit gives UB in both. |
| 34 | `SetDiscriminant` | none: whole-variant `Store` | `statements.md:61-85` | M | — | `minirust-layout.md` §1.3 table. |
| 35 | `Deinit`, `PlaceMention`, `Validate` | none | `statements.md:50-54`, `:95-158` | M | — | `Validate` is also the validity assertion (#1). |
| 36 | `Assign` (typed copy) vs `MemCopy` | `MemCopy` verbatim, stuck on overlap | no byte copy; Assign is load-then-store (overlap is fine) | D-doc | — | `minirust-layout.md:1225-1227`. |
| 37 | Integer binops | `int_bin_op_eval` `minirust_ops.v:109` | `operators.md:187-288` | S | — | `÷`/`Z.rem` truncate; shifts are arithmetic; `mod` = `rem_euclid`. |
| 38 | `IntWithOverflow` | `int_overflow_result` | `operators.md:290-313` | S (value) / D-new (type) | trivial | MiniRust fixes the result type `with_overflow` (`types.md:351-368`). VB's rule types it at any struct layout. |
| 39 | Unary int ops, `CountOnes`, `IntToInt` | `un_op_eval` | `operators.md:20-83` | S | — | |
| 40 | `Transmute` | `TransmuteOp` | `operators.md:85-93`; `representation.md:790-803` | S (+#1) / D-new | low | No `val_wf m1 v` premise (values are untyped). |
| 41 | `GetThinPointer`, `GetMetadata` | `ThinPtrOp`, `MetaOp` | `operators.md:106-123` | S | — | |
| 42 | `ComputeSize/Align`, `VTableMethodLookup` | `SizeOfOp`, `AlignOfOp`, `VtableMethodOp`, `vtable_op_eval` | `operators.md:131-164` | S / D-doc | — | Methods indexed by position (D-doc). |
| 43 | `Rel` ops, `compare_ptr` | `val_cmp`, `meta_cmp`, `ord_result` | `operators.md:322-374` | S (+#4) | — | |
| 44 | `PtrOffset { inbounds }` | `OffsetOp` (no wrap, D-doc); `OffsetInbOp` + `signed_deref` | `operators.md:383-418` | D-doc / S | — | |
| 45 | `PtrOffsetFrom` | `BinOpOffsetFrom`, `ptr_distance` | `operators.md:420-452` | S | — | The extra explicit `isize` premise is implied in MiniRust. |
| 46 | `ConstructWidePointer` | `MkTuple` + check in the typing | `operators.md:459-474` | D-doc | — | |
| 47 | Constants | `MLit`, `&ᶠ`, `VtableAlloc`, `addr_ptr` | `expressions.md:34-57` | D-doc / M | — | No globals (M). |
| 48 | `Switch`, `Goto`, `Unreachable` | `Case` (stuck outside `[0, len)`), `If`, `stuck_term` | `terminators.md:38-57` | D-new | trivial | `Case` has no fallback. A translation must use comparisons. |
| 49 | Intrinsics `Assume`, `Abort`, `Allocate`, `Deallocate`, `Expose` | `assume`, `Abort`, `Alloc`, `Free`, `ExposeOp` | `intrinsics.md` | S / D-doc (+#2, #3) | — | |
| 50 | `RawEq`, `PrintStd*`, `PointerWithExposedProvenance`, `GetUnwindPayload`, unwind terminators | none / unwind continuation | `intrinsics.md`, `terminators.md:384-456` | M / D-doc | — | `minirust-ops.md`, `unwinding.md`. |
| 51 | Program well-formedness (`Program::check_wf`, typed expressions) | none (untyped values; `NdInt`, `MultOp`, `VariantTag/Data`, `Proj` on values have no MiniRust counterpart) | `lang/well-formed.md` | D-new | low | Architectural. Only the typing restricts values. |
| 52 | "More defined" order and monotonicity | `byte_le`/`value_le` `minirust.v:245`, `:1309` (no provenance order); `decode_value_mono` | `representation.md:649-757` | D-new | trivial (meta) | VB's law is weaker than MiniRust's (adding provenance is not covered). |
| 53 | `array_repeat` comment cites `ValueExpr::Repeat` | `lang/lang.v:1257-1265` | not in this MiniRust commit (`lang/syntax.md`) | D-new | trivial | Documentation error. |

---

## B1 (high). The validity of safe pointers is not part of the semantics, and the typing does not establish it

**MiniRust.** `check_value` / `check_ptr` (`lang/representation.md:505-537`): for `PtrType::Ref` and
`PtrType::Box`, the pointer must be non-null, aligned to the pointee alignment, dereferenceable for
the pointee size (a dead allocation is UB), the pointee must be inhabited, and the size must be at
most `isize::MAX`. This runs at:

- every typed load (`typed_load`, `:609-619`), so at every `Load` of a local or a place holding a
  reference, including the implicit loads of `Operand::Copy/Move`;
- `Transmute` (`:790-803`);
- `AddrOf` (`lang/step/expressions.md:163-178`): creating a reference to a misaligned or
  non-dereferenceable place is UB;
- `Deref` of a safe pointer (`:246-256`): dereferenceability is checked again;
- `Validate` (`statements.md:95-131`), at function entry.

**VerusBelt.** `MPtr` is the single pointer `mty` for references, boxes and raw pointers.
`decode_ptr` (`lang/minirust.v:1395-1400`) and `val_wf` (`:1295-1305`, `ptr_valid`) check only that
the address is non-null and in range. The header admits that alignment is not checked
(`minirust.v:36-39`). `vtables.md:894-895` says: "The typing establishes it, as for the
dereferenceability of safe pointers."

**Why this is a bug, not only a documented deviation.** The typing does not establish
dereferenceability for references whose lifetime has ended.

- `type_read_place_instr` (`typing/place_read.v:1976-1981`) copies a `Copy` leaf with the premise
  `lctx_lft_alive E L (pctx_lft K ⊓ κs)`.
- For an `OfTy ty` leaf, `κs = static` (`lty_rleaf_ofty`, `typing/place_res_ops.v:2343`, shown in
  `interface.md:8501`).
- So copying a `&shr{α} int` out of a box needs only the box path alive, not `α`.

In λRust/RustBelt style, ending `α` does not remove `r : &shr{α} T` from the context. The owner gets
its full ownership back and can free the referent. The sequence "borrow → end `α` → free the
referent → copy `r`" therefore looks typable (guess: I did not write the derivation). The copy is a
`Load MPtr` in VB, which is defined. In MiniRust it is a typed load of a `&T` into a dead
allocation, which is UB (`check_ptr`: "non-dereferenceable safe pointer"). The same holds for value
copies (`let r2 = r`) in VB, whose MiniRust image loads `r` from its stack local, and for passing
`r` to a function (MiniRust `Validate`s arguments at entry).

Rust's borrow checker rejects such programs. The point is that VB's soundness theorem with respect
to MiniRust would not follow: VB verifies a program that MiniRust says is UB. Alignment (and
`size ≤ isize::MAX` for slices) is likewise only "established by typing", with no stated lemma.

**Suggested fix (either).**

- (a) Semantics: give `mty` a safe-pointer case (for example `MRef (ls : lay_strategy)`, which knows
  the pointee layout) and make `LoadNa2S`, `TransmuteOp` and the place `Deref` check MiniRust's
  `check_ptr`: dereferenceable in `σ`, aligned (`ls_size_align`), and size `≤ isize::MAX`. Raw
  pointers stay `MPtr` (and could then allow null, which fixes the null deviation too). Then prove
  the read and move rules of references from the ownership.
- (b) Typing: add to the read, move and copy rules (and to the value-level uses that a MiniRust
  translation turns into loads) the premise that the lifetimes of the copied type are alive (Rust's
  liveness constraint, `ty_lfts ty`), and prove a lemma "the value of a reference type with live
  lifetimes is `check_ptr`-valid". Also document precisely which MiniRust program a VB value
  operation stands for.

## B2 (medium). `Free` does not check that the alignment equals the allocation's alignment

**MiniRust.** `deallocate` is UB if `align != allocation.align` (`mem/basic.md:171-173`).
Allocations record their alignment (`:33-34`).

**VerusBelt.** Allocations do not record their alignment. `FreeS` (`lang/lang.v:522-528`) only
requires `thin_ptr_aligned l a`. The comment there documents this choice, but not that it differs from
MiniRust.

**Concrete typed counterexample.**

- `type_new_bytes_instr` (`typing/subtype.v:44`) gives `Alloc #3 #4 : own_ty 3 (↯{4} 3)`.
- `↯{a} n` is `uninit (ulm_sz n a)` (`typing/uninit.v:54`). Its `mty` alignment is
  `uninit_align 3 4 = 1`, because 4 does not divide 3 (`lang/minirust.v:3914-3915`).
- `own_ty 3 (↯{4} 3)` is `box_ty (uninit (ulm_sz 3 4))` (`box_ty ty := own_ty (ty_bsize ty) ty`,
  `typing/uniq_drop.v:32`).
- `type_delete_own_uninit_instr` (`typing/drop_box.v:52-55`) then runs `delete [3; #(lm_align lm) = 1; l]`,
  that is `Free 3 1 l`.

VB accepts this program. MiniRust says it is UB (allocated with alignment 4, freed with 1). This is
reachable from Rust: `Layout::from_size_align(3, 4)` is valid. Any rule that frees a box at the
alignment of its current type is affected whenever that alignment differs from the allocation's.
Examples: after `uninit_align` falls back to 1, or after a write that retypes the box contents to a
type with smaller alignment (guess).

**Fix.** Record the alignment of each allocation in the state (for example in the freeable map, or a
`gmap block nat`) and add `align = allocation align` to `FreeS`. Carry the allocation alignment in
`†l…n` (and in `own_ty` / `↯{a}`, keeping `a` even when it does not divide `n`) so that the delete
rules pass the right alignment.

## B3 (low–medium). No `isize::MAX` bound on allocation sizes

**MiniRust.** `allocate` is UB if `!T::valid_size(size)`, that is `size > isize::MAX`
(`mem/basic.md:100-103`; `prelude/target.md`, `valid_size`).

**VerusBelt.** `AllocS` / `alloc_ok` (`lang/lang.v:365-367`, `:505-511`) only need a free valid
range `l.2 + n < 2^64`. An allocation with `isize::MAX < n < 2^64 - 1` can succeed (at a low
address), and `AllocOomS` otherwise loops. `type_new_bytes_instr` has no bound on `n`. The slice and
tail box rules compute sizes at run time (guess: check their preconditions).

**Fix.** Add `n ≤ int_modulus isize / 2 - 1` to `AllocS`/`AllocOomS` (no step otherwise, so it is
UB) and the premise to `type_new_bytes_instr`/`wp_alloc_bytes`. As a bonus, every live allocation
then fits `isize`, which also justifies the explicit `isize` premise of `BinOpOffsetFrom`.

## B4 (low). Unwrapped out-of-range addresses give different comparison and `Expose` results

**MiniRust.** `PtrOffset { inbounds: false }` wraps the address into `usize`
(`mem/pointer.md:55-59`). Comparisons then use the wrapped address (`operators.md:342-352`), and so
does `PointerExposeProvenance` (`intrinsics.md:52-53`).

**VerusBelt.** `OffsetOp` does not wrap (`lang/lang.v:423-424`; documented in `minirust-ops.md`,
with the claim that only accesses differ). But `val_cmp` (`minirust_ops.v:185-196`) compares the
unwrapped `l.2`, and `ExposeOp` returns the unwrapped `l.2`. Example:
`p = (b, 2^64-1)`, `q = p +ₗ 2`.

| | VB | MiniRust |
|---|---|---|
| address of `q` | `2^64+1` | `1` |
| `p < q` | `true` | `false` |
| `Expose q` | `2^64+1` (not a `usize`) | `1` |

`OffsetFromOp false` agrees, since it wraps the difference. Typed programs are protected by
`type_ptr_offset_instr` (`typing/minirust_ops.v:641`), which requires a valid result, hence the low
severity.

**Fix.** Wrap in `BinOpOffset`: `(l.1, int_wrap usize (l.2 + z))`. The stated deviation then
disappears entirely. Alternatively, make `val_cmp`/`ExposeOp` stuck on invalid addresses, and amend
the `minirust-ops.md` row.

## B5 (low; or D-new). Place alignment is per access, not MiniRust's `Place.aligned`

**MiniRust.** `Deref { operand, ty }` computes `aligned` from the alignment of `ty` (the root
pointee) (`lang/step/expressions.md:257-262`). `Field`/`Index`/`Downcast` keep the flag
(`..root`). Every `place_load` / `place_store` / `GetDiscriminant` / `SetDiscriminant` / `Deinit` of
the place, or of any projection of it, is UB if `!aligned`, and the access itself is done at
`Align::ONE` (`expressions.md:139-145`, `statements.md:23-30`).

**VerusBelt.** Each `Load`/`Store`/`MemCopy` checks `thin_ptr_aligned l (mty_align m)` of the accessed
`mty` only (`lang/lang.v:551-612`). `pe_addr` (`typing/place_expr.v:107`) has no flag. So
`(*p).f` with `p : *const (u8, u32)` at an odd address, reading the `u8`, is defined in VB and UB in
MiniRust. Conversely, a packed root allows misaligned field reads in MiniRust that are stuck in VB
(packed is not supported, D-doc).

**Impact.** Typed accesses through references and boxes are aligned at the root (but see B1). For
raw-pointer permissions on sub-places it depends on the permission rules (guess). `interface.md`
presents `pe_addr` as MiniRust's `place.ptr.thin_pointer`, which is accurate for the pointer but
not for UB.

**Fix.** Either document that VB's field accesses correspond to MiniRust raw-pointer arithmetic
followed by a `Deref` at the field type (which has exactly VB's alignment check, and also matches
the documented `+ₗ` instead of `ptr_offset_inbounds`), or add a root-alignment check to `PEDeref`
(an `assume (aligned …)`-like step).

## D-new items

- **#6 `GetDiscriminant` offsets.** MiniRust reads each discriminator branch through
  `ptr_offset_inbounds(place, offset)` (`expressions.md:118-122`), so `[l, l+offset)` must be
  dereferenceable too. VB's `discr_expr` (`lang/lang.v:481-492`) loads at `l +ₗ offset` and needs only
  the read bytes. This is more defined when `l` is before its allocation. It is the same family as
  the documented `+ₗ` for fields: extend that note to `GetDiscr`.
- **#9 Locals are values.** MiniRust locals are `Stack` allocations: `StorageLive` allocates (and
  first frees the old one), `StorageDead` and `Return` free, a dead local is UB, and ZST locals get
  unique addresses (`statements.md:165-200`, `expressions.md:228-236`, `terminators.md:197-200`,
  `:335-338`). VB's `PELocal e` is a value root (`typing/place_expr.v:109`), and addressable data
  is in `Alloc` boxes. Not unsound per se, since MiniRust has more live allocations, so its address
  choices are VB choices. But the MiniRust program a VB program stands for (where each VB value
  operation becomes a load from a local) is not written down anywhere, and B1 lives in that gap.
  Suggest a short "translation" section in `interface.md`.
- **#10 Value passing in calls.** `BetaS` substitutes values. MiniRust evaluates the arguments
  (loads, `check_value`), stores them at the caller type into fresh callee locals (resetting
  padding), deinitialises the return place (`prepare_for_inplace_passing`, which checks alignment
  and dereferenceability at the return type), and copies the result back at the callee type
  (`terminators.md:138-229`, `:323-373`). The ABI check is documented as missing; the rest is not.
- **#31 `INT_MAX_ALIGN`.** `int_align` (`minirust.v:177`) is not capped. Same as x86_64; document
  the target assumption next to `PTR_SIZE`/`PTR_ALIGN`.
- **#38 `IntWithOverflow` type.** MiniRust's result type is fixed (`types.md:351-368`: fields at
  0 and `size`, size `size + align`). `type_int_overflow_instr` accepts any struct layout `Ls`. This is
  only observable if the bytes are stored and reinterpreted. Suggest fixing `Ls` to MiniRust's
  layout in the rule, or noting it.
- **#40/#51 Untyped values.** `TransmuteOp` (`minirust_ops.v:345`) has no `val_wf m1 v` premise.
  `encode_value` of an ill-formed value silently wraps integers, and picks variant 0 for a negative
  tag (`Z.to_nat`). `NdInt`, `MultOp`, `OffsetOp`, `MkVariant` and value-level
  `Proj`/`VariantTag`/`VariantData` have no MiniRust counterpart, and VB has no `Program::check_wf`.
  Suggest adding `val_wf m1 v` to the transmute step, and noting that only the typing gives MiniRust
  well-formedness.
- **#48 `Case`** has no fallback (stuck outside `[0, len)`); `Switch` always has one. This is
  harmless (more UB). Note how `Switch` is translated.
- **#52 Order on bytes.** `byte_le`/`value_le` (`minirust.v:245`, `:1309`) only order `Uninit`
  below. MiniRust also has `Init(d, None) ≤ Init(d, Some p)` and pointers with added provenance
  (`representation.md:652-700`). So `decode_value_mono` does not state MiniRust's full monotonicity
  law. Not a semantic difference.
- **#53** `array_repeat` (`lang/lang.v:1257-1265`) cites "MiniRust's `ValueExpr::Repeat`", which
  does not exist at commit 063d784 (`lang/syntax.md` has no `Repeat`). Fix the comment.

## D-doc (for completeness; already recorded)

- `OffsetOp` does not wrap.
- Field and index projections use `+ₗ` (not inbounds).
- Null raw and function pointers are UB (`MPtr` is non-null).
- Zero-sized allocations are unsupported.
- OOM loops.
- Function and vtable allocations are made by an instruction, not at start.
- No ABI check.
- `ConstructWidePointer` is `MkTuple` with the check in the typing.
- Vtables have no trait name; methods are indexed by position; wide-pointer loads do not check the
  vtable.
- `Abort` steps to itself in the thread pool.
- No `Exit`/leak check.
- `MemCopy` is a byte copy (no MiniRust counterpart).
- No `packed`.
- `mty_wf` is stricter (alignment of fields, taggers and discriminator reads; uniform
  discriminators) and looser (int sizes, chunk order).
- Discriminants are list indices (no `discriminant_ty`).
- Block ids may be reused.
- The union coverage condition (a FIXME in MiniRust).
- Expose records nothing; no `PointerWithExposedProvenance`.

Sources: `design_docs/minirust-ops.md`, `pointer-addresses.md`, `function-pointers.md` §3.10,
`vtables.md` §12, `minirust-layout.md` §1–2, `lang/minirust.v` header.

## M (not modelled)

- Globals (`GlobalPointer`, `Program::globals`).
- `SetDiscriminant`, `Deinit`, `PlaceMention`, `Validate`.
- `Index` place with its bounds UB.
- `StorageLive`/`StorageDead`.
- `ArgumentExpr::InPlace`.
- Calling conventions and ABI compatibility.
- `PrintStdout`/`PrintStderr`.
- `RawEq`.
- `PointerWithExposedProvenance`.
- Unwind payloads (`GetUnwindPayload`).
- Explicit or negative enum discriminants.
- Deallocation kinds.
- Dyn-tail field offsets (dynamic `tail_offset`).
- `packed_align`.
- Zero-sized allocations.
- Null raw pointers.
- Concurrency and aliasing (out of scope).

## Checked and found the same (S)

- Integer operations: `int_wrap`; all 16 `IntBinOp` cases incl. the UB conditions; truncating `÷`
  and `rem`; `rem_euclid` shifts; arithmetic `>>`.
- `IntWithOverflow` values; `Neg`/`BitNot`/`CountOnes` (`Z.testbit` over `8·size` bits);
  `IntToInt`.
- `Rel` incl. `Cmp : i8`, Booleans, and wide-pointer metadata order.
- `signed_dereferenceable`; `PtrOffset { inbounds: true }`; `PtrOffsetFrom` (both flags).
- `GetThinPointer`/`GetMetadata`; `ComputeSize/Align` (`full_size_and_align` = `align_up` with lcm
  = max for powers of two).
- Int, bool, pointer, tuple, array, union and enum encode/decode, incl. provenance fragments with
  positions.
- Discriminator semantics (first matching child; ranges disjoint by MiniRust's well-formedness).
- `ValueExpr::Union`.
- The `check_ptr` access checks, zero-sized accesses, and the alignment check before them.
- Allocation addresses and `overlaps` (including zero-sized function and vtable allocations).
- Deallocation checks other than alignment and kind: double free, start pointer, size.
- `fn_from_ptr`/`vtable_from_ptr` exact-pointer lookup.
- `Assume`.
- `PointerWithoutProvenance` (non-null).
