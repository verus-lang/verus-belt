# Pointer addresses: pointers without provenance, and pointer comparison (design, 2026-11-15)

Design pass: branch `ptr-design`, from `memory-model` at `531e41c`. Implemented on branch
`ptr-addr` (stages 1–3; see the status below). Two user requests:

1. **Int-to-pointer casts that give a pointer with no provenance.** Today an int→pointer
   transmute is UB. MiniRust gives `ThinPointer { addr, provenance: None }`.
2. **Pointer comparison as in MiniRust.** Today pointers into different blocks compare
   nondeterministically, `==` on dangling pointers is nondeterministic, and wide pointers
   cannot be compared. MiniRust compares addresses and ignores provenance.

The paths below are relative to `src/lambda_verus/`. MiniRust paths are relative to
`~/minirust/spec/`.

## Status (branch `ptr-addr`)

The user chose all recommendations (D1 (a), D2 (a), D3 (a), D4 (a), D5 (a), D6 (a), D7 (a),
D8 (a), D9 (a), D10: do stage 3, D11: drop the premise).

- **Stage 1: done** (disjoint allocation, comparison by address). As designed, with these
  details: `alloc_ok` and `addr_free` are in `lang/lang.v`; the decision procedure is
  `alloc_ok_dec` (an `Exists` over `seqZ 1 (int_modulus usize - 1)` with `fresh_block`);
  `addr_disjoint` is in `lang/heap.v`; `meta_cmp` only compares lengths (`VInt`), since a
  wide pointer always has a length here; `wp_ptr_eq`, `wp_ptr_ne`, `wp_ptr_ord` are deleted
  (not kept as derived lemmas: no user), superseded by the pure steps `pure_ptr_ord`,
  `pure_ptr_eq`, `pure_ptr_ne`, `pure_wptr_ord`; `wp_offset_from_inb` loses its hypothesis
  `l1.1 = l2.1 ∨ d = 0` (D11). The wide raw-pointer rules are `type_wptr_rel_instr`,
  `type_wptr_eq_instr`, `type_wptr_ne_instr`, `type_wptr_cmp_instr` (with `wptr_cmp`).
  The optional `type_ptr_eq_own_instr` is not done.
- **Stage 2: done** (pointers without provenance, D1 (a), D2 (a)). As designed (§4.3),
  with these details: the decoder's provenance is a separate function `ptr_provenance` (the
  common provenance of the bytes, else none), and `decode_ptr` is
  `Some (default no_provenance (ptr_provenance bs), a)` for a non-null address `a` of initialized bytes;
  `no_provenance` is excluded in `alloc_ok` (so in `AllocS`), and `fresh_block` avoids it
  (`fresh_block_ne`); `byte_provenance_of` and its lemmas are deleted (the integer decoding
  `byte_of` is used directly). New rules `type_transmute_int_ptr_instr` and
  `type_ptr_without_provenance_instr` (`typing/minirust_ops.v`); examples `int_ptr_type`
  (int → pointer without provenance → comparison with a literal → expose) and
  `wptr_eq_type` (a wide raw-pointer comparison) in `typing/examples/minirust_ops.v`; the
  ZST access through `addr_ptr` and the int → pointer step are tests in
  `lang/minirust_tests.v` (`test_zst_no_provenance`, `test_int_to_ptr`).
- **Stage 3: done** (provenance fragment positions, D10, §6: the soundness fix). As
  designed: `provenance_frag := block * nat` and `Init (b : Z) (p : option provenance_frag)`;
  `encode_ptr l` is `zip_with Init (le_digits PTR_SIZE l.2) (ptr_frag l <$> seq 0 PTR_SIZE)`
  with `ptr_frag l i := (λ b, (b, i)) <$> provenance_of l`; `ptr_provenance` gives the block `b` only if
  the fragments of the bytes are exactly `(b, 0), (b, 1), …` (a list equality, decidable).
  So permuted pointer bytes decode to a pointer without provenance, as in MiniRust. New
  lemmas: `mapM_byte_of_zip`, `byte_provenance_zip`, `mapM_byte_of_encode_ptr`,
  `byte_provenance_encode_ptr`, `mapM_byte_of_inv`; `ptr_provenance_Some` now states the positions.
  The change stayed in `lang/minirust.v` (and one proof of `typing/minirust_ops.v`):
  `lang/fvalue.v` and the typing layer never look at the provenance of a byte.

### Limitations (user request)

- `0 as *const T` is UB (MPtr non-null; nullable raw pointer deferred).
- No exposed provenance (PointerWithExposedProvenance deferred).

## 0. Summary

- A `thin_ptr = block * Z` **already has an address**: `l.2` is the absolute integer address,
  not an offset (`lang/minirust.v:18-28, 62-63`). The heap is keyed by `(block, address)`
  (`lang/lang.v:160-161`). What we lack is (a) a rule that the live address ranges of
  different blocks are **disjoint**: `AllocS` only requires the chosen block to be empty
  (`lang/lang.v:471-477`); and (b) a way to write **"no provenance"**.
- The current semantics is **sound but imprecise** compared with MiniRust. Our
  nondeterminism covers every MiniRust execution:
  - our allocator may pick MiniRust's disjoint addresses;
  - in those executions our `EqOp` agrees with MiniRust or is nondeterministic;
  - the other differences make our model *more* UB (int→pointer, wide comparisons).
  So both items are about precision and completeness, not soundness. One exception, which
  is a real soundness-relevant gap, is listed in §6 (provenance fragments without byte
  positions).
- Recommended design (details in §4):
  - **Item 2:** add a disjointness premise to `AllocS` (MiniRust's `overlaps` check). Then
    compare pointers by address only (with metadata for wide pointers), deterministically
    and without the state. `EqOp` and `NeOp` become two more cases of `val_cmp`, and
    `val_eq`, `val_neq` and `BinOpOrdNd` are deleted. The disjointness invariant is put
    into `heap_freeable_rel`, so that ownership can prove `&a != &b`.
  - **Item 1:** reserve one block id, `no_provenance`, that is never allocated. A pointer
    without provenance is the location `(no_provenance, a)`. It is encoded with
    `Init d None` bytes; decoding gives it for bytes with no provenance or mixed provenance
    (as MiniRust does). `thin_ptr`, `Value`, the heap and every typing statement are
    unchanged. All accesses of non-zero size through such a pointer are stuck, which is
    MiniRust's "dereferencing pointer without provenance".
- For safe code, **no existing typing rule changes**. The raw-pointer comparison rules get
  deterministic specifications; their old statements remain derivable. New rules are
  added for int→pointer and for wide raw-pointer comparisons.
- Estimate: stage 1 (comparisons) about 350–450 changed lines, almost all in `lang/`.
  Stage 2 (no provenance) about 150–250 lines. Each stage triggers a full rebuild, since
  `lang/minirust.v` and `lang/lang.v` are at the root of the dependency graph. Typing
  proofs outside `typing/minirust_ops.v` are expected not to change.

## 1. What MiniRust does

### 1.1 Pointers, provenance, representation

- `ThinPointer { addr: Address, provenance: Option<Provenance> }`, and
  `Pointer { thin_pointer, metadata: Option<PointerMeta> }` (`mem/pointer.md:26-50`).
  A pointer with `provenance: None` is "invalid for all non-zero-sized accesses"
  (`mem/pointer.md:28-30`).
- `wrapping_offset` keeps the provenance and wraps the address into `usize`
  (`mem/pointer.md:55-59`).
- `PtrType` is `Ref`, `Box`, `Raw { meta_kind }`, `FnPtr` or `VTablePtr`
  (`mem/pointer.md:154-171`). Only `Ref` and `Box` are *safe* (`safe_pointee`,
  `mem/pointer.md:178-182`).
- `decode_ptr` (`lang/representation.md:112-133`):
  - an uninitialized byte → `None` (UB at a load);
  - the address is the little-endian value of the bytes;
  - the provenance is that of byte 0 if **every** byte has the same provenance **at the
    right position** (`frag.position == idx`). **Otherwise the provenance is `None`**,
    and decoding still succeeds.
  - Null is **not** rejected here.
- `encode_ptr` (`lang/representation.md:135-142`): each byte is
  `Init(b, provenance.map(|p| ProvenanceFrag { provenance: p, position: i }))`. A pointer
  without provenance becomes plain `Init(b, None)` bytes.
- A wide pointer is a pair (thin pointer, metadata) through `as_wide_pair`
  (`lang/representation.md:200-238`).
- `check_ptr` (`lang/representation.md:505-530`):
  - every pointer: the address is in range of `usize`, and the metadata is well formed;
  - safe pointers in addition: non-null, aligned, dereferenceable for the pointee size
    (size 0 is allowed even without provenance), and the pointee inhabited.
  - So a raw pointer may be null or have no provenance, and a reference to a ZST may have
    no provenance.
- Order "more defined" (`lang/representation.md:649-700`): `Init(d, None) ≤ Init(d, Some p)`,
  and on pointers, adding provenance is more defined.

### 1.2 Creating pointers without provenance

- The constant `Constant::PointerWithoutProvenance(addr)` (`lang/syntax.md:94`):
  - its value is `ThinPointer { addr, provenance: None }` (`lang/step/expressions.md:50-55`);
  - it is well formed if `addr` is in range of `usize` (`lang/well-formed.md:316-320`).
- `Transmute` (`lang/step/operators.md:85-92`, `lang/representation.md:790-802`):
  - it encodes at the old type, decodes at the new type, then runs `check_value`;
  - so an integer transmuted to a raw pointer type is a pointer with no provenance, at
    any address in range, **including 0**.
- `PointerExposeProvenance` (`lang/step/intrinsics.md:36-55`) records the provenance in
  `IntPtrCast::exposed` (`mem/intptrcast.md:23-28`) and returns the address.
- `PointerWithExposedProvenance` (`lang/step/intrinsics.md:56-76`) calls `int2ptr`
  (`mem/intptrcast.md:30-41`):
  - it **predicts** (angelic choice) a provenance that is `None` or already exposed;
  - "if there *exists* a choice … that makes program behavior well-defined, that is the
    choice that will be made" (`mem/intptrcast.md:7`).

### 1.3 Allocation (basic memory model)

- Each allocation records its base address `addr`, its `align`, its `kind` and `live`.
  Dead allocations are kept, and ids are never reused (`mem/basic.md:26-41, 44-58,
  137-138`).
- `allocate` (`mem/basic.md:92-142`) picks the base address by *demonic* nondeterminism,
  under these constraints:
  - `addr > 0`;
  - aligned;
  - `addr + size` in range of `usize`;
  - **not overlapping any live allocation**.
- `overlaps` (`mem/basic.md:71-84`) counts two allocations as overlapping if their ranges
  intersect, **or if their base addresses are equal**. The second case only matters for
  zero-sized allocations.
- If no address is possible, the result is "no behaviour" (a FIXME: OOM,
  `mem/basic.md:104-107`).
- `deallocate` requires the pointer to point to the start of a live allocation, with the
  same size and alignment (`mem/basic.md:144-185`).
- `check_ptr` (`mem/basic.md:197-225`):
  - size 0 → always fine, with or without provenance;
  - otherwise the access is UB without provenance, UB for a dead allocation, and must be
    in bounds of the allocation of the provenance.
- `signed_dereferenceable` (`mem/interface.md:116-125`).

### 1.4 Pointer comparison

- `BinOp::Rel(rel_op)` covers `Lt, Gt, Le, Ge, Eq, Ne, Cmp` (`lang/syntax.md:191-208`).
  On `Type::Ptr` it is `compare_ptr` (`lang/step/operators.md:355-372`).
- `compare_ptr` (`lang/step/operators.md:341-352`):
  - lexicographic: first `thin_pointer.addr`, then the metadata;
  - `ElementCount` metadata is compared as integers, and `VTablePointer` metadata by address;
  - **provenance is ignored**;
  - mismatching metadata is a `panic!` (a spec bug, impossible in a well-formed program).
- `eval_rel_op` (`lang/step/operators.md:322-339`): `Eq` is `ord.is_eq()`, `Ne` is
  `ord.is_ne()`, `Cmp` is `-1/0/1 : i8`. So equality is just one more case of the same
  ordering.
- The comparison is deterministic, never UB, and does not depend on the state: dangling
  pointers compare by address too.
- `PtrOffsetFrom { inbounds: true }` (`lang/step/operators.md:420-452`) checks
  `signed_dereferenceable` from both pointers. It does not compare provenances
  explicitly; with disjoint allocations, the check forces the same allocation when the
  distance is non-zero.

## 2. What we do now

### 2.1 Values, bytes, decoding

- `block := positive`, `thin_ptr := block * Z`. `l.1` is the provenance (MiniRust's `AllocId`)
  and `l.2` the absolute address (`lang/minirust.v:62-63`). Header comment:
  `lang/minirust.v:18-32`.
- `AbstractByte := Uninit | Init (b : Z) (p : option block)` (`lang/minirust.v:215-217`).
  There is **no position** in the provenance fragment.
- `Value` has `VPtr (l : thin_ptr)` (`lang/minirust.v:229-235`). A wide pointer is
  `VTuple [VPtr l; VInt n]` (`ptr_value`, `prophecy/syn_type.v:787-788`), at
  `fat_mty = MTuple [(0, MPtr); (PTR_SIZE, MInt usize)]` (`prophecy/syn_type.v:784-785`).
- `encode_ptr l` gives the bytes `Init d (Some l.1)` (`lang/minirust.v:1256-1257`).
- `decode_ptr` (`lang/minirust.v:1268-1277`) succeeds only if:
  - byte 0 is `Init _ (Some b)`, and
  - **every** byte has provenance `Some b` (`byte_provenance_of`, `lang/minirust.v:1260-1264`), and
  - the address is **non-null**.
  It fails otherwise, so no provenance, or mixed provenance, is UB.
- Integer decoding ignores provenance (`byte_of`, `lang/minirust.v:1227-1228`), so a
  pointer read as an integer gives its address.
- There is a single pointer `mty`, `MPtr`, for references, boxes **and raw pointers**
  (`syn_mty thin_ptrₛ = MPtr`, `prophecy/syn_type.v:845`).
  - `val_wf MPtr (VPtr l) := ptr_valid l`, that is `0 < l.2 < 2^(8·PTR_SIZE)`
    (`lang/minirust.v:196-198, 1185`).
  - So **raw pointers cannot be null** either.
  - The null niche reads `MPtr` as `VRInt 1 modulus` (`PBPtr`, `lang/minirust.v:629`).
- Lemmas about the bytes of pointers (all in `lang/minirust.v`):
  - `decode_encode_ptr` (`:1474`);
  - `decode_ptr_canon` (`:1616`, in the interface manifest at `tools/interface/manifest.txt:254`;
    it has no users);
  - `decode_ptr_Some` (`:1632`, used at `:1659, 1693, 1889, 1917, 2128`);
  - `mapM_byte_provenance_of(_byte_of)` (`:1467, 1812`).
- The byte order `byte_le` only has `Uninit ≤ _` (`lang/minirust.v:224-226`). This is
  coarser than MiniRust's order, and enough for the monotonicity lemmas (`:1666-1701`).

### 2.2 Semantics (`lang/lang.v`)

- The state is `gmap thin_ptr (lock_state * abyte) * bool` (`:160-161`).
- `shift_thin_ptr` (`+ₗ`) adds to the address and keeps the block (`:282`). `thin_ptr_aligned` uses
  the address (`:295`).
- `AllocS` (`:471-477`) needs:
  - `0 < n`, `a` a power of two;
  - `∀ m, σ.1 !! (l +ₗ m) = None`: **only the bytes of the chosen block `l.1` around
    `l.2` must be absent.** Another block may hold the same addresses, and a freed
    block id may be reused;
  - `l` aligned, and `ptr_valid_range l n`.
- `AllocOomS` (`:481-486`) only fires when `int_modulus usize ≤ a + n`.
- `alloc_fresh` (`:842-850`) uses `fresh_block` (`:826-829`) at the address `a`.
- `FreeS` (`:490-496`): the block holds exactly `[l.2, l.2+n)`, which is MiniRust's
  "pointer to the start, same size". The alignment check is that `l` is aligned.
- Comparisons in `bin_op_eval σ` (`:366-405`):
  - `BinOpOrd` with `val_cmp` (`lang/minirust_ops.v:170-176`) only covers pointers into
    the **same block**, compared by address;
  - `BinOpOrdNd` (`:378-380`) gives any result for pointers into different blocks;
  - `EqOp` and `NeOp` use `val_eq σ` / `val_neq` (`:329-353`). Equal locations give
    `true`. Different locations give `false`, or anything if either byte is unallocated
    (`LocUnallocL/R`, the λRust comment at `:333-339`);
  - wide pointers (tuples) have no case, so comparing them is stuck.
- The comparisons depend on `σ`, hence `val_eq_state` and `bin_op_eval_state`
  (`:923-946`).
- `BinOpOffsetFrom` with `inbounds` requires `l1.1 = l2.1 ∨ distance = 0` (`:397-404`).
- `UnOpS` (`:586-588`) runs `un_op_eval` (`lang/minirust_ops.v:283-299`):
  - `TransmuteOp m1 m2` is `decode_value m2 (encode_value m1 v)`; an integer transmuted
    to `MPtr` is stuck, by `decode_ptr`;
  - `ExposeOp` returns `l.2` and records nothing.
- `MemCopy` copies the bytes verbatim, with their provenance (`:571-578`).

### 2.3 Program logic

- The physical heap is related to the ghost state by `heap_ctx σ` (`lang/heap.v:180-186`):
  - `bytes_ctx`, the byte points-to `l ↦b bs`;
  - the freeable map `heap_freeableUR = gmap block (frac * gmap Z ())` (`:35-36`);
  - `heap_freeable_rel σ hF` (`:51-53`): every freeable block has exactly the bytes of
    its map;
  - `heap_freeable_rel_dom` (`:446`) shows that it depends only on `dom σ.1`.
- The weak pointer specifications (`lang/lifting.v`):
  - `wp_ptr_eq`, `wp_ptr_ne` (`:563-589`) give only `l1 = l2 → b = true/false`;
  - `wp_ptr_ord` (`:593-611`) gives the address order only for `l1.1 = l2.1`.
- `wp_eq_thin_ptr` (`:648-680`, used by the proofmode tactic `wp_op`, `lang/proofmode.v:53-69`)
  gives the exact `bool_decide (l1 = l2)` from two points-to: allocated bytes rule out
  `LocUnalloc*`.
- `wp_alloc_bytes` (`:805-824`): progress by `decide (a + n < int_modulus usize)`, and Löb
  induction on `AllocOomS`.
- Only `lang/heap.v` and `lang/lifting.v` destruct `heap_ctx`: `heap_split`
  (`lang/lifting.v:730-731`), 17 sites in `lifting.v`, and about 23 uses of
  `heap_freeable_rel` in `heap.v`.

### 2.4 Typing (`typing/`)

- `ptr_ty : type thin_ptrₛ` (raw thin pointer, owns nothing, `typing/pptr.v:27-31`).
  `syn_val thin_ptrₛ l = Some (VPtr l)` iff `ptr_valid l` (`prophecy/syn_type.v:895`).
- `rptr_ty k : type (rptrₛ k)` has the model `thin_ptr * ptr_meta` and the value `ptr_value`
  (`typing/rptr.v:29-33, 56-58`).
- The raw-pointer comparison rules (`typing/minirust_ops.v`):
  - `type_ptr_rel_instr` (`:465-479`);
  - `type_ptr_eq_instr`, `type_ptr_ne_instr` (`:481-495`): `l1 = l2 → b = …`, otherwise
    any result;
  - `type_ptr_lt/le/gt/ge_instr` (`:497-515, 620-638`) and `type_ptr_cmp_instr`
    (`:642-660`): the address order only for the same block.
  - No example uses them (`grep` over `typing/examples`: no hits).
- `type_expose_instr` (`:545-552`, the address `l.2`).
- `type_transmute_instr` (`:970`, generic) and `type_transmute_ptr_int_instr`
  (`:1029-1040`, the address, wrapped). No int→pointer rule exists.
- The `thin_ptr` users are many, for example in `typing/`: 386 occurrences of `thin_ptr`, 521 of
  `+ₗ`, 98 of `VPtr`. In `lang/`: 75, 99 and 105. This is why the representation of
  "no provenance" must not change `thin_ptr`.

## 3. The core problem

1. **Disjointness.** The addresses `l.2` exist, but nothing makes the live ranges of two
   blocks disjoint. That is why the model cannot compare addresses across blocks:
   - with overlap allowed, a deterministic address comparison would add results that
     MiniRust never produces (two live, distinct pointers equal);
   - it would also lose the current fact "distinct live pointers are `!=`".
   So item 2 needs MiniRust's allocator constraint first.
2. **No provenance.** `thin_ptr` always has a block, and decoding requires one. We need a
   pointer value whose accesses of non-zero size are UB, but which is still a pointer for
   offsets, comparisons, ZST accesses, expose and `+ₗ`.
3. **Null raw pointers** (related to item 1: `0 as *const T`, `ptr::null()`). `MPtr` is
   shared with references and boxes, whose non-null property is used by the null niche.
   A nullable raw pointer needs a separate MiniRust type (`PtrType::Raw`).
4. **Angelic int2ptr** (`PointerWithExposedProvenance`). This cannot be expressed with the
   demonic nondeterminism of our step relation (§4.5).

Base addresses per block do **not** need to be added to the state: a block's base address
is the smallest key of its bytes. Allocations are whole blocks of positive size
(`AllocS`), and freed blocks disappear from `σ.1`, so "live allocations" is exactly
`dom σ.1`. The alignment is checked at `Free` against the address. The only per-block
facts MiniRust records that we do not, `live = false` and the non-reuse of ids, do not
matter (§4.1).

## 4. Design

### 4.1 Disjoint allocation (item 2, prerequisite)

```coq
(* lang/lang.v *)
Definition addr_free (σ : state') (a : Z) (n : nat) : Prop :=
  ∀ b i, a ≤ i < a + n → σ !! (b, i) = None.
Definition alloc_ok (σ : state') (n al : Z) (l : thin_ptr) : Prop :=
  (∀ m, σ !! (l +ₗ m) = None) ∧ thin_ptr_aligned l (Z.to_nat al) ∧
  ptr_valid_range l (Z.to_nat n) ∧ addr_free σ l.2 (Z.to_nat n).

| AllocS n a l σ : 0 < n → is_pow2 (Z.to_nat a) → 0 < a → alloc_ok σ.1 n a l → …
| AllocOomS n a σ : 0 < n → is_pow2 (Z.to_nat a) → 0 < a → (¬ ∃ l, alloc_ok σ.1 n a l) → …
```

- `addr_free` is MiniRust's `!any(|a| a.live && a.overlaps(addr, size))`. Since `0 < n`,
  the "same base address" clause of `overlaps` is implied by the intersection of the
  ranges.
- The first conjunct of `alloc_ok` (the block is empty) is kept so that the bytes of
  `init_mem` are fresh. Block reuse stays allowed.
  - That reuse is harmless: the step relation is demonic, so it also contains the
    executions that never reuse an id, which are MiniRust's executions.
  - A use-after-free that hits a reused id is defined in one execution, but UB in the
    non-reusing one, so a verified program cannot rely on it.
- **Progress** (`wp_alloc_bytes`) becomes `decide (∃ l, alloc_ok σ.1 n a l)`. This is a
  bounded existential over the addresses `[1, 2^(8·PTR_SIZE))`, with `addr_free`
  decidable through the finite `dom σ` (with `fresh_block` for the block). It needs a
  small "bounded `∃` over `Z` is decidable" lemma, constructive, so no new axiom. Option
  D5b avoids it.
- `alloc_fresh` becomes `alloc_fresh_ok : alloc_ok σ n a l → alloc_ok σ n a
  (fresh_block σ, l.2)`.
- **Invariant.**
  `addr_disjoint (σ : state') := ∀ b1 b2 i, is_Some (σ !! (b1,i)) → is_Some (σ !! (b2,i)) → b1 = b2`.
  - It is preserved by every step: only `AllocS` adds keys, and `addr_free` guards them.
    `FreeS` deletes keys. `mem_write` and `mem_alter` keep `dom` on the ranges that
    `mem_range` checked (`is_Some_mem_alter`, `lang/lang.v:820`).
  - Recommended placement (D4a): as a conjunct of `heap_freeable_rel`. Every `heap_ctx`
    destruct pattern (`(hF) "(HB & HhF & %REL & ato)"`) is then unchanged, and
    preservation goes through the existing `heap_freeable_rel_dom`,
    `heap_freeable_rel_init_mem` and `heap_freeable_rel_free_mem` (`lang/heap.v:266-300,
    446`).
  - New lemma `heap_ctx_addr_ne`:
    `heap_ctx σ -∗ l1 ↦b [b1] -∗ l2 ↦b [b2] -∗ ⌜l1.2 = l2.2 → l1 = l2⌝`, through
    `bytes_ctx_lookup`. It is what `wp_eq_thin_ptr` needs, and it lets a typing rule prove
    `&a as *const _ != &b as *const _` from ownership.
- `BinOpOffsetFrom`: the premise `l1.1 = l2.1 ∨ distance = 0` follows from the two
  `signed_deref`s plus `addr_disjoint`. It may be dropped to match MiniRust exactly, which
  is semantically a no-op in reachable states. `wp_offset_from_inb` can keep its
  hypothesis. This is optional cleanup.

### 4.2 Comparison by address (item 2)

```coq
(* lang/minirust_ops.v *)
Inductive ord_op := OrdLt | OrdLe | OrdGt | OrdGe | OrdCmp | OrdEq | OrdNe.
(* ord_result OrdEq c = VBool (bool_decide (c = Eq)), OrdNe: c ≠ Eq *)
Definition meta_cmp (m1 m2 : Value) : option comparison :=
  match m1, m2 with
  | VInt n1, VInt n2 => Some (Z.compare n1 n2)
  | VTuple [], VTuple [] => Some Eq | _, _ => None end.
Definition val_cmp (v1 v2 : Value) : option comparison :=
  match v1, v2 with
  | VInt z1, VInt z2 => Some (Z.compare z1 z2)
  | VBool b1, VBool b2 => Some (Z.compare (bool_to_Z b1) (bool_to_Z b2))
  | VPtr l1, VPtr l2 => Some (Z.compare l1.2 l2.2)                      (* compare_ptr: thin *)
  | VTuple [VPtr l1; m1], VTuple [VPtr l2; m2] =>                        (* compare_ptr: wide *)
      c ← meta_cmp m1 m2; Some (match Z.compare l1.2 l2.2 with Eq => c | c' => c' end)
  | _, _ => None end.
```

- `bin_op_ord` maps `EqOp ↦ OrdEq` and `NeOp ↦ OrdNe`. `bin_op_eval` keeps the single
  constructor `BinOpOrd`. Deleted: `BinOpOrdNd`, `BinOpEqTrue/False`, `BinOpNeTrue/False`,
  `val_eq`, `val_neq`, `val_eq_state`. `bin_op_eval_state` loses five cases.
- The comparisons no longer read the state (MiniRust's `eval_bin_op` for `Rel` takes
  `&self` but does not use the memory).
- **Wide pointers.** The value `VTuple [VPtr l; VInt n]` is also the value of an ordinary
  struct `(ptr, usize)`. Comparing such a struct is ill-formed in MiniRust (a `panic!`,
  never in a well-formed program), so giving it a result is harmless (D7a). A typed
  operator would be the alternative (D7b).
- MiniRust's `Cmp` of two thin pointers with metadata `None` corresponds to our
  `VPtr`/`VPtr` case. There are no vtable pointers in the model.
- `lang/lifting.v`:
  - `pure_eq_int`, `pure_ne_int`, `pure_eq_bool`, `pure_ne_bool` (`:509-528`) are
    reproved through `BinOpOrd`;
  - `wp_ptr_eq`, `wp_ptr_ne` and `wp_ptr_ord` become `PureExec` instances `pure_ptr_ord`
    (exact result `ord_result o (Z.compare l1.2 l2.2)`) and `pure_wptr_ord` (wide). The
    old names can be kept as derived lemmas;
  - `wp_eq_thin_ptr` keeps its statement (`bool_decide (l1 = l2)`) and is proved with
    `heap_ctx_addr_ne`.
- `typing/minirust_ops.v`: `type_ptr_eq_instr` etc. get exact specifications, for example
  `post -[bool_decide (l1.2 = l2.2)]` and `post -[cmp_int l1.2 l2.2]` (D8a). New rules:
  - `type_rptr_rel_instr k` and its instances for `rptr_ty MKLen` (lexicographic on the
    address and the length);
  - `type_ptr_eq_own_instr`: two boxes or permissions give `l1 = l2 ↔ b = true`, through
    `heap_ctx_addr_ne`. Optional.

### 4.3 Pointers without provenance (item 1)

The recommended option is D1a, a **reserved block**:

```coq
(* lang/minirust.v *)
Definition no_provenance : block := 1%positive.    (* never allocated *)
Definition provenance_of (l : thin_ptr) : option block := if decide (l.1 = no_provenance) then None else Some l.1.
Notation addr_ptr a := ((no_provenance, a) : thin_ptr).  (* MiniRust's ThinPointer { addr, provenance: None } *)

Definition encode_ptr (l : thin_ptr) := (λ d, Init d (provenance_of l)) <$> le_digits PTR_SIZE l.2.
(* decode: PTR_SIZE initialized bytes (byte_of), non-null address a;
   the block is b if every byte is Init _ (Some b), else no_provenance (none, or mixed). *)
Definition decode_ptr bs : option thin_ptr :=
  if decide (length bs = PTR_SIZE) then
    ds ← mapM byte_of bs;
    if decide (le_value ds = 0) then None else
    Some (match bs with
          | Init _ (Some b) :: _ => if mapM (byte_provenance_of b) bs is Some _ then (b, le_value ds)
                                    else addr_ptr (le_value ds)
          | _ => addr_ptr (le_value ds) end)
  else None.
```

- `lang/lang.v`:
  - `AllocS` additionally needs `l.1 ≠ no_provenance`;
  - `fresh_block` picks `fresh ({[no_provenance]} ∪ blockset)`, and `is_fresh_block` /
    `alloc_fresh` add `≠ no_provenance`.
  - No other step changes. The heap never has keys in `no_provenance`, so every non-ZST
    `Load`, `Store`, `MemCopy`, `Free`, `OffsetInbOp` with `|n| > 0`, or inbounds
    `OffsetFrom` with distance ≠ 0 through `addr_ptr a` is stuck. That is exactly
    MiniRust's `check_ptr`. ZST accesses succeed (`mem_range _ _ _ [] = True`), as in
    MiniRust (`mem/basic.md:198-203`).
  - `+ₗ` keeps `no_provenance`, like MiniRust's `wrapping_offset` (`..self`).
  - `ExposeOp` gives `a`.
  - Comparisons compare `a` (§4.2).
  - A heap invariant "no key in `no_provenance`" is **not** needed by any proof in this design.
    It could be added to `heap_freeable_rel` if a rule ever needs it.
- **Transmutes.** `TransmuteOp (MInt it) MPtr` with `int_size it = PTR_SIZE` now gives
  `VPtr (addr_ptr (int_wrap usize z))` for a non-null address. The step does not change:
  `un_op_eval` is already `decode ∘ encode`.
  - Null is still UB at `MPtr`, because `MPtr` is also the reference/box type
    (non-null, the niche).
  - Bytes with mixed provenance now decode (to `no_provenance`) instead of being UB, as in
    MiniRust.
- **`PointerWithoutProvenance(addr)`**: no new syntax. It is the literal
  `MLit (VPtr (addr_ptr a))`, well formed at `MPtr` for `0 < a < 2^(8·PTR_SIZE)`.
- **Lemmas** (`lang/minirust.v`):
  - `decode_encode_ptr` keeps its statement;
  - `decode_ptr_Some` keeps its statement;
  - `decode_ptr_canon` gets the hypothesis `l.1 ≠ no_provenance`, since bytes with mixed
    provenance decode to `no_provenance` without being its encoding. Update the manifest line.
    The lemma has no users;
  - `mapM_byte_provenance_of_byte_of` and the integer read of pointer bytes
    (`decode_int_encode_ptr`, `typing/minirust_ops.v:1016`) are re-proved with
    `provenance_of`;
  - monotonicity (`bytes_le`) is unaffected.
- **`mty_wf`, `val_wf`, `pbytes`, niches: unchanged.** `addr_ptr a` is just a valid
  `thin_ptr`.
- **Typing**:
  - `ptr_ty` can now hold `addr_ptr a`, through its existing `syn_val`;
  - new `type_transmute_int_ptr_instr`: `p ◁ᵥ int_ty it` with `int_size it = PTR_SIZE`,
    to `ptr_ty`, with specification `int_wrap usize z ≠ 0 ∧ post -[addr_ptr (int_wrap usize z)]`;
  - new `type_ptr_without_provenance_instr` for the literal.
  - A `points_to_ty` at `addr_ptr a` can never be created, since there are no bytes. So
    the `PPtr` rules (`typing/pptr.v`) are unchanged and remain sound.
  - The ZST rules that only need `l ↦b []` (`vbytes_frz_zst_thin_ptr`, `typing/pptr.v:53`)
    work for `addr_ptr a` as for any `thin_ptr`, which matches MiniRust's ZST references
    without provenance. This enables `NonNull::dangling()` and an empty `Vec`.

### 4.4 Null raw pointers (optional, D2)

`MPtr` stays non-null (D2a), so `ptr::null()` and `0 as *const T` remain UB when stored or
decoded at `MPtr`. A literal `VPtr (addr_ptr 0)` can exist as a value, but is not
`val_wf`.

D2b adds `MRawPtr` (MiniRust's `PtrType::Raw`):
- its decoding accepts the address 0;
- `val_wf` requires only the `usize` range;
- `mty_vread`/`PBRawPtr` give `VRInt 0 modulus`, so raw pointers have no niche;
- `syn_mty thin_ptrₛ` and `rptrₛ` change to `MRawPtr` (and `fat_mty` gets a raw variant);
- `ptr_ty`'s `syn_val` keeps or drops `ptr_valid`.

D2b touches every match on `mty` (`mty_size`, `mty_align`, `mty_wf(b)`, `mty_beq`,
`mty_pbytes`, `mty_vread`, encode/decode, `frepr`, `syn_mty`), and the `ptr_valid` facts
that the `PPtr` rules take from `ptr_ty_val_inv`. Estimate: 400–700 lines.

### 4.5 Exposed provenance (optional, D9)

- `ExposeOp` would have to record `l.1` in an `exposed : gset block` part of the state.
  `state` is a pair, and its second component is only used in `lang/lang.v` and
  `lang/heap.v` (12 sites), so this is affordable. `ExposeOp` then leaves `un_op_eval` and
  becomes its own head step.
- MiniRust's `int2ptr` is **angelic**. With demonic steps, "any exposed provenance or
  `None`" would make every deref of the result UB in some execution, so it would be
  useless.
- Sound encoding: an **annotation**. `WithExposedOp (b : block) e` steps to
  `VPtr (b, z)` if `b ∈ exposed ∨ b = no_provenance`, and is stuck otherwise. Since MiniRust
  picks the provenance angelically, any annotation that makes the annotated program safe
  is a valid choice, so the verification is sound.
- Typing: a persistent ghost token `exposed b` (an auth `gset`) from `type_expose_instr`,
  and a rule `int + exposed b → ptr_ty (b, z)`.
- Estimate: 300–450 lines. Recommendation: defer.

## 5. Impact on typing rules

- **Safe code: none.** References and boxes never compare their pointers in the typing
  layer (Rust's `==` on `&T` is `PartialEq` of the pointee). Their values keep `VPtr l`
  with an allocated `l.1`, and no ownership predicate mentions `val_eq`, `val_cmp` or
  `decode_ptr` directly. The facts on the bytes of pointers they use (`ptr_bytes`,
  `syn_bytes_*`, `typing/bytes_layout.v:60-130`) are stated through
  `decode_value MPtr bs = Some (VPtr l)` and keep their statements.
- **Raw pointers** (`typing/minirust_ops.v`): the seven comparison rules are restated
  with deterministic results, and their proofs get shorter (pure steps). The new rules
  are int→ptr, the literal, wide comparisons, and optionally `type_ptr_eq_own_instr`.
- **`lang/` proofs** to redo:
  - `wp_alloc_bytes` (progress);
  - `heap_alloc_bytes` (`lang/heap.v:1003`, the new `addr_disjoint` conjunct);
  - the lemmas about `heap_freeable_rel` (`lang/heap.v:245-300, 446`);
  - `wp_eq_thin_ptr`, `wp_ptr_*`, `pure_eq/ne_*`;
  - `bin_op_eval_state`;
  - the `inv_bin_op_eval` call sites (fewer constructors);
  - the decode/encode pointer lemmas in `lang/minirust.v`.
- `races.v` and `adequacy.v`: `AllocS` gains premises. The race lemmas do not invert
  `AllocS` premises (`grep`), and the initial state is the empty heap, where
  `addr_disjoint` holds trivially.
- **Build**: each stage changes `lang/minirust.v` and/or `lang/lang.v`, so it rebuilds
  everything, with the slow example `Qed`s. Use `make vos` while iterating
  (AGENT-WORKFLOW §2), and run one full `make -j8` per stage.
- **Docs and interface**:
  - `design_docs/minirust-ops.md`: the rows `Rel(Lt/…)`, `Rel(Eq)/Ne`, `Transmute`,
    `PointerWithoutProvenance`, the int→ptr bullet;
  - the header comments of `lang/minirust.v:18-32`, `lang/lang.v:36-42, 285-293`,
    `lang/minirust_ops.v:146-176`;
  - `design_docs/minirust-layout.md` (the N1 "Deviation: the addresses of distinct
    blocks may coincide");
  - `tools/interface/manifest.txt`:
    - drop `val_eq` and `val_neq` (lines 193–194; otherwise `gen_interface.py` exits 1);
    - update the comments of `val_cmp` (178), `decode_ptr_canon` (254) and the pointer
      rules (317–319);
    - add `addr_free`/`alloc_ok`, `no_provenance`/`addr_ptr` and the new rules.
  - Then regenerate `design_docs/interface.md`.

## 6. Related gap found: provenance fragments have no position

MiniRust's provenance fragment records the byte position, and decoding needs
`frag.position == idx` (`lang/representation.md:122-126`). Ours is `Some block` only
(`lang/minirust.v:217`).

- Permuting the bytes of a pointer with `MemCopy` (verbatim byte copies,
  `lang/lang.v:571-578`), for example swapping bytes 0 and 1 with two 1-byte `MemCopy`s,
  gives bytes that we decode to `(b, a')`.
- MiniRust decodes them to a pointer **without** provenance, so a dereference is UB there,
  but may be defined here if `a'` is in `b`'s range.
- In this corner our model is **more defined than MiniRust**, the unsound direction. It is
  contrived: it needs raw byte-level surgery on pointer bytes and a permission covering
  `a'`.
- Fix: `Init (b : Z) (p : option (block * nat))`, with `encode_ptr` writing
  `(l.1, i)`, and decoding requiring position `i` at byte `i`.
  - Each byte then carries a different fragment, so code comparing bytes of the same
    pointer (`fb_erase`, `frepr`, the integer reads) is affected, but not much, since
    integer decoding ignores provenance.
  - Estimate: 100–200 lines in `lang/minirust.v` and `lang/fvalue.v`.
- Recommendation: a separate item, after stage 2. Its decoder is the one from §4.3, with
  positions added.

## 7. Options, trade-offs and decisions for the user

| # | Decision | Options | Recommendation |
|---|---|---|---|
| D1 | Representation of a pointer without provenance | **(a)** reserved block `no_provenance`: no change to `thin_ptr`, `Value`, heap or typing; about 150–250 lines; but "no provenance" is a pseudo-block (a `thin_ptr` whose block is never allocated). (b) `VPtr (p : option block) (a : Z)` with a separate heap key type: the honest type, but churn over about 860 `thin_ptr` uses, 620 `+ₗ` and 200 `VPtr`; thousands of lines. (c) a new `Value` constructor `VAddr a`: every `match` on `Value`/`FValue` gets a case; `+ₗ`, comparisons, expose and ZST accesses need new cases (ZST loads through `VAddr` would stay UB, conservative); 500–900 lines. | **(a)** |
| D2 | Null raw pointers | **(a)** keep `MPtr` non-null for raw pointers too (`0 as *const T` stays UB). (b) new `MRawPtr` (`PtrType::Raw`), nullable, no niche; 400–700 lines. | **(a)** now; (b) as a later stage if `ptr::null()` is needed |
| D3 | Pointer comparison | **(a)** disjoint allocator + address-only, deterministic comparison (MiniRust exactly). (b) address-only without disjointness: smaller, but loses "distinct live pointers are `!=`" and adds behaviours MiniRust lacks. (c) keep the current nondeterminism. | **(a)** |
| D4 | Where the disjointness invariant lives | **(a)** a conjunct of `heap_freeable_rel` (no destruct-pattern churn, preserved by its existing lemmas). (b) a new conjunct of `heap_ctx` (touches all 17 + 23 destructs). (c) only the `AllocS` premise, not in the logic (cannot prove `&a != &b`; `wp_eq_thin_ptr` has to be weakened). | **(a)** |
| D5 | Out of memory | **(a)** `AllocOomS` iff no free aligned range (precise; needs a constructive "bounded `∃` is decidable" lemma, about 30 lines). (b) `AllocOomS` always allowed (simplest; any allocation may loop, which keeps safety and loses nothing the adequacy theorem states, but is further from MiniRust's "no behaviour"). | **(a)** |
| D6 | `EqOp`/`NeOp` | **(a)** merge into `val_cmp`/`ord_op` (`OrdEq`, `OrdNe`), delete `val_eq`/`val_neq` (MiniRust's `eval_rel_op`). (b) keep the separate constructors, with address equality. | **(a)** |
| D7 | Wide-pointer comparison | **(a)** untyped `val_cmp` case on `VTuple [VPtr l; m]` (ill-formed comparisons of look-alike structs get a result, harmless). (b) a typed comparison operator carrying the pointer kind. | **(a)** |
| D8 | Existing raw-pointer comparison rules | **(a)** strengthen them in place to exact results (no example uses them; the old statements follow). (b) keep them and add `_exact` variants. | **(a)** |
| D9 | `PointerWithExposedProvenance` | **(a)** defer (stays blocked). (b) `exposed` set in the state, plus an annotation-chosen provenance (sound encoding of the angelic choice); 300–450 lines. (c) always `no_provenance` (sound, but every deref is UB). | **(a)** |
| D10 | Provenance fragment positions (§6) | **(a)** a separate item after stage 2. (b) fold into stage 2. (c) accept and document as a deviation. | **(a)** (it is a fidelity gap in the unsound direction, so do it) |
| D11 | `OffsetFrom inbounds` premise `l1.1 = l2.1 ∨ d = 0` | (a) drop it in stage 1 (MiniRust exactly; implied by disjointness). (b) keep it (more UB, conservative, no work). | **(a)** if cheap, else (b) |

## 8. Staged plan

Each stage ends with a clean full build, a regenerated `design_docs/interface.md`, the
docs updated, and a commit pushed to `share`.

1. **Stage 1: disjoint allocation and comparison by address** (D3a, D4a, D5a, D6a, D7a,
   D8a, D11).
   - `lang/lang.v`: `addr_free`, `alloc_ok`, `AllocS`/`AllocOomS`, `alloc_fresh_ok`, the
     bounded-decision lemma; `bin_op_ord` for `EqOp`/`NeOp`; delete `val_eq`, `val_neq`,
     `BinOpOrdNd`, `BinOpEq*`, `BinOpNe*`; `bin_op_eval_state`.
   - `lang/minirust_ops.v`: `OrdEq`, `OrdNe`, `meta_cmp`, the new `val_cmp`.
   - `lang/heap.v`: `addr_disjoint` in `heap_freeable_rel`, the preservation lemmas,
     `heap_ctx_addr_ne`.
   - `lang/lifting.v`: progress of `wp_alloc_bytes`, the pure comparison instances,
     `wp_eq_thin_ptr`.
   - `typing/minirust_ops.v`: exact rules, the wide rules, optionally
     `type_ptr_eq_own_instr`.
   - `lang/minirust_tests.v` tests.
   - Estimate: 350–450 changed lines. Risk: `inv_head_step` / `inv_bin_op_eval` proofs
     in `lifting.v`.
2. **Stage 2: pointers without provenance** (D1a, D2a).
   - `lang/minirust.v`: `no_provenance`, `provenance_of`, `addr_ptr`, `encode_ptr`, `decode_ptr`, and
     the pointer lemmas.
   - `lang/lang.v`: `AllocS`, `fresh_block`.
   - `typing/minirust_ops.v`: `type_transmute_int_ptr_instr`,
     `type_ptr_without_provenance_instr`, and an example in `typing/examples/minirust_ops.v`
     (`int → ptr → expose` round trip; a ZST access through `addr_ptr`).
   - `minirust-ops.md`: the rows become "implemented".
   - Estimate: 150–250 lines. Stage 2 is independent of stage 1 and can go first if
     preferred.
3. **Stage 3 (optional): provenance fragment positions** (D10, §6). 100–200 lines.
4. **Stage 4 (optional): nullable raw pointers `MRawPtr`** (D2b). 400–700 lines.
5. **Stage 5 (optional): exposed provenance** (D9b). 300–450 lines; it builds on stage 2.
