# MiniRust layouts for structs and enums

> **Note (2026-11-06).** The types `own_bytes`, `shr_bytes` and `uniq_bytes` were renamed to `own_ty`, `shr_ty` and `uniq_ty`, and every name derived from them likewise (e.g. `shr_bytes_own` → `shr_ty_own`, `type_load_own_bytes_copy_instr` → `type_load_own_ty_copy_instr`). The old names below are historical.

Status: design only (2026-11-03, branch `memory-model` at `7304f5c`). No Coq changes yet.
Context: `design_docs/minirust-memory-model.md` (decision 8 there: "enums use a simple tag at
offset 0 for now"), `lang/minirust.v`, `lang/fvalue.v`, `prophecy/syn_type.v`,
`typing/bytes_layout.v`, `typing/ltype.v`, `typing/lpath.v`, `typing/own.v`,
`typing/value_ctx.v`, `typing/place_sum.v`, `typing/place_xprod.v`, `typing/product.v`,
`typing/uninit.v`.

There is no local copy of the MiniRust spec. The MiniRust facts below are from
`spec/lang/types.md`, `spec/lang/representation.md` and `spec/lang/operator.md` as
remembered. Check them against the current spec before implementing; the design does not
depend on the details.

## 1. Where we are, and what MiniRust has

### 1.1 Today

- `mty := MInt it | MBool | MPtr | MTuple (fields: list (nat * mty)) size |
  MEnum (variants: list mty) (tag: IntType) size`.
  - Tuples already have explicit field offsets and padding: `fields_disjoint`, fields in
    bounds, and `decode` reads each field from its slice and ignores the other bytes.
  - Enums have a tag of type `tag` at offset 0, and the payload of variant `i` at offset
    `int_size tag`.
- Sizes: `PTR_SIZE` is sealed, and `IntType` carries its size. There is no alignment at all.
- Syntactic layouts (`syn_mty`):
  - `prodₛ` and `Π!` use `seq_tuple`: fields one after the other, no padding, size
    `seq_size` = the sum of the field sizes;
  - `Σ!` uses `seq_enum`: a tag `enum_tag n` at 0, the payload right after it, and size
    `tag + max payload`.
- Many proofs use the sequential shape directly, not just the offset/size laws:
  - plain bytes: `syn_bytes_pair` (`bs = bs1 ++ bs2`), `syn_bytes_sum`
    (`bs = bt ++ bp ++ bq`);
  - fancy bytes: `frepr_seq_tuple_cons`, `syn_fbytes_pair/sum/xprod_cons`;
  - ownership: `gcont_seq_tuple_cons`, `bytes_own_pair`, `cbytes_pair`, `cbytes_sum`;
  - cells: `mcells_seq_tuple_cons`, `mcells_sum`;
  - values with cells: `val_cells_seq_tuple_cons` and the enum `val_cells`;
  - decoding: `decode_prod_cons`, `decode_assoc_l/r`, `decode_prod_unit_l/r`,
    `decode_pad_pair`;
  - sizes: `lty_size_prod` (`size (A*B) = size A + size B`);
  - place contexts: `pctx_offset`, `pctx_thin_ptr` and `pctx_expr` use `PSnd ↦ +ₗ lty_size lt1`
    and `PSum ↦ +ₗ tag_size 𝔄l`; `prod_node` puts the second child at `l +ₗ sz1`;
    `sum_node`/`view_sum` have the tag at `l`, the payload at `l +ₗ tag_size`, and the
    padding after it;
  - reading a discriminant (`type_case_oplace`, `place_deep`, `place_pshr`) is
    `case: Load Na1Ord (MInt (sum_tag 𝔄l)) (pctx_expr K p)`, a typed load of the tag at
    offset 0;
  - isomorphisms that preserve bytes (`Isoₛ` has `syn_iso_bincl`): `prod_assocₛ`,
    `prod_left/right_idₛ`, `to/of_cons_prodₛ`, `uninit_splitₛ`. `xprod_ty` is defined as
    `mod_ty to_cons_prodₛ of_cons_prodₛ (ty * Π! tyl)`, and `place_xprod.v` unfolds
    `Π! (ty :: tyl)` by the cons iso;
  - examples hard-code offsets and sizes (about 28 `+ₗ #n` and 40 `Alloc #n`/`own_bytes n`
    in `typing/examples`, and `pair_ty_mty : … = MTuple [(0, i32); (4, i32)] 8`).

### 1.2 MiniRust

- `Layout`/`Size`/`Align`. Every type has a size and an alignment (a power of two), and the
  size is a multiple of the alignment.
- `Type::Tuple { fields: List<(Offset, Type)>, size, align }`. The offsets are chosen by
  the compiler (rustc reorders fields for the default repr). The bytes not covered by a
  field are padding: they are ignored by decode, and encode writes them as `Uninit`.
- `Type::Enum { variants: Map<Int, Variant>, discriminant_ty: IntType, discriminator,
  size, align }`, with `Variant { ty: Type, tagger: Map<Offset, (IntType, Int)> }`:
  - `ty` has the size of the whole enum (in practice a tuple whose fields are at
    enum-relative offsets);
  - the tagger lists the integers to write in the padding of `ty` to mark the variant.

  `Discriminator := Known(Int) | Invalid | Branch { offset, value_type: IntType, fallback,
  children: Map<(Int, Int), Discriminator> }` is a decision tree: it reads an integer at
  `offset`, picks the child whose range `[lo, hi)` contains it, and otherwise takes the
  fallback.
  - Decoding: run the discriminator on the bytes. Uninit bytes on its path are UB
    (`None`). Then decode `variants[d].ty` on all the bytes.
  - Encoding: encode the data at `ty`, then write the tagger.
- Niches are just enums whose discriminator reads bytes of the payload. For example,
  `Option<&T>` has size `PTR_SIZE`:
  - `None` has an all-padding `ty` and the tagger `{0 ↦ (usize, 0)}`;
  - `Some` has `ty = Tuple [(0, &T)]` and an empty tagger;
  - the discriminator is `Branch {0, usize, children {[0,1) ↦ Known 0}, fallback Known 1}`.

  Validity of `&T` (non-null, aligned) is what makes this sound.
- `GetDiscriminant` (a value expression on a place) and `SetDiscriminant` (a statement)
  run the discriminator and the tagger on memory.
- Typed loads and stores require the place to be aligned to `ty.align` (UB otherwise).
  `allocate(size, align)`.
- `Type::Union { fields, chunks: List<(Offset, Size)>, size, align }`. Its value is a list
  of chunks of raw bytes, and padding outside the chunks is lost.
- `Type::Array { elem, count }` has stride `elem.size`.

### 1.3 The gaps

| MiniRust | VerusBelt today | Needed for |
|---|---|---|
| field offsets chosen by the compiler (reordering) | `seq_tuple`, fixed order | default `repr(Rust)` structs and tuples |
| `align` in layouts; padding; size rounded up to the alignment | none | any realistic size or offset, `repr(C)` |
| aligned loads and stores (UB if misaligned), `allocate(size, align)` | none | fidelity for raw pointers and unsafe code |
| `Variant { ty, tagger }`, a tag anywhere, payload not necessarily after the tag | tag at 0, payload at `int_size tag` | `repr(Rust)` enums, `repr(u8)` with fields |
| discriminator trees | one tag | multi-byte or split tags, niches |
| niches (`Option<&T>`, `Option<bool>`, `Option<NonZero>`) | none (always a separate tag) | the null-pointer optimisation, FFI-visible sizes |
| `GetDiscriminant`/`SetDiscriminant` | `Load (MInt tag)` at offset 0; a variant is written as a whole value | `match` on niche enums; in-place construction |
| unions (`MaybeUninit`) | `uninitₛ n` is all padding | byte-preserving typed copies, `MaybeUninit<T>` |
| arrays with stride | none (`vecₛ` is zero-sized); since 2026-11-05 `arrayₛ n 𝔄` with constant indices ("Arrays" below) | arrays and slices |

Our own deviation that stays: pointers are `PtrFrag l i` bytes with an abstract `thin_ptr`. They
have no integer address, so a discriminator cannot read a pointer as an integer (see D7).
(Superseded 2026-11-05 by N1: pointers are now integer addresses with provenance, see the
outcome "pointers as addresses with provenance".)

## 2. Generalising the `mty` layer

The aim: make `mty` MiniRust-shaped once, so that every later layout change (the oracle,
alignment, niches) changes only how `syn_mty` *builds* the `mty`, not `mty` itself or its
laws.

### 2.1 The new `mty`

```coq
Inductive discr : Set :=
| DKnown (t : Z)
| DInvalid
| DBranch (offset : nat) (it : IntType) (fallback : discr) (children : list ((Z * Z) * discr)).

Inductive mty : Set :=
| MInt (it : IntType) | MBool | MPtr
| MTuple (fields : list (nat * mty)) (size align : nat)
| MEnum (variants : list (mty * nat * list (nat * IntType * Z)))   (* data, data offset, tagger *)
        (d : discr) (size align : nat).

Definition mty_align : mty → nat := (* int_align it | 1 | PTR_ALIGN | align | align *).
```

- **Variants.** A variant is `(vdata, voffset, vtagger)`: its data (payload) at offset
  `voffset`, and the tagger.
  - This is MiniRust's `Variant { ty, tagger }` with the one-field tuple `ty =
    Tuple [(voffset, vdata)]` elided. With `voffset = 0` and `vdata` the full-size tuple, it is
    MiniRust exactly.
  - The elision keeps `VVariant t d` with `d` the payload value, so `syn_val`,
    `type_mk_variant_val_instr`, `VariantData` and the examples do not change.
  - MiniRust's `variants: Map<Int, _>` becomes a list indexed by the discriminant, as
    today. `discriminant_ty` is dropped: `Case` takes a `VInt`, so nothing needs it.
- **`align`** is a field of `MTuple`/`MEnum`, not computed from the fields. `repr(align)`,
  `repr(packed)` and the oracle may pick it. `int_align` and `PTR_ALIGN` are sealed, like
  `PTR_SIZE`. Exported laws: they are powers of two, `int_align it ∣ int_size it`, and
  `PTR_ALIGN ∣ PTR_SIZE`.
- **Decoding the discriminator.** `decode_discr d bs : option Z` follows the tree.
  - At a `DBranch`, it reads `slice offset (int_size it) bs` with `read_disc_int it`:
    `Some (inl z)` when the bytes decode as an integer, and `Some (inr l)` when they decode
    as a whole pointer.
  - An integer goes to the child whose range contains it, or to the fallback if none does.
  - A pointer goes to the fallback (deviation D7: pointers are non-null and have no
    address).
  - Anything else is `None`: uninit or partially overwritten bytes are UB, as in MiniRust.
- **Encode, decode.**
  - `encode (MEnum vars d sz al) (VVariant t v)`: insert `encode vdata v` at `voffset` into
    `replicate sz Uninit`, then write each tagger entry `encode_int it z` at its offset.
  - `decode`: `t ← decode_discr d bs; (vm, o, _) ← vars !! t;
    VVariant t <$> decode vm (slice o (size vm) bs)`.
- **Today's layout as an instance.**
  - Variant `i` is `(m_i, tag_size, [(0, tag, i)])`.
  - The discriminator is `DBranch 0 tag DInvalid [((i, i+1), DKnown i) | i < n]`.
  - Every alignment is 1.

  So `seq_enum` is redefined with the new constructor, and every lemma stated about
  `seq_enum` (`syn_bytes_sum`, `cbytes_sum`, `mcells_seq_enum`, …) keeps its statement.

### 2.2 Well-formedness (still decidable: `wf_mty` and `pcellₛ` need `mty_wfb`)

- **`MTuple`.**
  - `fields_disjoint`, fields in bounds (as today);
  - new: every offset is a multiple of the field's `mty_align`, `align` is a power of two
    and a multiple of each field's align, and `align ∣ size`.

  The new conditions are only needed once alignment is checked (stage L5). Until then
  they can be left out of `mty_wf`, so that `seq_tuple` with `align = 1` stays well
  formed.
- **`MEnum`.** For each variant `(vm, o, tg)`:
  - the payload is in bounds and aligned, and `vm` is well formed;
  - the tagger entries are in bounds, pairwise disjoint, disjoint from the payload range
    `[o, o + size vm)`, and each value is in range of its `IntType`.

  The payload range is the whole `[o, o + size vm)`, not just its fields: a typed `Store`
  of the whole payload writes `Uninit` over the payload's padding.
- **Discriminator correctness `discr_ok vars d`.** This is decidable by *symbolic
  evaluation*: for each variant `t`, run `d` on an abstract byte map that knows the
  tagger bytes of `t` and nothing else.
  - Each `DBranch` on `t`'s path must read exactly one tagger entry, with the same
    `IntType`.
  - The path must end in `DKnown t`.

  This "tag-only" check is enough for stages L1–L3. Stage L4 (niches) lets a branch read
  payload bytes, when the *valid range* of the payload at that position (§2.4) is
  disjoint from every child range, or contained in one.

### 2.3 The laws

All of these stay axiom-free. Only the enum case changes.

- **Length.** Unchanged.
- **Round trip** `decode m (encode m v) = Some v`:
  - the payload part is today's argument;
  - the discriminator part follows from `discr_ok`: along `t`'s path, each read sees the
    tagger bytes that encode wrote, and the payload insertion does not overwrite them,
    since they are disjoint from the payload range.
- **Monotonicity.** When `decode_discr` succeeds, it read only defined (`Init`/`PtrFrag`)
  bytes, so `bytes_le` leaves those bytes unchanged. This is the argument for the tag
  today.
- **`decode_value_wf`.** `val_wf (MEnum …) (VVariant t d) := vars !! t = Some (vm, _, _) ∧
  val_wf vm d`. The `int_in_range tag t` conjunct goes: the discriminant is now just an
  index.
- **`frepr` (fancy bytes).** `frepr_enum` becomes:
  - `length fbs = sz`;
  - `decode_discr d (erase fbs) = Some t`, where `erase` maps a byte-cell `inl _` to
    `Uninit`. If the discriminator succeeds on the erased bytes, it read no cell
    (`Uninit` would have failed), so this also says that the discriminant is in plain
    bytes;
  - `frepr R vm (slice o (size vm) fbs) d`;
  - every byte outside the payload range is plain.

  `frepr_mono`, `frepr_restrict/union` and `fv_sub/fv_upd` (`fvalue.v`) keep their
  statements, with `int_size tag` replaced by `voffset`.
- **Cells.** `mcells (MEnum …) (FVVariant t d) = mshift voffset (mcells vm d)`.
  `gcells_enum` (`gcont.v`) and the enum `val_cells` (`value_ctx.v`) change the same way.

### 2.4 Valid ranges (stage L4)

`mty_valid_range m offset it : option (Z * Z)`: an interval that contains the integer read as
`it` at `[offset, offset + int_size it)` from the encoding of *any* valid value of `m`.

- `MBool` at 0, read as `u8`: `[0, 2)`.
- An `MPtr` read whole: the pointer marker (it always goes to the fallback, D7).
- The direct tag of a nested `MEnum`: the tag values.
- Inside a field of an `MTuple`: that field's range. Elsewhere: `None` (unknown).

The soundness lemma `val_wf m v → read_disc_int it (slice offset _ (encode m v)) ∈ range` is
what `discr_ok` uses for the branches that read the payload. Cells have no niche:
`pcellₛ`'s position yields `None`, so a discriminator can never read cell bytes (this is
rustc's "`UnsafeCell` hides niches"; the `erase` formulation above also enforces it).

### 2.5 A new expression: `GetDiscr m e`

`GetDiscr m e` reads `size m` bytes at `e` (non-atomically), runs `decode_discr` of the
enum `m`, and returns `VInt t`. It is UB (stuck) if the discriminator fails.

- WP rule: `l ↦b{q} bs ∗ ⌜decode_discr d bs = Some t⌝ ⊢ WP GetDiscr m #l {v, ⌜v = #t⌝ ∗
  l ↦b{q} bs}`.
- Races: the same byte-range read as `Load`.

`Case` on a sum becomes `case: GetDiscr (syn_mty (Σ! 𝔄l)) (pctx_expr K p)`. That is
MiniRust's `GetDiscriminant`, and it makes the case rules independent of where the tag is.
`SetDiscriminant` (write the tagger in place) is only needed for building enums in place
(stage L6). Today a variant is a whole `VVariant` value written by a typed `Store`, and
that still works.

## 3. Who decides layouts (the syntactic level)

`syn_mty : syn_type → mty` stays a function: the layout is determined by the syntactic
type, so every semantic type of `𝔄` agrees (`ty_mty_eq`). The question is what
`syn_mty (Π! 𝔄l)` and `syn_mty (Σ! 𝔄l)` are.

### 3.1 A sealed layout oracle (recommended)

These follow the `PTR_SIZE` pattern: a concrete definition, sealed, with only its laws
exported.

```coq
Record mlayout := { ml_size : nat; ml_align : nat; ml_niche : niche_info }.
Definition mty_layout (m : mty) : mlayout.   (* computed; niche_info is trivial until L4 *)

(* sealed *)
Definition struct_layout (ls : list mlayout) : list nat * nat * nat.   (* offsets, size, align *)
Definition enum_layout (ls : list mlayout) : list (nat * list (nat * IntType * Z)) * discr * nat * nat.

Definition struct_mty (ms : list mty) : mty :=
  let '(offsets, sz, al) := struct_layout (mty_layout <$> ms) in MTuple (zip offsets ms) sz al.
Definition enum_mty (ms : list mty) : mty := (* similarly, with enum_layout *).
```

**Exported laws.** These are what Rust guarantees for `repr(Rust)`, and nothing more:
- `struct_mty ms` and `enum_mty ms` are well formed (offsets aligned, disjoint and in
  bounds; `align ∣ size`; each field align divides `align`; `discr_ok`);
- `struct_layout [] = ([], 0, 1)` (the unit is a ZST);
- `length offsets = length ms`.

Today's facts that are *not* laws (Rust does not promise them): field order, the absence
of padding, `size (A*B) = size A + size B`, the tag being at 0, and the payload being
after the tag.

**What the oracle depends on.** Only the field *layouts* (`mlayout`: size, align, niches),
not the field types. That is how rustc works: the layout of a generic struct is a function
of its field layouts. It also tells exactly what a byte-preserving map must preserve:
`syn_bincl f` gets one more conjunct, `mty_layout (syn_mty 𝔄) = mty_layout (syn_mty 𝔅)`
(its size component is the size conjunct it already has). With it, `prod_map`,
`psum_map`, `xprod` maps and `at_thin_ptr_map` stay byte-preserving.

**The concrete definition.**
- Stage L2: rustc's algorithm without niches: sort fields by decreasing alignment, then
  lay them out in order.
- Stage L3/L4: a tag after the largest payload, or a niche when there is one.

Which algorithm is chosen does not matter for proofs, which see only the laws. A
`Print Assumptions` stays clean (no axiom: the seal is `Local`).

**Later, a true parameter.** If we ever want the theorem "for every layout function
satisfying the laws", the oracle becomes a `Section` variable or a module functor
parameter, and `syn_mty` takes it. The proofs do not change, since they used only the
laws. This is mechanical, but touches every statement that mentions `syn_mty`, so we
defer it.

### 3.2 Alternatives

- **Explicit layouts in the syntactic type** (`xprodₛ (lay: struct_lay) 𝔄l`).
  - Pros: concrete; examples can match rustc's output byte for byte.
  - Cons: every `syn_type` match and `syn_type_beq` changes. Layouts become data that
    every rule must check for well-formedness (so `Π!` rules get side conditions). Two
    `Π!` types with different layouts are different types, so `xprod_subtype` needs equal
    layouts. And somebody (a frontend) has to supply the layouts.

  This is a good fit for `repr(C)`/`repr(u8)` (computed, not chosen), not for
  `repr(Rust)`.
- **Axioms** (`Parameter struct_layout` + `Axiom`s). Equivalent to the sealed definition,
  but it adds assumptions to every theorem. The seal gives the same abstraction for free.

### 3.3 `repr(C)` vs default

- **Default (`repr(Rust)`)**: the oracle. It is used for `prodₛ`, `Π!` and `Σ!`.
- **`repr(C)`** (later, L6): a *transparent* algorithm (fields in order, each rounded up
  to its alignment, size rounded up to the struct alignment), as a separate syntactic
  constructor or a `repr` flag on `xprodₛ`/`xsumₛ`.
  - Its offsets are still symbolic, since `int_align` and `PTR_ALIGN` are sealed.
  - The laws make the common cases provable. For example, `(i32, i32)` is at offsets 0
    and 4 with size 8, because `int_align i32 ∣ 4`.
  - This is how examples that want concrete numbers get them.

### 3.4 The payloads of enum variants

With `Σ! 𝔄l`, the payload of variant `i` is a value of the *type* `𝔄_i`. It is laid out
as a standalone `𝔄_i` (its own `syn_mty`), contiguously at `voffset_i`. A `PSum` hole is
then a place of type `𝔄_i` at `l +ₗ voffset_i`, so every leaf rule applies to it unchanged.

- Consequence: the tagger may not live in the payload's padding (a typed `Store` of the
  whole payload clobbers it). So rustc's layout of `enum E { A(u8, u32), B }` (tag at 0,
  `u8` at 1, `u32` at 4, size 8) is *outside* the space our laws allow: ours needs size 12.
- In Rust a variant payload is never a standalone value or a place, so rustc can
  interleave. Matching that would need variant places that go to the *fields* of a variant
  directly (`PSumField tyl i j`), whose offsets are enum-relative: MiniRust's full-size
  `Variant.ty`.
- The `mty` of §2.1 already allows this (`voffset = 0`, a full-size tuple). Only the
  syntactic level and the sum places would change, so it is deferred (L6).
- Proofs about programs that do not depend on layout (all safe code) transfer anyway. The
  restriction matters only for claims about exact sizes.

## 4. Impact on the typing layer

### 4.1 Offsets and sizes are centralised

New definitions (in `bytes_layout.v`), each defined from `syn_mty`, so they are
oracle-sealed values:
- `prod_offset1 𝔄 𝔅`, `prod_offset2 𝔄 𝔅`: the two offsets of a pair;
- `xprod_offset 𝔄l j`: the offset of field `j`;
- `sum_offset 𝔄l i`: the payload offset of variant `i`;
- `sum_tagger 𝔄l i`: the tagger of variant `i`;
- `pads m`: the padding ranges of a tuple or of a variant, i.e. the complement of the
  payload and tagger ranges.

`lty_size_prod` (an additive size) is replaced by the bounds lemmas `prod_offset1 + size 𝔄 ≤
size (𝔄*𝔅)`, the same for `offset2`, and the disjointness of the two fields.

**`pctx_offset`, `pctx_thin_ptr`, `pctx_expr`** (`lpath.v`):
- `PFst` becomes `+ₗ prod_offset1` (it is 0 today, and the code relies on that);
- `PSnd` becomes `+ₗ prod_offset2` (today `lty_size lt1`);
- `PSum tyl i` becomes `+ₗ sum_offset 𝔄l i`, which now depends on `i` (today `tag_size`).

The proofs about `pctx_thin_ptr` (`pctx_thin_ptr_plug`, `pctx_offset` vs `pctx_thin_ptr`, `wp_pctx_expr`)
change only in the arithmetic.

### 4.2 Splitting lemmas: one generic lemma per constructor

The real work is replacing the sequential splitting lemmas by *generic* ones over an
arbitrary well-formed `MTuple`/`MEnum`. These can be written and proved **before** any
layout changes (stage L1/L2a), and then the sequential versions become corollaries.

- **Plain bytes.**
  - `syn_bytes_tuple`: the bytes of a tuple are, field by field, the slices at the
    offsets, with any padding.
  - `syn_bytes_pair`: `∃ bs1 bs2, slice offset1 bs = bs1 ∧ slice offset2 bs = bs2 ∧ length bs =
    size`.
  - `syn_bytes_sum`: the tagger bytes, the payload slice at `voffset`, and arbitrary padding.
- **Fancy bytes.** `frepr_tuple_iff` already is the generic form; `frepr_seq_tuple_cons`
  is replaced by it. `frepr_enum_iff` gets the discriminator form of §2.3.
- **Ownership.**
  - `gcont_tuple`: `gcont l (MTuple fs sz al) (FVTuple fvs) ⊣⊢ ([∗ list] (o, m); fv ∈ fs;
    fvs, gcont (l +ₗ o) m fv) ∗ pad_own l (pads fs sz)`, where `pad_own l rs := [∗ list]
    (o, n) ∈ rs, pad_cell (l +ₗ o) n`. It is proved once, from `gfbytes` over disjoint
    ranges. It replaces `gcont_seq_tuple_cons`/`nil`.
  - `bytes_own_pair` and `cbytes_pair`: the two fields at `l +ₗ offset1`, `l +ₗ offset2`, and
    `pad_own`.
  - `cbytes_sum`: `tagger_own l (sum_tagger 𝔄l i)` (a `tag_cell` per entry) ∗
    `cbytes tyi y (l +ₗ sum_offset 𝔄l i)` ∗ `pad_own`. In L1 this is literally today's
    statement.
- **Nodes.**
  - `prod_node` gets the offsets and a padding conjunct: `c1 r1 … (l +ₗ o1) ∗ c2 r2 …
    (l +ₗ o2) ∗ pad_own l pads`.
  - `sum_node` and `view_sum` change the same way.

  The padding has no ghost ownership, so, like the tag and the sum padding today, the nodes
  stay mode-independent.
- **Cells and values.** `mcells_pair`, `mcells_sum`, `val_cells_seq_tuple_cons` and the
  enum `val_cells` are restated with offsets.

### 4.3 Byte-preserving isomorphisms that are lost

With an oracle (or just with alignment), these are **no longer** byte-preserving: they are
`Isoₛ` instances today, and they must be dropped as `Isoₛ` and as subtypings:
- `prod_assocₛ` (`prod_ty_assoc`);
- `prod_left_idₛ`/`right_idₛ` (`prod_ty_left/right_id`);
- `to/of_cons_prodₛ` (`isoₛ_cons_prod`).

They stay available as value-level conversions: load, rebuild with
`MkTuple`/`Proj`, store.

Consequences:
- **`xprod_ty`** must be defined directly as an n-ary product type, like `xsum_ty`
  already is, instead of `mod_ty` of the cons pair. Its ownership is the `[∗]` of the
  field ownerships, and its sharing is at `xprod_offset`.
- **`place_xprod.v`**: `tctx_unfold/fold_oplace_xprod` split `Π! (ty :: tyl)` by the cons
  iso, which is now false (the tail `Π! tyl` laid out standalone is not the tail of the
  struct). Structs need **n-ary product places**:
  - a place type `XProdLty (lts : ltyl 𝔄l)`, with a mutual list inductive `ltyl` or an
    `hlist`;
  - a context step `PXField (lts_before) j (lts_after) K`, at `xprod_offset 𝔄l j`.

  This is the "ConsLty / 6.5 Products" item of the phase 3 design. It is the largest
  single item here (every `Fixpoint` over `lty`/`pctx` in `ltype.v`, `lpath.v` and
  `pctx_acc.v` gets a case), and it also removes the "`Π!` below unique borrows" gap,
  since the folded type no longer changes.
- **Binary `ProdLty`/`PFst`/`PSnd`** stay for `prodₛ`, with oracle offsets. Once n-ary
  places exist, Rust tuples can be `Π! [A; B]`, and `prodₛ` can be reserved for internal
  pairs.
- **Survivors.**
  - `uninit_splitₛ` is restated as `↯ (syn_bsize (↯n * ↯m)) ≅ ↯n * ↯m`: padding types
    decode from any bytes, so this is byte-preserving for *any* layout. Only the size
    stops being `n + m`.
  - `empty_prod_to_unitₛ` and `uninit0_to_unitₛ` survive (both sides are zero-sized, by
    the `struct_layout []` law).
  - `at_thin_ptr_mapₛ` and `psum_map`/`prod_map` of byte-preserving maps survive, with the
    `mty_layout` conjunct of §3.1.

### 4.4 Sums

- **Reading the discriminant.** `type_case_oplace` (and `place_deep`, `place_pshr`) use
  `GetDiscr` (§2.5) on the whole sum leaf. They already own the leaf's bytes (or a
  guarded fraction for `&shr`), and the discriminator's success follows from the
  generalised `cbytes_sum`. The proof shape is unchanged: open the bytes, read, close.
- **Writing a variant.** Writing a whole `VVariant` (`type_mk_variant_val_instr` + typed
  `Store`) is unchanged.
- **Writing into the payload of an unfolded `SumLty`.**
  - Without niches (L1–L3) the tagger is separate, so payload writes are as today.
  - With niches (L4) the discriminant lives in the payload bytes. Folding `SumLty tyl i
    (OfTy ty_i)` back to `OfTy (Σ! tyl)` needs the payload bytes to be *a value of
    `𝔄_i`* (it does today too: `cbytes tyi y`). The valid-range lemma (§2.4) then gives
    the discriminator.
  - A moved-out payload (`↯`) cannot be folded back, exactly as today.
  - Mutable borrows of the payload are fine: the sum cannot be matched while the payload
    is borrowed, as in Rust.
  - Shared borrows of the payload and a discriminant read at the same time need both to
    read the same bytes. That works with fractional or guarded bytes, but `place_pshr`'s
    sum rule has to read the payload's bytes rather than a separate tag cell. This is the
    one L4 item that changes a proof structurally.
- **`tag_cell 𝔄l l i`** becomes `tagger_own l tg` (a list of int cells). For niche
  variants with an empty tagger, it is `True`.

### 4.5 `Moved`, `↯`, `Copy`, `NoCell`, cells

- `Moved`/`↯`: a moved leaf is `↯ (syn_bsize 𝔄)` at the leaf's location. That is
  independent of the layout, given the centralised offsets.
- `Copy`: copies are typed loads, which lose padding (already the case for sum padding);
  `MemCopy` keeps it. Nothing changes, but products now have padding too, and the
  `pad_own` conjuncts carry it.
- `NoCell`: unchanged.
- Cells (`gcont`, `mcells`): the offsets follow the `mty`, so they are layout-generic.
  Alignment requirement A (cells only at whole sub-value positions) is unaffected. Cells
  never carry niches (§2.4).

### 4.6 Examples

- `+ₗ #4` becomes `+ₗ #(prod_offset2 i32ₛ i32ₛ)` (a closed literal; the program is
  parametric in the sealed layout, as compiled code is in rustc's choice).
- `Alloc #8`/`own_bytes 8` become `Alloc #(syn_bsize …)`/`own_bytes (syn_bsize …)`.
- `pair_ty_mty` and the hard-coded `MTuple` tests move to `repr(C)` types (L6), or are
  restated with the laws.

The changes are syntactic, and the proofs should not change, apart from
`syn_bsize`-arithmetic side conditions (`lia` after `rewrite` with the bounds lemmas).

### 4.7 Alignment checks (stage L5)

- **Semantics.**
  - `Load`/`Store`/`MemCopy`/`GetDiscr` at `l` with `mty_align m ∤ l.2` are stuck.
  - `Alloc n a` gives offset 0, which is aligned to everything: abstract blocks are
    maximally aligned, a sound abstraction of `allocate(size, align)`.
- **Typing.** `bytes_own ty l x` gets `⌜aligned l (ty_align ty)⌝`. Field offsets are
  multiples of field alignments (an oracle law), so `pctx_thin_ptr` of an aligned root is
  aligned (one lemma). The leaf rules thread the fact through.
- **Benefit.** Fidelity for raw pointers, and for pcell/unsafe code later. Well-typed safe
  code never misaligns, so this is a pure cost for the current examples. Defer.

## 5. Decisions for the user

**D1. Who chooses layouts.**
- (a) Explicit layout annotations in `syn_type`.
- (b) A sealed oracle with exported laws (the `PTR_SIZE` pattern).
- (c) A `Section`/functor parameter (truly "for all layouts").
- (d) Axioms.

**Recommendation: (b)** for `repr(Rust)`, stated so that (c) is a mechanical switch later.
Use (a)-style transparent computation only for `repr(C)`.

**D2. The input of the oracle.**
- (a) The field `mty`s.
- (b) The field layout summaries `mlayout` (size, align, niches).

**Recommendation: (b)**: it is rustc-faithful. Add `mty_layout` equality to `syn_bincl`.

**D3. Reordering for default-repr products.**
- (a) Keep the declared order (repr(C)-like) everywhere.
- (b) The oracle may reorder.

**Recommendation: (b)**. The assoc/unit/cons isos are lost either way as soon as there is
alignment, so (a) buys little.

**D4. Alignment.**
- (a) None (align 1, reorder only).
- (b) Alignment in layouts (padding, size rounding) without alignment UB.
- (c) Also UB on misaligned access, with `Alloc` taking an alignment.

**Recommendation: (b)** in L2, and (c) as the optional stage L5.

**D5. The shape of enum variants in `mty`.**
- (a) Keep tag-at-0.
- (b) MiniRust-exact (full-size `ty`, `VVariant t (VTuple [v])`).
- (c) MiniRust with the payload offset (`vdata, voffset, tagger`), which contains (b) at
  `voffset = 0`.

**Recommendation: (c)**: `syn_val` and the variant instructions do not change.

**D6. Discriminators.**
- (a) One tag (offset, `IntType`).
- (b) MiniRust's decision trees.

**Recommendation: (b)** in the `mty` from L1. It costs little there, and its
well-formedness stays decidable by symbolic evaluation. Only tag-reading branches are
allowed until L4.

**D7. Niches, and pointer bytes.**
- When: now or later. **Recommendation: later (L4)**, with the `mty` of L1 already able to
  express them.
- How a discriminator treats pointer bytes, which we cannot read as integers:
  - (a) they go to the fallback (pointers are non-null);
  - (b) forbid branches that read pointer positions, which loses `Option<&T>`;
  - (c) give pointers integer addresses, a big change to the memory model.

  **Recommendation: (a)**. It is sound for rustc's only pointer niche (0), and it is a
  documented deviation.
- Whether to export the *guaranteed* niche law: `Option<&T>`, `Option<Box<T>>` and
  `Option<NonZero…>` have the size of `T`, with `None` all zeros. **Recommendation: only
  when an example or FFI needs it.**

**D8. How enum payloads are placed.**
- (a) Contiguous standalone payloads (`PSum` stays a place of type `𝔄_i`).
- (b) Interleaved variant fields (variant places go to fields, MiniRust's full-size
  `Variant.ty`).

**Recommendation: (a)** now, and (b) only if exact rustc sizes matter (§3.4).

**D9. `match`.**
- (a) Keep `Load (MInt tag)` at a tag offset.
- (b) A `GetDiscr m e` primitive.

**Recommendation: (b)** in L1: it is MiniRust's `GetDiscriminant`, and it makes later
layout stages invisible to the case rules.

**D10. Field offsets in programs.**
- (a) Literal offsets `#(prod_offset2 …)`.
- (b) A `Field m j e` expression.

**Recommendation: (a)**: `pctx_expr` already builds `+ₗ #n`.

**D11. Struct places.**
- (a) Keep binary `ProdLty` and recover `Π!` via cons splitting.
- (b) N-ary `XProdLty`.

(a) is impossible with real layouts. **Recommendation: (b)** (L2b).

**D12. Unions / `MaybeUninit`.** Superseded by [unions.md](unions.md) (MiniRust unions:
`MUnion`/`VUnion`, `unionₛ`/`union_ty`, union field places). `uninitₛ n` stays all-padding.

## 6. Staged plan

Each stage ends with a clean full build and a commit, as before. The key de-risking
device: **seal first, change later**. Each stage first introduces the generic definitions
and laws while the sealed implementation still computes today's layout, ports every
user to the laws, and only then changes the implementation. If all proofs use only the
laws, the last step is free.

**L1 — MiniRust-shaped `mty`, generic splitting lemmas, `GetDiscr`.**
- *Size:* about 12 files, roughly +700/−250 lines. *Risk:* low to medium (all at the
  bottom of the stack; `gmb_cells.v` has 16 `MEnum` uses).
- *Language:*
  - `minirust.v`: `discr`, the new `MEnum` and `MTuple` (with `align`, set to 1
    everywhere), `decode_discr`, `discr_ok` (tag-only, decidable), and the three laws;
  - `fvalue.v`: the `frepr_enum` of §2.3, and `fv_sub`/`fv_upd` with `voffset`;
  - `minirust_tests.v`;
  - `lang.v` and `lifting.v`: `GetDiscr` (head step, `wp_get_discr`, races).
- *Syntactic layer:*
  - `seq_enum` is restated in the new form (same layout);
  - `mcells`;
  - `bytes_layout.v`: `frepr_enum_iff`, `syn_bytes_sum`, `syn_fbytes_sum`;
  - the generic `gcont_tuple`/`gcont_enum`, `frepr_tuple`-based pair lemmas and
    `pad_own`, with the `seq_*` lemmas reproved as corollaries;
  - `gcont.v`/`gmb_cells.v`: `gcells_enum`; `value_ctx.v`: the enum `val_cells`.
- *Typing:* `place_sum.v`, `place_deep.v` and `place_pshr.v` switch `Case` to `GetDiscr`.
- *Statements above `bytes_layout.v`:* unchanged.

**L2a — Centralised offsets, products through a sealed struct oracle (still
sequential).**
- *Size:* about 25 files. *Risk:* medium-high: wide but mostly arithmetic. Keep the
  example `Qed` times in view (some `simpl`/`change (syn_mty …)` tricks rely on
  computation through `seq_tuple`).
- *Definitions:*
  - `mlayout`, `int_align`/`PTR_ALIGN` (sealed), `struct_layout` (sealed, computing
    `seq_tuple` with align 1), `struct_mty`;
  - `prod_offset1/2`, `xprod_offset`, `pads`, and the bounds lemmas.
- *Users switched to the laws:*
  - `pctx_offset/thin_ptr/expr`, `prod_node`, the views, `bytes_own_pair`/`cbytes_pair`,
    `lty_size_prod` users, `syn_bincl` (+ `mty_layout`);
  - the examples, to symbolic offsets and sizes.
- *Removed:* the assoc/unit/cons `Isoₛ` instances and the `decode_assoc`/`decode_prod_*`
  lemmas.
- *Restated:* `uninit_split`.
- *Temporary:* `xprod_ty` defined directly. `place_xprod.v` is kept by restating it with
  a *sealed sequential-tail law*, or else disabled until L2b. **Open question:** prefer
  disabling, so that no law that is false in general enters.

**L2b — N-ary struct places.**
- *Size:* 8–12 files, large edits in `ltype.v`/`lpath.v`/`pctx_acc.v`. *Risk:* high
  (nested inductive in the place types, many fixpoints).
- *Work:*
  - `XProdLty`/`PXField` with `xprod_offset`;
  - the ports of the leaf, unfold, fold and reborrow rules;
  - `place_struct.v` (`set_mid_b_type`) ported;
  - `Π!` below unique borrows comes for free.

**L2c — Real struct layouts.**
- *Size:* 1–2 files. *Risk:* low, if L2a/L2b used only the laws; any failure points at a
  proof that used the implementation.
- *Work:*
  - change the sealed `struct_layout` to sorting by alignment, with size rounding;
  - add the alignment conjuncts to `mty_wf`;
  - prove the laws.

**L3 — Enums through the sealed oracle (no niches).**
- *Size:* about 10 files. *Risk:* medium.
- *Work:*
  - `enum_layout` (sealed, computing today's layout at first);
  - `sum_offset 𝔄l i`, `sum_tagger 𝔄l i`;
  - `PSum` offsets, `sum_node`, `view_sum`, `cbytes_sum`, `tagger_own`;
  - then switch the implementation to "tag after the largest payload, aligned".

**L4 — Niches.**
- *Size:* about 8 files. *Risk:* medium-high (the `place_pshr` sum rule; the valid-range
  soundness proof over all `mty`s).
- *Work:*
  - `niche_info` in `mlayout`, `mty_valid_range` and its soundness lemma;
  - `discr_ok` with payload-reading branches;
  - `read_disc_int` and the pointer deviation (D7a);
  - the oracle uses a niche when available; the folding of sum places uses the
    valid-range lemma; the `place_pshr` sum rule reads the payload bytes;
  - optionally, the guaranteed `Option<&T>` law and an example
    (`size_of::<Option<&i32>>() = PTR_SIZE`).

**L5 (optional) — Alignment UB.**
- *Size:* about 15 files, mostly threading one pure fact. *Risk:* medium.
- *Work:* the stuck conditions on misaligned accesses, `Alloc` with an alignment,
  `aligned` in `bytes_own`, and the lemma that `pctx_thin_ptr` preserves alignment.

**L6 (later, as needed).**
- `repr(C)`/`repr(uN)` as transparent layouts, with concrete-number examples;
- `SetDiscriminant`;
- interleaved variant layouts (D8b, variant field places);
- unions/`MaybeUninit` (D12; now [unions.md](unions.md));
- the oracle as a true parameter (D1c).

**Order and effort.** L1 is useful on its own: it makes the `mty` faithful and decouples
the case rules. L2a+L2b are the bulk: most of the cost is n-ary struct places, which were
already a known gap. L3/L4 are independent of L2b. A reasonable first milestone is
L1 + L2a + L2c, with `Π!` places disabled or kept on a transitional law, then L2b.

## 7. Revision (user decisions 2026-11-03): explicit layouts

The user replaced D1/D2 (the sealed layout oracle, §3.1) by **explicit layouts as type
parameters**: "operational semantics with typed operations (`mty`); typing rules with
layouts; a well-typed program has these all in agreement". `prod`, `xprod` and `xsum` are
replaced completely by `struct_ty` and `enum_ty`. The other recommendations stand: D4 (b)
alignment in layouts now, misaligned-access UB later (L5, optional); D5 (c); D6 (b); D7
later (L4); D9 (b) `GetDiscr` in L1; D11 (b) n-ary field places; D12 no unions. D8: with
explicit layouts, interleaving can later be written as a variant payload that is itself a
`struct_ty` at offset 0; contiguous payloads are fine for now. §3 (the oracle), §4.1 (the
sealed offsets) and the L2/L3 parts of §6 are superseded by this section.

### 7.1 The `mty` layer (L1)

As §2.1, with these details:

```coq
Inductive discr : Set :=
| DKnown (t : Z) | DInvalid
| DBranch (offset : nat) (it : IntType) (fallback : discr) (children : list ((Z * Z) * discr)).
Definition tagger : Set := list (nat * IntType * Z).          (* offset, type, value *)

Inductive mty : Set :=
| MInt (it : IntType) | MBool | MPtr
| MTuple (fields : list (nat * mty)) (size align : nat)
| MEnum (variants : list (mty * nat * tagger))               (* payload, offset, tagger *)
        (d : discr) (size align : nat).
```

- **Alignment.** `mty_align`: `int_align it` (concrete: `max 1 (int_size it)`), `1` for
  `MBool`, `PTR_ALIGN` (sealed like `PTR_SIZE`, with `0 < PTR_ALIGN` and
  `PTR_ALIGN ∣ PTR_SIZE` exported), the `align` field of tuples and enums. In L1 `mty_wf`
  does not check alignment (the sequential layouts have `align = 1`); L2 adds the tuple
  conditions (offsets aligned, field alignments divide `align`, `align ∣ size`) and L3 the
  enum ones, when the sequential layouts are gone.
- **Discriminators** are evaluated by `discr_eval (rd : nat → IntType → option Z) d`: a
  branch reads `rd offset it`, goes to the first child whose range `[lo, hi)` contains the
  integer, else to the fallback; `None` is UB. `decode_discr d bs` is `discr_eval` with the
  reader `decode_int it (list_slice offset (int_size it) bs)`. Only integers are read: pointer
  bytes are UB for now (D7a, pointers go to the fallback, comes with niches in L4).
- **Well-formedness of an enum** (decidable, `mty_wfb`). For each variant `(vm, o, tg)`:
  `o + size vm ≤ size`, `mty_wf vm`; the tagger entries are in bounds, pairwise disjoint,
  disjoint from `[o, o + size vm)`, and in range of their `IntType`. Then:
  - `discr_ok`: for each variant `t`, `discr_eval (tagger_reader tg_t) d = Some t`
    (symbolic evaluation, §2.2);
  - **tag-only** (new, replaces "each branch reads a tagger entry"): every range read by a
    branch of `d` (static, `discr_reads d`) is in bounds and disjoint from the payload range
    of every variant. Then no path of `d` reads a payload byte, whatever the bytes: a write
    into the payload never changes the discriminant (needed by `frepr_upd`: the actual path
    on arbitrary bytes need not be the symbolic one), and the discriminator never reads the
    byte-cells of a payload. L4 relaxes this for niches.
- **Decode/encode**: `decode`: `t ← decode_discr d bs; (vm, o, _) ← vars !! t;
  VVariant t <$> decode vm (slice o (size vm) bs)`. `encode`: the payload inserted at `o`
  into `replicate size Uninit`, then the tagger entries. `val_wf (MEnum …) (VVariant t v)`
  is `vars !! t = Some (vm, _, _) ∧ val_wf vm v` (no tag range any more).
- **`frepr_enum`**: `length fbs = size`, `decode_discr d (erase fbs) = Some t` (`erase` maps
  a byte-cell to `Uninit`), the payload represented at `slice o (size vm) fbs`, and every
  byte outside the payload range plain. `fv_sub`/`fv_upd`/`mcells`/`gcells` use `o`.
- **`GetDiscr m e`** (MiniRust's `GetDiscriminant`). Deviation from §2.5: it does not read
  `size m` bytes — that would read the byte-cells of a payload (owned by cell borrows, not
  by `↦b`) and race with interior mutability. As in MiniRust, it reads only the bytes of the
  branches on the path: once `e` is a location `l`, a pure head step unfolds it (for
  `m = MEnum _ d _ _`) into `discr_expr d l`: per branch, `let: "z" := Load Na1Ord (MInt it)
  #(l +ₗ offset)` and comparisons on `"z"`; `DKnown t` is `#t`; `DInvalid` is stuck. So the
  races and the adequacy are those of `Load` (the new head step is pure).
  - `wp_get_discr`: for chunks `cs : list (nat * list abyte)` with
    `discr_eval (chunks_reader cs) d = Some t`,
    `{{{ [∗ list] c ∈ cs, (l +ₗ c.1) ↦b c.2 }}} GetDiscr m #l {{{ RET #t; same }}}`;
  - `wp_get_discr_guarded`: the chunks guarded by `G`, with `£(2 * d * discr_depth)`.
  - The case rules use `case: GetDiscr (ty_mty (Σ! tyl)) p of …`.

### 7.2 Layouts

```coq
Record struct_layout := SL { sl_offsets : list nat; sl_size : nat; sl_align : nat }.
Record enum_layout := EL { el_vars : list (nat * tagger);    (* payload offset, tagger *)
                           el_discr : discr; el_size : nat; el_align : nat }.

Definition sl_mty L ms := MTuple (zip L.(sl_offsets) ms) L.(sl_size) L.(sl_align).
Definition sl_wf L ms : Prop := length L.(sl_offsets) = length ms ∧ mty_wf (sl_mty L ms).
Definition struct_mty L ms := if decide (sl_wf L ms) then sl_mty L ms else sl_mty (c_layout ms) ms.

Definition el_mty EL ms := MEnum (zip_with (λ m '(o, tg), (m, o, tg)) ms EL.(el_vars))
                                 EL.(el_discr) EL.(el_size) EL.(el_align).
Definition el_wf EL ms : Prop := length EL.(el_vars) = length ms ∧ mty_wf (el_mty EL ms).
Definition enum_mty EL ms := if decide (el_wf EL ms) then el_mty EL ms else el_mty (tagged_layout ms) ms.
```

- **Well-formedness** is decidable (`mty_wfb`), w.r.t. the sizes and alignments of the
  field types. It is checked by computation when the fields have concrete sizes (integers),
  and by a tactic (`lia` after unfolding) when they involve `PTR_SIZE`.
- **Computed layouts are helpers**:
  - `c_layout ms` (`repr(C)`): fields in order, each offset rounded up to the field's
    alignment, `align` the `lcm` of the field alignments (their max, for powers of two; 1
    for no field), `size` the end rounded up to `align`. `sl_wf (c_layout ms) ms` holds
    when the `ms` are well formed.
  - `tagged_layout ms` (`repr(C, u8)`-like): the tag `enum_tag n` at 0, every payload at
    the tag size rounded up to the maximal payload alignment, one `DBranch` on the tag.
- **Ill-formed layouts fall back to the computed layout.** So `syn_mty` stays total and
  always well formed, and `ty_mty_wf` stays unconditional. The typing rules never need
  `sl_wf`: every offset they use is read off the actual `mty`
  (`struct_offset L 𝔄l j`, `enum_offset EL 𝔄l i`), so they are correct for every `L`; `sl_wf`
  only tells that those numbers are `L`'s (`struct_offset_wf : sl_wf L ms → struct_offset L 𝔄l j
  = sl_offsets L !!! j`). For `c_layout` both branches coincide, so `struct_mty (c_layout ms)
  ms = sl_mty (c_layout ms) ms` without any wf proof (generic code, e.g. `List<T>`).
  (Rejected alternative: `struct_ty` takes a wf proof and `syn_mty_wf` becomes conditional,
  which changes the type record and every use of `ty_mty_wf`.)

### 7.3 Syntactic and semantic types

- New syntactic types `structₛ (L: struct_layout) 𝔄l` (interpreted as `plist`, like `Π!`)
  and `enumₛ (EL: enum_layout) 𝔄l` (interpreted as `psum`, like `Σ!`), with
  `syn_mty (structₛ L 𝔄l) = struct_mty L (syn_mty <$> 𝔄l)`,
  `syn_mty (enumₛ EL 𝔄l) = enum_mty EL (syn_mty <$> 𝔄l)`, and `syn_val`/`syn_fval`
  structural (`VTuple`, `VVariant i`).
- `prodₛ` (`*`), `xprodₛ` (`Π!`) and `xsumₛ` (`Σ!`) stay as **logical** syntactic types
  (they are used for prophecy variables, e.g. `uniq_cellₛ`, for ghost and tracked contents,
  and `Empty_setₛ`), like `sumₛ`, `optionₛ`: zero-sized, with `syn_val = VTuple []`. Their
  memory cases in `syn_mty`/`syn_val`/`syn_fval`/`syn_nocell` are deleted.
- `struct_ty L tyl : type (structₛ L 𝔄l)` and `enum_ty EL tyl : type (enumₛ EL 𝔄l)`: the
  ghost parts are those of `xprod_ty` (the `[∗ hlist]` of the fields, without the cons iso)
  and of `xsum_ty`; the bytes are generic (`syn_mty`). `unit_ty : type unitₛ` is defined
  directly (zero-sized).
- **Deleted**: `prod_ty`, `xprod_ty`, `unit0`, `xsum_ty`, `empty_ty`, `seq_tuple`,
  `seq_enum`, `place_xprod.v`, `prod_assocₛ`, `prod_left/right_idₛ`, `to/of_cons_prodₛ`,
  `cons_prodₛ`, `plist_mapₛ` at `Π!` (moved to `structₛ`), the `decode_prod_*`,
  `decode_assoc_*` lemmas and all `seq_*`/sequential splitting lemmas.
- **Byte-preserving maps**: `syn_bincl` gets the conjunct `mty_align (syn_mty 𝔄) =
  mty_align (syn_mty 𝔅)` (with the size, it determines `sl_wf`), so `struct_map`/`enum_map`
  of byte-preserving maps (same `L`) are byte-preserving. `uninit_split` becomes
  `↯ (n + m) ≅ cstructₛ [↯ n; ↯ m]` (its `c_layout` is `[0; n]`, size `n + m`).
- **Subtyping** `struct_subtype`/`enum_subtype`: same layout, field-wise (as `xprod`/`xsum`).
- **Helpers for examples**: `cstructₛ 𝔄l := structₛ (c_layout (syn_mty <$> 𝔄l)) 𝔄l`,
  `cenumₛ 𝔄l := enumₛ (tagged_layout (syn_mty <$> 𝔄l)) 𝔄l`, and the corresponding types
  (`cstruct_ty tyl`, `cenum_ty tyl`). An explicit layout is written `SL [0; 4] 8 4`.
  Programs use `#(struct_offset L 𝔄l j)`, `Alloc #(syn_bsize …)`; for integer fields these
  compute to numbers.

### 7.4 Struct places (L2)

- `StructLty {𝔄l} (L: struct_layout) (lts: hlist lty 𝔄l) : lty (structₛ L 𝔄l)` replaces
  `ProdLty`. This is a nested inductive through `hlist` (Coq accepts it); the `Fixpoint`s
  recurse on `lts` through `hmap`-like functions or an inner `fix`, and the proofs use a
  custom induction principle with an `HForall` hypothesis.
- Refinements: `prfn_struct (structₛ L 𝔄l) := plist (λ 𝔅, prfn 𝔅) 𝔄l` (by a nested
  recursion on the list); patterns: `PatStruct (ps: list lpat)`; paths: `list nat` (field
  `j`; `0` below pointers and sums).
- `struct_node L children r l := ([∗ hlist] child_j r_j (l +ₗ struct_offset L 𝔄l j)) ∗
  pad_own l (struct_fields L 𝔄l) (struct_size L 𝔄l)`. Mode-independent, as `prod_node`.
- Context step `PField L (lts: hlist lty 𝔄l) (j: fin (length 𝔄l)) K`, at offset
  `struct_offset L 𝔄l j`; `pctx_plug (PField L lts j K) lt = StructLty L (hlist_set lts j
  (pctx_plug K lt))` (the entry `j` of `lts` is ignored, as for `SumLty`).
- Unfolding: `OfTy (struct_ty L tyl)` is `ltype_eq` to `StructLty L (hmap OfTy tyl)`
  (owned), and behind a unique borrow by the compound body (as `prod_ofty_unfold_uniq`).
  `Π!` below unique borrows comes for free.
- Types (L2a): `struct_ty L tyl := struct_of L (fields_ty tyl)`, where `fields_ty tyl :
  type (Π! 𝔄l)` carries the ghost parts of the fields (`Π!` becomes logical) and
  `struct_of L` the bytes of `structₛ L 𝔄l`.
- Rejected alternative: a cons-list of field places inside `lty` at the logical `Π!`
  (`FieldsLty o lt lts`, under a `StructLty L` that owns the padding), which would keep the
  binary `ProdLty` proofs. A chain node owns the bytes of its fields while its folded type
  (at `Π!`) owns none, so the generic folding lemmas (by induction on `lt`, "a place gives the
  leaf of its folded type") would be false on chain nodes.

### 7.5 Enums (L3)

- `SumLty` is restated over `enumₛ EL 𝔄l` (`SumLty EL tyl i lt`, folded type
  `enum_ty EL (hlist_set tyl i (lty_fold lt))`).
- `PSum EL tyl i w K` at `enum_offset EL 𝔄l i` (read off the actual `mty`).
- `sum_node`/`view_sum`: the payload at `l +ₗ enum_offset`, and `enum_rest l m i`: the bytes
  outside the payload (tagger and padding), whose `decode_discr` (with the payload range
  erased) is `i`. It replaces `tag_cell`/`pad_cell`, and is what `GetDiscr` reads.
- `MkVariant` + typed `Store` of a whole variant are unchanged.

### 7.6 Revised staged plan

- **L1 — MiniRust-shaped `mty`, `GetDiscr`** (§7.1). `seq_tuple`/`seq_enum` (align 1) stay
  as the layouts of `Π!`/`Σ!`/`*`; the typing layer keeps its statements; the case rules
  switch to `GetDiscr`.
- **L2 — Structs.** `struct_layout`, `c_layout`, `structₛ`, `struct_ty`, `StructLty`,
  `PField`, `struct_node`, `pad_own`; the generic tuple splitting lemmas (bytes, fancy
  bytes, cells, values); tuple alignment in `mty_wf`; examples ported to `struct_ty`;
  `prod_ty`, `xprod_ty`, `place_xprod.v`, the product isomorphisms and the sequential
  tuple lemmas deleted; `prodₛ`/`xprodₛ` logical. Possibly in several merges (layouts and
  types; places; deletion).
- **L3 — Enums.** `enum_layout`, `tagged_layout`, `enumₛ`, `enum_ty`, `SumLty` over
  `enumₛ`, `enum_offset`, `enum_rest`; enum alignment in `mty_wf`; `xsum_ty`, `seq_enum` and
  the sequential sum lemmas deleted; `xsumₛ` logical; examples ported.
- **L4 — Niches** and **L5 — alignment UB**: as §6.

## Outcome: L1 (branch `proto/layout-l1`)

- **`mty`** (`lang/minirust.v`) as §7.1: `discr` (`DKnown`/`DInvalid`/`DBranch`), `tagger`,
  `MTuple fs size align`, `MEnum (variants: list (mty * nat * tagger)) d size align`,
  `mty_align`, `int_align it = max 1 (int_size it)`, sealed `PTR_ALIGN` (`PTR_ALIGN_pos`,
  `PTR_ALIGN_divide`). `discr_eval rd d` with the laws `discr_eval_agree` (readers that agree
  on `discr_reads d`) and `discr_eval_ext` (an extending reader); `decode_discr d bs`.
- **Well-formedness** (decidable, `mty_wfb_correct`): `enum_layout_ok vars d sz` =
  payloads in bounds, `tagger_wf` (entries in bounds, outside the payload, pairwise
  disjoint, in range), `discr_tag_only` (no branch reads a payload byte), `discr_ok`
  (symbolic evaluation on each tagger). No alignment checks yet. Concrete enums are checked
  by computation (`opt_mty_wf : … := mty_wfb_correct; vm_compute` in `minirust_tests.v`).
- **Laws**: `decode_encode_value` (round trip, via `decode_discr_encode`),
  `decode_value_mono` (via `decode_discr_mono`), `decode_value_wf` (`val_wf` of a variant no
  longer has the tag range), the length laws. `fvalue.v`: `frepr_enum` with
  `decode_discr d (fb_erase <$> fbs) = Some t` and plain bytes outside the payload;
  `fv_sub`/`fv_upd` at the payload offset; `decode_discr_agree_payload` (the
  discriminant does not depend on payload bytes) gives `frepr_upd`. `fb_base` of
  `gmb_cells.v` is now `fb_erase`.
- **Cells**: `mcells`/`gcells` of a variant are shifted by its payload offset;
  `gcont_enum_intro` and `val_cells_enum` (`value_ctx.v`) are generic in the layout (bytes
  before and after the payload, from which the discriminator reads the variant);
  `gopen_rec` (`gmb_cells.v`) likewise.
- **`GetDiscr m e`** (`lang/lang.v`): head step `GetDiscrS` to `discr_expr d l` (pure;
  per branch `let: "z" := Load Na1Ord (MInt it) #(l +ₗ offset)` and range tests;
  `DInvalid` is stuck), so no new race or adequacy case (noted in `races.v`). WP rules
  (`lang/proofmode.v`): `wp_get_discr_gen` (a reader and a resource for each load),
  `wp_get_discr` (owned chunks, `chunks_own`/`chunks_reader`), `wp_get_discr_guarded`
  (guarded chunks, `£(2 * d * discr_depth)`); test `test_get_discr` in
  `minirust_tests.v`.
- **Sequential layouts** (`syn_type.v`) restated: `seq_tuple` (align 1), `seq_enum` (tagger
  `[(0, enum_tag n, i)]`, payload at the tag size, `seq_discr n` one branch), with
  `decode_seq_enum`/`decode_discr_seq`/`discr_depth_seq`; `frepr_seq_enum_iff`
  (`bytes_layout.v`) has the former shape, so `syn_bytes_sum`, `syn_fbytes_sum`,
  `cbytes_sum` keep their statements.
- **Case rules** use `case: GetDiscr (syn_mty (Σ! 𝔄l)) p of …` (`place_sum.v`,
  `place_deep.v`, `place_pshr.v`, `place_res.v`), through `wp_get_discr_sum`
  (`bytes_layout.v`) and `wp_get_discr_sum_guarded` / `wp_get_discr_shr_view`
  (`place_pshr.v`); examples `get_some_first.v`, `pcell_parts.v`, `place_pshr.v` updated.

## Outcome: L2a (structs: layouts and types; branch `proto/layout-l2`)

- **Layouts** (`lang/minirust.v`): `struct_layout` (`SL offsets size align`), `sl_mty`,
  `sl_wf` (decidable), `c_layout` (`repr(C)`, aligned offsets, `lcm` alignment, size rounded
  up; `c_layout_wf`), `packed_layout` (`repr(packed)`), `struct_lay L ms` (the effective
  layout: `L` if `sl_wf L ms`, else `packed_layout ms`), `struct_mty`. The fallback is the
  packed layout, not `c_layout`: it depends only on the field *sizes*
  (`struct_lay_sizes`), so `syn_bincl` needs no alignment conjunct. Alignment conditions in
  `mty_wf` are left for L5 (with the alignment UB); `c_layout` computes aligned layouts
  for the examples. Tests (`minirust_tests.v`): `c_layout [i32; u8; i32] = SL [0; 4; 8] 12
  4`, and the well-formedness of `c_layout` and of a reordering layout, by computation.
- **Syntactic type** `structₛ L 𝔄l` (`prophecy/syn_type.v`, last constructor): `plist`
  interpretation, `syn_mty = struct_mty L (syn_mty <$> 𝔄l)`, structural `syn_val`/`syn_fval`;
  `struct_consₛ`/`struct_mapₛ`. `bytes_layout.v`: `struct_offsets`, `struct_size`,
  `struct_fields`, `syn_fbytes_struct` (plain padding, `fields_fbytes` at the offsets),
  `syn_bincl_struct_map`.
- **Contents** (`own.v`): `pad_own`, `gconts_union`, `gcont_tuple` (the contents of a tuple
  of any layout: its fields at their offsets and the padding; via `frepr_union_l` and
  `gcells_disj_list` of `gcont.v`), `fields_bytes_own`, `bytes_own_struct`.
  `value_ctx.v`: `val_cells_tuple`, `fields_val_own`, `val_own_struct`,
  `type_mk_struct_val_instr`.
- **Types** (`typing/struct.v`): `fields_nil_ty`, `fields_cons_ty`, `fields_ty`
  (`type (Π! 𝔄l)`, ghost parts), `struct_of L`, `struct_ty L tyl := struct_of L (fields_ty
  tyl)`, `cstructₛ`/`cstruct_ty`; `Copy`, `Send`, `SendUpd`, `Sync`, `ResOwn`, resolution,
  `struct_subtype`/`struct_eqtype` (along `struct_mapₛ`), non-expansiveness and
  contractiveness, outlives.
- `prod`/`xprod` are untouched in L2a; L2b replaces them.

## Outcome: L2b (struct places; branch `proto/layout-l2b`)

- **Place types** (`typing/ltype.v`): `StructLty {𝔄l} (L: struct_layout) (lts: hlist lty 𝔄l) :
  lty (structₛ L 𝔄l)` replaces `ProdLty` (a nested inductive through `hlist`; induction
  principle `lty_ind'` with an `HForall` hypothesis). Refinements `prfn_struct (structₛ L 𝔄l) =
  plist prfn 𝔄l` (`prfn_fields_in`), patterns `PatStruct (list lpat)`. The node of a struct
  (`struct_node`, `fields_node`): the fields at the offsets of the effective layout
  (`struct_offsets`) and the padding (`pad_own`); its view (`view_struct`) guards the padding.
  Folded type `struct_ty L (hmap lty_fold lts)`.
- **Unfolding**: `struct_ofty_unfold_own`/`_core` (`ltype_eq` of `OfTy (struct_ty L tyl)` and
  `StructLty L (hmap OfTy tyl)`), `struct_ofty_unfold_uniq`/`struct_ofty_fold_uniq` (behind a
  unique borrow, switching the body of the borrow). Rules: `tctx_unfold_oplace_struct`,
  `tctx_fold_oplace_struct` (`place_own.v`), `type_unfold_vplace_struct_instr`,
  `type_fold_vplace_struct_instr` and the `oplace` variants (`place_puniq.v`),
  `tctx_unfold_oplace_res_struct` (`place_res.v`).
- **Contexts** (`typing/lpath.v`): a zipper step `PField {𝔅 𝔄lb 𝔄 𝔄la} L (lb: hlist lty 𝔄lb)
  (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la) : pctx 𝔅 (structₛ L (𝔄lb ++ 𝔄 :: 𝔄la))`, whose hole is
  field `length 𝔄lb` at offset `struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)`; the siblings
  `lb`, `la` are kept literally, so `pctx_own` of a field is the ownership of the siblings
  (`fields_own`), of the hole's context and of the padding (`ltype_own_struct_field`). This
  deviates from the `hlist_set`/`fin` form proposed in §7.4: the zipper needs no lookups and
  examples write e.g. `PField L +[OfTy i32t] PHole +[]` for the second of two fields.
  Paths stay `list bool`: field `j` has the selector `fcode j = false :: replicate j true`;
  the selectors are suffix-free (`fcode_suffix_ne`), so the blocking maps of different fields
  are independent. Retyping the hole (strong writes) keeps the layout if the size does not
  change (`pctx_root_bsize`, the layout of a struct depends only on the sizes of its fields).
- The struct versions of the generic place machinery: implicit unblocking, folding back of
  simple places (`ltype_owned_bytes_unblock`), access (`pctx_acc_field`), shared views
  (`shr_pctx_view`, `type_shr_bytes_field_instr`), resolution (`lty_resolve_struct`,
  `lty_rslv_struct`, `lty_res_struct` with `fields_res`), memory of places and
  `drop_boxes` (`fields_omem`, `fields_drop`, at index-based offsets; `mem_bytes_struct`,
  `bytes_fields_pad`), views of resolved borrows (`share_view_struct`).
- `typing/place_xprod.v` is deleted. `PCellFromOwn` gives a struct of the cell and its
  permission (`pcell_pair_ty`, at `pcell_pair_layout`), and `↯ (m + n)` splits into a struct
  (`uninit_plus_struct`).
- **Examples** ported to structs at explicit `c_layout`s (`get_first`, `get_some_first`,
  `place_deep`, `new`, `function`, `place_pshr`, `place_res`, `place_rules`, `place_own`,
  `place_moved`, `pcell_parts`, `pcell_borrows`, `pcell_move`, `place_struct`). Programs
  address fields with `+ₗ #(struct_offset L 𝔄l j)` (also field `0`); layouts are written as
  `c_layout [MInt i32; …]` (with literal `mty`s: a layout computed with `syn_mty <$> _`
  leaves a type class evar during `apply`, whose unification hangs). Layouts with pointers
  are symbolic (`PTR_ALIGN` is sealed), so box sizes are written `struct_size L 𝔄l`.
- Known cost: the proof of `pcell_borrows` takes ~11 minutes to check (the kernel check of
  `Qed`; `pcell_example` already took ~1.5 minutes before L2b).
- `prod_ty`, `xprod_ty` and the product isomorphisms are still there (deleted in L2c).

## Outcome: L2c (deleting the products; branch `proto/layout-l2c`)

- `prodₛ` (`*`) and `xprodₛ` (`Π!`) are **logical**: their cases in `syn_mty`, `syn_val`,
  `syn_fval` and `syn_nocell` are deleted, so they are zero-sized with `syn_val = VTuple []`
  and no cells (their `NoCell` instances are gone; `exact I` solves them). They remain for
  prophecy and ghost contents (`predlₛ`, `listₛ (𝔄 * thin_ptrₛ)`) and as the logical type of the
  fields of a struct (`fields_ty tyl : type (Π! 𝔄l)` in `struct.v`). `struct_of_copy` now
  takes the `NoCellL` of the fields (the `NoCell` of `Π!` is trivial and says nothing).
- **Deleted**: `typing/product.v` (`prod_ty`, `xprod_ty`, `unit0`, the mod-type `unit_ty`,
  the product subtyping/resolution/isomorphism lemmas); in `syn_type.v` `prod_mapₛ`,
  `fst_mapₛ`, `snd_mapₛ`, `prod_assoc(')ₛ`, `to/of_cons_prodₛ`, `empty_prod_to/of_unitₛ`,
  `prod_left/right_id(')ₛ`, `decode_prod_*`, `decode_assoc_*`, `bind3`, `prod_assoc_bsize`,
  `prod_assoc_bytes`, `decode_pad_pair`, `syn_bytes_pres_*`, `isoₛ_empty_prod_unit`; in
  `bytes_layout.v` `syn_bytes_pair`, `syn_fbytes_pair`, `syn_bsize_prod`,
  `syn_bsize/fbytes_xprod_*`, `mcells_pair`, `mcells_xprod_cons`, the `syn_bincl` and `Isoₛ`
  of the products; `bytes_own_pair`, `cbytes_pair`, `val_own_pair`, `val_own_xprod_*`,
  `type_mk_pair_val_instr`, `type_mk_tuple_val_instr` (`type_mk_struct_val_instr` replaces
  them), `val_cells_seq_tuple_*`, `uninit_join/splitₛ` and `uninit_plus_prod` (replaced by
  `uninit_plus_struct`, now the hinted rule), `PatProd`/`pat_l`/`pat_r`, and the `prodₛ`
  cases of `prfn_struct`/`prfn_wit`/`prfn_den`/`prfn_rsv`.
- `typing/unit.v`: `unit_ty : type unitₛ` (notation `()`), defined directly, with `Copy`,
  `Send`, `Sync`, `ResOwn` and `unit_resolve`. `uninit_unit` relates `↯ 0` and `()` at
  `unitₛ`.
- `struct_relayₛ L L'` (the identity from `structₛ L 𝔄l` to `structₛ L' 𝔄l`) with
  `struct_relay_eqtype` and `syn_bincl_struct_relay` (for `L = L'`): a struct whose layout
  is computed from sizes is moved to an equal layout (used by `list_subtype`).
- `struct_resolve_just` is now a hint of priority 10, after `struct_resolve`: it has no
  premise, so before it shadowed `struct_resolve` and lost the predicates of the fields.
- **Ports**: the ghost pairs of `typing/protocol.v` (`typed_sp_validate(_with_shr)`) are
  `ghost_pair_ty tyA tyC`, a struct of two zero-sized fields at `c_layout [zst_mty;
  zst_mty]`, with values `-[q; s]`; `examples/list.v`: a node is
  `structₛ (list_node_layout (syn_bsize 𝔄)) [𝔄; rlistₛ 𝔄]` with
  `list_node_layout n := SL [0; n] (n + mty_size MPtr) 1` (it depends only on the size of
  the element, so that the nodes of lists of elements of the same size have equal layouts);
  `examples/own.v` (a `c_layout` struct of two `i32`, alignment 4), `ref_send_sync_tests.v`
  (structs at any layout `L`), `examples/place_res_root.v`. Stale comments about
  `ProdLty`/`PFst`/`PSnd`/`prod_ty` updated.
- Kept: `seq_tuple` and its cell lemmas (`gcont_seq_tuple_*`, `frepr_seq_tuple_*`), still
  used as an auxiliary `mty` by `mem_cell_app` (`place_resolve.v`); `seq_enum` until L3.

## Outcome: L3 (enums; branch `proto/layout-l3`)

- **Layouts** (`lang/minirust.v`): `Record enum_layout := EnumL { el_vars : list (nat *
  tagger); el_discr : discr; el_size : nat; el_align : nat }` (the constructor is `EnumL`:
  `EL` is the usual variable name), `el_mty EL ms`, `el_wf EL ms` (decidable), and the
  effective layout `enum_lay EL ms` (`EL` if well formed, else `tagged_layout ms`),
  `enum_mty EL ms := el_mty (enum_lay EL ms) ms` (`enum_mty_wf`, `enum_lay_wf_eq`,
  `enum_lay_tagged`, and `enum_lay_sizes`: it depends only on the sizes of the payloads).
  `enum_tag`/`seq_discr` moved here. **Deviation from §7.2**: `tagged_layout ms` is the old
  sequential layout (the tag `enum_tag n` at 0, every payload right after it, alignment 1),
  not rounded up to the payload alignments, so that the fallback depends only on sizes (as
  the packed fallback of structs; the retyping lemmas need it).
- **Syntactic types**: `enumₛ (EL: enum_layout) 𝔄l` (interpreted as `psum`, like `Σ!`), with
  `syn_mty (enumₛ EL 𝔄l) = enum_mty EL (syn_mty <$> 𝔄l)`; `xsumₛ` (`Σ!`) is logical (its
  memory cases are deleted). `enum_mapₛ EL fl` (variant-wise) and `enum_relayₛ EL EL'`.
- **Bytes** (`typing/bytes_layout.v`): `enum_ly EL 𝔄l`, `enum_vars`, `enum_size`,
  `enum_discr`, `enum_offset EL 𝔄l i` (`simpl never`, read off the actual `mty`), the bounds
  `enum_offset_bound` and `enum_reads` (tag-only: the discriminator reads outside every
  payload). The **rest** of the bytes of variant `i` is
  `enum_rest_ok EL 𝔄l i b1 b2`: `b1` before the payload (`length b1 = enum_offset`), `b2` after
  it, and `decode_discr (enum_discr EL 𝔄l) (b1 ++ replicate n Uninit ++ b2) = Some i`
  (`decode_discr_enum_payload`: the payload does not matter). `syn_bytes_enum`,
  `syn_fbytes_enum` (the rest is plain), `mcells_enum_pinj`, `syn_bincl_enum_map`,
  `syn_bincl_enum_relay`.
- **Types** (`typing/sum.v`): `enum_ty EL tyl : type (enumₛ EL 𝔄l)` (the ghost parts of
  `xsum_ty`), its instances, `enum_resolve` (with `enum_resolve_just` at priority 10, as
  for structs), `enum_subtype`/`enum_eqtype` (same layout, `enum_mapₛ`), and
  `enum_relay_eqtype`.
- **Places**: `SumLty EL tyl i lt : lty (enumₛ EL 𝔄l)` and the context step
  `PSum EL tyl i w K` at offset `enum_offset EL 𝔄l i`; `enum_rest EL 𝔅l i l := ∃ b1 b2, l ↦b
  b1 ∗ (l +ₗ (enum_offset + size)) ↦b b2 ∗ ⌜enum_rest_ok …⌝` replaces `tag_cell`/`pad_cell` (the
  latter stays for `Moved`); `sum_node EL tyl i child := enum_rest ∗ child (l +ₗ enum_offset)`
  (no size argument any more), `view_sum κ EL tyl i child` (one guard of the rest),
  `cbytes_sum : cbytes ty (pinj i y) l ⊣⊢ enum_rest EL 𝔄l i l ∗ cbytes tyi y (l +ₗ
  enum_offset EL 𝔄l i)`, `lty_lft_sum` stated without the layout.
- **GetDiscr.** The case rules (`type_case_oplace`, `type_case_vplace_deep`,
  `type_case_oplace_res`, `type_case_*_pshr`) use `case: GetDiscr (syn_mty (enumₛ EL 𝔄l))
  (pctx_expr K p) of …`. Owned bytes: `wp_get_discr_enum` (chunks `[(0, b1); (o + n, b2)]`,
  `enum_rest_chunks`). **Below a shared reference** the rest is only guarded, and each
  load of the discriminator opens the guard anew, possibly seeing other bytes (with the
  same discriminant): a discriminator with several reads could then read a mixture. The
  rules `type_case_vplace_pshr(_root)`/`type_case_oplace_pshr` therefore take the
  hypothesis `discr_depth EL.(el_discr) ≤ 1` (one read; true for every tagged layout, by
  computation), with `wp_get_discr_enum_guarded`. New lemmas in `lang/`:
  `wp_load_na_guarded_ex` (a guarded load returning the value of one opening),
  `discr_eval_all` ("gives `t` whatever is read, read by read"), `discr_eval_all_depth1`,
  `discr_reads_depth1`, `wp_get_discr_rel`, `wp_get_discr_guarded_all`.
- **Deleted**: `xsum_ty`, `empty_ty` and the type notation `Σ!`, `seq_enum`, `seq_enum_wf`,
  `decode_discr_seq`, `decode_seq_enum`, `frepr_seq_enum_iff`, `mcells_seq_enum`, `sum_tag`,
  `sum_max`, `syn_bsize_sum`, `syn_bytes_sum`, `syn_fbytes_sum`, `mcells_sum`,
  `sum_tag_chunk(_discr)`, `wp_get_discr_sum(_guarded)`, `syn_bincl_psum_map`, `tag_size`,
  `tag_cell`, `xsum_nocell`; the `xsum_*_pinj` lemmas are `enum_*_pinj`.
- **Examples** at tagged layouts written literally (`tagged_layout [zst_mty; MInt i32]`):
  `own` (`Box<Option<i32>>`), `place_pshr` (`get_or_zero`), `place_moved`, `get_some_first`
  (`Option<S>`, `Option<&mut i32>`; `type_mk_variant_val_instr (EL:=RL)`), `pcell_parts`,
  `list` (`list_enum_layout n := tagged_layout [zst_mty; MTuple [] (n + mty_size MPtr) 1]`,
  depending only on the size of the element, with `enum_relay_eqtype` in `list_subtype`).
  Payload offsets in programs are `+ₗ #(enum_offset EL 𝔄l i)`.
- **Decisions for the user**: (1) multi-read discriminators below shared references
  (frozen bytes in shared views, i.e. `∃ b1 b2` outside the guard, or a single-step
  `GetDiscr`); (2) whether the fallback tagged layout should round the payload offset up
  to the payload alignment (then the layout depends on alignments, and the retyping lemmas
  need equal alignments); (3) enum and tuple alignment conditions in `mty_wf` (L5, with
  misaligned-access UB). `prfn_sum` takes the layout as an implicit argument that its value
  does not determine: some lemmas need `prfn_sum (EL:=EL)`.

## Outcome: frozen discriminator bytes (branch `proto/discr-frozen`)

User decision (2026-11-04): option (a) of the L3 decisions. The bytes of a value below a
shared reference are _frozen_: the plain abstract bytes exactly, and the positions of nested
cells only as cell ids. So `GetDiscr` below a shared reference may read any number of
times: each read opens the guard anew and reads the same bytes. The
`discr_depth EL.(el_discr) ≤ 1` hypotheses of the case rules below shared references are gone.

- **Frozen bytes** (`typing/own.v`): `bytes_frz ty l x fbs` is `bytes_own` at the fixed
  fancy bytes `fbs` (`bytes_own_frz : bytes_own ty l x ⊣⊢ ∃ fbs, bytes_frz ty l x fbs`).
  A guard of them is `bytes_grd G E n ty l x := ∃ fbs, G &&{E; n}&&> bytes_frz ty l x fbs`,
  with `fbs` outside the guard, and `bytes_shr κ n ty l x` is that guard at `@[κ]`.
  A guard of `bytes_own` does not give a guard of `bytes_frz`: closing it with other bytes
  would not give `bytes_frz` back. So the shared bytes are made from borrows
  (`bytes_shr_bor`, which freezes `fbs` in the borrow) or from owned bytes (`bytes_grd_refl`).
  API: `bytes_frz_iff/_same/_plain/_val/_sub/_gcont_c`,
  `bytes_grd_later_mono/_trans/_trans_r/_mask/_iff/_same/_view/_sub`,
  `bytes_grd_struct_field`, `guards_weaken_rhs_wand`, `bytes_frz_bincl`/`bytes_grd_bincl`
  (`subtype.v`). Helpers in `gcont.v`: `gfbytes_slice`, `gcells_sub`.
- **Where the frozen bytes are used**:
  - `shr_bytes_own := bytes_shr`, i.e. the ownership of `&shr`;
  - the sharing predicates of `own_bytes` and `uniq_bytes`, and `ty_gho_res` of `&uniq`;
  - `resolve_uniq_body`, `shr_blocked_owned`, `view_leaf`, `shr_view`;
  - `vplace_rcont` and `wp_view_racc` (`bytes_grd G2 ↑naN dd`);
  - `ofty_owned_share`, `shr_bor_own_intro`, `res_leaf_uniq_to_shr`, `guard_pcell_gca`,
    `pcell_lend_uniq`.
  Pointer cells below shared references: `ptr_cell_at l l' bs` and
  `ptr_grd G n l l' := ∃ bs, G &&{↑NllftG; n}&&> ptr_cell_at l l' bs` (`uniq_util.v`, with
  `bytes_grd_at_thin_ptr`, `bytes_grd_uniq_bor`), used by `pctx_sguards` and `wp_load_ptr_guarded`.
- **Enums**: `enum_rest_at EL 𝔅l i l b1 b2` is the rest at the bytes `b1 b2`, and
  `enum_rest_grd G n EL 𝔅l i l := ∃ b1 b2, G &&{↑NllftG; n}&&> enum_rest_at … b1 b2`.
  `view_sum` holds `enum_rest_grd (@[κ]) (g+1) …` (`enum_rest_grd_bor` in `share_view_sum`).
  `bytes_frz_sum` and `bytes_grd_sum` give the frozen rest and the payload of a shared enum,
  with `b1 = fb_erase <$> take o fbs` and `b2 = fb_erase <$> drop (o + n) fbs`.
- **Multi-load `GetDiscr`** (`lang/proofmode.v`):
  - `wp_discr_expr_frozen` / `wp_get_discr_frozen`: a guard `G &&{↑naN; dg}&&> P` with
    `□ (P -∗ ⌜φ⌝ ∗ chunks_own l cs ∗ (chunks_own l cs -∗ P))` for chunks `cs` fixed outside
    the guard, `φ → discr_eval (chunks_reader cs) d = Some t`, and some reader giving `t`
    (for a discriminator without reads). Each read is a guarded load that gives `φ`, and
    the discriminator may have any depth.
  - `discr_eval_all_fixed`; `wp_discr_expr_rel` is factored out of `wp_get_discr_rel`.
  - Enum versions (`bytes_layout.v`): `wp_discr_expr_enum_frozen`,
    `wp_get_discr_enum_frozen` and `enum_discr_reader`. They replace
    `wp_get_discr_enum_guarded` and `enum_discr_depth1`.
  - In the case rules: `wp_get_discr_shr_view` / `wp_discr_expr_shr_view` (`place_pshr.v`).
- **Credits**: the reads of a discriminator of unbounded depth cannot be paid by one time
  receipt, so each read is paid by its own receipt (`wp_persistent_time_receipt` at the
  `Load`). This needs the WP of `GetDiscr` at a mask containing `↑advN`, so the case rules
  take the receipt for the address on the address itself (`pctx_expr_tc_not_val`), not on
  the whole `GetDiscr`. At the root (`type_case_vplace_pshr_root`), when the address is a
  value (the reference itself), the credits of the view come from the step of `GetDiscr`:
  `wp_pure_persistent_time_receipt` (`lang/lifting.v`), a receipt at a pure step whose
  continuation is at the full mask.
- **Cells**: the contents of a cell borrowed with `PCell::borrow` are frozen too, by the GMB
  freeze law (see "Outcome: frozen fancy bytes" of `guarded-mutable-borrows-plan.md`):
  `type_pcell_borrow_instr` (now with `lctx_lft_alive E L κ`) freezes the contents at `κ`
  (`gcell_freeze`) and gives the shared reference to them (`gcell_share_frz`,
  `bytes_frz_gcont_c`).
- **Rules**: `type_case_vplace_pshr_root`, `type_case_vplace_pshr` and
  `type_case_oplace_pshr` no longer take `discr_depth EL.(el_discr) ≤ 1`.
  Deleted: `wp_get_discr_enum_guarded`, `enum_discr_depth1`, `discr_eval_all_depth1`,
  `discr_reads_depth1`, `wp_get_discr_guarded_all`, `shr_bytes_own_nocell`.
- **Tests** (`typing/examples/discr_frozen.v`): the layout `OL2` of `Option<i32>`, whose
  discriminator reads bytes `0` and `1` on every path (`L2_discr_depth : discr_depth
  L2_discr = 2`). `get_or_zero2_pb_type` is `get_or_zero` below a shared reference in a box
  (`type_case_oplace_pshr`). `pcell_goz2_type` is a `match` on the contents of a
  `PCell<Option2<i32>>` borrowed with `PCell::borrow` (`type_case_vplace_pshr_root`, at a
  value root).

## Outcome: L5 (misaligned accesses are UB; branch `proto/layout-l5`)

User decision (2026-11-04): stage L5, with the fallback tagged layout aligning its payloads
(decision (2) of L3) and the alignment conditions in `mty_wf` (decision (3) of L3).

- **Well-formedness** (`lang/minirust.v`, still decidable, `mty_wfb_correct`):
  - `MTuple fs sz al`: `tuple_align_ok`: `al` is a power of two (`is_pow2`, decided by
    `is_pow2b`), `al ∣ sz`, and every field is at a multiple of its alignment, which divides
    `al` (`fields_aligned`);
  - `MEnum vars d sz al`: `enum_align_ok`: the same for the payloads, and every tagger entry
    and every read of the discriminator (`discr_reads`) is at a multiple of the alignment of
    its integer type, which divides `al` (`int_aligned`);
  - `int_align it` is the size if it is a power of two, else 1 (MiniRust has only integers
    of size 1–16), `PTR_ALIGN_pow2` is exported; so every well-formed type has a power-of-two
    alignment that divides its size (`mty_align_pow2`, `mty_align_divide`);
  - `fv_sub_aligned` (`fvalue.v`): a sub-value is aligned in an aligned value.
- **Layouts**: `c_layout` is well formed (`c_layout_wf`: aligned offsets, `lcm` of powers of
  two, size rounded up) and is now the **fallback of `struct_lay`** (the packed layout,
  which is not aligned, is deleted). `tagged_layout ms` puts every payload at the tag size
  rounded up to `c_align ms` (`tagged_offset`), with alignment `lcm (tag) (c_align ms)`
  (`tagged_align`) and the size rounded up; e.g. `Option<i32>` is now 8 bytes, payload at 4.
  The fallbacks depend on the sizes **and the alignments** of the fields
  (`struct_lay_layouts`, `enum_lay_layouts`, `c_layout_layouts`, `tagged_layout_layouts`).
- **`syn_bincl`** gets the conjunct `syn_align 𝔄 = syn_align 𝔅` (last), with `syn_layout 𝔄 :=
  (syn_bsize 𝔄, syn_align 𝔄)`; the struct/enum lemmas of `bytes_layout.v` and the retyping
  lemmas of `lpath.v` take `syn_layout <$> 𝔄l = syn_layout <$> 𝔅l`
  (`struct_lay_layout`, `struct_offsets_layout`, …, `pctx_root_layout`, `struct_pad_retype`).
  The relay lemmas and `list_subtype` are unchanged (the layouts of the list nodes depend
  only on sizes and alignments).
- **Uninitialized bytes carry an alignment**: `uninitₛ n a` (`↯{a} n`, and `↯ n` for
  `↯{1} n`), with `syn_mty (uninitₛ n a) = MTuple [] n (uninit_align n a)` (`a` if it is a
  power of two dividing `n`, else 1): the type of `MaybeUninit<T>`. This is needed because a
  strong write (`pctx_wty_strong`, `pctx_wty_moved_strong`) must now keep the alignment as
  well as the size (`ty_align ty' = ty_align ty`): otherwise retyping a field would change the
  layout of the struct, and the written location would not be known to be aligned. The split
  of uninitialized bytes into a struct is `↯{a} (m + n) ≅ struct (SL [0; m] (m + n) a)
  [↯{a} m; ↯{a} n]` for `a` a power of two dividing `m` and `n` (`uninit_plus_struct`).
- **Semantics** (`lang/lang.v`):
  - `thin_ptr_aligned l a := a ∣ block_align l.1 ∧ a ∣ l.2`: a block plays the role of the base
    address of its allocation, and `block_align b = 2 ^ (number of trailing zeros of b)`;
  - `Alloc e1 e2` (size, alignment): `AllocS` needs `0 < n`, a power of two `a`, and picks a
    fresh block `l` with `thin_ptr_aligned l a` (nondeterministically, as MiniRust's
    `allocate(size, align)`); `alloc_fresh` uses `fresh_block_aligned` (`2 ^ k` for a large
    `k`);
  - typed `Load`/`Store` (all orders and both phases), `MCAS` (all three cases) at `m` are
    stuck unless `thin_ptr_aligned l (mty_align m)`;
  - `MemCopy o m e1 e2` copies `mty_size m` bytes verbatim and needs both locations aligned
    to `mty_align m` (Rust's `copy_nonoverlapping::<T>`; MiniRust has no byte copy: its typed
    copies check the alignment of the type); `memcpy m` and `e1 <-ᵇ{m} e2` take the `mty`;
  - `GetDiscr` is still a pure step: the alignment is checked by the typed loads of its
    discriminator (`discr_expr`); `discr_aligned_enum`: they are aligned at a location
    aligned to a well-formed enum. (MiniRust also requires the place of `GetDiscriminant`
    to be aligned; for a discriminator without reads this is not checked here.)
  - `Free` does not check the alignment (MiniRust's `deallocate` does).
  - WP rules (`lifting.v`, `proofmode.v`, `gmb_cells.v`) take the alignment as a hypothesis;
    the guarded ones (`wp_load_na_guarded_gen/_ex`, `wp_memcopy_guarded_gen`,
    `wp_load_sc_guarded_gen`) take it from the predicate `Ψ` of the bytes seen when the guard
    is opened (`∀ bs, Ψ bs → thin_ptr_aligned …`); `wp_discr_expr_frozen` from the frozen `φ`.
  - `races.v`, `adequacy.v` unchanged but for `MemCopy`'s `mty`; `lib/new_delete.v`:
    `new [n; a]` (a zero-sized allocation allocates one byte, to be aligned);
    `lib/spawn.v`: the result is at offset `mty_align m` of a block aligned to `m`
    (`spawn_spec` needs `mty_wf m`).
- **Where the alignment facts live** (typing): with the bytes, not with the pointers.
  - `bytes_own ty l x` (sealed) contains `⌜thin_ptr_aligned l (ty_align ty)⌝`
    (`bytes_own_aligned`); the lemmas that build it from parts take it as a hypothesis
    (`bytes_own_gcont`, `bytes_own_fbytes`, `bytes_own_of_bytes`, `bytes_own_nocell`,
    `bytes_own_iff` (equal alignments)); `bytes_own_struct_pad`: the bytes of a struct are
    those of its fields and `struct_pad L 𝔄l l` (the padding and the alignment of `l`).
  - `bytes_frz` contains it; `bytes_grd`/`bytes_shr` do **not** have it outside the guard: the
    shared bytes are made from borrows, whose contents are unknown once the lifetime is dead,
    so the alignment is only known when the guard is opened (`bytes_grd_view` gives it with the
    bytes; `bytes_grd_aligned` opens the guard with credits, used by the `PCell` rules).
  - pointer cells: `ptr_cell l l'` and `ptr_cell_at` contain `⌜thin_ptr_aligned l PTR_ALIGN⌝` (the
    loads of `pctx_expr`); enum rests (`enum_rest`, `enum_rest_at`) the alignment of the enum
    (for `GetDiscr`); struct nodes `struct_node`, `view_struct`, `pctx_own` (`PField`),
    `lty_omem` use `struct_pad`; a moved-out leaf (`moved_leaf`, `lty_wold`) keeps the
    alignment of its type, so that it can be re-initialized.
  - The alignments of fields and payloads are derived from the wf conditions
    (`struct_offset_aligned`, `thin_ptr_aligned_struct_mid`, `enum_offset_aligned`,
    `thin_ptr_aligned_enum_payload`). Pointer arithmetic outside layouts gives no fact.
- **Rules**: `type_new_bytes(_instr) n a`: `Alloc #n #a` gives `own_bytes n (↯{a} n)`;
  `wp_own_bytes_new` allocates at `ty_align ty`; strong writes keep the alignment; the place
  copies are `MemCopy` at `ty_mty ty`; `pcell_lend_uniq` takes `n` more credits (to open the
  guard of the cell for its alignment), so do `pcell_lend_open` and the `PCell` rules;
  `ghost_shr_intro`, `bytes_own_zst_*`, `shr_bytes_own_zst` need alignment 1.
- **Examples**: allocations get alignments (`Alloc #4 #4`, `Alloc #8 #4`), boxes of
  uninitialized bytes are `↯{4} n`; `Option<i32>` (tagged) is 8 bytes (`own.v`,
  `pcell_parts.v`); the layout `OL2` of `discr_frozen.v` has its payload at 4; the tests of
  `minirust_tests.v` and `gmb_cells_tests.v` take aligned locations (`pair_mty` is a
  `c_layout`, or has alignment 4).
- **Deleted**: `packed_layout` and its lemmas, `seq_tuple_wf` (sequential tuples are not
  aligned), `mem_cell_app` (unused).

## Outcome: L5 fixups (branch `proto/l5-fixups`)

The two fidelity gaps of L5 are closed, and `type_uninit_oplace_instr` keeps the alignment.

- **`GetDiscr` checks the alignment of the enum** (`lang/lang.v`): `GetDiscrS` needs
  `thin_ptr_aligned l al` for `MEnum vars d sz al`, also when the discriminator reads nothing
  (MiniRust's `GetDiscriminant` requires an aligned place). The step stays pure
  (`pure_get_discr : PureExec (thin_ptr_aligned l al) 1 …`), so races and adequacy are unchanged.
  - `wp_get_discr_gen`, `wp_get_discr_rel` take the alignment; `wp_get_discr_frozen` takes it
    outright (not under the frozen `φ`), and so does `wp_get_discr_enum_frozen`.
  - Below a shared reference the alignment is only known by opening the guard of the rest
    of the enum: `shr_view_enum_aligned` (`place_pshr.v`, with `£(D + 1)`), used by
    `wp_get_discr_shr_view`. The credits come from the receipt of the address computation
    (`pshr_cred D + (D + 1) ≤ advance_credits D`, by `pshr_cred_step`).
  - At the root (`type_case_vplace_pshr_root`, address a value) there is no step before
    `GetDiscr`, so the credits are those of the step of `GetDiscr` itself, spent *before*
    it: `wp_pure_persistent_time_receipt_pre` (`lifting.v`) gives the credits of a receipt
    to an update at `E∖↑advN` that proves the premise of a pure step (here: opening the root
    view and the guard), with the continuation at the full mask.
- **`Free` takes and checks an alignment**: `Free e1 e2 e3` (size, alignment, location),
  `FreeS` needs a power of two `a` and `thin_ptr_aligned l a` (MiniRust's
  `deallocate(ptr, size, align)` requires the alignment of the allocation; allocations do not
  record it here, so the check is the alignment of `l`). Contexts `FreeLCtx`/`FreeMCtx`/
  `FreeRCtx`; `races.v`, `tactics.v` adapted; `wp_free_bytes` takes the alignment facts.
  - `delete [n; a; l]` (`lib/new_delete.v`, `wp_delete`), `spawn`'s `join` frees at
    `mty_align m`, `wp_own_bytes_delete` frees at `ty_align ty`.
  - Typing: the leaves of the memory of a place are aligned to their types
    (`lty_omem_gen`: `M l (lty_size lt) ∗ ⌜thin_ptr_aligned l (lty_align lt)⌝`, with
    `lty_align lt := syn_align 𝔄`), so a place without blocked leaves is aligned to its type
    (`lty_omem_aligned`; `cbytes_mem_cell`, `ptr_cell_mem_cell` give the alignment).
    `drop_boxes` frees a box at `#(lty_align lt')`; `type_drop_oplace_instr`,
    `type_drop_oplace_deep_instr`, `type_drop_oplace_res_instr` take `{az}` with
    `az = Z.of_nat (lty_align lt)` and the program `delete [ #nz; #az; p]`.
  - Examples: `delete [ #4; #4; "c"]`, `delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN);
    "b"]`, `#(Z.of_nat (syn_align (structₛ XL Xl)))` for a struct with pointers.
- **`type_uninit_oplace_instr`** gives `↯{lty_align lt} n` (the place's alignment, which
  divides its size, so `uninit_align n (lty_align lt) = lty_align lt`), e.g. `↯{4} 8` for a
  moved-out pair of `i32` (`place_moved.v`).

## L4: niches (detailed)

Status: implemented (2026-11-05; outcomes "pointers as addresses with provenance", "cell
regions and `DiscrNoCells`" and "niches" at the end). Design revised for the user's
decisions N1 and N2 (2026-11-05, at the end): pointers are addresses with provenance, so the null niche is
an integer read; cells are excluded by a cell region in the semantic type. The rest follows
from L1–L5. Goal: niche-encoded enums with explicit layouts,
e.g. `Option<&i32>` and `Option<Box<i32>>` of size `PTR_SIZE` (`None` all zeros), and
`Option<bool>` of size 1 (`None` is the byte 2), with `match` on them, owned and through
`&shr`.

### L4.1 What a niche is here

With explicit layouts (§7) nobody computes niches: a layout `EL` *uses* a niche when its
discriminator reads bytes inside the payload of a variant, and the well-formedness check
(`el_wf`, decidable) must then justify the read from the *valid values* of the payload's
MiniRust type. So L4 is (a) a notion of valid reads of an `mty`, (b) a relaxation of
`discr_tag_only`, (c) the pointer reads (D7), (d) cells, and (e) the typing layer.

The examples, with `zst_mty` payloads at 0 for `None`:
- `Option<bool>`: size 1, align 1; `None` has the tagger `[(0, u8, 2)]`, `Some` the payload
  `MBool` at 0 and no tagger; discriminator `DBranch 0 u8 (DKnown 1) [((2, 3), DKnown 0)]`.
- `Option<&i32>`, `Option<Box<i32>>` (payload `MPtr` at 0): size `PTR_SIZE`, align
  `PTR_ALIGN`; `None` has the tagger `[(0, usize, 0)]` (all zeros), `Some` none; the
  discriminator `DBranch 0 usize (DKnown 1) [((0, 1), DKnown 0)]` tests for null at 0 by an
  integer read (§L4.4).

A zero-sized payload at 0 is disjoint from every tagger entry (`o + n ≤ e.1.1`), as today.

### L4.2 Valid reads of an `mty`

```coq
Inductive vread := VRInt (lo hi : Z).                   (* an integer in [lo, hi) *)
Fixpoint mty_vread (m : mty) (offset : nat) (it : IntType) : option vread.
```
(N1: a read of a discriminator branch is always an integer read `it`; there is no `DRNull`.)
`mty_vread m offset k = Some vr`: in the encoding of *every* valid value of `m` (`val_wf`), the
read `k` at `offset` gives a value in `vr`. An over-approximation (`None` = unknown):
- `MInt it` at 0, `DRInt it`: the range of `it` (no niche, but a known range);
- `MBool` at 0, `DRInt it` with `int_size it = 1`: `VRInt 0 2` (signed or not);
- `MPtr` at 0, `DRInt usize`: `VRInt 1 (int_modulus usize)` (the address of a valid
  pointer, N1: integer decoding ignores the provenance);
- `MTuple fs`: the read inside a field `f` (entirely): `mty_vread f.2 (offset - f.1) k`;
  padding or straddling: `None`;
- `MEnum vars d`: the hull over the variants of what each gives at `offset` (its tagger entry
  there, or its payload's valid read), if every variant gives an integer range; `None`
  otherwise. E.g. the tag of `Option<Option<bool>>`'s inner enum gives `[0, 3)`, so the outer
  can use 3. (`Option<&T>` gives the hull `[0, modulus)`: `Option<Option<&T>>` has no niche,
  as in rustc.)

Soundness (plain values): `val_wf m v → mty_vread m offset k = Some vr →
read_ok k (list_slice offset _ (encode_value m v)) vr`, and the same for `decode_value m bs =
Some v` (`bs` need not be the canonical encoding: a decoded tuple ignores its padding, but
`mty_vread` is `None` there). `read_ok it bs (VRInt lo hi) := ∃ z, decode_int it bs =
Some z ∧ lo ≤ z < hi`.

### L4.3 Discriminators that read payloads

`discr_tag_only` (no read overlaps a payload) is replaced by **uniformity**:

- `vr_pick fb ch vr : option discr`: for `VRInt lo hi` (`lo < hi`), the first child whose
  range meets `[lo, hi)` if it contains `[lo, hi)`, the fallback if none meets it, else
  `None`.
- `discr_uniform vars d sz`: every read of every branch of `d` (`discr_reads`) is in bounds,
  and for every variant `(vm, o, _)` whose payload range `[o, o + size vm)` it meets, it is
  inside the payload, `mty_vread vm (offset - o) k = Some vr`, and `vr_pick` of *that branch*
  on `vr` is `Some _`. (A recursive check over the tree, decidable.) Tag-only
  discriminators are uniform (no read meets a payload).
- `discr_ok` (symbolic evaluation per variant `t`) reads the tagger of `t` exactly, and a
  read inside the payload of `t` by its `vr_pick`; any other read fails.

Why uniformity, and not just "the symbolic path of `t` works" (what MiniRust's frontends
guarantee): the typing layer splits a value of variant `i` into its *rest* (the bytes outside
the payload, `enum_rest`) and its payload, and later recombines the rest with *another*
valid payload of `𝔄_i` (after writes into an unfolded `SumLty`). The rest need not be the
tagger of `i` (decoding accepts other bytes that lead to `i`), so the actual path on the
rest can differ from the symbolic one; uniformity makes every path independent of the
payload as long as the payload is valid: reads outside the payload see the rest, reads
inside see a value in `vr`, and `vr_pick` does not depend on which. Hence:

- `decode_discr_payload_valid`: if the payload bytes `pb` of variant `i` are valid at the
  reads of `d` inside the payload (`payload_valid d o vm pb`: each such read `k` at `offset`
  sees `read_ok k (pb at offset - o) vr` for `mty_vread vm (offset - o) k = Some vr`; vacuous for
  a payload that no read meets), then `decode_discr d (b1 ++ pb ++ b2) = discr_eval_rest d
  b1 b2 i`, an abstract evaluation that reads `b1`, `b2` and picks by `vr_pick` inside the
  payload. It replaces `decode_discr_agree_payload` / `decode_discr_enum_payload`.

### L4.4 Pointer slots (D7 refined; N1)

With N1 (pointers are a provenance and a non-null integer address, and integer decoding
ignores the provenance), the bytes of a pointer read at `usize` give its address, which is
in `[1, int_modulus usize)`. So the null test is an ordinary `DBranch offset usize` with a child
`[0, 1)`: no `DNull`, no second reader, no `MRaw`, and `GetDiscr` stays the pure step to
`discr_expr` of L1. This is MiniRust's semantics exactly (it reads the address too). A
`DBranch` at another integer type over a pointer slot (straddling, or a part of it) has
`mty_vread = None`, so the only pointer niche is null.

### L4.5 Cells (N2)

Payload bytes inside cells are never niches (rustc: `UnsafeCell` hides niches). This is
needed for soundness below shared references (a cell's bytes change while the enum is
shared): the discriminator runs on `fb_erase`d bytes (`frepr_enum`), where a byte-cell is
`Uninit`. The `mty` does not know cells (`syn_mty (pcellₛ m) = m`), so `el_wf` alone accepts a
niche in a cell. N2: the semantic `type` gets a **cell region** `ty_cells : list (nat * nat)`
(offset, length) with `ty_cells_eq : ty_cells = syn_cells 𝔄`, where `syn_cells` is defined
on the syntactic types: empty for the primitive and pointer types, the whole value for
`pcellₛ`, the fields' regions at their offsets for structs, the union of the variants'
regions at their payload offsets for enums. Then

```coq
Class DiscrNoCells {𝔄l} (EL : enum_layout) (tyl : typel 𝔄l) :=
  discr_no_cells : (* no read of [enum_discr EL] meets [ty_cells] of a variant's payload *)
```
is a constraint of `enum_ty` (decidable, solved by computation for concrete layouts). The
typing layer knows that the bytes of a value outside its cell region are plain
(`ty_own_cells`), so the payload is plain at the niche reads.

### L4.6 Laws

- `decode_encode_value`: the symbolic path of `t` (`discr_ok`) is the actual one on the
  encoding, by the soundness of `mty_vread` and uniformity.
- `decode_value_mono`: unchanged (a read that succeeds read defined bytes; a whole pointer
  is defined).
- `frepr_enum` unchanged (`decode_discr d (fb_erase <$> fbs) = Some t`). `frepr_upd`
  (plain updates of a sub-value) holds by `decode_discr_payload_valid`: the payload stays
  valid, since the update is a decoded value at the sub-`mty` and `mty_vread` of a tuple is
  that of the field.
- Round trip for fancy bytes: a payload that embeds no cell at the niche reads is plain there
  (`frepr_lift`), hence valid.

### L4.7 The typing layer

- `enum_rest_ok EL 𝔄l i b1 b2 := discr_eval_rest (enum_discr EL 𝔄l) b1 b2 i = Some i` (the
  abstract evaluation of L4.3; for a tag-only layout it is today's `decode_discr (b1 ++
  replicate n Uninit ++ b2)`). `enum_rest`, `enum_rest_at`, `enum_rest_grd`, `sum_node`,
  `view_sum` keep their shapes.
- `cbytes_sum : cbytes ty (pinj i y) l ⊣⊢ enum_rest … ∗ cbytes tyi y (l +ₗ enum_offset …)`:
  `→` by `decode_discr_payload_valid` (the payload of a value is valid); `←` the same with
  the payload's validity from `cbytes tyi y` (plain at the niche reads, N2).
- `GetDiscr` in the case rules reads the payload's bytes at the niche reads, as chunks
  `[(0, b1); (o, pb); (o + n, b2)]`:
  - owned (`type_case_oplace`, `type_case_vplace_deep`, `type_case_oplace_res`): the plain
    bytes of the payload from `cbytes tyi y` (its niche positions are plain, N2;
    `bytes_own_nocell_bytes` when the payload has no cells);
  - `&shr` (`type_case_*_pshr`): the payload's frozen fancy bytes (`bytes_grd_sum`) are
    plain at the niche reads, so the chunk is `fb_erase <$> slice o n fbs`, fixed outside
    the guard as `b1`, `b2` are: `wp_discr_expr_frozen` applies unchanged. This is the
    structural change of §4.4 (the shared view of a sum guards its payload's bytes as well
    as its rest), already prepared by the frozen bytes.
- Writing into the payload of an unfolded `SumLty` keeps its type (`pctx_nosum` forbids
  strong writes below sums), so the refolded payload is valid; a moved-out payload cannot be
  refolded (as today).
- Layout equalities: the effective layout `enum_lay EL ms` now depends on the valid reads of
  the payloads, not only on their sizes and alignments. Strong writes are never below a sum,
  so `pctx_root_layout` is unaffected; but `syn_bincl` (subtyping along `enum_mapₛ`) gets a
  conjunct `syn_vread 𝔄 = syn_vread 𝔅` (pointwise; true for the identity, the relays, the
  struct/enum maps, `uninit_plus_struct`), and `enum_lay_layouts` takes it.

### L4.8 The guaranteed layouts

`null_niche_layout := EnumL [(0, [(0, usize, 0)]); (0, [])]
(DBranch 0 usize (DKnown 1) [((0, 1), DKnown 0)]) PTR_SIZE PTR_ALIGN` with the lemma `null_niche_wf : el_wf null_niche_layout [zst_mty; MPtr]`
(symbolic in `PTR_SIZE`), so `syn_bsize (enumₛ null_niche_layout [unitₛ; at_thin_ptrₛ 𝔄]) =
PTR_SIZE` and `None` is all zeros: Rust's guarantee for `Option<&T>`, `Option<Box<T>>`
(and `Option<NonNull<T>>`). `Option<bool>`'s layout is checked by computation.

### L4.9 Stages

0. N1: the byte model with provenance (outcome below).
1. `lang/`: `vread`, `mty_vread` and its soundness; `vr_pick`, `discr_uniform` (replacing
   `discr_tag_only` in `enum_layout_ok`), `discr_ok`; the laws; tests in `minirust_tests.v`
   (`Option<bool>`, the null niche).
2. `syn_type.v`/`bytes_layout.v`: N2 (the cell regions, `DiscrNoCells`); `syn_vread` in `syn_bincl`; `enum_rest_ok` by
   `discr_eval_rest`; `decode_discr_payload_valid`; `cbytes_sum`; `null_niche_wf`.
3. Typing: the case rules read the payload chunk (owned, deep, res, pshr).
4. Examples (`typing/examples/niche.v`): `Option<Box<i32>>` and `Option<&i32>` at
   `null_niche_layout` (size `PTR_SIZE`), `Option<bool>` with niche 2; a `match` on each,
   owned and through `&shr`.

### Decisions (taken 2026-11-05)

**N1. Pointers are addresses with provenance.** Bytes are `Uninit | Init (b : Z)
(provenance : option block)` (MiniRust's `AbstractByte`). A pointer decodes from
`PTR_SIZE` bytes with the same non-`None` provenance, read as a little-endian address, to
`thin_ptr = block * Z`; integers decode as in MiniRust (ignoring the provenance). Null is the
address 0, allocations never contain it, `thin_ptr_aligned` is the alignment of the address, `+ₗ`
adds to the address. The null niche is an integer read at `usize` (§L4.4). (The
alternatives `MRaw`, a one-step `GetDiscr`, and integer loads of pointers giving pointers,
are not needed.) Implemented first, before the niches (outcome below).

**N2. Cells are excluded by a cell region in `type`** (`ty_cells`, `ty_cells_eq`, with
`syn_cells` on the syntactic types), and `DiscrNoCells EL tyl` is a constraint of `enum_ty`
(§L4.5). (Precise as the earlier option (c), without making `syn_mty` mutual.)

## Outcome: pointers as addresses with provenance (branch `proto/ptr-addr`)

User decision N1 (2026-11-05): "Switch to something closer to the actual MiniRust definition
of AbstractByte: `Uninit | Init (b: Z) (provenance: option block)`. To decode a pointer,
check if the `provenance` is non-None and the same for each abstract byte, and if so,
interpret the bytes as little-endian and return a `thin_ptr (block * Z)`."

- **Bytes and pointers** (`lang/minirust.v`): `AbstractByte := Uninit | Init (b : Z) (p :
  option block)`; `PtrFrag` is gone. A location `l : thin_ptr = block * Z` is a provenance `l.1`
  and an integer address `l.2`. `encode_ptr l` is the `PTR_SIZE` little-endian bytes of
  `l.2`, each `Init d (Some l.1)`; `decode_ptr bs` needs `PTR_SIZE` bytes `Init _ (Some b)`
  with the same `b` and a non-null address (`le_value`), and gives `(b, address)`.
  Integers and Booleans are decoded from `byte_of`, which **ignores the provenance** (as
  MiniRust's `IntType::decode`/`bool` decode, which use `AbstractByte::data`); they are
  encoded without provenance. So an integer read of the bytes of a pointer gives its
  address: the null niche is an ordinary `DBranch` at `usize` (no `MRaw`, no `DNull`).
  A pointer without provenance (an integer cast to a pointer) cannot be represented: its
  decoding fails (UB).
- **Valid addresses**: `ptr_valid_range l n := 0 < l.2 ∧ l.2 + n < int_modulus usize` (the
  `n` bytes at `l` and the address right after them are non-null and in the range of
  `usize`), `ptr_valid l := ptr_valid_range l 0`. `val_wf MPtr (VPtr l) := ptr_valid l`
  (MiniRust's `check_wf` of pointers, and its `addr_valid` of references/boxes without the
  alignment, which `MPtr` does not know); `decode_encode_ptr` needs it. `PTR_SIZE` stays a
  sealed parameter (`0 < PTR_SIZE`), `int_modulus usize = 256 ^ PTR_SIZE`.
- **Semantics** (`lang/lang.v`): `thin_ptr_aligned l a := (a | l.2)` (the address; `block_align`,
  `pos_tz`, `fresh_block_aligned` are deleted). `AllocS` picks a fresh block and an aligned
  valid range (`ptr_valid_range l n`); `alloc_fresh` uses the address `a` (the alignment).
  New `AllocOomS`: an allocation that does not fit in the address space (`a + n ≥
  int_modulus usize`) steps to itself, i.e. does not return (MiniRust stops the machine on
  out of memory; deviation: the machine loops). `Alloc` is no longer atomic (`tactics.v`).
  `wp_alloc_bytes` (by Löb induction on the out-of-memory case) gives `⌜ptr_valid_range l
  sz⌝`; so does `wp_new`. (Former deviation, fixed on branch `ptr-addr`,
  `design_docs/pointer-addresses.md`: the addresses of distinct blocks could coincide.
  Allocations are now disjoint in the address space, `addr_free`, and pointers are compared
  by address, as in MiniRust.) `+ₗ` adds to the address (no wrap-around: out of
  range addresses are not storable values).
- **Pointer values of the syntactic types** (`prophecy/syn_type.v`): `syn_val` of `thin_ptrₛ`,
  `at_thin_ptrₛ 𝔄`, `uniq_borₛ 𝔄` is `Some (VPtr l)` only for a valid `l` (`ptr_valid`), so
  `syn_val_wf` holds. `bytes_layout.v`: `syn_val_at_thin_ptr(_valid)`, `syn_val_uniq_bor(_valid)`,
  `syn_val_thin_ptr(_valid)` (the `_valid` lemmas take any valid range), tactic `inv_ptr_val H`,
  `ptr_bytes_valid`, `ptr_valid_range_shift`, `struct_offset_bound`.
- **The typing layer records the valid ranges of the referents** of pointers (needed for the
  pointers to fields and payloads, whose validity does not follow from that of the base
  address): the ownership, persistent and sharing predicates of `own_bytes` (with the
  freeable), of `&shr` and of `&uniq`; `bytes_grd` (the guarded frozen bytes: the range is
  outside the guard, so every shared view knows it, `bytes_grd_valid`); the pointer nodes and
  their `nval`s (`own_node`, `uniq_node`, `res_node`), `pctx_own` (owned pointers),
  `pctx_ptrs`/`pctx_vptrs` (the pointers on the path of an access: `pctx_ptrs_valid`,
  `pctx_vptrs_valid`, `pctx_own_valid` give the range of the hole), `oplace_own` and the
  owned root `vroot_own`, the view of a blocked leaf (`view_leaf`). Rules that create pointer
  values (borrows, shares, reborrows of fields, `PCell` borrows, `PPtr` conversions, `Alloc`)
  take the ranges from there. `share_view_stmt` and `ofty_owned_share`, `leaf_share_view`,
  `bytes_shr_bor`, `bytes_grd_refl`, `resolve_uniq_body`, `shr_bytes_own_zst`,
  `ghost_shr_intro`, `bytes_grd_sub` take the range of the location as a hypothesis;
  `fields_valid`/`struct_fields_valid` for the fields of a struct.
  `typed_pptr_borrow_mut` takes the validity of the pointer in its precondition (a unique
  borrow of a permission does not expose the range of its box).

## Outcome: cell regions and `DiscrNoCells` (branch `proto/cells`)

User decision N2 (2026-11-05): a cell-region field in the `type` record, recursive on structs
and enums, and a constraint `DiscrNoCells` on `enum_ty`.

- **Syntactic regions** (`prophecy/syn_type.v`): `cell_region := list (nat * nat)` (offset,
  length), `cells_shift`, `in_cells` (decidable). `syn_cells 𝔄`: `[(0, size)]` for `pcellₛ`,
  `tuple_cells` (the regions of the fields at their offsets in `struct_mty`) for `structₛ`,
  `variant_cells` (the union of the regions of the payloads at their offsets in
  `enum_mty`) for `enumₛ`, empty otherwise (primitive types, pointers, ghost types: as
  `syn_nocell`, a cell under another constructor is not part of the MiniRust value).
  `syn_cells_nocell`: no cells, empty region. The law **`syn_fbytes_plain`**: the fancy
  bytes of a value are plain (`inr`) outside the cell region of its type (by
  `syn_fval_cells_plain`, over `frepr`, with `struct_cells_plain`, `enum_cells_plain`).
- **Semantic types** (`typing/type.v`): fields `ty_cells : cell_region` and
  `ty_cells_eq : syn_cells 𝔄 = ty_cells` (every definition sets `ty_cells := syn_cells _;
  ty_cells_eq := eq_refl`, as for `ty_mty`). `ty_fbytes_plain` (`bytes_layout.v`).
- **`discr_no_cells EL 𝔄l`** (`bytes_layout.v`, decidable): every position of every read of
  `enum_discr EL 𝔄l` is outside `syn_cells (enumₛ EL 𝔄l)`. Lemmas:
  `discr_no_cells_nocell` (payloads without cells), `discr_no_cells_below` (reads before every
  payload offset), `discr_no_cells_tagged` (every tagged layout, for any payloads).
- **`Class DiscrNoCells {𝔄l} (EL) (tyl : typel 𝔄l) : Prop := discr_no_cells EL 𝔄l`**
  (`bytes_layout.v`; it depends only on the syntactic types, so the instance of `tyl` is one
  of `hlist_set tyl i ty`). `enum_ty EL tyl` takes `` `{!DiscrNoCells EL tyl} ``, and so do the
  place constructors whose folded type is an enum: `SumLty` and `PSum` (an implicit
  instance argument, so patterns are unchanged; `lty_fold`, `lty_core`, `pctx_plug`,
  `pctx_core`, `pctx_app` pass it on, as `@SumLty _ EL tyl Hd i lt`). Instances (hints): a
  hypothesis (`DiscrNoCells` or `discr_no_cells`), `DiscrNoCells_nocell` (computes
  `forallb syn_nocell 𝔄l`), `DiscrNoCells_tagged`. The hints give terms of type
  `DiscrNoCells _ _` (a term of type `discr_no_cells _ _` does not unify with the instance
  arguments of the constructors in type-class search).
- The lemmas over `enum_ty EL tyl`, `SumLty`, `PSum` take `` `{!DiscrNoCells EL tyl} ``; the
  type-level instances of `fix_ty` take `` `{Hd : ∀ ty, DiscrNoCells EL (T ty)} ``
  (`enum_type_ne`, `enum_type_contractive`, `enum_lft_morphism`; `NonExpansive` of
  `enum_ty` is stated at a fixed proof `Hd : discr_no_cells EL 𝔄l`). In stage 2 the constraint
  is not used yet (the discriminators are still tag-only): it is what the niche reads
  need (§L4.5).

## Outcome: niches (branch `proto/niches`)

The design of §L4 (revised for N1/N2), with these choices.

- **Valid reads** (`lang/minirust.v`): `mty_vread m offset it : option (Z * Z)` (§L4.2; a read is
  always an integer read, N1): `MInt it` at 0 (`0 < int_size it`): its range
  (`int_lo`, `int_hi`); `MBool` at 0 with a one-byte read: `[0, 2)`; `MPtr` at 0 at `usize`:
  `[1, int_modulus usize)` (the address of a valid pointer); a tuple: the field that
  contains the read; **an enum: `None`** (deviation from §L4.2: no hull over the variants,
  so no niche in a niche, e.g. `Option<Option<bool>>` falls back to the tagged layout; the
  bytes of an enum value at its tagger positions need not be the tagger, so the hull would
  need the discriminator). Lemmas: `mty_vread_tuple`, `mty_vread_pos`, `mty_vread_bound`,
  `mty_vread_nonempty`, and the soundness `decode_vread` (plain bytes that decode) and
  `frepr_vread` (fancy bytes, `lang/fvalue.v`: the plain bytes at the read are in range).
- **Uniformity** (§L4.3): `vr_pick fb ch lo hi` (the child for all integers of `[lo, hi)`,
  `vr_pick_sound`, `vr_pick_elem`), `read_uniform` (disjoint from the payload, or at a valid
  read whose `vr_pick` is defined), `discr_uniform vars sz d` (a boolean recursion,
  `discr_uniform_branch`; every read of every branch within the size and uniform for every
  variant), replacing `discr_tag_only` (deleted) in `enum_layout_ok`.
- **`discr_ok`** is an abstract run per variant: `discr_eval_r (variant_reader v) d = Some i`,
  where `variant_reader` gives the tagger's integers as `[z, z+1)` and the payload's valid
  reads; `discr_eval_r` branches by `vr_pick`; `discr_eval_r_sound` relates it to
  `discr_eval`. `decode_discr_encode` (the round trip) reads the payload's encoding by
  `decode_vread`. The tagged layouts are uniform (`discr_uniform_seq`, `seq_discr_eval_r`).
- **The independence law** `decode_discr_payload`: on bytes that agree outside the payload
  of variant `k`, if the reads of the second payload at the valid reads are defined and in
  range wherever those of the first are, the discriminant is the same. Corollaries:
  `decode_discr_payload_dec` (plain payloads that decode), `decode_discr_payload_fancy`
  (fancy payloads), `decode_discr_payload_open` (a fancy payload and its opened plain bytes,
  `gmb_cells.v`). They replace `decode_discr_agree_payload` and
  `decode_discr_inserts_payload` (deleted).
- **`frepr_enum` has a new premise `reads_plain d fbs`**: the reads of the discriminator are
  on plain bytes (so the discriminant does not depend on the contents of cells, and a
  value can be re-represented after its cells are opened: `decode_discr_plain_eq`,
  `gopen_rec`). The typing layer establishes it from `DiscrNoCells`
  (`discr_no_cells_payload`: the payload bytes at the reads are outside its cell region, so
  plain by `syn_fbytes_plain`).
- **Layout equalities** (§L4.7): `syn_bincl` has a fifth conjunct `mty_vread_eq (syn_mty 𝔄)
  (syn_mty 𝔅)` (`syn_bincl_vread`; proved for the identity, `syn_bincl_same`, compositions,
  inverses, struct maps `mty_vread_eq_tuple`, enum maps, the uninit split); `el_wf_layouts`
  and `enum_lay_layouts` take `Forall2 mty_vread_eq`; `syn_bincl_enum_map` takes
  `discr_no_cells` for both sides.
- **The rest of an enum** (`bytes_layout.v`): `enum_rest_ok EL 𝔄l i b1 b2` keeps its shape
  but its third conjunct is now *some* payload `pb` valid at the reads
  (`enum_reads_valid`: wherever a read in the payload is defined it is in the range of the
  valid read) with `decode_discr d (b1 ++ pb ++ b2) = Some i` (an existential witness instead
  of the abstract `discr_eval_rest` of §L4.3). `enum_rest_discr`: with any payload whose
  reads are defined and valid (`enum_reads_def`), the discriminant is `i`. Hence
  `syn_bytes_enum` (plain, `enum_reads_dec`), `syn_fbytes_enum` (fancy; it takes
  `discr_no_cells`, now a class too: `Existing Class discr_no_cells`, with the same hints as
  `DiscrNoCells`), `cbytes_sum`, `bytes_frz_sum`, `bytes_grd_sum`, `gcont_enum_intro` and
  `val_cells_enum` (with `payload_plain`), and `syn_bincl_enum_map`.
- **`GetDiscr` in the case rules reads the bytes of the whole enum** (rather than the chunks
  `b1`, `b2` of the rest, or the chunk of the payload of §L4.7): owned leaves
  (`type_case_oplace`, `type_case_vplace_deep`, `type_case_oplace_res`, and the deep case of
  a unique borrow) read the owned fancy bytes before splitting them (`wp_get_discr_cbytes`,
  `ltype.v`, by `wp_get_discr_fbytes`: each read of the discriminator is on plain bytes,
  `gfbytes_read_acc`, and the discriminant is that of `frepr_enum`, `ty_fbytes_discr`);
  below a shared reference the frozen fancy bytes of the enum (`bytes_grd`, fixed outside
  the guard) are read (`wp_discr_expr_fbytes_frozen`, with the generalized
  `wp_discr_expr_frozen` of `lang/proofmode.v`: a reader and an accessor per read instead of
  chunks). `enum_rest_chunks`, `wp_get_discr_enum(_frozen)`, `wp_discr_expr_enum_frozen`
  are deleted.
- **Guaranteed layouts** (§L4.8): `null_niche_layout` and `null_niche_wf` (symbolic in
  `PTR_SIZE`; it needs the new exported fact `PTR_ALIGN_usize : int_align usize =
  PTR_ALIGN`).
- **Tests**: `lang/minirust_tests.v`: `Option<bool>` (`optb_layout`, niche 2: encodings,
  decodings, an invalid byte, a non-uniform discriminator rejected, `GetDiscr` after a store
  of `Some true`), the null niche (`optp_mty`: well formed, size `PTR_SIZE`, `None` is
  `encode_int usize 0`, round trips, `GetDiscr` after a store of `Some l'`).
  `typing/examples/niche.v`: `Option<bool>`, `Option<Box<i32>>`, `Option<&i32>`, each
  matched owned in a box (`type_case_oplace`) and through `&shr` (`type_case_oplace_pshr`),
  only `functional_extensionality_dep` as an axiom. (The branches return `0`/`1` and drop
  the box; the inner box of `Some` is leaked by `lty_resolve_just`.)

## Arrays (constant indices)

Status: implemented (2026-11-05, branch `proto/arrays`; see "Outcome: arrays" below). User request: an array type `[T; n]`
with array place expressions, to start with constant indices only.

### A1. `mty`: an array is a tuple at computed offsets

MiniRust's `Type::Array { elem, count }` has stride `elem.size` (a multiple of
`elem.align`, by well-formedness), size `count * stride` and alignment `elem.align`; its
encoding is the concatenation of the encodings of the elements, and its decoding decodes
each `stride`-byte chunk. That is exactly the encoding, decoding and well-formedness of the
tuple of `count` copies of `elem` at the offsets `i * stride`. So **no new `mty`
constructor**:

```coq
Definition array_offsets (n sz : nat) : list nat := (λ i, i * sz) <$> seq 0 n.
Definition array_layout (n sz al : nat) : struct_layout := SL (array_offsets n sz) (n * sz) al.
Definition array_mty (m : mty) (n : nat) : mty :=
  sl_mty (array_layout n (mty_size m) (mty_align m)) (replicate n m).
Lemma array_layout_wf m n : mty_wf m → sl_wf (array_layout n (mty_size m) (mty_align m)) (replicate n m).
```

- Rejected: a constructor `MArray m n`. It would need its own cases in `encode`/`decode`,
  the three laws, `mty_wf(b)`, `frepr`, `fv_sub`/`fv_upd`, `mcells`/`gcells`,
  `mty_vread` (and its soundness), `syn_cells`, `mty_vread_eq`, … for exactly the
  behaviour that `MTuple` already has. A `MArray` becomes worthwhile with *variable*
  indices only if the semantics needs to compute `i * stride` itself (a MiniRust
  `Index` place projection); with constant indices the offsets are literals.
- Valid reads: `mty_vread` of a tuple is that of the field containing the read, so a
  discriminator can use a niche in an element (e.g. `Option<[bool; 2]>`). Cell regions:
  `tuple_cells`, the regions of the elements at `i * stride`.
- `array_layout_wf`: disjoint (`i ≠ j` ⇒ the strides do not overlap), in bounds
  (`i < n` ⇒ `i * sz + sz ≤ n * sz`), aligned (`al ∣ sz` ⇒ `al ∣ i * sz`, `al ∣ n * sz`).
  Hence `struct_lay` keeps it (`struct_lay_array`): the effective layout of an array is
  the array layout, and `struct_offset … i = i * stride`.
- Zero-sized arrays (`n = 0`) have the alignment of the element (MiniRust), unlike
  `c_layout []` (alignment 1); this is why `array_layout` is not `c_layout (replicate n m)`
  (which coincides for `n > 0`).

### A2. Syntactic type and type: structs with replicated fields

```coq
Notation array_lay n 𝔄 := (array_layout n (syn_bsize 𝔄) (syn_align 𝔄)).
Notation arrayₛ n 𝔄 := (structₛ (array_lay n 𝔄) (replicate n 𝔄)).
Definition array_ty {𝔄} n (ty : type 𝔄) : type (arrayₛ n 𝔄) := struct_ty (array_lay n 𝔄) (hreplicate n ty).
```

- The value of `arrayₛ n 𝔄` is `plist ~~ (replicate n 𝔄)`, i.e. an `n`-tuple `-[a0; …]`
  for a literal `n`. Decision: not `vec ~~𝔄 n` / `list ~~𝔄`. A new `syn_type` constructor
  `arrayₛ n 𝔄` with a `vec` value would need its own cases in every `syn_type` fixpoint
  (`syn_mty`, `syn_val`, `syn_fval`, `syn_cells`, `syn_nocell`, `syn_type_beq`,
  `inh_syn_type`, the prophecy interpretations, …), and its own place type and context
  step with their cases in every fixpoint of `ltype.v`, `lpath.v`, `pctx_acc.v` and the
  place proofs — a second copy of the struct machinery (L2b). As a struct, every struct
  lemma, instance and place rule applies unchanged. `plist ~~ (replicate n 𝔄)` and
  `vec ~~𝔄 n` are isomorphic, so a `vec` view can be added on top later.
  `syn_mty (arrayₛ n 𝔄) = array_mty (syn_mty 𝔄) n` (`syn_mty_array`),
  `syn_bsize = n * syn_bsize 𝔄`, `syn_align = syn_align 𝔄`.
- Instances (`typing/array.v`): `Copy`, `Send`, `SendUpd`, `Sync`, `ResOwn` of `array_ty n
  ty` from those of `ty` (via `ListCopy (hreplicate n ty)`, …), `NoCell (arrayₛ n 𝔄)` from
  `NoCell 𝔄`; `array_resolve` (every element satisfies `Φ`, from `resolve … ty Φ`);
  `array_subtype`/`array_eqtype` from `subtype … ty ty' f` and `syn_layout 𝔄 = syn_layout
  𝔅` (the layout parameter mentions the element layout, so the struct relay
  `struct_relayₛ` moves `array_lay n 𝔄` to `array_lay n 𝔅`; the map is element-wise,
  `array_mapₛ n f`).

### A3. Places: the struct zipper

- The place type of an unfolded array is `StructLty (array_lay n 𝔄) lts` with `lts :
  hlist lty (replicate n 𝔄)` (notation `ArrayFieldsLty`); unfolding/folding (owned, behind
  `&uniq`, resolved) are the struct rules at the array layout (`tctx_unfold_oplace_array`,
  `type_unfold_vplace_array_instr`, …).
- The place step `PFieldIndex i` is the struct zipper step `PField (array_lay n 𝔄) lb K la` with
  `lb : hlist lty (replicate i 𝔄)`, `la : hlist lty (replicate j 𝔄)`, `n = i + 1 + j`: the
  index is `i = length lb`, so the side condition `i < n` holds by construction, and the
  siblings are kept literally (one may be borrowed or moved out while another is accessed).
  For a literal `n`, `replicate i 𝔄 ++ 𝔄 :: replicate j 𝔄` and `replicate n 𝔄` are
  convertible, so no cast is needed. Offset: `struct_offset (array_lay n 𝔄) _ i`, which is
  `array_offset n 𝔄 i = i * syn_bsize 𝔄` (`array_offset_eq`).
- Every unified place rule (read, move, write, memcpy, share, borrow, resolve, drop,
  unblock) is generic in the context, hence works through `PFieldIndex`.
- Programs index with `+ₗ #(array_offset n 𝔄 i)` (convertible to the offset that the rules
  compute; `array_offset_eq` turns it into `i * stride`).

### A4. Later: variable indices

A dynamic index needs a different step (the zipper position is not known statically): e.g.
`PIndexDyn n i K` with a pure `i < n` side condition (bounds check), whose siblings are all
the folded `OfTy ty` (no sibling may be borrowed), and a value `vec`/`list` view with
`vlookup`/`vinsert`. That is when `arrayₛ` as a separate constructor (or a `vec` refinement
on the struct) may pay off.

## Outcome: arrays (branch `proto/arrays`)

As designed in "Arrays (constant indices)" above: an array is a struct of replicated fields
at a computed layout; no new `mty`, `syn_type` or place constructor.

- **`mty`** (`lang/minirust.v`, section "Arrays"): `array_offsets n sz` (`i * sz` for `i < n`),
  `array_layout n sz al := SL (array_offsets n sz) (n * sz) al`, `array_mty m n := sl_mty
  (array_layout n (mty_size m) (mty_align m)) (replicate n m)` (MiniRust's `Array { elem,
  count }`), `array_layout_wf` (for every well-formed element, using `mty_align_divide`),
  `struct_lay_array` (the effective layout is the array layout), `array_mty_struct`,
  `array_mty_wf`, `mty_size_array`, `mty_align_array`, `lookup_array_offsets`,
  `lookup_array_fields`. Encoding, decoding, valid reads (`mty_vread`) and cells are those
  of tuples. Tests (`lang/minirust_tests.v`): `[i32; 3]` is `MTuple [(0, i32); (4, i32);
  (8, i32)] 12 4`, its encoding is the concatenation, it decodes back, `[i32; 0]` has
  alignment 4, `[*const T; 2]` has size `2 * PTR_SIZE`, the valid read of the second byte of
  `[bool; 2]` is `[0, 2)`, and `Option<[bool; 2]>` with the niche 2 in byte 1 is well formed
  (`optab_wf`) and decodes `None`.
- **Syntactic level** (`typing/bytes_layout.v`, section "Arrays"): notations `array_lay n 𝔄
  := array_layout n (syn_bsize 𝔄) (syn_align 𝔄)` and `arrayₛ n 𝔄 := structₛ (array_lay n 𝔄)
  (replicate n 𝔄)` (value `plist ~~ (replicate n 𝔄)`); `array_offset n 𝔄 i` (`simpl never`, an
  alias of `struct_offset` at the array layout, so it is convertible to the offset that the
  place rules compute for literal `n`, `i`); `array_offset_eq : i < n → array_offset n 𝔄 i = i *
  syn_bsize 𝔄`, `array_offset_mid` (the zipper form), `syn_mty_array`, `syn_bsize_array`,
  `syn_align_array`, `struct_lay_array_syn`, `struct_offsets_array`. `util/fancy_lists.v`:
  `hreplicate`, `preplicate`, `p2replicate`.
- **Type** (`typing/array.v`): `array_ty n ty := struct_ty (array_lay n 𝔄) (hreplicate n ty)`;
  `array_ty_ne`, `array_type_ne`/`array_type_contractive` (recursive types through arrays);
  instances `array_nocell` (`NoCell (arrayₛ n 𝔄)` from `NoCell 𝔄`), `array_copy`,
  `array_send`, `array_send_upd`, `array_sync`, `array_res_own`; `array_resolve` (hint,
  priority 5: every element satisfies `Φ`; `array_resolve_just` at 10);
  `array_mapₛ n f` (`struct_relayₛ ∘ₛ struct_mapₛ (p2replicate n f)`), `array_subtype` /
  `array_eqtype` (needs `syn_layout 𝔄 = syn_layout 𝔅`: the layout parameter mentions the
  element layout); `array_outlives_E_elctx_sat`.
- **Places** (`typing/array.v`): notations `ArrayFieldsLty n 𝔄 lts := StructLty (array_lay n 𝔄)
  lts` and `PFieldIndex n 𝔄 lb K la := PField (array_lay n 𝔄) lb K la` (element `length lb`,
  in bounds by construction); the struct rules at the array layout:
  `tctx_unfold/fold_oplace_array` (owned), `type_unfold/fold_vplace_array_instr` and
  `type_unfold/fold_oplace_array_instr` (behind `&uniq`), `tctx_unfold_oplace_res_array`
  (resolved). All other rules are used unchanged through `PFieldIndex`.
- **Examples** (`typing/examples/array.v`; only `functional_extensionality_dep`):
  - `arr_ops_type`: `Box<[i32; 3]>`: `x[1] = 5`, `let v = x[1]`, `&mut x[2]` and `*r = v`
    through the borrow (ended by `Endlft`), `&x[0]` and a read through the shared reference,
    `x[1] = w`; result `[a0, a0, 5]`;
  - `replace_first_type`: `Box<[Box<i32>; 2]>`: move `x[0]` out (`Moved`), re-initialize it
    with `y`, drop the old box;
  - `set_inner_type`: `struct S { a: i32, b: [i32; 2] }` (`repr(C)`, the layout
    `c_layout [MInt i32; array_mty (MInt i32) 2]`): `s.b[1] = 3; s.b[0] = s.a` through the
    nested steps `PField SL _ (PFieldIndex 2 _ _ PHole _) _`, offsets `struct_offset SL Sl 1 +
    array_offset 2 i32ₛ i`;
  - `set_mid_type`: `&mut [i32; 3]`, unfolded and folded behind the unique borrow, `( *b)[1]
    = 4`;
  - `memcpy_elem` (`MemCopy` between elements of two arrays), `drop_box_array` (dropping a
    box of an unfolded `[Box<i32>; 2]` frees the inner boxes), `resolve_array` (the hint),
    and the instances `Copy [i32; 3]`, `Send`/`Sync [int; 3]`, `NoCell`.
  The example file takes ~2.5 minutes (mostly the kernel checks of `arr_ops_type`).
- **Deviations / notes**:
  - the value is a `plist` (an `n`-tuple), not a `vec`; for literal `n` it is `-[a0; …]`;
  - `PFieldIndex` is not a separate constructor: an index is the length of the zipper prefix, so
    there is no `i < n` side condition to discharge, and the siblings may be in any place
    state (blocked, moved, shared);
  - `int_ty i32` has no `Send` instance (a pre-existing gap of `int.v`), so the `Send` test
    uses `int`;
  - variable indices are not supported (see A4).

## Outcome: array repeat (branch `array-repeat`)

MiniRust's `ValueExpr::Repeat` (Rust's `[e; n]`).

- **Expression** (`lang/lang.v`): a derived form, not a new construct (so `head_step`, the
  evaluation contexts and the adequacy proofs are unchanged): `array_repeat n e := let: "_r" :=
  e in MkTuple (replicate n "_r")`. `e` is evaluated once; the binding is one beta step
  (`pure_array_repeat_bind`, `lang/lifting.v`) and the tuple one more (`pure_mk_tuple`). For
  `n = 0` the value is just dropped. `array_repeat_body_closed` (closedness of the body for
  any `n`); `W.of_expr` (`lang/tactics.v`) unfolds `array_repeat` (for literal `n`), so the
  closedness of programs that use it is solved as usual.
- **Rules** (`typing/array.v`, section "Array repeat"); the operand is consumed (as the fields
  of `type_mk_struct_val_instr`):
  - `type_array_repeat_copy_instr : Copy ty → typed_instr E L I +[p ◁ᵥ ty] (array_repeat n p)
    (λ v, +[v ◁ᵥ array_ty n ty]) (λ post '-[x], post -[preplicate n x])`, for any `n` with
    `ArrayLen n` (for `n = 0` the value is `-[]`: a `Copy` value needs no drop or resolution);
  - `type_array_repeat_one_instr : typed_instr E L I +[p ◁ᵥ ty] (array_repeat 1 p) (λ v, +[v
    ◁ᵥ array_ty 1 ty]) (λ post '-[x], post -[-[x]])`, for any `ty` (e.g. a box).
  The value of the array is `preplicate n x` (a `plist`, as every array value), not
  `list_to_array (replicate n x)` (whose index is `length (replicate n x)`, not `n`).
  Not covered: a non-`Copy` repeat of length `0` (Rust drops the operand; with these rules,
  resolve or drop it first and build `[]` otherwise), and repeats of a constant item.
- **Examples** (`typing/examples/array_repeat.v`): `rep3` (`[x; 3]: [i32; 3]`, result `-[z; z;
  z]`), `rep0` (`[x; 0]`), `rep1` (`[b; 1]: [Box<i32>; 1]`).

