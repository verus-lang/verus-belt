# Unfolded slice elements: borrowing different fields of slice elements at the same time

Status: **design only, not implemented.** Written against `main` at `77c97ef0`; nothing was
built. The decisions of §6 are recorded (user, 2026-12-24): D1–D7, D9 and D10 as recommended,
and D8 with an expanded scope (boxes, `&mut`, enums and unions inside elements), designed in
`slice-unfold-d8-design.md`, whose decisions E1–E12 are open. That document also lists (its
§1) the points of this one that the code has since made stale, among them `RsvBlocked`, which
no longer exists (two-phase borrows are a reservation plus a unique borrow).

The user's request: "We need to be able to unfold slice types (e.g., `SliceLty (OfTy u64, OfTy
u64)`) because we need to able to borrow from different fields (i.e., in Rust, you can borrow
from a[i].0 and a[j].1 at the same time, though a[i].0 and a[j].0 are always considered
overlapping). If we borrow from `a[i].0` we end up with `SliceLty (UniqBlocked u64, OfTy
u64)`. The main question the design needs to answer is, when we borrow from field i, how
exactly do we handle all the other indices."

Short answer (§3): **all the other indices get the same blocked place type, as "phantom"
blocked leaves**. Their values are frozen, and they come back unchanged when the lifetime
ends. They have no lender, and their refinement is their current value. Only the borrowed index
has an entry in the blocking map, so only it gets the borrow's prophecy. Elements are reached
by a new *focus* form `SliceAtLty lt px lt'`, which has one exceptional element and keeps
absolute element paths. This form avoids rewriting the blocking map when the slice is split or
joined. After the operation on the element, an *absorb* rule makes the slice uniform again.

---

## 1. What exists today (checked against the code)

### 1.1 Slice place types (`typing/ltype.v:395–455`)

| Constructor | Meaning | Interpretation (`Owned m`) |
|---|---|---|
| `SliceLty (ty: type 𝔄) : lty (sliceₛ 𝔄)` | folded elements, any length; the argument is a **type**, not a place type | `slice_node (λ _, leaf_owned_s c m ty PatLeaf)`: one `OfTy ty` leaf per element |
| `ArrayLty (n: nat) (lt: lty 𝔄)` | exactly `n` elements, **all with the same place type `lt`** | `array_node n (λ j, ltype_own … lt (pat_nth p j))` |
| `ConcatLty l r px` | left part of length `px_len px n`, right part the rest | `concat_node` |
| `AsSliceLty n ty lt : lty (arrayₛ n 𝔄)` | the array `[ty; n]` as the slice place `lt` | `asslice_node` |
| `AsArrayLty k ty w lt : lty (sliceₛ 𝔄)` | a part of `k` elements as the array place `lt` | `asarray_node` |

`plen = ConstLength n | VariableLength p | EndLength k` (`ltype.v:163`).

The steps are `PConcatL`, `PConcatR`, `PElem w K` (the element of `ArrayLty 1`, with a default
value `w`), `PAsSlice` and `PAsArray` (`lpath.v:922–944`).

- **Uniformity already exists, but only at a known length.** Every element of `ArrayLty n lt`
  has the same place type `lt`, while each element has its own refinement: the refinement of a
  slice place is the list of the element refinements (`prfn_list`, `ltype.v:285`). The pattern
  is `PatStruct (replicate n (lty_pat lt))` (`ltype.v:499`). Several fixpoints depend on `n`:
  `lty_excl` (`concat … seq 0 n`, `ltype.v:2102`), `lty_otoks` (`ltype.v:589`) and
  `lty_num_receipts` (`n * …`, `lpath.v:633`). Most of the other cases (`lty_view`,
  `ltype_obownb`, `lty_bfacts`, `lty_uok`, `lty_wfg`, `lty_shrinb`, `lty_nouq`, `lty_cunblk`'s
  `scunblk_array`, the byte unblock `ltype_owned_bytes_unblock_gen`) already recurse into a
  non-leaf `lt` element by element, in parallel (`big_sepL2_fupd`).
- **`SliceLty (StructLty …)` cannot be written.** `SliceLty` takes a `type`. The only place
  type of a slice of unknown length with unfolded elements would be `ArrayLty n lt` with `n`
  fixed, and that is not available for a `&mut [T]` or a `Box<[T]>`.
- **Indexing today is approach (B) below.** `type_vplace_slice_split_path_instr`,
  `_split_const_` and `_subslice_to_array_` (`place_proj_cases.v:631–909`) are stated **only
  for `SliceLty ty`** and `ArrayLty k (OfTy ty)`. An element is reached as
  `ConcatLty (SliceLty ty) (ConcatLty (ArrayLty 1 (OfTy ty)) (SliceLty ty) (ConstLength 1))
  (VariableLength i)`. After `&mut a[i]`, the hole is `ArrayLty 1 (UniqBlocked ty β)`, and the
  slice **must stay split** until `β` ends and the leaf is unblocked: the join rules only take
  `SliceLty ty` parts (`examples/slice_field.v`, `borrow_elem`). The examples
  `compound_slice.v` and `compound_fat.v` hold `ArrayLty 1 (ShrBlocked …)` in the same way.
- **Refinements are canonical** (`lty_rfn`, `lpath.v:196`). A place element `p ◁ₗ lt` has the
  model `(x, ζm)`: the value and the blocking map, a list of `(path, prophecy id)`. The
  refinement of every leaf is computed from these:
  - `OfTy`: `PlaceIn x`;
  - `UniqBlocked`: `PlaceGhost x (blk_lookup ζm q)`, the prophecy of the variable whose id is
    at the leaf's path `q`. `blk_lookup` returns `1%positive` when the path is absent
    (`lpath.v:72`);
  - element `j` of a slice place is at path `fcode j ++ q`; the parts of a `ConcatLty` are at
    `fcode 0 ++ q` and `fcode 1 ++ q`. **Paths are relative to the concat structure.**
  - The borrow conses `(pctx_vpath K, ξ)` onto `ζm` (`type_borrow_place_instr`,
    interface.md:9111). The unblock keeps `ζm` (`x'.2 = x.2`) and takes the final value from
    `oplace_blk_fin`/`vplace_blk_fin` (`vplace.v:98`), so **stale entries stay in `ζm`**.
  - Hole changes (`vhole_conv`, `place_proj_cases.v:101`) require
    `∀ y ζm q, lty_rfn lt' y ζm q = lty_rfn lt y ζm q`.
- **Receipts.** A place holds `⧗(lty_vnrc lt)`, one batch of `S e` per blocked leaf
  (`lty_num_receipts`), a static number. A ghost rule of `k` steps gets `⧗(k·S(S D))`
  (`vplace_ghost`, `place_ghost.v:140`), so a rule can mint receipts by taking more `Skip`s.
  The compound unblock already pays for all the parts it unblocks at once with one receipt
  (`unblock_tctx_vplace_comp`, `lty_scnt`: "one for all its elements").

### 1.2 What Rust's borrow checker does

In `place_conflict`, `Index` against `Index` (and against `ConstantIndex` or `Subslice`) is
"equal or disjoint": the comparison goes on as if the indices were equal. Two fields are
disjoint. So:

| Rust | accepted? |
|---|---|
| `let x = &mut a[i].0; let y = &mut a[j].1;` | yes |
| `let x = &mut a[i].0; let y = &mut a[j].0;` | no (E0499), even with `i = 0`, `j = 1` constants |
| `let x = &mut a[i].0.x; let y = &mut a[j].0.y;` | yes |
| `let x = &a[i].0; let y = &a[j].0;` | yes |
| `let x = &a[i].0; let y = &mut a[j].0;` | no (E0502) |
| `let x = &mut a[i].0; let v = a[k].0;` (copy) | no (E0503) |
| `let x = &mut a[i].0; let v = a[k].1; a[k].1 = 5;` | yes (the bounds check reads only the length) |
| `let x = &mut a[i].0; let e = &a[k];` | no |
| `let x = &mut a[i].0; let s = &a[1..];` | no (`Subslice` against `Index` overlaps) |
| `let x = &a[i].0; let s = &a[1..];` | yes |
| `let x = &mut a[i].0; let n = a.len();` | no (`len` takes `&*a`) |
| moving out of `a[k].1` (non-`Copy`) | never (E0508) |

So the column `.0` is blocked **for every index** once one `a[i].0` is mutably borrowed. That
is exactly the uniform reading.

---

## 2. The meaning of `SliceLty lt` with an unfolded element

- `SliceLty lt` (any length): **every element has the place type `lt`**: the same shape, the same
  blocking pattern and the same lifetimes. Each element has its own refinement (the list `es`)
  and its own value. The folded type is `slice_ty (lty_fold lt)`, as for `ArrayLty`. Owned
  interpretation: `slice_node (λ j, ltype_own … lt (pat_nth p 0))`. This is `ArrayLty`
  without the length, with the pattern `PatStruct [lty_pat lt]`: every element has pattern
  `pat_nth p 0`, and no new `lpat` constructor is needed. `SliceLty (OfTy ty)` is today's
  `SliceLty ty`.
- What varies per element is only the refinement. It is canonical: element `j` is
  `lty_rfn lt x_j ζm (fcode j ++ q)`. So a `UniqBlocked` leaf of element `j` is "real" (it has a
  lender) if and only if `ζm` has an entry at its path.
- What the place type does not record, and what the user must not rely on: *which* element of
  a blocked column has a lender. The specification learns it from the blocking map, which it
  sees as `x.2`.

---

## 3. The central question: what happens to the other indices

Running example (`a: &mut [(u64, u64)]`, or `Box<[(u64,u64)]>`):

```rust
fn f(a: &mut [(u64, u64)], i: usize, j: usize, k: usize) {
    let x = &mut a[i].0;     // (1)
    a[k].1 += 1;             // (2) ok in Rust
    let v = a[k].1;          // (3) ok
    let y = &mut a[j].1;     // (4) ok
    std::mem::swap(x, y);    // (5)
    // a[j].0 = 0;           // rejected by Rust: column .0 is borrowed
}                            // (6) both lifetimes end; a is folded back
```

### 3.1 (A) Uniform blocking with phantom siblings (recommended)

After (1) the place is `SliceLty (StructLty L +[UniqBlocked u64 κ1; OfTy u64])`, the user's
form.
- **Element `i`.** Its `.0` leaf is a real blocked leaf: the entry `(fcode 0 ++ fcode i ++ q,
  ξ)` in `ζm`, refinement `PlaceGhost`, unblocked to the borrow's final value.
- **Every element `j ≠ i`.** Its `.0` is a **phantom** blocked leaf. Nothing was lent and `ζm`
  has no entry at its path. Its refinement is its current value. The leaf's ownership is the
  existing `uniq_blocked_owned m ty κ (PlaceIn x_j)`: an inheritance `[†κ] ={lazyB}=∗ …` that
  gives back what we already own. It is made from the leaf we hold, in the same way as
  `uniq_blocked_root_intro` (`uniq_util.v`). This is sound because a phantom leaf only adds a
  restriction: until `κ` ends, no rule reads, writes, moves or borrows it.
- **The specification.** Before (1), the model is `(xs, ζm)`. After (1), it is
  `(xs, (path_i, ξ) :: ζm')`, where `ζm'` is `ζm` without the entries at the `.0` paths of the
  siblings. These entries can only be stale (§3.1.2). At the end of `κ1` the value becomes
  `<[i := (final ξ, xs[i].1)]> xs`, which is what RustHorn gives for `&mut a[i].0`.
- **(2) and (3)** `a[k].1` for an unknown `k`: focus on `k` (§3.4). The element has `lt`, its
  `.1` is `OfTy u64`, and it is read or written by the generic rules. The relation between `k`
  and `i` never matters, because every element has the same place type.
- **(4)** `&mut a[j].1`: focus on `j`, borrow `.1` at `κ2`, then absorb. The siblings' `.1`
  become phantom `UniqBlocked u64 κ2`, and the place is
  `SliceLty (StructLty L +[UniqBlocked u64 κ1; UniqBlocked u64 κ2])`. The case `j = i` needs
  no case split: element `i` has `.0` real at `κ1` and `.1` real at `κ2`.
- **`a[j].0`** in any form (read, write, borrow): in the focused element, `.0` is
  `UniqBlocked`, so no rule applies. This matches E0499 and E0503.
- **(6) The unblock** at `†κ2`, then at `†κ1`. Each is a *column unblock* (§3.5): every
  element's `.1`, then `.0`, becomes `OfTy`. A real leaf takes its final value from the
  prophecy, and a phantom leaf keeps its value. The places are then folded element-wise
  (`StructLty` of `OfTy` fields to `OfTy (u64, u64)`) and back to `SliceLty (OfTy …)`, and
  then to the `&mut [T]` value.

**Multiple borrows.**
- `a[i].0` and `a[j].1` mutable: shown above.
- `a[i].0` shared twice: the column `.0` becomes `ShrBlocked (OfTy u64) κ`. A second
  `&a[i].0` re-shares the shared-blocked leaf at `γ ⊑ κ` (the existing rule).
- `a[i].0` and `a[j].0` shared: the same, at `γ ⊑ κ`. This is the existing restriction for
  any re-share. It costs no expressivity: the proof may choose one `κ` that covers both uses.
- `a[i].0` shared and `a[j].1` mutable: the column types are `ShrBlocked` for `.0` and
  `UniqBlocked` for `.1`.
- Nested fields: `a[i].0.x` and `a[j].0.y` give
  `SliceLty (StructLty +[StructLty +[UniqBlocked κ1; UniqBlocked κ2]; OfTy])`. `a[j].0` as a
  whole is then blocked, as in Rust.

**Shared borrow of `a[i].0`.** The siblings must really be shared at `κ`: a phantom
`ShrBlocked` leaf needs the guard of its bytes and `ty_shr κ` so that the leaf can be read.
The share-absorb rule therefore shares the `.0` leaf of every sibling, in parallel. This is
the same induction as `shrin_share`, which already "shares slice nodes in parallel"
(`shrblocked-lty.md` §8.3). It needs `κ` alive. `ShrBlocked` keeps the contents' refinement
(`PlaceIn`), so the blocking map is not involved.

#### 3.1.1 How a phantom leaf is refined (decision D3)

The blocked leaf of `lt` must denote the sibling's current value, but its canonical refinement
is `PlaceGhost x (blk_lookup ζm q)`. With no entry, that is the prophecy of variable `1`,
which nobody owns, so a phantom leaf could not be interpreted. Three options:
- **(a) A lookup with a default.** `lty_rfn (UniqBlocked _ _) x ζm q` is `PlaceGhost x ζi` if
  `ζm` has `(q, ζi)`, and `PlaceIn x` otherwise; the same for `RsvBlocked`. The final value at
  a path (`vplace_blk_fin`, `oplace_blk_fin`) gets the same default (the current value).
  `lty_rshape (UniqBlocked)` becomes a new shape `RSBlk` (`PlaceIn`, or a prophetic leaf with
  fitting bytes). The specification sees nothing new for the siblings: their value does not
  change and the unblock gives it back. **Statement impact:** the existing unblock rules say
  "new value = `oplace_blk_fin K x π`". For a path with no entry, this changes from "the value
  of variable 1" to "the current value". That is a strengthening of their conclusions in a
  case that no existing rule produces: every `UniqBlocked` and `RsvBlocked` leaf comes from a
  borrow, which conses its entry, and entries are never removed. **It needs approval.**
- **(b) A fresh prophecy per sibling, resolved at once.** The absorb rule creates, for each
  `j ≠ i`, a variable `ξ_j` resolved to `(x_j, bytes_j)`, and conses `|xs| - 1` entries. Its
  transformer is
  `λ post '-[(xs, ζm)], λ mask π, ∀ ξs, length ξs = length xs →
     (∀ j, j ≠ i → (π (uniq_prvar (xs !!! j).0 (ξs !!! j))).1 = (xs !!! j).0) →
     post -[(xs, col_entries ξs ++ ζm)] mask π`.
  This is the transformer for column `.0`; the general one uses the element path. No existing
  statement changes, but every specification that goes through a column borrow carries these
  facts, and the column unblock gives `π`-values that the user rewrites with them.
- **(c) A separate phantom constructor**, for example `FrozenLty ty κ`. This breaks
  uniformity: element `i` must have the same place type as the others. It does not work alone.

**Recommendation: (a)** if the user approves the vacuous strengthening; otherwise (b).

#### 3.1.2 Stale entries (decision D4; only with D3 (a))

The unblock keeps the entries of the blocking map, so a sibling path can have an old entry,
for example from an earlier `&mut a[j].0` that has since ended. That entry would make the
phantom leaf real, with a resolved variable. The absorb rule removes the entries at the
siblings' new blocked paths: `ζm' = filter (λ e, ¬ sibling_path e.1) ζm`, a pure function of
`(px_len px, pctx_vpath K, lt, lt')`. No path outside the hole has these suffixes
(`fcode_suffix_ne`), and before the absorb those positions are `OfTy` and do not look anything
up, so the refinement of the whole place does not change. The alternatives are a precondition
"no entry" (which fails after an earlier borrow of `a[j].0`) or having the unblock remove its
entry (which changes the existing unblock statements, `x'.2 = x.2`). **Recommendation:
filter.**

#### 3.1.3 Receipts (decision D6)

`lty_num_receipts (SliceLty lt) = lty_num_receipts lt`: one batch per column, not per element.
The length is not static, and a phantom leaf needs no receipt of its own.

A column unblock with one real lender and any number of phantoms needs at most one batch:
- opening the enclosing borrow and changing its pinned state is done once for all elements;
- the depths are raised once, because the persistent `⧖` combine by `max`;
- `unblock_tctx_vplace_comp` already pays for all the parts it unblocks at once with one
  receipt.

The rules of §3.4 keep **at most one real lender per column**:
- focus, unfocus and absorb only make a column blocked when it was `OfTy` in `lt`;
- a borrow needs an unblocked leaf, so a blocked column cannot get a second lender while it
  is blocked;
- the general split and join of §4.3 exclude `UniqBlocked` leaves.

Two ways to use this fact:
- **(a)** State it in the `SliceLty` node: for every blocked position `s` of `lt`, at most one
  element's refinement at `s` is prophetic. It is pure and is checked by absorb. This is safe.
- **(b)** No such fact: one batch pays for the whole column, however many lenders it has. This
  needs Stage 0 to confirm that the unblock of a real leaf needs no credit of its own; if a
  real lender's inheritance needs its own later credit, (b) fails.

**Recommendation:** decide in Stage 0, and use (a) unless the audit shows that it is not
needed.

### 3.2 (B) Split at `i` only (today's mechanism)

After (1) the place is
`ConcatLty (SliceLty T) (ConcatLty (ArrayLty 1 (StructLty [UniqBlocked u64 κ; OfTy u64]))
(SliceLty T) (ConstLength 1)) (VariableLength i)`.
- This is sound and more precise than Rust: it even allows `&mut a[j].0` when the
  specification proves `j ≠ i`.
- It cannot type (2) or (3). To reach `a[k].1`, the typing derivation must choose where `k` is
  (left part, element `i` or right part), and the type context is static. That would need a
  run-time case split on `k < i`, `k = i`, `k > i` with three derivations. Rust programs have
  no such branch, so (B) does not match Rust.
- It cannot be fixed without making the siblings uniform, which is (A).
- The split state stays useful, and today's rules keep it, for proofs that want the extra
  precision (decision D10).

### 3.3 (C) A per-index exception set as the persistent state

`SliceAtLty lt px lt_x`, with element `px` of place type `lt_x` and the others `lt`, or a list
of exceptions.
- Accessing `a[k].1` while `a[i].0` is the exception needs to know whether `k = i`, or a second
  exception with `k ≠ i` proved. With several borrows the list grows and needs pairwise
  distinctness facts. That is more precise than Rust and heavier.
- As a **transient** state with one exception, it is the right tool for reaching an element of
  a uniform slice (§3.4), and it is what (A) uses.
- **Recommendation:** use (C) only as the focus form; the persistent state is (A).

### 3.4 (D) The mechanism: focus, operate, absorb (recommended for (A))

The new forms:

```coq
| SliceAtLty {𝔄} (lt: lty 𝔄) (px: plen) (lt_x: lty 𝔄) : lty (sliceₛ 𝔄)
     (* every element lt, except element px_len px: lt_x; same folded type *)
| PSliceAt {𝔅 𝔄} (lt: lty 𝔄) (px: plen) (w: ~~𝔄) (K: pctx 𝔅 𝔄) : pctx 𝔅 (sliceₛ 𝔄)
     (* pctx_plug (PSliceAt lt px w K) X = SliceAtLty lt px (pctx_plug K X) *)
```

- **Absolute element paths.** Element `j` of `SliceAtLty` is at `fcode j ++ q`, the same path
  as in `SliceLty`, and the exceptional element is at `fcode (px_len px 0) ++ q`. So
  `lty_rfn (SliceAtLty lt px lt) = lty_rfn (SliceLty lt)` for every `ζm`: focus and unfocus
  are `vhole_conv` rules with the blocking map unchanged. With `ConcatLty`, by contrast, the
  path of element `i` changes with every split and join, which would require rewriting the
  blocking map (§4.3).
- `pctx_path (PSliceAt lt px w K) q = pctx_path K (fcode (px_len px 0) ++ q)`. It needs
  `px_end px = false`, because an `EndLength` split point depends on the length and
  `pctx_path` does not see the value. Rust's `a[a.len()-1]` is a `VariableLength`. The
  from-the-end slice patterns `[.., last]` keep today's `ConcatLty` route (decision D5).
- `pctx_get` returns `get K (xs !!! k)`, with `w` as the default value as for `PElem`.
  `pctx_set` returns `<[k := set K …]> xs`. `pctx_in` holds when `px_ok px`, `k < length xs`
  and `in K` hold. `pctx_thin_ptr` is `+ k·sz`. `pctx_expr` is `e +ₗ p * #sz`, the same address as
  `PConcatR` computes today. `pctx_own` is the siblings: `[∗ list] j ≠ k`, element `j` at `lt`.

The rules, each in `Owned` form and at the whole referent of a unique borrow (`Uniq` mode,
`vhole_conv`), with `Seq Skip Skip`:
1. **Focus** (path or constant): `SliceLty lt` with `pi ◁ᵥ usize` gives
   `SliceAtLty lt (VariableLength pi) lt`. Precondition: `i < length`. The model does not
   change, and the specification gets `px_len … = Z.to_nat i`, as in VD1 (a). The rule mints
   the `lty_num_receipts lt` receipts of the copy (§3.1.3) with its `Skip`s.
2. **Unfocus**: `SliceAtLty lt px lt` gives `SliceLty lt`, returning `pi ◁ᵥ usize`.
3. **Absorb (blocking)**: `SliceAtLty lt px lt'` gives `SliceLty lt'` when `lt ⊑ᵇ lt'`
   (`lt'` is `lt` with some `OfTy ty` leaves replaced by `UniqBlocked ty κ`, structurally).
   It returns `pi`. Model: `ζm ↦ filter` (D4). The siblings become phantom.
4. **Absorb (sharing)**: the same with `OfTy ty` replaced by `ShrBlocked (OfTy ty) κ`. Premise:
   `κ` alive. The siblings' leaves are shared in parallel, and the model does not change.
5. **Element-wise conversions**: `SliceLty lt` ⇄ `SliceLty lt'` for an element `ltype_eq`
   with the same refinement. These are the struct unfold and fold
   (`StructLty L (hmap OfTy tyl)` ≡ `OfTy (struct_ty L tyl)`), nested. Also in `SliceAtLty`
   (both components).
6. **Column unblock** at `†κ`: `SliceLty lt` gives `SliceLty (lty_unblk κ lt)`, with every
   `UniqBlocked _ κ` leaf of `lt` set to `OfTy` and every `ShrBlocked _ κ` set to its contents.
   The new value is `imap (λ j y, set_at_blocked_paths y (fin_j π)) xs`, where `fin_j` is the
   prophecy of the entry at the path or, with no entry, the current value. With one real
   lender at `i`, this is `<[i := …]> xs`.

   The `ShrBlocked` part is a new `slty_cunblk` case (`scunblk_slice`) of `lty_cunblk`. The
   `UniqBlocked` part is the column form of `unblock_tctx_vplace_deep`, done for all elements in
   parallel, as `ltype_owned_bytes_unblock_gen` does for `ArrayLty`.

The running example, step by step (`T := (u64,u64)`, `S0 := StructLty L +[OfTy u64; OfTy
u64]`):

```text
p ◁ SliceLty (OfTy T)
  ─5→ SliceLty S0
  ─1(i)→ SliceAtLty S0 i S0
  ─borrow .0 at κ1 (generic, hole PSliceAt S0 i w (GPField … 0 …))→
         SliceAtLty S0 i (StructLty +[UniqBlocked u64 κ1; OfTy u64])
  ─3→ SliceLty S1                      S1 := StructLty +[UniqBlocked u64 κ1; OfTy u64]
  ─1(k)→ SliceAtLty S1 k S1 ─ read/write .1 (generic) ─2→ SliceLty S1        (2), (3)
  ─1(j)→ … borrow .1 at κ2 … ─3→ SliceLty S2   S2 := StructLty +[UniqBlocked κ1; UniqBlocked κ2]
  (6) †κ2: ─6→ SliceLty S1;  †κ1: ─6→ SliceLty S0 ─5→ SliceLty (OfTy T)
```

---

## 4. Unfold and fold, and interactions

### 4.1 Folding back

As for structs, an element folds only when all its fields are unblocked `OfTy` leaves (rule
5). Blocked columns are first unblocked (rule 6). `SliceLty (OfTy ty)` then goes back through
the existing rules (`type_vplace_slice_to_uniq_instr`, `tctx_own_slice_to_oplace`,
`type_fold_vplace_asslice_instr`).

### 4.2 Arrays, boxes, unique borrows

- `[T; n]`: `AsSliceLty n ty (SliceLty lt)`. The fold equation
  `lty_fold (SliceLty lt) = slice_ty ty` holds by computation when `lt` is the unfolded
  struct of `ty`.
- `ArrayLty n lt` ⇄ `SliceLty lt` (precondition `length = n`) generalizes
  `_subslice_to_array_` and `_array_to_subslice_`.
- `Box<[T]>`: the owned root `p ◁ₗown{n} SliceLty (OfTy ty)`.
- `&mut [T]`: the whole referent, in `Uniq` mode. The body's state pattern
  `PatStruct [lty_pat lt]` changes through `uniq_hole_conv`, as for `AsSliceLty` today. The
  elements are `Owned 0` children of the compound node, so phantom leaves never occur in
  `Uniq` mode.

### 4.3 `ConcatLty` and `EndLength`

Element access uses `SliceAtLty`. `ConcatLty` is still needed for sub-slices, for slice
patterns with `..`, and for `EndLength`.

The general split and join of `SliceLty lt` are allowed only when `lt` has no
`UniqBlocked` or `RsvBlocked` leaves. Then the refinements do not depend on `ζm` and no
rewriting of the blocking map is needed. Rust rejects whole sub-slice operations while a
column is mutably borrowed (`Subslice` against `Index` overlaps), so this restriction loses
nothing. Shared columns (`ShrBlocked`) may be split: `&a[1..]` while `&a[i].0` is alive is
accepted by Rust.

Alternatives considered (decision D5):
- (b) Rewrite the blocking map in every split and join. This is index arithmetic on paths: an
  element at `fcode j ++ fcode 1 ++ q` moves to `fcode (k+j) ++ q`. It also has to deal with
  stale entries.
- (c) Make `ConcatLty` paths offset-stable. This changes `pctx_path` and `pctx_vpath` for
  slice steps, and with `EndLength` the path depends on the length, which changes the borrow
  rule's statement.

### 4.4 Other place-type functions

| Function | `SliceLty lt` | `SliceAtLty lt px lt_x` |
|---|---|---|
| `lty_fold` | `slice_ty (lty_fold lt)` | `slice_ty (lty_fold lt)`, with `lty_fold lt_x = lty_fold lt` a simplicity condition (`lty_uok`), as `ConcatLty` |
| `lty_pat` | `PatStruct [lty_pat lt]` | `PatStruct [lty_pat lt; lty_pat lt_x]`: the node chooses `pat_nth p 0` or `pat_nth p 1` by `j = px_len px` |
| `lty_vin` | `Forall (lty_vin lt)` | the same, and `px_ok`, `k < length`, `lty_vin lt_x` at `k` |
| `lty_rfn` | `imap (λ j x, lty_rfn lt x ζm (fcode j ++ q))` | the same, with `lt_x` at `k` |
| `lty_num_receipts` | `nrc lt` (§3.1.3) | `nrc lt + nrc lt_x` (minted at focus) |
| `lty_otoks` | require `lty_no_opened lt`; the count per element is not static | `lty_otoks lt_x` (opening inside the focused element is allowed) |
| `lty_excl` | `[]`, with `lty_excl lt = []` required at backend positions, or better: `AsSliceLty n` computes `slty_excl n lt'` with the known `n` (this also fixes `ConcatLty`'s `px_len px 0` approximation) | the same |
| `lty_view`, `ltype_obownb`, `lty_bfacts`, `lty_uok`, `lty_wfg`, `lty_shrinb`, `lty_nouq`, `lty_vcleaf`, `lty_crleaf`, resolution (`lty_resolve`/`lty_rslv`: `Forall`), `lty_forget`, `lty_mfreeb`, `drop_boxes` | the `ArrayLty n lt` case without the length | the same, with two element interpretations |

- **Cells.** Nothing needs `NoCell`. The node is a big separating conjunction of the element
  interpretations, which already handle cell leaves. `slice_node` uses `leaf_owned_s`, and
  the bytes go through `lty_bfacts` element by element, as for `ArrayLty`.
- **Shared views.** Below `&shr` nothing is blocked, so `SliceLty (OfTy ty)` and today's
  `ConcatLty` views are enough. `shr_pctx_view` gets a `PSliceAt` case only for uniformity.
- **Two-phase borrows** (`RsvBlocked`) are a column form of the same kind (absorb with
  `RsvBlocked`). They are left for later.
- **Out of the first stages** (decision D8; the expanded scope that the user chose is designed
  in `slice-unfold-d8-design.md`): `OwnPtrLty` and `UniqLty` inside elements (their
  unfolds have receipts and change the value: `Box`/`&mut` elements), and enums inside elements.
  - A payload borrow in a `SumLty` at one variant is not uniform: the siblings may be at other
    variants. `SumAnyLty` is the uniform form (the variant per element), but it has no `Uniq`
    interpretation and no view yet.
  - The payload case can still be done in focus form, but it cannot be absorbed: the
    focused element must equal the uniform `lt'`, and a `SumLty` with a blocked payload
    cannot be weakened into a whole-field `UniqBlocked`, because the lender is of the payload
    only.
  - Unions inside elements: excluded together with `lty_excl`.

---

## 5. Public statements that change (question 4)

- **D1 (a)** (`SliceLty ty` becomes `SliceLty (OfTy ty)`): about 108 occurrences in
  `interface.md` are restated. The meaning does not change: `ltype_own (SliceLty (OfTy ty))`
  is today's `SliceLty ty` once the pattern `PatLeaf` becomes `PatStruct [PatLeaf]`. Statements
  that mention `lty_pat` are restated as well, for example
  `pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[SliceLty ty]))) = []` (still true).
  Nothing is strengthened. With D1 (b) nothing changes.
- **D3 (a)**: `lty_rfn` (printed, interface.md:13623) changes in its `UniqBlocked` and
  `RsvBlocked` cases. The final-value definitions behind the unblock rules
  (`oplace_blk_fin`, `vplace_blk_fin`) get a default. **The conclusions of the existing unblock
  rules become stronger for blocked paths with no entry**, a case no existing rule produces.
  This needs approval. With D3 (b), nothing changes.
- **Everything else is new**: constructors, the step, the rules of §3.4, and the generalized
  split and join for `lt` without `UniqBlocked` leaves next to today's `SliceLty ty` rules
  (which stay as instances). No premise of an existing rule changes.

---

## 6. Decisions

Recorded (user, 2026-12-24): D1–D7, D9 and D10 are accepted as recommended (D1 (a), D2 (A), D3 (a),
D4 filter, D5 (a), D6 decided in Stage 0 with (a) as the default, D7 (a), D9 later, D10 keep). D8
is accepted with an expanded scope: inside an element, also boxes (`OwnPtrLty`), unique
borrows (`UniqLty`), enums (`SumLty`, `SumAnyLty`) and unions (`UnionLty`). Its design, stages
and open decisions (E1–E12) are in `slice-unfold-d8-design.md`.

Review notes: D3 (a) is the only option that changes an existing statement (it strengthens the
unblock conclusions, vacuously: only at paths with no blocking-map entry); D1 (a) restates about
108 interface occurrences without changing their meaning; D5's focus form `SliceAtLty` is a
transient one-element focus, to be weighed against the split-based alternatives.

1. **D1: representation of uniform slices.**
   - (a) `SliceLty` takes `lty 𝔄`, and today's `SliceLty ty` becomes `SliceLty (OfTy ty)`.
     This is the user's notation and gives one constructor, at the cost of restating about
     108 occurrences.
   - (b) A new `ElemsLty lt` next to `SliceLty ty`, with an equivalence rule; the two can be
     merged later. No restatement, one redundant constructor.
   - (c) `ArrayLty (option nat) lt`.

   **Recommendation: (a)**, as a mechanical first stage. Choose (b) if a churn-free interface
   matters now.
2. **D2: what the other indices get.**
   - (A) uniform phantom blocking (§3.1);
   - (B) split only;
   - (C) a persistent exception set.

   **Recommendation: (A)**, with (C)'s single exception as the transient focus form.
   (B) remains available (D10).
3. **D3: the refinement of phantom blocked leaves.**
   - (a) a lookup with a default (`PlaceIn` when there is no entry), with the same default for
     the final value: a vacuous strengthening of the existing unblock conclusions;
   - (b) a fresh prophecy per sibling, resolved at once, with no statement change and heavier
     specifications;
   - (c) a separate phantom constructor, which does not give uniformity.

   **Recommendation: (a)** with approval, otherwise (b).
4. **D4 (with D3 (a)): stale blocking-map entries at sibling paths.**
   - filter in absorb;
   - a precondition;
   - remove the entry at unblock, which changes existing statements.

   **Recommendation: filter.**
5. **D5: how an element of a uniform slice is reached.**
   - (a) `SliceAtLty` and `PSliceAt` with absolute paths (no rewriting of the blocking map),
     for `ConstLength` and `VariableLength`; `EndLength` stays on `ConcatLty`;
   - (b) `ConcatLty` with path rewriting;
   - (c) offset-stable `ConcatLty` paths, which changes `pctx_vpath` and the borrow rule.

   **Recommendation: (a).**
6. **D6: receipts of blocked columns.**
   - (a) one batch per column, with "at most one real lender per column" in the node;
   - (b) one batch per column, without the fact (if Stage 0 shows that a batch unblock needs
     one batch).

   **Recommendation:** decide in Stage 0, defaulting to (a).
7. **D7: shared columns.**
   - (a) the siblings really shared at `κ` (a parallel share), with re-shares at `γ ⊑ κ` as
     today;
   - (b) a new frozen, readable leaf.

   **Recommendation: (a)**, which reuses `ShrBlocked`, `lty_cunblk` and the read rules.
8. **D8: scope of the element place types in the first stages.**
   - Included: `OfTy`, nested `StructLty`, `UniqBlocked`, `ShrBlocked`.
   - Excluded: boxes, `&mut`, enums, unions and opened nodes inside elements.
   - General split and join only without `UniqBlocked` or `RsvBlocked` leaves.

   **Recommendation: accept.** Revisit `SumAnyLty` elements and box elements later.

   **Decision (user):** expanded. Boxes, `&mut`, enums and unions are included inside elements
   (`slice-unfold-d8-design.md`).
9. **D9: single convenience rules** such as "borrow `a[i].f` in a uniform slice", made of
   focus, generic borrow and absorb. **Recommendation:** later, after the examples show which
   compositions recur.
10. **D10: precision beyond Rust.** Keep today's split states, and allow a long-lived
    `SliceAtLty lt i lt_x` that is not absorbed, for proofs that know `j ≠ i`.
    **Recommendation: keep.** There is no extra cost.

---

## 7. Staged plan and effort

The sizes are by analogy with §8 of `layout-meta-and-slices.md` (four constructors: about
3000–4500 lines, mostly induction cases).

| Stage | Content | Size | Time (agent) |
|---|---|---|---|
| 0 | Audit: the receipts in the unblock of a real leaf, for D6; that every `UniqBlocked` and `RsvBlocked` leaf has an entry, for D3 (a); the places that assume the pattern `PatLeaf` of `SliceLty` | — | ½ day |
| 1 | D1 (a): `SliceLty lt`, with every fixpoint and lemma case modelled on `ArrayLty` without the length; the pattern `PatStruct [p]`; mechanical restatement; behaviour unchanged. Clean build plus the interface diff | 1500–2500 | 1–1½ days |
| 2 | Element-wise conversions (rule 5, `Owned` and `Uniq`); `ArrayLty n lt ⇄ SliceLty lt`; `AsSliceLty n ty (SliceLty lt)`; split and join for `lt` without `UniqBlocked` leaves. Example: unfold the elements of a `Box<[(u64,u64)]>` and fold them back | 800–1200 | 1 day |
| 3 | `SliceAtLty` and `PSliceAt` (every fixpoint, `pctx_*`, `ltype_own_plug`, `pctx_acc`, the induction cases in `place_*.v`, `vplace.v`); focus and unfocus. Example: `a[k].1 += 1` at a run-time `k`, in `Box<[T]>` and in `&mut [T]` | 2000–3000 | 2 days |
| 4 | Phantom blocking: D3 and D4, the column unblock (rule 6, `UniqBlocked`, both modes), the receipt fact (D6), absorb (rule 3). Examples: the running example (1)–(6), including `swap`, the final value `<[i := …]>`, and nested `a[i].0.x` with `a[j].0.y` | 1500–2500 | 2 days |
| 5 | Shared columns: share-absorb (rule 4, parallel share), reads of `a[k].0` while shared, `scunblk_slice`. Examples: `&a[i].0` with `&a[j].0`, and `&a[i].0` with `&mut a[j].1` | 800–1500 | 1 day |
| 6–9 | The expanded D8 scope: boxes, enums, `&mut`, unions inside elements (stages and sizes in `slice-unfold-d8-design.md` §10) | 5200–9200 | 7–9 days |
| later | Convenience rules (D9); the deferred items of `slice-unfold-d8-design.md` §10 | — | — |

Total: about 6600–10700 lines, about 7–8 agent-days. The risks are in Stage 3 (one more pctx
step through every generic lemma; `ltype_own_plug` for a step whose siblings form a big
separating conjunction with a hole) and in Stage 4 (the column unblock in `Uniq` mode, and
D6). Following the merge-at-end rule, the stages go on one branch with one merge at the end.
