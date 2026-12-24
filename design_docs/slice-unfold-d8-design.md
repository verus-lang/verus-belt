# Unfolded slice elements, expanded scope (D8): boxes, `&mut`, enums and unions inside elements

Status: **design only, not implemented.** The decisions of §11 are decided: E1–E12 as recommended (E5 (a'), all others (a)).
This is the companion of `slice-unfold-design.md` (cited as "M§n"). It was checked against
`main` at `96577732`. Paths are relative to `src/lambda_verus/typing/`. Claims marked
*(expected)* were not checked in Rocq. The Rust results in §9 were checked with rustc (edition
2021, NLL borrow checker).

Decisions this design builds on (user, 2026-12-24, recorded in M§6):
- D1–D7, D9 and D10 are accepted as recommended. In particular, D3 (a) gives phantom leaves the
  current value as their refinement (a lookup with a default), D4 is the filter, and D5 (a)
  reaches elements through `SliceAtLty`/`PSliceAt`.
- D8 is expanded. Besides `OfTy`, nested `StructLty`, `UniqBlocked` and `ShrBlocked`, an
  element place type may contain boxes (`OwnPtrLty`), unique borrows (`UniqLty`), enums
  (`SumLty`, `SumAnyLty`) and unions (`UnionLty`). The user did not mention opened nodes; the
  recommendation for them is E1 (§2.1).

---

## 0. Summary

The main design's answer to "what do the other indices get" carries over: **every element has
the same place type `lt`**. Only the borrowed index has an entry in the blocking map; the other
indices hold **phantom** blocked leaves, which have no lender and keep their value. The new
element kinds differ in where the phantom leaves sit, and in what they cost:

| element kind | uniform form inside `lt` | the siblings `j ≠ i` after a borrow at `i` | new semantic work | compared with Rust |
|---|---|---|---|---|
| box | `OwnPtrLty n lt0` | phantom leaves inside each sibling's pointee (`Owned (m+1)`) | none beyond M§3.1 (the phantom is built from what the sibling owns) | all borrows; moving out of an element never type-checks (Rust: E0508); drop-and-replace only in the focus form |
| `&mut` | `UniqLty lt0 κ'` | phantom leaves inside each sibling's **nested borrow** | phantoms in `Uniq` mode; absorb and unblock open every sibling's borrow (`κ'` alive, token fractions, one later credit) | all reborrows and shares through elements |
| enum | `SumAnyLty EL lts` (each element at its own variant) | phantom leaves in the component of each sibling's **own** variant (nothing for siblings at other variants) | variant-dependent paths in the blocking map (E6); receipts summed over variants (E7) | all of it; Rust rejects reading a sibling's discriminant while a payload is mutably borrowed (E0503), and VerusBelt allows that read for tagged layouts |
| union | `UnionLty UL tyl lts`, with **one validity mask** for all elements | phantom leaves in the same valid field of each sibling; each sibling's counting storage exchanges its tokens for the real points-to | the column unfold carries an obligation on every element's mask (E8) | complete when the masks agree, possibly after invalidating fields; otherwise only the focus form |

`SumLty` (a known variant) is not a uniform form: the siblings' variants are unknown. It occurs
in the focused element (after a case) and is converted to `SumAnyLty` before the absorb (§5).
Opened nodes, `Moved`, `DropBlocked` and `MaybeMoved` do not occur in `lt`. The first three may
occur in the focused element `lt_x` (§2.1).

---

## 1. Stale points in the main design (checked against `96577732`)

1. **`RsvBlocked` no longer exists.** Two-phase borrows are now a reservation followed by an
   activation (`type_reserve_place_instr` and `type_activate_place_instr` in place_raw.v). The
   reservation leaves the place type unchanged and returns a raw pointer. The activation is an
   ordinary unique borrow. So every mention of `RsvBlocked` in the main design should go:
   - D3 (a) ("the same for `RsvBlocked`");
   - M§4.3 and D8 ("no `UniqBlocked` or `RsvBlocked` leaves");
   - M§4.4 ("two-phase borrows are a column form");
   - the Stage 0 audit and Stage 6.

   A two-phase borrow of `a[i].0` is a focus, a reservation, an unfocus, and later a focus, the
   activation (a unique borrow) and an absorb. No column form is needed.
2. **Place expressions.** M§3.4 says `pctx_expr` is `e +ₗ p * #sz`. Contexts now have place
   expressions (`pctx_place K r`, lpath.v; `place_expr`, place_expr.v), which evaluate to
   `(ptr, aligned)` and have alignment checks at pointer steps. `PSliceAt` therefore needs a new
   place-expression form, the counterpart of MiniRust's `Index` place (for example
   `PEIndex px sz r`). It is thin, it adds `px_len px · sz`, and it needs `pctx_pclosed`
   (`px_closed px`), as `PConcatL`/`PConcatR` do. Like a split, `SliceAtLty` needs
   `px_closed px` in `lty_wknode`, and `px_end px = false`.
3. **Liveness premises.** Since minirust-fixes-3/4, reads, moves, copies and unsizes have
   liveness premises and typed pointer checks. Focus and unfocus are `Seq Skip Skip` steps and
   need none. Accesses at a hole below `PSliceAt` carry the same premises as below
   `PConcatR`/`PElem` today.
4. **`GPOwn b`.** `POwn`/`PLocal` are now one step with a flag (the local's step has no
   alignment check). `PSliceAt` occurs below both: a `Box<[T]>` root, and a local `[T; n]`
   through `AsSliceLty`.
5. **New constructors missing from the table of M§4.4.** The table lacks `DropBlocked`,
   `SumAnyLty`, `MaybeMoved`, `UnionLty` (counting storage, `union_cnode`, `lty_excl` through
   `union_excl`) and `OpenedLty`. It also lacks the fixpoints `lty_wknode`, `lty_uknode`,
   `lty_sbl`, `lty_fatb` and `lty_blk_ok`. §2.1 and §2.5 give their slice cases.
6. **"Phantom leaves never occur in `Uniq` mode" (M§4.2).** This holds only for the original
   scope. With `&mut` elements, a sibling's phantom leaf is inside that sibling's nested borrow,
   in `Uniq κ'` mode (§4). Also, a blocked whole referent in `Uniq` mode is now a one-node
   compound body, reserved on the reborrow's variable (`uniq_blocked_uniq`; see
   whole-referent-resolve-handover.md). A phantom there has no reborrow variable (§4.2).
7. **Names and lines.** The constructors are at ltype.v:405–465 and the steps at lpath.v:891+.
   `StructLty` is the notation for `GStructLty L false`. The split rules are
   `type_vplace_slice_split_path_instr` and `type_vplace_slice_split_const_instr`
   (place_proj_cases.v:631, :707). The array rules are
   `type_vplace_slice_subslice_to_array_instr` and `type_vplace_slice_array_to_subslice_instr`
   (:849, :891), not `_subslice_to_array_`. An element of a `Box<[T]>` is also reached by
   the projections `pu_index_oslice`/`pu_cindex_oslice` (place_proj.v), which are still the
   `ConcatLty` route. `lty_no_opened` replaced `lty_nblkin`.
8. **Element-wise conversions (rule 5) do not keep the refinement.** `lty_rfn (OfTy _)` is
   `inl (PlaceIn x)` and `lty_rfn (GStructLty …)` is `inr …`, so the struct unfold is not a
   `vhole_conv` (`vplace_ghost_change_hole` needs equal `lty_rfn`). It is a hole change of the
   `tctx_oplace_change_bhole` kind (byte-tree conversion, same value). Some element-wise
   conversions in this scope also **change the value** (§4.1).
9. **Drop.** M§4.4 lists `drop_boxes` and `lty_mfreeb` as "the `ArrayLty` case without the
   length". `drop_boxes` is a static program, so it cannot loop over an unknown number of
   unfolded element boxes. `elaborated_drop`'s tree `edt` has no slice or array node (`EDead`,
   `EStatic`, `EOpenStruct`, `EOpenEnum`, `EVariant`, `EOpenBox`, `ECond`), and its leaves are
   `Sized`. See §7.3.
10. **D6 and D4 with enums.** `lty_num_receipts (SumAnyLty)` is the maximum over the variants,
    so `lty_num_receipts (SliceLty lt) = lty_num_receipts lt` undercounts when two variants of a
    `SumAnyLty` in `lt` hold blocked columns (§2.4). Payloads of all variants are at the same
    path `false :: q`, so the D4 filter can remove a real entry of another element (§2.3).
11. **Joins.** The main design does not consider joins. P3 multi-signature continuations exist
    now (`type_cont_norec_multi`, `type_cont_multi`, cont.v). §7.5 shows that uniform blocking
    makes most slice joins single-signature, with one extra ghost rule (the column freeze, E10).
12. **Unions and `lty_excl`.** M§4.4 excludes unions "together with `lty_excl`". Unions now use
    counting permissions, and `lty_excl` matters only below an enclosing union region. Inside an
    element, a union is a region of its own (§6). Note for the Stage 0 audit: `lty_excl` has no
    `SumAnyLty` case (it falls to `_ => []`). Check that a `SumAnyLty` with blocked components
    cannot sit below a union field, or give it a case. This is outside the slice design, but
    union elements with enum fields reach it.

---

## 2. Common machinery

### 2.1 Where each constructor may occur

`lty_wfg (SliceLty lt)` gets a new boolean premise, `lty_colok lt`. It says which constructors
the uniform element type may contain. The focused element `lt_x` of `SliceAtLty lt px lt_x` is
an ordinary hole and is only constrained by `lty_wfg` at `wpos_child`.

| constructor | in the uniform `lt` | in the focused `lt_x` | reason |
|---|---|---|---|
| `OfTy`, `GStructLty` (no tail), `UniqBlocked`, `ShrBlocked` | yes | yes | the scope of the main design |
| `OwnPtrLty` | yes | yes | §3 |
| `UniqLty` | yes | yes | §4 |
| `ShrLty` | yes | yes | a view; nothing below it is blocked, and reading `*a[k]` for `a: &mut [&T]` goes through `PShr` |
| `ResUniqLty`, `OfRes` | yes, produced only by a column resolution (§7.4) | yes | |
| `SumAnyLty` | yes, with at most one variant per node holding `UniqBlocked` leaves (E6) | yes | §5 |
| `SumLty` | only through the optional ghost rule "every element is at variant `v`" (E5) | yes (after a case) | the siblings' variants are unknown |
| `UnionLty` | yes; the node fixes one mask for all elements | yes | §6 |
| `Moved`, `DropBlocked` | no | yes, transiently (drop-and-replace, §3.3) | a moved column has no Rust counterpart (E0508) |
| `MaybeMoved` | no | no | a flag name is static, so a flag per element is impossible; Rust never moves out of an element |
| `OpenedLty` | no | yes (**E1**) | `lty_otoks` needs a static token list, which a column of unknown length cannot have. In the focused element the count is static, and an opened node is what allows drop-and-replace below `&mut` (§3.3) |
| nested slice places (`ArrayLty`, `ConcatLty`, `AsSliceLty`, `SliceLty`, `SliceAtLty`) | only below an `OwnPtrLty` (a `Box<[U]>` field) | yes | `[[T; n]]` inside an element is out of scope (nested focus without a pointer step is not designed) |

**Recommendation for opened nodes (E1): allowed in `lt_x`, forbidden in `lt`.** This is the
main design's `lty_otoks` row (`lty_no_open lt`; `lty_otoks (SliceAtLty lt px lt_x) =
lty_otoks lt_x`). `SumAnyLty` already forbids opened nodes in its components.

### 2.2 The phantom relation, absorb, and the column freeze

`lt ⊑ᵇ{κ} lt'` ("`lt'` is `lt` with some leaves phantom-blocked at `κ`") is defined
inductively:
- `OfTy ty ⊑ᵇ{κ} UniqBlocked ty κ`, and `lt ⊑ᵇ{κ} lt`;
- through `GStructLty` fields, `OwnPtrLty n _` (the pointee), `UniqLty _ κ'` (the referent;
  `κ ⊑ κ'` as the borrow rule requires), `SumAnyLty` components (each one independently, with
  E6), and the valid fields (`Some`) of a `UnionLty`. For a union field, the position must be
  exclusive in the node: the static form of `PctxUExcl`, that is, a count of 1 on its bytes;
- not through `SumLty` (non-uniform), `ShrLty`/`ResUniqLty` (views), or the contents of
  `ShrBlocked`.

`⊑ˢ{κ}` is the same relation with `OfTy ty ⊑ˢ{κ} ShrBlocked (OfTy ty) κ`.

**Absorb (M§3.4 rules 3 and 4).** The premise stays `lt_x = lt'` with `lt ⊑ᵇ lt'`. Every
element kind first converts the focused element to `lt'` at the hole `K ∘ PSliceAt` with
existing rules. For enums this is the join rule `type_sum_sumany_vplace_instr` (`SumLty … v`
to `SumAnyLty`); for the other kinds `lt_x` already is `lt'`. So the absorb rule needs no new
premise shape.

**Column freeze (new, E10).** `SliceLty lt ⇒ SliceLty lt'` for `lt ⊑ᵇ{κ} lt'`, with no
exceptional element. Every element becomes phantom, and the model is filtered (D4). The shared
version needs `κ` alive (D7 (a)). It is the absorb without the focus, and it is what lets
control-flow paths that blocked different columns join at one signature (§7.5).

**The semantic core: phantom introduction (PH) and column unblock (PU).** These are stated per
element and combined over the elements with `big_sepL`.
- **PH.** Assume `lt ⊑ᵇ{κ} lt'` and that `ζm` has no entry at the new positions below `q`. Then
  `ltype_obownb … lt m (lty_pat lt) (lty_rfn lt x ζm q) ⊢ |={E}=> ltype_obownb … lt' m
  (lty_pat lt') (lty_rfn lt' x ζm q)`.
  - For leaves: from what the element already owns, as `uniq_blocked_root_intro`
    (uniq_util.v:583) does today.
  - Through `OwnPtrLty`: the same at `m + 1`.
  - Through `SumAnyLty`: the variant of `x` selects the component, and the other components own
    nothing.
  - Through a union field: the exclusive exchange of that element's counting storage (§6).
  - Through `UniqLty`: the lemma is an **accessor**. Opening the sibling's borrow at `κ'` takes
    a fraction `q'.[κ']` and gives `▷` of the body; closing it at the new pinned pattern gives
    the fraction back. All the siblings' borrows are opened first, their laters are combined
    (`big_sepL_later`) and stripped with **one** later credit, and then all are closed. So the
    rule needs `κ'` alive, one credit and a split of `q'.[κ']` into `length xs` parts
    *(expected)*.
- **PU.** At `[†κ]`: `lt'` becomes `lty_unblk κ lt'`. A real leaf takes the prophecy's final
  value; a phantom keeps its value (the D3 (a) default). Below a `UniqLty _ κ'` the siblings'
  borrows are opened again, which needs `κ'` alive. This is the same premise as today's unblock
  below a borrow (`lctx_lft_alive (pctx_lft K)`). If `κ'` has ended, the place can only be
  forgotten.

### 2.3 Blocking-map paths and the filter (D4)

Paths:
- the pointee of a box is at `false :: q`;
- the referent of a unique borrow is at `false :: q`;
- the payload of **every** variant of a `SumAnyLty` is at `false :: q`;
- union field `j` is at `fcode j ++ q`;
- element `j` is at `fcode j ++ q` (absolute, D5 (a)).

So two variants of one `SumAnyLty` share paths. On one element only the live variant is looked
up (multi-variant-sum.md §2.2). Across elements, however, element `i` can be at variant `A` with
a real lender at `fcode i ++ false :: q0`, while a new column in variant `B` would make
`fcode k ++ false :: q0` a phantom position for every `k ≠ j`, `k = i` included. The D4 filter
would then delete `i`'s real entry. Three ways out (E6):
- **(a) Restriction**: in the uniform `lt`, at most one variant of each `SumAnyLty` node has
  `UniqBlocked` leaves. With it, no sibling has a real entry at a path of the new column: its
  live variant is either the blocked one, where at most one element is real (D6 (a)), or a
  variant with no `UniqBlocked` leaves. So the filter stays value-independent.
  `ShrBlocked` components in several variants are unrestricted, because they have no entries.
  This loses nothing in Rust: a second variant's payload of another index can only be borrowed
  after reading that index's discriminant, which Rust rejects (§9, `e3`).
- (b) A value-aware filter: remove only the entries of siblings whose current variant is the
  one being blocked. The transformer then depends on the variants of `xs`.
- (c) Variant-specific paths (`fcode v ++ false :: q`). This changes `lty_rfn` of `SumLty` and
  `SumAnyLty`, so existing printed statements change.

**Recommendation: (a).**

### 2.4 Receipts (D6)

- **One batch per column, where a column is a position of `lt`, variants counted
  separately.** `lty_num_receipts (SliceLty lt) = lty_ncol lt`. `lty_ncol` is
  `lty_num_receipts` with the sum instead of the maximum at `SumAnyLty` (and at
  `SliceAtLty`, `lty_ncol lt + lty_num_receipts lt_x`). With E6 (a), only one variant holds
  `UniqBlocked` leaves, but `ShrBlocked` below a borrow (`shr_num_receipts`) can sit in several
  variants, so the maximum would undercount (**E7**).
- **Below nested borrows.** A blocked leaf below `UniqLty _ κ'` counts `S e` with `e ≥ 1`
  (`lty_num_receipts (UniqLty lt) = lty_num_receipts lt (e + mm + 1) 0`). One batch still pays
  for a column: opening the siblings' borrows needs one later credit for all of them (§2.2).
  Their depths do not change, because a phantom gives back its own contents; only the real
  lender's levels are raised *(expected)*. This goes to the Stage 0 audit.
- **The D6 (a) fact** is stated per position of `lt` (variant-specific): at most one element is
  prophetic there.

### 2.5 The semantic model

**`Owned m`.** The node is
`slice_node (λ j, ltype_own_ogcp o c false true lt (Owned m) (pat_nth p 0))` at the refinement
`inr es`, with `es = imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) xs`. The depths `d g` are
shared by the elements, and `iv = true`: elements inherit the validity flag. Per index, the
interpretation quantifies over:
- **boxes**: the location, bytes and block (`oroot_fr`) of element `j`'s box. All of them are in
  the value `x_j` (its `.1` component); there are no ghost names.
- **`&mut`**: one `uniq_node m κ'` per element, each with its own borrow, its prophecy variable
  `ξ_j = uniq_bor_ξi x_j` and its meta `(d_j, g_j, idx_j)` in the value. No pure distinctness
  fact on the `ξ_j` is needed. For `&mut [&mut T]`, the outer referent's prophecy is over the
  list of nested values. The nested final values keep their ids, `(fin_j, ξ_j)`, as in
  RustHorn.
- **enums**: the variant of `x_j` selects the component (`sum_any_node`). The place type fixes
  no variant.
- **unions**: the counting storage `γ_j` of each element is existential in `union_cnode`. The
  node asserts `upat_p x_j.2 = mask lts`, so a uniform `UnionLty` implies the pure fact
  `∀ j, upat_p (xs !!! j).2 = mask lts` (lemma L9 below).

**`Uniq κ ξi`** (the whole referent of `&mut [T]`). The node is
`cpd_own κ ξi (slice_ty (lty_fold lt)) p (λ p', slice_bnode (λ j, ltype_obownb … lt 0
(pat_nth p' 0)))`, with **one** pinned pattern for all elements. The elements are `Owned 0`
children, the pointees of their boxes are `Owned 1`, and their nested borrows are in
`Uniq κ' ξ_j` mode.

Lemmas and invariants (beyond those of M§7):
- L1 `pat_nth (PatStruct [p]) 0 = p`, and the uniform pattern is preserved by every column rule.
- L2 PH and L3 PU (§2.2), by induction on `⊑ᵇ`, in `Owned` and byte form. Their `UniqLty`
  cases need the accessor form and a **new `Uniq`-mode phantom**: a whole referent at
  `PatUniqBlocked α` with refinement `PlaceIn` and no reserved variable (the reserved list is
  `[]`, as in the shared-blocked lift (L) of blocked-referent-resolve.md §9).
- L4 the filter does not change the refinement of the place before the absorb (M§3.1.2), and
  with E6 (a) it removes no real entry.
- L5 `lty_ncol lt` is at least the receipts needed by any column unblock of `lt` (E7).
- L6 the D6 (a) fact is preserved by absorb, freeze, borrow, unblock, focus and unfocus.
- L7 resolution: `lty_resolve (SliceLty lt) Φ` gives `λ xs π, Forall (λ x, Φ x π) xs`
  (`lty_resolve_array` without the length), with `Φ` evaluated at the element's own path.
- L8 the column conversions that change the value: their transformers are per index (§4.1).
- L9 `slice_union_masks`: a uniform `UnionLty` column fixes every element's mask (§6).
- L10 `lty_colok` is preserved by `pctx_plug` along `PSliceAt` (for the well-formedness of
  absorb results).

---

## 3. Boxes inside elements

### 3.1 Unfold and fold

`SliceLty (… OfTy (own_ty n ty) …) ⇄ SliceLty (… OwnPtrLty n (OfTy ty) …)` element-wise, with
**the value unchanged** (`post -[x]`). This is the column form of `ghost_unfold_vplace_own_any`
and `ghost_fold_vplace_own_any` (place_proj_cases.v:1003; two ghost steps; `syn_sized 𝔅 ∨
syn_kind 𝔅 ≠ MKThin`). The `Owned` form follows `tctx_unfold_oplace_own`, but without its
`pctx_mode K 1 = 1` (element boxes of a `Box<[…]>` are one level deeper): the column rule
works at the element's mode. Fat element boxes (`Box<[u64]>` fields) unfold the same way, and
their pointee is then a nested uniform slice (§3.4).

### 3.2 Under uniform blocking

- `&mut *a[i].0`: focus on `i`, step through `POwn`, borrow, absorb. Every sibling's pointee
  becomes a phantom `UniqBlocked u64 κ` inside its own box node, at `Owned (m+1)`. The
  siblings' boxes stay owned: their pointer cells and blocks do not move. Reading or writing
  `*a[k].0` is impossible (the pointee is blocked), and so is borrowing or folding `a[k].0`
  (the pointee is not `OfTy`). Rust rejects both (E0499 `r2`, E0502 `r7`).
- `&mut a[i].0`, a borrow of the box itself: the `.0` column is folded (`OfTy (Box u64)`) and
  becomes `UniqBlocked (Box u64) κ`. The two forms cannot coexist: a borrow needs an `OfTy`
  leaf.
- `&*a[i].0`: share-absorb; the siblings' pointees are shared in parallel (D7 (a)).
- **Moving out** of `a[i].0` or `*a[i].0`: there is no rule (Rust: E0508). A move in the
  focused element leaves `Moved` in `lt_x`, which cannot be absorbed or unfocused. This is
  intentional: only drop-and-replace needs it.

### 3.3 Drop-and-replace: `a[i].0 = Box::new(3)`

MIR drops the old box in place, then writes: `drop((*v)[i].0)`, then `(*v)[i].0 = move _t`.
The two statements stay in the focus form `SliceAtLty lt i lt_x`. Across the drop terminator,
`lt_x` holds `DropBlocked`/`Moved` at `.0`. The write brings back `lt_x = lt`, and then comes
the unfocus.
- For a `Box<[T]>` root, the in-place drop is the existing `edrop_call_type` at the hole
  `K ∘ PSliceAt`. This needs `PctxOwnedPath` and `PctxUExcl` instances for `PSliceAt`: an
  owned step, exclusive at its hole.
- Below `&mut [T]` the path is not owned. A move out of a referent needs an opened node
  (`pctx_owned` is `false` at `PUniq`), so the element's field is opened inside `lt_x` (E1),
  dropped, written and closed. This is the same as for a field of a referent today
  *(expected)*.

The focus form crosses a continuation: the drop terminator's continuation takes the
`SliceAtLty` place, and its focus path is the index local, which does not change.

### 3.4 Boxes of slices (`Box<[Box<[u64]>]>`)

The outer element is `OwnPtrLty n (SliceLty (OfTy u64))`. Accessing `a[i][k]` means:
- focus on `i`, step through `POwn`, focus on `k` (an inner `SliceAtLty`, inside `lt_x` only);
- borrow, then absorb the inner focus. The inner slice is now uniform, with a phantom inner
  column;
- absorb the outer focus. Every sibling's inner slice gets the same phantom column.

This works by composition: PH through `OwnPtrLty` then `SliceLty` *(expected)*. Rust's
`Box<[Box<[u64]>]>` (or `Vec<Vec<u64>>` through its slices) has the same "equal or disjoint"
treatment at both levels.

### 3.5 Drop and freeing

A uniform `lt` with unfolded boxes cannot be freed by `drop_boxes`, a static program: the
number of element boxes is not static. So `lty_mfreeb (SliceLty lt) = false` when `lt`
contains `OwnPtrLty`. At the end of the slice's life, its elements are folded back
(column fold, value unchanged), and the folded slice is dropped or freed as today (the box
drop of the root with the drop glue of the element type, `type_drop_oplace_fat_instr` for
unsized roots). See E9 for an `ESlice` drop node.

---

## 4. `&mut` inside elements

### 4.1 Unfold and fold

`OfTy (uniq_ty κ' ty) ⇄ UniqLty (OfTy ty) κ'` element-wise. The column forms of
`ghost_unfold_vplace_uniq` and `ghost_fold_vplace_uniq` (place_proj.v:250) need `κ'` alive.
**The fold changes the value**: today's fold sets the meta, with
`∀ d g idx, post (pctx_set K x (uniq_bor_set_meta (pctx_get K x) d g idx))`. The column fold
quantifies per index: `∀ ms, length ms = length xs → post (zip_with (λ x m, uniq_bor_set_meta
x m.1.1 m.1.2 m.2) xs ms)` (**E4**: a list, or a function `nat → meta`). The specification
never depends on the meta, so the user discharges it by `intros`.

### 4.2 Under uniform blocking

Example: `a: &mut [(&mut u64, u64)]`, then `let x = &mut *a[i].0; a[j].1 += 1; *x += 1;`.

1. Unfold the column `.0` (`UniqLty (OfTy u64) κ'`), focus on `i`, step through `PUniq κ'`,
   and reborrow the whole referent at `κ ⊑ κ'`. Element `i` is
   `(UniqLty (UniqBlocked u64 κ) κ', OfTy u64)`, with the entry
   `(fcode i ++ fcode 0 ++ false :: q, ζ)` in `ζm`. In `Uniq κ'` mode, element `i`'s nested
   borrow is a one-node compound body reserved on `[ζ]` (`uniq_blocked_uniq`).
2. Absorb. For each sibling `j`, open its borrow at `κ'` and close it at the pinned pattern
   `PatUniqBlocked κ`, with the refinement `PlaceIn` (its current value) and **no reserved
   variable**. The sibling's prophecy `ξ_j` stays unreserved with its owner. This is the new
   `Uniq`-mode phantom of L2. The cost is one later credit for all siblings, `κ'` alive and
   `length xs` fractions of the `κ'` token (§2.2).
3. `a[j].1 += 1` is focus, write and unfocus, unaffected.
4. At `†κ`, the column unblock: element `i`'s referent takes `ζ`'s final value. Each sibling's
   borrow is opened again and restored to `PatLeaf` at the same value. This needs `κ'` alive.

Shares through elements (`&*a[i].0` and `&*a[j].0`, `m2`) use the share-absorb. Each sibling's
referent becomes a shared-blocked whole referent (the (L) lift of
blocked-referent-resolve.md), made by opening its borrow, as the existing nested share does,
in parallel. Writing through `*a[k].0` while `a[i].1` is borrowed (`m3`) is a focus with a
write below `PUniq`, unaffected by the `.1` column.

**What `a[j].0` means for the siblings.** The `&mut` value itself (its location, `ξ_j` and
meta) is unchanged and owned. Only its referent is phantom-blocked. So moving the `&mut` out of
`a[j].0`, or reading it, is impossible: the element does not fold, because its referent is not
`OfTy`. Rust agrees (E0502 `r4`, E0499 `r8`).

### 4.3 Alternatives (E3)

- **(a)** Phantoms inside the siblings' borrows, as above. This matches Rust.
- **(b)** Focus only: a reborrow through an element keeps a long-lived `SliceAtLty lt i lt_x`
  (D10). Then `a[j].1` for an unknown `j` needs a case split on `j = i`, so `m1` and `m3` are not
  typable as Rust types them. It needs no new `Uniq`-mode phantom.
- **(c)** A coarse column: see element `i`'s
  `UniqLty (UniqBlocked u64 κ) κ'` as a blocked leaf `UniqBlocked (&mut u64) κ` of the whole
  element field. The siblings' phantoms would then be at `Owned` positions (no borrow opening).
  But the lender's prophecy `ζ` is of the referent (`u64`), while the leaf's refinement would
  have to be the final value of the pair `(fin, ξ_i)`: a derived prophecy, plus a new unblock.
  Not recommended.

**Recommendation: (a).** It is the highest-risk part of the expanded scope (§10).

### 4.4 Resolution and the view of a resolved `&mut`

- A **column give-up** resolves every element's nested borrow at once:
  `SliceLty (UniqLty lt0 κ') ⇒ SliceLty (ResUniqLty lt0 κ')`. Its criterion is
  `∀ j, (π ξ_j) = fin_j`, where `fin_j` is the current value, or the reborrow's final value at a
  real lender, by the whole-referent resolve (blocked-referent-resolve.md). This is L7 with the
  `UniqLty` criterion of `type_giveup_vplace_uniq_instr`. A give-up of one element only is not
  uniform: it stays in the focus form, or the whole column is given up.
- Reads `*a[k]` through the resolved view are focus, read through `PResUniq` and unfocus.
  `ResUniqLty` is an `Owned`-only node. Inside the `Uniq`-mode compound body of an outer
  `&mut [&mut T]`, the elements are `Owned 0` children, so this is well-formed.
- Dropping a `Box<[&mut u64]>`: the column resolve, then the resolve-drop of the root
  (`type_drop_oplace_instr` with `lty_resolve` of the slice, L7). Nothing is folded back.
- **The view of an outer resolved borrow** whose referent is `SliceLty lt`: `lty_view` of the
  slice is the `ArrayLty` case without the length. Its element cases exist for boxes and nested
  borrows (`share_view_uniq_*`). There is **no view of `SumAnyLty`** (`lty_wfg`:
  `wp_view s = false`, multi-variant-sum.md §3.9). So an outer `&mut [Option<T>]` with an
  unfolded enum column can be given up, but not kept as a readable view, unless the column is
  folded first (**E11**).

---

## 5. Enums inside elements

### 5.1 The uniform form is `SumAnyLty`

`SumLty EL tyl v lt0` as `lt` would say "every element is at variant `v`", which no Rust
program establishes. `SumAnyLty EL lts` says "each element at its own variant `v_j`, with
payload place type `lts +!! v_j`". The phantom relation works component by component (§2.2):
- a sibling at the variant of the new column gets a phantom payload leaf;
- a sibling at another variant owns nothing of that component and is unchanged.

So the uniform form makes sense, with no per-index variant in the type.

### 5.2 The running example: `match v[i].0 { Some(ref mut x) => …, None => … }` while `v[j].1` is borrowed

Let `v: &mut [(Option<u64>, u64)]`, `O := OfTy (Option u64)` and
`S0 := StructLty +[O; OfTy u64]`.

1. Column lift (element-wise): `O ⇒ SumAnyLty EL +[OfTy (); OfTy u64]`. This is the column
   form of `tctx_oplace_ofty_sumany` (place_sum_any.v:358), with the value unchanged. Below
   `&mut` it uses the `Uniq`-body version of place_sum_any_deep.v. The lift comes before the
   absorb, so that the siblings' `lt` is already a `SumAnyLty` (`⊑ᵇ` does not include it).
2. Focus on `i`, then a case on the focused enum: `type_case_vplace_sumany_deep` (or
   `type_case_vplace_deep` on an `OfTy` enum) at the hole `K ∘ PSliceAt ∘ GPField 0`. This is a
   runtime `GetDiscr` through the place expression of §1.2; the condition is `sumany_discr`.
   Branch `Some` has `SumLty EL _ 1 (OfTy u64)` in `lt_x`.
3. Borrow the payload through `PSum`: `SumLty EL _ 1 (UniqBlocked u64 κ)`.
4. Convert the focused element: `type_sum_sumany_vplace_instr` gives
   `SumAnyLty EL +[OfTy (); UniqBlocked u64 κ]`. Then absorb. The siblings at `Some` get a
   phantom payload; the siblings at `None` are unchanged. The model is filtered (with E6 (a),
   value-independently).
5. `&mut v[j].1`: focus, borrow and absorb, unrelated to `.0`.
6. Branch `None`: fold the focused element back (`SumLty 0 (OfTy ())` to `O`), then unfocus.
   The join of the two branches is in §7.5.
7. At `†κ`, the column unblock goes through `SumAnyLty`. It is the per-element form of
   `unblock_tctx_oplace_sumany`: at each element the live variant's component is unblocked.

### 5.3 Other operations

- **Reading a sibling's discriminant** while the `Some` column is blocked: a focus on `k` and a
  case. This is allowed for tagged layouts (`discr_rest`), which is more than Rust allows (`e2`
  is rejected with E0503). It is sound, because the tag bytes are in `enum_rest`, owned by the
  node. For niche layouts (`Option<Box<T>>`, `Option<&T>`), a blocked or shared-blocked payload
  is not `OfTy`, so `sumany_discr` fails. This is the existing `SumAnyLty` gap, now also for
  shared payloads.
- After a case on a sibling at another variant `w`, borrowing `w`'s payload mutably would put
  `UniqBlocked` leaves into a second variant. E6 (a) refuses that absorb, and the element stays
  in the focus form. Rust rejects the program anyway (`e3`).
- **Writing a whole sibling enum** (`v[k].0 = None`) needs the element's `.0` folded, which a
  blocked component prevents. Rust: E0506 (`r5`).
- **Shared payloads** (`Some(ref x)`): `SumAnyLty` with a `ShrBlocked` component, using the
  share-absorb and a parallel share of the siblings at `Some`. Shared payloads in several
  variants are allowed (E6 (a) counts only `UniqBlocked`).
- **`SumLty` as `lt` (E5, optional).** A ghost rule
  `SliceLty (SumAnyLty EL lts) ⇒ SliceLty (SumLty EL (F lts) v (lts +!! v))`, under the
  specification fact `∀ j, the variant of xs !!! j is v`, as `tctx_oplace_sumany_sum` per
  element. It is only for specifications that know all variants. Not needed for Rust parity.
- **Resolution**: `Forall` of `lty_resolve_sumany`'s conditional criterion (L7).
- **Folding back**: when every component is `OfTy`, element-wise (M-incl per variant, value
  unchanged).

### 5.4 Alternatives

Focus-only enums (no absorb) keep the borrowed payload in a long-lived `SliceAtLty`. They lose
`v[j].1` for an unknown `j` (`e1`, `h`). Not recommended (E5).

---

## 6. Unions inside elements

### 6.1 What a uniform `UnionLty` means

A union's value records which fields are valid (`upat_p x.2`), and an unfolded union node
asserts that this mask equals its place type's mask (`union_cnode`). Unfolding today
(`type_unfold_vplace_union_instr`, place_union.v:877) is `Seq Skip Skip` with the obligation
`upat_p (pctx_get K x).2 = vm` on the specification. A uniform column needs every element at
the same mask:
- **Exact-mask column unfold**: obligation `∀ j < length xs, upat_p (xs !!! j).2 = vm`.
- **Field-focused column unfold**: obligation `∀ j, field f is valid in xs !!! j`. The result has
  the mask `{f}`, with every other field invalidated per element. That changes the value:
  `imap (λ _ x, union_keep_only f x) xs`, by the existing invalidation (`upat_p_pset_none`).
  This is what a column borrow `&mut a[i].u.f` needs, because a unique access needs a count of
  1 on its bytes (`PctxUExcl`).

Each element has its own counting storage `γ_j` (existential in `union_cnode`). PH through a
union field (§2.2) is the exclusive exchange of the sibling's own storage. Its counter and its
token for each byte of the field give the real points-to, which the phantom `UniqBlocked` leaf
holds and gives back at the unblock. This is per element and ghost, and the static exclusivity
condition holds for every sibling because the mask is uniform. Shared fields (`&a[i].u.f`)
need no exchange: the share-absorb shares each sibling's field at its token backend.

Example (`u1`, accepted by Rust): `union U { x: u32, y: f32 }`, `a: &mut [(U, u32)]`,
`unsafe { let p = &mut a[i].0.x; a[j].1 += 1; *p += 1; }`.
1. Field-focused column unfold of `.0` at `x`, with the obligation "`x` valid in every
   element".
2. Focus, borrow `x` (count 1 after the invalidation of `y`), absorb.
3. `a[j].1` as usual.

Rust rejects `&a[j].0.y` while `a[i].0.x` is mutably borrowed (E0502, `r6`). VerusBelt rejects
it too, since `y` is invalid in the column.

### 6.2 Transient field accesses

`a[i].x = 5` (a safe write of a `Copy` field, `u3`) changes only element `i`'s mask. It is done
in the focus form: unfold element `i` at its mask (the obligation is on `xs !!! i` only), write
(the field is validated), fold back, unfocus. No column unfold is needed. A raw pointer to a
field (`a[i].0.as_mut_ptr()` for `MaybeUninit`) is a borrow of the folded field followed by a
cast, so no union unfold is involved.

### 6.3 Elements with different masks (E8)

Partially initialized `[MaybeUninit<T>]` buffers have different masks per element. A column
borrow there would need a mask-agnostic union place type `UnionAnyLty`, the analogue of
`SumAnyLty`: field `f` has place type `lts f` in the elements where it is valid, and the
counts are computed from the refinement's mask instead of the place type. That is a new
constructor in every fixpoint, with a counting node whose slots depend on the refinement. Until
then, such programs use the focus form (D10).

### 6.4 `lty_excl`

A union inside an element is a region of its own. Its exclusive bytes are computed inside the
element (`union_excl` over `ults_excl`), which is static. `lty_excl` of the slice matters only
when the slice is itself below a union field, which is possible only for an array
(`AsSliceLty n ty (SliceLty lt)`). That is the main design's `slty_excl n` (M§4.4), with `n`
known.

---

## 7. Cross-cutting operations

### 7.1 Focus and unfocus

These are unchanged (M§3.4 rules 1 and 2). For `SliceAtLty`:
- `lty_otoks` is `lty_otoks lt_x` (E1);
- `lty_num_receipts` is `lty_ncol lt + lty_num_receipts lt_x` (E7);
- `lty_colok` is required of `lt` only;
- the hole `K ∘ PSliceAt` needs the instances `PctxOwnedPath` (an owned step), `PctxUExcl`,
  `PctxNoShr` and `PctxVRoot`, and `pctx_pclosed` (§1.2).

### 7.2 Splitting and joining (`ConcatLty`)

D5's restriction ("no `UniqBlocked` leaves") applies at every depth of `lt`: below
`OwnPtrLty`, `UniqLty`, `SumAnyLty` components and union fields. Without such leaves,
`lty_rfn lt` does not read `ζm`: the per-element prophecy ids of `UniqLty` and the variants are
in the values. So the general split and join hold for these element kinds unchanged. Sub-slices
of `&mut [&mut T]` or `[Option<T>]` are covered.

### 7.3 Drop (`elaborated_drop`)

rustc drops a slice with a drop loop (`open_drop_for_array`), and the remaining elements in
cleanup mode if one element's drop unwinds. VerusBelt's `edt` has no such node. At the time of a
drop:
- every lifetime that blocks the slice has ended, so its columns are unblocked;
- `lt` contains no `Moved`, `DropBlocked` or `MaybeMoved` (§2.1);
- so `lt` folds back element-wise (boxes, enums, unions, nested `&mut` with E4's
  transformer), or a resolved column is resolved by the resolve-drop.

**E9: fold first (recommended)**, and then the existing drop of the folded slice. The
alternative is an `ESlice t` node: a loop program over the length, the ladder (the remaining
elements in cleanup mode), an unsized root (today every `edt` leaf is `Sized`), and the loop
typed with `type_cont_multi`. It would be needed only for elements that cannot be folded, which
§2.1 excludes. Drop flags of elements do not exist (`MaybeMoved` is excluded). A drop flag of
the whole slice is a `MaybeMoved` leaf of the whole folded place, which is unaffected.

### 7.4 Resolution and forgetting

- `lty_resolve (SliceLty lt)` is `Forall` (L7).
- `lty_forget (SliceLty lt)` is `lty_forget lt`.
- Blocked and phantom leaves are forgotten, as today.
- With `UniqLty` elements, the criterion is per index, on each element's own `ξ_j` (§4.4).

### 7.5 Joins (P3) and the column freeze

- **The same column, different lenders.** `let r = if c { &mut v[i].0 } else { &mut v[j].0 };`
  (`j1`, accepted by Rust): both paths have the place type `SliceLty S1`, and the lenders
  differ only in the model (the entry at `path_i` or `path_j`). So it is **one signature**,
  with no P3.
- **Different columns.** `let r = match v[i].0 { Some(ref mut x) => x, None => &mut v[j].1 };`
  (`j3`, accepted): one path has the `Some` column of `.0` blocked, the other has `.1` blocked.
  - With the column freeze (E10), each path phantom-blocks the other column at the same `κ`:
    one signature, and after the join both columns are blocked. This is exactly Rust: `j2` is
    rejected with E0503, because after the join `v[i].0` counts as borrowed.
  - Without the freeze: two P3 signatures, typed twice downstream.
- **Focus forms across joins.** The paths must focus on the same index local. Otherwise they
  unfocus before the jump.
- **Loops.** A loop body that focuses, borrows briefly and unfocuses keeps the invariant
  `SliceLty lt`. Keeping a borrow of `a[i].0` across iterations while borrowing another index's
  `.0` is rejected by Rust (two loans of one column), and the D6 (a) fact rejects it too.
- **Drop flags.** None per element (§7.3).

---

## 8. What is infeasible or unsound, and the alternatives

| item | why | alternative |
|---|---|---|
| a uniform `SumLty` column after a payload borrow | the siblings' variants are unknown; asserting `SumLty v` for them is false at other variants | `SumAnyLty` (§5); a `SumLty` column only under `∀ j` facts (E5) |
| moving out of an element (`Moved` in `lt`), uniform `MaybeMoved` | a phantom "moved" sibling would lose or leak its value; flags are static | the focus form, or `ConcatLty`/`ArrayLty` for constant indices of arrays (destructuring patterns) |
| opened nodes in `lt` | `lty_otoks` is static, but a column of unknown length needs `length xs` token sets | opened nodes in `lt_x` only (E1) |
| `drop_boxes` for unfolded element boxes | a static program cannot loop | fold first (§3.5, E9) |
| the D4 filter with two blocked variants | it removes a real entry of an element at the other variant (§2.3) | E6 (a) restriction (Rust-complete), or (b)/(c) |
| `lty_num_receipts` maximum at `SumAnyLty` in a column | undercounts the columns of different variants | `lty_ncol` (E7) |
| phantoms inside nested borrows whose lifetime `κ'` has ended | the sibling's borrow cannot be opened | forget the place; Rust cannot use the element then either |
| a uniform union column with different masks | the node fixes the mask | field-focused unfold with invalidation, `UnionAnyLty` (E8), or the focus form |
| a readable view of an outer resolved `&mut [Option<T>]` with an unfolded enum column | there is no view of `SumAnyLty` | fold the column first; give up without a view; or implement `view_sum_any` (E11) |
| a discriminant read of a niche enum whose payload is blocked or shared | `sumany_discr` needs `OfTy` at niche reads | an existing `SumAnyLty` gap; not slice-specific |

None of the recommended rules needs an unsound step. The phantom constructions only add
restrictions and give back what the element owns. The risks are in provability: the `Uniq`-mode
phantom and the accessor form of PH through `UniqLty` (one credit for all siblings).

---

## 9. Rust examples and borrow-checker results

All results were checked with rustc (edition 2021). "VB" says how the design types the program.

| # | program (fragment) | Rust | VB |
|---|---|---|---|
| b1 | `v: &mut Box<[(Box<u64>, u64)]>`: `let b = &mut *v[i].0; *b += 1; let y = &mut v[j].1; *y += *b;` | accepted | yes: a phantom pointee column inside the siblings' boxes (§3.2) |
| b1b | the same `v`: `let b = &mut v[i].0; **b += 1; v[j].1 += 1; **b += 1;` | accepted | yes: a `UniqBlocked (Box u64)` column. The literal `let b = &mut v[i].0; *b += 1;` is a type error (E0368: `+=` on `Box<u64>`) |
| b3 | `v: &mut [(Box<u64>, u64)]`: `v[i].0 = Box::new(3);` | accepted | yes, in the focus form: drop-and-replace, with an opened node below `&mut` (§3.3) |
| b4 | `v: &mut [(Box<u64>, Box<u64>)]`: `let x = &mut *v[i].0; let y = &mut *v[j].1;` | accepted | yes: two pointee columns |
| r1 | `v[i].0` moved out | E0508 | no rule |
| r2 | `&mut *v[i].0` and `&mut *v[j].0` | E0499 | no: the pointee is blocked |
| r7 | `&mut *v[i].0` and `&v[j].0` | E0502 | no: the box does not fold |
| m1 | `a: &mut [(&mut u64, u64)]`: `let x = &mut *a[i].0; a[j].1 += 1; *x += 1;` | accepted | yes, with E3 (a) (§4.2) |
| m2 | `let x = &*a[i].0; let y = &*a[j].0;` | accepted | yes: a share-absorb through `UniqLty`, re-shared at `γ ⊑ κ` |
| m3 | `let y = &mut a[i].1; *a[k].0 += 1; *y += 1;` | accepted | yes: focus, write below `PUniq` |
| k | `let r = &mut *a[i].0; *r += 1; let s = &mut a[i].0; **s += 1;` | accepted | yes: the reborrow ends, the column is unblocked, then the whole field is borrowed |
| r3 | `&mut *a[i].0` and `&mut *a[j].0` | E0499 | no |
| r4 | `&mut *a[i].0` and `&a[j].0` | E0502 | no |
| r8 | `a: &mut [&mut u64]`: `let x = &mut *a[i]; mem::replace(&mut a[j], x)` | E0499 | no |
| e1 | `v: &mut [(Option<u64>, u64)]`: `if let Some(ref mut x) = v[i].0 { let y = &mut v[j].1; *x += *y; }` | accepted | yes: `SumAnyLty` (§5.2) |
| h | `match v[i].0 { Some(ref mut x) => { let y = &mut v[j].1; *x += *y; } None => { v[j].1 = 0; } }` | accepted | yes |
| j3 | `let r = match v[i].0 { Some(ref mut x) => x, None => &mut v[j].1 }; *r += 1;` | accepted | yes: one signature with the column freeze (E10), or two with P3 |
| j1 | `let r = if c { &mut v[i].0 } else { &mut v[j].0 }; v[i].1 += 1; *r += 1;` (`v: &mut [(u64,u64)]`) | accepted | yes: one signature, no freeze needed |
| j2 | `let r = if c { &mut v[i].0 } else { &mut v[j].1 }; let s = v[i].0; *r += 1;` | E0503 | no: after the freeze both columns are blocked |
| e2 | `v: &mut [Option<u64>]`: `if let Some(ref mut x) = v[i] { matches!(v[j], Some(_)); … }` | E0503 | yes for tagged layouts (more than Rust, sound, §5.3); no for niche layouts |
| e3 | `match a[i] { A(ref mut x) => x, … }` then `match a[j] { B(ref mut y) => y, … }` | E0503 | the second absorb is refused (E6 (a)); possible only in the focus form |
| g | `v: &mut [Option<(u64,u64)>]`: `Some(ref mut x)` on `v[i]`, then `&mut v[j]` | E0499 | no: the element does not fold |
| r5 | `Some(ref mut x)` on `v[i].0`, then `v[j].0 = None` | E0506 | no |
| u1 | `a: &mut [(U, u32)]`, `union U { x: u32, y: f32 }`: `let p = &mut a[i].0.x; a[j].1 += 1; *p += 1;` (unsafe) | accepted | yes, with the obligation "`x` valid in every element" (§6.1) |
| u3 | `a: &mut [U]`: `a[i].x = 5;` | accepted | yes: focus and the union write at the hole (§6.2) *(expected)* |
| r6 | `&mut a[i].0.x` and `&a[j].0.y` | E0502 | no: `y` is invalid in the column |

---

## 10. Effect on the staged plan (M§7)

M§7's Stages 0–5 are kept, with these changes:
- **Stage 0** also audits:
  - the receipts of a column below a nested borrow, and one credit for all the siblings'
    borrows (§2.4);
  - whether `uniq_blocked_uniq` admits an unreserved phantom (L2);
  - the `PctxOwnedPath`/`PctxUExcl` instances of `PSliceAt`;
  - `lty_excl` at `SumAnyLty` below unions (§1.12).

  It also drops the `RsvBlocked` items.
- **Stage 1** introduces `lty_colok` and `lty_ncol` (the latter equal to `lty_num_receipts` on
  the original scope).
- **Stage 3** adds the place-expression form for `PSliceAt` (§1.2).
- **Stage 4** adds the column freeze (E10), about 200–400 lines.

New stages, in the recommended order (E12):

| Stage | Content | Size (lines) | Time (agent) |
|---|---|---|---|
| 6 | **Boxes.** The column unfold and fold of `OwnPtrLty` (Owned and below `&mut`); PH and PU through boxes; `lty_mfreeb`; drop-and-replace in the focus form for `Box<[T]>` roots; boxes of slices. Examples b1, b1b, b3, b4, r1, r2, r7 (negative cases as comments) | 800–1500 | 1–1½ days |
| 7 | **Enums.** The column lift `OfTy` enum to `SumAnyLty`; case and join at the `PSliceAt` hole; PH and PU through `SumAnyLty`; E6 (a) in `lty_colok`; `lty_ncol` with sums (E7); resolution and fold; shared payloads. Examples e1, h, j3, e3 (focus only) | 1200–2000 | 1½–2 days |
| 8 | **`&mut`.** The column unfold and fold of `UniqLty` (meta transformer, E4); the `Uniq`-mode phantom (L2); PH and PU in accessor form (opening every sibling's borrow); share-absorb through `UniqLty`; the column give-up to `ResUniqLty`; reads through resolved views; the resolve-drop of `Box<[&mut u64]>`; drop-and-replace below `&mut` through an opened node. Examples m1, m2, m3, k | 2000–3500 | 2½–3½ days |
| 9 | **Unions.** The exact-mask and field-focused column unfolds (with invalidation); PH and PU through union fields (per-element exclusive exchange); shared fields; transient writes in the focus form; `slty_excl n`. Examples u1, u3, r6 | 1000–1800 | 1½–2 days |
| later | `ESlice` drop node (E9), `UnionAnyLty` (E8), `view_sum_any` (E11), a value-aware filter (E6 (b)), convenience rules (D9) | — | — |

Totals:
- the expanded scope: about 5200–9200 more lines and 7–9 more agent-days;
- with M§7: about 11800–19900 lines and 14–17 agent-days.

The order goes from the least to the most new semantics:
1. boxes: `Owned` phantoms only;
2. enums: existing `SumAnyLty` rules, including below `&mut`;
3. `&mut`: the new `Uniq`-mode phantom and the opening of every sibling's borrow, the highest
   risk;
4. unions: the counting exchange.

---

## 11. Decisions

Decided: E1–E12 as recommended below (E5 (a'), all others (a)).

1. **E1: opened nodes inside elements.**
   - (a) Allowed in the focused element `lt_x`, forbidden in the uniform `lt` (`lty_no_open`).
   - (b) Forbidden everywhere. Drop-and-replace below `&mut` (b3) is then untypable.
   - (c) Allowed in `lt`, with token lists per element. Infeasible with a static `lty_otoks`.

   **Recommendation: (a).**
2. **E2: `Moved`/`DropBlocked`/`MaybeMoved` inside elements.**
   - (a) `Moved` and `DropBlocked` only in `lt_x`, transiently; `MaybeMoved` nowhere.
   - (b) Also a uniform `Moved` column (a forget-like weakening), which has no Rust use.

   **Recommendation: (a).**
3. **E3: reborrows and shares through `&mut` elements.**
   - (a) Phantoms inside the siblings' nested borrows. A new `Uniq`-mode phantom; every
     sibling's borrow is opened at absorb and at unblock (`κ'` alive, one credit).
   - (b) The focus form only: m1 and m3 are not typable as in Rust.
   - (c) A coarse whole-field column with a derived prophecy.

   **Recommendation: (a).**
4. **E4: the form of the per-index transformer of the `UniqLty` column fold.**
   - (a) `∀ ms, length ms = length xs → post (zip_with … xs ms)`.
   - (b) `∀ f: nat → meta, post (imap (λ j x, uniq_bor_set_meta x (f j)…) xs)`.

   **Recommendation: (a)**, which matches the list-based slice transformers.
5. **E5: enums inside elements.**
   - (a) `SumAnyLty` as the uniform form, `SumLty` only in `lt_x`, plus the optional ghost rule
     for a `SumLty` column under `∀ j` facts.
   - (a') The same without that ghost rule.
   - (b) The focus form only (e1 and h are not typable as in Rust).

   **Recommendation: (a')**, adding the ghost rule only if an example needs it.
6. **E6: shared blocking-map paths between variants.**
   - (a) At most one variant per `SumAnyLty` node in `lt` holds `UniqBlocked` leaves. This is
     Rust-complete (e3 is rejected by Rust).
   - (b) A value-aware filter.
   - (c) Variant-specific payload paths, which changes `lty_rfn` and printed statements.

   **Recommendation: (a).**
7. **E7: receipts of a column with a `SumAnyLty`.**
   - (a) `lty_num_receipts (SliceLty lt) = lty_ncol lt`, with the sum over variants. This is a
     new printed fixpoint.
   - (b) Keep the maximum and also restrict `ShrBlocked` to one variant below borrows.

   **Recommendation: (a).**
8. **E8: union elements.**
   - (a) Uniform masks: the exact-mask and field-focused column unfolds, with obligations on
     every element's mask, and the focus form otherwise.
   - (b) (a) plus a new `UnionAnyLty` with value-dependent masks.
   - (c) The focus form only.

   **Recommendation: (a)**; `UnionAnyLty` later if an example with mixed masks (partially
   initialized `[MaybeUninit<T>]`) is wanted.
9. **E9: elaborated drop of slices.**
   - (a) Fold first and use the existing drop of the folded slice; no new drop node.
   - (b) An `ESlice` drop-loop node with the ladder and unsized roots.

   **Recommendation: (a).**
10. **E10: the column freeze** (phantom-blocking a whole column without a lender).
    - (a) Include it in Stage 4: one-signature joins, as in Rust (j3).
    - (b) Rely on P3 multi-signature continuations only.

    **Recommendation: (a).**
11. **E11: views of `SumAnyLty`**, for a readable view of an outer resolved `&mut` whose
    referent has an enum column.
    - (a) Defer: fold the column first, or give up without a view.
    - (b) Implement `view_sum_any` (multi-variant-sum.md §3.9) as part of Stage 7.

    **Recommendation: (a).**
12. **E12: order and merging of the stages.**
    - (a) Stages 0–9 on one branch, in the order boxes, enums, `&mut`, unions, with one merge at
      the end.
    - (b) Merge after Stage 5 (the original D8 scope), then the expanded stages on a second
      branch with one merge.
    - (c) Another order (for example `&mut` first, to retire the main risk early).

    **Recommendation: (a)**, which follows the merge-at-end rule. Choose (b) if the original
    scope should be usable earlier, since Stages 6–9 double the size.
