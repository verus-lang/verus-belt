# `Box<[T]>` and `Box<S>` inside places (design, 2026-11-15)

Status: design (branch `boxslice-design`, from `memory-model` at `531e41c`). **G-b (stages
C1–C4) implemented** on branch `box-conv` (2026-11-15; "Outcome: G-b"), **G-a (stages F1–F6)
implemented** on branch `box-free` (2026-11-16; "Outcome: G-a" at the end). The projections (P,
N6 (b)) and the rest of D are not started. Every claim below was checked
against the code at `531e41c`; `file:line` is relative to `src/lambda_verus/typing/` unless a
directory is given.

Request: "`Box<[T]>` inside a field or element is still a value, not a place (U8)". A
`Box<[T]>`, or a `Box<S>` where `S` has a slice tail, stored in a struct field, an enum payload,
an array or slice element, or below `&uniq`/`Box`, should unfold into a place: a fat `OwnPtrLty`
node, with the fat pointer metadata in memory. It should have the features of a root `Box<[T]>`
place: reads, writes, shared and mutable borrows (whole and element), moves out of elements,
splitting and indexing, freeing (`delete`), and `Uniq`-mode conversions. The request includes
the two item-4 leftovers: (a) freeing a nested `Box<[T]>`, and (b) `Uniq`-mode conversions of
nested boxes.

## 0. Short answer

**U8 has already been reversed.** Item 4 of 2026-11-11 (branch `fat-box-nodes`; see
`rule-simplification.md`, "Outcome: fat box nodes", which says "decision U8 reversed by the user")
made every owned pointer node in a place fat. Items 7 and 12 (`fold-root-rules`) then gave the
whole-pointee and tail borrows of nested boxes. Today, a nested `Box<[T]>` or `Box<S>` in an
**owned** path (a field, element or payload of an owned place, or the pointee of another box)
is a place, and it supports read, write, shared and mutable borrow (of an element, of the whole
pointee, of a struct tail), splitting, and moves. Several design docs are out of date on this
point (§1.4).

Three gaps remain. This document designs them:

| # | Gap | Where it fails today |
|---|---|---|
| **G-a** | Freeing a nested box of an unsized pointee (item-4 leftover (a)). Also freeing a nested box whose pointee is a slice *place* (split, or with moved-out elements), and an unsized root place | `lty_freeb`, `own_freeb`, `lty_omem_gen`, `drop_boxes` are thin and static-size (place_resolve.v:217–316, 625–910) |
| **G-b** | Conversions of a nested box below a unique borrow (item-4 leftover (b)): the box is unfolded, and its pointee is converted into a slice place or into the fields of a struct | the rules either need `PctxOwnedPath` (owned paths only) or need the hole to be the whole referent of the borrow; the box unfold rules below borrows take `Sized` |
| **G-c** | Small items: the projection automation (`proj_unf`) stops at an unsized box pointee; there is no example of a move out of an element of a nested box; some comments are stale | place_proj.v:1217 (`pu_own` takes `Sized ℭ`); lty_wf.v:13–16, lpath.v:2700 |

Recommendations (§5): G-b with **node-level conversions** (N1 (a)), stated as one generic rule
(N2 (a)). G-a with **metadata-aware memory and a metadata-aware drop program** (N3 (a)), with
the size from MiniRust's `ComputeSize` (N4 (a)). The unsized root gets a **new drop rule**, and
the existing one is kept (N5 (a)). Projections come last, as an optional stage (N6 (b)).
Estimate: 2300–3900 lines changed in total (§7).

---

## 1. What exists today

### 1.1 The fat box node

- `own_node m n child` (ltype.v:994): the cell is `ptr_vcell l l' (prfn_pmeta r')`, a pointer
  cell at the metadata of the pointee's refinement, so it is a wide pointer for a slice. The
  node also holds `⌜oroot_ok l' (prfn_wit r')⌝` (ltype.v:942: the valid range at the value's
  size, and for an unsized pointee `pm_valid`, the alignment and `syn_vsized`), `⌜d ≠ 0⌝`,
  `▷^m oroot_fr n (prfn_wit r') l'` (the block of size `syn_vbsize` for an unsized pointee,
  ltype.v:946), and the child. These are the facts of the root owned pointer (§12.1 of
  layout-meta-and-slices.md), now on every box.
- The interpretation (ltype.v:1719–1725) passes the fat-position flag `true` to the pointee in
  both modes: `own_node m n (ltype_own_gcp c true lt' (Owned (m + 1)) …)` in `Owned m` mode, and
  `cpd_own κ ξi (own_ty n (lty_fold lt')) p (λ p', own_bnode 0 n (ltype_own_gcp false true lt' (Owned 1) …))`
  in `Uniq` mode.
- Byte mode: `ltype_bown … (OwnPtrLty n lt')` is `own_bnode m n (ltype_own_gcp c true lt' …)`
  (ltype.v:1840). `own_bnode` (ltype.v:1133) is `own_node` whose cell is `ptr_bcell l l' pm bπ`
  (ltype.v:1120: the bytes of the wide pointer, `bπ π = inr <$> bs`). Its facts are the same
  `oroot_ok`/`oroot_fr`. The equivalence is `own_node_bown` (ltype.v:2088, by `ptr_vcell_bown`,
  ltype.v:2062).
- Paths: `pctx_ptrs (POwn _ K)` (pctx_acc.v:236) holds `ptr_vcell l x.1 (syn_pmeta x.2)` and
  `⌜ptr_valid_range x.1 (syn_vbsize x.2)⌝`. `pctx_expr` loads every pointer step with
  `ptr_load_expr 𝔄'` (lpath.v:2687, 2710), which is `Proj 0 (Load Na1Ord (ptr_mty MKLen) e)`
  for a slice. `pctx_hfat (POwn _ K) v = pctx_hfat K true` (lpath.v:2102): the pointee of a
  nested box is at a fat position. `pctx_vfat` (lpath.v:3651) is the flag that the generic
  value-rooted accesses use.
- Well-formedness: `lty_wfg s (OwnPtrLty _ lt') = lty_wfg (wpos_child s (uk_own (wp_uk s))) lt'`
  (lty_wf.v:82). There is no `Sized` condition on the pointee.
- Folding back for a lender: `uk_own k := if k is UNone then UNone else URoot` (ltype.v:4407),
  and `lty_uok (OwnPtrLty _ lt') = lty_uok (uk_own k) lt'` (ltype.v:4470). Below a borrow, the
  pointee of a box is foldable as the referent of a borrow is. At `URoot` a slice place
  (`lty_esized`), a split slice and a struct with a tail are allowed (ltype.v:4429–4440).

### 1.2 Feature matrix (nested `b: Box<[T]>`, `c: Box<S>`)

Contexts:
- **O**: in an owned path (`p ◁ₗown{n} …` with `PctxOwnedPath K`, or a value root with no unique
  borrow above the box).
- **U-o**: below a unique borrow, with the box in `Owned` mode (`pctx_uend K = None`, e.g.
  `s.b` for `s: &mut S2`, or `v[k]` for `v: &mut [Box<[T]>]`).
- **U-u**: the box is the whole referent of a unique borrow (`pctx_uend K = Some κ`, e.g. `*x`
  for `x: &mut Box<[T]>`).
- **S**: in the view of a shared reference.

| Feature | O | U-o | U-u | S |
|---|---|---|---|---|
| unfold the box `OfTy (own_ty n T)` → `OwnPtrLty n (OfTy T)` | yes: `tctx_unfold_oplace_own` (place_own.v:159), `type_unfold_oplace_own_instr` (place_own.v:181), premise `syn_sized 𝔅 ∨ syn_kind 𝔅 = MKLen` | **no** for an unsized pointee: `type_unfold_vplace_own_any_instr` (place_proj_cases.v:642) takes `Sized 𝔅`, although its `Owned` instance `vplace_conv_own_unfold` (place_puniq.v:564) takes the disjunction | **no**: `vplace_conv_own_unfold_uniq` (place_proj_cases.v:600) takes `Sized 𝔅` | yes (view of `own_ty`: `share_view_own`, place_res_view.v:1118) |
| pointee `OfTy (slice_ty ty)` ⇄ `SliceLty ty` | yes: `tctx_oplace_own_slice_unfold`/`_fold` (slice_own_place.v:177, 187), at the box node, by `ownptr_slice_own` (slice_own_place.v:123) | **no** (the rules take `PctxOwnedPath K`) | **no** | yes (example `get_box_slice`, examples/shr_fat.v) |
| pointee `OfTy S` ⇄ fields; tail ⇄ slice place | yes: `tctx_unfold_oplace_tstruct` … `tctx_oplace_tstruct_slice_to_tail` (place_fat.v:1282–1375), at `pctx_hfat K true` | **no**: the value-rooted forms `vplace_conv_tstruct_unfold`/`_fold`/`_tail_to_slice` (place_fat.v:1060, 1088, 1476) need `is_Some (pctx_uend K)`; the owned forms need `PctxOwnedPath` | the same: no rule (here the box, not `S`, is the whole referent) | yes (view) |
| split, join, sub-slices | yes: `type_vplace_slice_*_instr` (place_proj_cases.v) at `POwn n K1`, for any slice-typed hole | yes, once the pointee is a slice place (the rules work at any `K`) | the same | runtime index via `type_change_vplace_shr_gen_instr` |
| read, write, `memcpy` of an element | yes (generic rules; examples `set_b_type`, `get_ij_type`, `get_kdata_type`, examples/box_fat_nodes.v) | the generic rules apply once G-b is done | the same | read |
| move out of an element | yes (generic move rules), **no example** | the same as at `UniqLty` (no `Moved` below a borrow, `lty_uknode`) | — | — |
| share or borrow an element, the whole pointee, a struct tail | yes: `type_share_place_instr`/`type_borrow_place_instr` with `pctx_bok`/`pctx_ltail` (place_puniq.v:1663; examples `borrow_nested_*`, `share_nested_*`, box_fat_nodes.v:457–540) | stated (`pctx_ltail` is not restricted to owned roots), but unreachable without G-b | the same | share |
| two-phase borrow of the whole pointee | yes: `type_two_phase_borrow_place_instr` (place_two_phase.v:483) dispatches unsized holes to `type_two_phase_borrow_vplace_fat_instr` (place_two_phase.v:319) | as for borrow | as for borrow | — |
| free the box (`delete`) | **no** (G-a): leaked by `type_drop_oplace_*`; workaround: fold the node back, move the box out, `type_delete_own_slice_instr` (slice.v:151) or `type_delete_own_tstruct_instr` (tstruct.v:92) | — (no drop below a borrow) | — | — |
| projections (`solve_proj_unf`) | **no** through an unsized box pointee: `pu_own` (place_proj.v:1217) takes `Sized ℭ`; `pu_tindex_own` takes `pctx_fat K0 true` (the root only) | the same | the same | `pu_shr` + views |

### 1.3 Freeing today (G-a in detail)

- `lty_freeb` (place_resolve.v:217) is `syn_sized 𝔄'` at `OfTy`, `false` at every slice place
  type (`SliceLty`, `ArrayLty`, `ConcatLty`, `AsSliceLty`: "the memory of a slice place is not
  freed"), and `false` at `GStructLty _ true _`.
- `own_freeb n lt := lty_freeb lt && bool_decide (n = lty_size lt)` (place_resolve.v:261).
- `lty_omem_gen` (place_resolve.v:287). Its `OwnPtrLty` case already holds the fat cell
  (`∃ l' pm, ptr_vcell l l' pm ∗ ⌜pm_kind pm = syn_kind 𝔄'⌝`), but a freed pointee must be
  `⌜syn_sized 𝔄'⌝`, with `freeable_sz n (lty_size lt')`. The slice place types own no memory
  (`λ _, True`).
- `drop_boxes` (place_resolve.v:625) loads the pointer thin (`Load Na1Ord MPtr e`) and deletes
  `#(lty_size lt')` bytes. It does not descend into the slice place types (`_ => #☠`).
  `wp_drop_boxes` (place_resolve.v:843) needs `pm = PMThin` (`destruct pm; [|done]. rewrite
  ptr_vcell_thin`).
- `lty_resolve := lty_sresolve ∧ lty_fresolve` (place_resolve.v:468). The fat form
  `lty_fresolve` (place_resolve.v:460) returns no memory. `lty_resolve_own`
  (place_resolve.v:576) resolves a kept pointee at the fat interpretation and a freed one at the
  static interpretation. No `lty_resolve` instance exists for the slice place types (only
  `lty_resolve_just`). The same holds for `lty_rslv` (place_puniq.v:1912–1929, `lty_rslv_own`
  place_puniq.v:1998).
- The root: `type_drop_oplace_instr` (place_resolve.v:961), `type_drop_oplace_deep_instr`
  (place_puniq.v:2105) and `type_drop_oplace_res_instr` (place_res_ops.v:671) delete
  `[#nz; #az; p]`, and they need a sized root (`ltype_vown_freeb_sized`).

So a nested `Box<[T]>` is leaked unless it is folded back to a value. A box whose slice place
cannot be folded back (an element moved out, or a split left in place) cannot be freed at all.

### 1.4 Stale documentation (no code impact)

- layout-meta-and-slices.md: §12.1 last paragraph ("Nested owned pointers … stay thin"), §13.4
  "Fat positions" and the table row "free", §13.7 "What remains", §13.9 row U8 (recommendation
  (a)), §13.10 item 3, §14 status and §14.2 ("`Box` nodes … stay thin (U8 (a))"), and the
  outcomes at lines 4119, 4217, 4351, 4677. Each should be marked "superseded by item 4
  (rule-simplification.md, Outcome: fat box nodes)".
- lty_wf.v:13–16 (header): "the pointees of the owned pointers that are neither the root nor in
  the view of a shared reference … are sized". This is false since item 4 (lty_wf.v:82 has no
  such condition).
- lpath.v:2700: "Owned pointers in memory are thin ([own_node])". This is false (own_node is fat).

---

## 2. Why U8 (a) was chosen, and what made fat nodes hard

U8 (layout-meta-and-slices.md §13.9) chose (a) "stays a value" for one reason. Only the
**root** of a place could be fat, because there the pointer is a *value* `v` of the context
element. Its metadata is in `v = MLitV (ptr_value l (syn_pmeta x))`, and the facts are recorded
by `oroot_ok`/`oroot_fr` at the value (§12.1). A node in memory is a *cell*. A fat node needs:

1. **Metadata stored in memory, not in the value.** The cell must hold the wide pointer at the
   metadata of the pointee. That metadata must agree with the pointee's refinement, and every
   operation that changes the hole must keep it.
   *How item 4 solved it:* the cell is `ptr_vcell l l' (prfn_pmeta r')`. `lty_pmok` and
   `ltype_own_rfn_pmeta` (lpath.v:1059) make the refinement's metadata equal to the value's.
   `vplace_conv` carries `⟨π, sem_pmeta (new) = sem_pmeta (old)⟩` (place_puniq.v:110). A strong
   write takes `syn_sized 𝔅 → syn_sized 𝔅' →` (`pctx_own_reset`), and there is no unsized
   store. So the metadata of a nested pointee never changes while the node lives.
2. **Byte mode and byte prophecies** (`ltype_bown`, `pbrel`). A box node inside the body of a
   unique borrow is observed by bytes. `pbrel (vπ x) fbs` relates the refinement's denotation to
   the bytes of the node.
   *Solved:* a box node's bytes are only the bytes of the pointer cell (`ptr_bcell`, 16 bytes
   for a slice). The pointee is not part of the box's bytes: it stays in non-byte `Owned (m+1)`
   mode (ltype.v:1840). So `pbrel` is about the value `(l', x)` of the box at the fat pointer
   encoding, and the bytes determine `l'` and `syn_pmeta x` (`ptr_vbytes`). No new prophecy
   issue arises.
3. **The closer premises** `lty_hok` (lpath.v:3125). After an access, the new hole must be
   foldable for the lenders, or byte-observable inside opened contents.
   *Solved:* the pointee of a box below a borrow is at `uk_own k = URoot` (ltype.v:4407), as the
   referent of a borrow is. `lty_hok` follows from `lty_wf` (`lty_hok_hole_of_wf`,
   lty_wf.v:371, hint `solve_huok` lty_wf.v:834). `fat_bytes_unblock` was restated at any mode.
4. **`lty_wf` positions.** The old `OwnPtrLty` case required a sized pointee off the root and
   off views. Item 4 dropped it (`lty_wfg_unfold_own` lost `Sized`).
5. **`OpenedLty` and `RsvBlocked`.**
   - `OpenedLty` is transparent for the fat flag. Both interpretations pass `v` through
     (ltype.v:1864, and the `Owned` case of `ltype_own_gcp`), and so do `pctx_hfat (POpened …)`
     and `pctx_fat (POpened …)` (lpath.v:2076, 2104). An opened node inside a box pointee below
     a borrow gets `lty_bok (uk_own k)`, as inside any referent. An opened node is never freed
     (`lty_freeb … OpenedLty = false`; opened nodes exist only below unique borrows).
   - A `RsvBlocked ty α κ'` leaf at a fat position holds root bytes (`gleaf_own c true`,
     ltype.v:1709). So a two-phase borrow of the whole pointee (`&mut *s.b` with a later shared
     use) goes through `pctx_bok` and `type_two_phase_borrow_vplace_fat_instr`. A reserved leaf
     makes its pointee non-freeable (`lty_freeb … RsvBlocked = false`), and the pointee is
     leaked, as for `Blocked`.

What item 4 did *not* do is what remains: G-a (the memory and the drop program are still
static-size) and G-b (the conversion rules below borrows were not generalized).

---

## 3. G-b: conversions of nested boxes below unique borrows

### 3.1 What blocks it

A value-rooted place changes its hole by `type_change_vplace_instr` (place_puniq.v:138) with a
`vplace_conv K lt lt' f` (place_puniq.v:110). That is a conversion of the hole *only*, at
`ltype_own_gcp false (pctx_vfat K) lt (pctx_kind K (Owned 0) x) …`. The conversion gets neither
the facts of the enclosing box node (`oroot_ok`: the pointee's alignment and `pm_valid`) nor
the pointer cells: `pctx_vptrs` goes to the rule, not to the conversion, and has no alignment
anyway (pctx_acc.v:236). Without these facts, three things are missing:

- `SliceLty ty → OfTy (slice_ty ty)` at a fat position cannot be proved at the hole. The leaf
  needs the slice's alignment (`struct_pad` of the array layout in `slice_own_elems_gen`,
  slice_own_place.v:54), and an empty slice has no bytes that would give it. That is why the
  owned rule converts at the **box node** (`ownptr_slice_own` takes the length and the
  alignment from `oroot_ok`).
- The tstruct conversions at an `Owned` fat hole need `pm_valid` (`tctx_oplace_change_fhole`,
  place_fat.v:1229, gets it from `pctx_own_hfat_pm`, place_fat.v:1198). `tctx_oplace_change_fhole`
  is an owned-place rule (`PctxOwnedPath K`). Its value-rooted counterparts exist only at the whole
  referent of a borrow (`Uniq` mode), through `cpd_rebody` (ltype.v:4265;
  `vplace_conv_tstruct_tail_gen`, place_fat.v:1398).
- `vhole_conv` (place_proj_cases.v:97), the generic `Owned`-or-`Uniq` hole conversion, excludes
  leaves in `Owned` mode (`lty_fatb lt = false`).

The unfold of the box itself below a borrow also takes `Sized 𝔅`:
`type_unfold_vplace_own_any_instr` and `type_fold_vplace_own_any_instr` (place_proj_cases.v:642,
658). They take it because their `Uniq`-mode instances `vplace_conv_own_unfold_uniq` and
`_fold_uniq` (place_proj_cases.v:600, 620) take it. The conversions those instances use do not
need it: `ownptr_ofty_unfold_bown` (place_proj_cases.v:574) takes `syn_sized 𝔄 ∨ syn_kind 𝔄 =
MKLen`, and `ownptr_ofty_fold_bown` takes nothing. `Sized 𝔅` is used in two places: in
`vplace_conv_sized`, which needs the *hole* `at_thin_ptrₛ 𝔅` to be sized, and that holds by
computation (cf. place_fat.v:900); and in `by left`. To check in stage C1:
`vbytes_frz_sized`, which is used at the hole type.

### 3.2 Decision N1: where the facts of the box come from

| Option | What | Cost |
|---|---|---|
| **(a)** node-level conversions | A pointee conversion is stated at the **box node** `OwnPtrLty n (pctx_plug K2 lt) ⇝ OwnPtrLty n (pctx_plug K2 lt')`. `K2` is a fat path in the pointee (`pctx_fat K2 true`: empty, or tail steps and opened steps). The hole of the generic rule is the box node, of the sized type `at_thin_ptrₛ ℭ`. In `Owned` mode the conversion is `vplace_conv_sized` plus an `own_node` lemma that has `oroot_ok` at hand. In `Uniq` mode (U-u) it is `cpd_rebody`, as in `vplace_conv_tstruct_tail_gen`, with the same lemma on `own_bnode`. | 600–1000 lines; no change to the access layer or to `vplace_conv` |
| (b) fat facts at the hole | Add the alignment to `pctx_ptrs (POwn …)` and `(PUniq …)` (e.g. `⌜oroot_ok x.1 x.2⌝` instead of `ptr_valid_range`). Define a `vplace_fconv` whose conversion gets `pctx_vfat K = true → pm_valid ∧ aligned` at the hole, and a rule `type_change_vplace_fat_instr`. Then every owned fhole lemma becomes a value-rooted conversion at the pointee, and U-u needs nothing special: the pointee hole `K ++ POwn n K2` is in `Owned` mode, and the generic closer updates the enclosing compound body. | 900–1500 lines: pctx_acc.v (57 uses of `pctx_ptrs`/`pctx_vptrs`), the producers in `pctx_acc_own`/`pctx_acc_uniq`, the view and `PUniq` cases (alignment of a nested borrow's referent from `cpd_meta`), and the intro patterns in place_*.v. More conversions come for free later |
| (c) a dedicated rule per shape | `type_unfold_vplace_own_slice_uniq_instr`, `…_tstruct_…`, each with its own proof | about the same total as (a), more statements |

**Recommendation: (a).** It reuses the facts where they already are (in the node: `oroot_ok`
in `own_node` and `own_bnode`). It changes no definition of the access layer. It has a ready
template in both modes (`ownptr_slice_own` and `vplace_conv_tstruct_tail_gen`). (b) is the more
general route, but it changes the core access lemmas for a fact (alignment) that only the
slice fold needs. It is worth doing only if more fat-hole conversions appear later.

One limitation of (a) is inherited from `type_change_vplace_instr`: the new hole must have
`pat_blk_lfts (lty_pat lt') = []`, because its closer gets `pat_ok` by `big_sepL_pat_ok_nil`
(place_puniq.v:184). So the pointee cannot be converted while one of its leaves (e.g. a head
field) is blocked. The owned-path rules (`tctx_oplace_change_fhole`) have no such premise. In
practice the conversions run before the borrows and after the unblocks. Lifting the limitation
(the closer accepts the same blocked lifetimes as the old hole: `pat_ok` depends only on
`pat_blk_lfts`, uniq_util.v:166) is left as a follow-up.

### 3.3 Decision N2: one generic rule, or one rule per shape

| Option | What |
|---|---|
| **(a)** | One generic conversion `vplace_conv_own_fat K n K2 lt lt'` (both modes, by `pctx_uend K`), and the user-facing rule `type_change_vplace_own_fat_instr` (§3.4). The shapes are lemmas `fhole_equiv K2 lt lt'` (the slice, the struct unfold, the tail ⇄ slice), each proved once at the hole and shared with the owned rules. |
| (b) | Named rules per shape and direction (≥ 8 rules: slice unfold/fold, tstruct unfold/fold, tail ⇄ slice, each for U-o and U-u). |

**Recommendation: (a)**, as the existing `type_change_vplace_*` + `vplace_conv_*` pairs are
organized. Named wrappers can be added if the examples want them.

### 3.4 Definitions and rules (with N1 (a), N2 (a))

**Fat-hole equivalences.** These are the hole conversions of the owned rules, stated once at a
fat path of a box pointee, in the form both modes need: a wand under the facts of the node, in
both directions.

```coq
(* The facts of the pointee at the hole of the fat path K2 (below the node of a box at l'):
   the metadata is valid; at an empty K2, the alignment of the whole pointee. *)
Definition fhole_ok {ℭ 𝔅} (K2: pctx ℭ 𝔅) (y: ~~ℭ) (lh: thin_ptr) : Prop :=
  pm_valid (syn_pmeta y) ∧ (pctx_holeb K2 = true → thin_ptr_aligned lh (syn_align ℭ)).

Definition fhole_conv {ℭ 𝔅} (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) : Prop :=
  ∀ m y ζm q d g tid lh, fhole_ok K2 y lh →
    ltype_vown true (Owned m) lt  (lty_rfn lt  y ζm q) d g tid lh ⊢
    ltype_vown true (Owned m) lt' (lty_rfn lt' y ζm q) d g tid lh.
```

Instances (each one already exists in substance, in owned form):
- `fhole_conv_slice_unfold/_fold` (`K2 = PHole`, `OfTy (slice_ty ty)` ⇄ `SliceLty ty`): this
  is `slice_own_elems_gen` and `rbytes_slice_elems` (ltype.v:5120). The fold takes the alignment
  from `fhole_ok`. It replaces the body of `ownptr_slice_own`, which becomes a corollary.
- `fhole_conv_tstruct_unfold/_fold` (`OfTy (tstruct_ty H …)` ⇄ `tstruct_fplace H tyl ty`), from
  the hole lemmas of `tctx_unfold_oplace_tstruct`/`tctx_fold_oplace_tstruct`
  (`tstruct_fat_bown_l/_r` in their `Owned` form).
- `fhole_conv_tail_to_slice/_slice_to_tail`, from `tstruct_tail_slice_own` (place_fat.v:1322)
  and its converse.

**The node lemma** (ltype.v or place_fat.v):

```coq
Lemma ownptr_fat_conv {𝔄 ℭ} m n (K2: pctx ℭ 𝔄) (lt lt': lty ℭ) l' x ζm q d g tid l :
  pctx_fat K2 true = true → PctxOwnedPath K2 →
  fhole_conv K2 lt lt' → (* plus the refinement/metadata side conditions of lt' *)
  ltype_own (Owned m) (OwnPtrLty n (pctx_plug K2 lt)) (lty_rfn _ (l', x) ζm q) d g tid l ⊢
  ltype_own (Owned m) (OwnPtrLty n (pctx_plug K2 lt')) (lty_rfn _ (l', x) ζm q) d g tid l.
(* and the same for own_bnode / ltype_bown false true … 0 *)
```

Proof: unfold `own_node`. `oroot_ok l' (prfn_wit r')` gives `pm_valid` and the alignment at
`l'`. Along the tail path `K2`, these give `fhole_ok K2` at the hole: the metadata is the root's
(`pctx_fat_true`, lpath.v:2084), and `pm_valid` is that of `pctx_own_hfat_pm`. The step goes
through `ltype_own_gplug`, as in the proof of `tctx_oplace_change_fhole` (place_fat.v:1237ff).
The byte form is the same with `own_bnode`, whose cell does not change.

**The conversion and the rule:**

```coq
Lemma vplace_conv_own_fat {𝔄' ℭ 𝔄} (K: pctx (at_thin_ptrₛ ℭ) 𝔄') n (K2: pctx ℭ 𝔄) lt lt' :
  pctx_fat K2 true = true → PctxOwnedPath K2 → fhole_conv K2 lt lt' →
  lty_uok URoot (pctx_plug K2 lt') →          (* only used when pctx_uend K = Some κ *)
  pat_blk_lfts (lty_pat (pctx_plug K2 lt')) = [] →
  vplace_conv K (OwnPtrLty n (pctx_plug K2 lt)) (OwnPtrLty n (pctx_plug K2 lt')) (=).
```

- If `pctx_uend K = None` (U-o, and O for `p ◁ₗown{n'} …` with unique borrows in `K`), use
  `vplace_conv_sized` (the hole `at_thin_ptrₛ ℭ` is sized) and `ownptr_fat_conv`.
- If `pctx_uend K = Some κ` (U-u), copy `vplace_conv_tstruct_tail_gen`. Switch the node of the
  compound body with `cpd_rebody`, convert the body with the byte form of `ownptr_fat_conv`,
  re-establish the byte observation (`ltype_bown_obs_keep` at `URoot`), and close with
  `cpd_contents_eager_fat`. The equal `lty_fold` (both sides fold to `own_ty n …`) and the equal
  metadata give `cpd_meta_change`.

```coq
Lemma type_change_vplace_own_fat_instr … E L I p (K: pctx (at_thin_ptrₛ ℭ) 𝔄') `{!PctxNoShr K}
    `{!PctxVRoot K} n (K2: pctx ℭ 𝔄) lt lt' :
  lctx_lft_alive E L (pctx_ulft K (OwnPtrLty n (pctx_plug K2 lt)) ⊓ ty_lft (own_ty n (lty_fold (pctx_plug K2 lt)))) →
  pctx_fat K2 true = true → PctxOwnedPath K2 → fhole_conv K2 lt lt' →
  lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt → lty_nrc lt' = lty_nrc lt →
  pat_blk_lfts (lty_pat (pctx_plug K2 lt')) = [] →
  lty_wf_to (pctx_pos (pctx_app K (POwn n K2))) lt lt' →
  typed_instr E L I +[p ◁ₗ pctx_plug K (OwnPtrLty n (pctx_plug K2 lt))] (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OwnPtrLty n (pctx_plug K2 lt'))]) (λ post '-[x], post -[x]).
```

The `own`-rooted instance `type_change_oplace_own_fat_instr` follows by `type_change_oplace_instr`
(place_puniq.v:195). `lty_wf_to` for the new node follows from the hole's (`lty_wf_plug_change`).
The lemmas `lty_wfg_own_slice` (slice_own_place.v:161) and their tstruct counterparts are the
instances. The fold-back condition `lty_uok URoot` follows from `lty_wf` below a borrow, and in
U-u it is a premise discharged by `done`.

**The box unfold below borrows:** in `vplace_conv_own_unfold_uniq`, replace `Sized 𝔅` by
`syn_sized 𝔅 ∨ syn_kind 𝔅 = MKLen`, and drop it from `vplace_conv_own_fold_uniq`. In
`type_unfold_vplace_own_any_instr` and `type_fold_vplace_own_any_instr`, likewise (the disjunction
for unfold, nothing for fold). This weakens premises only (no statement gets stronger).

### 3.5 Examples (`examples/box_fat_nodes.v`)

1. `s.b[i] = v` for `s: &mut S2`, `struct S2 { a: i32, b: Box<[i32]> }` (U-o).
   `p ◁ₗ UniqLty (StructLty SL +[OfTy i32t; OfTy (own_ty nb (slice_ty i32t))]) κ`.
   Unfold the box (`type_unfold_vplace_own_any_instr`, now unsized). Convert the node to
   `OwnPtrLty nb (SliceLty i32t)` (`type_change_vplace_own_fat_instr`, `K2 = PHole`). Split at
   `i` and `1` (`type_vplace_slice_*`), write, join, convert back, fold the box, give up the
   borrow.
2. `( **x)[i]` for `x: &mut Box<[i32]>` (U-u): the box is the whole referent. Unfold it
   (`vplace_conv_own_unfold_uniq`, now unsized), convert its node in `Uniq` mode
   (`cpd_rebody`), split, read.
3. `( *v)[k].data[i]` for `v: &mut [Box<S>]`, `struct S { len: usize, data: [i32] }` (item-4
   leftover (b)). Split the root slice at `k` and `1`. Unfold the element box. Convert its node
   to the fields of `S` (`K2 = PHole`, `fhole_conv_tstruct_unfold`), then the tail to a slice
   place (`K2 = GPField H true lb PHole +[]`, `fhole_conv_tail_to_slice`). Split at `i`, read,
   and fold everything back.
4. A move out of an element of a nested box in an owned path (O). There is no example of it
   today (§1.2): `let t = s.b[i]` for a non-`Copy` element type, then a write back, then fold.

---

## 4. G-a: freeing nested boxes of unsized pointees

### 4.1 Decision N3: how much to free

| Option | What | Cost |
|---|---|---|
| **(a)** metadata-aware memory and drop program | `lty_omem_gen` takes the metadata of the position. The slice place types and struct tails own their memory. `own_freeb` drops the static-size test for an unsized pointee. `drop_boxes` loads the wide pointer and computes the size from the metadata (N4). It descends into slice places (to free unfolded element boxes). `lty_fresolve` returns the fat memory. | 1500–2500 lines (§7) |
| (b) a special case | Free only a nested `OwnPtrLty n (OfTy (slice_ty ty))` or `OwnPtrLty n (SliceLty ty)` with all elements `OfTy`: a dedicated `drop_boxes` case with `BinOp MultOp`. | 400–700 lines. It does not cover split slices, moved-out elements, struct tails or `PCell<[T]>`, and it duplicates (a) |
| (c) status quo | Fold back, move out, and delete as a value. | none. A box with a moved-out element (or a split left in place) is leaked |

**Recommendation: (a).** The cases that only (a) covers are the reason to free at the place
level: once an element has been moved out (`Moved ty`), the slice place cannot be folded back
into a value, so (c) leaks it. And (a) is the same metadata-aware pattern as item 4 (the
position's metadata, `syn_msize`, `oroot_frm`, ltype.v:3785–3815). The pointee of a box whose
pointee has a blocked leaf stays leaked, as today (`lty_freeb` false at `Blocked`/`ShrBlocked`/
`RsvBlocked`).

### 4.2 Decision N4: the size expression

The block of an unsized pointee has `syn_msize 𝔄 pm` bytes (`oroot_frm`, ltype.v:3808). It must
be computed at runtime from the loaded metadata.

| Option | What |
|---|---|
| **(a)** | MiniRust's `ComputeSize`. Add `lm_strategy : layout_meta → lay_strategy` (`LMSized sm ↦ LSSized`, `LMSlice em ↦ LSSlice (sm_size em) (sm_align em)`, `LMTail H _ tm ↦ LSTail H (lm_strategy tm)`, `LMInvalid _ ↦ LSSized 0 1`). Then `size_expr 𝔄 e := if syn_sized 𝔄 then #(syn_bsize 𝔄) else UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (Proj 1 (Load Na1Ord (ptr_mty MKLen) e))`, with the lemma `ls_size_align_msize: pm_valid pm → pm_kind pm = MKLen → ls_size_align (lm_strategy (syn_meta 𝔄)) (pm_value pm) = Some (syn_msize 𝔄 pm, syn_align 𝔄)`. `tstruct_size_of_eval` (tstruct.v:79) is an instance. This covers slices, struct tails (nested too) and `PCell<[T]>` (`pcellₛ lm`) at once. |
| (b) | A case split on the shape: `BinOp MultOp (Proj 1 …) #sz` for a slice (as `type_delete_own_slice_instr`), `SizeOfOp (LSTail … (LSSlice …))` for a tail with a slice. Every other shape is not freed. |

**Recommendation: (a).** One lemma instead of one case per shape. It is exactly MiniRust's
`compute_size_and_align` (`ls_size_align`, lang/minirust_ops.v:244), which the operator
already implements.

### 4.3 Definitions

- `lty_freeb` (place_resolve.v:217):
  - `OfTy _ ↦ true`. An unsized leaf has no static bytes away from a fat position: there it is
    `False`, so `true` is vacuous.
  - `SliceLty _ ↦ true`; `ArrayLty _ lt' ↦ lty_freeb lt'`; `ConcatLty l r _ ↦ lty_freeb l &&
    lty_freeb r`; `AsSliceLty _ _ lt' ↦ lty_freeb lt'`.
  - `GStructLty _ u lts ↦` all fields, for both `u`.
  - Blocked leaves, unions and opened nodes: unchanged (`false`).
  - `ltype_own_freeb_sized` (place_resolve.v:237) is restated as "the memory has the size of
    the position", `lty_omem` at `syn_msize 𝔄 pm`. Its users (the `OwnPtrLty` cases) stop
    needing `Sized`.
- `own_freeb n lt := lty_freeb lt && (if syn_sized 𝔄 then bool_decide (n = lty_size lt) else
  true)`. For an unsized pointee the block is the value's size (`oroot_blk`, ltype.v:946), so
  `n` is irrelevant.
- `lty_omem_gen M m lt pm l`, with `pm` the metadata of the position (`PMThin` at a static
  position; at the pointee of a box, the metadata of its cell). It is also a parameter rather
  than read from the value, because `lty_omem` does not see the refinement.
  - Leaves: `M l (syn_msize 𝔄 pm) ∗ aligned`. At a static position this is today's `M l
    (lty_size lt)`, by `syn_msize_sized`.
  - `SliceLty ty`: `[∗ list] j ∈ seq 0 (pm_len pm), M (l +ₗ j * sz) sz`, and the alignment.
  - `ArrayLty n lt'`: `n` copies of `lty_omem_gen M m lt' PMThin` at `l +ₗ j * sz`.
  - `ConcatLty l r px`: `l` at `PMLen (px_len px)`, `r` at `PMLen (pm_len pm - px_len px)` and
    `l +ₗ px_len px * sz`. `px_len` is a function of the place type (ltype.v:152), so the
    offsets are static.
  - `AsSliceLty n _ lt'`: `lt'` at `PMThin`.
  - `GStructLty L u lts`: the fields at `struct_goffsets L u`, the last one at `pm` when `u`, and
    the padding `struct_vpad L u 𝔄l pm` (as `struct_node`).
  - `OwnPtrLty n lt'`: `∃ l' pm', ptr_vcell l l' pm' ∗ ⌜pm_kind pm' = syn_kind 𝔄'⌝ ∗ if own_freeb n
    lt' then ⌜oroot_okm 𝔄' l' pm'⌝ ∗ ▷^m oroot_frm 𝔄' n pm' l' ∗ lty_omem_gen M (m+1) lt' pm' l'
    else True` (`oroot_okm`/`oroot_frm`: ltype.v:3804, 3808).
  - `lty_omem := lty_omem_gen mem_cell` with `pm` explicit. The old two-argument uses become
    `… PMThin …` at sized roots.
- `drop_boxes` (place_resolve.v:625). It recomputes the address from `e` each time, as now: no
  `let`, so `Closed [] e` stays the induction invariant.
  - `OwnPtrLty n lt'`: `if own_freeb n lt' then (drop_boxes lt' (ptr_load_expr 𝔄' e);;
    delete [size_expr 𝔄' e; #(lty_align lt'); ptr_load_expr 𝔄' e]) else #☠`. For a sized `𝔄'`
    this reduces to today's program (`ptr_load_expr_sized`, lpath.v:2690; `size_expr` at
    `#(syn_bsize)`).
  - `ArrayLty n lt'`: `drop_boxes lt' (e +ₗ #(j * sz))` for `j < n`. `ConcatLty l r px`: `l`
    at `e`, `r` at `e +ₗ #(px_len px * sz)`. `AsSliceLty`: `lt'`. `GStructLty L true`: the
    fields at their static offsets, the tail included (the tail is at a static offset,
    §13.4 of layout-meta-and-slices.md). `SliceLty`: `#☠` (its elements are leaves).
- `wp_drop_boxes` (place_resolve.v:843), the new `OwnPtrLty` case for an unsized pointee: load
  the wide pointer (`wp_ptr_load_pm`), evaluate `SizeOfOp` by `ls_size_align_msize`, and run
  `wp_delete_bytes` with `mem_bytes l' (syn_msize 𝔄' pm')` and `freeable_sz_full`. A
  zero-sized block (an empty slice) is handled as in `type_delete_own_slice_instr`
  (slice.v:151ff: `freeable_sz` `[$|%]`). The new slice place cases are the struct case
  (`wp_fields_drop`) with element offsets.
- Resolution:
  - `lty_fresolve` (place_resolve.v:460) also returns `lty_omem m lt (syn_pmeta x) l`.
    Instances:
    - `lty_resolve_intro`: for a non-leaf or a sized type, the fat memory is the static one.
    - `lty_resolve_ofty`, fat case: from `rbytes`/`vbytes_own`. New lemma `vbytes_own_mem_cell`,
      as `cbytes_mem_cell`.
    - New `lty_resolve_slice ty Φ` (from `slice_resolve`, slice_ty.v:245),
      `lty_resolve_array`, `lty_resolve_concat`, `lty_resolve_asslice` (the elements resolved
      by the same `Φ`, the property on the list `Forall Φ`), and `lty_resolve_gstruct` for
      `u = true`.
  - `lty_resolve_own` (place_resolve.v:576): a freed unsized pointee is resolved at the fat
    interpretation with its memory.
  - `lty_rslv`/`lty_rslv_own` (place_puniq.v:1912–2010): the same changes.
  - `ltype_owned_omem`, `lty_omem_forget`, `lty_omem_aligned`: a case each for the slice place
    types.

### 4.4 Decision N5: unsized roots

With 4.3, an unsized root place (`p ◁ₗown{n} SliceLty ty`, possibly split or with moved-out
elements) can be freed too, with program `drop_boxes lt (shr_root_expr 𝔄 p);; delete
[root_size_expr 𝔄 p; #al; shr_root_expr 𝔄 p]`, where `root_size_expr` is `size_expr` on `Proj 1
p` (no load).

| Option | What |
|---|---|
| **(a)** | New rules `type_drop_oplace_fat_instr` (and the `_deep`/`_res` forms) for `syn_kind 𝔄 = MKLen`. The existing rules keep their statements. |
| (b) | Generalize the existing three rules' programs. For a generic sized `𝔄` the new program is not convertible to the old one, so every existing statement changes. |
| (c) | Nested boxes only. The root keeps the fold-back route. |

**Recommendation: (a).** Existing statements stay as they are (the user's rule: change them
only if unavoidable). The proof is the nested case at the root, with no load.
`type_delete_own_slice_instr` and `type_delete_own_tstruct_instr` stay: they are the value-level
rules.

### 4.5 Examples (`examples/box_fat_nodes.v`)

1. Drop `s: Box<S2>` with `s.b: Box<[i32]>` unfolded into `OwnPtrLty nb (SliceLty i32t)`:
   `type_drop_oplace_instr` frees `s.b`'s block (`size_expr` = `SizeOfOp (LSSlice 4 4) (Proj 1
   (!{fat} (s +ₗ 8)))`) and then `s`.
2. Drop a nested `Box<[String-like]>` after moving element `i` out: the pointee is `ConcatLty …
   (PElem (Moved ty))`. The other elements are resolved (`lty_resolve_concat`), and the block is
   freed.
3. Drop `v: Box<[Box<S>]>` with element `k` unfolded and its tail split: `drop_boxes` descends
   into the `ConcatLty`/`ArrayLty` parts and frees the inner box (`LSTail`), then the outer
   slice.
4. (N5 (a)) Drop a root `p ◁ₗown{n} SliceLty ty` with a moved-out element.

---

## 5. Decisions for the user

| # | Decision | Options | Recommendation |
|---|---|---|---|
| N1 | Facts of the box (alignment, `pm_valid`) for pointee conversions below borrows | (a) node-level conversions (the hole is the box node; `oroot_ok` from `own_node`/`own_bnode`; `cpd_rebody` in `Uniq` mode); (b) add the alignment to `pctx_ptrs` and give the facts to a new `vplace_fconv`; (c) one rule per shape | **(a)**: no access-layer change, two existing templates |
| N2 | Rule organization | (a) one generic `type_change_vplace_own_fat_instr` with `fhole_conv` instances; (b) named rules per shape and mode | **(a)** |
| N3 | Freeing | (a) metadata-aware `lty_omem`/`drop_boxes`/`lty_fresolve`, slice place types freeable; (b) special case for an all-`OfTy` slice pointee; (c) status quo (fold back, delete as a value) | **(a)**: the only option that frees a box with a moved-out element or a split slice |
| N4 | Size of an unsized block | (a) `SizeOfOp (lm_strategy (syn_meta 𝔄))` with one lemma; (b) a case per shape | **(a)**: MiniRust's `ComputeSize`, all shapes at once |
| N5 | Unsized roots | (a) new `type_drop_oplace_fat_instr` (+ `_deep`, `_res`); (b) generalize the existing programs; (c) nested only | **(a)** |
| N6 | Projections (`proj_unf`) through an unsized box pointee | (a) in this item: `pu_own` for `syn_kind ℭ = MKLen`, `pu_index_oslice` (a slice at an owned or `Owned`-mode fat position), `pu_tindex_own` at `pctx_hfat`; (b) a later, optional stage; (c) none | **(b)**: they are conveniences over the rules of §3, and only their elaboration programs (`Seq Skip Skip` chains) are new |

---

## 6. Interactions checked

- **Metadata agreement.** `fhole_conv` keeps the value (`f = (=)`). `vplace_conv` needs
  `sem_pmeta` equality (place_puniq.v:110): the refinements of both sides have the value's
  metadata (`lty_rfn_pmeta` with `lty_pmok`, as in `vplace_conv_tstruct_tail_gen`). The box's
  cell `ptr_vcell l l' (prfn_pmeta r')` is unchanged.
- **Byte mode.** `own_bnode` changes only its child. The bytes `bπ` of the cell are kept, so
  `pbrel` and `prfn_mobs` are kept (in `Uniq` mode, `prfn_mobs_change` as in
  place_fat.v:1456).
- **`lty_hok`/`lty_uok`.** The new nodes are `OwnPtrLty n (SliceLty ty)` (pointee at `URoot`,
  `lty_esized`: `Sized 𝔄`), `OwnPtrLty n (GStructLty H true …)` (`hnilb lts = false`), and
  tails at `UTail` (slice places, `lty_esized`). All are allowed by `lty_uknode`
  (ltype.v:4413–4450), so the closers' `lty_hok` follows from `lty_wf` (`solve_huok`).
- **`lty_wf`.** The pointee position is `wpos_child s (uk_own (wp_uk s))`. `lty_wfg_own_slice`
  (slice_own_place.v:161) is already generic in `s`. The tstruct counterpart is new (about 30
  lines).
- **`OpenedLty`.** `K2` may contain `POpened` (`pctx_fat` passes through it). `ltype_own_gplug`
  handles it. An opened node inside a pointee to be freed makes it non-freeable (unchanged).
- **`RsvBlocked`.** It makes the pointee non-freeable (unchanged). It also blocks node-level
  conversions (pattern premise, §3.2), as `Blocked` does.
- **Sums and arrays.** An enum payload `Box<[T]>` is a sized payload (`at_thin_ptrₛ (sliceₛ 𝔄)`). The
  payload position is static (`pctx_hfat (PSum …) = false`), and the box's pointee is fat
  (`own_node`). Nothing changes. `drop_boxes` already descends into `SumLty`.
- **Shared views.** These are unchanged. `view_own` is already fat ("Outcome: fat box nodes",
  Views). No conversion of §3 is needed there (the view conversions exist).

---

## 7. Staged plan

| Stage | Content | Lines (estimate) |
|---|---|---|
| **C1** box unfold below borrows | `vplace_conv_own_unfold_uniq` and `type_unfold_vplace_own_any_instr` with `syn_sized ∨ MKLen`; `Sized` dropped from the fold forms; uses ported | 30–80 |
| **C2** fat-hole conversions | `fhole_ok`, `fhole_conv`; the six instances (slice, tstruct, tail ⇄ slice) as shared hole lemmas; the owned rules `tctx_oplace_own_slice_*` and `tctx_*_oplace_tstruct*` reproved from them (statements unchanged) | 250–450 |
| **C3** node-level conversion | `ownptr_fat_conv` (`own_node` and `own_bnode` forms); `vplace_conv_own_fat` (`Owned` by `vplace_conv_sized`; `Uniq` by `cpd_rebody`, from `vplace_conv_tstruct_tail_gen`); `type_change_vplace_own_fat_instr`, `type_change_oplace_own_fat_instr`; the tstruct `lty_wfg` lemma | 400–700 |
| **C4** examples | §3.5 examples 1–4 | 300–500 |
| **F1** size expression | `lm_strategy`, `size_expr`, `ls_size_align_msize` (with `tstruct_size_of_eval` as an instance) | 100–200 |
| **F2** memory | `lty_freeb`, `own_freeb`, `lty_omem_gen` with `pm`; `ltype_owned_omem`, `lty_omem_forget`, `lty_omem_aligned`, the `freeb_sized` lemmas restated; call sites with `PMThin` | 400–700 |
| **F3** resolution | `lty_fresolve` with memory; `lty_resolve_{slice,array,concat,asslice,gstruct}`; `lty_resolve_own`; `lty_rslv`/`lty_rslv_own`; `vbytes_own_mem_cell` | 400–700 |
| **F4** drop program | `drop_boxes` (fat `OwnPtrLty`, slice place types, `GStructLty true`); `wp_drop_boxes`; the closedness instances; the three existing drop rules re-checked (their programs reduce as before for the sized cases in the examples) | 300–550 |
| **F5** unsized roots (N5 (a)) | `type_drop_oplace_fat_instr`, `_deep`, `_res` | 150–250 |
| **F6** examples | §4.5 examples 1–4 | 200–350 |
| **P** (optional, N6 (b)) | `pu_own` at `MKLen`, `pu_index_oslice`, `pu_cindex_oslice`, nested `pu_tindex_own`/`pu_tcindex_own` at `pctx_hfat` | 300–500 |
| **D** docs | the stale comments of §1.4 (lty_wf.v header, lpath.v:2700, place_resolve.v header); "superseded" notes in layout-meta-and-slices.md; interface.md manifest entries for the new rules; `make interface` | 30–80 |

Order: C1 → C2 → C3 → C4 (G-b), and F1 → F2 → F3 → F4 → F5 → F6 (G-a). The two chains are
independent: G-b touches place_fat.v, slice_own_place.v, place_proj_cases.v and place_puniq.v
(conversions), and G-a touches place_resolve.v, place_puniq.v (`lty_rslv`) and place_res_ops.v.
They can be done on separate branches. C2 must come before C3. F2 is the risky stage: a
`pm` argument in a fixpoint used by the drop proofs. Its call sites at sized types are mechanical
(`PMThin`). P and D come last.

Total: 2300–3900 lines changed for C1–F6 and D; 2600–4400 with P. The existing rule statements
do not change. Premises get weaker in C1, and C2 reproves the owned rules with the same
statements. The definitions `lty_freeb`, `own_freeb`, `lty_omem_gen`, `drop_boxes` and
`lty_fresolve` change in F2–F4. They appear in rule statements only through `lty_freeb lt =
true` (for which more places now qualify) and `drop_boxes lt p` (convertible for the sized
places of the existing examples).

Risks:
- **C3, `Uniq` mode.** The `cpd_rebody` proof is long (place_fat.v:1398–1474 is about 75
  lines for one shape), but it is shape-generic once it is stated for a `fhole_conv`.
- **F2.** The `pm` parameter of `lty_omem_gen` reaches `lty_resolve`, a class-like definition
  with many instances. Fallback: keep `lty_omem_gen` and add a separate `lty_vomem` used only at
  fat positions (`OwnPtrLty` children and roots), with `lty_vomem … PMThin = lty_omem` for
  sized types. That costs some duplication but no change at the sized instances.
- **F4.** `delete` of a zero-sized block (an empty slice box). Follow the existing case analysis
  of `type_delete_own_slice_instr`.

---

## Outcome: G-b (stages C1–C4, branch `box-conv`, 2026-11-15)

User decisions: N1 (a), N2 (a), N6 (b). Implemented as §3, with the deviations below.

**C1** (place_proj_cases.v). `vplace_conv_own_unfold_uniq` and `type_unfold_vplace_own_any_instr`
take `syn_sized 𝔅 ∨ syn_kind 𝔅 = MKLen` instead of `Sized 𝔅`; `vplace_conv_own_fold_uniq` and
`type_fold_vplace_own_any_instr` take nothing. `vbytes_frz_sized` is used at the box type
`own_ty n ty` (of the sized type `at_thin_ptrₛ 𝔅`), so it needed nothing. The projection wrappers
`proj_own_unfold`/`_fold` keep `Sized` (N6 (b)).

**C2** (slice_own_place.v, place_fat.v).
- `fhole_ok al y l := pm_valid (syn_pmeta y) ∧ (al = true → syn_sized 𝔅 = false → thin_ptr_aligned l
  (syn_align 𝔅))`. *Deviation:* a flag `al` instead of the path `K2`; the rules instantiate it
  with `pctx_holeb K2`. The alignment is only there for an unsized hole (the node's `oroot_ok`
  has no alignment for a sized pointee; a sized hole gets it from its bytes).
- `fhole_conv al lt lt'`: the refinement of `lt'` depends on what that of `lt` depends on
  (needed by `vplace_conv`), and the entailment at `ltype_vown true (Owned m)` under
  `fhole_ok`.
- Instances: `fhole_conv_slice_unfold` (any `al`), `fhole_conv_slice_fold` (`al = true`),
  `fhole_conv_tstruct_unfold`/`_fold`, `fhole_conv_tail_to_slice`/`fhole_conv_slice_to_tail`
  (any `al`), with `tstruct_tail_rsv`/`tstruct_tail_sem`.
- The owned rules are reproved on them with unchanged statements: `ownptr_slice_own` (now a
  corollary of `ownptr_fat_conv`, hence `tctx_oplace_own_slice_unfold`/`_fold`),
  `tctx_unfold_oplace_tstruct`, `tctx_fold_oplace_tstruct`, `tctx_oplace_tstruct_tail_to_slice`,
  `tctx_oplace_tstruct_slice_to_tail`.

**C3**.
- `ownptr_fat_conv` (slice_own_place.v): a conversion on a tail path `K2` (`pctx_fat K2 true`,
  `PctxOwnedPath K2`) of the pointee of a box is a conversion of the box node, in `Owned m` mode.
  `PctxSwf K2` follows from `pctx_fat` (`pctx_fat_swf`), `fhole_ok` from `oroot_okm`
  (`oroot_okm_fhole_ok`). *Deviation:* no `own_bnode` form: the `Uniq` case goes through
  `ltype_bown_own`/`ltype_own_bown` at the node, as `vplace_conv_tstruct_tail_gen` did.
- `fhole_conv_own_fat`: the node conversion as a `fhole_conv` of the (sized) box type.
- `vplace_conv_uniq_fhole` (place_fat.v): any `fhole_conv` at the whole referent of the
  innermost unique borrow (`cpd_rebody`; `fhole_ok` from `cpd_meta`). It replaces
  `vplace_conv_tstruct_tail_gen` (deleted); `vplace_conv_tstruct_tail_to_slice`/`_slice_to_tail`
  are its instances.
- `vplace_conv_own_fat`: `Owned` mode by `vplace_conv_sized` and `ownptr_fat_conv`; `Uniq` mode by
  `vplace_conv_uniq_fhole` and `fhole_conv_own_fat`.
- `type_change_vplace_own_fat_instr` and `type_change_oplace_own_fat_instr`, as in §3.4 but
  without the premise `lty_size lt' = lty_size lt` (`lty_size` depends only on the type). The
  fold-back condition `lty_uok URoot` is derived from `lty_wf` (`lty_hok_uend`) and the node's
  `lty_wf_to` from the hole's (`lty_wfg_plug_change`).
- At the hole, `lty_wf_to_slice_unfold`/`_fold` (slice_own_place.v); the tstruct cases use the
  existing `lty_wfg_tstruct_fplace`, `lty_wfg_tail_change`, `lty_wfg_fold_ofty`. No new tstruct
  `lty_wfg` lemma was needed.

**C4** (examples/box_conv.v, 4 examples, about 20 s):
- `get_bx`: `( **x)[i]` for `x: &mut Box<[i32]>` (U-u: the box is the whole referent, `Uniq`
  mode);
- `set_sb`: `s.b[i] = v` for `s: &mut S2` (U-o);
- `get_vkdata`: `( *v)[k].data[i]` for `v: &mut [Box<S>]` (U-o; the pointee to the fields of `S`,
  then the tail to a slice place, both at the node with `K2 = PHole`);
- `swap_elem`: a move out of an element of a nested box in an owned place (G-c): `let t =
  s.b[i]; s.b[i] = w;` for `s: Box<S5>`, `struct S5 { a: i32, b: Box<[Box<i32>]> }`.

**Limitation (inherited, kept).** The new pointee has no blocked leaves
(`pat_blk_lfts (lty_pat (pctx_plug K2 lt')) = []`, from `type_change_vplace_instr`): no conversion
while a leaf of the pointee is blocked.

**D (part).** The stale comments of §1.4 are fixed (lty_wf.v header, lpath.v `pctx_expr`), and
layout-meta-and-slices.md §12.1, §13.9 (U8) and §14.2 are marked superseded. The other stale
places of §1.4 (§13.4, §13.7, §13.10, §14 status, the outcomes) are left for stage D.

## Outcome: G-a (stages F1–F6, branch `box-free`, 2026-11-16)

User decisions: N3 (a), N4 (a), N5 (a). Implemented as §4, with the deviations below.

**F1** (lang/minirust_ops.v, ltype.v). `lm_strategy` (MiniRust's `LayoutStrategy` of a layout
metadata), `pm_mval` (the metadata as a value: `()` or the `usize` length), `lm_valid` (no
invalid tail) and `ls_size_align_lm`; at the syntactic level `syn_msize_vmty` and
`ls_size_align_msize`: `syn_vsized 𝔄 → pm_kind pm = syn_kind 𝔄 → ptr_valid_range l (syn_msize 𝔄
pm) → ls_size_align (lm_strategy (syn_meta 𝔄)) (pm_mval pm) = Some (syn_msize 𝔄 pm, syn_align
𝔄)`. *Deviation:* the premises are `syn_vsized`, the kind and the valid range, not `pm_valid`:
a slice of unsized elements and an invalid tail (`LMInvalid`) have no `ComputeSize`, and only
the range excludes the latter (`lm_vmty_invalid_size`). `tstruct_size_of_eval` is kept as it
is (not re-derived). `size_expr 𝔄 e` (place_resolve.v) is `#(syn_bsize 𝔄)` for a sized `𝔄`,
else `SizeOfOp (lm_strategy (syn_meta 𝔄))` of the metadata of the wide pointer loaded at `e`.

**F2** (place_resolve.v).
- *Deviation:* two predicates. `lty_mfreeb lt`: the memory is owned at a position whose
  metadata is given (a box pointee, the tail of a struct with an unsized tail there, the parts
  of a slice place): leaves `OfTy` (of a type with valid pointers, `syn_vsized`), the slice place
  types, and structs with an unsized tail whose tail type is `syn_vsized`; the children at static
  positions (the fields but the tail, an enum payload, the elements of `ArrayLty`) are
  `lty_freeb`. `lty_freeb lt := lty_sized lt && lty_mfreeb lt`: the premise of the existing drop
  rules (sized roots), so their statements and proofs keep a sized root. The only places
  `lty_freeb` now rejects that it used to accept are `Moved ty`/`OfRes ty` leaves of a
  syntactically unsized type at a static position, whose interpretation is `False` (both hold
  `syn_sized`).
- `own_freeb n lt := lty_mfreeb lt && (if lty_sized lt then bool_decide (n = lty_size lt) else
  true)`.
- `lty_omem_gen M m lt pm l`, with the metadata `pm` of the position. Leaves at `syn_msize 𝔄 pm`;
  `SliceLty` its elements; `ArrayLty n` at `PMLen n`, elements at `PMThin`; `ConcatLty` with
  `⌜px_ok px ∧ px_len px ≤ pm_slen pm⌝` and its parts at their lengths; `AsSliceLty n` its slice
  place at `PMLen n` (*the doc said `PMThin`: wrong, the child is a slice of `n` elements*);
  `GStructLty L u` the fields at `struct_goffsets`, the tail at `pm` if `u`, and `struct_vpad L u
  𝔄l pm`; an owned pointer: its cell, and for a freed pointee `oroot_okm`, `▷^m oroot_frm` and the
  memory at the metadata of the cell. A child at a static position whose type is not sized owns
  nothing (`if lty_sized … else True`), and so does an `OfTy` leaf of a type without valid
  pointers.
- `ltype_own_gcp_omem` (both flags of a fat position; `ltype_owned_omem`, `ltype_vown_omem`):
  the memory at the metadata of the refinement (`prfn_pmeta r`). `lty_omem_aligned` (for
  `lty_freeb`), `lty_omem_forget` and the cases of the slice place types. The old
  `ltype_own_freeb_sized`/`ltype_vown_freeb_sized` are deleted.
- No fallback was needed (the `pm` parameter reached every instance mechanically).

**F3**.
- `lty_sresolve` and `lty_fresolve` (and `lty_srslv`/`lty_frslv` of place_puniq.v) both return
  `lty_omem m lt (prfn_pmeta (lty_rfn lt x ζm q)) l`. *Deviation:* at the metadata of the
  refinement, not `syn_pmeta x` (they agree under `lty_pmok`; this way `lty_resolve_just` needs
  nothing).
- `lty_resolve_own` and `lty_rslv_own`: the pointee is always resolved at the fat
  interpretation (one case instead of two). `lty_resolve_struct`/`lty_rslv_struct`, `_sum`,
  `_ofty` (a fat leaf by `rbytes_mem_cell`), `_just`, `_intro` are adapted.
- New `lty_resolve_slice` (a `SliceLty` of sized elements, elementwise by `resolve` of the
  element type). `lty_resolve_{array,concat,asslice}` and `lty_resolve_struct` for structs with
  an unsized tail were added later (branch `resolve-slices`, see "Addendum: resolution of the
  slice place types" below).

**F4**.
- `drop_boxes`: an `OwnPtrLty n lt'` freed pointee is `drop_boxes lt' (ptr_load_expr 𝔄' e);;
  delete [size_expr 𝔄' e; #(lty_align lt'); ptr_load_expr 𝔄' e]` (for a sized pointee this is
  convertible to the old program); `GStructLty L u` at `struct_goffset L u` (convertible to
  `struct_offset` for `u = false`); `ArrayLty` its elements at the stride (`elems_drop`);
  `ConcatLty l r px` the parts at `e` and `e +ₗ px_expr px sz`; `AsSliceLty` its slice place.
  *Deviation:* the right part at `px_expr` (as `pctx_expr`), not at a static offset: the length
  of a `VariableLength p` is the value of the path.
- `wp_drop_boxes` at a metadata `pm` of the kind of the type (`drop_ev`); the unsized pointee:
  the wide pointer is loaded, `SizeOfOp` evaluated by `ls_size_align_msize` (the facts from
  `oroot_okm` of the memory), and the block freed (`freeable_sz_full`, an empty slice as for
  `type_delete_own_slice_instr`). New helpers: `mem_bytes_elems`, `mem_bytes_gstruct`
  (`lm_vmty_tstruct`: the value-dependent MiniRust type of a struct with a tail is the tuple of
  its fields), `wp_elems_drop`, `drop_ev_px`.
- The existing `type_drop_oplace_instr`, `type_uninit_oplace_instr`, `type_drop_oplace_deep_instr`
  and `type_drop_oplace_res_instr` keep their statements (the existing examples go through
  unchanged).

**F5**. `type_drop_oplace_fat_instr` (place_resolve.v, from the generic
`type_drop_oplace_fat_gen`), `type_drop_oplace_fat_deep_instr` (place_puniq.v) and
`type_drop_oplace_fat_res_instr` (place_res_ops.v): `syn_kind 𝔄 = MKLen → lty_mfreeb lt =
true → …`, program `drop_boxes lt (shr_root_expr 𝔄 p);; delete [root_size_expr 𝔄 p; #(lty_align
lt); shr_root_expr 𝔄 p]` (`root_size_expr 𝔄 p := SizeOfOp (lm_strategy (syn_meta 𝔄)) (Proj 1 p)`).

**F6** (examples/box_free.v):
- `drop_s2`: `s: Box<S2>` with `s.b: Box<[i32]>` unfolded into `OwnPtrLty nb (SliceLty i32t)`,
  resolved by `lty_resolve_struct`/`_own`/`_slice`; `drop_s2_prog`: the program, with `SizeOfOp
  (LSSlice 4 4)` of the length loaded at `s +ₗ 8`;
- `take_elem`: `let t = s.b[i]; drop(s); t` for `s: Box<S5>`, `struct S5 { a: i32, b:
  Box<[Box<i32>]> }` (a function): `s.b` is freed with its element `i` moved out (the other
  element boxes are leaked as folded leaves, as `type_delete_instr` does);
- `drop_vk`: an unsized root `v: Box<[Box<S>]>` split at `k` and `1`, the element box `v[k]`
  unfolded into the fields of `S` and its tail split at `2` (`LSTail` of the head and the slice);
- `drop_moved_root`: an unsized root `Box<[Box<i32>]>` with element `2` moved out.

## Addendum: resolution of the slice place types (branch `resolve-slices`, 2026-11-17)

- `lty_rslv_array`, `lty_rslv_concat`, `lty_rslv_asslice` (place_puniq.v) resolve the slice
  place types part by part; `lty_rslv_struct` is generalized to structs with an unsized tail
  (`GStructLty L u`, the tail at a fat position when the struct is at one; the memory of the
  tail at the metadata of the refinement). The parts of a `ConcatLty` and the slice place of an
  `AsSliceLty` must be slice place types (`lty_rsshape`, so that their refinements are the
  structured lists of the node): this is the shape fact of F3. The memory is returned at the
  metadata of the refinement, as by `lty_resolve_slice`.
- The rules of `lty_resolve` for the compound places (`lty_resolve_struct`, `lty_resolve_own`,
  `lty_resolve_array`, `lty_resolve_concat`, `lty_resolve_asslice`) are instances of those of
  `lty_rslv` (`lty_resolve_of_rslv`); their former direct proofs in place_resolve.v
  (`lty_resolve_struct`, `lty_resolve_own`, `fields_resolve`) are deleted, and
  `fields_rslv_pred` moved to place_puniq.v.
- Examples (examples/box_free.v): `drop_s2`, `take_elem`, `drop_vk` and `drop_moved_root`
  resolve their places by these rules instead of `lty_resolve_just`; the specifications of
  `drop_s2`, `drop_vk` and `drop_moved_root` state the resolved properties. (In examples
  whose specification states the property, the element type of `lty_resolve_slice` is given
  (the search for `Sized ?𝔅` does not end otherwise), and the rules for `ConcatLty`, `ArrayLty`
  and owned pointers are used by `refine` with their properties given: `apply`/`eapply` do not
  end on the higher-order problem `?Φ (take k xs) π = …`. With an evar property (`take_elem`),
  `apply` works.)

