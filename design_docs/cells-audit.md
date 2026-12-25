# Cells audit: `NoCell`-style premises of the public rules

Audit of the public interface (`tools/interface/manifest.txt`, `design_docs/interface.md` at
`2801a246`) for premises and side conditions about cells, and a plan to remove the ones that a
normal Rust analysis can hit. No `.v` file was changed for this audit.

## 0. The goal and the classes

The user's goal (2026-12-10): `NoCell` is not a notion of the Rust type checker. A `NoCell`
premise blocks type-checking functions that are generic over a type parameter `T` (which can
always be instantiated with a cell type). Exceptions are acceptable for operations on specific
types (atomics, `PCell` operations such as `type_pcell_store_sc_instr`) and for "bonus" rules
covering things that Rust's own analysis does not do (moves out of union fields). Everything
that a normal Rust analysis can produce must lose its `NoCell` premise.

Classes used below:

- **(E1)** specific-type exception: atomics, `PCell` operations, intrinsics on concrete types.
- **(E2)** bonus rule: an operation with no counterpart in Rust's analysis (moves out of union
  fields, validation or reinterpretation of union fields, drops below union fields, …).
- **(F)** must fix: a normal Rust analysis can need it, e.g. in a function generic over `T`.
- **(F-dep)** not a cell condition itself, but it can only be met by a rule of class (F); it is
  fixed when that rule is.
- **(C)** covered: a companion rule without the premise exists and is public, so nothing is
  blocked.
- **(N)** no restriction in practice: the condition is faithful to Rust (e.g. `Copy` implies no
  `UnsafeCell`), or it can be derived from a premise that Rust's analysis requires anyway.

`syn_nozcell` / `NoZCell` ("no zero-sized cells") are counted as `NoCell`-style conditions:
for a type variable `T`, `syn_nozcell T` is as unprovable as `syn_nocell T`. Also,
`syn_nozcell` is `syn_nocell` for everything except cells and structs without a tail
(`src/lambda_verus/typing/bytes_comb.v:34`). So an enum, union or slice field that contains a
cell of any size fails it too, for example `Option<PCell<u32>>`.

## 1. Inventory and classification

The paths are relative to `src/lambda_verus/`. "Rules" means manifest rules whose statements
contain the condition directly, or through a printed definition.

### 1.1 Value-level instructions and instances

| # | item (file:line) | condition | Rust operation | class |
|---|---|---|---|---|
| 1 | `type_size_of_instr`, `type_align_of_instr` (typing/minirust_ops.v:979, :985) | `NoCell 𝔄` of the metadata value | `size_of_val`/`align_of_val` (`ComputeSize` from metadata) | N |
| 2 | `type_transmute_instr` (typing/minirust_ops.v:1048) | `NoCell 𝔄`, `NoCell 𝔅` | `transmute` | E1 |
| 3 | `type_store_own_ty_instr` (typing/value_ctx.v:630) | `NoCell 𝔄` | typed store `*b = v` into a box value | C |
| 4 | `type_mk_union_instr` (typing/union_val.v:18) | `NoCell (𝔄l !!ₗ i)` | `MkUnion` (`U { f: v }`) | C |
| 5 | `type_pcell_store_sc_instr` (typing/pcell.v:815) | `NoCell 𝔄` | atomic store into a `PCell` | E1 |
| 6 | `type_pcell_mcas_instr` (typing/pcell.v:875) | `NoCell 𝔄` | compare-and-swap | E1 |
| 7 | `Copy` (`copy_nocell`, typing/type.v:1802), `list_copy_nocell` (:1818), `struct_copy`, `enum_copy`, `union_copy` (typing/union.v:217) | `Copy ty → NoCell 𝔄` | `Copy` bounds, copies | N |
| 8 | `mod_ty_copy` (typing/mod_ty.v:51), `fix_copy` (typing/fixpoint.v:341) | `NoCell` of the target or fixpoint index | `Copy` of a modified or recursive type | N (borderline) |
| 9 | `union_nocell` (typing/union.v:300), `NoCell`/`NoCellL` (typing/type.v:866, :870), `syn_nocell` (prophecy/syn_type.v:1111), `uothers_nocell`/`uall_nocell` (prophecy/syn_type.v:3173, :3176) | definitions | — | classified through their users |

Justifications:

1. **N.** The argument is the metadata value: `()`, a `usize` length or a vtable pointer. These
   types never contain cells; `size_of::<T>()` for a generic `T` uses the metadata `()`
   (`type_size_of_sized_instr`). Optional: the premise could be dropped by reading the value
   with `wp_val` without `ty_val`.
2. **E1.** rustc rejects `transmute` between dependently-sized (generic) types, so this
   intrinsic is applied only to concrete types. Transmutes such as `Cell<u32> → u32` are legal
   Rust but rare. Borderline only if the user wants cell transmutes.
3. **C.** `type_write_place_instr` (typing/place_write.v:722) after `tctx_own_to_oplace`
   writes values with cells into a box (`pctx_wty_keep`; `PctxUExcl` is trivially true at
   `POwn n PHole`). This rule is a value-level shortcut with canonical bytes (`syn_venc`).
4. **C.** `type_mk_union_cell_instr` (typing/union_val.v:44, in the manifest) builds the same
   value for any field type; only the spec differs (`ucanon_f` instead of `ucanon`).
5. and 6. **E1**, as stated by the user. Non-atomic generic writes of `PCell` contents go
   through `type_pcell_borrow_mut_instr` and the generic place rules, which have no `NoCell`.
7. **N.** This is faithful to Rust: `UnsafeCell<T>: !Copy`, so a `Copy` type has no cell in its
   value. A generic `T: Copy` gives `NoCell` through the `copy_nocell` hint.
8. **N, borderline.** `<{f;fⁱ}> ty` and `fix_ty` are VerusBelt's own type constructors and not
   Rust types. For a generic iso target `𝔅` the premise is unprovable. It could be derived from
   `Copy ty` if the iso preserved `syn_nocell`. Low priority.

### 1.2 Moves, forgets and drops below union fields

| # | item (file:line) | condition | Rust operation | class |
|---|---|---|---|---|
| 10 | `type_move_place_instr` (typing/place_own.v:1114) | `PctxMoveOk K` = `PctxMoveNoCell K ∨ PctxUExcl K` (:341, :328) | move out of a place; restricted only below a union field (`pctx_xseen K`) | E2 |
| 11 | `type_memcpy_move_place_instr` (typing/place_memcpy.v:267) | `PctxMoveNoCell K` | byte move | E2 |
| 12 | `type_forget_place_instr` (typing/place_forget.v:72) | `PctxMoveNoCell K` | ghost forget of a moved-out part | E2 |
| 13 | `unblock_tctx_oplace_drop` (typing/place_own.v:936), `type_borrow_droppable_place_instr` (typing/uniq_drop.v:234), `type_borrow_droppable_box_instr` (:344) | `PctxUExcl K` | drop elaboration (droppable borrows) | E2 |
| 14 | `PctxNoExclBlockedUnderUnion` (typing/place_sum_any.v:43) on `tctx_oplace_sum_sumany`, `type_sum_sumany_oplace_instr`, `tctx_incl_oplace_sumany_elim`, `tctx_oplace_sumany_map`, `tctx_oplace_sumany_sum`, `unblock_tctx_oplace_sumany`, `type_sum_sumany_vplace_instr`, `type_sum_sumany_vplace_skips_instr`, `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`, `type_case_vplace_sumany_deep` | exclusive bytes empty below a union field | enums at any variant (moves out of payloads) | E2 (not a cell condition) |
| 15 | `tctx_oplace_change_fhole` (typing/place_fat.v:1582) | `pctx_xseen K = false` | fat holes | N (not a cell condition) |

Justifications:

- 10 to 12: these premises are trivially true unless the hole lies below an unfolded union
  field (`pctx_xseen K`, typing/pctx_acc.v:1508). Moves out of union fields are the user's own
  example of a bonus rule. An optional consistency step would give rules 11 and 12 the
  `PctxMoveOk` disjunct of rule 10.
- 13: Rust never drops union fields (they are `Copy` or `ManuallyDrop`), so drop elaboration
  never runs below a union field.
- 14: these conditions concern exclusive bytes, not cells, and are true without a union step.
  Below a union field they arise only for moves out of enum payloads in union fields.
- 15: Rust union fields are sized, so a fat hole below a union field arises only through a box,
  and then `pctx_xseen` is false.

### 1.3 Union fields: (U), (I), (V), writes

| # | item (file:line) | condition | Rust operation | class |
|---|---|---|---|---|
| 16 | `type_unfold_vplace_union_instr` (U) (typing/place_union.v:464) | `uapart UL 𝔄l vm` (typing/ltype.v:2219): a valid field whose type may have cells (`¬ syn_nocell`) is apart from the other valid fields | accessing a field (unfold) | E2 (borderline) |
| 17 | `type_union_invalidate_vplace_instr` (I) (typing/place_union.v:607) | `NoCell (𝔄l !!ₗ j)` | none directly: bridges "a field write or borrow makes the other fields invalid" | **F** |
| 18 | `type_union_invalidate_leaf_vplace_instr` (IL) (:684) | `NoCell (𝔄l !!ₗ j)` | same | **F** |
| 19 | `type_union_invalidate_node_vplace_instr` (:1231) | `NoCell (𝔄l !!ₗ j)` | same, at a node | **F** |
| 20 | `type_union_validate_leaf_vplace_instr` (V) (:830) | `NoCell (𝔄l !!ₗ j)` | reading a field other than the one written (reinterpretation) | E2 |
| 21 | `type_write_union_field_instr` (:1284) | spec precondition `uothers_nocell i` | `u.f = v` (safe Rust) | **F** |
| 22 | `type_write_union_empty_instr` (W0) (:1452) | spec precondition `uothers_nocell i` | `u.f = v` on an unfolded union | **F** |
| 23 | `union_fok` (prophecy/syn_type.v:1024), `frepr` union case (lang/fvalue.v:182), `ucfields` (prophecy/pbrel.v:90), `union_meta` (prophecy/syn_type.v:930) | value layer: cell entries apart (whole field ranges) from the other valid entries; `!Freeze` union metadata | — | E2 (D14) / N |

Justifications:

- **16 (E2, borderline).** With one valid field, or with zero-sized fields, `uapart` is
  trivially true. Two overlapping valid fields arise only through (V) (E2) or from an incoming
  union value whose pattern is unknown. In the second case the cell-free fields can be
  invalidated first by (I)/(IL), and fields that may have cells cannot (this is item 17).
  So `uapart` itself is not the obstacle: with items 17–19 fixed, every pattern can be brought
  to one valid field that may have cells. Fixing `uapart` (option 2) is optional.
- **17–19 (F).** Rust's borrowck has no notion of a valid field. After `u.a = x` with
  `a: ManuallyDrop<T>`, the analysis accepts `&mut u.b`, `u.b = 5` and `&mut u.a.0`
  (borrowck runs on unsafe code too). In VerusBelt those need `PctxUExcl` at `b` (no valid
  sibling), so `a` must first be invalidated, and (I)/(IL) refuse a field whose type may have
  cells. This is P2 (union-counting-handover.md decisions 4–6).
- **20 (E2).** Validation creates a value of field `j` from bytes written through another field.
  Rust's analysis has no such step: it is an unsafe reinterpretation. For a cell type it would
  create a cell from plain bytes, which has no meaning in the model (cells are ghost-identified
  groups). A generic `T` field is read after it was written or built as that field
  (`MaybeUninit::assume_init`), which needs no (V).
- **21, 22 (F).** The write keeps only field `i` valid (`ponly i`), so it implicitly
  invalidates the other valid entries, and the precondition requires them to be cell-free. Writing a
  union field is safe Rust. `union U<T> { a: ManuallyDrop<T>, b: u32 }` with
  `u.a = ManuallyDrop::new(t); u.b = 5;` is rejected for a generic `T`. This is the same
  obstacle as items 17–19. The `PctxUExcl K` premise of these rules is (F-dep) for nested
  unions (rows 24–25).
- **23.** The value-layer apartness (D14) only matters with several overlapping valid fields,
  that is after (V): E2. The other definitions describe the semantics and impose nothing on
  rules: N.

### 1.4 Exclusivity of union fields (`PctxUExcl`) in the generic place rules

| # | item (file:line) | condition | users (manifest) | class |
|---|---|---|---|---|
| 24 | `pctx_wty` case `pctx_wty_keep` (typing/place_write.v:66) | `PctxUExcl K` (typing/lpath.v:4684) | `type_write_place_instr` (place_write.v:722), `type_memcpy_copy_place_instr` (place_memcpy.v:159), `type_memcpy_move_place_instr` (place_memcpy.v:267) | F-dep |
| 25 | `pctx_uniq_bor_ok` (typing/place_puniq.v:2079) | `pctx_uexcl K` | `type_borrow_place_instr` (place_puniq.v:2173), `type_two_phase_borrow_place_instr` (place_two_phase.v:499), `type_borrow_proj_instr` (place_proj_rules.v:498), `type_borrow_proj_root_instr` (:462) | F-dep |
| 26 | `type_write_proj_instr` (typing/place_proj_rules.v:204) | `PctxUExcl K` | — | F-dep |

`PctxUExcl` is true on every path without a union field step. Below a union field it requires
the siblings to be invalid. That is reachable by (I)/(IL) for cell-free siblings, and is
unreachable for siblings whose types may have cells until items 17–19 are fixed. Rustc treats
all fields of a union as overlapping, so it needs no such step: any exclusivity condition that
can be established by ghost steps is fine.

### 1.5 Zero-sized cells (`syn_nozcell`) in shares, views and projections

| # | item (file:line) | condition | users (manifest) | Rust operation | class |
|---|---|---|---|---|---|
| 27 | `lty_shrinb` (typing/lty_wf.v:184), with `ltys_tshrin` (:177), `lty_enozcell` (:172) | `forallb syn_nozcell` of the fields of a struct without a tail; `syn_nozcell` of the payload (`SumLty`), of the slice elements of a box (`OwnPtrLty`) and of the element type (`AsSliceLty`); tail structs: heads and elements | `lty_shrin`/`lty_ushrin` → `lty_sleaf` (place_share.v:198), `lty_shrok` (place_share.v:83), `lty_rleaf` (place_res_ops.v:1615), `lty_scomp`, `lty_wfg`: `type_share_place_instr` (place_fat.v:1200), `type_share_place_comp_instr` (place_share_comp.v:2669), `type_share_proj_instr` (place_proj_rules.v:637), `type_read_place_instr`, `type_read_proj_instr` | `&s` while `&s.a` is alive; `&x` inside `match &x { Some(ref a) => … }`; `&s` for `s: Box<[T]>` with shared elements | **F** |
| 28 | `lty_shrinb` `UnionLty` case | `syn_nozcell` of the valid fields | as 27 | `&u` while `&u.f` is alive | **F-u** |
| 29 | `lty_wfg` (typing/lty_wf.v:312), `ShrBlocked` case | `syn_nozcell ℭ` of the elements of a shared-blocked slice place | every rule with `lty_wf_to` that builds such a place | a slice shared as a whole with parts shared | **F** |
| 30 | `lty_scomp` (typing/place_share_comp.v:2653), `scomp_slice` | `syn_nozcell 𝔅` | `type_share_place_comp_instr` | `&s[..]`/`&*b` of a slice place with parts shared | **F** |
| 31 | `lty_vcleaf` (typing/place_res_ops.v:1789): `vcleaf_struct`, `vcleaf_asslice`, `vcleaf_sbox`, `vcleaf_sum` | `syn_nozcell` | `pctx_vcsleaf` → `pctx_sleaf` → `type_share_place_instr` (views of resolved `&mut`) | sharing a compound place in the view of a resolved `&mut` | **F** |
| 32 | `lty_vcleaf` `ultys_vcleaf` (`uvcleafs_some`), `lty_vcl` (typing/lty_wf.v:153) `UnionLty` case | `syn_nocell` of the valid fields (plus `lty_vknown`) | the same, `lty_shrinb` `ResUniqLty` case | sharing or reading a union as a whole in a view while a field is shared | **F-u** |
| 33 | `lty_vin` (typing/ltype.v:988) `AsArrayLty` case | `syn_nozcell 𝔄'` | `type_change_vplace_shr_gen_instr` (slice_uniq_place.v:439), `type_change_vplace_shr_ctx_instr` (place_proj_cases.v:1126), `tctx_vplace_shr_change_gen` (place_slice.v:359), `tctx_shr_to_view` (place_shrblk_conv.v:359) | slice patterns or `&[T] → &[T; k]` on shared slices | **F** |
| 34 | `proj_ctx` (typing/place_proj_base.v:256) `pj_subslice_array` | `syn_nozcell 𝔄` | every projection rule (`proj_unf`, `proj_rd`, `type_read_proj_instr`, `type_share_proj_instr`, `type_borrow_proj_instr`, …) at a subslice-to-array step | slice patterns `[a, rest @ .., z]` on arrays | **F** |
| 35 | `type_shrblk_unfold_struct_instr` (typing/place_shrblk_conv.v:233) | `forallb syn_nozcell 𝔄l` | — | `&s.a` after `&s` (unfold of a struct shared as a whole) | **F** |
| 36 | `type_shrblk_unfold_array_instr` (typing/place_shrblk_conv.v:297) | `syn_nozcell` of the elements | — | `&a[i]` after `&a` | **F** |
| 37 | `lty_crleaf` (typing/place_res_ops.v:1553): `crleaf_struct`, `crleaf_asslice`, `ucrleafs_some` | `syn_nozcell` beside `Copy` premises | `lty_rleaf_comp` → `type_read_place_instr` | copying a compound place out as a whole | N |

Justifications:

- **27, 29–31, 33–36 (F).** Sharing a compound place as a whole while some of its parts are
  already shared, unfolding a shared place again, and slice patterns are ordinary borrowck
  situations for `struct S<T> { a: T, b: u32 }`, `Option<T>`, `[T]`, `Box<[T]>` and `[T; n]`.
  A generic `T` fails `syn_nozcell`. A concrete field such as `Option<PCell<u32>>` fails too,
  because of the `syn_nocell` fallback.
- **28, 32 (F-u, borderline).** The same situation for unfolded unions:
  `let r = unsafe { &u.value }; let s = &u;` with `u: MaybeUninit<T>`. Borrowck accepts it.
  It needs a union with cells (or a generic field) that is unfolded with a shared field, which
  is rarer than the struct case. Decision C below.
- **37 (N).** Each leaf of a readable compound place is `Copy` (`crleaf_ofty`, `crleaf_shrblk`;
  `crleaf_union` takes `ListCopy`), so `NoCell` and then `NoZCell` follow (`copy_nocell`,
  `nocell_nozcell`). A read requires `Copy` in Rust as well. The premises are redundant and
  could be deleted (derived inside the rule).

### 1.6 Counts

| class | rows | rules |
|---|---|---|
| E1 | 3 (2, 5, 6) | 3 |
| E2 | 8 (10–14, 16, 20, 23) | 3 moves/forgets, 3 drop rules, 11 `PctxNoExclBlockedUnderUnion` rules, (U), (V); `union_fok` (definition) |
| C | 2 (3, 4) | 2 |
| N | 6 (1, 7, 8, 9, 15, 37) | `type_size_of_instr`/`type_align_of_instr`, the `Copy` instances, `tctx_oplace_change_fhole`, `lty_crleaf` |
| **F** | **5 union rules** (17–19, 21, 22) and **8 `syn_nozcell` items** (27, 29–31, 33–36) | (I), (IL), node (I), the union field write, (W0); `lty_shrinb`/`ltys_tshrin`/`lty_enozcell`, `lty_wfg`, `lty_scomp`, `lty_vcleaf`, `lty_vin`, `proj_ctx`, `type_shrblk_unfold_struct_instr`, `type_shrblk_unfold_array_instr` (through the definitions: all the share, view, projection and shared-unfold rules) |
| F-u | 2 (28, 32) | the union cases of `lty_shrinb`, `lty_vcleaf`, `lty_vcl` |
| F-dep | 3 (24–26) | 8 rules with `PctxUExcl` through `pctx_wty_keep`, `pctx_uniq_bor_ok`, `type_write_proj_instr` |

## 2. The (F) items: obstacles and fixes

### 2.1 Group A: zero-sized cells (rows 27, 29–31, 33–37; 28 partly)

**Why the premise is there.** A share of a compound place whose parts are shared combines the
guards of the frozen bytes of disjoint ranges into one guard (typing/bytes_comb.v,
`mown_and`, `guards_mfp_sep`, `bytes_grd_struct`; design_docs/compound-read-share.md §5.8).
The move right of a cell is an element `MCell g l` of the byte camera, at the key of the cell
id. `mown_and` turns a conjunction into a separating conjunction when the elements are at
disjoint locations (`mfp`: an element at a set of locations). A cell of size 0 has no byte:
two zero-sized cells can be at the same location, at the end of one range and the start of the
next, and nothing in a guard shows that their ids differ. `syn_nozcell_mcells` gives
"every cell of the value has nonzero size". It is proved for cells and for structs without a
tail, and falls back to `syn_nocell` for every other constructor (enums, unions, tail
structs). This is why `syn_nozcell` is not structural.

**Candidate fixes.**

- **A1: zero-sized cells own no element of the byte camera.** A ZST cell has no byte to
  protect, so its frozen bytes need no move right: `gcells` and `mcells` skip groups of size 0,
  and the uniqueness of the cell id is kept elsewhere (the cell's registry entry, or the
  `PointsTo` permission). Then `syn_nozcell_mcells` holds for all types and `syn_nozcell` is
  deleted everywhere. Risk: the move right may also be what makes a typed move or `gcont_open`
  of a ZST cell sound (no duplication of the cell value). Spike first. Estimate: 1 day of spike
  and 3–5 days of work (gcont.v, gmb_cells.v, bytes_comb.v, bytes_exact.v); medium-high risk.
- **A2: record the distinctness of cell ids as a pure fact of frozen values.** When a place is
  frozen (shared-blocked), its value is fixed. While it is owned, the ids of its cells are
  distinct (`gcells` is exclusive). Recording `NoDup (fv_cells fv)` (or the disjointness of the
  cell ids of the fields) as a persistent fact next to the frozen bytes lets
  `mown_and`/`mfp` work over locations ∪ ids (cell elements disjoint by id instead of
  location). `syn_nozcell` is then replaced by a fact the rules derive themselves. The camera
  is unchanged. Estimate: 1 day of spike (shared with A1) and 3–5 days; medium risk.
- **A3 (fallback, partial): make `syn_nozcell` structural** (recurse through enums at a
  variant, union fields and slice elements instead of falling back to `syn_nocell`). This helps
  concrete types with nonzero cells (`Option<PCell<u32>>`) but **not** a generic `T`. Estimate:
  1–2 days. Not a fix for the user's goal by itself.
- **A4 (not recommended):** forbid zero-sized `PCell`s (`wf_lm` requires size ≠ 0). This moves
  the restriction to `PCell::new` for a generic `T`, which is common in Verus code.

Recommendation: a joint 1-day spike of A1/A2 (which lemma of gcont/gcells/val_cells needs the
move right of a ZST cell), then A2 if A1 breaks moves. The statement changes are only premise
deletions: the `syn_nozcell` conjuncts of rows 27, 29–31, 33–37, and with them `lty_enozcell`,
`ltys_tshrin`'s element conditions and `NoZCell`. Rows 28 and 32 lose their `syn_nozcell`
part too, but 32 also has `syn_nocell` (§2.3).

### 2.2 Group B: invalidating and overwriting cell fields of unions (rows 17–22, F-dep 24–26)

**Why the premise is there** (union-counting-handover.md decisions 4–5). Invalidating a field
`j` with cells forgets its cells (D8 (A)): the label bytes become plain bytes `fb`
(`ufield_forget`). In `Owned` mode the hole's byte tree is recorded above it (box nodes,
`pctx_obgown`; the chunks of the unions on the path), and the conversion `vplace_conv` allows
only the same tree bytes. So (I)/(IL) at the approved value is false as soon as `fb` differs
from the old labels. Changing the record is the closer at `ob = Some fb`, which needs
`PctxUExcl K`, as U-6/(W0) do. In `Uniq` mode at the whole referent this works. The field
write's `uothers_nocell` has the same cause: it invalidates the other valid entries without
forgetting their cells.

**Candidate fixes** (from decisions 4–5, re-evaluated for the generic-`T` goal):

- **B-a (recommended): companion rules (I-c), (IL-c), node (I-c) for any field, with
  `PctxUExcl K`** and the U-6 spec shape
  `∀ fb, ufield_forget UL 𝔄l j rc fb → post (pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l rc j fb, pset os j None)) (union_offset UL 𝔄l j) fb, x.2)`.
  The existing (I)/(IL) rules stay as they are (cell-free fields, any `K`, today's spec). No
  statement changes. 1–2 days.
- **B-w: drop `uothers_nocell` from U-6/(W0).** The write forgets the cells of the other valid
  entries, using the same lemma as B-a: `PctxUExcl K` is already a premise. The written
  field `i` is usually not valid before the write, so a cell-bearing valid entry `j` may
  overlap it. In `MaybeUninit`-like layouts it does: `a: ManuallyDrop<T>` at `[0,8)`,
  `b: u32` at `[0,4)`. The labels of `j` inside field `i` are overwritten by `fb`. The labels
  outside it become forgotten plain bytes, which the spec quantifies over. The record update
  (`pctx_bset`) then covers the ranges of `i` and of the forgotten entries, not only
  `(union_offset i, fb)`. This is a public spec change, a weakening of the precondition with a
  more general postcondition.
  2–3 days on top of B-a. Without B-w, the workaround is (I-c) of every cell-bearing sibling
  before the write, which B-a provides, so B-w is a convenience. Decision B2.
- **B-d / D15: byte-level exclusivity `PctxUExclB`** (union-counting.md §2.3, §5.8 N5, D6 (b),
  D15). Below a union field with valid siblings (nested unions), B-a's companion and every
  F-dep rule need `PctxUExcl`, which may be unavailable when a sibling is a cell-bearing field:
  that sibling can only be invalidated by (I-c), which needs `PctxUExcl` one level up, so the
  outermost level must already be exclusive. A cell-carrying field is always apart from its
  siblings, so a byte-level premise always holds next to it. 2–3 days (a byte-level
  `hole_ucond` in pctx_tree.v), and it is more permissive than Rust. Needed only for nested
  unions with cells where an outer sibling is valid. In Rust such unions are
  `ManuallyDrop<Inner<T>>` fields of unions, which is rare. Decision B3.
- **B-e (not recommended): orphan labels** (decision 5). It keeps the labels of an invalidated
  cell field, so no `PctxUExcl` is needed. It costs 4–7 days, carries high risk, redoes the
  union value layer and changes the specs of U-6/(W0).

With B-a (and B-w), every pattern of a union can be brought to "only the field to access is
valid" under `PctxUExcl`. The F-dep rules 24–26 then work for generic field types at the
outermost union level, which covers `MaybeUninit<T>` and the user-level union examples.

### 2.3 Group F-u: unions shared as a whole with cell fields (rows 28, 32)

**Why.** The exact shared view of an unfolded union (`lty_vcl`, `ultys_vcleaf`; D17) is its
chunks with the shared values of its valid fields. It needs known plain bytes (`lty_vknown`)
and no labels in the valid fields: cell labels have no plain bytes to agree on. The
`syn_nozcell` part (row 28) is Group A's obstacle.

**Fix.** After Group A, give cell fields their frozen-bytes guard (the `gcells` part, as for
structs) in `share_view_union` and the view lemmas of `ultys_vcleaf`. The chunks agree at the
label positions by `gfbytes`. `syn_nocell` is then replaced by `lty_vknown` of the plain part.
Estimate: 2–3 days after Group A, medium risk. Alternative: classify rows 28 and 32 as bonus
(rustc accepts `&u` with `&u.f` alive, but VerusBelt's whole-union exact share is already
beyond what is needed to type most union code). Decision C.

### 2.4 Optional (E2/N/C) clean-ups

- **O1:** delete the `syn_nozcell` premises of `lty_crleaf` (row 37), derived from `Copy`.
  0.5 day. This is subsumed by Group A if A1 or A2 lands.
- **O2:** `PctxMoveOk` (`PctxMoveNoCell ∨ PctxUExcl`) instead of `PctxMoveNoCell` on
  `type_memcpy_move_place_instr` and `type_forget_place_instr` (rows 11, 12), for consistency
  with the move. 0.5–1 day.
- **O3:** `uapart` option 2 (decision 68): apartness only for the valid entries that actually
  contain cells (a spec precondition on the value instead of `syn_nocell` of the type). It helps
  concrete types such as `Option<PCell<_>>` at `None` and does nothing for a generic `T`.
  1–2 days.
- **O4:** D14 (`union_fok` apartness only for label bytes, union-counting.md §5.8 N7). This
  allows a valid cell-free field overlapping the plain part of a cell-carrying field, which is
  reachable only through (V). 2–4 days. Not recommended.
- **O5:** delete or generalize the covered rules: `type_mk_union_instr` (into
  `type_mk_union_cell_instr`), and the `NoCell` premise of `type_store_own_ty_instr` (rows 3,
  4). Keeping both is harmless.

## 3. Proposed plan

Work on a dedicated branch from `origin/main`, with one merge at the end. Each stage ends with
`make -j16 vos && make -j16 vok` clean. The last stage adds a full `make clean && make -j16`,
`make interface` and `make interface-axioms`.

| stage | content | estimate | depends on |
|---|---|---|---|
| S0 | Generic smoke examples written first (expected to fail today, kept as targets): `struct S<T> { a: T, b: u32 }` shared as a whole while `&s.a` is alive and unfolded again after `&s`; `Option<T>` shared inside a match; a slice pattern on `[T; n]` and on `&[T]`; `union U<T> { a: ManuallyDrop<T>, b: u32 }` with `u.a = …; u.b = 5`, `u.a = …; &mut u.b` and invalidate-then-borrow; `MaybeUninit<T>` write/overwrite | 1 day | — |
| S1 | Group A spike (A1 vs A2) and a report: which lemmas need the move right of a ZST cell | 1 day | — |
| S2 | Group A implementation (A2 or A1): `syn_nozcell_mcells` for all types, delete the `syn_nozcell` premises (rows 27, 29–31, 33–37; `NoZCell`, `lty_enozcell` removed or made trivial) | 3–5 days | S1, decision A |
| S3 | Group B: companion (I-c)/(IL-c)/node (I-c) with `PctxUExcl` (B-a) | 1–2 days | — (independent of S2) |
| S4 | B-w: drop `uothers_nocell` from U-6/(W0) (spec change) | 2–3 days | S3, decision B2 |
| S5 | optional: D15 `PctxUExclB` | 2–3 days | S3, decision B3 |
| S6 | optional: F-u (union whole-shares with cell fields) | 2–3 days | S2, decision C |
| S7 | optional clean-ups O1–O5 as decided | 0.5–4 days | decision D |
| S8 | full build, interface regeneration, axioms, interface diff, handover | 0.5–1 day | all |

The minimum that meets the goal (S0–S4, S8) takes about 9–13 days. The optional stages add up
to about 5–10 more. S3–S4 can run before S1–S2 if the union items are more urgent.

## 4. Decisions for the user

- **A. Zero-sized cells.** Approve the spike S1, then either A1 (ZST cells own no camera
  element) or A2 (pure distinctness of cell ids recorded with frozen values), with A3
  (structural `syn_nozcell`, which keeps a premise) as the fallback if both fail. Also confirm
  that `NoZCell`/`syn_nozcell` counts as a `NoCell` premise for the goal (this audit assumes it
  does).
- **B1. Invalidating cell fields (P2):** B-a (companion rules with `PctxUExcl`, recommended) or
  B-e (orphan labels).
- **B2.** B-w: drop `uothers_nocell` from the union field write and (W0) (a spec change), or
  keep it and rely on (I-c) before the write.
- **B3.** D15 (`PctxUExclB`) now or on demand (nested unions with cells below a valid outer
  sibling).
- **C. Unions shared as a whole with cell fields** (rows 28, 32): (F, stage S6) or bonus.
- **D. Optional clean-ups** O1–O5: which ones (recommend O1 if Group A is not done, O2; skip O3,
  O4; O5 at will).
- **E. Borderline classifications** to confirm:
  - (U)'s `uapart` (row 16) as E2;
  - (V) (row 20) as E2;
  - drops below union fields (row 13) as E2;
  - `type_transmute_instr` (row 2) as E1;
  - `mod_ty_copy`/`fix_copy` (row 8) as N;
  - `type_size_of_instr`/`type_align_of_instr` (row 1) as N.
