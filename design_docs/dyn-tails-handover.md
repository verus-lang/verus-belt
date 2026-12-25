# Dyn tails (option (a)): handover

Branch `dyn-tails` (from `main` b61c1700). Goal: structs whose unsized tail is a trait object
(`struct S { x: u32, y: dyn Tr }`, `Box<S>`, `&S`, `&mut S`), with the offset of the tail
computed from the metadata as in MiniRust. Background: `vtables-handover.md`, sections "Dyn
tails: blocked on a design choice" and "Dyn tails, option (a): plan and estimate
(2026-12-15)"; `vtables.md` §11 (decisions of 2026-12-14 and 2026-12-15).

Approved (user): option (a), value-dependent tail offsets (the metadata through the bytes
layer, the struct types and the place layer; `AlignOfOp` at run time), owned roots first, then
the other place kinds. Approved printed change: a metadata argument on `struct_goffset`,
`struct_goffsets`, `tstruct_goffsets`, `pctx_hole_offset`, `drop_boxes` (values unchanged without
trait objects). Removing the stage-2 "no dyn tails" restriction of `lm_wf` is a weakening.

## Status

| stage | status |
|---|---|
| 0 re-check of the plan against `main` b61c1700 | done (this file); decisions T1–T5 taken (user, 2026-12-24) |
| 1 language (`PETail`) | done: `PETail hend ls p`, `tail_offset` (the `align_up` by `IntOp` on `usize`), `pe_tok`, the `pe_wp` case, closedness, substitution, `wp_tail_offset`, `wp_pe_place` (`typing/place_expr.v`); `vos` + `vok` green |
| 2 bytes layer, struct types, undo the restriction | 2a done: the metadata argument on `tstruct_goffsets`, `struct_goffsets`, `struct_goffset` (last argument), `tail_align`, its laws; every use site passes `PMThin` (the restriction keeps every offset at its static value), `vos` + `vok` green. 2b (undo the restriction) moved to the end of stage 3, see "Stage 2: what it contains" |
| 2b undo the restriction | on `dyn-tails-wip`: the restriction is removed and the facts that held by contradiction are reproved; decision T8 (user, 2026-12-26: option (a)) implemented and repaired, `make -j16 vos && make -j16 vok` green (2026-12-26), see "Decision T8 (a): state of the repair" |
| 3 place layer | done for the owned roots and the program side (`PETail` in `pctx_place`, T3 (a) `drop_boxes lt e em`, `lty_omem` at its metadata, T7 (a′) extended), `vos` + `vok` green with the restriction of `lm_wf` (facts at trait-object tails by contradiction: `tail_step_tok`, `tail_vfacts_field`, `tail_mstep`); see "State on 2026-12-25, evening". Next: 2b, then the other roots |
| 3′ the other roots | checked (2026-12-26): the pointer steps `PUniq`, `PShr`, `PResUniq` go through the same `pctx_bptrs` / `pctx_sguards` / `tail_vfacts` facts as `POwn`; no static tail offset left below them (the remaining `PMThin` offsets are those of sized structs, `lty_excl` / `pctx_excl` below unions (T4), `pctx_hoffset` of `pctx_nend` contexts, and slice tails); the shared tail `&s.y` of `s: &S<dyn Tr>` needed `pctx_shr_bor_ok` for every unsized kind (a pure weakening), see "Stage 4" |
| 4 rules and examples | done on `dyn-tails` (see "Stage 4: what it contains") |
| 5 rename, merge of `origin/main`, closing | done (2026-12-26): rename as on `main` (see the rename notes below), `origin/main` 11f10baf merged (the conflicts were the renames of `main` on lines changed here; resolved with this branch's text, checked hunk by hunk to be renames only), closing checks green, see "Closing (2026-12-26)" |

## Stage 4: what it contains

- `typing/unsize_dyn.v` (new, T5 (a)): the class `UnsizeDyn Tr α mk tyc vw ty ty' f` (a value `x`
  of the sized `ty` is the value `f vtable dd x` of `ty'`, of metadata `PMVtable vtable (ty_mty tyc)`; its fancy
  value is that of `x` tagged with the metadata, as T8 (a); its ownership and sharing from those
  of `x` and the impl, `dyn_impl`), its instances `unsize_dyn_base` (`T` as `dyn Tr`, `dyn_of`)
  and `unsize_dyn_tail` (`S<T>` as `S<U>`, `plast_map`), the rules
  `type_unsize_dyn_gen_shr_instr` and `type_unsize_dyn_gen_own_instr`; the trait-object rules
  `type_unsize_dyn_shr_instr` / `type_unsize_dyn_own_instr` moved there from `dyn_rules.v` as their
  `unsize_dyn_base` instances (statements unchanged; `vbytes_grd_fval` moved with them);
  `type_size_of_val_shr_instr`, `type_align_of_val_shr_instr` (`size_of_val` / `align_of_val` of
  any unsized referent of a shared reference, by `wp_size_of_pm` / `wp_align_of_pm`).
- `typing/place_fat.v`: the shared tail below a shared reference for every unsized kind
  (`pctx_shr_bor_ok`: `MKLen` replaced by "not `MKThin`" in the `pctx_stail` disjunct; the
  shared-tail lemmas lose their `syn_kind 𝔅 = MKLen` premise and get the vtable of the hole from
  `vptr_ok_fat`); `tstruct_lplace` (notation: the place of a struct with an unsized tail, its fields
  as leaves), `tstruct_vtable_bown_l`, `fhole_conv_tstruct_vtable_unfold`, `lty_wfg_tstruct_lplace`,
  `tctx_unfold_oplace_tstruct_vtable` (the owned leaf of such a struct at a fat position unfolded into
  its fields; the tail at the offset of its value-dependent alignment).
- `typing/bytes_exact.v`: `vbytes_frz_tstruct_vtable` (the frozen bytes of a struct with an unsized
  tail and sized head fields: the head fields, the tail at `tstruct_toffset … (mty_align (syn_vmty
  tail))`, the padding at the metadata of the value).
- `typing/examples/dyn_tail.v`: `s_area` (`s.y.area()` for `s: &S<dyn Shape>`), `s_size_type`,
  `S_vsize_unsize`, `make` (`&S<u32> → &S<dyn Shape>`), `boxed` (`Box<S<u32>> → Box<S<dyn
  Shape>>` and its free), `boxed2` (nested tail `S2 { x: u32, y: T }`, `T { b: Box<i32>, z: dyn
  Shape }`), `drop2_type` (the drop of `Box<S2<dyn Shape>>` frees `d.y.b` at the offset of `y`
  from the vtable, then the block).
- `minirust-ops.md` rows (`ComputeSize` / `ComputeAlign`, `ConstructWidePointer`), manifest
  entries and `!assumptions` lines.

## MiniRust semantics

MiniRust's `eval_place` of `PlaceExpr::Field` (`spec/lang/step/expressions.md`) computes the
offset of the unsized tail of a `Tuple` from the metadata of the root pointer:

```rust
let tail_align = self.compute_align(tail_ty.layout::<M::T>(), root.ptr.metadata);
let offset = sized_head_layout.tail_offset(tail_align);
```

([MiniRust link, expressions.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md#L271-L299)).
`TupleHeadLayout::tail_offset` is `self.end.align_to(tail_align)` (without `packed_align`)
([MiniRust link, types.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md#L209-L214)),
and `compute_align` is `compute_size_and_align`, which reads the vtable of a trait object and
recurses into the tail of a nested `Tuple`
([MiniRust link, types.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md#L255-L277),
[MiniRust link, machine.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/machine.md#L389-L393)).
VerusBelt has all the pieces: `hl_tail_offset H ta = align_up (sl_size H) ta` (`sl_size` is
MiniRust's `end`), `AlignOfOp ls` (MiniRust's `ComputeAlign`, state-reading, with the
`LSTail` recursion into `LSDyn`), `lm_vmty` of `LMTail` (the value-dependent MiniRust type,
already at the dynamic alignment), and `PMVtable vtable m` carries the MiniRust type `m` of the
concrete value, so the tail offset is a pure function of the metadata
(`hl_tail_offset H (mty_align (lm_vmty tm pm))`).

## Re-check of the 2026-12-15 plan against `main` b61c1700

What changed since the plan, and its effect:

- **Places are MiniRust place expressions** (`typing/place_expr.v`): `pe_place_a` /
  `pe_place_p` evaluate to `[ptr; aligned]`, each dereference checks the alignment of its
  referent at run time (`pe_align`: `AlignOfOp ls` of the metadata for `LSDyn` / `LSTail`),
  and `pe_wp` has the obligation `pe_dok` of each dereference. `PEField offset k p` already
  keeps a wide metadata of kind `MKVtable` (`widen`); only its offset is static. Effect: the
  largest risk of the old plan is gone. The old plan expected the vtable to be missing at the
  evaluation of a place below unique borrows and shared references; today every dereference
  already owns `pm_vtable_own pm` of its referent (`vptr_okm`, discharged by `vptr_okm_dok` from
  `wp_align_of_meta`), and along a tail path the metadata of the tail is that of the nearest
  dereference above it (`PEField` of a wide kind keeps it). The run-time tail offset reuses
  `wp_align_of_meta` with the same persistent `pm_vtable_own`. No change to the nodes of
  `PUniq` / `PShr` (`uniq_node`, `shr` views) is needed.
- **`PLocal` / `POwn`**: locals are sized, so a dyn tail is only below a checked dereference
  (`POwn`, `PUniq`, `PShr`, `PResUniq`).
- **`MPtr (pt : ptr_type)`, `VWPtr`, `ConstructWideOp pt`**: `widen` already builds the wide
  pointer of kind `MKVtable` of a tail.
- **`check_value` at loads, the `ty_check` law, liveness premises**: no effect (an unsized
  value is never loaded; the tail offset adds no memory access).
- **P3 joins, the known-variant rules, ProphecyGhost, untyped `MemCopy`**: no effect (no
  offsets of struct tails).
- **New files that use the offsets**: `bmask_plug.v` (63 uses) and `pctx_retype.v` (31) are not
  in the old file list. Current counts (uses of `struct_goffset`, `struct_goffsets`,
  `tstruct_goffsets`, `tstruct_toffset`, `pctx_hole_offset`, `drop_boxes`, `PEField`): 40 files, the
  largest `pctx_tree.v` 96, `bmask_plug.v` 63, `place_resolve.v` 62, `lpath.v` 35,
  `pctx_retype.v` 31, `place_res_ops.v` 28, `pctx_acc.v` 23.
- **`pctx_hole_offset K x` and `pctx_thin_ptr K n x l` already take the value `x` of the
  root**: the metadata of a struct is `syn_pmeta` of its value, so these two need no new
  argument; only their bodies pass the metadata to `struct_goffset`.

## Updated plan

The tail offset with metadata (stage 2):
`tstruct_goffsets L 𝔄l pm` ends with `hl_tail_offset H (tail_align 𝔗 pm)`, where
`tail_align 𝔗 pm := if lm_hasdyn (syn_meta 𝔗) then mty_align (lm_vmty (syn_meta 𝔗) pm) else
syn_align 𝔗`. For a tail without a trait object this is the present offset by computation
(no rewriting in the existing proofs of slice tails), and at a valid metadata both branches
agree with MiniRust (`compute_align` of a slice is its static alignment). `struct_goffsets L u
𝔄l pm`, `struct_goffset L u 𝔄l pm j`, `tstruct_toffset` follow.

1. **Language** (1 day; `typing/place_expr.v`, `lpath.v` for the WP lemmas). A new place step
   for the tail of a struct whose tail layout has a trait object (decision T1), its programs
   (the pointer of the struct is evaluated, its metadata gives the alignment by `pe_align`, the
   offset is `align_up` of the end of the head, the metadata is kept), its `pe_wp` case (an
   obligation as `pe_dok`: the offset program evaluates to `hl_tail_offset H (mty_align
   (lm_vmty tm pm))`, discharged from `pm_vtable_own pm` by `wp_align_of_meta`), `pe_closed`,
   `pe_pclosed`, `pe_subst`, `wp_pe_place`.
2. **Bytes layer and struct types** (3–5 days; `lstate.v`, `bytes_layout.v`, `bytes_exact.v`,
   `pbrel_nodes.v`, `tstruct_ty.v`, `tstruct_fields.v`, `tstruct.v`, `uninit_lm.v`,
   `syn_type.v`, `minirust.v`). The metadata argument above (approved). Undo the stage-2
   restriction: `lm_wf`, `lm_wfb`, `lm_wfb_nc` (the `lm_hasdyn tm` conjunct), `gtail_meta`
   (`LMTail` for a tail with a trait object, not `LMInvalid MKVtable`). Then repair
   `syn_meta_tstruct`, `syn_vmty_tstruct`, `tstruct_valid_nodyn`, `ls_size_align_lm`, the
   ownership of `gstructₛ` values with a dyn tail (the tail at `tstruct_toffset L 𝔄l (mty_align
   m)` of the value's metadata), `ty_gho_pers_vtable` of the struct type (its `syn_vtables` already
   lists the tail's).
3. **Place layer** (2–3 weeks; `lpath.v`, `ltype.v`, `pctx_acc.v`, `pctx_tree.v`,
   `pctx_xacc.v`, `pctx_retype.v`, `bmask_plug.v`, `bown_obs.v`, `bown_frepr.v`,
   `place_fat.v`, `place_pshr.v`, `place_share_comp.v`, `place_res_view.v`,
   `place_res_ops.v`, `place_resolve.v`, `place_forget_gen.v`, `place_own.v`,
   `elaborated_drop.v`). `pctx_place` uses the new step for a dyn tail (T1); `pctx_thin_ptr`,
   `pctx_hole_offset`, `lty_omem`, `GPField` frames take the metadata of the struct value
   (`pctx_rpmeta` / `syn_pmeta`); the WP lemma of the place of a context (the evaluation of
   `pctx_place K r` to `pctx_thin_ptr K n x l`) keeps the `pm_vtable_own` of the nearest
   dereference along a tail path for the new step; `drop_boxes` (T3); `lty_excl` (T4). Owned
   roots first (`POwn`), then `PUniq`, `PShr`, `PResUniq` (same mechanism, no new node facts).
4. **Rules and examples** (3–5 days). `size_of_val` / `align_of_val` of a struct with a dyn
   tail (through `LMTail`; the rules exist for every metadata), unsizing a box / shared
   reference of a sized struct to `S<dyn Tr>` (T5), the method call on the tail field
   (`&s.y`, then `type_letcall_dyn_shr`), free of `Box<S<dyn Tr>>`; example
   `typing/examples/dyn_tail.v` with `struct S { x: u32, y: dyn Shape }`; `minirust-ops.md`
   rows; interface manifest entries.

Estimate: about 4 weeks of agent work (stage 3 is most of it), as in the 2026-12-15 plan, a
little less for the vtable facts (none needed) and a little more for `bmask_plug.v` and
`pctx_retype.v`.

## Decisions

Decided (user, 2026-12-24): T1 (a) with (i) (a new constructor `PETail`, the `align_up` through
the existing `IntOp` operators on `usize`); T2 as recorded; T3 (a) (a metadata expression
argument `em` on `drop_boxes`; the 6 printed drop and storage-dead rules get the extra
argument); T4 accepted as consequences of the approved change (classified "approved"); T5 (a)
(a new class and new rules). A tail that is directly `dyn Tr` is an opaque leaf that
`drop_boxes` never enters; `em` matters for nested struct tails that end in a trait object.

The options as presented:

**T1. The place step of a dyn tail** (printed: `place_expr`, `pe_kind`, `pe_place_a`,
`pe_place_p`, `pctx_place` get a new case; not in the approved list). A place expression with
a static offset cannot express MiniRust's tail offset; `pctx_place` has no value.
- **(a) Recommended.** A new constructor `PETail (hend: nat) (ls: lay_strategy) (k: meta_kind)
  (p: place_expr)`: MiniRust's `Field` of the unsized tail, at `hend` (the end of the head)
  rounded up to `compute_align ls` of the metadata of `p` (`pe_align`), keeping the metadata.
  `pctx_place` uses it for the last field of `GPField L true` when `lm_hasdyn (syn_meta 𝔄)`,
  and `PEField` as today otherwise. The existing cases of the five definitions are unchanged
  (new language only), and every existing place keeps its program.
- (b) Generalize the offset of `PEField` (`PEField (offset: field_offset) k p`, `field_offset := FOConst
  n | FOTail hend ls`): one constructor, but every printed `PEField (…)` (`pctx_place`, `edrop`)
  changes, and every proof that computes `PEField offset`.
- (c) Every unsized tail (slices too) through the run-time form, as MiniRust literally does:
  changes the programs of all slice-tail places and their proofs, for no difference in value.

The arithmetic of `align_up` at run time:
- **(i) Recommended.** With the existing integer operators on `usize` (`(hend + (a - 1)) /
  a * a`, `IntOp`): no change of the expression language (`a` is a power of two ≤ the size
  bound of a valid value, so no wrapping).
- (ii) A new pure operator `AlignUpOp`: a change of the printed `bin_op` / `bin_op_eval`
  without a MiniRust counterpart.

**T2. `tail_align`** (inside the approved definitions; recorded, no approval needed unless you
disagree): the static alignment `syn_align 𝔗` for a tail without a trait object, the
alignment of the value-dependent MiniRust type for a tail with one (above). This keeps every
existing offset by computation.

**T3. `drop_boxes`** (approved: "a metadata argument"; to confirm the form). `drop_boxes lt e`
builds a program, so its metadata must be a run-time value. A head field of a nested tail
(`S { x: u32, y: T }` with `T { b: Box<i32>, z: dyn Tr }`) is at a value-dependent offset.
- **(a) Recommended.** An expression argument `em` for the metadata of the place:
  `drop_boxes lt e em`; a field of a dyn tail is at `e +ₗ` the run-time tail offset (the
  program of T1 on `em`), a nested box passes `UnOp MetaOp` of its loaded pointer. The printed
  rules that use it get the extra argument: `type_storage_dead_instr`,
  `type_drop_oplace_instr`, `type_uninit_oplace_instr`, `type_drop_oplace_res_instr` (sized:
  any `em`, e.g. `#☠`), `type_drop_oplace_fat_instr`, `type_drop_oplace_fat_deep_instr`
  (`UnOp MetaOp p`). The programs are unchanged for places without a trait-object tail.
- (b) A static `ptr_meta` argument: not sound for a run-time metadata (the program would be
  correct only at one metadata), so not an option.
- (c) `drop_boxes` frees nothing below a dyn tail, and the drop rules require that a dyn tail
  hold no box node (`lty_mfreeb`): no printed signature change, but a restriction on place
  types below a dyn tail (against the principle of no conditions that exclude `dyn`).

**T4. Printed definitions whose bodies change as a consequence** (signatures unchanged;
values unchanged without trait objects; not literally in the approved list):
- `pctx_thin_ptr`, `pctx_hole_offset` (approved): the metadata of the struct value
  (`syn_pmeta`) passed to `struct_goffset`;
- `lty_excl` (no value): `struct_goffsets L u 𝔅l PMThin`; its value for a struct with a dyn tail
  is junk, which is harmless since `lty_excl` is only used below unions, whose fields are
  sized;
- `edrop` (sized structs only, `struct_goffset L false …`): the argument `PMThin` (any metadata
  gives the same value);
- `pctx_place` (T1).
Recommended: accept as consequences of the approved change (classified "approved" at the
closing).

**T5. Unsizing to a struct with a dyn tail** (stage 4). `Unsize` has `unsize_kind : syn_kind
𝔄' = MKLen` and the metadata `PMLen n`.
- **(a) Recommended.** A new class for the unsizing to a dyn tail (metadata `PMVtable vtable m`, the
  pin of the impl as `type_unsize_dyn_shr_instr`) and new rules for boxes and shared
  references: new items only.
- (b) Generalize `Unsize` to a metadata: a change of the printed class and of its rules.

Unchanged printed definitions (checked): `ls_size_align`, `hl_tail_offset`, `tail_sized_layout`,
`struct_hlay`, `syn_meta` (its body; `gtail_meta` changes), `lm_hasdyn`, `pe_addr`, `pe_ptr`,
`pe_align`, `pctx_vexpr`, `pctx_vptr`, `proj_place`, `pctx_bset`, `pctx_bget`, the statements
of the struct place rules (stated through `pctx_plug` / `pctx_vexpr`).

## Printed changes of the plan, classified

| item | change | class |
|---|---|---|
| `struct_goffset`, `struct_goffsets`, `tstruct_goffsets` | metadata argument | approved |
| `tail_align` | new definition (printed by the closure of `tstruct_goffsets`; T2) | new item |
| `pctx_hole_offset` | body passes the metadata of `x` (no new argument needed) | approved |
| `drop_boxes` and the 6 rules that use it | metadata expression argument (T3 (a)) | approved (T3 (a), 2026-12-24) |
| `meta_expr`, `field_addr_expr`, `tail_offset_of_align` | new definitions (printed by the closure of `drop_boxes`; `tail_offset` is `tail_offset_of_align` of `pe_align`, same program) | new items |
| `lm_wf`, `lm_wfb`, `lm_wfb_nc`, `gtail_meta`, `wf_lm`, `mk_wf_lm` | dyn tails allowed | pure weakening (the restriction removed) |
| `place_expr`, `pe_kind`, `pe_place_a`, `pe_place_p` | new constructor (T1 (a)) | approved (T1 (a), 2026-12-24) |
| `pctx_place` | new case for a dyn tail (T1 (a)) | approved (T1 (a), 2026-12-24) |
| `pctx_thin_ptr`, `lty_excl`, `edrop` | body passes a metadata (T4) | approved (T4, 2026-12-24) |
| unsizing to `S<dyn Tr>` | new class and rules (T5 (a)) | new items |
| examples, `size_of_val` of a dyn-tail struct | new | new items |
| `syn_fval` (`gstructₛ` case) | untagged fields, the struct tagged with its metadata | approved (T8 (a), 2026-12-26) |
| `struct_subtype`, `struct_eqtype` | `TCForall Sized` of both field lists | approved (Sized auto-approval) |
| `array_subtype` | `Sized 𝔄`, `Sized 𝔅` | approved (Sized auto-approval) |
| `examples/list.v` `list_subtype`, `list_eqtype` | `Sized 𝔄`, `Sized 𝔅` | approved (Sized auto-approval) |
| `val_cells` (`@decl`; body `gtransit`) | one more conjunct (no printed text) | internal |

## Stage 1: what it contains

`typing/place_expr.v`: the constructor `PETail hend ls p` (kind `MKVtable`); `tail_offset hend ls d`,
the program `hend + (a - hend mod a) mod a` (`IntOp IAdd/ISub/IRem` on `usize`) for the
alignment `a` computed by `pe_align ls d` (bound to `"t"`), which is `align_up hend a`; the
programs of `pe_place_a` (the pointer of `p` is evaluated, the address is its thin pointer
offset by `tail_offset`) and `pe_place_p` (`widen MKVtable` with the offset `tail_offset`); the `pe_wp`
case (`pe_wp true` of `p`: the metadata has kind `MKVtable`, and some `a` with `0 < a`,
`hend + a` in the range of `usize` and `pe_tok E ls l pm a`, the WP of `pe_align` evaluating to
`#a`; the place is at `l +ₗ align_up hend a` with the metadata `pm`); `pe_closed`,
`pe_pclosed`, `pe_subst`, `pe_place_subst`, `pe_wp_mono`, `pe_wp_fupd`, `wp_tail_offset`,
`wp_pe_place`. `pe_tok` is discharged from `pm_vtable_own pm` by `wp_align_of_meta` (`lpath.v`);
that lemma belongs to stage 3, with the use of `PETail` in `pctx_place`.

## Stage 2: what it contains

`typing/lstate.v`: `tail_align 𝔗 pm := if syn_kind 𝔗 is MKVtable then mty_align (lm_vmty (syn_meta
𝔗) pm) else syn_align 𝔗` (T2 with `syn_kind`); `tstruct_goffsets L 𝔄l pm`, `struct_goffsets L u 𝔄l
pm`. `typing/bytes_layout.v`: `struct_goffset L u 𝔄l pm j`; `tail_align_nodyn` (`syn_kind 𝔗 ≠
MKVtable`), `tail_align_hasdyn` (`lm_hasdyn (syn_meta 𝔗) = false`), `tail_align_slice`,
`tail_align_lm` (`tail_align 𝔗 pm = mty_align (lm_vmty (syn_meta 𝔗) pm)` for every `pm`),
`tail_align_vmty` (at `syn_pmeta y` it is `mty_align (syn_vmty y)`), `tstruct_goffsets_snoc`
(with `tail_align 𝔗 pm`), `struct_goffsets_sized` / `struct_goffset_sized` (`u = false`: any
metadata), `tstruct_goffsets_nodyn`, `struct_goffsets_nodyn`, `struct_goffset_nodyn` (a tail without a
vtable: any metadata), `length_struct_goffsets`, `struct_goffset_lookup` (with `pm`).
`tstruct_toffset L 𝔄l a` already takes the alignment and is unchanged. Manifest: `@print
tail_align` (closure of `tstruct_goffsets`).

Every use site (about 210, 29 files) passes `PMThin` for now: with the restriction of `lm_wf`
every struct tail has no vtable, so these are the static offsets (`tail_align_hasdyn` /
`tail_align_slice` where a proof needs `syn_align`). The proof repairs were local
(`tail_align_hasdyn //` from the `lm_hasdyn` premise or `tstruct_valid_nodyn`,
`?tail_align_slice` after `tstruct_goffsets_snoc` for slice tails, `PMThin` in
`length_struct_goffsets` uses). `lm_vmty_tstruct` (`place_resolve.v`) and `mem_bytes_gstruct`
state the offsets at `PMThin` (they are used with `lty_omem`, whose offsets are `PMThin`).

Why 2b (undo the restriction) is not in this checkpoint: a trial with the value metadata at
the definition sites (`prfn_bmask` at `syn_pmeta (prfn_wit r)`, `struct_node` /
`struct_bnodeb` / `view_struct` at `prfn_pmeta r`, `pctx_thin_ptr`, `pctx_hole_offset`,
`pctx_ptrs`, `pctx_bptrs`, `pctx_obgownb`, `pctx_sguards` at `syn_pmeta x`, `lty_omem` at its
`pm`) broke proofs that relate the offsets of a refinement to those of a value
(`bmask_plug.v`, `pctx_tree.v`, `pctx_retype.v`, `pctx_xacc.v` `pctx_hole_offset_hoffset`,
`place_own.v` `pctx_hole_offset_set`, `place_resolve.v`): these need the metadata facts of
stage 3 (the refinement metadata is that of the value, `pctx_rpmeta` / `lty_rfn_pmeta`; setting
the hole keeps the metadata). Once the restriction is removed, the users of
`tstruct_valid_nodyn` (`tstruct_fields.v`, `lpath.v` `tstruct_*_vbound`, `pctx_tree.v`,
`bmask_plug.v`, `place_res_view.v`), of `syn_meta_hasdyn` (`ltype.v` `lm_vmty_aligned`,
`pctx_acc.v` `thin_ptr_aligned_tstruct_tail`, `place_share_comp.v`, `type.v`
`ty_align_vmty_aligned`: replace "a trait object has static alignment 1" by "the static
alignment divides the value-dependent one", a new lemma on `lm_align` / `lm_vmty`) and
`tstruct_vtable_invalid` (`place_share_comp.v` `vptr_ok_fat`: a trait-object hole can be the tail
of a struct) only hold with the value metadata at those place-layer sites. So the order is:
stage 3 first replaces `PMThin` at the place-layer sites by the metadata of the value / the
refinement (with the bridging lemmas, valid while the restriction holds), then the restriction
is removed (2b: `lm_wf`, `lm_wfb`, `lm_wfb_nc` to `lm_sized tm = false`, `gtail_meta` to
`LMTail` for every unsized tail, drop the premise of `syn_meta_tstruct` / `syn_vmty_tstruct`,
delete `tstruct_valid_nodyn` and generalize `syn_meta_hasdyn`, `tstruct_vtable_invalid`). This is
a change of order only; the printed changes are the approved ones.

## Stage 3a: trial and decision T6

A trial of stage 3a (2026-12-24) replaced `PMThin` at the definition sites and repaired the
proofs up to `lpath.v`, `ltype.v`, `pbrel_nodes.v`, `bown_obs.v`, `place_own.v` (all `vok`
green in the trial); it stopped in `pctx_tree.v`, `pctx_acc.v`, `bmask_plug.v`. The diff is
saved outside the repository as `~/vb-scratch/dyn-tails-3a-wip.patch` (applies to 4eb6ad29);
the branch is unchanged.

What the trial did (reusable as is):
- `prfn_bmask` (`lstate.v`, `prfn_pmeta` moved above it) and `struct_node`, `struct_bnodeb`,
  `view_struct` (`ltype.v`) at `prfn_pmeta r`; `pctx_thin_ptr`, `pctx_hole_offset`
  (`lpath.v`), `pctx_ptrs`, `pctx_bptrs` (`pctx_acc.v`), `pctx_sguards` (`place_pshr.v`) at
  `syn_pmeta x`; `pctx_obgownb` at `pctx_rpmeta (GPField L u lb K la) x pm` (the metadata of
  its own `struct_vpad_atb`, so that it is the node of the plugged refinement,
  `pctx_rfn_rpmeta`); `pctx_hfits` (`bmask_plug.v`) at `syn_pmeta x`.
- Value lemmas at the value metadata, with `tail_align_vmty` / `tail_align_lm` instead of
  `tail_align_hasdyn` (lasting proofs): `pbrel_tstruct_fill` (`sem_pmeta v`),
  `pbrel_gstruct_fill_sized` (`sem_pmeta v`), `pbrel_tstruct_fill_den` (a metadata `pm` with
  `sem_pmeta (prfn_den (inr rs) π) = pm`), `tstruct_fields_vbound`, `tstruct_tail_vbound`,
  `tstruct_head_vbound`, `struct_field_vbound` (`lpath.v`), `tstruct_fields_disj`,
  `gstruct_hole_disj` (`bmask_plug.v`); `thin_ptr_aligned_tstruct_tail`,
  `thin_ptr_aligned_gfield` (`pctx_acc.v`) for every metadata; `tstruct_tail_goffsets`
  (`place_res_view.v`) for every metadata; new `struct_goffsets_slice`, `struct_goffset_slice`
  (`bytes_layout.v`: a slice tail is at the same offset at every metadata).
- The lasting metadata facts, as premises of internal lemmas: `ltype_obown_gplug_close`
  gets `prfn_pmeta r = syn_pmeta (pctx_get K x)` (the open lemma already has it); in the field
  case `pctx_rpmeta_get (GPField …)` turns the offsets of the node into those of the value
  (`cbn [pctx_obgownb]` first, so that the rewrite reaches the frame). The same premise is
  needed by `pctx_obgown_self` (for `pm`) and `prfn_bmask_plug` (its callers have it as
  `Hpm`); `pctx_rfn_pmeta_get` must move from `pctx_acc.v` to `lpath.v` (after
  `pctx_rpmeta_get`) for `bmask_plug.v`. `pctx_hole_offset_set` and `pctx_bset_set`
  (`place_own.v`) get `syn_pmeta y = syn_pmeta (pctx_get K x)` (setting the hole keeps the
  metadata; `pctx_set_pmeta`); their callers write sized holes (`syn_pmeta_sized`).
- Proof hygiene: local `have Ho/Hd` about `struct_goffsets … PMThin` become `∀ pm, …` (or are
  specialized to the metadata of the goal when `u` is destructed later); `change (struct_goffsets
  L true ?A PMThin) with …` becomes `?pm`; `generalize (struct_goffsets … PMThin)` becomes a
  `match goal` on the offsets of the goal. `simpl` unfolds `syn_pmeta x` of a struct value into
  `if u then default PMThin (last …) else PMThin`, after which lemmas stated at `syn_pmeta x`
  no longer match by `apply` / `rewrite`: use `cbn [...]` on the definitions instead of
  `simpl` in the struct cases.

**T6 (decided by the orchestrator, 2026-12-24: (b); internal order only, no printed change): the order of 3a and 3b.** The trial shows that three families of
offsets must agree in the place proofs: the offsets of the nodes (the refinement metadata,
`prfn_pmeta`), the locations (the value metadata, `pctx_thin_ptr`, `pctx_ptrs`,
`pctx_bptrs`, `pctx_hole_offset`), and the programs (`pctx_place` / `pctx_ctx`, whose
`PEField` offsets are static, and `drop_boxes`, whose field offsets are static). Nodes and
locations agree by the lasting premise above. Locations and programs agree only after 3b
(`PETail` in `pctx_place`, `em` in `drop_boxes`). With 3a alone (restriction still in place),
`pctx_bptrs_pe_wp` (`pctx_acc.v`: the program of `pctx_place K r` evaluates to
`pctx_thin_ptr K n x l`) and `wp_drop_boxes` / `wp_fields_drop` (`place_resolve.v`:
`lty_omem` at the metadata of its position against the static offsets of `fields_drop`) need
`struct_goffset … PMThin = struct_goffset … (syn_pmeta x)` at every struct on a tail path, which
holds only through the restriction and the validity of the referent (`tstruct_valid_nodyn`),
which these lemmas do not have at the root of a context.
- (a) Keep the order 3a → 2b → 3b: give `pctx_bptrs_pe_wp`, `pctx_sguards_pe_wp`,
  `wp_drop_boxes` (and their callers) an interim validity premise (`syn_sized 𝔄 ∨
  ptr_valid_range l (syn_msize 𝔄 pm)`, from `oroot_okm` at each pointer step) that gives the
  static offsets through `tstruct_valid_nodyn`; deleted again in 3b. About 1–2 days of work
  that does not last.
- (b) **Recommended.** Do 3a and the program side of 3b in one step: the node / location
  changes of the trial, together with `PETail` in `pctx_place` / `pctx_ctx` for a tail with a
  trait object (T1 (a)), `pe_tok` from the `pm_vtable_own` of the nearest dereference
  (`pctx_ptrs` / `pctx_bptrs` already hold `vptr_ok` of each referent; `wp_align_of_meta`),
  and `drop_boxes lt e em` (T3 (a), `pm_vtable_own` from `oroot_frm` of the box); then 2b. No
  interim work; the printed changes are the approved ones (T1, T3, T4). The step is large
  (most of stage 3), so it is built and checked file by file before one commit, or committed
  per file group with the restriction still giving the static offsets where a group is not
  yet converted.
- (c) Do 2b first (undo the restriction) and then 3a + 3b together: the bridges of stage 2a
  (`tail_align_hasdyn` from the restriction) break at once in many files; not recommended.

## Stage 3a: state of the work

Branch `dyn-tails-wip` (on top of `dyn-tails`; does not build; `dyn-tails` itself is unchanged
and green) holds the trial patch plus:
- `pctx_rfn_pmeta_get` moved from `pctx_acc.v` to `lpath.v` (after `pctx_rpmeta_get`), for
  `bmask_plug.v`.
- `bmask_plug.v` (`vok` checked with `cgk`): `prfn_bmask_plug` (`with_strategy opaque
  [syn_pmeta] simpl` in the hypotheses, `set s := (if u then mty_size _ else _)`, the premise
  `Hpmx` passed to the slice cases, `Hpy` in the sum and union cases); new `syn_pmeta_bset`
  (setting the recorded bytes keeps the metadata of a value, for every context), used by
  `pctx_hole_offset_bset` and `place_forget_gen.v` instead of `syn_pmeta_bset_nosum`
  (deleted from `pctx_retype.v`); `pctx_rfn_bset` (field case: the metadata of the node).
- `pctx_tree.v` (`vok` checked with `cgk` up to `pctx_obgown_pe_wp_gen`, line ~2497, whose
  program side needs `PETail` in `pctx_place` and T7):
  `pctx_obgown_ochange`, `pctx_obgown_change_same`, `pctx_obgown_change` get the premise `pm =
  syn_pmeta (pctx_get K x)` (after `prfn_pmeta r' = pm`), with the pattern of
  `pctx_obgown_self` (`cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField …) x pm) //`
  before the field frame is destructed, offsets at `syn_pmeta x`, `Hpy` in the sum and union
  cases, `(pctx_obgown_self K with "[//] Kf")`); `ltype_obownb_rfn_pmeta` (the offsets of the
  goal by `match goal`); `ltype_obown_plug_hole` now gives the hole at some location (`∃ tπh
  bkh lh`; its only caller, `ltype_own_gplug_pmeta`, does not use the location, which is
  `pctx_thin_ptr` only at the metadata of the value).
- `pctx_retype.v` (`vok` checked with `cgk`): the calls of `pctx_obgown_self` / `mself` with
  `"[//] Kf"`, `change (struct_goffset(s) L false ?l ?pm …)` for the sized offsets.

Remaining: the callers of `pctx_obgown_change` (`pctx_acc.v` lines ~2078, 3306: pass `pm =
syn_pmeta (pctx_get K x)`), `pctx_obgown_agree` (`pctx_acc.v` ~1912), the calls of
`pctx_obgown_self` / `mself` in `pctx_acc.v` (~2192, 3304, 3305, 3356, 3357, 3741, 3742); the
first errors of a `make -k vok` with this state (before the `bmask_plug.v` / `pctx_tree.v` /
`pctx_retype.v` repairs): `pctx_xacc.v` 544 (`pctx_hole_offset_hoffset`, blocked on T7),
`pctx_acc.v` 1270, `place_pshr.v` 743, `place_res_ops.v` 647, `place_fat.v` 187
(`vbytes_shr` at `struct_goffset … PMThin`), `place_res_view.v` 2205, `place_proj_rules.v` 923,
`place_share_comp.v` 2159, `place_write.v` 214 (`pctx_vrfn_set`), `place_resolve.v` 580
(`fields_omem` at the offsets of `lty_omem`).

Proof patterns found:
- Rewriting `pctx_rpmeta (GPField …) x pm` fails after `iExists` / `iIntros` have unfolded a
  `pctx_obgownb` frame (the implicit arguments of the unfolded term differ); rewrite with
  `pctx_rpmeta_get` right after `cbn [pctx_obgownb]`, before the frame is destructed.
- When `/=` unfolds `syn_pmeta x` of a struct value and a later `rewrite` no longer matches, use
  `with_strategy opaque [syn_pmeta] simpl` instead of `/=` (as in `pctx_obgown_mself`).
- `iDestruct (lem with "H")` of a lemma `φ → P ⊢ Q` makes the goal of `φ` the first goal
  (`; [done..|]`); in the wand form `⌜φ⌝ -∗ P -∗ Q` use `"[//] H"` or `"[%] H"` and give the
  context explicitly when the pure premise would otherwise fix it by unification.
- Goal inspection against the `.vos` files of a `make vos` build (no `.vo` needed):
  `~/vb-scratch/cgk FILE LINE` (the `coq-goals` script with `coqc -vok`; on a /tmp copy).

**State on 2026-12-25 (branch `dyn-tails-wip`, after the merge of the T7 state).** Done and
checked with `cgk` (whole file):
- `lpath.v`: the `GPField` conjuncts. `pctx_mokb`: `u && hnilb la && bool_decide (syn_kind 𝔄 =
  MKVtable) → c = true` (a tail of a trait-object kind only where the program has the metadata of the
  struct); `pctx_nend`: `¬ (u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable))`. The program side
  of `pctx_place`: `PETail (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) (lm_strategy (syn_meta 𝔄))
  r` at such a tail, `PEField` as before otherwise; `pctx_mflag` is `true` there (`PETail`
  evaluates its operand at `pe_wp true`); `pctx_ctx` gets `tail_ctx` (with the `Local Instance`s
  `tail_then_closed_p` / `_a`). Repaired: `pctx_mok_mono`, `pctx_mflag_mono`, `pctx_mokb_flag`,
  `pctx_mflag_mok`, `pctx_mflag_thin`, `pctx_mok_sized`, `pctx_mflag_sized`,
  `pctx_place_nonval`, `pctx_place_closed`, `pctx_place_cong`, `pctx_place_kind_thin`,
  `pctx_ctx_eq`, `pctx_mok_app_l`.
- `lty_wf.v`: `pctx_mok_of_wfg` and `pctx_nend_of_wfg` take the invariant of
  `pctx_kind_meta_of_wfg` (`wp_meta s = false → wp_root s = false → syn_kind 𝔄 ≠ MKVtable`; trivial at
  `wpos_top` and below a pointer step); the new `struct_field_kind_meta` (the field step: the
  conjunct, and the invariant passed to the field) is shared with `pctx_kind_meta_of_wfg`;
  `struct_fields_sized`, `syn_kind_tstruct` moved above. Callers repaired: `pctx_swf_of_wfg`,
  `place_read.v` (`pctx_read` of a union field), `pctx_mok_shr_of_wf` (`place_pshr.v`).
- `pctx_acc.v`: `pctx_fat_mok` is now `pctx_fat K true = true → pctx_mokb K true b` (the old
  statement, for every `c`, is false at a tail of a trait-object kind).

First errors of `make -k vok` at commit "WIP … PETail in pctx_place …" (before the three repairs
just listed): `pctx_acc.v` (now at 1262, `pctx_bptrs_pe_wp`, below), `pctx_xacc.v` 544,
`place_write.v` 214, `place_resolve.v` 580, `place_pshr.v` 708 (`pctx_fat_mflag_false`, below),
`place_res_ops.v` 150, `place_fat.v` 187, `place_res_view.v` 2205, `place_proj_rules.v` 923,
`place_forget_gen.v` 438, `place_share_comp.v` 2159, `pctx_tree.v` 2451.

Findings for the next steps:
- `pctx_bptrs_pe_wp` (`pctx_acc.v`), the `PETail` case: the struct is at `c = true` (the new
  conjunct), so `H` gives `pe_wp true r` with `pm0 = syn_pmeta x`. Planned: a persistent premise
  `if c && bool_decide (syn_kind 𝔄 = MKVtable) then pm_vtable_own (syn_pmeta x) ∗ ⌜ptr_valid_range l
  (syn_vbsize x)⌝ else True` (vacuous for slices and sized roots; given by `vptr_ok` and the
  validity at each pointer step of `pctx_bptrs`, kept by the field step through
  `struct_field_vbound` and `pctx_field_pm`); the obligations of `PETail`: `pm_kind = MKVtable`
  (`syn_kind_pmeta`), `pe_tok` by `wp_align_of_meta` at `lm := syn_meta 𝔄f` with `a := mty_align
  (lm_vmty (syn_meta 𝔄f) (syn_pmeta x))` (needs `lm_valid (syn_meta 𝔄f)`: a new lemma from the
  validity of the struct, `tstruct_valid_nodyn` + `syn_meta_tstruct` + `lm_vmty_invalid_size`;
  and `pe_align (lm_strategy lm) = UnOp (AlignOfOp …) (UnOp MetaOp …)` for `lm_kind lm = MKVtable`),
  `0 < a` (`mty_align_pos`), `int_in_range usize (hend + a)` (from the validity of the struct and
  a bound of alignments; to find), and the offset `align_up hend a = struct_goffset L true (𝔄lb ++
  [𝔄f]) (syn_pmeta x) (length 𝔄lb)` (`tstruct_goffsets_snoc`, `tail_align` at kind `MKVtable`). The 4
  callers with `c = true` (`pctx_vbptrs_pe_wp` ×2, `place_proj_rules.v` ×2, `place_pshr.v` 1331)
  have `vptr_ok` and the validity of their pointer step.
- **The point at `pctx_sguards_pe_wp` (`place_pshr.v`): a dyn tail below a shared step (e.g.
  `&S<dyn Tr>`, then `s.y`) needs the loaded metadata to be `syn_pmeta` of the value also on tail
  paths. Resolved (2026-12-25): option (A), internal only.** Investigation: `ptr_sgrd b` (the guard of
  a pointer on the path in `pctx_sguards`) gave `pm = syn_pmeta z ∧ pm_valid pm` only for `b =
  pctx_fat K true = false`; the reason is not recorded (`ptr_sgrd`, `pctx_sguards` and
  `pctx_rpmeta_nfat` come from the squash commit cced8f7f). All six producers prove the equation
  for every `b`: the four of `shr_pctx_view` (`place_pshr.v`, by `intros _`), and the two of
  `view_pctx_acc_gen` (`place_res_ops.v`), where the metadata of the pointer is that of the
  refinement, `pctx_rpmeta K x (prfn_pmeta r)`: the value's off tail paths (`pctx_rpmeta_nfat`)
  and, by the premise `prfn_pmeta r = syn_pmeta (pctx_get K x)` of `view_pctx_acc_gen` (already
  on `main`), also on tail paths (`pctx_rfn_pmeta_get`). So the shared views know the metadata,
  and (B) is not needed. Implemented: `ptr_sgrd` without the flag (`pm = syn_pmeta z ∧ pm_valid pm`
  always); `pctx_sguards_pe_wp` without the premise `c → pctx_fat K true = false`, at `c = true`
  below every pointer step (as `pctx_bptrs_pe_wp`); its callers pass `c = true` where they passed
  `negb (pctx_fat K2 true)`; `pctx_mok_nfat` (false since `pctx_fat_mok` holds only at `c =
  true`) and `pctx_fat_mflag_false` deleted. No printed statement changes.
- The facts of the struct for `PETail` (`lpath.v`): `tail_vfacts c x l` (if `c` and `x` has a
  trait-object kind: `vptr_ok l x` and the valid range of `x`), a persistent premise of
  `pctx_bptrs_pe_wp` / `pctx_ptrs_pe_wp` and a conjunct of the post of the root in
  `pctx_sguards_pe_wp`; given at the pointer steps by `tail_vfacts_intro`, passed to a field by
  `tail_vfacts_field`, vacuous elsewhere (`tail_vfacts_false`, `tail_vfacts_nvt`). The
  obligations of the `PETail` case of `pe_wp`: `tail_step_tok` (`pm_kind`, `pe_tok`, `0 < a`,
  `int_in_range usize (hend + a)`, `align_up hend a = struct_goffset …`). With the restriction of
  `lm_wf` still in place, `tail_step_tok` and the tail case of `tail_vfacts_field` hold by
  contradiction (a valid struct has no trait-object tail: `tstruct_valid_nodyn`,
  `lm_kind_vtable_invalid`); **2b must reprove them**: `lm_valid` of the tail from that of the struct
  (`lm_vmty_invalid_size`, `gtail_meta` = `LMTail`), `pe_tok` by `wp_align_of_meta`, `0 < a` by
  `mty_align_pos`, the offset by `tstruct_goffsets_snoc` and `tail_align` at kind `MKVtable`, the range
  `hend + a < 2^64` from `hend ≤` the size of the struct, `a ≤` its alignment `≤ l.2` (the struct
  is aligned, `vptr_ok`, at `0 < l.2`) and the valid range; for `tail_vfacts_field`, the tail is
  aligned to `a` (its offset is a multiple of `a`, which divides the alignment of the struct) and
  has the vtables of the struct's metadata. `struct_goffset_field_static`: a field other than a tail
  of a trait-object kind has the same offset at every metadata (the static `PEField` offset).

**State on 2026-12-25, later (branch `dyn-tails-wip`).** Done (checked with `cgk`; `make vos`
green): `pctx_bptrs_pe_wp`, `pctx_ptrs_pe_wp` (the facts `tail_vfacts c x l` in the post of the
root, with `R`), `pctx_sguards_pe_wp` (the same; option (A) above), `pctx_obgown_pe_wp(_gen)`
(`pctx_tree.v`; premise `pm = syn_pmeta (pctx_get K x)`, the facts as a premise), the callers in
`pctx_acc.v`, `place_pshr.v`, `pctx_xacc.v` (`pctx_hole_offset_hoffset`, `pctx_thin_ptr_hoffset` by
`struct_goffset_field_static`; `pctx_obgownb_xexch` / `_xret` / `_xfree` get `pm = syn_pmeta
(pctx_get K x)`), `tstruct_fields.v` (`tstruct_vmty_hfield` / `_tfield`, `vbytes_grd_tstruct_*` at
`syn_pmeta x`). The same metadata fact, now part of `vroot_bframe` (a conjunct) and a premise of
`hole_xhook`, `pctx_gclose_frame`, `pctx_obgown_hole_agree`, `vroot_bown_gplug_close_retype` (also
`prfn_pmeta r' = syn_pmeta y` of the new hole), `wp_vroot_bframe_gptr` (the valid range of the
root). `pctx_gacc_field` takes `ltys_tpmok u la`. Deleted (false with `PETail`): `pctx_mflag_nfat`,
`pctx_mok_nfat`, `pctx_fat_mflag_false`. Tools: `~/vb-scratch/dt/fg FILE LINE CUT` (as `cgk`, the
proofs ending before line `CUT` admitted on the /tmp copy: fast), `~/vb-scratch/dt/batch.sh
FILE:CUT …` (four at a time, results in `/tmp/dt/res-FILE.txt`).

**State on 2026-12-25, evening: stage 3 (the program side, T3 (a), the place layer) done,
`make -j16 vos && make -j16 vok` green with the restriction of `lm_wf` still in place.**
- `place_expr.v`: `tail_offset hend ls d := tail_offset_of_align hend (pe_align ls d)` (same program);
  `tail_offset_of_align hend ea` takes the alignment as an expression; `wp_tail_offset_of_align` (with a frame `Q`
  for the resources of the evaluation of `ea`), `wp_tail_offset` its instance.
- `lpath.v`: `wp_align_of_mval` (`AlignOfOp` on `MLit (pm_mval pm)`), `wp_align_of_meta` is
  the `MetaOp` step and it; `tstruct_vtable_invalid` moved here from `place_share_comp.v`;
  `tail_mfacts 𝔄 l pm` (at kind `MKVtable`: the valid range at `syn_msize 𝔄 pm`, `pm_valid pm`, the
  alignment at the value-dependent type; those of `oroot_okm`), `tail_mfacts_nvt`, and
  **`tail_mstep` (by contradiction with the restriction; 2b must reprove it)**: for a struct
  `gstructₛ L true (𝔄lb ++ [𝔄])` with `syn_kind 𝔄 = MKVtable` and `tail_mfacts` at `pm`:
  `lm_valid (syn_meta 𝔄)`, the alignment `a` of the tail at `pm` with `0 < a`, `hend + a` in
  the range of `usize`, `align_up hend a = struct_goffset L true (𝔄lb ++ [𝔄]) pm (length 𝔄lb)`,
  and `tail_mfacts 𝔄` of the tail at its offset. The proof in 2b is that of `tail_step_tok`
  (same facts, at a metadata instead of a value).
- `place_resolve.v`: `lty_omem_gen` at its own metadata (`struct_goffsets Lay u 𝔄l pm`),
  `lm_vmty_tstruct` and `mem_bytes_gstruct` at `pm`. T3 (a): `drop_boxes lt e em`;
  `meta_expr 𝔄 e` (the metadata of the pointer at `e`, for the pointee of a box);
  `field_addr_expr e em Lay u 𝔄l j 𝔅 b` (the address of field `j` of type `𝔅`, the last
  one if `b`: `e +ₗ tail_offset_of_align (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l)))
  (UnOp (AlignOfOp (lm_strategy (syn_meta 𝔅))) em)` at a tail of a trait-object kind,
  `e +ₗ #(struct_goffset Lay u 𝔄l PMThin j)` otherwise); every field gets `em`, the children of
  sums, arrays and slices `#☠`. `wp_drop_boxes lt m k km pm l e em R` gets `Closed [] em`,
  `syn_kind 𝔄 = MKVtable → ⊢ drop_mev E em km pm R` (`em` evaluates to `pm_mval pm` with
  `pm_vtable_own pm`, in at least `km` steps) and `tail_mfacts 𝔄 l pm`; at a box the resource is
  `R ∗ ptr_vcell l l' pm' ∗ ▷^(k + 2) pm_vtable_own pm'` (`drop_mev_meta`, the vtables of the
  pointee from `oroot_frm`), the facts from `oroot_okm` (`tail_mfacts_okm`); the tail case of
  `wp_fields_drop` uses `tail_mstep_drop` and `drop_ev_tail` (the run-time offset by
  `wp_align_of_mval`), the static cases `struct_goffset_drop` (from
  `struct_goffset_field_static`). The printed rules: `type_storage_dead_instr`,
  `type_drop_oplace_instr`, `type_uninit_oplace_instr`, `type_drop_oplace_res_instr`,
  `type_drop_oplace_deep_instr` with `drop_boxes lt p #☠`; `type_drop_oplace_fat_instr`,
  `type_drop_oplace_fat_deep_instr` (through `type_drop_oplace_fat_gen`, whose root may be a
  struct with a trait-object tail) with `drop_boxes lt (shr_root_expr 𝔄 p) (UnOp MetaOp p)`
  (the resource of the evaluations: `▷ pm_vtable_own pm` of the root). Examples `array.v`,
  `box_free.v`, `place_moved.v` repaired. Manifest: `@print meta_expr`, `tail_offset_of_align`,
  `field_addr_expr` (closure of `drop_boxes`).
- `pctx_agree_thin_ptr` (`place_proj_rules.v`), as decided (internal premise; the printed
  `pctx_agree` / `lty_sagree` unchanged): a premise `vmagree y x` (the values have the same
  metadata at their structs, through the fields, the slice elements and the referents of
  pointers; type-directed, `vmagree_refl`, `vmagree_trans`). In
  `type_share_proj_ushrblk_exact_instr` it is proved from `prfn_sval_vmagree` (a shared value
  of a refinement agrees with its witness, any refinement) and `lty_rfn_wit_vmagree` (the
  witness of the refinement of a place that is well-formed outside views agrees with its
  value: `lty_wfg_pmok` at every node, `lty_wfg_sshape` for the parts of split slices); the
  rule now starts with `typed_instr_vplace_closed` to have the well-formedness of the
  contents of the shared-blocked node.
- Repairs: `place_forget_gen.v` (`fields_omemb_bytes` at `pm`), `place_fat.v`
  (`tstruct_tail_bmask`: `struct_goffsets_slice`), `place_res_ops.v` (`pctx_rfn_ext`: the node
  offsets of the two refinements, `view_pctx_acc_gen` field case and the `ptr_sgrd`
  producers by `pctx_rfn_pmeta_get`, `view_pctx_valid_pure`, a call of `prfn_bmask_plug`),
  `place_res_view.v` (the slice-tail case: `struct_goffsets_slice` / `struct_goffset_slice`).

Next: 2b (undo the restriction; reprove `tail_step_tok`, `tail_vfacts_field`, `tail_mstep`,
and `lm_vmty_tstruct` / `mem_bytes_gstruct` of `place_resolve.v`, which still go through
`tail_align_hasdyn`), then the other roots, stage 4, the rename, the merge of `origin/main`,
the closing (see "Next steps").

## Stage 2b: state of the work (2026-12-25, night)

Branch `dyn-tails-wip` (on top of `dyn-tails` 78380792; see the commit for the build state).
Done:
- `lm_wf`, `lm_wfb`, `lm_wfb_nc` (`lang/minirust.v`): the tail of an `LMTail` is unsized
  (`lm_sized tm = false`), trait objects allowed; `gtail_meta` (`prophecy/syn_type.v`): `LMTail`
  for every unsized tail. The comments of `layout_meta` and `gtail_meta` say so.
- New: `lm_align_divide_vmty` (the static alignment divides the value-dependent one, every
  metadata), `tail_align_divide`, `tail_align_pos` (`bytes_layout.v`), `syn_msize_vtable`,
  `tail_mstep_core` (`lpath.v`: the facts of the tail of a struct with a trait-object tail at a
  metadata at which the struct is at a valid range and aligned: valid tail layout, `0 < a`,
  `hend + a` in `usize`, the offset, the range and the alignment of the tail).
- Reproved (no longer by contradiction): `tail_mstep`, `tail_step_tok` (`pe_tok` by
  `wp_align_of_meta` on the `LMTail` / `LMDyn` cases), `tail_vfacts_field`, `vptr_ok_fat`
  (`place_share_comp.v`, the tail step by `tail_vfacts_field`), `lm_vmty_tstruct` /
  `mem_bytes_gstruct` (`place_resolve.v`, offsets by `tail_align_lm`), the free of a box of
  uninitialized memory (`drop_box.v`, `LMTail` with a trait-object tail through
  `ls_size_align_lm_vtable` and the vtable), `thin_ptr_aligned_tstruct_tail` / `_gfield`
  (`pctx_acc.v`), `lm_vmty_aligned` (`ltype.v`), `ty_align_vmty_aligned` (`type.v`).
- Premises `lm_hasdyn … = false` dropped (internal lemmas): `syn_meta_tstruct`,
  `syn_vmty_tstruct`, `syn_align_tstruct`, `lm_vmty_tstruct` (`pbrel_nodes.v`),
  `pbrel_tstruct_fill`, `pbrel_tstruct_tail`, `tstruct_fields_vbound`, `tstruct_fields_disj`;
  the conjunct of `pbrel_vlen_ok`; `gstruct_vmty` (`pbrel.v`) without the `never_mty` case.
- Deleted (false now): `tstruct_valid_nodyn`, `syn_meta_hasdyn`, `tstruct_vtable_invalid`.

Build state of the commit: `make -j16 vos` green; `make -k -j16 vok` has exactly one error,
`vbytes_grd_tstruct_tfield` (`tstruct_fields.v` line 180, the tail at a trait-object kind:
decision T8); every other file checks. No printed statement changed beyond the approved
weakening (`lm_wf`, `lm_wfb`, `lm_wfb_nc`, `gtail_meta`).

## Closing (2026-12-26)

On `dyn-tails` (after the merge of `origin/main` 11f10baf): `make clean`, `make -j16 vos`,
`make -j16 vok`, `make -j16`: no errors, no "Solve Obligations tactic returned error"; no
`Admitted` / `admit`; `make interface-axioms` (with `MINIRUST_SRC`, `LIBSPECR_SRC`): the axioms
are `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`;
`tools/interface/closure_check.py`: 0 missing (new entries `@print tail_offset`,
`@print dyn_impl`, `@decl vtable_impl`). `~/vb-scratch/interface-diff.sh` against `origin/main`
(names mapped back by the inverse rename): 16 new items, no removed item, 49 changed items.

Printed changes against `origin/main`, classified:

| item | change | class |
|---|---|---|
| `place_expr`, `pe_kind`, `pe_place_a`, `pe_place_p`, `pctx_place` | `PETail` (T1 (a)) | approved (T1 (a)) |
| `struct_goff`, `struct_goffsets`, `tstruct_goffsets`, `pctx_hole_offset` | metadata argument | approved (metadata-argument list) |
| `drop_boxes`, `type_storage_dead_instr`, `type_drop_oplace_instr`, `type_uninit_oplace_instr`, `type_drop_oplace_res_instr`, `type_drop_oplace_fat_instr`, `type_drop_oplace_fat_deep_instr` | metadata expression argument `em` | approved (T3 (a); metadata-argument list) |
| `pctx_thin_ptr`, `lty_excl`, `edrop` | a metadata passed to `struct_goff(sets)` | approved (T4) |
| `lm_wfb`, `lm_wfb_nc`, `gtail_meta` | trait-object tails allowed (restriction removed) | pure weakening |
| `pctx_shr_bor_ok` | `MKLen` replaced by "not `MKThin`" in the shared-tail disjunct | pure weakening |
| `lty_wfg`, `wpos_blk`, `wpos_open` | the `Sized` conjuncts; `wp_root` kept | approved (T7 (a′) extended) |
| `type_unfold_vplace_struct_instr`, `type_unfold_vplace_tstruct_instr`, `tctx_unfold_oplace_tstruct`, `type_unfold_vplace_union_instr`, `type_union_invalidate_vplace_instr`, `type_union_invalidate_cell_vplace_instr`, `type_write_union_empty_instr`, `tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr`, `type_case_vplace_deep`, `type_case_vplace_pshr`, `type_case_vplace_res_view`, `type_case_oplace_res_view`, `type_case_oplace_res` | `TCForall Sized` of payloads / fields | approved (T7 (a′) extended) |
| `tctx_oplace_ofty_sumany`, `lty_wf_to_sum_sumany`, `lty_wf_to_sum_sumany_uk`, `proj_ctx`, `proj_unf` | `Sized` premises | approved (T7 (i), items 1–3, `pu_field`) |
| `type_unfold_vplace_array_instr` | `Sized 𝔄` | approved (T7 (i), 2026-12-25) |
| `syn_fval` | `gstructₛ` case: untagged fields, tagged with the metadata | approved (T8 (a)) |
| `struct_subtype`, `array_subtype` | `Sized` of the fields / elements | approved (Sized auto-approval) |
| `tail_align`, `meta_expr`, `field_addr_expr`, `tail_offset`, `tail_offset_of_align` | new definitions (closures of the above) | new items |
| `UnsizeDyn`, `unsize_dyn_base`, `unsize_dyn_tail`, `type_unsize_dyn_gen_shr_instr`, `type_unsize_dyn_gen_own_instr`, `type_size_of_val_shr_instr`, `type_align_of_val_shr_instr`, `tctx_unfold_oplace_tstruct_vt`, `tstruct_lplace` | new (stage 4) | new items |
| `dyn_impl` (`@print`), `vtable_impl` (`@decl`) | existing definitions, now printed (closure of `UnsizeDyn`) | new items |
| `type_unsize_dyn_own_instr`, `type_unsize_dyn_shr_instr` | moved from `dyn_rules.v` to `unsize_dyn.v`, statements unchanged | unchanged |

None needs approval. Not printed (internal or examples): `struct_eqtype`, `examples/list.v`
`list_subtype` / `list_eqtype` (Sized auto-approval), `lm_wf`, `wf_lm`, `mk_wf_lm` (pure
weakening), `val_cells` / `gtransit` (internal).

Status: **complete** (stages 0–5). The branch is not merged into `main`.

## Decision T8: the fancy value of a struct with a trait-object tail

Found in 2b at `vbytes_grd_tstruct_tfield` (`tstruct_fields.v`; used by `shr_view_fat` and
`shr_pctx_view`, i.e. `&S<dyn Tr>` then `&s.y`). `syn_fval` (printed) of a struct is
`FVTuple` of the fancy values of its fields, and that of a trait object is tagged, `FVDyn vtable m
fv`; `frepr` (printed) has no case for `FVDyn` ("the bytes of a trait object are those of
`fv`, and the pointers to it relate their bytes to `fv_top fv`"). So a struct whose tail is a
trait object (or a nested struct with one) has a fancy value `FVTuple [...; FVDyn vtable m fv]`
that no bytes represent: with the restriction removed, the values of `S<dyn Tr>` exist but
cannot be owned, shared or borrowed (every bytes predicate is false), so stage 4 (unsizing to
`S<dyn Tr>`, the example) cannot be proved, and the tail lemma above cannot relate the struct's
`fv_top` to the tail's (`fv_sub_field` would need the tail's tagged value). Rust and MiniRust
have such values (their bytes are those of the head and of the concrete tail).

Options (each changes a printed definition beyond T1–T7; values without trait objects
unchanged):
- **(a) Recommended.** `syn_fval` of `gstructₛ`: the fields untagged and the struct tagged with
  its metadata, `fv_tag (syn_pmeta x) (FVTuple (fv_top <$> fvs))`. A struct with a trait-object
  tail then behaves as a trait object (its fancy value determines its metadata,
  `syn_fval_pmeta`; `fv_top` gives the tuple of the represented field values), a nested tail is
  untagged inside. For every other struct `fv_tag` and `fv_top` are the identity (the fields
  are not of kind `MKVtable` except a trait-object tail, `syn_fval_top`). Printed change: the
  `gstructₛ` case of `syn_fval`.
- (b) `frepr` gets a case for `FVDyn` (its bytes are those of the contents): `syn_fval`
  unchanged, but `frepr_top` (a represented value is untagged) becomes false, and the tag is
  then also inside the struct's fancy value; printed change: `frepr`.
- (c) Keep both, and allow no values of `S<dyn Tr>` (stage 4 dropped): excludes Rust programs.

**Decided (user, 2026-12-26): option (a).** In the `gstructₛ` case of the printed `syn_fval`, the
fields are untagged and the struct is tagged with its metadata, `fv_tag (syn_pmeta x) (FVTuple
(fv_top <$> fvs))`; values without trait objects are unchanged. This is the approved printed change
of that one case; everything that depends on it is repaired. Any further printed change it needs
(other than new items, pure weakenings or Sized auto-approvals) is a stop condition.

## Decision T8 (a): state of the repair (2026-12-26)

Done on `dyn-tails-wip` (see the commit for the build state):
- `syn_fval` (`prophecy/syn_type.v`), `gstructₛ` case: `fv_tag (syn_pmeta x) (FVTuple (fv_top <$>
  fvs))`. New: `fv_top_tag_tuple`, `fv_tag_nvt`, `fv_cells_tag`, `fv_cells_top`, `fv_top_map_lift`,
  `Forall2_last_default`, `syn_fval_top_or` (a fancy value is untagged or the metadata is that of a
  trait object), `syn_fval_pmeta_top` (untagged fancy values agree → same metadata, or both of
  trait-object kind), `syn_nocell_kind`, `syn_val_kind`, `cells_plain_top`, `cells_plain_tag`;
  `pm_kind_pcell_pmeta`, `pm_kind_ulm_pmeta`, `syn_kind_pmeta` moved above `syn_fval_top` (whose
  proof is now `syn_fval_top_or`). Deleted `syn_fval_nocells_lift` (false for a sized struct with
  an unsized non-tail field: `fv_top` exposes the arbitrary contents of a trait object); its two
  users take the new fact of values in transit instead.
- `gtransit` (`typing/gmb_cells.v`, the body of the `@decl` `val_cells`): the conjunct
  `fv_nodyn fv` is now `fv_nodyn fv ∧ (fv_cells fv = [] → ∃ w0, fv = fv_lift w0)` (a value in
  transit without cells is a MiniRust value); `gtransit_nocells`, `val_cells_nocells`; producers
  repaired (`gtransit_lift`, `gcont_open`, `val_cells_tuple`, `val_cells_enum`, `val_cells_union`,
  `place_memcpy.v`). New `gcont_syn_top`.
- `typing/bytes_layout.v`: `syn_tfbytes` (the fancy bytes of the untagged value of a field) is
  the per-field relation of `fields_fbytes` (so `syn_fbytes_struct` stays an iff for any
  registry), with `syn_tfbytes_of`, `syn_tfbytes_iff` (`reg_wf R ∨ syn_sized 𝔄`),
  `frepr_syn_top`, `syn_fval_top_sized`, `fields_fval_top`, `fields_fval_top_or`,
  `frepr_struct_top` (a represented struct value has untagged fields), `fv_top_nodyn_list`;
  `fields_frepr_iff` at `fv_top`; `syn_pbytes_sound` (an unsized field: `PBAny`);
  `fields_fbytes_map`, `fields_mcells_map`, `syn_bincl_struct_map` take `Forall syn_sized` of both
  field lists (internal; for an unsized field the bytes of the untagged contents are not related
  by `syn_bincl` of the field).
- Printed premises (Sized auto-approval: fields of a struct without an unsized tail, array
  elements, implicitly-sized generic parameters): `struct_subtype` and `struct_eqtype`
  (`TCForall Sized 𝔄l`, `TCForall Sized 𝔅l`), `array_subtype` (`Sized 𝔄`, `Sized 𝔅`),
  `examples/list.v` `list_subtype` / `list_eqtype` (`Sized 𝔄`, `Sized 𝔅`).
- Internal: `syn_bincl_array_map` (`syn_sized` of both), `syn_fval_array_to_list` (`Sized 𝔄`),
  `syn_fval_tstruct_eq` (the tagged form), `syn_fval_tstruct_of_inst` (`Sized 𝔅`),
  `gstruct_fval_field` (`fv_top fv = FVTuple fvs`, field at `fv_top`), `vbytes_grd_tstruct_tfield`
  and `_hfield` (no validity lemma needed any more), `syn_fval_struct_field` (field at `fv_top`),
  `bytes_frz_struct_unsized_field` (new), `bytes_grd_struct_field` (unsized field: no bytes),
  `fields_ty_check` (untagged fields; an unsized field passes the check at `never_mty`,
  `check_value_never`), `gstruct_mty_sized` (new), `fields_bytes_own_gcont` (at `fv_top`),
  `bytes_own_struct`, `val_own_struct`, `bytes_frz_struct`, `bytes_frz_g_struct(_split)`,
  `bytes_frz_tstruct_sized` (`bytes_exact.v`: `gcont_c_top`, `gcont_c_struct_top`,
  `gcont_g_top`, `gcont_g_struct_top`, `fields_bytes_frz_g_top`, `big_sepL2_zip_fmap_r`),
  `prfn_sval_fval`, `ffrepr_at` → struct, `sfrepr_array` (`bown_frepr.v`), `ty_fval_struct`
  (`ltype.v`: premise `fv_top <$> fvs = fvs`).

Also: `uninit.v` (`syn_tfbytes_iff` of the sized halves), `unsize.v` (`unsize_tail`: the metadata
of the tail, `syn_pmeta_sized`), `place_res_ops.v` (`vcleaf_rfn_fval_gen`: struct form, `Sized` of
the array elements), `place_memcpy.v` (the new `gtransit` conjunct), `ltype.v` (the struct case of
the unblocking of owned bytes and the struct with a slice tail: `fields_bytes_frz_g_top`,
`fields_bytes_frz_top`).

Done since (see "Stage 4" and "Closing"): the other roots (check that nothing below `PUniq` / `PShr` / `PResUniq`
still assumes a static tail offset), stage 4 (T5 (a) unsizing class and rules to `S<dyn Tr>`, whose
fancy value is `FVDyn vtable m (syn_fval x)` of the sized struct, `size_of_val` / `align_of_val`, the
method call on the tail, the free of `Box<S<dyn Tr>>`, `examples/dyn_tail.v`, `minirust-ops.md`
rows, manifest entries), the rename, the merge of `origin/main`, the closing.

Pattern for the remaining sites: a struct value's fancy value is `FVTuple (fv_top <$> fvs)` (no
tag for a sized struct: `syn_pmeta_sized`); the fields are untagged whenever something represents
them (`frepr_nodyn`, `gcont_c_top`, `frepr_struct_top`, `fields_bytes_frz_g_top`), or when they
are sized (`fields_fval_top`).

## Decision T7: a trait-object tail at a position without metadata

**Decided (user, 2026-12-24): option (a′)**, to be implemented only after two checks:
put Rust's `Sized` rule into the printed `lty_wfg` (`typing/lty_wf.v`): the children of
`SumLty` and `UnionLty`, the array elements (and the slice elements, if not already required),
and the non-last fields of a struct are `syn_sized`; then prove that a well-formed
`GStructLty` whose last field has `syn_kind` `MKVtable` is at a position with `wp_meta s = true`,
and derive the `GPField` conjuncts of `pctx_mokb` / `pctx_nend` with it. Checks:
1. no existing printed rule or example builds an enum / union place with an unsized payload /
   field, a slice / array place of unsized elements, or a struct place with an unsized
   non-last field;
2. every root position without metadata (`wp_meta = false`) already holds a sized type.

**Result of the checks (2026-12-24): (a′) needs more than stated; stopped before any edit of
`lty_wf.v`.**

- Check 1, concrete types: holds. No example or rule has a concrete enum, union, array or
  struct type with an unsized payload, field or element (every `slice_ty` / `dyn_ty` is a
  struct tail or behind a pointer; `git grep` of `enum_ty|union_ty|array_ty|struct_ty|
  tstruct_ty` with `slice_ty|dyn_ty|sliceₛ|dynₛ`). Slice, array, split and `AsArray` places
  already require `Sized` of their elements.
- Check 1, generic rules: fails. The rules that unfold a leaf of a generic enum, union or
  struct type into a compound place build exactly these places for any payload / field types,
  and `enum_ty`, `union_ty`, `gstruct_ty` put no `Sized` condition on their components. Under
  (a′) the well-formedness of their output needs `syn_sized` of the payloads / fields, which
  they cannot prove without a new premise. Through `lty_wfg_unfold_sum`,
  `lty_wfg_unfold_union`, `lty_wfg_unfold_struct`, `lty_wfg_ofres_sum_unfold`,
  `lty_wfg_tstruct_fplace` (the head fields of a struct with a slice tail):
  printed: `type_case_vplace_deep`, `type_case_oplace_res`, `type_case_oplace_res_view`,
  `type_case_vplace_res_view`, `type_shrblk_unfold_struct_instr`,
  `tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr`,
  `type_unfold_vplace_union_instr`, `type_union_invalidate_cell_vplace_instr`,
  `type_union_invalidate_vplace_instr`, `type_write_union_empty_instr`,
  `tctx_unfold_oplace_tstruct`; and through internal lemmas (`type_case_vplace_pshr_gen`,
  `ghost_unfold_vplace_struct`, `tctx_unfold_oplace_struct`, `ghost_unfold_oplace_tstruct`,
  `ghost_unfold_vplace_tstruct`) the rules `type_case_oplace_pshr`, `type_case_vplace_pshr`,
  `type_unfold_vplace_struct_instr`, `proj_field_unfold`, `type_unfold_vplace_tstruct_instr`,
  `proj_hfield_{own,uniq}_unfold`, `proj_t(c)index_{own,uniq}_unfold`, `tctx_unfold_oplace_array`
  and the examples that use `tctx_unfold_oplace_struct` directly (about 30). These would get a
  premise `Forall Sized` / `HForall Sized` of the components (concrete uses discharge it by
  `apply _`): a strengthening of about 20 printed rules, not in the approved list.
- The rule as stated is also too narrow in two places, where a struct with a trait-object
  tail can sit at a position without metadata:
  - the last field of a struct without an unsized tail (`GStructLty L false`, position
    `wpos_field s false true`, `wp_meta = false`): `gstructₛ L false 𝔄l` is `syn_sized` for any
    fields (`struct_meta`), so all its fields (not only the non-last ones) must be sized;
  - the payloads of an enum at any variant (`SumAnyLty`, `wpos_child`): enum payloads like
    those of `SumLty`.
- Check 2: fails. `lty_wf` starts at `wpos_top` (`wp_meta = false`) and does not require the
  root type to be sized. The roots of places in practice: owned locations (`PLocal` /
  `POwn`, the place type `OwnPtrLty`, a pointer) and values (`vplace_own0` of any other place
  type, e.g. `tctx_ty_to_vplace` gives `p ◁ₗ OfTy ty` for every `ty`). A value root of a struct
  type with a trait-object tail is excluded by nothing syntactic (only semantically: an unsized
  type has `never_mty`). Under (a′), `pctx_mok_of_wf` (arbitrary `c` at the root) would need
  either a root conjunct in `lty_wf` (`syn_sized` of the root, or of the root when it is a
  compound node; one more printed strengthening, and `tctx_ty_to_vplace` and the other rules
  that create value roots of generic types would need `Sized` unless the conjunct exempts
  leaves) or an internal premise (the first step of the context is a pointer, `PctxVRoot`, or
  the root is sized), to check at its ~35 calls.

Options:
- **(a) Recommended (the earlier recommendation).** The node condition in `lty_wknode`: a
  `GStructLty _ true lts` whose last field has `syn_kind` `MKVtable` only at a position with
  `wp_meta s = true`. It is local to the struct node, so it covers the root, the last field
  of a sized struct, `SumAnyLty` payloads and union fields at once, and it constrains no
  leaf: the generic unfold rules above are unaffected (the structs with an unsized tail that
  they build have a slice tail, kind `MKLen`, where the condition is vacuous by computation;
  a rule that changes a hole into such a struct proves `lty_wf_to` at the hole's position as
  today). One printed strengthening (`lty_wknode`, part of `lty_wfg` / `lty_wf`); only places
  Rust rejects are excluded; the `pctx_mokb` / `pctx_nend` conjuncts follow by the existing
  induction of `pctx_mok_of_wfg` / `pctx_nend_of_wfg`.
- (a′) extended: the `Sized` rule of the decision plus all fields of `GStructLty L false`,
  the `SumAnyLty` payloads and the root (a conjunct of `lty_wf` or an internal premise), and
  `Sized` premises on the ~20 printed unfold / case rules listed above.
- (a′) restricted to compound children: `syn_sized` only of the children that are not leaves
  (`lty_ileafb lt = false`); the unfold rules (which build leaves) are then unaffected, but
  every rule that unfolds a leaf at a child position into a compound node needs `syn_sized`
  of it (for a struct with a slice tail below an enum payload or a union field, e.g.
  `tctx_unfold_oplace_tstruct` in a context through `PSum`), and the root and the
  `GStructLty L false` / `SumAnyLty` cases remain as in (a′) extended.

## Decision T7: implementation and stop

**Decided (user, 2026-12-25): (a′) extended**, as an approved printed strengthening of
`lty_wfg` / `lty_wf`: `syn_sized` of the payloads of `SumLty` and `SumAnyLty`, of the fields of
`UnionLty`, of the array / slice / split / `AsArray` elements (already required), of all
fields of `GStructLty L false`, of the non-last fields of `GStructLty L true`, and of the root;
`Sized` premises on the printed generic unfold / case rules that need them (the ~20 rules
listed above, through the internal lemmas listed there, the `proj_*` unfold rules included);
then the lemma that a well-formed `GStructLty` with a trait-object tail is at a position with
`wp_meta s = true`, and the `pctx_mokb` / `pctx_nend` conjuncts from it. Stop conditions: the
root condition forces `Sized` premises on rules beyond the list (e.g. value-root rules such as
`tctx_ty_to_vplace` at unsized types used by examples), other printed rules beyond the list
need the premise, or an existing example stops typing.

What is implemented (commit "WIP (does not build): T7 (a′) extended …" on `dyn-tails-wip`; the
same change was first made on a checkout of `dyn-tails` and built with `make -k vos` / `make
-k vok` to list the failures):
- `lty_wfg` (`typing/lty_wf.v`): the struct arm `… ∧ Forall Sized (if u then removelast 𝔄l
  else 𝔄l) ∧ (wp_root s = true → Sized (gstructₛ L u 𝔄l))`; the sum arm `Sized (𝔅l !!ₗ i) ∧
  …`; the union arm `Sized 𝔅 ∧ …` for each valid field; the `SumAnyLty` arm `Sized 𝔅 ∧ …` for
  each component. The root condition is the conjunct of the struct arm: a struct at the root
  is sized. This is weaker than "the root is sized" (a leaf at the root may be unsized, as
  `tctx_ty_to_vplace` creates it at any type, and so may a slice place), and it is all that the
  lemma below needs (every other compound node at the root has a type of kind `MKThin` or
  `MKLen`). For it, `wpos_blk` and `wpos_open` keep `wp_root` of their node (the contents of a
  shared-blocked or opened node at the root count as the root): otherwise a shared-blocked
  unsized struct at the root would give an unsized struct at the root by
  `lty_wfg_shrblk_elim`. `wp_root` had no other use.
- New lemmas (`lty_wf.v`): `Forall_llookup`, the instance `sized_llookup` (`TCForall Sized
  𝔄l` gives `Sized (𝔄l !!ₗ i)`), `struct_fields_sized`, `syn_kind_tstruct`, `pctx_root_sized`,
  `pctx_kind_meta_of_wfg` (below the root, at a position without metadata, no node has kind
  `MKVtable`: the types there are sized, but the tails and contents, whose kind is that of their
  node), `lty_wfg_tstruct_vtable_meta`, `lty_wf_tstruct_vtable_meta` (a struct whose tail has kind
  `MKVtable` is at a position with `wp_meta = true`). `solve_lty_wf` handles `Forall` and the
  implication of the struct arm. The `pctx_mokb` / `pctx_nend` conjuncts are not added yet
  (they come with `PETail` in `pctx_place`).
- `lty_wf.v` is checked (`cgk`); repaired: `place_resolve.v`, `place_read.v`,
  `place_res_rslv.v`, `place_deep.v`, `place_own.v` (the internal lemmas `lty_wfg_unfold_struct`
  / `_sum` / `_union`, `lty_wfg_ofres_sum_unfold` take the premises; `type_case_vplace_deep`,
  `type_case_oplace_res`, `tctx_unfold_oplace_struct` take `TCForall Sized 𝔄l`).
- Not yet repaired (first errors of `make -k vok` on `dyn-tails` + this change): `pctx_acc.v`
  654 (pattern, fixed, not rechecked), `place_res.v` 142 (`pctx_root_sized` needs its context
  explicitly), `place_res_view.v` 688, `place_sum_any.v` 390 (below), `place_fat.v` 1769
  (`lty_wfg_tstruct_fplace`: head fields), `place_forget_gen.v` 273 (`lty_wfg_plug_retype_any`:
  `syn_sized (ulmₛ 𝔅)` of a sized hole), `place_proj.v` 578 (below), `place_pshr.v` 1866,
  `place_puniq.v` 626, `place_res_case.v` 807, `place_share_comp.v` 3030, `place_shrblk_conv.v`
  258 (its rule already has `forallb syn_sized 𝔄l`), `place_union.v` 895, and the examples
  `maybe_moved.v` 206, `sum_any.v` 100, `sum_any_uniq.v` 94 (hand-written `lty_wf_to` proofs of
  concrete components: they need `Sized` of the concrete payloads, e.g. `repeat constructor`;
  they still type). All of these are in the approved list or internal, except the items below.

**Stop: printed items beyond the approved list need the premise.**
1. `tctx_oplace_ofty_sumany` (printed, `@check`): it unfolds a leaf `OfTy (enum_ty EL tyl)`
   into `SumAnyLty EL (hmap OfTy tyl)` for any payload types. With `Sized` of the `SumAnyLty`
   components it needs `TCForall Sized 𝔄l` (no semantic way out: the value of the enum only
   tells the variant of the value).
2. `lty_wf_to_sum_sumany` and `lty_wf_to_sum_sumany_uk` (printed, `@check`: the side condition
   of the joins `tctx_oplace_sum_sumany`, `type_sum_sumany_*`): from a `SumLty` at variant `i`
   (which gives `Sized` of payload `i` only) to the `SumAnyLty`, they need `Sized` of every
   payload (implemented as a premise `∀ j, Sized (𝔄l !!ₗ j)`). The join rules themselves are
   unchanged (they take `lty_wf_to` as a premise, computed in the examples).
3. `proj_ctx` and `proj_unf` (printed inductives, `@print`): their constructors carry the side
   conditions of the `proj_*` unfold rules. `pj_field` has `syn_sized 𝔄 = true ∨ (u = true ∧
   𝔄la = [])` for the projected field only; the struct it unfolds needs `Sized` of all fields
   but the tail (`lty_wfg_proj_view_gen`, `place_proj.v` 578), so `pj_field` (and the
   constructors of `proj_unf` that unfold structs with a slice tail, `pu_hfield_own` /
   `pu_hfield_uniq`, `pu_t(c)index_*`) need the premise, e.g. `Forall Sized (if u then
   removelast (𝔄lb ++ 𝔄 :: 𝔄la) else 𝔄lb ++ 𝔄 :: 𝔄la)` replacing the present one (it implies
   it), discharged by `solve_field_sized` / `solve_proj_side`. This is the premise of "the
   `proj_*` unfold rules" of the approved list, but placed in printed inductives.

Not affected: the root (value roots of unsized leaves such as `tctx_ty_to_vplace` keep no
premise, by the struct-only root condition); no example stops typing so far (the three
example proofs above only need the concrete `Sized` facts). The join rules
`tctx_oplace_sum_sumany`, `type_sum_sumany_oplace_instr`, `type_sum_sumany_vplace(_skips)_instr`
keep their statements.

Options for the user:
- (i) Approve items 1–3 as part of (a′) extended (then: finish the repairs above, then 3a / 3b).
- (ii) Drop `SumAnyLty` from the `Sized` rule (items 1 and 2 disappear): its components are not
  reached by a context step, so `pctx_kind_meta_of_wfg` does not need them; but the case on an
  enum at any variant (`lty_wf_to_sumany_sum`, `SumAnyLty` → `SumLty` at `j`) then needs `Sized`
  of component `j` as a premise of the printed `type_case_vplace_sumany_deep` /
  `tctx_oplace_sumany_sum` / `type_sumany_sum_vplace_instr` instead (to check).
- (iii) Option (a) of T7 (the node condition in `lty_wknode`), which needs none of these
  premises.

**Decided (user, 2026-12-25): option (i).** Items 1–3 are approved as part of (a′) extended:
`tctx_oplace_ofty_sumany` gets `TCForall Sized 𝔄l`; `lty_wf_to_sum_sumany` and
`lty_wf_to_sum_sumany_uk` get `∀ j, Sized (𝔄l !!ₗ j)`; the constructors of `proj_ctx` /
`proj_unf` (`pj_field`, `pu_hfield_own` / `pu_hfield_uniq`, `pu_t(c)index_*`) require the
non-tail fields sized (e.g. `Forall Sized (if u then removelast … else …)`), replacing the
weaker present condition. Also reported and not objected to: the root condition only for a
struct at the root, and `wpos_blk` / `wpos_open` keeping `wp_root`. Any further printed item
that needs the premise is a stop condition.

## Decision T7 (i): implementation and second stop (2026-12-25)

Branch `t7-wip` (from `dyn-tails` 06e3b47a, without the stage-3a changes; merged into
`dyn-tails-wip`): the T7 change of commit d9432fd7 applied to `dyn-tails`, plus the repairs. With
it, `make -j16 vos && make -j16 vok` is green (see the commit). The repairs needed the `Sized` premise on two printed items outside the approved list
(below), approved on 2026-12-25; the state is on `dyn-tails`.

Printed changes (all strengthenings by `Sized` premises; approved by T7 (a′) extended / (i)
unless marked):
- `lty_wfg` / `lty_wf`: the `Sized` conjuncts of "Decision T7: implementation and stop"; `wpos_blk`,
  `wpos_open` keep `wp_root`.
- `TCForall Sized 𝔄l` (the payloads / fields): `type_case_vplace_deep`, `type_case_oplace_res`,
  `type_case_oplace_res_view`, `type_case_vplace_res_view`, `type_case_vplace_pshr`,
  `tctx_oplace_ofty_sumany` (item 1), `type_unfold_vplace_union_instr`,
  `type_union_invalidate_vplace_instr`, `type_union_invalidate_cell_vplace_instr`,
  `type_write_union_empty_instr`, `tctx_unfold_vplace_shr_union`,
  `type_unfold_vplace_shr_union_instr`, `type_unfold_vplace_struct_instr`,
  `tctx_unfold_oplace_tstruct`, `type_unfold_vplace_tstruct_instr` (the head fields);
  `type_shrblk_unfold_struct_instr` keeps its `forallb syn_sized 𝔄l` (unchanged statement).
- `lty_wf_to_sum_sumany`, `lty_wf_to_sum_sumany_uk`: `∀ j, Sized (𝔄l !!ₗ j)` (item 2).
- `proj_ctx`: `pj_field` has `Forall Sized (if u then removelast (𝔄lb ++ 𝔄 :: 𝔄la) else 𝔄lb ++ 𝔄
  :: 𝔄la)` instead of `syn_sized 𝔄 = true ∨ (u = true ∧ 𝔄la = [])` (item 3; the old condition
  follows, `struct_field_sized_or_tail`); `proj_unf`: `pu_tindex_own`, `pu_tindex_uniq`,
  `pu_tcindex_own`, `pu_tcindex_uniq` get `TCForall Sized 𝔄l`, `pu_hfield_own`, `pu_hfield_uniq`
  get `TCForall Sized (𝔄lb ++ 𝔄h :: 𝔄la)` (item 3). `solve_field_sized` solves the new premise of
  `pj_field` for concrete fields.
- **Approved (user, 2026-12-25):** `type_unfold_vplace_array_instr` (printed, `@check`) gets `Sized 𝔄`
  (the elements of the array; it is `type_unfold_vplace_struct_instr` at the array layout, whose
  fields are `replicate n 𝔄`).
- **Approved (user, 2026-12-25):** the constructor `pu_field` of the printed `proj_unf` gets `TCForall
  Sized (𝔄lb ++ ℭ :: 𝔄la)` (the fields of the sized struct it unfolds, through
  `proj_field_unfold`); not in the parenthesized list of item 3.
- **Example (approved, user, 2026-12-25):** `examples/union_generic.v` (`union U<T> { a: T, b: u32 }` for a generic
  `T`) now assumes `Sized 𝔄` in its section (Rust's implicit bound `T: Sized`), for
  `type_write_union_empty_instr`. The other examples only needed concrete `Sized` facts
  (`sum_any.v`, `sum_any_uniq.v`, `niche_moved.v`, `maybe_moved.v`, `box_conv.v`: proof scripts).

Internal lemmas changed: `lty_wfg_unfold_struct` / `_sum` / `_union`, `lty_wfg_ofres_sum_unfold`,
`lty_wfg_tstruct_fplace` (also `wp_root s = false`), `lty_wf_to_unone` (its premise gets `wp_root s
= false`), `lty_wfg_proj_view(_gen)` (`wp_root s0 = false`), `tctx_unfold_oplace_struct`,
`tctx_unfold_oplace_array`, `ghost_unfold_vplace_struct`, `ghost_unfold_vplace_tstruct`,
`ghost_unfold_oplace_tstruct`, `type_case_vplace_pshr_gen`, `type_case_vplace_pshr_root`,
`type_case_oplace_pshr`, `type_unfold_oplace_struct_instr`, `type_unfold_oplace_union_instr`,
`type_union_invalidate_oplace_instr`, `type_union_invalidate_cell_oplace_instr`, the
`proj_*_unfold` lemmas of `place_proj.v`. New: `Forall_llookup(_2)`, `sized_llookup`,
`sized_replicate`, `Forall_sized_forallb`, `pctx_gpos_root`, `pctx_gpos_uend_root`,
`pctx_root_retype_sized` (renamed from the clashing `pctx_root_sized` of `lty_wf.v`),
`pctx_root_sized_retype` (`place_forget_gen.v`), `struct_field_sized_or_tail`,
`edt_okk_ofty_sized` (`elaborated_drop.v`: a tree at a leaf is at a sized type, so the printed
`edt_okk` needs no premise).

Options for the user:
- (i) Approve `type_unfold_vplace_array_instr` (`Sized 𝔄`) and `pu_field` (`TCForall Sized …`),
  and the `Sized 𝔄` assumption of `union_generic.v`; then the `t7-wip` state goes onto
  `dyn-tails`, and the work continues with the `pctx_mokb` / `pctx_nend` conjuncts and 3a / 3b.
- (ii) Avoid the premise of `type_unfold_vplace_array_instr` by requiring `Sized 𝔄` in `array_ty`
  (or `ArrayLen`): a different printed change (of a type), not recommended.

**Decided (user, 2026-12-25): option (i).** Approved: `Sized 𝔄` on
`type_unfold_vplace_array_instr`; `TCForall Sized (𝔄lb ++ ℭ :: 𝔄la)` on the constructor `pu_field`
of `proj_unf`; `examples/union_generic.v` assuming `Sized 𝔄` in its section. The `t7-wip` state
is on `dyn-tails`.

**Standing approval (user, 2026-12-25): the `Sized` auto-approval.** A `Sized` premise on any
printed item is approved wherever Rust would also require `Sized` (enum payloads, union fields,
array / slice elements, non-tail struct fields, implicitly-`Sized` generic parameters, …); no stop
is needed for these, and each is listed in the closing classification as "approved (Sized
auto-approval)". A `Sized` premise where Rust would not require it (behind a pointer, a struct
tail, a `?Sized` position) is still a stop condition.

## The options of T7 as first presented

Found while repairing `pctx_xacc.v` (`pctx_hole_offset_hoffset`) and checking the design of
`pctx_bptrs_pe_wp` ("`c = true` at a dyn tail, to require in `pctx_mok`, from the
well-formedness"). Two places need that a field step into the tail of a struct whose tail has a
trait object (`syn_kind 𝔄 = MKVtable`, where `struct_goffset` depends on the metadata) happens only
where the program has the metadata of the struct (`wp_meta s = true`: on a tail path below a
dereference):
- the program: `PETail` computes `AlignOfOp ls` of the metadata of its operand (`pe_wp true`),
  so `pctx_bptrs_pe_wp` needs `c = true` there (`pctx_mok`);
- the regions of unfolded unions: the exclusive bytes (`pctx_excl`, the printed `lty_excl`, at
  static offsets: `lty_excl_plug`) must be at the locations of the hole (`pctx_hole_offset`, at
  the metadata of the value): `pctx_hole_offset_hoffset` (`pctx_xacc.v`; used by the writes into
  union fields, `pctx_xacc.v` ~929, ~1179, and `place_res_ops.v` ~422, ~1803, ~1870). Below a
  union, `wp_meta = false` at every position down to the next pointer step.

`lty_wfg` (printed) has no such condition: a `GStructLty` with a trait-object tail is
well-formed at any position (a union field, an enum payload, an array element), so neither
`pctx_mok_of_wfg` nor `pctx_nend_of_wfg` can give it. Rust rejects such types (union fields,
enum payloads and array elements are sized); the value of a union field of such a type would be
junk.
- **(a) Recommended.** A node condition in `lty_wknode` like the one of the splits at
  `EndLength` (`px_end px = true → wp_meta s = true`): a struct place type whose tail type has
  kind `MKVtable` only where the program has the metadata (`GStructLty _ u lts`: `u = true →
  syn_kind (last field) = MKVtable → wp_meta s = true`). A strengthening of the printed
  `lty_wfg` / `lty_wf` that excludes only places Rust rejects; no existing rule or example is
  affected (they have no trait-object tails). Then `pctx_mokb` gets `u && hnilb la &&
  bool_decide (syn_kind 𝔄 = MKVtable) → c = true` at `GPField` and `pctx_nend` the same with
  `False` (both internal), from `pctx_mok_of_wfg` / `pctx_nend_of_wfg`.
- (b) The same condition as a separate premise of the rules that use `PETail` or unions (many
  printed rules change instead of one definition).
- (c) No condition: `pctx_place` uses `PETail` only where the flag `c` holds and `PEField` at the
  static offset elsewhere; the locations of a dyn tail without metadata would not be those of
  the program, so `pctx_bptrs_pe_wp` and `pctx_hole_offset_hoffset` fail (not an option).

## Next steps

All stages are done (see "Status", "Stage 4: what it contains" and "Closing (2026-12-26)"); the
merge of `dyn-tails` into `main` is left to the user. Known limits: a struct with a trait-object
tail at the whole referent of a unique borrow cannot be unfolded into its fields (`lty_uknode` at
`UTail` admits only slice tails; `&mut s.y` for `s: &mut S<dyn Tr>` needs a unique-borrow version of
`tctx_unfold_oplace_tstruct_vt`); the drop of the trait-object leaf itself leaks its concrete value
(no drop glue in vtables, as for `Box<dyn Tr>`).

The abbreviation rename (as on `main`: `off` → `offset`, `ovf` → `overflow`, `vt` → `vtable`,
`MKVt` → `MKVtable`, `PMVt` → `PMVtable`, …) was applied on this branch (2026-12-26) with
`rename-abbrevs.py` before the merge of `origin/main`. By hand first: `tail_offa` →
`tail_offset_of_align` (with `wp_tail_offset_of_align`, `tail_offset_of_align_closed`); the script
then renamed `tail_off` → `tail_offset` (the `GLOBAL CLASH` it reports is the name `tail_offset` in
comments, MiniRust's `TupleHeadLayout::tail_offset`, of which the Coq `tail_offset` is the
translation). The reported local clashes are harmless and are resolved as on `main`: a binder
named like its type (`(vtable : vtable)` in `lang/heap.v` 1504, `lang/lang.v` 182 and 399,
`lang/minirust_ops.v` 281 and 389) and the word "offset" in a comment next to the renamed
variable `off` (`lang/minirust.v` 840, `lang/proofmode.v` 434).

Each step built clean (`make -j16 vos && make -j16 vok`) and committed; closing checks as in
`vtables-handover.md`.
