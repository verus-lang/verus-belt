# Dyn tails (option (a)): handover

Branch `dyn-tails` (from `main` b61c1700). Goal: structs whose unsized tail is a trait object
(`struct S { x: u32, y: dyn Tr }`, `Box<S>`, `&S`, `&mut S`), with the offset of the tail
computed from the metadata as in MiniRust. Background: `vtables-handover.md`, sections "Dyn
tails: blocked on a design choice" and "Dyn tails, option (a): plan and estimate
(2026-12-15)"; `vtables.md` §11 (decisions of 2026-12-14 and 2026-12-15).

Approved (user): option (a), value-dependent tail offsets (the metadata through the bytes
layer, the struct types and the place layer; `AlignOfOp` at run time), owned roots first, then
the other place kinds. Approved printed change: a metadata argument on `struct_goff`,
`struct_goffs`, `tstruct_goffs`, `pctx_hole_offset`, `drop_boxes` (values unchanged without
trait objects). Removing the stage-2 "no dyn tails" restriction of `lm_wf` is a weakening.

## Status

| stage | status |
|---|---|
| 0 re-check of the plan against `main` b61c1700 | done (this file); decisions T1–T5 taken (user, 2026-12-24) |
| 1 language (`PETail`) | done: `PETail hend ls p`, `tail_off` (the `align_up` by `IntOp` on `usize`), `pe_tok`, the `pe_wp` case, closedness, substitution, `wp_tail_off`, `wp_pe_place` (`typing/place_expr.v`); `vos` + `vok` green |
| 2 bytes layer, struct types, undo the restriction | not started (recipe in "Next steps") |
| 3 place layer | not started |
| 4 rules and examples | not started |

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
VerusBelt has all the pieces: `hl_tail_off H ta = align_up (sl_size H) ta` (`sl_size` is
MiniRust's `end`), `AlignOfOp ls` (MiniRust's `ComputeAlign`, state-reading, with the
`LSTail` recursion into `LSDyn`), `lm_vmty` of `LMTail` (the value-dependent MiniRust type,
already at the dynamic alignment), and `PMVt vt m` carries the MiniRust type `m` of the
concrete value, so the tail offset is a pure function of the metadata
(`hl_tail_off H (mty_align (lm_vmty tm pm))`).

## Re-check of the 2026-12-15 plan against `main` b61c1700

What changed since the plan, and its effect:

- **Places are MiniRust place expressions** (`typing/place_expr.v`): `pe_place_a` /
  `pe_place_p` evaluate to `[ptr; aligned]`, each dereference checks the alignment of its
  referent at run time (`pe_align`: `AlignOfOp ls` of the metadata for `LSDyn` / `LSTail`),
  and `pe_wp` has the obligation `pe_dok` of each dereference. `PEField off k p` already
  keeps a wide metadata of kind `MKVt` (`widen`); only its offset is static. Effect: the
  largest risk of the old plan is gone. The old plan expected the vtable to be missing at the
  evaluation of a place below unique borrows and shared references; today every dereference
  already owns `pm_vt_own pm` of its referent (`vptr_okm`, discharged by `vptr_okm_dok` from
  `wp_align_of_meta`), and along a tail path the metadata of the tail is that of the nearest
  dereference above it (`PEField` of a wide kind keeps it). The run-time tail offset reuses
  `wp_align_of_meta` with the same persistent `pm_vt_own`. No change to the nodes of
  `PUniq` / `PShr` (`uniq_node`, `shr` views) is needed.
- **`PLocal` / `POwn`**: locals are sized, so a dyn tail is only below a checked dereference
  (`POwn`, `PUniq`, `PShr`, `PResUniq`).
- **`MPtr (pt : ptr_type)`, `VWPtr`, `ConstructWideOp pt`**: `widen` already builds the wide
  pointer of kind `MKVt` of a tail.
- **`check_value` at loads, the `ty_check` law, liveness premises**: no effect (an unsized
  value is never loaded; the tail offset adds no memory access).
- **P3 joins, the known-variant rules, ProphecyGhost, untyped `MemCopy`**: no effect (no
  offsets of struct tails).
- **New files that use the offsets**: `bmask_plug.v` (63 uses) and `pctx_retype.v` (31) are not
  in the old file list. Current counts (uses of `struct_goff`, `struct_goffs`,
  `tstruct_goffs`, `tstruct_toff`, `pctx_hole_offset`, `drop_boxes`, `PEField`): 40 files, the
  largest `pctx_tree.v` 96, `bmask_plug.v` 63, `place_resolve.v` 62, `lpath.v` 35,
  `pctx_retype.v` 31, `place_res_ops.v` 28, `pctx_acc.v` 23.
- **`pctx_hole_offset K x` and `pctx_thin_ptr K n x l` already take the value `x` of the
  root**: the metadata of a struct is `syn_pmeta` of its value, so these two need no new
  argument; only their bodies pass the metadata to `struct_goff`.

## Updated plan

The tail offset with metadata (stage 2):
`tstruct_goffs L 𝔄l pm` ends with `hl_tail_off H (tail_align 𝔗 pm)`, where
`tail_align 𝔗 pm := if lm_hasdyn (syn_meta 𝔗) then mty_align (lm_vmty (syn_meta 𝔗) pm) else
syn_align 𝔗`. For a tail without a trait object this is the present offset by computation
(no rewriting in the existing proofs of slice tails), and at a valid metadata both branches
agree with MiniRust (`compute_align` of a slice is its static alignment). `struct_goffs L u
𝔄l pm`, `struct_goff L u 𝔄l pm j`, `tstruct_toff` follow.

1. **Language** (1 day; `typing/place_expr.v`, `lpath.v` for the WP lemmas). A new place step
   for the tail of a struct whose tail layout has a trait object (decision T1), its programs
   (the pointer of the struct is evaluated, its metadata gives the alignment by `pe_align`, the
   offset is `align_up` of the end of the head, the metadata is kept), its `pe_wp` case (an
   obligation as `pe_dok`: the offset program evaluates to `hl_tail_off H (mty_align
   (lm_vmty tm pm))`, discharged from `pm_vt_own pm` by `wp_align_of_meta`), `pe_closed`,
   `pe_pclosed`, `pe_subst`, `wp_pe_place`.
2. **Bytes layer and struct types** (3–5 days; `lstate.v`, `bytes_layout.v`, `bytes_exact.v`,
   `pbrel_nodes.v`, `tstruct_ty.v`, `tstruct_fields.v`, `tstruct.v`, `uninit_lm.v`,
   `syn_type.v`, `minirust.v`). The metadata argument above (approved). Undo the stage-2
   restriction: `lm_wf`, `lm_wfb`, `lm_wfb_nc` (the `lm_hasdyn tm` conjunct), `gtail_meta`
   (`LMTail` for a tail with a trait object, not `LMInvalid MKVt`). Then repair
   `syn_meta_tstruct`, `syn_vmty_tstruct`, `tstruct_valid_nodyn`, `ls_size_align_lm`, the
   ownership of `gstructₛ` values with a dyn tail (the tail at `tstruct_toff L 𝔄l (mty_align
   m)` of the value's metadata), `ty_gho_pers_vt` of the struct type (its `syn_vts` already
   lists the tail's).
3. **Place layer** (2–3 weeks; `lpath.v`, `ltype.v`, `pctx_acc.v`, `pctx_tree.v`,
   `pctx_xacc.v`, `pctx_retype.v`, `bmask_plug.v`, `bown_obs.v`, `bown_frepr.v`,
   `place_fat.v`, `place_pshr.v`, `place_share_comp.v`, `place_res_view.v`,
   `place_res_ops.v`, `place_resolve.v`, `place_forget_gen.v`, `place_own.v`,
   `elaborated_drop.v`). `pctx_place` uses the new step for a dyn tail (T1); `pctx_thin_ptr`,
   `pctx_hole_offset`, `lty_omem`, `GPField` frames take the metadata of the struct value
   (`pctx_rpmeta` / `syn_pmeta`); the WP lemma of the place of a context (the evaluation of
   `pctx_place K r` to `pctx_thin_ptr K n x l`) keeps the `pm_vt_own` of the nearest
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
- (b) Generalize the offset of `PEField` (`PEField (off: field_off) k p`, `field_off := FOConst
  n | FOTail hend ls`): one constructor, but every printed `PEField (…)` (`pctx_place`, `edrop`)
  changes, and every proof that computes `PEField off`.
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
  (`syn_pmeta`) passed to `struct_goff`;
- `lty_excl` (no value): `struct_goffs L u 𝔅l PMThin`; its value for a struct with a dyn tail
  is junk, which is harmless since `lty_excl` is only used below unions, whose fields are
  sized;
- `edrop` (sized structs only, `struct_goff L false …`): the argument `PMThin` (any metadata
  gives the same value);
- `pctx_place` (T1).
Recommended: accept as consequences of the approved change (classified "approved" at the
closing).

**T5. Unsizing to a struct with a dyn tail** (stage 4). `Unsize` has `unsize_kind : syn_kind
𝔄' = MKLen` and the metadata `PMLen n`.
- **(a) Recommended.** A new class for the unsizing to a dyn tail (metadata `PMVt vt m`, the
  pin of the impl as `type_unsize_dyn_shr_instr`) and new rules for boxes and shared
  references: new items only.
- (b) Generalize `Unsize` to a metadata: a change of the printed class and of its rules.

Unchanged printed definitions (checked): `ls_size_align`, `hl_tail_off`, `tail_sized_layout`,
`struct_hlay`, `syn_meta` (its body; `gtail_meta` changes), `lm_hasdyn`, `pe_addr`, `pe_ptr`,
`pe_align`, `pctx_vexpr`, `pctx_vptr`, `proj_place`, `pctx_bset`, `pctx_bget`, the statements
of the struct place rules (stated through `pctx_plug` / `pctx_vexpr`).

## Printed changes of the plan, classified

| item | change | class |
|---|---|---|
| `struct_goff`, `struct_goffs`, `tstruct_goffs` | metadata argument | approved |
| `pctx_hole_offset` | body passes the metadata of `x` (no new argument needed) | approved |
| `drop_boxes` and the 6 rules that use it | metadata expression argument (T3 (a)) | approved (T3 (a), 2026-12-24) |
| `lm_wf`, `lm_wfb`, `lm_wfb_nc`, `gtail_meta`, `wf_lm`, `mk_wf_lm` | dyn tails allowed | pure weakening (the restriction removed) |
| `place_expr`, `pe_kind`, `pe_place_a`, `pe_place_p` | new constructor (T1 (a)) | approved (T1 (a), 2026-12-24) |
| `pctx_place` | new case for a dyn tail (T1 (a)) | approved (T1 (a), 2026-12-24) |
| `pctx_thin_ptr`, `lty_excl`, `edrop` | body passes a metadata (T4) | approved (T4, 2026-12-24) |
| unsizing to `S<dyn Tr>` | new class and rules (T5 (a)) | new items |
| examples, `size_of_val` of a dyn-tail struct | new | new items |

## Stage 1: what it contains

`typing/place_expr.v`: the constructor `PETail hend ls p` (kind `MKVt`); `tail_off hend ls d`,
the program `hend + (a - hend mod a) mod a` (`IntOp IAdd/ISub/IRem` on `usize`) for the
alignment `a` computed by `pe_align ls d` (bound to `"t"`), which is `align_up hend a`; the
programs of `pe_place_a` (the pointer of `p` is evaluated, the address is its thin pointer
offset by `tail_off`) and `pe_place_p` (`widen MKVt` with the offset `tail_off`); the `pe_wp`
case (`pe_wp true` of `p`: the metadata has kind `MKVt`, and some `a` with `0 < a`,
`hend + a` in the range of `usize` and `pe_tok E ls l pm a`, the WP of `pe_align` evaluating to
`#a`; the place is at `l +ₗ align_up hend a` with the metadata `pm`); `pe_closed`,
`pe_pclosed`, `pe_subst`, `pe_place_subst`, `pe_wp_mono`, `pe_wp_fupd`, `wp_tail_off`,
`wp_pe_place`. `pe_tok` is discharged from `pm_vt_own pm` by `wp_align_of_meta` (`lpath.v`);
that lemma belongs to stage 3, with the use of `PETail` in `pctx_place`.

## Next steps (stage 2 onward)

Stage 2, recipe:
1. `typing/lstate.v`: `tail_align 𝔗 pm := if syn_kind 𝔗 is MKVt then mty_align (lm_vmty
   (syn_meta 𝔗) pm) else syn_align 𝔗` (T2, with `syn_kind` in place of `lm_hasdyn`: the same
   value by `syn_kind_nodyn` / `lm_hasdyn_kind`, and `syn_kind` computes for `sliceₛ` and for
   concrete field lists, so slice tails reduce by `simpl`); `tstruct_goffs L 𝔄l pm`,
   `struct_goffs L u 𝔄l pm` (the metadata last); `typing/bytes_layout.v`: `struct_goff L u
   𝔄l pm j`; `tstruct_toff` likewise; `tstruct_goffs_snoc` with `tail_align 𝔗 pm` and a
   companion `tail_align_nodyn : syn_kind 𝔗 ≠ MKVt → tail_align 𝔗 pm = syn_align 𝔗`.
2. The argument at the about 210 term uses in 25 files: a mechanical insertion after the
   third argument of `struct_goff` / `struct_goffs` and the second of `tstruct_goffs` (a
   small parser of balanced arguments; skips `rewrite /…` and comments; a dry run found only
   4 sites it cannot parse, all in comments or tactic lists). Sites with a struct value `x` in
   scope get `(syn_pmeta x)` (`pctx_thin_ptr`, `pctx_hole_offset`, `lty_omem`, the bytes of
   `gstructₛ` values, `GPField` frames); sites without one that are only about sized structs
   or unions get `PMThin` (`lty_excl`, `edrop`, `struct_off` of `u = false`). Expect breakage
   at `rewrite tstruct_goffs_snoc` followed by facts about `syn_align` (add
   `tail_align_nodyn` or `simpl` for a slice) and at `change (struct_goffs …)` patterns.
   Alternative with clean checkpoints at every file: add the new functions under temporary
   names, migrate file by file, then delete the old ones and rename.
3. Undo the restriction (`lm_wf`, `lm_wfb`, `lm_wfb_nc`, `gtail_meta`), then repair
   `syn_meta_tstruct`, `syn_vmty_tstruct`, `tstruct_valid_nodyn`, `ls_size_align_lm`,
   `gstruct_mty_cases` (`struct.v`), `pbrel_tstruct_tail` (`pbrel_nodes.v`, its
   `lm_vmty_align` premise becomes the metadata of the value).

Then stage 3 (owned roots first), stage 4, each built clean (`make -j16 vos && make -j16
vok`) and committed; closing checks as in `vtables-handover.md`.
