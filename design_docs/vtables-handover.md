# Trait objects and vtables: handover

Branch `vtables` (from `main` efaaa3d1). Design: `vtables.md` (refreshed 2026-12-13; §2.1 lists
the changes of the refresh, §13 the staged plan). This file records the state of each stage
and the next steps, so that the work can be continued from a clean commit.

## Status per stage

| stage | status |
|---|---|
| 0 refresh of `vtables.md` | done (commit "vtables.md: refresh against main …") |
| 1 language | in progress, **uncommitted**: the changes below are in the working tree of the worktree (21 files, about +550/−180 lines; a copy of the diff is in `~/vb-scratch/vtables-stage1-wip.patch`). They contain no `admit`. Built up to `typing/place_expr.v`; the next failing file is `typing/lpath.v` |
| 2 syntactic type | not started |
| 3 semantic type | not started |
| 4 `&shr` / `Box` rules | not started |
| 6 examples, docs | not started |
| 5 `&mut dyn` calls | not started |
| D8 `&mut T → &mut dyn` | not started (design open, see `vtables.md` §11) |

## Stage 1: what it contains

- `lang/minirust.v`: `PMVt vt m`, `MKVt`, `pm_kind` as a match; `LMDyn` with its cases
  (`lm_align`/`lm_mty` = 1 / `never_mty 1`, `lm_kind = MKVt`, `lm_vmty LMDyn (PMVt _ m) =
  vt_mty m`, `cell_meta LMDyn = uninit_meta LMDyn = LMInvalid MKVt`, `lm_wf` true, `lm_wfb`
  false); `lm_hasdyn` (a trait object or a struct with a trait-object tail), the premise of
  `lm_vmty_align`, `lm_vmty_cell_meta`, `lm_vmty_size_uninit_meta`; `vt_mty`, `vt_mty_wf`;
  `pad_mty` moved before `lm_vmty`.
- `lang/minirust_ops.v`: `VtSizeOp`, `VtAlignOp`, `VtMethodOp i`; `vtable`; `vt_op_eval`,
  `vt_op_eval_un_op`; `meta_cmp` on vtable pointers; `pm_mval (PMVt vt _) = VPtr vt`;
  `ls_size_align_lm` with `lm_hasdyn lm = false`.
- `lang/fvalue.v`: `FVDyn vt m fv` (no `frepr` case; `fv_cells` passes through,
  `fv_unlift` is `None`), `fv_top`.
- `lang/lang.v`: `fn_entry` (`FEFn` / `FEVt`), `st_fns : gmap block (Z * fn_entry)`,
  `VtAlloc sz al e` (+ context, subst, closedness, `expr_beq`), `vt_lookup`, `VtAllocS`,
  `VtAllocOomS`, `UnOpVtS`; `FnLoadS` on `FEFn`.
- `lang/heap.v`: `l ↦ᵛᵗ vt`, `heap_fe_alloc`/`heap_fn_alloc`/`heap_vt_alloc`,
  `heap_fe_lookup`/`heap_vt_lookup`, `heap_fe_valid`/`heap_vt_valid`, `heap_fe_addr_ne`.
- `lang/lifting.v`: `wp_vt_alloc`, `wp_vt_op`, `wp_vt_size`, `wp_vt_align`, `wp_vt_method`.
- `lang/tactics.v`, `lang/adequacy.v`: the new expression and entry type.
- `prophecy/pbrel.v`: `ptr_val_Some` with the new case.
- `typing/`: `gcont.v` (induction patterns), `type.v` (`pm_valid (PMVt vt _) = ptr_valid vt`,
  `ptr_val_vvalid`), `bytes_layout.v` (`ptr_vbytes_valid`), `uninit_lm.v` (`uninit_of`,
  `syn_pmeta_uninit_of`, `uninit_meta_vmty_decode` and `lm_valid_uninit_meta` with
  `lm_hasdyn lm = false`), `pcell.v`, `pbrel_nodes.v`, `ltype.v` (`syn_msize_vmty`,
  `ls_size_align_msize`), `place_forget_gen.v`, `uniq_drop.v` (`syn_meta_nodyn` at the
  restricted lemmas), `place_expr.v`: a place expression of kind `MKVt` is wide like one of
  kind `MKLen` (`ptr_addr`, `pe_ptr` of a `PEField` tail, `pe_wp`: the tests `k = MKLen`
  became `k ≠ MKThin`, and the metadata of a tail field is kept for both wide kinds).
- `prophecy/syn_type.v`: `vt_fat_mty`, `ptr_mty` / `ptr_value` / `ptr_val` cases,
  `vt_fat_mty_wf`, `ptr_mty_wf`; `pm_vt_invalid` (the metadata of the invalid types of kind
  `MKVt`: `ulm_pmeta MKVt`, `pcell_pmeta MKVt`); `gtail_meta` of a trait-object tail is
  `LMInvalid MKVt`; `lm_wfb_nodyn`, `gtail_meta_nodyn`, `syn_meta_nodyn` (no syntactic type
  has `LMDyn` yet), `syn_pmeta_vt`.

`syn_meta_nodyn` and `syn_pmeta_vt` hold only until `dynₛ` exists: stage 2 replaces their uses
(`syn_vmty_align`, `ty_vmty_align`, `syn_meta_tstruct`, `syn_vmty_tstruct`,
`syn_pmeta_uninit_of`, `cell_id_pmeta`, `pbrel_nodes.v`) by the value-dependent alignment and
by premises on internal lemmas, as planned in `vtables.md` §5, §13.

## Findings of stage 1 (recorded in `vtables.md` §2.1, §4, §5)

- A transparent `frepr` case for `FVDyn` makes fancy values non-canonical (the statements of
  `fv_nocells_lift`, `frepr_never`, `syn_fval_nocells_lift` and their callers only hold up to
  the removal of tags at every depth). So `FVDyn` has no byte representation; the pointee-level
  byte predicates will use `fv_top` (stage 2).
- `syn_ulm` (uninitialized memory of the layout of any type) and `syn_wlm` (a cell of any
  type) are total: for `LMDyn` they are invalid types (`LMInvalid MKVt`) with the metadata
  `pm_vt_invalid`. When `dynₛ` exists, `syn_pmeta_uninit_of` (used by the printed rule
  `type_forget_oplace_uninit_gen_instr`) fails for a trait object; it is not reached before
  trait objects are owned places (stage 4), which then needs either an uninitialized layout of
  a trait object with the metadata as value (`ulm_car MKVt = loc * mty`, and a tagged fancy
  value), or the exclusion of trait objects from that rule (an extra premise of a printed rule:
  to be approved).

## Next steps

1. Continue the stage-1 build loop: `make -k -j16` (in the background), fix the first failing
   file with `coq-goals`, repeat. Known next sites: the flags of `pctx_mflag` and the tail
   tests of `typing/lpath.v` (`= MKLen` at `lpath.v:3175`, `pctx_acc.v:1116`,
   `pctx_tree.v:2457`, `place_pshr.v:670` become `≠ MKThin`, as in `place_expr.v`; the first
   failure is `pctx_place_gcong`, `lpath.v:3313`), then the other `MKLen` sites listed in
   `vtables.md` §2 (`lpath.v:3591-3593` loads a pointer at `ptr_mty k` and projects for
   `MKLen` only), `rptr.v` (`rptrₛ MKVt`), the `elaborated_drop.v` and place files.
2. Add the language tests of `vtables.md` §10 to `lang/minirust_tests.v` (`VtAlloc` then
   `VtSizeOp` / `VtMethodOp`; stuck lookups through an offset pointer; `FnLoad` of a vtable
   and `VtSizeOp` of a function stuck).
3. Close stage 1: `make -j16 vos && make -j16 vok`, `make interface` (the printed language
   definitions gain cases), commit, push.
4. Stage 2 as in `vtables.md` §13; it replaces `syn_meta_nodyn` / `syn_pmeta_vt` (true only
   while no syntactic type has `LMDyn`) by premises on internal lemmas and the value-dependent
   alignment.
