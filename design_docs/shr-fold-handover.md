# Fold and unfold rules at any position (shr-fold): handover

Branch `shr-fold` (from `origin/main` 1be074c3, the merge of dyn tails). Implements
`design_docs/shr-fold-design.md` (decisions 1–12 decided by the user as recommended).

## Re-check of the design against `main` 1be074c3

The design was written against `9fe47f8e`, before the dyn-tails merge. Stale or changed points:

- **Sized premises (T7 (a′) extended).** `type_unfold_vplace_struct_instr` (`TCForall Sized
  𝔅l`), `type_unfold_vplace_tstruct_instr` (`TCForall Sized 𝔄l`, `Sized 𝔅`),
  `type_fold_vplace_tstruct_instr` and the tail↔slice rules (`Sized 𝔅`),
  `type_unfold_vplace_array_instr` (`Sized 𝔄`), `type_unfold_vplace_union_instr` and
  `type_unfold_vplace_shr_union_instr` (`TCForall Sized 𝔄l`), the slice rules (`Sized 𝔄`) have
  their `Sized` premises already. The generalized rules keep them; no new `Sized` premise is
  needed for the view case (the view lemmas `lty_wfg_*` take the same facts).
- **Renames** (`off` → `offset`, `vt` → `vtable`, …): no name of the design is affected.
- **`pctx_hole_offset`, `struct_goffset(s)`, `tstruct_goffsets` with a metadata argument;
  `PETail`.** Not used by the view case (no access below the first `PShr`).
- **Decision 1 (`PResUniq`).** The interpretation of `ResUniqLty lt κ` (`ltype.v`,
  `ltype_obownb`, `res_bnodeb`) is the node of the resolved borrow with the *structural* view
  `lty_view lt κ 0 p` of its referent, not "the leaf of the folded type and `lty_vin`" as for
  `ShrLty`. The condition of decision 1 (a) does not hold, so option (b) is taken: the
  generalized rules have the new class `PctxNoRes K` (`lpath.v`: the first view step on the
  path, if any, is a shared reference) in place of `PctxNoShr K`. `PctxNoShr K` implies
  `PctxNoRes K` (instance `pctx_no_res_of_no_shr`), so this is a weakening.
- **The `uniq_bor_set_meta` lemma (§3.5).** It holds trivially (`uniq_bor_set_meta m d g idx = m`
  for the metadata of `m`). The view case of the fold needs in addition that setting the hole
  of `K` to its value keeps the value (`pctx_set K x (pctx_get K x) = x`), which is not true for
  every value (a sum at another variant, a slice of another length at `PElem`). It holds for
  the value of a view (`pctx_set_get_vin`, from `pctx_vin`) and for the owned part above the
  first shared reference (`pctx_in`, from the access). The internal lemma provides it.
- **Liveness (decision 3).** `lctx_lft_alive E L (pctx_lft K)` does not give the lifetimes
  of `K1` (above the first `PShr`) when `K2` (below it) has an opened node (`pctx_lft'`
  restarts at `static` below `POpened`). An opened node is never well formed in a view
  (`lty_wfg_view_no_opened`), so that case is excluded by the well-formedness of the context
  element (`typed_instr_not_wf`). No statement change.
- **`pctx_set_app`** moved from `place_proj.v` to `lpath.v` (internal).

## Implementation notes

- `typing/place_view.v` (new, after `place_slice_uniq.v`; `array.v` and `place_proj_cases.v`
  import it). Internal: `pctx_view_split` (the first view step of a context), 
  `lty_wfg_view_no_opened`, `lctx_lft_alive_view`, `typed_instr_not_wf`,
  `vplace_conv_pre_shr_vin`, `type_change_vplace_shr_vin`, `type_skip2_instr`, the dispatchers
  `type_change_vplace_view` (a change under a precondition `P`) and `type_change_vplace_view_ctx`
  (with consumed and produced context elements; on top of `ghost_change_vplace_shr_ctx` and
  `vplace_conv_gen_shr_ctx`, moved here from `place_proj_cases.v`), each with its `_below` case.
  Printed, moved here from `place_puniq.v`, `place_pshr.v`, `place_slice_uniq.v`, `place_deep.v`
  (their owned forms are the `ghost_*` lemmas there): `type_unfold_vplace_struct_instr`,
  `type_fold_vplace_struct_instr`, `type_unfold_vplace_uniq_instr`, `type_fold_vplace_uniq_instr`,
  `type_unfold_vplace_shr_instr`, `type_fold_vplace_shr_instr`, `type_unfold_vplace_asslice_instr`,
  `type_fold_vplace_asslice_instr`, `type_fold_vplace_sum_deep_instr`.
- A rule proof is `type_change_vplace_view` with the old proof as the owned case and six view
  facts: liveness, fold, receipts, `lty_wf_to` (every `lty_wfg_*` lemma used by the owned proofs
  but those of the tstruct places and `AsArrayLty` holds at any position), the view facts
  `lty_vin`, and the specification.
- `typing/place_slice.v`: `tctx_vplace_shr_change_vin` (the root view change, giving the
  variants `pctx_vin` of the value); `tctx_vplace_shr_change_q` is its corollary.
- `typing/place_pshr.v`: `pctx_set_get_vin`; `ltys_vin_ofty` moved here from `place_proj.v`.
- `typing/programs.v`: `typed_instr_incl_l`, `typed_instr_incl_r` moved here from
  `place_proj_base.v` (needed by `place_view.v`, which `place_proj_base.v` comes after).
- `typing/place_union.v`: `usel_hlookup_Some`, `lty_vin_union_leaves` moved to the section
  `union_leaves` (used by the generalized unfold).
- `typing/place_proj_cases.v`: the 14 slice rules (`type_vplace_asslice_*_instr`,
  `type_vplace_slice_*_instr`) proved by `type_change_vplace_view_ctx`, reusing the bullets of
  their `ghost_*` proofs (generated by a script, then checked); new internal
  `lty_wfg_slice_asarray_view`, `pctx_gpos_view_true`, `pctx_pos_view`.

## Status

| stage | status |
|---|---|
| 0 dispatch lemmas | done (`place_view.v`); decision 1: option (b), `PctxNoRes` |
| 1 struct, array, asslice, box, uniq, shr, sum-fold, union fold/unfold | done; `type_fold_vplace_shr_union_instr` dropped (decision 5) |
| 2 slice splits/joins | done for the 14 `type_vplace_asslice_*` / `type_vplace_slice_*` rules (`Sized 𝔄` added to `type_vplace_asslice_subslice_to_asarray_instr`, Sized auto-approval: the elements of an array); the `EndLength` forms at a context `K` (new rules in the design table) not added |
| 3 `pctx_fhole`, tstruct, tail↔slice, ofty↔slice; `box_conv.v` | partly: `pctx_fhole` without the `pctx_nbfat` disjunct (see "Stage 3: the nested-box positions"); the tstruct unfold/fold, `type_tstruct_tail_to_slice_instr` / `type_tstruct_slice_to_tail_instr` (renamed), `type_vplace_ofty_to_slice_instr` / `type_vplace_slice_to_ofty_instr` (renamed) at `pctx_fhole K`; `box_conv.v` unchanged |
| 4 interface; examples | partly: manifest entries restated (the renamed rules, `pctx_fhole`, `pctx_no_res`, `PctxNoRes`; "below no shared reference" texts of the generalized rules), `type_fold_vplace_shr_union_instr` and `tctx_oplace_change_fhole` out of the manifest. Not done: the examples of §5 (`shr_fat.v`, `slice_field.v` `get_g`), hence `type_change_vplace_shr_ctx_instr`, `type_change_vplace_shr_gen_instr`, `tctx_vplace_shr_change_gen` stay printed (they are still used there); `type_opened_retype_moved_instr` (and `type_change_opened_vplace_instr`, `opened_conv` internal) |
| 5 `GhostTrivial` | not done |

## Stage 3: the nested-box positions (open, a decision)

`pctx_fhole` (in `place_view.v`) is implemented as

    if pctx_no_shr K then (if pctx_uend K is Some _ then true else false)
    else negb (wp_res (pctx_pos K))

that is, the design's definition without the disjunct `pctx_nbfat K` (the whole pointee of a
box at a tail path below unique borrows). The owned case at those positions would come from
`type_change_vplace_own_fat_instr` with the `fhole_conv_*` instances, which has the premise
`pat_blk_lfts (lty_pat (pctx_plug K2 lt')) = []` on the whole tail path `K2` below the box
(the head fields of the structs on the path may be blocked). The rules
`type_unfold_vplace_tstruct_instr` and `type_vplace_ofty_to_slice_instr` (and their converses)
have no such premise, so the disjunct cannot be added without a further condition on `K`.
Options:
- (a) Add to `pctx_nbfat K` a computable condition that the siblings on the fat path below the
  last box have no blocked lifetimes (a new printed definition; a lemma splitting
  `pat_blk_lfts (lty_pat (pctx_plug K2 lt))` into the siblings and the hole), then the six
  rules at `pctx_nbfat` positions, `box_conv.v` redone, and `type_change_vplace_own_fat_instr`,
  `fhole_conv`, `fhole_ok` internal.
- (b) Keep `type_change_vplace_own_fat_instr` printed (as now) for the nested-box positions.
Until decided: (b), so `type_change_vplace_own_fat_instr`, `fhole_conv`, `fhole_ok` stay printed.

## Printed changes against `origin/main` 1be074c3, classified

| item | change | class |
|---|---|---|
| `type_unfold_vplace_struct_instr`, `type_fold_vplace_struct_instr`, `type_unfold_vplace_uniq_instr`, `type_fold_vplace_uniq_instr`, `type_unfold_vplace_shr_instr`, `type_fold_vplace_shr_instr`, `type_unfold_vplace_array_instr`, `type_fold_vplace_array_instr`, `type_fold_vplace_sum_deep_instr`, `type_unfold_vplace_asslice_instr`, `type_fold_vplace_asslice_instr`, `type_unfold_vplace_own_any_instr`, `type_fold_vplace_own_any_instr`, `type_unfold_vplace_union_instr`, `type_fold_vplace_union_instr`, `type_vplace_asslice_split_path_instr` (and its `_split_const_`, `_join_path_`, `_join_const_`, `_subslice_to_array_`, `_array_to_subslice_`), `type_vplace_asslice_asarray_to_subslice_instr`, `type_vplace_slice_split_path_instr` (and its five variants) | `PctxNoShr K` replaced by `PctxNoRes K` (implied by it) | pure weakening (approved: `PctxNoShr` dropped; decision 1 (b)) |
| `type_vplace_asslice_subslice_to_asarray_instr` | the same, and `Sized 𝔄` (the elements of the array) | weakening and approved (Sized auto-approval) |
| `type_unfold_vplace_tstruct_instr`, `type_fold_vplace_tstruct_instr` | the same, and `is_Some (pctx_uend K)` replaced by `pctx_fhole K` (implied by it below no shared reference) | pure weakening |
| `type_uniq_tstruct_tail_to_slice_instr`, `type_uniq_tstruct_slice_to_tail_instr` | renamed `type_tstruct_tail_to_slice_instr`, `type_tstruct_slice_to_tail_instr`; weakened as the tstruct unfold | approved (decision 6) |
| `type_unfold_vplace_uniq_slice_instr`, `type_fold_vplace_uniq_slice_instr` | renamed `type_vplace_ofty_to_slice_instr`, `type_vplace_slice_to_ofty_instr`; `pctx_uend K = Some κ` replaced by `pctx_fhole K` (the argument `κ` dropped); `PctxNoRes K` | approved (decision 6) |
| `pctx_no_res`, `PctxNoRes` | new | approved (decision 1 (b)) |
| `pctx_fhole` | new | approved (decision 6; without the `pctx_nbfat` disjunct) |
| `type_fold_vplace_shr_union_instr` | removed (covered by the generalized `type_fold_vplace_union_instr`) | approved (decision 5) |
| `tctx_oplace_change_fhole` | removed from the manifest (internal; used only by the printed rules of `place_fat.v`) | approved (the audited rules made internal) |

Not printed (internal): the lemmas of `place_view.v` but the rules; `tctx_vplace_shr_change_vin`;
`pctx_set_get_vin`; `lty_wfg_slice_asarray_view`, `pctx_gpos_view_true`, `pctx_pos_view`; the
moves listed under "Implementation notes".

## Closing state (2026-12-26)

On `shr-fold` b8f4c9d4 (stages 0–2 and stage 3 without the nested-box positions): `make clean`,
`make -j16 vos`, `make -j16 vok`: no errors, no `Admitted`. The full `make -j16` was still running
when this note was written (no error up to then). Not yet run: `make interface` (regenerate
`interface.md` / `.html`), `make interface-axioms`, `tools/interface/closure_check.py` (the new
`@print` entries `pctx_fhole`, `pctx_no_res`, `PctxNoRes` close over printed definitions).

Next steps: finish the closing checks; then stage 4 (the examples of design §5 with the
generalized rules, after which `type_change_vplace_shr_ctx_instr`,
`type_change_vplace_shr_gen_instr`, `tctx_vplace_shr_change_gen` leave the manifest;
`type_opened_retype_moved_instr`), stage 5 (`GhostTrivial`), and the decision on the nested-box
positions of `pctx_fhole` (above). Do not merge into `main` before.
