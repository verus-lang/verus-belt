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
| 2 slice splits/joins | done for the 14 `type_vplace_asslice_*` / `type_vplace_slice_*` rules (`Sized 𝔄` added to `type_vplace_asslice_subslice_to_asarray_instr`, Sized auto-approval: the elements of an array); the `EndLength` forms at a context `K`: new `type_vplace_slice_split_end_instr`, `type_vplace_slice_join_end_instr` (see "Stage 2: `EndLength`") |
| 3 `pctx_fhole`, tstruct, tail↔slice, ofty↔slice; `box_conv.v` | done (option (a2), see "Stage 3: the nested-box positions"): `pctx_fhole` with the `pctx_nbfat false` disjunct, `pctx_fwhole` for the slice fold; the tstruct unfold/fold, `type_tstruct_tail_to_slice_instr` / `type_tstruct_slice_to_tail_instr` (renamed), `type_vplace_ofty_to_slice_instr` / `type_vplace_slice_to_ofty_instr` (renamed); `box_conv.v` redone with the syntactic rules; new `examples/box_conv_tail.v` |
| 4 interface; examples | done: manifest entries restated (the renamed rules, `pctx_fhole`, `pctx_no_res`, `PctxNoRes`; "below no shared reference" texts of the generalized rules), `type_fold_vplace_shr_union_instr` and `tctx_oplace_change_fhole` out of the manifest; the examples of §5 redone (`shr_fat.v`: `box_shr_tail` with `type_unfold_vplace_tstruct_instr`, `box_shr_tail_split` five ghost steps, `box_shr_tail_index` six, the programs of `box_shr_tail_rindex(_share)` accordingly; `slice_field.v` `get_g`: `type_vplace_ofty_to_slice_instr`, two `_split_const_`, `_subslice_to_array_`, and the converses; `opened.v` `retype_moved`: `type_opened_retype_moved_instr`); out of the manifest: `type_change_vplace_shr_gen_instr` (internal, used by `type_unfold_vplace_shr_union_instr`), `tctx_vplace_shr_change_gen` (internal, used by the root view rules), `type_change_opened_vplace_instr` and `opened_conv` (internal, used by `type_opened_retype_moved_instr`); `type_change_vplace_shr_ctx_instr` deleted (no other use) |
| 5 `GhostTrivial` | done: class `GhostTrivial ty` (`type.v`), instances `int_ty_ghost_trivial`, `bool_ghost_trivial`, `unit_ghost_trivial`, `ptr_ghost_trivial`, `fields_*_ghost_trivial`, `struct_ghost_trivial`; premise of `type_transmute_instr` (`GhostTrivial ty2`), `type_union_validate_leaf_vplace_instr` and `_oplace_instr` (`GhostTrivial (tyl +!! j)`) |

## Stage 2: `EndLength`

`type_vplace_slice_split_end_instr` (at `K`, `Ks` with `pctx_concats Ks`, `pctx_hnsl K`,
precondition `k ≤ length`) and `type_vplace_slice_join_end_instr` (unconditional), in the style of
the other slice rules: the owned case is the existing `ghost_vplace_slice_split_end` /
`ghost_vplace_slice_join_len`, the view case `type_change_vplace_view_ctx`. The position premise of
the split is `wp_meta (pctx_pos K) = true` (what `lty_wknode` needs for an `EndLength` split, and the
premise of `ghost_vplace_slice_split_end`), not `pctx_fhole K` as the design table says:
`pctx_fhole K` does not give `wp_meta` in a view (e.g. at a part of a split slice), and in the owned
case `wp_meta` holds at more positions than the whole referent of a unique borrow
(`pctx_gpos_uend_meta`). It is computable (`done`).

## Stage 3: the nested-box positions (decided (a2), implemented)

Decision (user, 2026-12-26): option (a2) below. Working out option (a) showed that one
`pctx_fhole` cannot serve all six rules at the nested-box positions:

1. `type_vplace_slice_to_ofty_instr`: the owned case comes from `fhole_conv_slice_fold`, which
   holds only for `fhole_conv true` (the whole pointee, `K2 = PHole`). At a tail `K2 ≠ PHole` the
   alignment of the slice is not among the facts of the hole (`fhole_ok false`); it comes from the
   padding of the struct, which only the struct-level conversion (`fhole_conv_slice_to_tail`) uses.
2. The tstruct rules at a tail below a unique borrow (kind `UTail`) looked unprovable: the unfolded
   struct is not well formed there.

The options were (a1) the nested-box disjunct only at the whole pointee, and (a2) the general
disjunct with the computable "no blocked siblings on the fat path" condition, the slice fold only
at the whole pointee and the tstruct rules only at holes of kind `UNone`/`URoot`, keeping every
tail case that is provable syntactically. (a2) is implemented:

- `place_view.v` (printed): `pctx_btail w K` (a tail path, `GPField L true lb K +[]` steps whose
  head fields `lb` block no lifetime; `w`: only the empty context), `pctx_nbin w K` (`K =
  pctx_app K0 (POwn n K2)` with `pctx_btail w K2`), `pctx_nbfat w K` (`pctx_nbin` below the root
  pointer of `K`: the box is not the root), `pctx_fhole K` (below no shared reference
  `is_Some (pctx_uend K) || pctx_nbfat false K`; in a view `negb (wp_res (pctx_pos K))`) and
  `pctx_fwhole K` (the same with `pctx_nbfat true K`). Internal: `pctx_fhole_own`,
  `pctx_fwhole_own`, `pctx_fwhole_view`, the splitting lemmas `pctx_nbin_split`,
  `pctx_nbfat_split`, `pctx_btail_facts` (owned, tail path, `pat_blk_lfts (lty_pat (pctx_plug K2
  lt)) = pat_blk_lfts (lty_pat lt)`), and the positions `pctx_btail_gpos`, `pctx_nbfat_pos` (in a
  well-formed place the hole is not a slice part, not resolved, not the root, of kind
  `UNone`/`URoot`/`UTail`; at the whole pointee `UNone`/`URoot`).
- `place_fat.v` (internal): `type_change_vplace_nbfat`, the owned case at `pctx_nbfat w K`:
  `type_change_vplace_own_fat_instr` at `K0`, `K2` from the splitting lemma (`fhole_conv w` with
  `fhole_conv_mono` for `w = false`). The six rules are proved by `type_change_vplace_view` with
  three cases: the whole referent of a unique borrow (the `ghost_*` lemmas), `pctx_nbfat`, and the
  view. They moved to the end of `place_fat.v` (`type_vplace_ofty_to_slice_instr` /
  `_slice_to_ofty_` from `slice_uniq_place.v`, which comes before it). `slice_own_place.v`:
  `fhole_conv_mono` (internal).
- The slice fold `type_vplace_slice_to_ofty_instr` takes `pctx_fwhole K`, the other five take
  `pctx_fhole K`.
- **The kind condition of the tstruct rules is not needed.** In a well-formed place, a hole of kind
  `UTail` (the tail of the pointee of a box below a unique borrow) holds only slice-typed leaves and
  slice places (`lty_uknode UTail`): a struct leaf `OfTy (tstruct_ty …)` and a struct node
  `GStructLty` are not well formed there, so the tstruct unfold and fold and the tail↔slice rules
  hold vacuously at those holes (their inputs are not well formed), and at the other holes the kind
  is `UNone` or `URoot` (`pctx_nbfat_pos`). No `wp_uk` premise is printed: this is weaker than the
  approved condition. (For the same reason a struct whose tail is a struct with a slice tail is
  never unfolded below a unique borrow: the tail of a tail occurs only in owned places, kind
  `UNone`, and in views.)
- `type_change_vplace_own_fat_instr`, `fhole_conv`, `fhole_ok` are out of the manifest (internal;
  `type_change_vplace_own_fat_instr` is used by `type_change_vplace_nbfat`).
- `examples/box_conv.v` redone: each `type_change_vplace_own_fat_instr … fhole_conv_X` is the rule
  X at `pctx_app K0 (POwn nb PHole)` (`Kx`, `Kvp`, `Kbs`); programs and specifications unchanged.
- `examples/box_conv_tail.v` (new): `get_data` (`( **x).data[i]` for `x: &mut Box<S>`: the tail
  leaf as a slice place at the tail of the pointee, `UTail`; split, read, joined; folded back at the
  node of the struct), `get_data_shr` (the same for `x: &Box<S>`, below a shared reference; the
  slice fold at the tail of the view), `get_sdata` (`b.s.data[i]` for `b: Box<Box<T>>`,
  `T { a: i32, s: S }`, an owned place: the struct `S` at the tail of the pointee of the inner box
  unfolded and folded, its tail as a slice place and back, the element read at the tail of the
  tail; `T` itself is unfolded by `tctx_unfold_oplace_tstruct_vtable`, which has no fold, so `b` is
  leaked). `!assumptions` lines for the examples of `box_conv.v` and `box_conv_tail.v` in
  `tools/interface/setup.txt`.

## Printed changes against `origin/main` 1be074c3, classified

| item | change | class |
|---|---|---|
| `type_unfold_vplace_struct_instr`, `type_fold_vplace_struct_instr`, `type_unfold_vplace_uniq_instr`, `type_fold_vplace_uniq_instr`, `type_unfold_vplace_shr_instr`, `type_fold_vplace_shr_instr`, `type_unfold_vplace_array_instr`, `type_fold_vplace_array_instr`, `type_fold_vplace_sum_deep_instr`, `type_unfold_vplace_asslice_instr`, `type_fold_vplace_asslice_instr`, `type_unfold_vplace_own_any_instr`, `type_fold_vplace_own_any_instr`, `type_unfold_vplace_union_instr`, `type_fold_vplace_union_instr`, `type_vplace_asslice_split_path_instr` (and its `_split_const_`, `_join_path_`, `_join_const_`, `_subslice_to_array_`, `_array_to_subslice_`), `type_vplace_asslice_asarray_to_subslice_instr`, `type_vplace_slice_split_path_instr` (and its five variants) | `PctxNoShr K` replaced by `PctxNoRes K` (implied by it) | pure weakening (approved: `PctxNoShr` dropped; decision 1 (b)) |
| `type_vplace_asslice_subslice_to_asarray_instr` | the same, and `Sized 𝔄` (the elements of the array) | weakening and approved (Sized auto-approval) |
| `type_unfold_vplace_tstruct_instr`, `type_fold_vplace_tstruct_instr` | the same, and `is_Some (pctx_uend K)` replaced by `pctx_fhole K` (implied by it below no shared reference) | pure weakening |
| `type_uniq_tstruct_tail_to_slice_instr`, `type_uniq_tstruct_slice_to_tail_instr` | renamed `type_tstruct_tail_to_slice_instr`, `type_tstruct_slice_to_tail_instr`; weakened as the tstruct unfold | approved (decision 6) |
| `type_unfold_vplace_uniq_slice_instr`, `type_fold_vplace_uniq_slice_instr` | renamed `type_vplace_ofty_to_slice_instr`, `type_vplace_slice_to_ofty_instr`; `pctx_uend K = Some κ` replaced by `pctx_fhole K` (the unfold) and `pctx_fwhole K` (the fold), each implied by it below no shared reference (the argument `κ` dropped); `PctxNoRes K` | approved (decision 6; `pctx_fwhole`: (a2)) |
| `pctx_no_res`, `PctxNoRes` | new | approved (decision 1 (b)) |
| `pctx_fhole` | new (with the `pctx_nbfat false` disjunct) | approved (decision 6; the disjunct: (a2), 2026-12-26) |
| `pctx_fwhole`, `pctx_nbfat`, `pctx_nbin`, `pctx_btail` | new | approved ((a2): the nested-box disjunct with the sibling condition, and the second predicate for the slice fold) |
| `type_change_vplace_own_fat_instr`, `fhole_conv`, `fhole_ok` | removed from the manifest (internal) | approved ((a2), design §1.2) |
| `type_fold_vplace_shr_union_instr` | removed (covered by the generalized `type_fold_vplace_union_instr`) | approved (decision 5) |
| `tctx_oplace_change_fhole` | removed from the manifest (internal; used only by the printed rules of `place_fat.v`) | approved (the audited rules made internal) |
| `type_vplace_slice_split_end_instr`, `type_vplace_slice_join_end_instr` | new (`EndLength` at a context `K`; premise `wp_meta (pctx_pos K) = true`) | new items (design stage 2) |
| `type_opened_retype_moved_instr` | new | approved (decision 9) |
| `type_change_opened_vplace_instr`, `opened_conv` | removed from the manifest (internal lemma and definition) | approved (decision 9) |
| `type_change_vplace_shr_gen_instr`, `tctx_vplace_shr_change_gen` | removed from the manifest (internal) | approved (§4) |
| `type_change_vplace_shr_ctx_instr` | removed (deleted: no use after the examples) | approved (§4) |
| `GhostTrivial`, its instances (`int_ty_ghost_trivial`, `bool_ghost_trivial`, `unit_ghost_trivial`, `ptr_ghost_trivial`, `struct_ghost_trivial`) | new | approved (decision 8) |
| `type_transmute_instr` | `∀ y d tid, ⊢ ty_gho_own ty2 y d d tid` replaced by `` `{!GhostTrivial ty2} `` (all depths `d g`, so slightly stronger than the `d = g` premise) | approved (decision 8) |
| `type_union_validate_leaf_vplace_instr`, `type_union_validate_leaf_oplace_instr` | `∀ z d g tid, ⊢ ty_gho_own (tyl +!! j) z d g tid` replaced by `GhostTrivial (tyl +!! j)` (equivalent) | approved (decision 8) |
| examples `get_data_type`, `get_data_shr_type`, `get_sdata_type` (`box_conv_tail.v`) | new | new items (requested with (a2)) |
| examples `box_shr_tail_split`, `box_shr_tail_index`, `box_shr_tail_rindex`, `box_shr_tail_rindex_share` (`shr_fat.v`), `get_g` (`slice_field.v`) | more `Seq Skip Skip` steps in the programs; specifications unchanged | approved (decision 12, §5) |

Not printed (internal): the lemmas of `place_view.v` but the rules (its definitions `pctx_btail`,
`pctx_nbin`, `pctx_nbfat`, `pctx_fhole`, `pctx_fwhole` are printed); `tctx_vplace_shr_change_vin`;
`pctx_set_get_vin`; `lty_wfg_slice_asarray_view`, `pctx_gpos_view_true`, `pctx_pos_view`;
`type_change_vplace_nbfat`, `pctx_no_shr_app_l`, `pctx_lft_app_owned` (`place_fat.v`),
`fhole_conv_mono` (`slice_own_place.v`); the moves listed under "Implementation notes" and in
"Stage 3".

## Closing state (2026-12-26, stage 3 with (a2))

On `shr-fold` (stages 0–5, stage 3 with option (a2)): `make clean`, `make -j16 vos`,
`make -j16 vok`, `make -j16`: no errors, no "Solve Obligations tactic returned error", no
`Admitted`/`admit`. `make interface-axioms` (307 checked theorems, the 7 examples of `box_conv.v`
and `box_conv_tail.v` added): the axioms are `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`; `interface.md` / `.html` regenerated.
`tools/interface/closure_check.py`: 0 missing.

Next step: the merge into `main` (not done by this stage).
