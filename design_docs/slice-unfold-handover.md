# Unfolded slice elements (slice-unfold): handover

Branch `slice-unfold` (from `origin/main` d7f05d15, the merge of shr-fold). Implements
`design_docs/slice-unfold-design.md` ("M", decisions D1–D7, D9, D10 as recommended) and
`design_docs/slice-unfold-d8-design.md` ("E", decisions E1–E12 as recommended: E5 (a'), the
others (a); E12 (a): stages 0–9 on this branch, one merge at the end). Paths are relative to
`src/lambda_verus/typing/`.

## Status

**Closed for merge (user decision, 2026-12-29).** The branch is merged as it stands: stages 0–7
done (with the leftovers listed under "Follow-up"), stage 8 in the focus form only (the column flag
`col` of the interpretation in place but dormant), stage 9 in the focus form only. The column form
of `&mut` elements, the rest of stage 9 and the recorded leftovers are one follow-up item (see
"Closing" below).

| stage | content | status |
|---|---|---|
| 0 | audit, re-check of both designs against d7f05d15, this handover | done |
| 1 | D1 (a): `SliceLty (lt: lty 𝔄)`; every fixpoint and lemma case; `lty_colok`, `lty_ncol` | done (see "Stage 1: state") |
| 2 | element-wise conversions; `ArrayLty n lt ⇄ SliceLty lt`; `AsSliceLty n ty (SliceLty lt)`; general split/join without `UniqBlocked` | done (see "Stage 2: state"); the optional split-part version of the element-wise rules is not done |
| 3 | `SliceAtLty`, `PSliceAt`, `PEIndex`; focus, unfocus | done (see "Stage 3: state" and "Next steps") |
| 4 | D3 (a)/(b), D4, column unblock, D6 (a) fact, absorb (blocking), column freeze (E10); receipts of the focus (decision (a) below) | begun; segment refactor done; D4 filter, the framework with the blocking map, the absorb (prophecy-independent leaves, slice-typed hole), the focus/unfocus with blocked columns, the column unblock (`Uniq` mode at the whole referent), the split/join with blocked columns (receipts (a), re-keying `blk_split_rel`) at slice-typed holes, also at the hole of `Ks` and at `EndLength`, the sub-slice to array conversions with blocked columns, the D3 (b) absorb (prophecy-dependent leaves, `Uniq` mode), the column unblock for leaf types of any kind, the D3 (b) absorb in `Owned` mode and the examples `get_incr`, `two_cols`, `set_fst`, `get_read`, `get`, `touch_fst` and `get_box` with `&mut u64` fields done; the byte agreement of the hole (`hole_breg`) and the column unblock in `Owned` mode at the whole pointee of a box (`unblock_tctx_vplace_slice_col_own`, example `touch_box`), also at the tail of a struct and at a split part in a box (`pctx_box_tail`, example `touch_tail`), the `Uniq`-mode column unblock at the unsized tail of the referent of a unique borrow (`unblock_tctx_vplace_slice_col_tail`, example `touch_ref`), the column freeze with the framework for new blocked lifetimes (`type_vplace_slice_freeze_instr`, example `pick`), and the absorb and `_blk` focus/unfocus at the slice place of an array (examples `get_arr`, `nested_cols`), the split/join/array `_blk` rules and the column unblock (`Uniq` mode) at the slice place of an array, the `EndLength` join (examples `set_fst_arr`, `copy_last`) done (clean `vos` + `vok`; see "Stage 4: state, twentieth round"); open follow-ups and next: see "Next" there |
| 4b | `PEIndex` bounds check (user decision (b), 2026-12-27; see "PEIndex: bounds check") | done (clean `vos` + `vok`; see "PEIndex: bounds check", "Done") |
| 5 | shared columns: share-absorb, reads, `scunblk_slice`; receipts of split/slice→array (decision (a)) | begun: the design obstacle of the share-absorb found and resolved for `Copy` leaf types (see "Stage 5: state, first round"); the framework `vplace_conv_genmWIP`, the share-absorb (`slice_share_place.v`), `scunblk_slice` with `unblock_tctx_vplace_slice_comp`, the examples `f` and `get_set` done (see "Stage 5: state, first round", "second round"); the non-`Copy` shared column a follow-up (orchestrator decision 2026-12-29); the split/slice→array of slices with shared columns: the `_blk` rules of stage 4 count their receipts (`lty_ncol` includes `shr_num_receipts`), not yet tried in an example |
| 6 | boxes in elements | begun: `pctx_cpos` (column positions below boxes), the absorb at `pctx_cpos`, the column box unfold/fold (`slice_box_place.v`), examples `get_incr_box`, `get_incr_box2` (b1) done (clean `vos` + `vok`; see "Stage 6: state, first round"); the column unblock through boxes at the whole referent of a unique borrow (`unblock_tctx_vplace_slice_col_cpos`, example `set_box`) done (see "Stage 6: state, second round"); the same in `Owned` mode (`unblock_tctx_vplace_slice_col_cpos_own`, example `set_box2`), the b1b example `get_whole_box` and the share-absorb at `pctx_cpos` (example `read_box`) done (see "Stage 6: state, third round"); the shared column below boxes at a local lifetime (example `get_set_box`) and the `Uniq`-mode D3 (b) absorb at `pctx_cpos` (`slice_absorb_dep_box.v`, example `get_inner`) done (see "Stage 6: state, fourth round"); the `Owned`-mode D3 (b) absorb at `pctx_cpos` (example `get_inner2`), the column freeze at `pctx_cpos` (example `pick_box`), b3 (example `replace_box`, no new rule) and §3.4 (examples `incr2`, `get2`, no new rule) done (see "Stage 6: state, fifth round"); stage 6 done except the optional tail/`AsSliceLty` forms of the `pctx_cpos` unblock; the other items listed there open |
| 7 | enums in elements (`SumAnyLty`) | begun: the enum column lift and fold (`type_vplace_slice_ofty_sumany_at_instr`, `type_vplace_slice_sumany_fold_at_instr`, no tree change) and the absorb at a `SumAnyLty` component (`type_vplace_slice_absorb_sumany_instr`, E6 (a), E7) done (see "Stage 7: state, first round"); the example `get_some` (e1/h shapes), `lty_blk_plain` at `SumAnyLty` (a pure weakening of `tctx_drop_vplace_uniq`), the column freeze at a component (`type_vplace_slice_freeze_sumany_instr`), the example `pick_some` (j3, one signature) and e3 as a comment done (clean `vos` + `vok`; see "Stage 7: state, second round"); the column unblock through `SumAnyLty` (`unblock_tctx_vplace_slice_col_sumany`) and its example `bump_some` done (see "Stage 7: state, third round"); the share-absorb at a component (`type_vplace_slice_share_absorb_sumany_instr`, example `read_some`) done (see "fourth round"); the unblock of a shared payload column at a local lifetime (`cunblk_sumany`, example `get_set_some`) done (see "fifth round") |
| 8 | `&mut` in elements (`Uniq`-mode phantom) | begun: the focus-form accesses through an element's `&mut` need no new rule (examples `incr_ref`, `bump_other` = m3); the column unfold of `UniqLty` needed one receipt batch per element ("Stage 8: state, first round"); orchestrator decision (a'), refined to (a'') (plain unique-borrow nodes in columns, see "Stage 8: state, second round"); the column flag of the interpretation and the plain nodes in `ltype.v`, dormant (the elements of slices at `col = false`), `col`-generalized lemmas, clean `vos` + `vok` (see "Stage 8: state, third round"); closed in the focus form; the column form is a follow-up |
| 9 | unions in elements | begun: the transient field access u3 in the focus form needs no new rule (example `set_b_at`); the column unfolds and the absorb through a union field (u1) not started (see "Stage 9: state, first round"); closed in the focus form; the rest is a follow-up |
| closing | merge of `origin/main`, clean build, axioms, closure check, printed-change list | done (see "Closing") |

## Closing (2026-12-29)

**Merge of `origin/main`:** nothing to merge (`origin/main` is still the branch point d7f05d15).

**Checks:** `make clean`, then `make -j16 vos`, `make -j16 vok` and `make -j16` (the `.vo`
files): no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in the
sources. `make interface-axioms`: the axioms are `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq` and `Classical_Prop.classic` (353 checked theorems).
`tools/interface/closure_check.py`: 0 missing, after the new manifest entries `index_ptr`,
`HForall`, `pctx_vfat`, `pctx_hmode`, `pctx_ne`, `pctx_nmm`, `pctx_vne`, `pctx_vnmm`,
`place_rfn_den` (existing definitions, now printed; `index_ptr` is new). `ltype_obownb` is printed
in full (`Notation ltype_obownb := (ltype_obowncb false).`), next to the header of
`ltype_obowncb` (the flag `col` first). The helper scripts named in this handover (`allerr.py`,
`cgk-raw`, `addcase.py`, `cbnfix.py`, `genlemma.py`, `ins.py`) are kept outside the repository.

### Printed changes against `origin/main` (d7f05d15), final classification

From the item-by-item diff of `design_docs/interface.md` (`origin/main` and this branch): 69 new
items, 0 removed items, 125 changed items. Nothing needs approval.

| items | change | class |
|---|---|---|
| `SliceLty` (constructor of `lty`) | argument `lt: lty 𝔄` instead of `ty: type 𝔄` | approved (D1 (a)) |
| `type_shrblk_fold_array_instr`, `type_shrblk_unfold_array_instr`, `type_uniq_slice_to_vplace_instr`, `type_vplace_slice_to_uniq_instr`, `type_vplace_ofty_to_slice_instr`, `type_vplace_slice_to_ofty_instr`, `tctx_own_slice_to_oplace`, `tctx_oplace_slice_to_own`, `tctx_oplace_own_slice_unfold`, `tctx_oplace_own_slice_fold`, `tctx_oplace_ofty_to_slice`, `tctx_oplace_slice_to_ofty`, `tctx_oplace_tstruct_tail_to_slice`, `tctx_oplace_tstruct_slice_to_tail`, `type_tstruct_tail_to_slice_instr`, `type_tstruct_slice_to_tail_instr`, `tctx_vplace_shr_split_path`/`_const`/`_end`, `tctx_vplace_shr_join_path`/`_const`/`_end`, `tctx_vplace_shr_subslice_to_array`, `tctx_vplace_shr_array_to_subslice`, `tctx_vplace_shr_slice_to_ofty`, `tctx_vplace_shr_ofty_to_slice`, `type_unfold_vplace_asslice_instr`, `type_fold_vplace_asslice_instr`, `type_vplace_asslice_split_path_instr`, `type_vplace_asslice_subslice_to_asarray_instr`, `type_vplace_asslice_asarray_to_subslice_instr`, `type_vplace_slice_split_path_instr`, `type_vplace_slice_split_end_instr`, `lty_resolve_slice`, `proj_ctx`, `Kidx`, `Ksub` | `SliceLty ty` restated as `SliceLty (OfTy ty)`, nothing else (in `type_tstruct_tail_to_slice_instr` the premise `pat_blk_lfts (lty_pat …) = []` computes to the same at `PatStruct [PatLeaf]`); the existing split/join rules kept as instances at `OfTy` | approved (D1 (a), D10) |
| `lty_fold`, `lty_pat`, `lty_rfn` (`SliceLty` case), `lty_feq`, `lty_ufeq`, `lty_vin`, `lty_uok`, `lty_uniq_bor_ok`, `lty_rlft`, `lty_nouq`, `lty_sbl`, `lty_no_opened`, `lty_scnt`, `lty_shr_bor_ok`, `lty_blk_plain` (`SliceLty` case) | the `SliceLty` case generalized as the `ArrayLty` case without the length; at `SliceLty (OfTy ty)` the same values as before (`lty_shr_bor_ok`, `lty_blk_plain`: the old case is the `OfTy` case) | approved (D1 (a)) |
| `lty_wfg` (`SliceLty` case) | `Sized 𝔄'` kept, with `lty_wfg` of the element and `lty_colok false lt'` | approved (D1 (a), E§2.1); `Sized`: existing, Rust requires `T: Sized` for `[T]` (Sized auto-approval) |
| `lty_shrinb`, `lty_mfreeb` (`SliceLty` case) | `lty_ofty lt'` (`true` at `OfTy`, as before) | approved (D1 (a), D7 (a); E9) |
| `lty_num_receipts` | new cases `SliceLty lt => lty_ncol lt e mm`, `SliceAtLty` | approved (E7 (a), D6 (a)) |
| `lty_rfn` (`UniqBlocked` case) | `blk_rfn x ζm q` instead of `PlaceGhost x (blk_lookup ζm q)`: a default at paths without an entry, the current value only at `syn_pindep` types | approved (D3 (a); user decision of 2026-12-27, D3 (b) for prophecy-dependent leaves) |
| `place_expr` (`PEIndex`), `pe_kind`, `pe_place_a`, `pe_place_p`, `pctx_place` (`PSliceAt` case), `lty_wknode` (`SliceAtLty` case: `wp_meta s = true`) | the index place with its bounds check (`index_ptr`) | approved (user decision (b) of 2026-12-27, PEIndex bounds check; D5 (a)) |
| `pctx` (`PSliceAt`), `lty` (`SliceAtLty`), and their cases in `pctx_plug`, `pctx_get`, `pctx_set`, `pctx_reset`, `pctx_app`, `pctx_in`, `pctx_path`, `pctx_thin_ptr`, `pctx_hole_offset`, `pctx_bset`, `pctx_bget`, `pctx_meq`, `pctx_feq`, `pctx_retype`, `pctx_root`, `pctx_sstep`, `pctx_stail`, `pctx_sbox`, `pctx_lown`, `pctx_pclosed`, `pctx_in_region`, `pctx_fopen`, `pctx_blft`, `pctx_slft`, `pctx_lft'`, `pctx_rleaf`, `pctx_hnsl`, `pctx_no_sum`, `pctx_no_shr`, `pctx_no_res`, `pctx_owned`, `pctx_xseen` (both), `pctx_vsleaf`, `pctx_sleaf`, `pctx_hfat`, `pctx_hinv`, `pctx_ltail`, `pctx_gmovable`, `pctx_nbin`, `pctx_dlev`, `pctx_swf`, `pctx_uexcl`, `pctx_ulfts`, `pctx_vlft`, `pctx_hasptr`, `pctx_gpos`, `pctx_mode`, `pctx_uend`, `pctx_gopen`, `pctx_gukpos`, `lty_sshape`, `lty_sshapeb`, `lty_snode`, `lty_rsshape`, `lty_is_cpd`, `lty_uknode`, `lty_wfg`, `lty_uok`, `lty_uniq_bor_ok`, `lty_vin`, `lty_feq`, `lty_ufeq`, `lty_fold`, `lty_pat`, `lty_rfn`, `lty_otoks`, `lty_nouq`, `lty_sbl`, `lty_no_opened`, `lty_blk_plain`, `lty_excl` (the focused element's bytes at its offset), `lty_mfreeb` (`false`) | cases of the new constructors `PSliceAt`, `SliceAtLty` | new items (D5 (a), E§1.2; `lty_excl`: orchestrator decision (a) of 2026-12-27) |
| `lty_blk_plain` (`SumAnyLty` case, was `False`) | a premise of `tctx_drop_vplace_uniq` only | pure weakening |
| `lty_cunblk` (new constructors `cunblk_sumany`, `scunblk_slice`) | `lty_cunblk` is a premise only (`unblock_tctx_vplace_comp`, `unblock_tctx_vplace_slice_comp`) | pure weakening |
| `ltype_obownb` | was the header of a `with` of the interpretation; now `Notation ltype_obownb := (ltype_obowncb false)`, with the new declaration `ltype_obowncb` (the flag `col` first); every printed statement keeps its text and meaning | internal-declaration header change (orchestrator, 2026-12-29) |
| the new rules: element-wise conversions (`tctx_unfold_oplace_slice_struct(_at)`, `type_vplace_slice_unfold_struct(_at)_instr`, `type_vplace_slice_fold_struct_instr`, `type_vplace_asslice_unfold_struct(_at)_instr`, `type_vplace_asslice_fold_struct_instr`, `type_vplace_slice_unfold_own_at_instr`, `type_vplace_slice_fold_own_at_instr`), general split/join and slice→array of any elements (`type_vplace_slice_split_path_elem_instr`, `type_vplace_slice_subslice_to_array_elem_instr`, `type_vplace_asslice_split_path_elem_instr`, `type_vplace_asslice_subslice_to_array_elem_instr`), focus/unfocus (`type_vplace_slice_focus_path_instr`, `type_vplace_slice_unfocus_instr`, `type_vplace_asslice_focus_path_instr`, the `_blk` forms `type_vplace_slice_focus_blk_path_instr`, `type_vplace_slice_unfocus_blk_instr`), absorbs (`type_vplace_slice_absorb_instr`, `type_vplace_asslice_absorb_instr`, `type_vplace_slice_absorb_dep_instr`, `type_vplace_slice_absorb_dep_own_instr`, `type_vplace_slice_absorb_sumany_instr`, `type_vplace_slice_share_absorb_instr`, `type_vplace_slice_share_absorb_sumany_instr`), freezes (`type_vplace_slice_freeze_instr`, `type_vplace_slice_freeze_sumany_instr`), column unblocks (`unblock_tctx_vplace_slice_col`, `_col_own`, `_col_tail`, `_col_cpos`, `_col_cpos_own`, `_col_sumany`, `unblock_tctx_vplace_asslice_col`, `unblock_tctx_vplace_slice_comp`), split/join/slice→array with blocked columns (`type_vplace_slice_split_blk_path_instr`, `type_vplace_slice_join_blk_path_instr`, `type_vplace_slice_subslice_to_array_blk_instr`, `type_vplace_asslice_split_blk_path_instr`), the enum lift/fold (`type_vplace_slice_ofty_sumany_at_instr`, `type_vplace_slice_sumany_fold_at_instr`), each heading with its `also …` siblings; their `skips` for the receipts | new items (M§3.4, E§3–7; the `skips` of the split, slice→array and focus rules: user decision (a) of 2026-12-27) |
| new printed definitions: `lty_colok`, `lty_has_ublk`, `lty_ncol`, `pctx_fields`, `pctx_cpos`, `sumany_col_wset`, `blk_lookup_opt`, `syn_pindep`, `blk_rfn`, `col_path`, `blk_col_filter`, `col_entries`, `col_entries_from`, `pctx_box_tail`, `vplace_col_finb`, `blk_split_rel`, `index_ptr`, `ltype_obowncb` | definitions of the new rules (D3 (a)/(b), D4, D6 (a), E1, E2, E6, E7, PEIndex (b)) | new items |
| existing definitions now printed (closure): `HForall`, `place_rfn_den`, `pctx_cfat`, `pctx_vfat`, `pctx_hmode`, `pctx_ne`, `pctx_nmm`, `pctx_vne`, `pctx_vnmm` | printed for the closure of the report (with their `PSliceAt` cases) | new items |
| examples | new | new items |

### User decision of 2026-12-29 on the follow-up (recorded; implemented on `slice-followup`)

"A slice is bounded in length because the length has to fit in usize. Thus the total number of
receipts needed is still bounded." Per-element receipt and credit costs of a column are paid by a
bounded number of packages minted by the rule's `Skip`s, `skips (c * max_usize)` with a static
per-element amount `c`, using that a slice has at most `max_usize` elements. This is used for the
column form of `&mut` elements (item 1 below: no plain nodes, the column nodes are normal nodes
with their receipts) and for shared columns of non-`Copy` fields (item 4: the share-absorb without
the `Copy` restriction). The dormant flag `col` of the interpretation and the plain nodes are
removed (`ltype_own_cogcp`/`ltype_obowncb` back to `ltype_own_ogcp`/`ltype_obownb`, the printed
`ltype_obownb` declaration back to its form before slice-unfold). The work and its state are in
`design_docs/slice-followup-handover.md`.

### Follow-up (not done on this branch; one follow-up item)

1. **Stage 8, the column form of `&mut` elements** (m1, m2, k: `let x = &mut *a[i].0; a[j].1 +=
   1; *x += 1;` for `a: &mut [(&mut u64, u64)]`). Today only the focus form is typable (examples
   `incr_ref`, `bump_other`). Steps (see "Stage 8: state, first/second/third round"): set `col =
   true` at the six element positions of `ltype_own_cogcp` / `ltype_obowncb` and at the other
   elements of the `PSliceAt` step of `pctx_obgownb`; `col`-generalize the element lemmas of the
   slice files (likely through a `col` parameter of `pctx_obgownb` and `col`-generalized
   `ltype_obown_gplug_open`/`_close`); then the column unfold/fold of `UniqLty` (plain nodes,
   reserving the outer borrow on every element's variable), the focus minting the receipts of the
   focused copy's unique-borrow nodes (or the premise `lty_couniq lte = false` on the existing
   focus / slice→array / split rules, orchestrator preference: extra `skips` without a new
   premise), the absorb of a real lender, the column unblock. A first attempt at `col = true`
   elements is kept outside the repository: a patch against `ee8719ed` that sets `col = true` at
   the element positions, with `lty_colok` temporarily excluding `UniqLty`; it reaches the files
   listed in "Where the attempt at `col = true` elements stopped" and shows the downstream sites.
   Limitations recorded there (prophecy-dependent or compound referents of the elements' `&mut`
   need normal nodes) stay open.
2. **Stage 9, the rest** (see "Stage 9: state, first round"): the field-focused and exact-mask
   column unfolds of unions (d8 §6.1), the absorb through a union field (u1: `let p = &mut
   a[i].0.x; a[j].1 += 1; *p += 1;`), `lty_excl (AsSliceLty n ty (SliceLty lt))` = `slty_excl n
   lt` (M§4.4, E§6.4), the over-approximation of `lty_excl (SumAnyLty _ _)` if enum fields
   inside union fields of elements are needed (stage 0, point 17); example r6.
3. **Stage 4 leftovers** (see "Stage 4: state, nineteenth/twentieth round"): the freeze of a
   column of prophecy-dependent leaves (D3 (b) form; meanwhile such joins use P3 signatures);
   arrays that are struct fields (`&mut s.a[i].0`; the backend fact `pctx_xseen K = false → bk =
   []` and the weaker premises); the `Owned`-mode column unblock at the slice place of an array
   (`Box<[T; n]>`); the column unblock at a split part in `Owned` mode below a unique borrow
   without a box (avoidable by joining first).
4. **Stage 5 leftovers** (see "Stage 5: state, first round"): the non-`Copy` shared column (plans
   (i)/(ii)); an `Owned`-mode compound unblock of a shared column at a slice-typed hole
   (`Box<[T]>`); an example of a split/sub-slice of a slice with a shared column.
5. **Stage 6 leftovers:** the tail/`AsSliceLty` forms of the `pctx_cpos` unblock, if a program
   needs them.
6. **Stage 7 leftover:** the `Owned`-mode form of `unblock_tctx_vplace_slice_col_sumany`, if a
   `Box<[(Option<…>, …)]>` program needs it.
7. **Stage 2 leftover:** the split-part version of the element-wise rules (optional).

## Stage 0: re-check against d7f05d15

### Stale points of the main design (M)

The twelve points of E§1 still hold (checked): `RsvBlocked` is gone (two-phase borrows are
`type_reserve_place_instr` + `type_activate_place_instr`, place_raw.v), place expressions
(`place_expr.v`), liveness premises, `GPOwn b`, missing constructors in the M§4.4 table, phantoms in
`Uniq` mode with `&mut` elements, names, rule 5 not a `vhole_conv`, drop, D6/D4 with enums, joins,
unions/`lty_excl`. In addition, since the two designs were written:

13. **shr-fold (merged).** Conversion rules are stated at any context `K` with `PctxNoRes K`
    (not `PctxNoShr K`) and a position premise (`pctx_fhole K`, `pctx_fwhole K`, or a computable
    `wp_*` fact of `pctx_pos K`), and proved with the dispatchers `type_change_vplace_view` /
    `type_change_vplace_view_ctx` of `place_view.v` (owned case = the `ghost_*` lemma, view
    case from six view facts). M§3.4 says "each in `Owned` form and at the whole referent of a
    unique borrow"; the new rules are written in the shr-fold form instead:
    - rules that do not block (focus, unfocus, element-wise conversions, `ArrayLty ⇄ SliceLty`,
      general split/join): at any `K` with `PctxNoRes K`, with a view case. So the `PSliceAt`
      case of `shr_pctx_view` (M§4.4: "only for uniformity") is now needed;
    - rules whose result blocks (absorb, column freeze, column unblock): `UniqBlocked` and
      `ShrBlocked` are not well formed in a view, so their view case is vacuous
      (`typed_instr_not_wf`); they are still stated with `PctxNoRes K`, not `PctxNoShr K`.
14. **dyn-tails (merged).**
    - `lty_wfg (SliceLty _)` is `Sized 𝔄'` (T7). The generalized case keeps it:
      `Sized 𝔄' ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt' ∧ lty_colok lt'`, the
      `ArrayLty` case plus `lty_colok`. `Sized` of slice elements is what Rust requires
      (`[T]` needs `T: Sized`): Sized auto-approval, and not new anyway.
    - Struct offsets take a metadata argument (`struct_goffsets L u 𝔅l PMThin` in
      `lty_excl`, `pctx_hole_offset`); `PETail` is a new place-expression form. An element of a
      uniform slice is a sized struct (`lty_colok` excludes `GStructLty _ true _`), so the
      element offsets are at `PMThin` and `PETail` does not occur at a `PSliceAt` step.
    - Renames `off → offset`, `vt → vtable`: the new names follow them (`PEIndex`, not
      `PEIdx`; `thin_ptr`).
15. **Refinement of `SliceLty (OfTy ty)`.** Today `lty_rfn (SliceLty _) xs = inr ((λ x, inl
    (PlaceIn x)) <$> xs)`; the generalized case is `inr (imap (λ j x, lty_rfn lt x ζm (fcode j
    ++ q)) xs)` (the `ArrayLty` case without `take`/`drop`). At `lt = OfTy ty` the two are
    equal, but not convertible (`imap` vs `fmap`): a rewriting lemma `lty_rfn_slice_ofty`
    carries the existing proofs. The same holds for the interpretations: at
    `lty_pat (SliceLty (OfTy ty)) = PatStruct [PatLeaf]`, `pat_nth _ 0` computes to `PatLeaf`
    and `ltype_own_ogcp … (OfTy ty) (Owned m)` at `v = false` computes to
    `leaf_owned_s c m ty`, so the `Owned`-mode node is convertible to today's; in `Uniq` mode
    the generalized node records `⌜lty_feq (SliceLty lt)⌝` as `ArrayLty` does, so it differs
    from today's by `⌜True⌝ ∗`.
16. **`lty_otoks` (E1).** The generalized case is `lty_otoks (SliceLty _) _ = []`, and
    `lty_colok lt` contains `lty_no_open lt` (as the components of `SumAnyLty`).
17. **`lty_excl`.** `lty_excl (SliceLty _)` is `[]` (the default case) and stays so: a uniform
    slice is never directly below a union field. An array below a union field
    (`AsSliceLty n ty (SliceLty lt)`) gets `slty_excl n lt` in stage 9 (M§4.4). The E§1.12
    audit: `lty_excl (SumAnyLty _ _) = []`, and a `SumAnyLty` with `UniqBlocked` components
    *is* well formed below a union field (`lty_wfg`: only `wp_view s = false`). This is not
    unsound (every lemma is proved), but such a union node cannot be built by the rules
    (its exclusive bytes are undercounted). It matters only for stage 9 with enum fields
    inside union fields of elements; the examples u1, u3, r6 do not need it. Deferred: a
    static over-approximation (the union of the variants' exclusive bytes at their offsets)
    if stage 9 needs it.

### Audit items

- **D3 (a): every `UniqBlocked` leaf has an entry.** The producers of `UniqBlocked` in printed
  rules are the borrows (`type_borrow_place_instr`, the whole-referent reborrow, the activation
  of a two-phase borrow), which cons `(pctx_vpath K, ξ)`; entries are never removed (unblocks
  keep `x.2`). So the D3 (a) default only changes the denotation of paths with no entry, which no
  existing rule produces: the approved vacuous strengthening.
- **D6 (receipts).** The receipts of a place are held at its root (`⧗(lty_vnrc lt)`), not per
  leaf. A blocked leaf's inheritance (`uniq_blocked_owned_b`, uniq_util.v) is a
  `[†α] ={lazyB}=∗ … guarded_upd …`; `guarded_upd` combines over a list without credits
  (`guarded_upd_big_sepL`, ltype.v), and `⧖` combine by `max`. A phantom's inheritance is built
  with `guarded_upd_intro` from what the sibling owns; its `⧖((m + S d') max g')` comes from
  one depth raise for the whole column, paid by the column's batch at the absorb (the absorb
  consumes `lty_ncol lt + lty_num_receipts lt'` and keeps `lty_ncol lt'`). So one batch per
  column suffices with at most one real lender: **D6 (a)** as defaulted.
- **Below nested borrows (E§2.4)**: the batch of a leaf below `UniqLty _ κ'` is `S e` with
  `e ≥ 1`; opening all siblings' borrows needs one later credit (`big_sepL_later`), within the
  batch. Confirmed on paper; to be checked in stage 8.
- **`uniq_blocked_uniq` with an unreserved phantom (L2)**: a new `Uniq`-mode phantom is needed
  (reserved list `[]`, refinement `PlaceIn`), as E§2.5 says; stage 8.
- **`PctxOwnedPath`/`PctxUExcl` for `PSliceAt`** (lpath.v:1108, :5049): both classes exist; the
  instances follow those of `PConcatR`/`PElem` (an owned step, exclusive at its hole); stage 3.
- **Patterns.** The places that rely on `lty_pat (SliceLty ty) = PatLeaf`: `place_slice.v`
  (the split/join node lemmas at `lty_pat (SliceLty ty)`), `slice_own_place.v`,
  `slice_uniq_place.v`, `place_res_view.v` (`slice_node`/`slice_bnode` at `λ _, C`), and the
  view `view_leaf κ m ty PatLeaf` (ltype.v). They become `pat_nth (PatStruct [p]) 0 = p` (L1),
  convertible.

### Consequences for the plan

No design choice beyond D1–D10/E1–E12 is needed for stages 1–5. Two points to watch, neither a
printed change that needs approval:
- the `Uniq`-mode node of `SliceLty lt` records `lty_feq` (point 15); the proofs at `SliceLty
  (OfTy ty)` need `⌜True⌝ ∗` steps;
- `lty_excl` of `SumAnyLty` (point 17), deferred to stage 9.

## Staged plan (order of E12 (a))

Sizes from M§7 and E§10, with the stale points. Agent-days are working days of one agent with
full context; the build (`vos` + `vok`) takes about 15–25 min per round.

| stage | content | size (lines) | time |
|---|---|---|---|
| 1 | `SliceLty (lt: lty 𝔄)`; every fixpoint (ltype.v, lpath.v, lty_wf.v, bown_obs.v, place_resolve.v, place_res_view.v, …) as the `ArrayLty` case without the length, `lty_otoks = []`, `lty_num_receipts = lty_ncol lt`, `lty_colok` in `lty_wfg`; the inductions; `lty_rfn_slice_ofty` and the interpretation lemmas at `OfTy`; the mechanical restatement `SliceLty ty → SliceLty (OfTy ty)` in about 650 occurrences in 50 files (37 printed rules); interface diff | 1500–2500 | 1½–2 days |
| 2 | element-wise conversions at any `K` (`PctxNoRes`, view case), `ArrayLty n lt ⇄ SliceLty lt`, `AsSliceLty n ty (SliceLty lt)`, general split/join for `lt` without `UniqBlocked`; example `Box<[(u64,u64)]>` unfold/fold | 800–1200 | 1 day |
| 3 | `SliceAtLty`, `PSliceAt`, `PEIndex` (`@minirust` `Index`), every fixpoint and `pctx_*`, `PctxOwnedPath`/`PctxUExcl`/`PctxVRoot` instances, `shr_pctx_view` case; focus, unfocus; examples `a[k].1 += 1` in `Box<[T]>` and `&mut [T]` | 2000–3000 | 2 days |
| 4 | D3 (a) (`lty_rfn` of `UniqBlocked` with a default, `oplace_blk_fin`/`vplace_blk_fin`, `lty_rshape`), D4 filter, column unblock (both modes), D6 (a) fact, absorb, column freeze; running example, nested `a[i].0.x`/`a[j].0.y`, j1 | 1700–2900 | 2–2½ days |
| 5 | shared columns (D7 (a)); examples `&a[i].0` with `&a[j].0`, `&a[i].0` with `&mut a[j].1` | 800–1500 | 1 day |
| 6 | boxes (E§3); b1, b1b, b3, b4 | 800–1500 | 1–1½ days |
| 7 | enums (E§5); e1, h, j3, e3 | 1200–2000 | 1½–2 days |
| 8 | `&mut` (E§4); m1, m2, m3, k | 2000–3500 | 2½–3½ days |
| 9 | unions (E§6); u1, u3, r6 | 1000–1800 | 1½–2 days |
| closing | clean build, axioms, closure check, printed-change list | — | ½ day |

Total about 11800–19900 lines, 14–17 agent-days, as E§10.

## Printed changes foreseen (against origin/main d7f05d15), classified

| item | change | class |
|---|---|---|
| `SliceLty` | argument `lt: lty 𝔄` instead of `ty: type 𝔄` | approved (D1 (a)) |
| every printed statement with `SliceLty ty` (about 110 occurrences in interface.md) | restated as `SliceLty (OfTy ty)`, same meaning | approved (D1 (a)) |
| `lty_pat`, `lty_fold`, `lty_rfn`, `lty_vin`, `lty_feq`, `lty_ufeq`, `lty_otoks`, `lty_wfg`, `lty_uok`, `lty_wknode`/`lty_uknode`, `lty_mfreeb`, `lty_pshape`, `lty_excl`, `lty_view`-related printed cases | the `SliceLty` case generalized as `ArrayLty` without the length | approved (D1 (a)) |
| `lty_wfg (SliceLty lt)` | `Sized 𝔄'` kept, with `lty_wfg` of the element and `lty_colok lt` | approved (D1 (a), E§2.1); `Sized`: existing, Rust requires it |
| `lty_colok` | new | approved (E§2.1, E1, E2, E6) |
| `lty_num_receipts (SliceLty lt)` = `lty_ncol lt`; `lty_ncol` | new fixpoint | approved (E7 (a), D6 (a)) |
| `SliceAtLty`, `PSliceAt`, `PEIndex`, the pctx functions' cases | new | approved (D5 (a); E§1.2) |
| `lty_excl (SliceAtLty lt px lt_x)`, `pctx_excl (PSliceAt …)` | the focused element's exclusive bytes at its offset (as `PConcatR`), not the plan's `[]` | new item (case of a new constructor; orchestrator decision (a), 2026-12-27; revisit in stage 4) |
| `lty_vin (SliceAtLty lt px lt_x)`, `lty_mfreeb (SliceAtLty _ _ _)` | `lty_vin` also records `lty_fold lt_x = lty_fold lt` (as `ConcatLty`); `lty_mfreeb` is `false` (unfocus before free) | new items (cases of a new constructor; internal) |
| `type_vplace_slice_focus_path_instr`, `type_vplace_slice_focus_const_instr`, `type_vplace_slice_unfocus_instr` (and `ghost_*`) | new rules (stage 3: elements without blocked leaves and receipts) | new items |
| `type_vplace_asslice_focus_path_instr`, `type_vplace_asslice_focus_const_instr`, `type_vplace_asslice_unfocus_instr` (and `ghost_*`) | new rules (the same at the slice place of an array) | new items |
| `lty_sbl (SliceAtLty lt1 _ lt2)` | `lty_sbl lt1 ⊓ lty_sbl lt2` (as `ConcatLty`) | new item (case of a new constructor; internal) |
| focus, unfocus, absorb, share-absorb, column freeze, column unblock, element-wise conversions, `ArrayLty ⇄ SliceLty`, generalized split/join, column box/enum/uniq/union conversions, column give-up | new rules | new items (M§3.4, E§3–7) |
| `lty_rfn (UniqBlocked)`, `oplace_blk_fin`, `vplace_blk_fin` (and `_finb`), `blk_lookup` use | a default (current value) at paths without an entry; the unblock conclusions strengthen vacuously | approved (D3 (a)) |
| `lty_rshape (UniqBlocked)` | new shape (`PlaceIn` or prophetic) | approved (D3 (a)) |
| `blk_lookup_opt`, `blk_rfn`, `syn_pindep` | new printed definitions; `blk_rfn`'s default `PlaceIn x` only at `syn_pindep` types (else the old `PlaceGhost x (blk_lookup ζm q)`) | approved (D3 (a); user decision (c), 2026-12-27, D3 (b) for the other types) |
| split, slice→array, focus rules | more `Skip`s; the premise `∀ e mm, lty_ncol lte e mm = 0` dropped | approved (user decision (a), 2026-12-27) |
| `lty_excl (AsSliceLty n ty (SliceLty lt))` | `slty_excl n lt` (stage 9) | approved (M§4.4, E§6.4) |
| existing `SliceLty ty` split/join rules | kept, as instances at `OfTy` | approved (D10) |
| `lty_shr_bor_ok`, `lty_cfacts`, `lty_scnt`, `lty_rlft` (`SliceLty` case) | the element's (`lty_scnt (SliceLty lt) = lty_scnt lt`, 1 at `OfTy`) | approved (D1 (a)); same values at `OfTy` |
| `lty_shrinb (SliceLty lt)` | `lty_ofty lt = true` in stage 1 (same meaning as today); general elements in stage 5 | approved (D1 (a), D7 (a)) |
| `col_path`, `blk_col_filter` | new printed definitions (the D4 filter in the absorb's transformer) | approved (D4) |
| `type_vplace_slice_absorb_instr` (and `ghost_*`) | new rule, with `PctxNoShr K` (see "Stage 4: state, sixth round") | new item |
| `unblock_tctx_vplace_slice_col` | new rule: the column unblock at the whole referent of a unique borrow (see "Stage 4: state, eighth round"), for leaf types of any kind (no `syn_pindep` premise, "twelfth round") | new item |
| `type_vplace_slice_split_blk_path_instr`, `…_split_blk_const_instr`, `type_vplace_slice_join_blk_path_instr`, `…_join_blk_const_instr` (and `ghost_*`) | new rules: split/join of slice places with blocked columns at the hole of concatenation steps `Ks`, also `…_split_blk_end_instr` (`EndLength`), `PctxNoShr K`, the split `skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip)` (decision (a)); the stage-2 `_elem` rules keep their statements (see "Stage 4: state, ninth round" and "tenth round") | new items |
| `type_vplace_slice_subslice_to_array_blk_instr`, `type_vplace_slice_array_to_subslice_blk_instr` (and `ghost_*`) | new rules: a sub-slice of length `k` with blocked columns as `ArrayLty k lte` and back, `skips (k * lty_num_receipts lte …)` resp. `skips (lty_ncol lte …)` (decision (a)); back only for `0 < k` (see "Stage 4: state, tenth round") | new items |
| `type_vplace_slice_absorb_dep_instr` (and `ghost_*`) | new rule: the D3 (b) absorb (other elements refined by fresh resolved, reserved variables), `Uniq` mode at the whole referent, `PctxNoShr K` (see "Stage 4: state, eleventh round") | new item |
| `type_vplace_slice_absorb_dep_own_instr` (and `ghost_*`) | new rule: the D3 (b) absorb in `Owned` mode (`pctx_ltail K = true`), premise `lctx_lft_alive E L (ty_lft ty)` (see "Stage 4: state, thirteenth round") | new item |
| `col_entries`, `col_entries_from` | new printed definitions (the entries of the D3 (b) absorb's variables) | new item |
| `unblock_tctx_vplace_slice_col_own` | new rule: the column unblock in `Owned` mode at the whole pointee of a box, at the unsized tail of a struct there or at a split part there (`pctx_box_tail K = true`), the recorded bytes written (see "Stage 4: state, fifteenth round" and "sixteenth round") | new item |
| `unblock_tctx_vplace_slice_col_tail` | new rule: the column unblock at a slice reached from the whole referent of a unique borrow by the tail fields of structs (`pctx_fat Kt true = true`, `is_Some (pctx_uend K)`; see "Stage 4: state, seventeenth round") | new item |
| `type_vplace_slice_freeze_instr` (and `ghost_*`) | new rule: the column freeze (E10) at a slice-typed hole, `syn_pindep` leaves, `skips (S (pctx_vne K)) (Seq Skip Skip)`, premise `lctx_lft_incl E L κ (pctx_blft K)` (see "Stage 4: state, eighteenth round") | new item |
| `type_vplace_slice_share_absorb_instr` (and `ghost_*`) | new rule: the share-absorb for `Copy` leaf types, `Seq Skip Skip`, value, refinement and blocking map unchanged, `PctxNoShr K` (see "Stage 5: state, first round") | new item |
| `lty_cunblk` (printed) | the new constructor `scunblk_slice` of `slty_cunblk` (uniform slices) | new item (case of a new constructor of this branch's lty) |
| `unblock_tctx_vplace_slice_comp` | new rule: the compound unblock at a slice-typed hole below a unique borrow (`slty_cunblk`) | new item |
| `type_vplace_asslice_absorb_instr`, `type_vplace_asslice_focus_blk_path_instr`, `…_focus_blk_const_instr`, `type_vplace_asslice_unfocus_blk_instr` (and `ghost_*`) | new rules: the absorb and the `_blk` focus/unfocus at the slice place of an array (see "Stage 4: state, nineteenth round") | new items |
| `pctx_box_tail`, `pctx_cfat`, `vplace_col_finb` | new printed definitions (the premise and the written bytes of the `Owned`-mode column unblock) | new item |
| `blk_split_rel` | new printed definition (the re-keying of the blocking map by the split and the join) | new item |
| `PEIndex` (program `index_ptr`, `pe_wp` at the flag `true`), `pctx_mflag`/`pctx_mokb`/`pctx_ctx` of `PSliceAt`, `lty_wknode (SliceAtLty _ px _)` (`wp_meta s = true`), the premise `wp_meta (pctx_pos K) = true` of the eight focus rules | the bounds check of row 4b (cases of new constructors and statements of new rules of this branch) | approved (user decision (b), 2026-12-27) |
| `type_vplace_slice_focus_blk_path_instr`, `type_vplace_slice_focus_blk_const_instr`, `type_vplace_slice_unfocus_blk_instr` (and `ghost_*`) | new rules: focus/unfocus of elements with blocked leaves or receipts, `PctxNoShr K`, instruction `skips (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip)` for the focus (decision (a)); the stage-3 focus rules keep their statements (see "Stage 4: state, seventh round") | new items |
| `pctx_cpos` | new printed definition (the column positions: struct fields and pointees of boxes of sized types) | new item (stage 6) |
| `type_vplace_slice_absorb_instr`, `type_vplace_asslice_absorb_instr` (and `ghost_*`) | premise `pctx_cpos Ke` instead of `pctx_fields Ke` (weaker; new rules of this branch) | new items (stage 6) |
| `tctx_unfold_oplace_slice_own_at`, `type_vplace_slice_unfold_own_at_instr`, `tctx_fold_oplace_slice_own_at`, `type_vplace_slice_fold_own_at_instr` | new rules: the column unfold/fold of boxes (see "Stage 6: state, first round") | new items |
| `unblock_tctx_vplace_slice_col_cpos` | new rule: the column unblock at the whole referent of a unique borrow at a column position below boxes (`pctx_cpos Ke`), every element `pctx_wset Ke y z.1 z.2` (see "Stage 6: state, second round") | new item (stage 6) |
| `type_vplace_slice_share_absorb_instr` (and `ghost_*`) | premise `pctx_cpos Ke` instead of `pctx_fields Ke` (weaker; a new rule of this branch) | new item (stage 6) |
| `type_vplace_slice_absorb_dep_instr` (and `ghost_*`) | premise `pctx_cpos Ke` instead of `pctx_fields Ke` (weaker; a new rule of this branch, now in `slice_absorb_dep_box.v`) | new item (stage 6) |
| `unblock_tctx_vplace_slice_col_cpos_own` | new rule: the same in `Owned` mode (`pctx_ltail K = true`) at a column position below a box (`pctx_in_region Ke = false`), the bytes of the slice unchanged (see "Stage 6: state, third round") | new item (stage 6) |
| `type_vplace_slice_absorb_dep_own_instr` (and `ghost_*`) | premise `pctx_cpos Ke` instead of `pctx_fields Ke` (weaker; a new rule of this branch, now in `slice_absorb_dep_box.v`) | new item (stage 6) |
| `type_vplace_slice_freeze_instr` (and `ghost_*`) | premise `pctx_cpos Ke` instead of `pctx_fields Ke` (weaker; a new rule of this branch) | new item (stage 6) |
| `tctx_oplace_slice_ofty_sumany_at`, `type_vplace_slice_ofty_sumany_at_instr`, `tctx_oplace_slice_sumany_fold_at`, `type_vplace_slice_sumany_fold_at_instr` | new rules: the enum column lift to `SumAnyLty` and back (the lift with `PctxNoShr K`; see "Stage 7: state, first round") | new items (stage 7) |
| `type_vplace_slice_absorb_sumany_instr` (and `ghost_*`) | new rule: the absorb at a `SumAnyLty` component (E6 (a), E7) | new item (stage 7) |
| `lty_blk_plain` (printed) | new case `SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_blk_plain lt) lts)` (was `False`); occurs only as a premise of `tctx_drop_vplace_uniq` | pure weakening (orchestrator check, 2026-12-29; see "Stage 7: state, second round") |
| `ghost_vplace_slice_freeze_sumany`, `type_vplace_slice_freeze_sumany_instr` | new rule: the column freeze at a component of an enum at any variant | new item (stage 7) |
| `unblock_tctx_vplace_slice_col_sumany`, `sumany_col_wset` | new rule: the column unblock through an enum at any variant (see "Stage 7: state, third round"); new printed definition | new items (stage 7) |
| `ghost_vplace_slice_share_absorb_sumany`, `type_vplace_slice_share_absorb_sumany_instr` | new rule: the share-absorb at a component of an enum at any variant (see "Stage 7: state, fourth round") | new items (stage 7) |
| `lty_cunblk` (printed) | new constructor `cunblk_sumany` (an enum at any variant, `HForall (λ _ lt, ∀ e mm, lty_num_receipts lt (S e) mm = lty_num_receipts lt 1 0) lts`, `ltys_cunblk α 𝔄l lts lts'`); `lty_cunblk` occurs in printed statements only as a premise (`unblock_tctx_vplace_comp`, and through `slty_cunblk` in `unblock_tctx_vplace_slice_comp`) | pure weakening (checked 2026-12-29; see "Stage 7: state, fifth round") |
| examples | new | new items |

## Stage 1: state

Done: clean `make -j16 vos && make -j16 vok`, then a full `make -j16` (the `.vo` files) and
`make interface`, on `slice-unfold`. Interface diff against `origin/main` d7f05d15: no item
removed; added `lty_colok`, `lty_has_ublk`, `lty_ncol` (the closure of the printed `lty_wfg` and
`lty_num_receipts`); 57 items changed, all of the classified kinds: the `SliceLty ty →
SliceLty (OfTy ty)` restatement (the rules, `Kidx`, `Ksub`, `proj_ctx`, `lty_resolve_slice`),
and the `SliceLty` cases of the fixpoints generalized as the `ArrayLty` case without the length,
with the same values at `OfTy` (`lty`, `lty_pat`, `lty_fold`, `lty_rfn`, `lty_vin`, `lty_feq`,
`lty_ufeq`, `lty_wfg`, `lty_uok`, `lty_uniq_bor_ok`, `lty_no_opened`, `lty_nouq`, `lty_sbl`,
`lty_rlft`, `lty_blk_plain`, `lty_scnt`, `lty_shr_bor_ok`, `lty_num_receipts`, `lty_mfreeb` (E9
(a)), `lty_shrinb` (`lty_ofty lt = true`)).

In detail:

- `ltype.v`: the constructor `SliceLty (lt: lty 𝔄)`; `lty_core`, `lty_pat` (`PatStruct [lty_pat
  lt]`), `lty_fold` (`slice_ty (lty_fold lt)`), `lty_ind'` (the `SliceLty` case has an induction
  hypothesis), `lty_feq`/`lty_ufeq` (as `ArrayLty`), `lty_vin` (`Forall (lty_vin lt)`),
  `lty_blft`, `lty_view` (`slice_node (λ _, lty_view lt κ m (pat_nth p 0))`), `ltype_own_ogcp`
  and `ltype_obownb` (`slice_node`/`slice_bnode` of the element interpretation at `pat_nth p
  0`; in `Uniq` mode `⌜lty_feq⌝ ∗` as `ArrayLty`), `lty_no_opened`, `lty_uok`,
  `lty_uniq_bor_ok`. `lty_otoks`, `lty_excl`, `lty_vknown`, `lty_bfacts` keep their default
  cases (`[]`, `[]`, `false`, `True`).
  **Implementation choice (internal):** the elements are interpreted at `o = true` whatever the
  flag `o` of the node: they have no opened nodes (`lty_colok`), so no outer tokens, and
  `lty_otoks (SliceLty _) _ = []` stays consistent with `ltype_obownb_otoks_split` without a pure
  `⌜lty_otoks … = []⌝` per element (the `SumAnyLty` way), which would break the convertibility of
  `SliceLty (OfTy ty)` with today's node. At `OfTy` the `Owned` nodes are convertible to the old
  ones. Consequence: a lemma proved by induction at a fixed `o` (e.g. at `ltype_own_gcp`, which
  is `o = false`) needs its induction generalized over `o` (`revert o`, then the induction
  hypotheses at `o`): done in `ltype.v` (`ltype_own_bown`, `ltype_bown_owned_depth_mono`),
  `bown_obs.v` (`ltype_bown_obs_gen`, `ltype_bown_dep_gen`, `ltype_bown_pin_gen`) and
  `place_resolve.v` (`ltype_own_ogcp_omem`, with `ltype_own_gcp_omem` as its instance).
- `lpath.v`: `lty_rfn` (`imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) xs`), `lty_blk_plain`
  (`lty_blk_plain lt`), the new `lty_ncol` and `lty_num_receipts (SliceLty lt) = lty_ncol lt`
  (E7 (a)); `imap_place_in` and `lty_rfn_slice_ofty` (`lty_rfn (SliceLty (OfTy ty)) xs ζm q =
  inr ((λ x, inl (PlaceIn x)) <$> xs)`), the rewriting facts for the old proofs. All proofs pass.
- `lty_wf.v`: `lty_has_ublk`, `lty_colok b lt` (E§2.1), `lty_wfg (SliceLty lt) = Sized 𝔄' ∧
  lty_wfg (wpos_child …) lt ∧ lty_colok false lt = true`, `lty_nouq`, `lty_shrinb`. All proofs
  pass. Helpers for the old proofs: `lty_wfg_slice_elem_ofty`, the tactic `slice_ofty_wf` (the
  extra goals of `split_and!` on `lty_wfg (SliceLty (OfTy ty))`: patched sites end in
  `exact sized|slice_ofty_wf..]`), and a global `Hint Extern` so that `done` proves
  `Forall (λ _, True) xs` and `lty_vin (SliceLty (OfTy ty)) xs`.
  **Staging choice:** `lty_shrinb (SliceLty lt) = (lty_ofty lt = true)`: as today, only a slice
  of folded elements is shared as a whole (`place_share_comp.v` `shrin_share`: the parallel share
  of general elements needs the credits of every element, `£ (lty_scnt lt)` each, while the
  slice has one batch; stage 5 (shared columns) generalizes it). Printed: same meaning as today.
- `bown_obs.v`: `lty_rok` and all proofs pass.
- `place_resolve.v`: `lty_mfreeb (SliceLty lt) = lty_ofty lt` (E9 (a)), `lty_dclosed`,
  `lty_resolve_slice` at `SliceLty (OfTy ty)`.
  **Decided (internal):** `lty_omem_gen (SliceLty lt)` is, per element at the stride, the cell
  `M (l +ₗ j * syn_bsize 𝔅) (syn_bsize 𝔅)` if `lty_ofty lt`, otherwise the `ArrayLty`-style
  `if lty_sized lt then lty_omem_gen M m lt PMThin … else True`. At `OfTy` it is convertible to
  the old definition (no rewriting lemma), and `ltype_own_ogcp_omem` holds for any element.
  All proofs pass.
- `place_share.v`: `lty_shr_bor_ok`, `lty_cfacts` (the element's), `lty_scnt (SliceLty lt) =
  lty_scnt lt` (1 at `OfTy`); manifest text of `lty_scnt` updated. `place_res_ops.v`:
  `lty_rlft (SliceLty lt) = lty_rlft lt`. `place_res_view.v`: `lty_sbl`; the share view of a
  slice of any elements (`share_view_slice: share_view_bstmt lt → share_view_stmt (SliceLty
  lt)`, the `ArrayLty` proof without the length and the bytes; it replaces the `OfTy` lemma),
  `slice_node_rfn`/`slice_bnode_rfn` at any element (the `OfTy` versions are gone).
- The restatement `SliceLty ty → SliceLty (OfTy ty)` in all files (about 590 occurrences,
  script: wrap every non-place argument of `SliceLty` in `OfTy`).

Pitfalls met in stage 1 (useful for the later stages):
- a proof that does `apply X_lemma_at_OfTy` in the `SliceLty lt` case of an induction now tries
  to unify `OfTy ?ty` with `lt` by unfolding and can loop (`place_res_view.v` took more than the
  2700 s `coqc-timeout` at `apply share_view_slice`); give the general case its own lemma;
- `rewrite imap_place_in` needs the element type explicitly (`(imap_place_in (𝔄:=intₛ i32))`):
  `~~ ?𝔄` does not unify with `Z`.

Typical fixes: `rewrite lty_rfn_slice_ofty` (or `?imap_place_in` after a `/=`) where a proof
computed `lty_rfn (SliceLty _)` to a `fmap`; the element at `pat_nth (PatStruct [PatLeaf]) 0`
(`rewrite /pat_nth /=`); `lty_wfg (SliceLty (OfTy ty))` gives more goals to `split_and!`
(`slice_ofty_wf`; inside a `first [...]` list the `..` form does not parse, wrap the
alternative in parentheses); in inductions name the 12th case `𝔄 lte IHe` and copy the
`ArrayLty` bullet without the length; a lemma at a fixed `o` whose `SliceLty` case uses the
induction hypothesis needs `revert o` (elements at `o = true`).

## Stage 2: state

Done (on `slice-unfold`, each commit at a clean `vos` + `vok`; no existing printed statement changed):
- `lty_wf.v`: `lty_colok_no_open: lty_colok b lt = true → lty_no_open lt` (the elements of a
  uniform slice have no opened nodes at any pattern) and `ltype_obownb_colok_o` (their
  interpretation does not depend on `o`, from `ltype_obown_split` and `otoks_nil`).
- `place_slice.v`: `ltype_obown_array_slice` (`ArrayLty n lt` at any `o` ⊣⊢ `SliceLty lt` at
  any `o'`, for `lty_colok b lt` and `length = n`); `slice_to_array_bconv` and
  `array_to_slice_bconv` are now at any element with `lty_colok b lt` (the `OfTy` rules of
  place_proj_cases.v use them at `b = false`); `ltype_obown_array_ofty` is gone.
  New (internal): `lty_num_receipts_le_ncol`, `lty_colok_excl` (no exclusive bytes for a
  uniform element without blocked leaves), `pat_blk_array_elem`, `pat_blk_slice_elem`,
  `pat_blk_concat_slice_elem`, `lty_rfn_path_irrel` (the refinement of a place without blocked
  leaves, `pat_blk_lfts (lty_pat lt) = []`, does not depend on its path), `imap_rfn_irrel`,
  `lty_rfn_slice_irrel`, `lty_rfn_concat_slice_elem`, `ltype_obown_slice_elem` (the elements
  of such a slice place at the path-free refinement), `slice_split_elem_bconv`,
  `slice_join_elem_bconv`, `lty_vin_slice_concat_elem`, `lty_vin_concat_slice_elem`, the
  `lty_wfg_*_elem` lemmas, `lty_rfn_array_slice_elem` (the refinements of `ArrayLty k lt` and
  `SliceLty lt` agree at length `k`), `lty_excl_array_elem`, `lty_num_receipts_array_slice_elem`.
- `slice_uniq_place.v`, `place_proj_cases.v` (internal): the refinement equality premise of
  `uniq_hole_conv_slice`, `uniq_hole_conv_asslice`, `vplace_conv_gen_uniq_hole`,
  `vplace_conv_gen_hole`, `vplace_ghost_change_hole`, `vhole_conv_concats`, `vhole_conv_asslice`
  is now under the facts and the precondition (`∀ xl y ζm q, Q xl → P y xl → …`).
- `place_proj_cases.v`, new rules (new items, to be added to the manifest at the closing):
  - `type_vplace_slice_subslice_to_array_elem_instr`, `type_vplace_slice_array_to_subslice_elem_instr`
    (and their `ghost_*` forms): `SliceLty lte ⇄ ArrayLty k lte` in a split slice place at a
    slice-typed hole, for `lty_colok false lte = true`, `∀ e mm, lty_ncol lte e mm = 0` and
    `pat_blk_lfts (lty_pat lte) = []`. **Both** directions have the precondition
    `length (…) = k`: the refinements agree only at that length (the elements of `ArrayLty k`
    beyond `k` are refined by their values), and the owned interpretation of the array place
    cannot give the length to the conversion framework (which needs the equality before the
    conversion runs). The `OfTy` rules keep their statements and proofs (the `OfTy` array to
    slice rule has no precondition).
  - `type_vplace_slice_{split_path,split_const,split_end,join_path,join_const,join_end}_elem_instr`
    (and `ghost_*`, with `ghost_vplace_slice_join_len_elem`): the split and join of `SliceLty
    lte` at a slice-typed hole for `pat_blk_lfts (lty_pat lte) = []` (paths do not matter);
    the splits also need `∀ e mm, lty_ncol lte e mm = 0`. The `OfTy` rules (D10) are now their
    instances (one-line proofs), with unchanged statements.
- `place_proj_cases.v`: `type_vplace_asslice_{split_path,split_const,join_path,join_const}_elem_instr`
  (and `ghost_*`): the same at the slice place of an array (`AsSliceLty n ty (pctx_plug Ks
  (SliceLty lte))`); the `OfTy` asslice split/join rules are their instances.
- `slice_own_place.v` (new): `hole_bconv_nonleaf`, `lty_colok_struct_ofty`,
  `lty_ncol_struct_ofty`, `slice_bmask_none`, `prfn_bmask_slice_fields_in`,
  `slice_struct_unfold_bconv`, `slice_struct_fold_bconv` (the tree of every element is the leaf
  of its bytes, for the leaf and for the struct of its fields, so the tree of the slice place
  does not change), `lty_wfg_slice_unfold_struct`, `lty_wfg_slice_fold_struct`, and the rules
  (new items) `tctx_unfold_oplace_slice_struct` / `tctx_fold_oplace_slice_struct`:
  `SliceLty (OfTy (struct_ty L tyl)) ⇄ SliceLty (StructLty L (hmap OfTy tyl))` at a
  slice-typed hole of an owned place (`PctxOwnedPath K`, `pctx_hnsl K`), by
  `tctx_oplace_change_bhole`.
- `examples/slice_unfold.v` (new; `!assumptions` lines in setup.txt): `unfold_fold` (the
  elements of a `Box<[(u64,u64)]>` unfolded and folded back) and `get_snd` (`b[i].1` read in
  the unfolded slice place through the `_elem` split rules and `ArrayLty 1 P0`, joined and
  folded back).

Done in the second stage-2 round (each item checked; no existing printed statement changed):
- `place_proj_cases.v`: `type_vplace_asslice_subslice_to_array_elem_instr`,
  `type_vplace_asslice_array_to_subslice_elem_instr` (and `ghost_*`): the slice-hole `_elem` array
  rules at the slice place of an array, with the same premises (`lty_colok false lte`, no
  receipts, no blocked leaves) and the length precondition in both directions (new items).
- **Refinement-changing hole conversions (internal).** `slice_uniq_place.v`: `rfn_conv r r'` (the
  same metadata, denotation and masks, and the reservations of `r`), `rfn_conv_eq`,
  `uniq_hole_conv_slice_rfn` and `vplace_conv_gen_uniq_hole_rfn` (the premise "same refinement"
  weakened to `rfn_conv` of the refinements of the hole). `place_proj_cases.v`:
  `uniq_hole_conv_asslice_rfn`, `vhole_conv_asslice_rfn`, `vplace_conv_gen_hole_rfn` (the owned
  case keeps the tree: `hole_keep` from the masks), `vplace_ghost_change_hole_rfn`,
  `vhole_conv_concats_rfn`. The old lemmas (`uniq_hole_conv_slice`, `vplace_conv_gen_uniq_hole`,
  `uniq_hole_conv_asslice`, `vhole_conv_asslice`, `vplace_conv_gen_hole`,
  `vplace_ghost_change_hole`, `vhole_conv_concats`) are now their instances (`rfn_conv_eq`), with
  unchanged statements.
- `slice_own_place.v`: `slice_struct_unfold_obown`, `slice_struct_fold_obown` (the element-wise
  conversion at the same tree, any `o`); `slice_struct_unfold_bconv`/`_fold_bconv` use them.
- `slice_elem_place.v` (new, after `place_proj_cases.v`): `rfn_conv_slice_fmap`,
  `rfn_conv_in_fields`, `rfn_conv_fields_in`, `lty_rfn_slice_struct_fields`,
  `rfn_conv_slice_struct_unfold`/`_fold`, `rfn_conv_parray_set`, `rfn_conv_asslice` (internal);
  the rules (new items) `type_vplace_slice_unfold_struct_instr` /
  `type_vplace_slice_fold_struct_instr` (at a slice-typed hole of any `K` with `PctxNoRes K`,
  `pctx_hnsl K`; `Uniq` mode at the whole referent of a unique borrow, `Owned` mode otherwise, a
  change of the view below a shared reference) and `type_vplace_asslice_unfold_struct_instr` /
  `type_vplace_asslice_fold_struct_instr` (at the slice place of an array at any hole), with
  their `ghost_*` forms. Both are stated at the whole slice place (`Ks = PHole`): a part of a split
  slice place is converted after the join (a version at the hole of `Ks` needs `rfn_conv` through
  the concatenation steps).
- `examples/slice_unfold.v`: `unfold_fold_uniq` (the elements of the referent of
  `a: &mut [(u64, u64)]` unfolded and folded back in `Uniq` mode); `!assumptions` line in
  setup.txt.
- Manifest: `@check` entries for all the new rules of stage 2 (the `_elem` split/join and array
  rules, `tctx_unfold_oplace_slice_struct`, the vplace and asslice unfold/fold rules).

Done in the third stage-2 round (no existing printed statement changed):
- `slice_elem_place.v`: the generic element conversion `elem_conv lte lte'` (internal: same
  tree, `rfn_conv` of the refinements at any path, the facts of the slice place: folded type,
  no blocked leaves before and after, `lty_colok`, `lty_ncol` not larger, `lty_wfg`, `lty_vin`,
  and the owned element interpretation at `o = true`, any `bk iv m`), its slice lemmas
  (`rfn_conv_slice_elem`, `lty_wfg_slice_elem_conv`, `slice_elem_conv_obown`,
  `slice_elem_conv_bconv`) and the generic rules (internal: `elem_conv` is semantic)
  `tctx_oplace_slice_elem_conv`, `ghost_vplace_slice_elem_conv` /
  `type_vplace_slice_elem_conv_instr` (these need `Sized` of the element, for
  `vhole_conv_concats_rfn`: Sized auto-approval) and `ghost_vplace_asslice_elem_conv` /
  `type_vplace_asslice_elem_conv_instr`. Instances: `elem_conv_struct_unfold`/`_fold` and, at a
  position inside the element reached by struct fields, `elem_conv_plug` (from
  `rfn_conv_pctx_fields`, `lty_colok_plug_fields`, `lty_ncol_plug_fields`,
  `obown_plug_fields`: the field interpretation by `ltype_obown_gstruct_field`, the offsets at
  `PMThin`).
- New printed definition `pctx_fields Ke` (the hole is reached by fields of structs without a
  tail) and new rules (new items) `tctx_unfold_oplace_slice_struct_at` /
  `tctx_fold_oplace_slice_struct_at`, `type_vplace_slice_unfold_struct_at_instr` /
  `type_vplace_slice_fold_struct_at_instr`, `type_vplace_asslice_unfold_struct_at_instr` /
  `type_vplace_asslice_fold_struct_at_instr`: the struct unfold/fold at `pctx_plug Ke _` inside
  every element, premises `pctx_fields Ke` and `pat_blk_lfts (lty_pat (pctx_plug Ke X)) = []`
  of the input `X`. The `PHole` rules (`tctx_unfold_oplace_slice_struct`,
  `type_vplace_slice_unfold_struct_instr`, `type_vplace_asslice_unfold_struct_instr` and the
  folds) are now their instances with unchanged statements; they moved from
  `slice_own_place.v` (the tctx rules) to `slice_elem_place.v`; the struct-specific slice
  lemmas they used are gone.
- `examples/slice_unfold.v`: `unfold_fold_nested` (`Box<[((u64, u64), u64)]>`: the elements,
  then the field `.0` of every element, unfolded and folded back); `!assumptions` line; manifest
  entries (`@print pctx_fields`, `@check` for the `_at` rules).

Pitfalls met in stage 2:
- write an element place type in the syntactic form the rules produce
  (`StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl))`, not `StructLty PL
  +[OfTy u64t; OfTy u64t]`): with the computed form, the unification of the next rule's
  input with the context took more than the 600 s goal timeout;
- in a specification, `Z.to_nat i < length xs` next to `Z` arguments elaborates in `Z`; write
  `(… < …)%nat`; and `lia` may see `length xs` at two convertible element types as two atoms
  (use `exact`/`apply` there).
- `apply rfn_conv_slice_fmap` fails to unify with a `fmap` whose element type is the unfolded
  form of `prfn 𝔅` (from `lty_rfn_slice_ofty`): give the two functions explicitly;
- a `∀` inside the `λ mask π` of an example's specification needs `(…)%type` (bi scope).

### Point for stage 5 (receipts of shared columns): decided, option (a) (user, 2026-12-27)

The design allows the general split and join of slices whose columns are `ShrBlocked` (M§4.3:
`&a[1..]` while `&a[i].0` is alive). The receipts do not allow the split: `lty_num_receipts
(SliceLty lt) = lty_ncol lt` (one batch per column), and a split gives each part a batch,
`2 · lty_ncol lt`, while a place change may not increase the receipts (`vplace_ghost_change_hole`:
`lty_num_receipts lt' ≤ lty_num_receipts lt`). The same holds for `SliceLty lt → ArrayLty k lt`
(`k · lty_num_receipts lt`). Stage 2 therefore requires `∀ e mm, lty_ncol lt e mm = 0` (no
blocked leaves, no receipts) for these rules, which covers every stage-2 use (columns are
blocked only from stage 4 on). Options for stage 5: (a) mint the receipts of the second part
with the `Skip`s of the rule (the receipt count of a ghost rule of `k` steps grows with `k`;
a split would need `lty_ncol lt` more `⧗` batches); (b) count the receipts of a split slice
part of a uniform slice once (a `ConcatLty` case of `lty_num_receipts` that takes the maximum
of its parts when both are `SliceLty` of the same element type; a printed change of
`lty_num_receipts`); (c) keep the restriction (sub-slices only of unblocked columns).
Recommendation: (a) if the minting is as cheap as for focus (M§3.4 rule 1 mints the receipts of
the copy the same way), else (c).

## Stage 3: plan

Constructors and step (M§3.4, E§1.2, E§7.1; D5 (a)):
- `SliceAtLty (lt: lty 𝔄) (px: plen) (lt_x: lty 𝔄) : lty (sliceₛ 𝔄)`, as the last constructor
  of `lty` (a 23rd case of `lty_ind'`, so the existing intro patterns only gain a last
  alternative). Element `k := px_len px 0` has `lt_x`, the others `lt`; absolute element paths
  (`fcode j ++ q` for every `j`), so `lty_rfn (SliceAtLty lt px lt) = lty_rfn (SliceLty lt)`.
  `lty_pat = PatStruct [lty_pat lt; lty_pat lt_x]`; the node is `slice_node` with the child
  `λ j, if j = k then (lt_x at pat_nth p 1, at the flag o) else (lt at pat_nth p 0, at o =
  true)` and `⌜px_ok px ∧ k < length⌝`; `lty_fold = slice_ty (lty_fold lt)`, `lty_feq`: also
  `lty_fold lt_x = lty_fold lt`; `lty_otoks = lty_otoks lt_x` (E1); `lty_num_receipts =
  lty_ncol lt + lty_num_receipts lt_x`, `lty_ncol = lty_ncol lt + lty_ncol lt_x` (E7);
  `lty_colok` of `lt` only; `lty_wknode`: `px_closed px`, `px_end px = false`; `lty_excl = []`;
  `lty_vin`: `px_ok`, `k < length`, `lty_vin lt` off `k`, `lty_vin lt_x` at `k`; the other
  fixpoints as `SliceLty` with the second child at `k`.
- `PSliceAt (lt: lty 𝔄) (px: plen) (w: ~~𝔄) (K: pctx 𝔅 𝔄) : pctx 𝔅 (sliceₛ 𝔄)` (last
  constructor of `pctx`): `pctx_plug = SliceAtLty lt px (pctx_plug K _)`, `pctx_get = pctx_get
  K (nth k xs w)`, `pctx_set = <[k := …]>`, `pctx_path = pctx_path K (fcode k ++ q)`, `pctx_in`:
  `px_ok px ∧ k < length ∧ pctx_in K`, `pctx_thin_ptr = + k·sz`, `pctx_pat = PatStruct [lty_pat
  lt; pctx_pat K p]`, `pctx_pclosed`: `px_closed px`, `pctx_nend`: `px_end px = false`; owned
  step (`PctxOwnedPath`, `PctxUExcl`, `PctxNoShr`, `PctxNoRes`, `PctxVRoot` as `PElem`).
- `PEIndex (px: plen) (sz: nat) (p: place_expr)`: MiniRust's `Index` (`@minirust`
  lang/step/expressions.md, `eval_place` of `PlaceExpr::Index`, at 063d7841): the thin place
  at `+ px_len px · sz`, `pe_kind = MKThin`, `px_closed px`. As `PEElem` (`Index 0`) and
  `PESubR` today it does not check the index against the length (MiniRust: UB out of bounds):
  the focus rule has the precondition `i < length`, so a typed program never indexes out of
  bounds. Recorded as a deviation in the comment of `PEIndex` (E§1.2 decided the form).
- Rules: focus (path, constant) and unfocus at any `K` with `PctxNoRes K`, `pctx_hnsl K`, with
  the view case (`type_change_vplace_view`), also at the slice place of an array; the focus
  mints the receipts of the copy (`lty_ncol lt` more) with its `Skip`s.
- Examples: `a[k].1 += 1` at a run-time `k` in `Box<[(u64, u64)]>` and `&mut [(u64, u64)]`.

Work list (by file, the order of the build): `ltype.v` (constructor, `lty_ind'`, every
fixpoint: about 35 cases, the node lemmas), `lpath.v` (pctx step, about 60 fixpoint cases,
`lty_rfn`, `lty_ncol`), `lty_wf.v`, `bown_obs.v`, `pctx_tree.v`, `pctx_acc.v`, `pctx_xacc.v`,
`bmask_plug.v`, `place_*.v`; then 88 `lty_ind'` inductions and about 55 `pctx` inductions with
explicit intro patterns gain a case each.

## Stage 3: state

On `slice-unfold-wip` only (`slice-unfold` is at the end of stage 2):
- `ltype.v` (checks to its end on a /tmp copy against the `.vos` of its dependencies): the
  constructor `SliceAtLty lt px lt_x` (last of `lty`), the case `H22` of `lty_ind'`, the cases
  of `lty_core`, `lty_pat`, `lty_otoks` (E1), `lty_fold`, `lty_feq` (with `lty_fold lt_x =
  lty_fold lt`), `lty_ufeq`, `lty_cpdb`, `lty_vin` (`px_ok`, `px_len px 0 < length`, the element
  place types by lookup), `lty_blft`, `lty_view`, `ltype_own_ogcp` (`Owned`: `sliceat_node`,
  the focused element at the flag `o`, the others at `o = true`; `Uniq`: `cpd_own` of
  `sliceat_bnode`, as `SliceLty`), `ltype_obownb`, `lty_is_cpd`, `lty_no_opened`,
  `lty_uknode` (`URoot`/`UTail`: `lty_esized` and the fold equation; `UESl`: the fold
  equation; `UIn`: none, as `SliceLty`), `lty_uok`, `lty_uniq_bor_ok`; the other fixpoints of
  `ltype.v` keep their defaults (`lty_sshapeb`, `lty_fatb`, `lty_excl`, `lty_vknown`,
  `lty_bfacts`: as `SliceLty`). New node lemmas: `sliceat_node`/`sliceat_bnode` (the pure fact
  `px_ok px ∧ px_len px 0 < length es` and `elems_node`/`elems_bnode` of the child `λ j, if
  decide (j = px_len px 0) then cx else c`), `sliceat_node_bown`, `big_sepL2_at_sep`,
  `elems_bnode_at_sep`, `sliceat_bnode_sep`; the inductions of `ltype.v` have their
  `SliceAtLty` cases.
- In all files, the explicit intro patterns of `lty_ind'` inductions end with the new case
  `|𝔄 ltS pxS ltX IHS IHX]` (70 patterns), and the `destruct lt as [...]` patterns have one
  more (empty) branch, written `| |]` (`||` is a token and does not parse).
- `lpath.v`, begun: `lty_rfn` (`imap`, `lt_x` at `j = px_len px 0`), `lty_ncol = lty_ncol lt +
  lty_ncol lt_x`, `lty_num_receipts = lty_ncol lt + lty_num_receipts lt_x` (E7),
  `lty_blk_plain`, and `SliceAtLty` in `lty_sshape`, `lty_rsshape`, `lty_rpshape`, `lty_pmok`
  (and `lty_sshapeb` of `ltype.v`): its refinement is a list of the length of the value, and it
  is the referent of a box of a slice. `lpath.vos` builds (`make
  src/lambda_verus/typing/lpath.vos`); in the proofs, `lty_rfn_blk_irrel` has its case; the
  next failing proof is `lty_rfn_sshape_gen` (the goal-list selectors `[...]` after `using
  lty_ind'` need one more entry, as in `lty_rfn_blk_irrel`). The `pctx` step `PSliceAt` is
  not added yet. Then the files in build order. A typical new induction case is the `SliceLty` one with the child chosen by
  `destruct (decide _)` (IH `IHX` at the focused element, `IHS` elsewhere), or for lemmas that
  move resources of the focused element only, `sliceat_bnode_sep`.
- Pitfall: `||` in an intro pattern is the `||` token; write `| |`.
- `lpath.v`: the proofs of the `SliceAtLty` cases pass (`lty_rfn_sshape_gen`,
  `lty_rfn_rpshape_gen`, `lty_uniq_bor_ok_unone`). The step `PSliceAt lt px w K` (last
  constructor of `pctx`) and its cases in every `pctx` fixpoint: `pctx_get`/`pctx_set`/
  `pctx_reset`/`pctx_bget` at `nth (px_len px 0) xs w` (`pctx_set`, `pctx_bset`: `<[k := …]>`),
  `pctx_path` at `fcode k ++ q`, `pctx_in` (`px_ok`, `k < length`), `pctx_thin_ptr` and
  `pctx_hole_offset` at `k * syn_bsize 𝔄`, `pctx_rfn` (`imap`, as `lty_rfn` of `SliceAtLty`),
  `pctx_pat` (`PatStruct [lty_pat lt; _]`), `pctx_nrc = lty_ncol lt + pctx_nrc K`,
  `pctx_excl = []` (as `lty_excl`), `pctx_nend`/`pctx_mokb`: `px_end px = false`,
  `pctx_pclosed`: `px_closed px`, `pctx_sstep = True`, `pctx_no_sum = False`, `pctx_okeys`
  (the pattern of the siblings), `pctx_otoks K`, `pctx_ctx` (`concatr_ctx false` unless
  `px_end`), `pctx_place` (`PEIndex px (syn_bsize 𝔄) r`), `pctx_obgownb` (the siblings
  `[∗ list] j ↦ x; tπj ∈ xs; tπs, if decide (j = k) then emp else ltype_obownb bk true false
  false iv lt …`, as `big_sepL2_delete` gives, and the hole at `tπs !! k`); instances
  `PctxSwf`, `PctxNoShr`, `PctxOwnedPath`, `PctxSized` (`Sized` of the element, as `PElem`).
- `lpath.v`: all proofs of the `PSliceAt` cases pass (checked on a /tmp copy; `lpath.vos`
  builds). New list helpers `nth_list_insert`, `nth_list_insert_ne`, `imap_list_insert`,
  `list_insert_nth_id`, `nth_lookup_lt` (the focused element `nth k xs w`).
- `lty_wf.v` (all proofs pass on a /tmp copy; `lty_wf.vos` builds): `lty_snode`, `lty_nouq`,
  `lty_has_ublk`, `lty_wknode` (`SliceAtLty _ px _`: `px_end px = false ∧ px_closed px`),
  `lty_wfg (SliceAtLty lt px lt_x) = Sized ∧ lty_wfg (wpos_child …) lt ∧ lty_colok false lt ∧
  lty_wfg (wpos_child …) lt_x`, `pctx_gpos`/`pctx_hnsl` of `PSliceAt` as `PElem`;
  `lty_colok` and `lty_shrinb` keep `false`/`False` for `SliceAtLty` (no focus inside an
  element, no share of a focused slice as a whole).
- `bown_obs.v`: `lty_rok` (the focused element at `pat_nth p 1`), the `SliceAtLty` cases of
  `lty_rok_rfn`, `lty_rok_plug` and the four node inductions (`ltype_bown_obs_gen`,
  `_dep_gen`, `_pin_gen`, `_len_gen`: the `SliceLty` case with `destruct (decide (j = k))`,
  `IHX o` at the focused element and `IHS true` at the others).
- Helper for the stage-3 checks: `allerr.py` misses errors whose message spans
  two lines (the `awk` filter of `cgk`); an unfiltered copy (the `coqc` call without the `awk`)
  finds them all.
- `place_expr.v` (all proofs pass): `PEIndex px sz p` (last constructor), MiniRust's `Index`
  (`@minirust` permalink at 063d7841 in its comment): thin, at `+ px_len px 0 * sz` (the
  `PESubR` address program, `px_expr`; junk `pe_place_a p` at `EndLength`), `pe_wp` with
  `⌜px_closed px ∧ px_end px = false⌝` and `px_ok`. **Deviation (recorded in
  minirust-ops.md, "Index places"; the user is asked whether to keep it):** no bounds check (the
  focus rule's `i < length` keeps typed programs in bounds); a check can be added in `pe_wp`
  at the flag `true` (the metadata of the slice), as `PESubR` reads it.

- `lpath.v`: the `PSliceAt` case of `pctx_obgownb` also records the lengths of the trees of the
  other elements (`⌜∀ π j tπj, j ≠ k → tπs !! j = Some tπj → length (bt_bytes (tπj π)) =
  syn_bsize 𝔄'⌝`, after the tree equation; internal): the offset of the focused element in the
  tree of the slice needs them, and `ltype_obown_gplug_open` gives them at a valid range
  (`sibs_bown_len`). New `imap_insert_at` (two maps that differ only at `k`), `nth_lookup_lt`
  moved before it.
- `bmask_plug.v` (all proofs pass on a /tmp copy): `pctx_hslot`, `pctx_hfits`, `pctx_umsep` at the
  focused element; `smask_insert`, `smask_insert_self`, `smask_imap_at`, `smask_imap_plug`; the
  `PSliceAt` cases of `prfn_bmask_plug`, `pctx_obgownb_umsep`, `pctx_hole_offset_bset`,
  `pctx_rfn_bset`, `pctx_hfits_valid`.
- `pctx_tree.v` (all proofs pass on a /tmp copy): `pctx_no_ref`, `pctx_rmk` cases; helpers
  `big_sepL2_imap_l'` (a copy of the one in `place_res_view.v`, to be deduplicated),
  `big_sepL2_insert_triv_l`/`_r`, `elems_bnode_focus` (the elements of a focused slice node: the
  siblings in the `big_sepL2_delete` form and the focused element), `sibs_bown_len`,
  `elems_tree_at`, `elems_tree_prefix_len`, `elems_tree_replace`, `elems_tree_self` (the tree of a
  slice at its element `k`: offset `k * syn_bsize`); the `PSliceAt` cases of every induction.
- Pitfalls: in the proof mode, `rewrite` rewrites the hypotheses too (the first match may be in a
  hypothesis): use `iEval (rewrite …)` for the goal only; `rewrite decide_True` leaves `if left _`
  (not iota-reduced), so `iFrame` then fails: `destruct (decide (k = k)) as [_|]; [|done]`
  instead; `lia` may see `length x` at `~~(sliceₛ 𝔄)` and at `list (~~𝔄)` as two atoms (use
  `exact`/`Nat.nlt_ge`).
- Tooling: `cgk-raw` is `cgk` without the `awk` filter; `allerr.py` uses it (set
  `ALLERR_FILTERED=1` for the old behaviour), ignores the errors after the last line of the file,
  and prints the whole message of an error (shortened in the middle); `addcase.py
  FILE LEMMA CASEFILE` inserts a proof case before the `Qed.` of a lemma.

- `pctx_retype.v`, `pctx_acc.v` (all proofs pass on /tmp copies): `pctx_acc.v` has the
  `PSliceAt` cases of its fixpoints (`pctx_kind`, `pctx_hξi`, `pctx_ptrs`, `pctx_bptrs` with
  `⌜px_ok px ∧ k < length⌝`, the lists) and of every induction; new `hole_agree_sliceat`,
  `elems_tree_replace_same`, `pctx_acc_sliceat` (the access below a pointer, as
  `pctx_acc_elem`). `pctx_xacc.v`: `pctx_hoffset` (`k * syn_bsize + …`), `pctx_xfree`,
  `pctx_ufit` cases; its proofs are blocked by the open point below.

- After decision (a) below (checked on /tmp copies): `lty_excl`/`pctx_excl` cases (ltype.v,
  lpath.v), the five `PSliceAt` cases of `pctx_xacc.v` (as `PSum`); `lpath.v`, `pctx_tree.v`,
  `pctx_acc.v`, `pctx_xacc.v`, `vplace.v`, `place_ghost.v`, `place_own.v` (`pctx_hole_offset_set`,
  `pctx_in_bset`, `pctx_bset_set`), `place_shr.v`, `place_resolve.v` pass.
- **Internal choices (stage 3, later files):** `lty_mfreeb (SliceAtLty _ _ _) = false` and
  `lty_omem_gen` of it `True` (a focused slice place is unfocused before its memory is freed;
  printed `lty_mfreeb`: a new-constructor case); `pctx_ltail`, `pctx_nbin`, `pctx_unode`:
  `PSliceAt` passes through (as `PElem`). `lty_vin (SliceAtLty lt px lt_x)` also records
  `lty_fold lt_x = lty_fold lt` (a new-constructor case; as `ConcatLty`): the shared view of the
  focused element needs it (`shr_pctx_view`), and `pctx_feq (PSliceAt lt0 …) X` is
  `lty_fold (pctx_plug K X) = lty_fold lt0 ∧ pctx_feq K X` (as `PConcatR`), so that
  `lty_vin_plug` holds. `pctx_vin (PSliceAt lt px w K) ys`: `px_ok px`, `px_len px 0 < length
  ys`, the other elements in `lt`, and `pctx_vin K` at the focused element. `pctx_sguards`: the
  pure facts and the guards of the focused element at its offset.

### Exclusive bytes of `SliceAtLty` (decided: (a))

**Decision (orchestrator, 2026-12-27): option (a).** `lty_excl (SliceAtLty lt px lt_x) =
(λ k, px_len px 0 * syn_bsize 𝔄 + k) <$> lty_excl lt_x` and `pctx_excl (PSliceAt lt px w K) Xh
= (λ k, px_len px 0 * syn_bsize 𝔄 + k) <$> pctx_excl K Xh`, as `PConcatR`. It is the case of a
new constructor (no existing statement changes): a new item of the printed-change table.
**Stage 4 must revisit it** once columns have blocked leaves (the other elements then have
exclusive bytes, which a static list at `lt` cannot enumerate per element).

The analysis that led to it:

`lty_excl (SliceAtLty lt px lt_x) = []` and `pctx_excl (PSliceAt …) Xh = []` (the plan's
value, "as `SliceLty`: not below a union field"). `pctx_xacc.v` needs, at every context in a
region, that the exclusive bytes of the root are those of the rest plus the hole's at the hole
offset (`elem_of_pctx_excl`, `pctx_excl_perm`; used by `pctx_obgownb_xexch`, `_xret`, `_xfree`,
i.e. the exchange of exclusive bytes at union fields). With `[]` at `PSliceAt` this is false as
soon as the hole has exclusive bytes (`X ≠ []`), e.g. an unfolded union inside the focused
element (`lty_wfg` of the focused element `lt_x` allows it). Options:
- (a) `lty_excl (SliceAtLty lt px lt_x) = (λ k, px_len px 0 * syn_bsize 𝔄 + k) <$> lty_excl lt_x`
  and `pctx_excl (PSliceAt lt px w K) Xh = (λ k, px_len px 0 * syn_bsize 𝔄 + k) <$> pctx_excl K
  Xh` (the focused element's exclusive bytes at its offset, as `PConcatR`; the other elements
  are at `lt` with `lty_colok`, without exclusive bytes in stage 3). Printed change: the
  `SliceAtLty` case of `lty_excl` differs from the plan's `[]` (a new constructor, so no existing
  statement changes). The lemmas then hold by the induction hypothesis (as `PSum`). Stage 4
  (blocked columns, whose leaves have exclusive bytes) must revisit it: a static list cannot
  enumerate the other elements; with the plan's "never below a union field" the undercount only
  matters in stage 9.
- (b) keep `[]` and add a premise to `elem_of_pctx_excl`, `pctx_excl_perm` and the `x*` lemmas
  (no `PSliceAt` step on the region path of `K`, or `X = []`); every caller (the union-field
  rules) must then supply it, and holes with exclusive bytes inside a focused element are not
  supported by those rules.
- Recommendation: (a), internal to the stage-3 work and consistent with `PConcatR`; it is the
  only printed difference (a new case) and it keeps the union rules usable inside a focused
  element.

## Next steps

Stage 3 is done (clean `make -j16 vos && make -j16 vok`, on `slice-unfold`); see "Stage 3: state"
below the table of printed changes. Stage 4 is begun; the decisions are recorded in "User
decisions of 2026-12-27" and the next steps in "Stage 4: state, sixth round" below. Next: stage 4 (D3 (a), D4 filter, column unblock, D6 (a)
fact, absorb, column freeze; see the staged plan), which must also revisit the stage-3 internal
choices recorded there (the focus needs `∀ e mm, lty_ncol lte e mm = 0`; `lty_excl` of
`SliceAtLty` counts only the focused element).

### User decisions of 2026-12-27 (recorded)

1. **Phantom leaves of prophecy-dependent types: option (c)** of the open decision below. Blocked
   leaves without an entry in the blocking map whose type is prophecy-dependent (e.g.
   `UniqBlocked (&mut u64) α` from a column borrow of `a[i].0` in `a: &mut [(&mut u64, u64)]`)
   use D3 (b): when the column is blocked (absorb, column freeze), each sibling gets a fresh
   prophecy variable, resolved (to its current value) and reserved, so that the final value of a
   given-up place mentions only reserved variables and `tctx_drop_vplace_uniq`
   (`lty_blk_plain_dep`) holds. Prophecy-independent leaves keep D3 (a) (`PlaceIn x`). No printed
   statement changes and no Rust program is excluded. Example to add (Rust in comments):
   `fn get<'a>(a: &'a mut [(&'a mut u64, u64)], i: usize) -> &'a mut &'a mut u64 { &mut a[i].0 }`.
2. **Receipts of split/slice→array/focus (the "Open point for stage 5"): option (a).** The split,
   slice→array (`subslice_to_array`, asarray) and focus rules mint the extra `lty_ncol lt`
   receipts with their `Skip` steps (approved: their printed programs get more `Skip`s), and the
   premises `∀ e mm, lty_ncol lte e mm = 0` are dropped from them (a weakening). Example to add:
   `fn f(v: &mut [(u64, u64)], i: usize, j: usize) -> u64 { let x = &v[i].0; v[j].1 += 1; *x +
   v[j].1 }`. The focus's receipts in stage 4, the others in stage 4 or 5.
3. **`PEIndex`: option (b), a bounds check** (see "PEIndex: bounds check" below); before stage 5.

### Representation of decision 1 (decided, internal)

- **`syn_pindep 𝔄 : bool`** (new printed definition, `lpath.v`): a decidable syntactic
  approximation of `proph_indep` (the scalars `intₛ`, `boolₛ`, `unitₛ`, `positiveₛ`,
  `thin_ptrₛ`, `fbytesₛ`, `rptrₛ`, `vtable_ptrₛ`, and `gstructₛ` of such fields);
  `syn_pindep_indep : syn_pindep 𝔄 = true → proph_indep 𝔄`.
- **`blk_rfn x ζm q`** (printed, new): the entry's prophecy `PlaceGhost x ζi` if there is an
  entry; without one, `PlaceIn x` if `syn_pindep 𝔄`, else `PlaceGhost x (blk_lookup ζm q)` (the
  old value). So D3 (a)'s default applies exactly at the prophecy-independent types, and
  `lty_blk_plain_dep` holds by the refinement alone (no new fact in the interpretations; done,
  `lpath.v` checks).
- **Prophecy-dependent siblings get entries** (per-element entries of the blocking map, the
  D3 (b) form): the absorb / column freeze of a column whose new blocked leaves are not
  `syn_pindep` conses, for every sibling `j ≠ k`, an entry `(s ++ fcode j ++ q, ξ_j)` for a fresh
  `ξ_j`; their refinements are then the existing real-leaf form `PlaceGhost x_j ξ_j`, and the
  column unblock treats them as real leaves. The transformer is D3 (b)'s (M§3.1.1): `∀ ξs,
  length ξs = length xs → (∀ j, j ≠ k → (π (uniq_prvar … (ξs !!! j))).1 = …) → post (xs,
  col_entries ξs ++ ζm')`.
- **How the sibling's variable is resolved at once (analysis, to implement).** VerusBelt's types
  give no prophecy tokens of an owned value (no `ty_proph`); the tokens of the dependencies of a
  value are only available through its sharing (`ty_shr_guard_proph`: a `proph_grd` from
  `ty_shr κ x` with `κ` alive). So the absorb of a prophecy-dependent column resolves each `ξ_j`
  by sharing the sibling's leaf at the column's lifetime `κ` (alive at the absorb), as
  `proph_idx_bor_gen_resolve_share_rsv` (`place_res_rslv.v`) resolves a reserved borrow: create
  `ξ_j` (`proph_intro`), extend the reservation of the enclosing borrow (`cpd_rtok`, its `ζl` is
  existential in `cpd_own`) with `ξ_j` (`proph_reserve_extend`, with a fraction of its token),
  put the leaf in a borrow at `κ` (its inheritance becomes the phantom's inheritance
  `[†κ] ={lazyB}=∗ …` of `uniq_blocked_owned_b`), share it (`ty_share`, steps), and resolve `ξ_j`
  with the guarded tokens (`proph_eqz_use_guarded`/`proph_resolve` with the guard of
  `ty_shr_guard_proph`). The shares of all siblings are done in parallel, as `shrin_share` and the
  share-absorb of stage 5. The phantom's equalizer `place_rfn_brel (PlaceGhost x_j ξ_j) …` is then
  the observation (`proph_eqz_obs`). Cost: the absorb of a prophecy-dependent column takes the
  steps of a share (as `type_resolve_place_instr`, `S k` steps) and needs `κ` alive. If the
  share route turns out to need a printed change or to exclude programs, stop and report.
- In `Owned` mode (a `Box<[…]>`), no enclosing borrow: the reservation step is skipped
  (`lty_blk_plain` only matters below a unique borrow), but the fresh variables are still
  needed (the phantom refinement must be `PlaceGhost` for the type).

### Stage 8: state, third round (2026-12-29): the column flag dormant; the build restored

**Decision (internal):** the elements of a uniform slice (`SliceLty`, and the other elements of
`SliceAtLty`, in both modes: the six positions in `ltype_own_cogcp` / `ltype_obowncb`, ltype.v)
are at `col = false` for now. The flag `col`, the plain unique-borrow nodes (`uniq_col_node`,
`uniq_col_bnodeb`, `uniq_plain_child`) and every `col`-generalized lemma stay in place, but no
node sets `col = true` yet: setting it at those six positions (and at the other elements of the
`PSliceAt` step of `pctx_obgownb`, lpath.v) is the first step of the stage-8 column unfold of
`UniqLty`. Reason: with `col = true` elements, many element-level lemmas of the slice files
(stages 3–7: `obown_plug_cpos_*`, `elem_phantom_*`, the share-view, compound-unblock and
split/join element lemmas, the plug/unplug lemmas of `pctx_tree.v` through `pctx_obgownb`) are
stated and proved at `col = false` and need either a `col`-generalized proof (through a
`col`-generalized `pctx_obgownb`) or a conversion with a premise; no rule of the branch puts a
`UniqLty` into a column yet, so this work buys nothing before the column unfold exists. No printed
statement changes; no program is excluded.

**Orchestrator notes (2026-12-29), recorded:**
- (a'') plain nodes accepted (internal).
- On the branch's existing focus / slice→array / split rules: prefer giving them the extra
  `skips` for `UniqLty` columns directly (no new premise) if not much harder; otherwise the
  planned premise `lty_couniq lte = false` on those branch-new rules plus separate stage-8 rules.
  Not yet decided in code (no `UniqLty` column exists); for the stage-8 agent: the conversion
  lemmas are ready (`ltype_obowncb_col`: `col = false ⊢ col = true` for every place type,
  `col = true ⊢ col = false` at `lty_couniq lt = false`; `ltype_obowncb_col_eq`,
  `ltype_own_cogcp_col(_eq)`, `ltype_obowncb_colok_in`, lty_wf.v). A first attempt at `col = true`
  elements (with `lty_colok` temporarily excluding `UniqLty`) is kept outside the repository as a
  patch against `ee8719ed` (the "col-true wiring attempt"; see "Follow-up" under "Closing"): it
  shows the downstream sites (the 18 files of the second round, then the element lemmas above).
- The `@decl ltype_obownb` header (now naming the notation for `ltype_obowncb false`): fine as an
  internal-declaration change; the manifest must print something sensible and self-contained
  (`ltype_obowncb` with the flag `col`), and it is listed in the closing classification.

**Done in this round (clean `make -j16 vos && make -j16 vok`, see "State of the check"):**
- `ltype.v`: the elements at `col = false` (comments updated); generalized over `col`:
  `ltype_own_maybe_moved`, `ltype_obown_maybe_moved`, `ltype_bown_shrblk_sized(_nf)`,
  `ltype_own_shrblk_sized`, `ltype_bown_shrblk_facts`, `ltype_bown_own`, `ltype_own_iv_false`,
  `fields_ofty_bown(_const)`.
- `lty_wf.v` (new, internal): `lty_couniq` (a unique borrow node outside bodies and outside the
  elements of slices; meant as the premise of the stage-8 variants), `ltype_obowncb_col`,
  `ltype_obowncb_col_eq`, `ltype_own_cogcp_col`, `ltype_own_cogcp_col_eq`,
  `ltype_obowncb_colok_in`.
- `bown_obs.v`: `bown_obs_stmt`, `bown_dep_stmt`, `bown_pin_stmt`, `bown_pin_pok_stmt`,
  `bown_len_stmt` (and their `fields_*`, `_gen` lemmas) quantify over `col` (the plain node: the
  pointer cell); also `ltype_bown_obs`, `ltype_bown_dep`, `ltype_bown_pins`, `ltype_bown_len`,
  `ltype_obownb_maybe_moved`, `ltype_bown_uin_sized*`, `fields_bown_sized(_pok)`,
  `ltype_own_shrblk_mobs`, `fields_fat_mobs`, `ltype_own_fat_mobs`.
- `place_resolve.v`: `ltype_own_ogcp_omem`, `fields_owned_omem` over `col`; `pctx_tree.v`:
  `sibs_bown_len` over `col`; `place_share_comp.v`, `slice_absorb_dep_box.v`: the `col` argument
  of the `_gen` lemmas.

**State of the check:** `make -j16 vos && make -j16 vok` clean (no errors); `make interface` not
run (it needs the `.vo` files: closing). The manifest gets `@decl ltype_obowncb` (the header with
the flag `col`) next to `@decl ltype_obownb` (now the notation `ltype_obowncb false`); check the
printed result and the closure at closing.

**Where the attempt at `col = true` elements stopped (for the stage-8 agent; line numbers of the
attempt patch):** after `lty_wf.v`, `bown_obs.v`, `place_resolve.v`, `place_slice.v`,
`place_res_view.v`, `place_share_comp.v`, `slice_focus_place.v` and `pctx_tree.v` checked, the
first failing lines were slice_absorb_place.v:221, :661 (`obown_plug_cpos_phantom`),
slice_split_place.v:331, :353, :388, slice_unblock_place.v:156, :218, slice_absorb_dep.v:306,
slice_unblock_own.v:464, slice_absorb_dep_box.v:144, :602, slice_enum_share.v:123,
slice_enum_place.v:225, :552, :739, slice_share_place.v:149, slice_enum_unblock.v:364, :454,
slice_unblock_box.v:320, :401, :722: element lemmas stated at `ltype_obownb [] true …` (col
false) applied to column elements. The likely cheapest general fix is a `col` parameter of
`pctx_obgownb` (a notation at `false` for the existing statements) and `col`-generalized plug /
unplug lemmas (`ltype_obown_gplug_open`/`_close`, pctx_tree.v), so that the `pctx_cpos` element
lemmas hold at any `col`.

**Next (stage 8):** set `col = true` at the elements (above), then the column unfold of `UniqLty`
(plain nodes, reserving the outer borrow on every element's variable), the focus minting the
receipts of the focused copy's unique borrow nodes, the column unblock; examples m1, m2, k; then
stage 9.

### Stage 9: state, first round (2026-12-29): a union field written in the focus form

**Done (clean `make -j16 vos && make -j16 vok`; no printed statement changed):**
- `examples/slice_union_elem.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): `set_b_at`
  (design u3, d8 §6.2: `fn set_b_at(a: &mut [U], i: usize, y: [u8; 4]) { a[i].b = y; }` for
  `union U { a: u32, b: [u8; 4] }`): the focus on `i`, `type_write_union_field_instr` at the hole
  `PUniq α (PSliceAt (OfTy Ut) _ _ PHole)` (`PctxUExcl` of `PSliceAt`), the unfocus, `a` given up
  (`tctx_drop_vplace_uniq`); RustHorn's specification (the element `i` at `union_merge` of the
  bytes of `y` and `ponly 1 (Some y)`). No new rule.

**Next in stage 9 (not started):** the field-focused column unfold (d8 §6.1: obligation "`f` valid
in every element", the value `imap (λ _ x, union_keep_only f x) xs`) and the exact-mask column
unfold, then the absorb through a union field (the per-element exclusive exchange of the
element's counting storage), for u1 (`let p = &mut a[i].0.x; a[j].1 += 1; *p += 1;`). Unlike the
`UniqLty` column (stage 8), the union node (`union_cnode`) holds no receipt: its counting storage
`γ` is existential per node, so the element-wise unfold allocates one storage per element by a
ghost update (`big_sepL_fupd`), and the leaf's bytes are at `Owned 0` in the whole referent of a
`&mut [T]` (no later to strip). No obstacle of the stage-8 kind is expected; to be confirmed.

### Stage 8: state, second round (2026-12-29): option (a''), the column flag of the interpretation (on `slice-unfold-wip`, does not build)

**Decision (orchestrator, 2026-12-29, internal): option (a')** of the first round: inside a slice
column, a `UniqLty` node holds no receipts; the focus gives the focused copy its receipts with its
`Skip`s. No printed statement changes and no program is excluded.

**Finding when implementing (a'): receipt-free nodes alone are not provable at the lender's fold.**
The receipts `⧗(2 + m)` of a `UniqLty` node are not only given back by the fold
(`uniq_ofty_fold_bown`): the lender of an enclosing unique borrow folds its compound body back with
`ltype_owned_bytes_unblock_gen` (ltype.v, the case "A nested unique borrow"; required by `lty_uok`
for every place type below a unique borrow), and there the node's receipts pay for the later
credits that strip the node's laters and rebody the nested borrow (`ltype_uniq_unblock_fold`) and
for the raise of the persistent depth receipt (`cumulative_persistent_time_receipt`). For the
column `SliceLty (… UniqLty lt' κ' …)` in the whole referent of `a: &mut [(&mut u64, u64)]` this
fold is per element, so receipt-free nodes would have to be folded without credits.

**Refinement (a''), decided (internal; same printed effect as (a'): none so far):** in the uniform
element type of a slice (the flag `col` below) a `UniqLty lt' κ'` node in `Owned` form is the
normal node (`uniq_node`/`uniq_bnodeb`, with receipts, body at the pattern of the column) **or a
plain node** (`uniq_col_node`/`uniq_col_bnodeb`): the pointer, and as referent the *unchanged body
of the folded borrow* at its leaf pattern and at its current value (`uniq_plain_child`: the
interpretation of `OfTy (lty_fold lt')` in `Uniq κ' ξi` mode at `PatLeaf`, refinement
`inl (PlaceIn y)`), without receipts. The lender folds a plain node back without credits and without
a depth raise (its body is the folded borrow's; done, the plain case of
`ltype_owned_bytes_unblock_gen`). Consequences, for the rest of stage 8:
- **column unfold** `OfTy (&uniq{κ'} ty) → UniqLty (OfTy ty) κ'` element-wise: plain nodes, no
  receipts (as `uniq_ofty_unfold_bown` without the receipt; at `m > 0` the facts outside the laters
  need one credit batch for all elements, `big_sepL_laterN`); below a unique borrow the enclosing
  borrow is reserved on every element's variable (`ζl'` = the list of `uniq_prvar x_j ξ_j`, tokens
  by opening each element's body borrow, `proph_idx_bor_gen_tok_acc`, with the guard of `κ'` split
  into `length xs` parts);
- **absorb of a real lender** (`let x = &mut *a[i].0`, the focused copy's node is normal and its
  referent `UniqBlocked u64 κ`): the focused element enters the column as a normal node (it keeps
  its receipts); **the siblings stay plain**: a plain node depends on the referent type only through
  `lty_fold lt'`, and `lty_rfn (UniqBlocked u64 κ)` at a path without entry is `PlaceIn` (D3 (a)),
  so the column type changes from `UniqLty (OfTy u64) κ'` to `UniqLty (UniqBlocked u64 κ) κ'` with
  no change of the siblings' resources and **no opening of their borrows** (simpler than d8 §4.2
  step 2);
- **focus of a plain element** (`a[j].1 += 1` while `a[i].0`'s referent is blocked): the focused
  copy is at `col = false` and needs the normal node: its receipts (the `_blk` focus rules get
  `skips` for the receipts of the unique borrow nodes of `lte`: statements of new rules of this
  branch, class "more `Skip`s" of decision (a) of 2026-12-27) and, if the column's referent pattern
  is blocked, a rebody of that element's borrow at the blocked pattern (the new `Uniq`-mode phantom
  L2, `PlaceIn`, not reserved; one credit at the focus); the unfocus keeps the normal node;
- **column unblock** at `†κ`: normal elements whose bodies are pinned at the blocked pattern are
  rebodied at `PatLeaf` (in parallel, one credit: d8 §2.2 PU), plain elements unchanged;
- **limitations (recorded, not permanent):** plain nodes need a referent at a current value
  (`PlaceIn`) of a leaf type: columns of `&mut T` whose referent is prophecy-dependent (D3 (b)
  phantoms `PlaceGhost x ξ_j`) or compound (an unfolded struct behind each element's `&mut`) have
  normal nodes only, so their column unfold needs per-element receipts (not available); nested
  `UniqLty` inside the bodies of column nodes are at `col = false` (the body of a borrow is fixed
  at its creation).

**Implementation (on `slice-unfold-wip`; `ltype.v` done up to the check below, the other files not
started):**
- `ltype.v`: the interpretation has a new first flag `col`: `ltype_own_cogcp (col o c v iv)` and
  `ltype_obowncb (col: bool) (bk: bkend) (o c v iv)`; `ltype_own_ogcp := ltype_own_cogcp false` and
  `ltype_obownb := ltype_obowncb false` are notations (so every existing statement keeps its text
  and meaning at `col = false`). `col` is inherited by the children in `Owned` form, `true` for the
  elements of `SliceLty` and the column of `SliceAtLty` (both modes), `false` in the bodies of
  unique borrows and in the other nodes of `cpd_own`. The `UniqLty` case at `col = true` is
  `λ r …, nd r … ∨ uniq_col_node …` (`nd` the old node, by a `let`, so that `col = false` reduces
  to the old term). New: `uniq_plain_child`, `uniq_col_node`, `uniq_col_bnodeb`,
  `uniq_col_node_bown`. Generalized over `col`: `ltype_own_bown`, `ltype_bown_owned_depth_mono`,
  `ltype_bown_iv_false`, `ltype_bown_nonleaf`, `ltype_bown_snode_inl`, `ltype_bown_leafb`,
  `fields_bytes_unblock(_nil)`, `fat_bytes_unblock_fold_m`, the definitions
  `owned_bytes_unblock`, `slice_bytes_unblock`, `fat_bytes_unblock` (`∀ col`), and
  `ltype_owned_bytes_unblock_gen` with the plain case.
- All files: the names in `cbn [...]` lists renamed (`ltype_own_cogcp`, `ltype_obowncb`;
  notations are not accepted there), script `cbnfix.py`.
- Helper for the other files: `genlemma.py FILE LEMMA` (generalizes a lemma's
  statement and its `revert`/`intros` over `col`); then the `UniqLty` case: `destruct col;
  [apply bi.or_mono|]` and the plain node separately (see `ltype_bown_owned_depth_mono`).
- Printed: `@decl ltype_obownb` (manifest) now names a notation; the declaration to print is
  `ltype_obowncb` (header with the new flag): an internal declaration, to be settled at closing
  (the printed statements are unchanged).

**Next:** finish `ltype.v` (the allerr list below), then the downstream files in dependency order
(`make -j16 vos`, then `allerr.py` per file): every lemma by induction on `lty` over the
interpretation (bown_obs.v, bown_frepr.v, lty_forget.v, pctx_tree.v, pctx_acc.v, pctx_xacc.v,
place_res_view.v, place_resolve.v, place_share(_comp).v, place_slice.v, …) gets the
generalization; the slice files (stages 1–7) restate the element interpretations at `col = true`
(`ltype_obowncb true [] true false false false lt' 0 …`). Size: the mechanical part about 50 files;
then the stage-8 rules above.

**State of the check (`make -k -j16 vos` clean; `make -k -j16 vok` at commit `81e5c346`):** `ltype.v`
checks; the first failing proof of each failing file: bown_obs.v:1033, place_resolve.v:627,
pctx_tree.v:774, place_slice.v:204, slice_focus_place.v:81, slice_split_place.v:331,
slice_absorb_place.v:219, slice_unblock_own.v:464, slice_absorb_dep.v:308,
slice_unblock_place.v:156, slice_absorb_dep_box.v:147, slice_enum_share.v:127,
slice_enum_place.v:550, slice_share_place.v:155, slice_enum_unblock.v:364,
slice_unblock_box.v:320, place_res_view.v:3622, place_share_comp.v:3021 (later proofs of these
files, and the files below them, not yet checked).

**The two kinds of fixes.**
1. *Inductions over the interpretation* (bown_obs.v, pctx_tree.v, place_resolve.v,
   place_res_view.v, place_share_comp.v, …): generalize over `col` (`genlemma.py`), `UniqLty`
   case `destruct col; [apply bi.or_mono|]` with the plain node handled directly (it does not
   depend on `lt'`).
2. *Conversions between a column and a non-column position* (the uses of
   `ltype_obownb_colok_o`, which equates the element interpretations at `o = true` and `o`): into
   the column (unfocus, absorb, array → slice, join) is free (`col = false ⊢ col = true`: the
   normal node is the left disjunct); **out of the column** (the focus, slice → array, the parts of
   a split that are arrays) needs, for every plain node, its receipts and a referent pattern
   `PatLeaf`. Plan (internal; statements of new rules of this branch only): a boolean
   `lty_couniq lt` ("a unique borrow node outside bodies"); the lemma
   `lty_couniq lt = false → ltype_obowncb true … ⊣⊢ ltype_obowncb false …`; the existing focus,
   slice → array and split rules get the premise `lty_couniq lte = false` (they are new rules of
   this branch; every example so far satisfies it by computation: its columns hold folded
   `&mut` leaves, `OfTy (&uniq …)`); the stage-8 focus rules for columns with unique borrow nodes
   are new rules with `skips` for the nodes' receipts (and the phantom rebody when the referent
   pattern is blocked). This is a strengthening of new rules of this branch, not of an existing
   printed statement; if the orchestrator prefers no new premise, the alternative is to give these
   rules the extra `skips` at once (`skips 0` at the existing examples) and prove the plain → normal
   conversion there (it needs the referent pattern `PatLeaf`, i.e. the column's referent type
   unblocked, which holds for every column without a blocked referent).

### Stage 8: state, first round (2026-12-29): `&mut` inside elements in the focus form; the obstacle of the column unfold

**Done (clean `make -j16 vos && make -j16 vok`; no printed statement changed):**
- `examples/slice_uniq_elem.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): `incr_ref`
  (`fn incr_ref<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize) -> u64 { *a[i].0 =
  ( *a[i].0 ).wrapping_add(1); *a[i].0 }`): the focus on `i`, the unique borrow `a[i].0` unfolded in
  the focused element only (`type_unfold_vplace_uniq_instr` at the hole `PUniq α (PSliceAt _ _ _
  Kf0)`), read and written through `PUniq β`, folded back (`type_fold_vplace_uniq_instr`, any
  meta), the unfocus, `a` given up (`type_giveup_vplace_uniq_instr`); RustHorn's specification
  (the final value of `a` is its current value with the current value of `a[i].0` incremented, its
  final value unchanged). No new rule: accesses through the `&mut` of one element (design `m3`'s
  `*a[k].0 += 1`) are focus-form operations.
- `bump_other` (design `m3`: `fn bump_other<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize, k:
  usize) -> &'a mut u64 { let y = &mut a[i].1; *a[k].0 = ( *a[k].0 ).wrapping_add(1); y }`): the
  borrow of `a[i].1`, the absorb (`type_vplace_slice_absorb_instr` at `Kf1`), the `_blk` focus on
  `k` (`skips 2`), the unfold/write/fold of `a[k].0` in the focused element, the `_blk` unfocus,
  the give-up; RustHorn's specification (`incr_ref_at`; the proof follows `get_incr` of
  `examples/slice_absorb.v`, with the element `k` inserted, `imap_list_insert`).

**Finding: the column unfold of `UniqLty` (E3 (a), d8 §4.1) needs one receipt batch per element.**
The node of an unfolded unique borrow (`uniq_bnodeb`, ltype.v) holds `⧗(2 + m)` (and
`⌜ty_vvalid⌝`, `vptr_ok` outside the `▷^m` of the leaf's ghost ownership): `uniq_ofty_unfold_bown`
takes `⧗(2 + m)` from the place (in `vplace_conv_uniq_unfold_own` from the receipts of the hole),
and `uniq_ofty_fold_bown` gives it back. The folded leaf `OfTy (&uniq{κ'} ty)` holds only the
body's `⧗1` (`uniq_bodyγ`), which the body keeps. So the element-wise conversion `SliceLty (…
OfTy (&uniq{κ'} ty) …) → SliceLty (… UniqLty (OfTy ty) κ' …)` (the prerequisite of the uniform
`UniqLty` column, the absorb with phantoms inside the siblings' borrows, m1, m2, k) needs
`length xs` receipts `⧗(2 + m)`, which no rule has (receipts are one batch per column, D6 (a);
the length is not static). The same holds below boxes for `m ≥ 2` for the pure facts (as the box
column unfold, stage 6). Options (a design decision; not taken):
- (a') **receipt-free unique-borrow nodes in columns** (internal): interpret `UniqLty` inside the
  uniform element type of a slice node without the node's `⧗(2 + m)` (a flag of the
  interpretation, as the elements' `o = true`), and let the focus mint the receipt of the focused
  copy with its `Skip`s (it already mints the copy's column receipts, decision (a) of
  2026-12-27); the unfocus drops it. Accesses below `PUniq` of a sibling only happen in the
  focused element. Large internal change: every lemma on `UniqLty` nodes that uses the node's
  receipt (the reborrow at the referent, `pctx_vacc_cred`, the unfold/fold) needs the case.
- (b) E3 (b) (focus only): m1 (`let x = &mut *a[i].0; a[j].1 += 1; *x += 1;`) is not typable as
  Rust types it (a case on `j = i`).
- (c) E3 (c) (a coarse column `UniqBlocked (&mut u64) κ`): a derived prophecy and a new unblock;
  not recommended by the design.
Recommendation: (a'). Until then the reborrow of a referent of an element's `&mut` (`&mut *a[i].0`
with `a[j]` used while it lives) is not typable; the focus-form programs above are.

### Stage 7: state, fifth round (2026-12-29): the unblock of a shared payload column at a local lifetime

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed other than
the pure weakening below):**
- **`lty_cunblk` at `SumAnyLty` (pure weakening, checked).** `lty_cunblk` (and `ltys_cunblk`,
  `slty_cunblk`) occur in printed statements only as premises: of `unblock_tctx_vplace_comp`
  (`lty_cunblk α 𝔅 lt lt'`) and of `unblock_tctx_vplace_slice_comp` (`slty_cunblk`, whose
  `scunblk_slice` takes `lty_cunblk` of the element); no printed statement concludes it. The new
  constructor `cunblk_sumany EL lts lts' : HForall (λ _ lt, ∀ e mm, lty_num_receipts lt (S e) mm =
  lty_num_receipts lt 1 0) lts → ltys_cunblk α 𝔄l lts lts' → lty_cunblk α _ (SumAnyLty EL lts)
  (SumAnyLty EL lts')` therefore only makes these premises hold in more situations.
  **Why the receipt premise (decided, internal to the new case):** `lty_num_receipts (SumAnyLty _
  lts)` is the maximum over the components, and the deep unblock needs the receipts given back to
  be the same at every depth (`cunblk_nrc_S_gen`: `nrc lt' (S e) mm + nrc lt 1 k = nrc lt (S e) mm
  + nrc lt' 1 k`); for sums this composes, for maxima it does not (a variant with a
  unique-blocked leaf, `S e` receipts, next to a shared one). With components whose receipts do
  not depend on the depth (no unique-blocked leaves; `intros; done` at concrete types) both sides
  are maxima of the same lists. A shared payload next to a unique-blocked component of another
  variant is not unblocked by this constructor (no Rust program needs both in one column: E6 (a)
  and the per-variant column paths; recorded, not a permanent exclusion: an unblock of the shared
  component through `unblock_tctx_vplace_slice_col_sumany`-like per-variant reasoning would cover it).
- `place_share_comp.v`: the constructor; the internal lemmas `ltys_cunblk_hlookup`,
  `hcmap_eq_hlookup`, `cunblk_no_open_gen` / `lty_cunblk_no_open` (the result of a compound
  unblock has no opened nodes: the components of `SumAnyLty` need `lty_no_open`); the `SumAnyLty`
  cases of every `lty_cunblk_comb` induction (`cunblk_bown_gen` through `ltype_obown_sumany_pinj`
  at the variant of the refinement; `cunblk_rfn_gen`, `cunblk_nrc_gen`, `cunblk_wfg_gen`,
  `cunblk_nrc_S_gen` with their `ltys` statements strengthened by the pointwise (or `hmap`/`hcmap`)
  form the case needs; `cunblk_ncol_gen`, `cunblk_ncol_S_gen`, `cunblk_blk_gen`, `cunblk_excl_gen`,
  `cunblk_fold_gen` from their `ltys` statements as they were). Manifest text of `lty_cunblk`.
- `examples/slice_enum_share.v`: `get_set_some` (`fn get_set_some(v: &mut [(Option<u64>, u64)], i:
  usize, j: usize) -> u64 { match v[i].0 { Some(ref x) => { let y = *x; v[j].1 = y; y } None => 0
  } }`): the payload shared at a local lifetime `β`, the share-absorb at the component, `*x` read,
  at the end of `β` `unblock_tctx_vplace_slice_comp` with `scunblk_slice (cunblk_struct
  (cunblks_cons (cunblk_sumany …) …))`, then the plain focus at `j` and the write; RustHorn's
  specification (`set_snd_at`); `!assumptions` line.

### Stage 7: state, fourth round (2026-12-29): shared payloads (a `ShrBlocked` component)

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_enum_share.v` (new, after `slice_enum_unblock.v`): the share-absorb at a component of an
  enum at any variant. One element: at variant `j` through `obown_sumany_at` (the composite context
  `Ke`, `PSum j`, `Kc`) and `obown_plug_cposs_split_same` with `ofty_share_split` at the leaf, back
  by `obown_sumany_at` at `lts'`; at another variant `obown_sumany_set_other`. The node
  `slice_share_absorb_split_sumany` (the bytes and the ghost ownership of the leaves of the other
  elements at variant `j`, each with the fact `pctx_mode Kc (pctx_mode Ke 0) ≤ d`); the parallel
  share `share_sel_share` (over `omap id (imap fsel ys)`, the selected elements; no share and no
  credits if none is at variant `j`); the conversions `vplace_conv_slice_share_absorb_sumany_uniq`
  / `_own` (as those of `slice_share_place.v`); the rules (new items)
  `ghost_vplace_slice_share_absorb_sumany` / `type_vplace_slice_share_absorb_sumany_instr`:
  `SliceAtLty (pctx_plug Ke (SumAnyLty EL lts)) px (pctx_plug Ke (SumAnyLty EL lts'))` to `SliceLty
  (pctx_plug Ke (SumAnyLty EL lts'))` with `lts +!! j = pctx_plug Kc (OfTy ty)`, `lts' = hlist_set
  lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ))`, `pctx_cpos Ke`, `pctx_cpos Kc`, `Copy ty`, the
  premises of `type_vplace_slice_share_absorb_instr`; `Seq Skip Skip`, value, refinement and
  blocking map unchanged. Shared payloads may be in several variants (`lty_colok` counts only
  unique-blocked leaves: `lty_colok_sumany_share`, `lty_colok_sumany_set_r`).
- `examples/slice_enum_share.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): `read_some`
  (`fn read_some(v: &mut [(Option<u64>, u64)], i: usize, j: usize) -> u64 { match v[i].0 {
  Some(ref x) => { v[j].1 = v[j].1.wrapping_add(1); *x } None => v[j].1 } }`): the payload shared at
  the lifetime of `v`, the focused element absorbed (`type_vplace_slice_share_absorb_sumany_instr`),
  `v[j].1` written in the `_blk` focus (`skips 1`), `*x` read, `v` given up
  (`tctx_drop_vplace_uniq`); RustHorn's specification.
- Leftover done: the duplicate `hmap_hlist_set` of `slice_enum_place.v` deleted (the one of
  `lpath.v` is used).

**Shared payloads at a local lifetime:** the `SumAnyLty` case of `lty_cunblk` is done in the
fifth round.

**Next:** stage 8 (`&mut` inside elements, E3 (a), d8 §4: the column unfold/fold of `UniqLty`, the
new `Uniq`-mode phantom with an unreserved sibling prophecy, the absorb opening every sibling's
borrow at `κ'`, the column unblock restoring `PatLeaf`; examples m1, m2, m3, k), then stage 9
(unions, E8 (a)), then the leftovers (the optional
tail/`AsSliceLty` forms of the `pctx_cpos` unblock; the `Owned`-mode form of
`unblock_tctx_vplace_slice_col_sumany` if a `Box<[(Option<…>, …)]>` program needs it). Not started.

### Stage 7: state, third round (2026-12-29): the column unblock through `SumAnyLty`

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_box.v`: the internal column positions through sums at one variant,
  `pctx_cposs` (as `pctx_cpos`, and `PSum` steps), `pctx_cpos_cposs`; the facts `pctx_cposs_noref`,
  `_uexcl`, `_swf_c`, `_frame_bk`, `_frame_xh` (the `pctx_cpos` versions are now their
  corollaries), `elem_col_unblock_cposs_gen` (the element lemma of the unblock at a `pctx_cposs`
  position; `elem_col_unblock_cpos_gen` its corollary, same statement) and `obown_plug_cposs_gho`
  (`obown_plug_cpos_gho` its corollary).
- `slice_enum_unblock.v` (new, after `slice_enum_place.v`):
  - `sumany_col_wset EL Ke tyl j Kc y z` (new printed definition): the value of an element after
    the unblock, at variant `j` and `z = Some z'` the `pctx_wset` through the payload
    (`pctx_app Ke (PSum EL tyl j a Kc)`, `a` the payload of `y`), otherwise `y`;
  - one element: `obown_sumany_at` (an element at variant `j` as the plug of the component's
    hole at `Ke`, `PSum j`, `Kc`, by `sumany_sum_obown` through `obown_plug_cpos_wand`),
    `sumany_col_wset_some`, `elem_col_unblock_sumany` (at variant `j`
    `elem_col_unblock_cposs_gen` at the composite context, back by `obown_sumany_at`; at another
    variant unchanged; the equalizer of an element is between options, `None` at another
    variant);
  - the list and the node (`elems_col_unblock_sumany`, `slice_col_unblock_bown_sumany`), the ghost
    ownership of the unblocked leaves of the elements at variant `j`
    (`elems_sumany_gho`, `slice_sumany_gho_split`: a list `omap id zs`), the receipts
    (`lty_ncol_unblock_sumany`), the well-formedness (`lty_wfg_sumany_unblock`,
    `lty_colok_sumany_unblock` through `lty_colok_sumany_set`), the reservations
    (`prfn_rsv_unblock_sumany`), the patterns;
  - the rule (new item) `unblock_tctx_vplace_slice_col_sumany`: at the whole referent of a unique
    borrow, `SliceLty (pctx_plug Ke (SumAnyLty EL lts'))` to `SliceLty (pctx_plug Ke (SumAnyLty EL
    lts))` with `lts +!! j = pctx_plug Kc (OfTy ty)`, `lts' = hlist_set lts j (pctx_plug Kc
    (UniqBlocked ty κ))`, `pctx_cpos Ke`, `pctx_cpos Kc`; relation `∃ zs: list (option (~~𝔇 *
    list fbyte)), length zs = length (pctx_get K x.1) ∧ x'.1 = pctx_set K x.1 (zip_with
    (sumany_col_wset EL Ke (sumany_tyl lts) j Kc) (pctx_get K x.1) zs) ∧ ∀ i y a, … psum_proj j
    (pctx_get Ke y) = Some a → ∃ z, zs !! i = Some (Some z) ∧ vπ z.1 π = place_rfn_den (blk_rfn
    (pctx_get Kc a) x.2 (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K)))) π`. The
    share of the unblocked leaves (for the observation) is over `omap id zs`; the prophecy
    equalizers are between `option` values (`proph_eqzs_use_guarded_i`).
- Manifest: `@check unblock_tctx_vplace_slice_col_sumany`, `@print sumany_col_wset`.
- `examples/slice_enum_unblock.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): `bump_some`
  (`fn bump_some(v: &mut [(Option<u64>, u64)], i: usize, j: usize) -> u64 { match v[i].0 {
  Some(ref mut x) => { v[j].1 = v[j].1.wrapping_add(1); *x = 5; } None => {} } v[j].1 }`): the
  payload borrowed at a local lifetime `β`, absorbed at the component of `Some`, `v[j].1` written
  in the `_blk` focus, `*x = 5`, `x` resolved, at the end of `β` the payloads of `Some` unblocked
  (`unblock_tctx_vplace_slice_col_sumany`), then `v[j].1` read in the plain focus and `v` given up;
  each path of the `match` reads and returns (no join). `j` is copied (`copy_val_tctx_incl`) since
  the focus consumes the index. RustHorn's specification (`incr_at`, the payload of `v[i].0` at `5`);
  helper `zip_wset_some` (the values `sumany_col_wset` at this element type). The `Qed` takes about
  75 s. Note: reads and writes at a place whose element type has a blocked component at a local
  lifetime need `simpl` before `solve_typing` (the explicit `type_let`/`type_seq` forms are used).
- Moved (internal): `pctx_cposs` and `pctx_cpos_cposs` to `slice_absorb_place.v`;
  `obown_plug_cpos_split_same` (`slice_share_place.v`) is now the corollary of
  `obown_plug_cposs_split_same` (with the `PSum` case); `obown_sumany_set_other` and
  `lty_has_ublk_plug_eq` (`slice_enum_unblock.v`), used by the unblock and the share at a
  component.

**Decided (internal):** the composite context `Ke`, `PSum j`, `Kc` is used inside the proofs only
(`pctx_cposs` admits `PSum`; `pctx_cpos`, printed, does not); the printed relation names it only
through `sumany_col_wset`, with the payload `a` as the default value of the `PSum` step and
`sumany_tyl lts` as its types (neither matters at variant `j`).

### Stage 7: state, second round (2026-12-29): `get_some`, `lty_blk_plain` at `SumAnyLty`, the column freeze at a component

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed other than
the pure weakening below):**
- `examples/slice_enum.v`, `get_some` finished (no `Admitted`): the specification implication
  is a case on the variant of `v[i].0`; at `None` the final values come from the blocking map
  filtered at the column `.1` (as `get_incr`), at `Some` from the map filtered at the paths
  `[false; false] ++ fcode k` of the payload (the absorb at the component). `setup.txt`:
  `!require-only` and `!assumptions` lines.
- **`lty_blk_plain` at `SumAnyLty` (pure weakening, orchestrator check 2026-12-29).**
  `lty_blk_plain` occurs in printed statements only as a premise of `tctx_drop_vplace_uniq`
  (and internally in `lty_blk_plain_dep`, whose `SumAnyLty` case is now proved: the refinement
  is `prfn_sum j` of the component's, so its denotation depends on what the component's does).
  The new case `SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_blk_plain lt) lts)` was
  `False` before, so it only makes the premise hold in more situations: a pure weakening of
  `tctx_drop_vplace_uniq`. `SumAnyLty` is compound (`lty_is_cpd`), so the drop takes the
  compound branch of its proof. Example: `pick_some` gives up `v` with `tctx_drop_vplace_uniq`
  at an element type with an enum at any variant.
- **The column freeze at a component** (`slice_enum_place.v`, new items):
  `ghost_vplace_slice_freeze_sumany` / `type_vplace_slice_freeze_sumany_instr`: `SliceLty
  (pctx_plug Ke (SumAnyLty EL lts)) → SliceLty (pctx_plug Ke (SumAnyLty EL lts'))` with
  `lts +!! j = pctx_plug Kc (OfTy ty)`, `lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))`,
  the premises of `type_vplace_slice_absorb_sumany_instr` without the focus, and those of
  `type_vplace_slice_freeze_instr` (`lctx_lft_incl E L κ (pctx_blft K)`, `skips (S (pctx_vne
  K)) (Seq Skip Skip)`); the transformer filters the blocking map at
  `blk_col_filter (pctx_path Kc (false :: pctx_path Ke [])) (pctx_vpath K) None`. Internal
  helpers: `pat_blk_lfts_plug_cpos`, `pat_blk_lfts_sumany_col`, `pat_okeys_sumany_col`,
  `lty_wfg_sumany_col`, `lty_wfg_slice_freeze_sumany`, `lty_rfn_freeze_sumany(_filter)`,
  `lty_vrfn_freeze_sumany_filter`, `slice_freeze_sumany_bconv` (per element
  `obown_plug_cpos_wand` around `sumany_col_phantom`).
- `examples/slice_enum.v`, `pick_some` (j3 with one signature): `let r = match v[i].0 {
  Some(ref mut x) => x, None => &mut v[j].1 }; r`: at `Some` the payload absorbed at the
  component and the column `.1` frozen (`type_vplace_slice_freeze_instr`); at `None` the field
  `.1` absorbed and the payloads of `Some` frozen (`type_vplace_slice_freeze_sumany_instr`); both
  paths reach `StructLty PL +[SumAnyLty OL (lts1 α); UniqBlocked u64t α]`, the continuation gives
  `v` up (`tctx_drop_vplace_uniq`, the new `lty_blk_plain` case).

**Next in stage 7:** the column unblock through `SumAnyLty` (per element at the live variant,
as `unblock_tctx_oplace_sumany`; needed for a borrow of a payload at a local lifetime; analysis:
the element-level step is `elem_col_unblock_cpos_gen` at `Kc` inside the payload of the elements
at variant `j`, with the enum node rebuilt around the new payload tree, `ltype_obown_sumany_pinj`,
and the `Ke` part as in `elems_col_unblock_cpos` (`ltype_obown_gplug_open`/`_close`,
`pctx_obgown_change` with the hole tree `bt_mid b1 tπ' b2`); the value of such an element becomes
`pctx_set Ke y (pinj j (pctx_wset Kc a z.1 z.2))`; a possibly shorter route: per element at
variant `j`, `sumany_sum_obown` (ltype.v) turns the enum node into `SumLty EL tyl j (lts' +!! j)`
at the pattern `PatSum (pat_nth _ j)`, so the element is the plug of `UniqBlocked ty κ` into the
composite context `Ke`, `PSum`, `Kc`, and `elem_col_unblock_cpos_gen` applies if its uses of
`pctx_cpos` (`pctx_cpos_noref`, `_swf_c`, `_frame_bk`, `_frame_xh`, `_uexcl`, `_in`, the mode
and depth lemmas) are re-proved for an internal predicate that also admits one `PSum` step;
`pctx_cpos` itself must not admit `PSum`: the siblings of a column at a `PSum` step can be at
other variants; estimate 500–800 lines with the rule, whose proof follows
`unblock_tctx_vplace_slice_col_cpos`); the share forms (a `ShrBlocked` component,
E6 (a) does not restrict it). Then stages 8 (`&mut`, E3 (a)) and 9 (unions, E8 (a)), not
started.

### Stage 7: state, first round (2026-12-29): the enum column lift and the absorb at a `SumAnyLty` component

**Correction of the stage-6 finding.** The enum column lift does not change the element trees: the
tree of the leaf of an enum is the leaf of its bytes, and the tree of the sum node at the variant
of the value with the leaf of the payload, `bt_mid (inr <$> b1) (bt_leaf fp) (inr <$> b2)`, is the
same record (`bt_mid_leaf`). So no tree-changing variant of the element conversions is needed for
the lift; `ofty_sum_bown` only states an existential tree. (A tree-changing conversion lifted
through `elems_tree` remains a possible tool for later columns, e.g. unions.)

**Done (clean `make -j16 vos && make -j16 vok`, on `slice-unfold`; no existing printed statement
changed):**
- `slice_enum_place.v` (new, after `slice_absorb_dep_box.v`):
  - one element: `ofty_sumany_obown` / `sumany_ofty_obown` (the leaf of an enum ⇄ the enum at
    any variant with leaf components, at the same tree), `rfn_conv_ofty_sumany`,
    `rfn_conv_sumany_ofty`, `pat_blk_sumany_ofty`, `lty_colok_sumany_ofty`, `lty_ncol_sumany_ofty`;
  - **internal:** `elem_conv_noview lte lte'` (as `elem_conv`, the well-formedness of the new
    element only at the positions of elements outside views, `elem_wpos`, and without `lty_vin`:
    `lty_vin (SumAnyLty _ _)` is `False`, an enum at any variant is not well formed in a view), its
    plug through struct fields (`elem_conv_noview_plug`), its slice lemmas and the generic rules
    `tctx_oplace_slice_elem_noview`, `ghost_vplace_slice_elem_noview`,
    `type_vplace_slice_elem_noview_instr` (with `PctxNoShr K`, as `type_sum_sumany_vplace_instr`:
    no view case);
  - rules (new items): `tctx_oplace_slice_ofty_sumany_at` / `type_vplace_slice_ofty_sumany_at_instr`
    (`SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl))) → SliceLty (pctx_plug Ke (SumAnyLty EL (hmap
    OfTy tyl)))`, `pctx_fields Ke`, `TCForall Sized 𝔇l` (Sized auto-approval: enum payloads are
    sized), value unchanged, `PctxNoShr K`), and the fold back `tctx_oplace_slice_sumany_fold_at` /
    `type_vplace_slice_sumany_fold_at_instr` (an `elem_conv`, any hole with `PctxNoRes K`);
  - the absorb at a component (new item): `ghost_vplace_slice_absorb_sumany` /
    `type_vplace_slice_absorb_sumany_instr`: `SliceAtLty (pctx_plug Ke (SumAnyLty EL lts)) px
    (pctx_plug Ke (SumAnyLty EL lts')) → SliceLty (pctx_plug Ke (SumAnyLty EL lts'))` with
    `lts +!! j = pctx_plug Kc (OfTy ty)`, `lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))`,
    `pctx_cpos Ke`, `pctx_cpos Kc`, `syn_pindep`, the other components without blocked leaves
    (`pat_blk_lfts … = []`, so their refinements do not depend on the blocking map,
    `lty_rfn_map_irrel`), `lty_colok false lt'` (E6 (a): at most one variant with blocked leaves),
    the K conditions of `type_vplace_slice_absorb_instr`; the transformer filters the blocking map
    at `blk_col_filter (pctx_path Kc (false :: pctx_path Ke [])) (pctx_vpath K) (Some k)`. The
    siblings at variant `j` get the phantom leaf (`sumany_col_phantom`, through
    `obown_plug_cpos_phantom` in the payload and `obown_plug_cpos_wand` around the enum), the others
    are unchanged; receipts: `lty_num_receipts_absorb_sumany` (E7: `lty_ncol` sums the components).
  - **Decided (internal): naming of column positions inside a `SumAnyLty` component.** A column
    inside an enum at any variant is named by the triple (`Ke` to the enum, the variant `j`, `Kc`
    inside its payload): there is no `pctx` step into a `SumAnyLty` component, and the payloads of
    all variants are at `false :: q` (E§2.3), so the path of the column relative to an element is
    `pctx_path Kc (false :: pctx_path Ke [])` (`sumany_col_path`). Helpers: `hlookup_hlist_set_ne`,
    `hmap_hlist_set`, `hsum_hlist_set`, `lty_colok_plug_cpos_hole`.
- Manifest: `@check` entries for the three rules.

**`examples/slice_enum.v`, `get_some`** (a draft in this round, finished in the second round)
(`fn get_some<'a>(v: &'a mut [(Option<u64>, u64)], i: usize, j: usize) -> &'a mut u64 { match v[i].0
{ Some(ref mut x) => { v[j].1 = v[j].1.wrapping_add(1); x } None => &mut v[j].1 } }`: the e1/h
shape at `Some`, the j3 shape at `None`). The whole typing derivation checks: the struct unfold, the
column lift, the focus, `type_case_vplace_sumany_deep` at `PUniq α (PSliceAt P1 _ _ Kf0)` (generic,
`sumany_discr_tagged`), at `None` `type_sum_sumany_vplace_instr` back, the unfocus, the focus on
`j`, the borrow of `.1` and `type_vplace_slice_absorb_instr` (the element type in the syntactic form
`pctx_plug Kf0 (SumAnyLty …)` unifies with `pctx_plug Kf1 (OfTy u64t)`); at `Some` the borrow of the
payload through `PSum`, `type_sum_sumany_vplace_instr`, `type_vplace_slice_absorb_sumany_instr`, the
`_blk` focus on `j` (`skips 2`), the read and write of `.1`, the `_blk` unfocus. Each path gives `v`
up before its jump, so no join (and no freeze) is needed. **Open:** the implication of the
specification (RustHorn's `get_some_spec`: the case on the variant of `v[i].0`, then the final
values from the filtered blocking map as in `get_incr`, at the paths `[false; false] ++ fcode k`
of the payload); then the `_CoqProject`/`!require-only`/`!assumptions` lines.

**Finding: `lty_blk_plain` has no `SumAnyLty` case** (it is `False` there, a gap of `origin/main`,
not of this branch), so `tctx_drop_vplace_uniq` does not give up a place with an enum at any
variant; `type_giveup_vplace_uniq_instr` (`Skip;; #☠`, `lty_sbl` alive) does, and the example uses
it. The case was added in the second round (a pure weakening).

**Next in stage 7:** finish the specification proof of `get_some`; the column unblock through
`SumAnyLty` (per element at the live variant, as `unblock_tctx_oplace_sumany`; needed for a
borrow of a payload at a local lifetime); the column freeze at a `SumAnyLty` component (for
one-signature joins of j3 when `v` stays live after the join); the share forms (a `ShrBlocked`
component, E6 (a) does not restrict it); e3 as a comment (the second absorb refused by
`lty_colok`). Then stages 8 (`&mut`, E3 (a)) and 9 (unions, E8 (a)), not started.

### Stage 6: state, fifth round (2026-12-29): the `Owned`-mode D3 (b) absorb and the freeze below boxes

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_absorb_dep_box.v`: the `Owned`-mode D3 (b) absorb at column positions:
  `pctx_cpos_region_fields` (a column position in the region of the element is a field
  position), `pctx_cpos_bmask_irrel` (below a box the mask of an element does not depend on the
  refinement of the hole, from `pctx_cpos_bmask_bset`), `elem_absorb_dep_cpos_own` (one element,
  the variable given before, the change of its tree as `brel`: in the region the
  `elem_absorb_dep_own` change, below a box the tree unchanged, `brel_self` from the pins),
  `slice_absorb_dep_split_cpos_own` (the node at the mode and depth of the leaves, with
  `⌜pctx_mode Ke 0 ≤ d⌝` from the focused element), the conversion
  `vplace_conv_slice_absorb_dep_own` (the receipt `⧗(D + 2)` split into a batch for the share, a
  batch for the `pctx_mode Ke m` laters of the ghost ownership and `⧗D` for the receipt of the
  new depth: `pctx_mode Ke m + S (pctx_depth Ke dh) = m + S dh ≤ 2D`), and the rules
  `ghost_vplace_slice_absorb_dep_own` / `type_vplace_slice_absorb_dep_own_instr` with `pctx_cpos Ke`
  instead of `pctx_fields Ke` (a weakening of a new rule of this branch; moved here from
  `slice_absorb_dep_own.v`, whose old node lemma, conversion and rules are deleted; that file keeps
  the tree facts). The example file `examples/slice_absorb_dep_own.v` imports
  `slice_absorb_dep_box`; its proofs are unchanged.
- `slice_absorb_place.v`: the column freeze at `pctx_cpos Ke` (`slice_freeze_bconv`,
  `lty_wfg_slice_freeze`, `ghost_vplace_slice_freeze`, `type_vplace_slice_freeze_instr`; the
  receipts by `lty_ncol_plug_cpos_eq` and `pctx_cpos_ne`): a weakening of a new rule of this
  branch; the phantom introduction already went through boxes (`obown_plug_cpos_phantom`), and
  the tree does not change.
- `examples/slice_box.v`: `get_inner2` (`fn get_inner2<'a>(b: &'a mut Box<[(Box<Box<u64>>, u64)]>,
  i: usize) -> &'a mut Box<u64> { &mut *b[i].0 }`: the `Owned`-mode D3 (b) absorb at `Kb0`, below
  the box of the column); `pick_box` (`fn pick_box<'a>(v: &'a mut [(Box<u64>, u64)], c: bool, i:
  usize, j: usize) -> &'a mut u64 { let r = if c { &mut *v[i].0 } else { &mut v[j].1 }; r }`: on
  the second path the column `*.0` frozen below the boxes, so both paths join at one signature);
  RustHorn's specifications on `qvals`/`vals`. `!assumptions` lines; the manifest texts of the two
  rules say `pctx_cpos`.

- `examples/slice_box_drop.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): b3,
  `replace_box` (`fn replace_box<'a>(v: &'a mut [(Box<u64>, u64)], i: usize) -> &'a mut [(Box<u64>,
  u64)] { v[i].0 = Box::new(3); v }`): no new rule; `Box::new(3)` by `type_new_bytes` and a strong
  write, the element `i` focused, its field `.0` opened below the borrow (`type_open_vplace_instr`
  at the hole `PUniq α (PSliceAt … (PField … PHole …))`, at the lifetime `ϝ` of the function, which
  is local in `L` and included in `α`), the old box moved out (`type_move_place_instr` below the
  opened node) and freed (`type_drop_oplace_instr`), the new box written into the moved-out leaf,
  the field closed (`type_close_vplace_instr`), the element unfocused, the elements folded, `v`
  returned; RustHorn's specification on `vals` (the pointee of the box of the element `i` at `3`).
  The MIR order (allocate, drop in place, write) is kept.

**Still open in stage 6:** only the tail/`AsSliceLty` forms of the `pctx_cpos` unblock, if a
program needs them.

**Next: stage 7 (enums in elements, d8 §5), starting plan (not begun).** Running example: `v: &mut
[(Option<u64>, u64)]`, `match v[i].0 { Some(ref mut x) => { let y = &mut v[j].1; *x += *y; } None
=> … }` (e1, h). Steps and what is missing:
1. the column lift `OfTy (Option u64) ⇒ SumAnyLty EL +[OfTy (); OfTy u64]` element-wise (value
   unchanged; the column form of `tctx_oplace_ofty_sumany`, `place_sum_any.v`, and of its `Uniq`
   version in `place_sum_any_deep.v`). Finding: `elem_conv`/`elem_convU` keep the tree of each
   element, but the lift changes it (`ofty_sum_bown` gives a new tree with `hole_keep`: the same
   bytes, masks and marks), so a variant of the element conversions with a tree change under
   `hole_keep`, lifted through `elems_tree` (as `brel_concat` in `slice_absorb_dep_own.v`), is
   needed first; then the generic rules and the lift (and back when every component is `OfTy`);
2. the focus, the case on the focused enum at `K ∘ PSliceAt ∘ GPField 0` (`type_case_vplace_sumany_deep`),
   the borrow through `PSum`, and `type_sum_sumany_vplace_instr` on the focused element: expected
   generic (to check, as the box steps of stage 6 were);
3. new: the absorb of a `SumAnyLty` component. There is no `pctx` step into a `SumAnyLty`
   component, so the focused element `SumAnyLty EL +[OfTy (); UniqBlocked u64 κ]` is not
   `pctx_plug Ke (UniqBlocked …)` with `pctx_cpos Ke`. Form: the absorb with a pair of leaf place
   types (`A`, `B`) and a phantom conversion of the siblings (here component-wise: at the variant
   of the borrowed component a phantom payload, at other variants unchanged), E6 (a) (at most one
   component with `UniqBlocked` leaves, `lty_colok` of `SumAnyLty`); the D4 filter at the paths of
   the component in every element; the position naming inside `SumAnyLty` is an internal choice;
4. the column unblock through `SumAnyLty` (per element at the live variant, as
   `unblock_tctx_oplace_sumany`), the share forms, the freeze for joins (j3).

- `examples/slice_box_slice.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): §3.4 without
  a borrow, `incr2` (`fn incr2<'a>(a: &'a mut [Box<[u64]>], i: usize, k: usize) -> &'a mut
  [Box<[u64]>] { a[i][k] = a[i][k].wrapping_add(1); a }`): no new rule; the element `i` focused, its
  box unfolded (`type_unfold_vplace_own_any_instr` at `PSliceAt _ _ _ PHole`), the pointee made a
  slice place (`type_vplace_ofty_to_slice_instr` below the box), the element `k` focused (its length
  is the metadata of the box), read and written, everything folded back; RustHorn's specification on
  `svals` (the pointees of the boxes). `get2` (`fn get2<'a>(a: &'a mut [Box<[u64]>], i: usize, k:
  usize) -> &'a mut u64 { &mut a[i][k] }`): no new rule either; the same steps up to the inner
  focus, the borrow, the inner absorb in `Owned` mode (`type_vplace_slice_absorb_instr` at the
  pointee of the box of the focused element, `pctx_ltail`), the place given up in the focus form
  (`lty_blk_plain` of `OfTy (Box<[u64]>)` siblings: `proph_indep` by computation).

**Decided (internal): §3.4 is done with these two examples; the outer absorb (B) below is not
implemented.** Rust's borrow checker does not tell indices apart, so every access to `a[j]`
(read, write, borrow) while `a[i][k]` is borrowed is rejected (E0499/E0502): the outer focus never
needs to be absorbed while an inner element is borrowed. A borrow at a local lifetime is expected to end
with the inner column unblock in the focused element (`unblock_tctx_vplace_slice_col_own` at the
pointee of its box, `pctx_box_tail`), then the inner unfocus and the outer unfocus (not tried in an
example yet).

**§3.4 findings (kept for reference; the borrow inside the inner slice with the outer focus
absorbed).** Target program: `fn get2<'a>(a: &'a mut
[Box<[u64]>], i: usize, k: usize) -> &'a mut u64 { &mut a[i][k] }`. What exists: the column box
unfold `type_vplace_slice_unfold_own_at_instr` already accepts fat pointees (`syn_kind ≠ MKThin`);
`lty_colok` allows `OwnPtrLty n (SliceLty lt)` in elements; the inner focus, borrow and the inner
absorb in `Owned` mode (`pctx_ltail` passes `PSliceAt` and `POwn`) are generic. What is missing:
- (A) the column form of `type_vplace_ofty_to_slice_instr` below the boxes of the elements: an
  `elem_conv (OwnPtrLty n (OfTy (slice_ty ty))) (OwnPtrLty n (SliceLty (OfTy ty)))` (and back), from
  `own_bnodeb` and the fat-hole conversion `fhole_conv_slice_unfold` at the pointee (fat position,
  `v = true`); then `type_vplace_slice_elem_conv_instr` gives the rule;
- (B) the outer absorb: after the inner absorb the focused element is `OwnPtrLty n (SliceLty
  (UniqBlocked ty κ))`, not `pctx_plug Ke (UniqBlocked ty κ)` with `pctx_cpos Ke` (column positions
  stop at boxes of sized pointees). Needed: an absorb whose siblings' conversion is the inner
  column freeze (`slice_freeze_bconv`, generalized to the fat flag `v = true` of a box pointee)
  inside each sibling's box node, with the D4 filter of the blocking map at the inner column paths
  of the siblings (`rc ++ fcode k' ++ [box] ++ fcode j ++ q` for all `k'`, `j ≠ i`: a filter by
  prefix, a new printed definition) and `syn_pindep ty`. A natural form generalizes the absorb's
  leaf: `SliceAtLty (pctx_plug Ke A) px (pctx_plug Ke B) → SliceLty (pctx_plug Ke B)` for a pair
  (`A`, `B`) with a phantom conversion of siblings (`OfTy ty`/`UniqBlocked ty κ`, or `SliceLty (OfTy
  ty)`/`SliceLty (UniqBlocked ty κ)` below a box of a slice). Estimate 600–1000 lines.

### Stage 6: state, fourth round (2026-12-29): the D3 (b) absorb below boxes

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_absorb_dep_box.v` (new, after `slice_unblock_box.v`): `elem_phantom_dep_cpos` (one
  element: the leaf at the column position opened by `ltype_obown_gplug_open`, converted by
  `ofty_phantom_dep_split` at the mode and depth of the leaf, the frame closed by
  `pctx_obgown_change` at `ob = None`: the bytes of the new blocked leaf are its own mask
  (`PlaceGhostB`), so `hole_ocond None` holds (`bover_some`, the old mask is empty) and the
  recorded bytes of the boxes above the leaf do not change; the value is unchanged);
  `obown_plug_cpos_mode_le` (`pctx_mode Ke 0 ≤ d` from the box nodes); `slice_absorb_dep_split_cpos`
  (the node: the ghost ownership of the other leaves at `▷^(pctx_mode Ke m)` and depth
  `pctx_depth Ke d`, the receipt `⧖((pctx_mode Ke m + S (pctx_depth Ke d)) max g)`);
  `lty_fold_plug_cpos_lft`, `prfn_rsv_absorb_dep_cpos`; the conversion
  `vplace_conv_slice_absorb_dep_uniq` (the laters of the boxes over the ghost ownership stripped
  with the credits of a second receipt, `pctx_mode Ke 0 ≤ advance_credits D`), the rules
  `ghost_vplace_slice_absorb_dep`, `type_vplace_slice_absorb_dep_instr` with `pctx_cpos Ke` instead
  of `pctx_fields Ke` (a weakening of a new rule of this branch; its examples unchanged).
- `examples/slice_box.v`: `get_inner` (`fn get_inner<'a>(a: &'a mut [(Box<Box<u64>>, u64)], i:
  usize) -> &'a mut Box<u64> { &mut *a[i].0 }`): the outer boxes of the column unfolded, the
  pointee `Box<u64>` (not `syn_pindep`) borrowed and absorbed by the D3 (b) rule below the box;
  RustHorn's specification on the Rust values (`qvals`). `get_set_box` (see the third round).
  `!assumptions` lines; the manifest text of the rule says `pctx_cpos`.

**Internal choice (recorded):** the conversion and the rules of the `Uniq`-mode D3 (b) absorb
moved from `slice_absorb_dep.v` to the new file, generalized in place there (the old
`pctx_fields` versions and `lty_fold_plug_fields_lft` deleted), since the column-position facts
(`pctx_cpos_noref`, `_swf_c`, `_uexcl`, `_frame_bk`, `_frame_xh`) and
`obown_plug_cpos_split_same` are in later files; `slice_absorb_dep.v` keeps the helpers that the
`Owned`-mode rule uses.

**Still open in stage 6 (next):** the D3 (b) absorb in `Owned` mode at `pctx_cpos`
(`type_vplace_slice_absorb_dep_own_instr`, for `Box<[(Box<Box<u64>>, u64)]>`: the same element
lemma `elem_phantom_dep_cpos`, its node lemma at `pctx_cpos`, the credits for the laters of the
boxes), the freeze at `pctx_cpos`, b3 (drop-and-replace `a[i].0 = Box::new(3)` in the focus
form), §3.4 (boxes of slices); the tail/`AsSliceLty` forms of the `pctx_cpos` unblock only if a
program needs them.

### Stage 6: state, third round (2026-12-29): the column unblock through boxes in `Owned` mode

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_box.v`: `elem_col_unblock_cpos_gen` (the element lemma without the receipt of
  the old depth, returning the receipt of the leaf and, below a box (`pctx_in_region Ke =
  false`), that the bytes and the marks of the element tree do not change: `pctx_obgown_change`
  outside the region of the root); `elem_col_unblock_cpos` is now its corollary (same statement).
  The masks: `pctx_cpos_bmask_bset` (below a box the mask of an element depends neither on the
  hole nor on the bytes written into the boxes: the mask of a box refinement is `None`),
  `slice_bmask_col_cpos`; `elems_tree_same`; the list and the node in the `Owned` style of
  `slice_unblock_own.v` (a receipt `⧖R` in, `⧖R'` out): `elems_col_unblock_cpos_own`,
  `slice_col_unblock_cpos_own`. The rule (new item) `unblock_tctx_vplace_slice_col_cpos_own`:
  premises `pctx_cpos Ke`, `pctx_in_region Ke = false`, `pctx_hnsl K`, `pctx_ltail K = true`, the
  relation of `unblock_tctx_vplace_slice_col_cpos`; the access `vroot_xbacc_gen` closed at `ob =
  None` with `hole_same` (the bytes, marks and masks of the slice unchanged), as sketched in the
  second round; the ghost ownership of the leaves at `▷^(mh + pctx_mode Ke 0)`, the credits from
  the receipt of the node.
- `examples/slice_box.v`: `set_box2` (`fn set_box2<'a>(b: &'a mut Box<[(Box<u64>, u64)]>, i: usize,
  v: u64) -> &'a mut Box<[(Box<u64>, u64)]> { { let r = &mut *b[i].0; *r = v; } b }`): the box and
  the elements unfolded, the column boxes unfolded, the absorb at `β` in `Owned` mode, `*r = v`, `r`
  resolved, the column unblocked by the new rule, everything folded back; RustHorn's specification
  on `vals`. `!assumptions` line; manifest `@check unblock_tctx_vplace_slice_col_cpos_own`.

**Internal choice (recorded):** `pctx_ltail K` (not `pctx_box_tail K`) for the new rule: closing
without written bytes needs no recorded bytes of the slice, so the rule also covers the slice at
the unsized tail of a struct behind `&mut S` and a split part in `Owned` mode. A column position
without a box (`pctx_fields Ke`, in the region) keeps `unblock_tctx_vplace_slice_col_own`.
- `examples/slice_box.v`: `get_whole_box` (design b1b: `fn get_whole_box<'a>(a: &'a mut [(Box<u64>,
  u64)], i: usize) -> &'a mut Box<u64> { &mut a[i].0 }`): no new rule; the D3 (b) absorb
  (`type_vplace_slice_absorb_dep_instr`) at the folded column, as foreseen; RustHorn's
  specification. `!assumptions` line.

**Done (continued): the share-absorb at `pctx_cpos`** (clean `vos` + `vok`; the plan below,
steps 1–4): `slice_share_place.v`: `obown_plug_cpos_split_same` replaces
`obown_plug_fields_split_same`; `slice_share_absorb_split` at `pctx_cpos Ke`, its outputs at the
mode and depth of the leaves and `⌜pctx_mode Ke 0 ≤ d⌝` (from the focused element); the
conversions (credits `£(pctx_mode Ke m + pctx_depth Ke dh)` from today's `£(m + dh)`),
`lty_num_receipts_share_absorb`, `ghost_vplace_slice_share_absorb` and
`type_vplace_slice_share_absorb_instr` with `pctx_cpos Ke` (a weakening of a new rule of this
branch; the examples `f`, `get_set` unchanged). Example `read_box` (`let x = &*a[i].0; *x` for `a:
&mut [(Box<u64>, u64)]`, given up at the borrow's lifetime); `!assumptions` line; the manifest text
of the rule says `pctx_cpos`. The unblock of a shared column below boxes at a local lifetime needs
no new rule: `unblock_tctx_vplace_slice_comp` with `scunblk_slice`, `cunblk_struct`, `cunblk_own`
and `cunblk_shr` (example `get_set_box`: `let y = { let x = &*a[i].0; *x }; *a[j].0 = y` for `a:
&mut [(Box<u64>, u64)]`; clean `vos` + `vok`; `!assumptions` line).

**Still open in stage 6 (next):** the D3 (b) absorbs and the freeze at `pctx_cpos` (below boxes), b3 (drop-and-replace `a[i].0 = Box::new(3)` in the focus form), §3.4
(boxes of slices); the tail/`AsSliceLty` forms of the `pctx_cpos` unblock only if a program needs
them.

**Plan for the share-absorb at `pctx_cpos` (`&*a[i].0`, `a: &mut [(Box<u64>, u64)]`; done as
planned, see above):** every leaf of the column is at the same mode `pctx_mode Ke m` and depth `pctx_depth Ke
d`, so `copy_share_list` applies unchanged at `m := pctx_mode Ke m`, `d := pctx_depth Ke d`; its
credits `£(k + (d - k))` (`k := pctx_mode Ke 0`) are those of today (`£ d`) once `k ≤ d` is known
(the `d ≠ 0` of the box nodes, from the focused element, which exists: `px_len px 0 < length ys` of
the `SliceAtLty` node). Steps: (1) `obown_plug_cpos_split_same`: `obown_plug_fields_split_same` with
the leaf's `A`/`B` at `pctx_mode Ke m`, `pctx_depth Ke d`, returning `⌜pctx_mode Ke 0 ≤ d⌝`; the box
case as `obown_plug_cpos_gho` (`own_bnodeb`, `ltype_obownb_unfat`), the validity of the pointee from
the box node's `oroot_ok` (`syn_vbsize_sized`); (2) `slice_share_absorb_split` at `pctx_cpos` with the
outputs at that mode and depth and `⌜pctx_mode Ke 0 ≤ d⌝` (the focused element through (1) with
trivial `A`/`B` after `ltype_obownb_colok_o`); (3) the two conversions, `lty_num_receipts_share_absorb`
(`lty_ncol_plug_cpos_eq`, `lty_num_receipts_plug_cpos_ge`), the ghost rule and
`type_vplace_slice_share_absorb_instr` with `pctx_cpos Ke` instead of `pctx_fields Ke` (a weakening
of new rules of this branch); (4) an example `&*a[i].0` given up at the borrow's lifetime (as `f`;
a local lifetime would need `scunblk_slice` through `OwnPtrLty`, to be checked).

### Stage 6: state, second round (2026-12-29): the column unblock through boxes

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_box.v` (new, after `slice_box_place.v`): the column positions' facts
  `pctx_cpos_noref`, `_uexcl`, `_in`, `_swf_c`, `_frame_bk` (the backend of the hole is `[]`),
  `_frame_xh`, `pctx_cpos_rsv_bset` (writing the bytes of the boxes does not change the
  reservations), `pctx_cpos_wset`; one element `elem_col_unblock_cpos`: the generic access of the
  leaf (`ltype_obown_gplug_open`, the hole at a fat position below a box converted by
  `ltype_obownb_unfat`), the inheritance fired, the frame changed by `pctx_obgown_change` at
  `ob = Some fbs` (this writes `fbs` into the records of the boxes above the leaf: the frame is at
  `pctx_bset Ke y 0 fbs`, `PctxUExcl` of the column position), the frame raised to the depth
  `d max (d1 + pctx_mode Ke 0)` (`pctx_depth_sub`), closed at `PlaceIn x'`; the list
  `elems_col_unblock_cpos` and the node `slice_col_unblock_bown_cpos` (every element `y` becomes
  `pctx_wset Ke y z.1 z.2`); the ghost ownership of the unblocked leaves at the mode and depth of
  the leaves (`obown_plug_cpos_gho`, `slice_ofty_gho_split_cpos`: `▷^(pctx_mode Ke m)` of the ghost
  ownership at `pctx_depth Ke d`, and `pctx_mode Ke 0 ≤ d` for a non-empty slice, from the `d ≠ 0`
  of the box nodes); the rule (new item) `unblock_tctx_vplace_slice_col_cpos`: as
  `unblock_tctx_vplace_slice_col` with `pctx_cpos Ke` and the relation `∃ zs, length zs = length
  (pctx_get K x.1) ∧ x'.1 = pctx_set K x.1 (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K
  x.1) zs) ∧ ∀ j y z, … vπ z.1 π = place_rfn_den (blk_rfn …) π`. The laters of the boxes over the
  ghost ownership (one per box) are stripped with `pctx_mode Ke 0 ≤ d'` credits from the same
  receipt as the share (`share_guarded_list_c`; `advance_credits` has the room).
- `examples/slice_box.v`: `set_box` (`fn set_box<'a>(a: &'a mut [(Box<u64>, u64)], i: usize, v:
  u64) -> &'a mut [(Box<u64>, u64)] { { let r = &mut *a[i].0; *r = v; } a }`, design k: the
  pointee borrowed at a local lifetime `β`, absorbed below the box, `*r = v`, `r` resolved, at
  the end of `β` the column unblocked through the boxes, the boxes and the elements folded, `a`
  returned); RustHorn's specification on `vals` (the pointee of the box of the element `i` at `v`,
  the final value of `a`). `!assumptions` line; manifest `@check unblock_tctx_vplace_slice_col_cpos`.

**Internal choices (recorded):**
- **A separate rule**, not `unblock_tctx_vplace_slice_col` generalized: the relation writes the
  bytes into the boxes (`pctx_wset`), and at `pctx_fields Ke` `pctx_bset` is the identity
  (`pctx_fields_bset`), so the old rule would only be weaker in form; its examples keep it.
- **The recorded bytes of the boxes are existential in the relation** (`z.2`): they are the bytes
  given back by the inheritance (the bytes of the final value of a real lender, the old bytes of
  a phantom), which no specification of Rust values mentions (`vals`). A form with the bytes of
  `vplace_col_finb` per element would need the byte agreement of the box's records with its
  pointee (as `hole_breg`); not needed so far.
- **Nested boxes** (`pctx_cpos` with a box below a box) are covered by the lemmas (the generic
  frame change handles every box), but such a column cannot be built yet (the column box unfold
  is at modes 0 and 1 only, "first round").

**Still open in stage 6 after this round** (the first item done in the third round):
- The column unblock through boxes in `Owned` mode (`Box<[(Box<u64>, u64)]>`, and
  `&mut Box<[…]>` of `get_incr_box2`): `unblock_tctx_vplace_slice_col_own` at `pctx_cpos Ke`. With a
  box in `Ke` the tree of each element does not change (`pctx_in_region Ke = false`: the bytes of
  the pointee are in the box's region) and the masks of the elements do not change
  (`prfn_bmask` of a box refinement is `None`), so the access can be closed with `ob = None`
  (`hole_cond None` by equality of the masks and trees), and the relation is that of
  `unblock_tctx_vplace_slice_col_cpos` with `pctx_bset K … ` of `ob = None` (none): simpler than
  the `pctx_fields` `Owned` rule. Columns that are fields of the element (not below a box) keep
  `unblock_tctx_vplace_slice_col_own`.
- The tail and `AsSliceLty` forms at `pctx_cpos` (`_col_tail`, `unblock_tctx_vplace_asslice_col`):
  the same change of the element lemmas (`slice_col_unblock_bown_cpos`), if a program needs them.
- The share-absorb, the D3 (b) absorbs and the freeze at `pctx_cpos`, b1b, b3, §3.4 (unchanged,
  see the first round).

### Stage 6: state, first round (2026-12-29): boxes inside elements

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_absorb_place.v`: the column positions `pctx_cpos Ke` (new printed definition): the
  fields of structs without an unsized tail (as `pctx_fields`) and the pointees of boxes of sized
  types (`GPOwn false n K` with `syn_sized`); `pctx_fields_cpos`, `pctx_cpos_noshr`,
  `pctx_cpos_ne`, `lty_colok_plug_cpos`, `lty_ncol_plug_cpos_eq` and
  `lty_num_receipts_plug_cpos_ge` (the receipts of the leaf at `pctx_ne Ke e mm`,
  `pctx_nmm Ke e mm`: a box raises `mm`, not `e`), `lty_num_receipts_absorb_cpos`. The phantom
  introduction goes through boxes: `obown_plug_cpos_wand` (the element converted at the mode and
  depth of the leaf, `m' + d' = m + d`: the pointee of a box is at `m + 1` and `pred d`, with
  `d ≠ 0` from the box node; the pointee's interpretation at `v = true` converted by
  `ltype_obownb_unfat`) and `obown_plug_cpos_phantom` replace `obown_plug_fields_wand` /
  `obown_plug_fields_phantom` (the freeze uses them through `pctx_fields_cpos`).
  `slice_absorb_bconv`, `ghost_vplace_slice_absorb`, `type_vplace_slice_absorb_instr`,
  `ghost_vplace_asslice_absorb` and `type_vplace_asslice_absorb_instr` take `pctx_cpos Ke`
  instead of `pctx_fields Ke` (a weakening of new rules of this branch). The D3 (b) absorbs,
  the freeze, the share-absorb and the column unblocks keep `pctx_fields Ke`.
- `slice_box_place.v` (new, after `slice_share_place.v`): the box of an element unfolded
  (`ofty_box_unfold0`: at `Owned 0`, backend `[]`, from `ownptr_ofty_unfold_bown`;
  `ofty_box_unfold1`: at `Owned 1`, any backend, from `ownptr_ofty_unfold_bown1`) and folded
  (`ofty_box_fold`, any mode, from `ownptr_ofty_fold_bown_m`). **Why only modes 0 and 1:** the
  unfold needs the facts `⌜d ≠ 0⌝`, `⌜oroot_ok⌝`, `vptr_ok` and the pointee bytes out of the
  `▷^m` of the leaf's ghost ownership; timelessness strips one later into `◇`, not two
  (`▷▷⌜φ⌝ ⊬ ◇⌜φ⌝`). So a box below another box of an element (`Box<[(Box<Box<u64>>, u64)]>`
  with both unfolded) is not unfolded as a column (a gap, recorded; no program typed before is
  lost; the same restriction as `tctx_unfold_oplace_own`'s `pctx_mode K 1 = 1`).
  The element conversions by a ghost update: `elem_convU P lte lte'` (internal: `elem_conv` with
  the element conversion an update at the modes and backends with `P m bk`), `box_umode`
  (`m = 0 ∧ bk = []` or `m = 1`), `elem_convU_box_unfold`, `elem_convU_plug` (at `pctx_fields
  Ke`), `elem_conv_convU`, the slice lemmas (`slice_elem_convU_obown` through
  `big_sepL2_fupd`, `rfn_conv_slice_elemU`, `lty_wfg_slice_elem_convU`,
  `slice_elem_convU_bconv`) and the generic rules (internal) `tctx_oplace_slice_elem_convU`
  (`∀ bk, P (pctx_mode K 1) bk`) and `ghost_vplace_slice_elem_convU` /
  `type_vplace_slice_elem_convU_instr` (`P 0 []`, and `P (pctx_hmode K 0) bk` if `pctx_uend K =
  None`): the `Owned` case of `vhole_conv` passes any mode, so the rule goes through `vhole_convh`
  (internal: `vhole_conv` with the `Owned` case at the mode `pctx_hmode K 0` only, the mode at
  which `vplace_conv_gen` opens the hole), `vplace_conv_gen_hole_rfnh` (the proof of
  `vplace_conv_gen_hole_rfnmF` at that mode) and `vplace_ghost_change_hole_rfnh`; the fold is an
  `elem_conv` (`elem_conv_box_fold`, `rfn_conv_box_fold`). New rules (new items):
  `tctx_unfold_oplace_slice_own_at` (`Owned` mode, `pctx_mode K 1 = 1`: the pointee of the root
  box, `Box<[(Box<T>, U)]>`), `type_vplace_slice_unfold_own_at_instr` (the whole referent of a
  unique borrow, `&mut [(Box<T>, U)]`), `tctx_fold_oplace_slice_own_at`,
  `type_vplace_slice_fold_own_at_instr` (any hole; the unfold's premise `pctx_uend K = None →
  pctx_hmode K 0 = 1`: the whole referent of a unique borrow or the pointee of a box there): `SliceLty (pctx_plug Ke (OfTy (own_ty n ty)))
  ⇄ SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty)))`, `pctx_fields Ke`, no blocked leaves, value
  unchanged; the unfold needs `syn_sized 𝔇 ∨ syn_kind 𝔇 ≠ MKThin` (as `ghost_unfold_vplace_own_any`).
- `examples/slice_box.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): `get_incr_box`
  (design b1, at a `&mut [(Box<u64>, u64)]`: `let r = &mut *a[i].0; a[k].1 += 1; r`): the struct
  unfold of the elements, the column box unfold, the focus, the borrow of the pointee at the hole
  `PSliceAt _ _ _ (PField _ _ (POwn _ PHole) _)`, the absorb at `Kb0` (below the box), the `_blk`
  focus at `k` (`skips 2`), the write of `.1`, the unfocus, the give-up. RustHorn's
  specification on the values as Rust sees them (`vals`: the pointee of the box and `.1`; the
  recorded bytes of the boxes are not part of the Rust value).
  `get_incr_box2`: the same for `b: &mut Box<[(Box<u64>, u64)]>` (design b1 literally): the slice
  place is the pointee of the box below the borrow, `Owned 1`; the column box unfold through
  `vhole_convh`, the absorb in `Owned` mode (`pctx_ltail K`).
- Manifest: `@print pctx_cpos`, `@check type_vplace_slice_unfold_own_at_instr`,
  `@check type_vplace_slice_fold_own_at_instr`; the absorb entry says `pctx_cpos`.

**Open in stage 6 (next):**
- **The column unblock through boxes** (`unblock_tctx_vplace_slice_col`, `_col_own`, `_col_tail`
  at `pctx_cpos Ke`). Needed for a borrow of a pointee column at a local lifetime
  (`{ let b = &mut *v[i].0; *b += 1; } …`, design `k`) and for a `Box<[(Box<u64>, u64)]>` root
  (the place must be unblocked and folded before it is returned or dropped). Not a mechanical
  generalization: a box records the bytes of its pointee in its value (`x.1.2`), and the unblock
  changes the pointee's bytes, so the transformer must write each element's recorded box bytes
  (as `pctx_wset K x y (vplace_blk_finb K x π)` of `unblock_tctx_vplace_deep`; the slice form:
  per element `pctx_wset Ke y z (bytes of the final value)`), and `elem_col_unblock` needs the
  `GPOwn` case (open the box node, the leaf at `m + 1`, `pred d`; the new node at depth `S d'`;
  the byte relation `bt_bytes = prfn_breg r' bs` re-established at the new bytes), and
  `slice_ofty_gho_split` / `share_guarded_list` the leaf's ghost ownership at `▷^(m + 1)`.
  About 400–700 lines.
- The share-absorb through boxes (`&*v[i].0`): `slice_share_place.v` at `pctx_cpos` (the
  `Copy` leaf below the box; `obown_plug_fields_split_same` through the box node).
- The D3 (b) absorbs at `pctx_cpos` (pointees of prophecy-dependent types, `Box<&mut u64>`).
- Drop-and-replace `a[i].0 = Box::new(3)` in the focus form (b3) and boxes of slices (§3.4).
- A borrow of the whole box (`&mut v[i].0`, b1b) needs no new rule: `Box<u64>` is not
  `syn_pindep`, so it is the D3 (b) absorb at the folded column (example `get_whole_box`, third
  round).

### Stage 5: state, first round (2026-12-28): the share-absorb

**Design obstacle found (the per-element later of the inheritances), and the choice made
(internal).** The share-absorb (M§3.4 rule 4, D7 (a)) makes the leaf at `Ke` of every other element
a `ShrBlocked (OfTy ty) κ` leaf, whose interpretation (`shr_blocked_owned_bb`, ltype.v) has its own
inheritance `[†κ] ={lazyB}=∗ ofty_owned_atb bk m ty x fbs d g tid l` without a later. The share of a
leaf (`ofty_owned_share_atb`, place_share.v) borrows the bytes and the ghost ownership at `κ`
(`llftl_borrow`), and the inheritance of the lifetime logic gives them back under a later (`[†κ]
={↑Nllft}=∗ ▷ P`), stripped with one credit per leaf, stored in the leaf's inheritance. For the
siblings of a slice column this is one credit per element: the length is not static, and no rule has
credits proportional to it (the receipts are one batch per column; credits come from `⧖D` and
packages, independent of the length). The stage-4 D3 (b) absorb met the same obstacle and avoided it
with a fresh lifetime that ends inside the absorb; a shared column must stay shared until `†κ`.
Options considered:
- (R1) give `shr_blocked_owned_bb` and `shrblk_bown` an inheritance with a later (`={lazyB}=∗ ▷ …`), the
  unblock sites stripping it with the step of `unblock_tctx`. Tried (experiment, reverted): it breaks
  the byte-unblock machinery of ltype.v (`owned_bytes_unblock`/`fat_bytes_unblock`, the `ShrBlocked`
  cases, ltype.v around lines 5560 and 8010), which turns blocked places into bytes and a
  `guarded_upd` without laters (the ghost ownership would come back at `▷^(m+1)`, not `▷^m`). Not
  pursued.
- (R2) **chosen: the share-absorb for `Copy` leaf types.** The ghost ownership of a `Copy` type is
  persistent (`copy_persistent`), so the inheritance of each shared sibling keeps a copy of it and
  takes only the bytes back from the borrow, which are timeless (`bytes_frz_b`): no credit per
  element. A second copy of the ghost ownership of all siblings is borrowed once and shared in
  parallel (`big_sepL_share`), within one batch of credits. Covers `&v[i].0` for scalar fields (the
  example `f`) and every `Copy` field type. No printed statement changes.
- **Gap (recorded; not permanent, no program typed before is lost):** shared column borrows of
  fields whose type is not `Copy` (`&a[i].0` with `.0: String`, `Box<u64>`, `&mut u64`). Plans: (i)
  interpret the elements of a slice node at `Owned (S m)` (then `▷ gho ⊢ ▷^(S m) gho` and the
  inheritance's later is absorbed; a large internal change of the slice node and of every access
  through `PSliceAt`), or (ii) R1 with the byte-unblock machinery generalized to return the ghost
  ownership under one more later (its consumers are unblock rules, which have a step). Both are
  internal; to be assessed when such a program is needed.

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `place_slice_uniq.v` (internal): `vplace_conv_genmWIP` (the conversion of `vplace_conv_genmWI`
  that also gets a persistent fact `□ Pp` of the lifetime context; the share-absorb uses `κ ⊑ ty_lft
  ty` from `ty_outlives_E`, which `ty_share` needs), `vplace_conv_genmWI_WIP`,
  `vplace_ghost_change_genmWIP` (the old proof, with the premise `⊢ llctx_interp L -∗ elctx_interp E
  -∗ □ Pp`); `vplace_ghost_change_genmWI` is now its instance (`Pp := True`, same statement).

**Decision (orchestrator, 2026-12-29):** R2 (the share-absorb for `Copy` leaf types) is kept for
now. The non-`Copy` shared column (plans (i)/(ii) below) is a follow-up item, to be attempted after
stages 6–9, or earlier if cheap; it is not a permanent exclusion.

**Done (second round, 2026-12-29):** the open step below is closed: `obown_plug_fields_split_same`
takes the validity of the element's range and gives the leaf's (field offsets by
`struct_offset_bound`), `slice_share_absorb_split` takes `ptr_valid_range l (length ys * syn_bsize
𝔄)` (the conversions' `Hvl`) and returns, with each sibling's bytes, `⌜ptr_valid_range (ts !!! j).1
(ty_bsize ty)⌝`, which `copy_share_list` passes into `bytes_xgrd`. The file is in `_CoqProject`
(after `slice_unblock_own.v`); manifest `@check type_vplace_slice_share_absorb_instr`.

**Done (second round, continued): `scunblk_slice` and the examples.**
- `place_share_comp.v`: the constructor (printed `lty_cunblk`, a new case) `scunblk_slice (lt lt':
  lty 𝔄) : lty_colok false lt = true → lty_colok false lt' = true → lty_cunblk α 𝔄 lt lt' →
  slty_cunblk α _ (SliceLty lt) (SliceLty lt')`, with its cases in every `lty_cunblk_comb` induction
  (the slice node's elements at `o = true` converted by `ltype_obownb_colok_o`, hence both `lty_colok`
  premises); `cunblk_ncol_gen`, `cunblk_ncol_S_gen` (the receipts of the columns, used by the `SliceLty`
  cases of `cunblk_nrc_gen`, `cunblk_nrc_S_gen`); `lty_xcunblk` (`lty_cunblk ∨ slty_cunblk`) and its
  fact lemmas `xcunblk_*`; the internal `unblock_tctx_vplace_comp_deep` now takes `lty_xcunblk`; the
  printed `unblock_tctx_vplace_comp` keeps its statement; new rule (new item)
  `unblock_tctx_vplace_slice_comp`: the compound unblock at a slice-typed hole below a unique borrow
  (`slty_cunblk`, `pctx_ulfts K ≠ []`, `pctx_hnsl K`, at least one receipt given back).
  **Internal choice:** no `cunblk_slice` in `lty_cunblk` itself (the plan's first constructor): the
  `Owned` branch of the printed `unblock_tctx_vplace_comp` (`pctx_owned K`) needs `PctxSwf K`, which a
  slice-typed hole at a split part does not have (`pctx_sstep`), so a `SliceLty` case there would
  need a new premise of an existing printed rule. The slice-typed hole is covered by the new rule in
  `Uniq` mode (below a unique borrow); in `Owned` mode (`Box<[T]>`) a shared column at a local
  lifetime is not unblocked by a compound rule yet (gap, recorded; the shared column can still be
  given up with the box; follow-up: an `Owned` version with `pctx_hnsl K`).
- `examples/slice_share.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): `f` (decision 2's
  example; the index `j` is evaluated once: the element `j` is focused once for `v[j].1 += 1`, `*x`
  and the read of `v[j].1`, which keeps Rust's order of evaluation; RustHorn's specification, no
  `Admitted`) and `get_set` (`let y = { let x = &v[i].0; *x }; v[j].0 = y; y`: the share at a local
  lifetime `β`, the share-absorb, at the end of `β` the column unblocked by
  `unblock_tctx_vplace_slice_comp`, then the stage-3 focus at `j` and the write; RustHorn's
  specification). Manifest `@check unblock_tctx_vplace_slice_comp`, `@print lty_cunblk` text.
- Pitfall: the focus at a path consumes the index (`p ◁ᵥ usize`); a second focus at the same index
  needs a copy (`copy_val_tctx_incl`), or one focus for both accesses.

**Drafted in the first round (`src/lambda_verus/typing/slice_share_place.v`):** the share-absorb,
with all its pieces checked on /tmp copies but one (closed in the second round, above):
- `ofty_share_split` (a leaf gives its bytes and ghost ownership and becomes `ShrBlocked` at the same
  tree), `obown_plug_fields_split_same` (the same below struct fields, keeping the tree),
  `slice_share_absorb_split` (the node: the bytes and ghost ownership of the other elements' leaves at
  `Ke`, and the uniform node at the same tree and refinement once their shared leaves are given back),
  `copy_share_list` (the parallel share of a list of `Copy` leaves: the bytes of each borrowed at `α`
  for their guard, the ghost ownership kept and shared once), `lty_rfn_share_absorb` (the refinement
  does not change), `lty_num_receipts_share_absorb`, the conversions
  `vplace_conv_slice_share_absorb_uniq` (whole referent of `&mut [T]`, through `cpd_rebody_gen` as
  `vplace_conv_slice_absorb_dep_uniq`) and `vplace_conv_slice_share_absorb_own` (`Owned` mode at
  `pctx_ltail K`), and the rules (new items) `ghost_vplace_slice_share_absorb` /
  `type_vplace_slice_share_absorb_instr`: `pctx_plug K (SliceAtLty (pctx_plug Ke (OfTy ty)) px
  (pctx_plug Ke (ShrBlocked (OfTy ty) κ)))` to `pctx_plug K (SliceLty (pctx_plug Ke (ShrBlocked (OfTy
  ty) κ)))`, `Seq Skip Skip`, transformer `λ post '-[a], post -[a]` (value, refinement and blocking
  map unchanged), premises `Copy ty`, `pctx_fields Ke`, `lty_colok false lt`, `pctx_hnsl K`, `is_Some
  (pctx_uend K) ∨ pctx_ltail K = true`, `elctx_sat E L (ty_outlives_E ty κ)`, `lctx_lft_alive E L
  (pctx_lft K)`, `lctx_lft_alive E L κ`, `PctxNoShr K` (borrow-like).
- **The open step:** `copy_share_list` must give `bytes_xgrd`, which contains `⌜ptr_valid_range l
  (ty_bsize ty)⌝` of each sibling's leaf (line 166 of the draft). Plan: the node lemma takes
  `ptr_valid_range l (length ys * syn_bsize 𝔄)` (the conversions have it, `Hvl`) and returns, with
  `ts`, the validity of each sibling's leaf range (element `j` at `l +ₗ j * syn_bsize 𝔄` by
  `ptr_valid_range_shift`, as `slice_absorb_dep_split_own`; the field offset inside the element from
  `pctx_hfits_valid` (bmask_plug.v) for `Ke`, or a small lemma on `pctx_fields Ke`); pass it into
  `copy_share_list` as `∀ w, w ∈ ws → ptr_valid_range (lv w) (ty_bsize ty)`. Then add the file to
  `_CoqProject` after `slice_unblock_own.v`, `@check type_vplace_slice_share_absorb_instr` to the
  manifest.
- Pitfalls met: side goals of `iMod (lemma with …)` come in the order pure premises (class premises
  such as `Timeless G` are solved by inference and take no slot), then the framed spatial goals;
  `rewrite` in the proof mode rewrites hypotheses too; `ltype_obown_gstruct_field` does not rewrite
  under the `∃ t` of a goal (rewrite after the introduction).

**The example `f` (drafted, not in the repo; text below for the next round).** `fn f(v: &mut [(u64,
u64)], i: usize, j: usize) -> u64 { let x = &v[i].0; v[j].1 = v[j].1.wrapping_add(1);
x.wrapping_add(v[j].1) }`: unfold, focus `i`, `type_share_place_instr` at `PUniq α (Kel vi)` at `α`
(`lty_sleaf_ofty`), the share-absorb, the `_blk` focus at `j` (`skips 1 (Seq Skip Skip)`: the
receipt `shr_num_receipts 1` of the shared column of the focused copy), read/write `.1`, unfocus,
`*x` by `type_load_shr_ty_copy_instr α u64t`, focus `j` again, read, unfocus, add, give up `v`
(`tctx_drop_vplace_uniq`; `lty_blk_plain (ShrBlocked lt _) = lty_blk_plain lt`, so a shared column
needs no unblock before the give-up), drop `x`, return. RustHorn's specification: both indices in
bounds; the result is `int_wrap u64 (v[i].0 + v[j].1')` with `v[j].1'` the incremented value, and the
final slice is the current one with `.1` of the element `j` incremented (`incr_at` of
`examples/slice_absorb.v`). The share at `α` (the borrow's lifetime) needs no local lifetime; a
local lifetime would need the shared column unblocked at its end (`scunblk_slice`).

**`scunblk_slice` (planned, not started).** The unblock of a shared column at `†κ` through the
existing compound unblock (`unblock_tctx_vplace_comp`, place_share_comp.v): new constructors
`cunblk_slice (lt lt': lty 𝔄) : lty_colok false lt = true → lty_cunblk α 𝔄 lt lt' → lty_cunblk α _
(SliceLty lt) (SliceLty lt')` (the slice-typed hole, the referent of `&mut [T]`) and `scunblk_slice`
(the same in `slty_cunblk`, for `AsSliceLty n ty (SliceLty lt)`); printed `lty_cunblk` gets the cases
(M§3.4 rule 6 names `scunblk_slice`). Every `lty_cunblk_comb` induction (`cunblk_bown_gen`: the
slice node, elements at `o = true` by `ltype_obownb_colok_o`; `cunblk_excl_gen`, `_fold_gen`,
`_rfn_gen` (`imap`), `_wfg_gen`, `_blk_gen`, `lty_cunblk_nsnode`) gains the case; the receipt lemmas
(`cunblk_nrc_gen`, `cunblk_nrc_S_gen`) need a mutual statement on `lty_ncol` (`lty_num_receipts
(SliceLty lt) = lty_ncol lt`): add `cunblk_ncol_gen` (`lty_ncol lt' (S e) mm + lty_ncol lt 1 k =
lty_ncol lt (S e) mm + lty_ncol lt' 1 k`, and equality at `e = 0`) over the same induction. The
`ShrBlocked` leaves of the column are fired by `unblock_shr_blocked_bown` per element (no credit:
their inheritances have no later).

**Next (after the second round):** the open step, `scunblk_slice`, the examples `f` and `get_set`, the
manifest entries and `pick`'s RustHorn specification are done (clean `vos` + `vok`). Remaining
stage-4 leftovers (see "Stage 4: state, twentieth round"): the `Owned` column unblock at the slice
place of an array (`Box<[T; n]>`), the freeze of prophecy-dependent columns (D3 (b) form, 500–800
lines), arrays that are struct fields (400–700 lines); stage-5 follow-ups: the non-`Copy` shared
column (plans (i)/(ii)), an `Owned`-mode compound unblock of a shared column at a slice-typed hole
(`Box<[T]>`, a version of `unblock_tctx_vplace_slice_comp` with `pctx_owned K` and `pctx_hnsl K`),
an example of a split/sub-slice of a slice with a shared column; then stages 6–9.

### Stage 4: state, twentieth round (2026-12-28): the `AsSliceLty` split/join/array rules, the unblock there

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_split_place.v`: `lty_rfn_split_rel_plug` and `blk_split_rel_out` generalized to a context
  `Ks: pctx (sliceₛ 𝔄) 𝔅` of any root type (internal; same uses); `vhole_conv_asslice_rfnFI` (as
  `vhole_conv_asslice_rfnI`, to a new blocking map `G ys Qh ζm` that agrees with the old one outside
  the paths below the sub-slice, by `concats_bconvF`); the rules (new items)
  `type_vplace_asslice_split_blk_path_instr`, `…_split_blk_const_instr`,
  `type_vplace_asslice_join_blk_path_instr`, `…_join_blk_const_instr`,
  `type_vplace_asslice_subslice_to_array_blk_instr`, `type_vplace_asslice_array_to_subslice_blk_instr`
  (and `ghost_*`): the slice-typed `_blk` rules at the slice place `AsSliceLty n aty _` of an array,
  premise `is_Some (pctx_uend K) ∨ pctx_ltail K = true`, the re-keying at `pctx_path Ks (fcode 0 ++
  pctx_vpath K)`. No `EndLength` split there: the length of an array is static, a from-end index is a
  constant split.
- `slice_unblock_place.v`: the rule (new item) `unblock_tctx_vplace_asslice_col`: the column unblock at
  the slice place of an array that is the whole referent of a unique borrow (`&mut [T; n]`), as
  `unblock_tctx_vplace_slice_col` with the node rewritten by `ltype_obown_asslice_sshape` around
  `slice_col_unblock_bown` (the node at `v = true` by `ltype_bown_nonleaf`); relation: `x'.1 =
  pctx_set K x.1 (parray_set n (pctx_get K x.1) (zip_with (pctx_set Ke) (array_to_list (pctx_get K
  x.1)) xs))`, element paths `pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K)`.
- `examples/slice_unblock.v`: `set_fst_arr` (`set_fst` for `a: &mut [(u64, u64); 4]`: the asslice
  absorb at a local `β`, `*r = v`, the asslice unblock at the end of `β`, the array folded back;
  RustHorn's specification as `set_fst`'s, on `array_to_list`). `!assumptions` line; manifest `@check
  type_vplace_asslice_split_blk_path_instr` (with the joins and array rules in its text), `@check
  unblock_tctx_vplace_asslice_col`.

**Done in the same round, second commit (clean `vos` + `vok`):**
- `slice_split_place.v`: the rule (new item) `type_vplace_slice_join_blk_end_instr` (and `ghost_*`): the
  join of a split at `EndLength k`, relation `blk_split_rel … (px_len (EndLength k) (length …)) ζm' a.2`.
- `examples/slice_split.v`: `copy_last` (`let r = &mut a[i].0; let [.., (_, y)] = *a else {
  unreachable!() }; *r = y; r`, the from-end pattern while the column is blocked: the split at
  `EndLength 1`, the last part as an array of one element, read at `PEElem (PESubR (EndLength 1) …)`,
  back, the `EndLength` join, `a` given up, `*r = y`; the length test of the pattern is not modelled;
  RustHorn's specification: `r` starts at `a[len-1].1`, the final slice is the current one with `.0` of
  the element `i` at the final value of `r`). `!assumptions` line; manifest text of `@check
  type_vplace_slice_join_blk_path_instr`.
- Specifications strengthened to RustHorn's form (as `get`): `get_arr` (the final array, by
  `array_to_list`, is the current one with `.0` of the element `i` at the final value of the result) and
  `nested_cols` (the final slice is the current one with `.0.0` of the element `i` at the final value of
  `x`; `y` resolved). **`pick` keeps its weak specification** (index in bounds, any result): the result
  depends on the join's two paths, and the continuation `k` is typed once at the common signature (both
  columns blocked, `blk_col_filter` of the path that ran); a RustHorn specification needs the
  continuation's precondition to carry the entries of either path (a disjunction over `c` in the
  transformer of `k`). Possible, left for later. **Done in stage 5, second round:** `k`'s transformer is
  the give-up's (`uniq_bor_future x.1 = prfn_den (lty_rfn (SliceLty S2) (uniq_bor_current x.1) x.2 [])
  → post r`), generic in the blocking map, so no disjunction is needed; each path's proof computes the
  refinement through the absorb filter and the freeze filter (`blk_lookup_opt_col_filter_out`/`_in`).
  `pick` now has RustHorn's specification.

**Gaps of the nineteenth round (item 2 of the orchestrator's list), assessed, not closed in this round
(not permanent exclusions; follow-ups):**
- **Freeze of a column of prophecy-dependent leaves (D3 (b) form).** Needs a fresh, resolved, reserved
  variable for every element (no focused one): a variant of `slice_absorb_dep_split` /
  `vplace_conv_slice_absorb_dep_uniq` (and of the `Owned` `slice_absorb_dep_split_own` /
  `vplace_conv_slice_absorb_dep_own`) over a `SliceLty` node, with `col_entries` for all `j` (no
  exception `k`) and the share-based resolution of `share_resolve_list`; estimated 500–800 lines.
  Meanwhile such joins are typed with P3 signatures (two signatures), so no program is excluded.
- **Arrays that are struct fields** (`&mut s.a[i].0`, `struct S { a: [T; 4], b: u64 }`): the
  conversion framework's `Owned` case only knows `bk = []` at fat positions (`pctx_vfat K → bk = []`
  in `vhole_convm*`), and a `UniqBlocked` leaf has no backend form (`leaf_bownb`:
  `uniq_blocked_owned_b` takes no `bk`), so the phantom introduction (`ofty_phantom_bown`) needs `bk =
  []`. Plan: a fact of the accesses that the backend of a hole is `[]` when no union or cell region is
  on its path (`pctx_xseen K = false` and the region facts), passed through `vplace_conv_gen_hole_rfnmF`
  to the `Owned` case of the conversions (an extra hypothesis `(pctx_xseen K = false → bk = [])`), and
  `hole_xok` with the exclusive bytes of the new blocked leaves (vacuous when `pctx_xseen K = false`).
  Then the absorb/focus/unblock premises `is_Some (pctx_uend K) ∨ pctx_ltail K = true` can be weakened
  to `pctx_xseen K = false` for the absorb and the `_blk` rules (the unblock also needs the recorded
  bytes, `hole_breg`, at a field offset). Estimated 400–700 lines.

**Still open (gap, recorded; no program typed before is lost):** the column unblock at the slice place
of an array in `Owned` mode (`Box<[T; n]>`; the asslice absorb covers it). Plan: a copy of
`unblock_tctx_vplace_slice_col_own` at `K: pctx (arrayₛ n 𝔄) 𝔅` with `pctx_box_tail K` and the node
rewritten as above; it needs the byte agreement of the array refinement with the slice refinement
(`prfn_bmask (lty_rfn (AsSliceLty n aty Sl) y ζm q) = prfn_bmask (lty_rfn Sl (array_to_list y) ζm (fcode
0 ++ q))`, from `struct_offsets_array`, `fslot`) and an array form of `vplace_col_finb`. (A `PAsSlice`
step cannot be added to `pctx_cfat`: `PAsSlice n ty PHole` is not a context, its inner context starts
with a slice step, `pctx_sstep`.)

**Next (after the twentieth round and row 4b):** stage 5 (shared columns: share-absorb, reads,
`scunblk_slice`; the receipts of split/slice→array under decision (a); the example `f` = `let x =
&v[i].0; v[j].1 += 1; *x + v[j].1`); the follow-ups recorded above (the `Owned` unblock at the slice
place of an array; the D3 (b) freeze; arrays that are struct fields; a RustHorn specification for
`pick`).

### Stage 4: state, nineteenth round (2026-12-28): the absorb and the focus at the slice place of an array

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_absorb_place.v`, at the slice place `AsSliceLty n aty _` of an array (premise `is_Some
  (pctx_uend K) ∨ pctx_ltail K = true`: the referent of `&mut [T; n]`, the pointee of `Box<[T;
  n]>`; the column paths below `fcode 0` of the array):
  - `lty_vrfn_asslice_absorb_filter`, `lty_rfn_asslice_absorb`, `lty_blk_ok_asslice_absorb`; the
    rule (new item) `ghost_vplace_asslice_absorb` / `type_vplace_asslice_absorb_instr`
    (`AsSliceLty n aty (SliceAtLty lt px lt')` to `AsSliceLty n aty (SliceLty lt')`, transformer
    `post -[(a.1, blk_col_filter (pctx_path Ke []) (fcode 0 ++ pctx_vpath K) (Some (px_len px 0))
    a.2)]`), by `uniq_hole_conv_asslice_rfnmFI` (`Uniq` mode) and `ltype_obown_asslice_sshape`
    (`Owned` mode);
  - `vhole_conv_asslice_rfnI` (a conversion of the sub-slice at the hole of `Ks` in the slice place
    of an array that may block new lifetimes; `Owned` mode at a fat position no union sees),
    `asslice_blk_pos`; the rules (new items) `type_vplace_asslice_focus_blk_path_instr`,
    `type_vplace_asslice_focus_blk_const_instr`, `type_vplace_asslice_unfocus_blk_instr` (and
    `ghost_*`), as the slice-typed `_blk` rules (receipts of the focused copy minted by
    `lty_num_receipts lte` more `Skip`s).
- `examples/slice_absorb.v`: `get_arr` (`fn get_arr<'a>(a: &'a mut [(u64, u64); 4], i: usize) ->
  &'a mut u64 { &mut a[i].0 }`: the referent unfolded to `AsSliceLty 4 Pt (SliceLty (OfTy Pt))`,
  the elements unfolded, `a[i]` focused, `.0` borrowed at `PUniq α (PAsSlice 4 Pt (PSliceAt …))`,
  the asslice absorb, the place given up; specification: `i < 4`, any result) and `nested_cols`
  (`let x = &mut a[i].0.0; let y = &mut a[j].0.1; drop(y); x` in `a: &mut [((u64, u64), u64)]`:
  two absorbs at the nested positions `Kq00`, `Kq01 α` of the elements; specification: both
  indices in bounds, any result). `!assumptions` lines; manifest `@check
  type_vplace_asslice_absorb_instr` (with the focus/unfocus rules in its text).

**Internal choices (recorded):**
- **The `AsSliceLty` rules at the whole referent or the tail of the allocation only** (as the
  slice-typed `_blk` rules): there the `Owned` backend is `[]` and no union sees the exclusive
  bytes. An array that is a field of a struct (`&mut S`, `struct S { a: [T; 4], b: u64 }`, then
  `&mut s.a[i].0`) is not covered yet (gap; no program typed before is lost): it needs the phantom
  introduction (`ofty_phantom_bown`) at any backend `bk` and `hole_xok` with the exclusive bytes of
  the focused element (`pctx_xseen K = false` as a premise would do outside unions).
- **The asslice absorb at `Ks = PHole`** (the whole slice place of the array), as the slice-typed
  absorb.

**Next:** the rest of the `AsSliceLty` forms (split/join/array `_blk` rules at `PAsSlice`; the column
unblock at `PAsSlice`: open/close of the `PAsSlice` step around `slice_col_unblock_bown`, as the tail
rule), the remaining examples (from-end `[.., (_, ref mut y)]`, `f`), the `PEIndex` bounds check
(row 4b), then stage 5.

### Stage 4: state, eighteenth round (2026-12-28): the column freeze, the `AsSliceLty` absorb

**Decision (orchestrator, 2026-12-28; internal): option (a)** of the column-freeze blocker of the
seventeenth round: the conversion framework accepts new blocked lifetimes included in the
enclosing borrow's (`α ⊑ κ`, `κ ⊑ κp` ⇒ `pat_ok κp`), so that the `AsSliceLty` lifting reuses it.

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- Framework (internal): the conversion gets the relation of the blocked lifetimes of the new place to
  those of the old one and to the enclosing unique borrows, `pat_mix (pctx_ulfts K) (lty_pat lt)
  (lty_pat lt')` (from `lty_blk_ok`, which the ghost rules already have):
  - `place_slice_uniq.v`: `vplace_conv_genmWI`, `vplace_conv_genmFI` (the `W`/`F` conversions with
    that hypothesis), `vplace_conv_genmW_WI`, `vplace_conv_genmF_FI`, `vplace_conv_genmFI_WI`;
    `vplace_ghost_change_genmWI` (the old proof, passing `pat_mix` to the conversion),
    `vplace_ghost_change_genmFI`; `vplace_ghost_change_genmW` and `vplace_ghost_change_genmF` are
    now their instances (same statements); `vplace_conv_genmF_W` is gone (replaced by
    `vplace_conv_genmF_FI` + `vplace_conv_genmFI_WI`).
  - `slice_uniq_place.v`: `uniq_hole_convmFI` (the conversion of the whole referent gets
    `[∗ list] α ∈ pat_blk_lfts (lty_pat lt'), ⌜α ∈ pat_blk_lfts (lty_pat lt)⌝ ∨ α ⊑ κ`),
    `uniq_hole_convmFI_sub` (from `⊆` of the blocked lifetimes), `uniq_hole_conv_slice_rfnmFI` (the
    old proof of `uniq_hole_conv_slice_rfnmF` without the `⊆` premise: `pat_ok κp` of the new
    pattern from the old one and `κ ⊑ κp`); `uniq_hole_conv_slice_rfnmF` is its instance (same
    statement); `vplace_conv_gen_uniq_hole_rfnmFI` (`pat_mix` at `κ ∈ pctx_ulfts K`,
    `pctx_uend_ulfts`).
  - `place_proj_cases.v`: `uniq_hole_conv_asslice_rfnmFI` (the same at the slice place
    `AsSliceLty n ty Z` of an array: the contents `Z` converted at the path `fcode 0 ++ q`, in
    `Owned 0` mode, with the receipt; precondition on the blocking map and the path; a new blocking
    map `F`), `vhole_convmFI`, `vplace_conv_gen_hole_rfnmFI` (the `Owned` case by
    `vplace_conv_gen_hole_rfnmF`), `vplace_ghost_change_hole_rfnmFI`, `vplace_ghost_change_hole_rfnmI`
    (`F` the identity).
- `slice_absorb_place.v`: the column freeze (E10): `lty_rfn_freeze_filter`,
  `lty_vrfn_freeze_filter`, `lty_rfn_freeze`, `slice_freeze_bconv`, `lty_wfg_slice_freeze`, and the
  rule (new item) `ghost_vplace_slice_freeze` / `type_vplace_slice_freeze_instr`: `pctx_plug K
  (SliceLty (pctx_plug Ke (OfTy ty)))` to `pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty
  κ)))`, instruction `skips (S (pctx_vne K)) (Seq Skip Skip)` (the batch of the new column), premises
  `pctx_fields Ke`, `syn_pindep 𝔇`, `lty_colok false lt`, `pctx_hnsl K`, `is_Some (pctx_uend K) ∨
  pctx_ltail K = true`, `lctx_lft_incl E L κ (pctx_blft K)` (as the borrow), `lctx_lft_alive E L
  (pctx_lft K)`, `PctxNoShr K`; transformer `post -[(a.1, blk_col_filter (pctx_path Ke [])
  (pctx_vpath K) None a.2)]`. `pctx_fields_noshr` moved here from `slice_unblock_place.v`.
- `examples/slice_freeze.v` (new; `_CoqProject`, `!require-only`, `!assumptions`): `pick` (`fn
  pick<'a>(v: &'a mut [(u64, u64)], c: bool, i: usize, j: usize) -> &'a mut u64 { let r = if c {
  &mut v[i].0 } else { &mut v[j].1 }; r }`): on each path the element is focused, its field
  borrowed at `α` and absorbed, and the other column frozen, so both paths jump to one continuation
  `k` at one signature (`SliceLty S2`, both columns blocked); `k` gives up `v` and returns `r`.
  Specification: the index of the path is in bounds, any result. Manifest `@check
  type_vplace_slice_freeze_instr`.

**Internal choices (recorded):**
- **The freeze is for prophecy-independent leaf types only** (`syn_pindep`, D3 (a), as
  `type_vplace_slice_absorb_instr`). A freeze of a column of `&mut`-typed leaves needs the D3 (b)
  form (fresh, resolved, reserved variables for every element, as
  `type_vplace_slice_absorb_dep_instr`); not done. Such joins are typed with P3 signatures
  meanwhile (two signatures), so no program is excluded.
- **Separate `FI` lemmas** instead of a change of the existing definitions: the existing conversions
  (`vplace_conv_genm`, `_genmF`, `_genmW`, `uniq_hole_convm`, `_convmF`) keep their statements; the
  ghost-change lemmas are proved once at `WI` and the old ones are instances.

**Next:** the `AsSliceLty` forms (the absorb, the `_blk` focus/unfocus, split/join,
array rules, the column unblock at `PAsSlice`), the remaining examples (nested `a[i].0.x`/`a[j].0.y`,
from-end `[.., (_, ref mut y)]`, `f`), the `PEIndex` bounds check (row 4b), then stage 5.

### Stage 4: state, seventeenth round (2026-12-28): the `Uniq`-mode unblock at the tail of a referent

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_own.v` (end): the rule (new item) `unblock_tctx_vplace_slice_col_tail K Kt`:
  `p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (UniqBlocked ty κ))))` becomes the same
  with `OfTy ty`, for `pctx_fields Ke`, `pctx_fat Kt true = true`, `pctx_hnsl K`, `is_Some
  (pctx_uend K)`, `lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty)`; relation as
  `unblock_tctx_vplace_slice_col` with the new value `pctx_set K x.1 (pctx_set Kt (pctx_get K x.1)
  (zip_with (pctx_set Ke) (pctx_get Kt (pctx_get K x.1)) xs))` and the element paths `pctx_path Ke
  (fcode j ++ pctx_path Kt (pctx_vpath K))`. Proof as planned: `vroot_bacc_cpd_fat` at the whole
  referent (`Uniq` mode, no byte condition), `ltype_obown_gplug_open` of `Kt` (valid range from
  `pctx_vbptrs_hvalid`), `slice_col_unblock_bown`, the share of the leaves as in the `Uniq` rule,
  `pctx_obgown_change_fat` (lengths from `ltype_bown_len`, `pctx_fat_valid`),
  `pctx_obgown_depth_mono`, `ltype_obown_gplug_close`, the closer. New helpers (internal):
  `pctx_fat_noref`, `pctx_fat_noshr`, `pctx_fat_in`, `pctx_rpmeta_set_fat`,
  `pctx_rfn_sem_pmeta_fat` (the metadata of the denotation at a tail path is that of its hole),
  `lty_is_cpd_plug_fat`.
- `examples/slice_absorb_dep_own.v`: `touch_ref` (`fn touch_ref<'a>(b: &'a mut T<'a>, i: usize) ->
  &'a mut T<'a> { 'β: { let r = &mut b.data[i].0; drop(r); } b }`, `T` of `touch_tail`): the
  referent unfolded (`type_unfold_vplace_tstruct_instr` at `PUniq α PHole`), the tail as a slice
  place (`type_tstruct_tail_to_slice_instr`: `type_vplace_ofty_to_slice_instr` needs `pctx_fhole`,
  which the tail of a referent is not), the absorb `_dep_own` at `PUniq α (Kd PHole)`, `r`
  resolved, the column unblocked at the tail, everything folded back; specification as
  `touch_tail`. `!assumptions` line; manifest `@check unblock_tctx_vplace_slice_col_tail`.

**The `Uniq` half of the split-part unblock (decided, internal): covered by joining first.** A
blocked column in a part of a split slice place in the referent of `&mut [T]` (the hole of `Ks`)
is unblocked by joining the parts back first (`type_vplace_slice_join_blk_*`, the parts with the
same element place type; a part whose column is not blocked gets it by the column freeze, E10)
and then using `unblock_tctx_vplace_slice_col` at the whole referent. The parts come from
subslice patterns (`[x, rest @ ..]`); the join is available at the end of the borrow's lifetime
(the unblock is a step of `type_endlft`, the join a ghost step before it). No rule is added.

**Findings for the next items (analysis, not implemented):**
- **Column freeze (E10).** The pieces of the absorb carry over (checked on paper, drafted):
  `lty_rfn_freeze_filter`/`lty_vrfn_freeze_filter` (the filter `blk_col_filter rc q None` does not
  change the refinement of `SliceLty (pctx_plug Ke (OfTy ty))`), `lty_rfn_freeze` (without entries
  at the column the phantom refinement is the current value, `lty_rfn_phantom_none`),
  `slice_freeze_bconv` (every element by `obown_plug_fields_phantom`), `lty_wfg_slice_freeze`; the
  rule would be `ghost_vplace_slice_freeze` / `type_vplace_slice_freeze_instr` with `skips (S
  (pctx_vne K)) (Seq Skip Skip)` (the batch of the new column), premises as the absorb plus
  `lctx_lft_incl E L κ (pctx_blft K)` (as the borrow: the new blocked lifetime is not in the old
  pattern, so `lty_blk_ok` takes its right disjunct). **Blocker:** the conversion framework's
  `Uniq` case (`uniq_hole_conv_slice_rfnm`, and the `Owned` case of `vhole_convm`) requires
  `pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X)` (for `pat_ok κp` of the new body); the
  freeze adds `κ`. Either generalize `uniq_hole_conv_slice_rfnmF` (and `vhole_convm`) to new
  blocked lifetimes included in the enclosing borrow's (`α ⊑ κ'` gives `α ⊑ κp` with `Inclp`; it
  needs the inclusion as an Iris premise of the conversion), or prove the freeze directly with
  `vroot_bacc_cpd_fat`, whose closer accepts `pat_mix (pctx_ulfts K)` (as the borrow rule). The
  draft is not committed.
- **`AsSliceLty` forms.** The stage-2/3 lifting through `PAsSlice` (`uniq_hole_conv_asslice_rfn`,
  `vhole_conv_asslice`, `asslice_concats_bconv`) requires `pat_blk_lfts (lty_pat X') = []`; the
  `_blk`, absorb and unblock forms at the slice place of an array need its `rfnm` version
  (`⊆` of the blocked lifetimes, the blocking map in the precondition), as
  `uniq_hole_conv_slice_rfnm`/`vhole_conv_concats_rfnm`, with the `Owned` case at
  `PAsSlice` (whose hole is not at a fat position: `bk` of the hole, `hole_xok`); the column
  unblocks need the open/close of the `PAsSlice` step as the tail rule above.

**Next:** the `AsSliceLty` forms (absorb, `_blk` rules, unblock), the column freeze (E10), the
remaining examples (nested `a[i].0.x`/`a[j].0.y`, j1, from-end `[.., (_, ref mut y)]`, `f`), the
`PEIndex` bounds check (row 4b), then stage 5.

### Stage 4: state, sixteenth round (2026-12-28): the `Owned` unblock at struct tails and split parts

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_own.v`: `pctx_box_whole` is generalized in place and renamed `pctx_box_tail`
  (a new item of this branch): the nearest pointer above the hole is a box whose pointee reaches
  the hole by the tail fields of structs and concatenation steps (new printed definition
  `pctx_cfat`, `pctx_fat` with `PConcatL`/`PConcatR`). The rule `unblock_tctx_vplace_slice_col_own`
  keeps its form with `pctx_box_tail K = true`; so the `Owned`-mode column unblock now also covers
  `Box<S>` with `struct S { a: u64, t: [T] }` and a part of a split slice place in a box (the hole of
  `Ks`, `Owned` mode). The proof is unchanged but for the context facts (`pctx_box_tail_uend`,
  `_xseen`, `_uexcl`, `_bget`, `_bmk`, `_hasptr`, `_region`; `pctx_cfat_region`, `_rmk`, `_xseen`,
  `_uexcl`, `_uend`): `hole_breg` gives the recorded bytes of the slice at its offset in the
  recorded bytes of the box (the offset of the tail, of the part).
- `examples/slice_absorb_dep_own.v`: `touch_tail` (`fn touch_tail<'a>(b: &'a mut Box<T<'a>>, i:
  usize) -> &'a mut Box<T<'a>> { 'β: { let r = &mut b.data[i].0; drop(r); } b }`, `struct T<'a> {
  len: usize, data: [(&'a mut u64, u64)] }` with the head `S_head` of `examples/tstruct.v`): the box
  and the struct unfolded, the tail as a slice place, the absorb at `β` in `Owned` mode, `r`
  resolved, the column unblocked at the tail, everything folded back; specification: the field
  `len` and the denotations of the elements are kept, the final value is that of `b`.
  `!assumptions` line; manifest `@print pctx_cfat`, `@print pctx_box_tail`, the text of `@check
  unblock_tctx_vplace_slice_col_own`.

**Still open (gap, recorded; no program typed before is lost):** the column unblock where the
slice is in `Owned` mode below a unique borrow without a box in between: the unsized tail of the
referent (`&mut S`, `struct S { a: u64, t: [T] }`) and a part of a split slice place in the
referent of `&mut [T]` (the hole of `Ks` in `Uniq` mode). There the region root is the unique
borrow, nothing is recorded (`hole_breg` is vacuous), and the `Owned` closer with written bytes
needs bytes `fb` with `bt_bytes = prfn_breg r' fb` for all `π`. Plan (no byte condition needed):
access the whole referent in `Uniq` mode (`vroot_bacc_cpd_fat`, `hole_ok` is `True`), open the tail
fields (resp. the concatenation steps) inside the referent node with `ltype_obown_gplug_open`,
unblock the slice node (`slice_col_unblock_bown`), change the frame to the new hole tree with a new
lemma `pctx_obgown_change_fat` (the frames of tail fields and concatenation steps only constrain the
length of the hole tree: `bt_fill` keeps the length of its base, `bt_app` the sum), raise the frame
to the new depth (`pctx_obgown_depth_mono`), close it (`ltype_obown_gplug_close`) and the referent
(the closer of `vroot_bacc_cpd_fat`, as in `unblock_tctx_vplace_slice_col`); receipts by
`lty_num_receipts_plug` (`pctx_ne`/`pctx_nmm` unchanged by fields and concatenation steps). The
instances `PctxSwf`/`PctxNoRef` of the inner context: `pctx_fat_swf` for tails; for concatenation
steps from `pctx_concats` and the frame. **Done for it** (`slice_unblock_own.v`, end, checked):
`pctx_fat_mode`, `pctx_fat_depth`, `pctx_fat_ne` (mode, depth, `pctx_ne`/`pctx_nmm` unchanged),
`pctx_fat_obgown_bk` (the backend of the hole is that of the root), `pctx_obgown_change_fat` (the
frame at any new hole refinement and tree of the same length, the root tree of the same length).
Still to do for the tail rule: `pctx_in Kt` for fat contexts, the rule itself (copy the proof of
`unblock_tctx_vplace_slice_col`, insert the open/close of `Kt` around `slice_col_unblock_bown`; the
length of the new slice tree from `ltype_bown_len`), the example (`&mut T` with `T` of `touch_tail`).
Rule shape: `unblock_tctx_vplace_slice_col_tail K Kt` with
`is_Some (pctx_uend K)`, `pctx_fat Kt true = true` (and the same with `pctx_concats Ks`), the
relation of the `Uniq` rule at `pctx_set K x.1 (pctx_set Kt …)`, paths `pctx_path Kt (pctx_vpath
K)`. A split part can also be joined back before the unblock (`_blk` join, with the column freeze
for parts with different columns), so only the tail case can need it.

**Next:** the `Uniq`-mode unblock at tails (the plan above), then the `AsSliceLty` forms (absorb,
`_blk` rules, unblock), the column freeze (E10), the remaining examples (nested `a[i].0.x`/`a[j].0.y`,
j1, from-end `[.., (_, ref mut y)]`, `f`), the `PEIndex` bounds check (row 4b), then stage 5.

### Stage 4: state, fifteenth round (2026-12-28): the column unblock in `Owned` mode

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_own.v` (new, after `slice_absorb_dep_own.v`):
  - new printed definitions `pctx_box_whole K` (the hole is the whole pointee of the nearest
    pointer above it, a box; below any steps) and `vplace_col_finb K Ke x` (the bytes recorded for
    the slice in the box, `pctx_bget`, with the final bytes of the blocked leaf of every element
    written at its column: those of its borrow for a prophetic refinement, nothing for `PlaceIn`);
    `pctx_box_whole_ltail`, `_bget` (the recorded bytes exist), `_bmk` (`pctx_bmk` is the
    identity), `_region`;
  - one element: `elem_col_unblock_own` (the leaf opened by `ltype_obown_gplug_open`, the
    inheritance fired, the frame changed by `pctx_obgown_change` with `ob = Some fbs`, the leaf
    closed at `PlaceIn x'`; it returns the old bytes `bπ` of the leaf, `bpin`, the self-insertion
    of `bπ` in the old tree, the length of the element tree, the bytes `fbs` given back, the
    equalizer of the pair (denotation, `bπ`) with (`x'`, `fbs`), and the new tree: the old one with
    `fbs` at the offset of the leaf, marks `None` there); `pctx_fields_bset`;
  - the list and the node (`elems_col_unblock_own`, `slice_col_unblock_own`): no receipt of the
    old depth is needed (in `Owned` mode `m + S dh ≤ D` need not hold); they take a receipt `⧖R`
    and return `⧖R'` with `R ≤ R'`, `d' ≤ d ∨ m + S d' ≤ R'` and `g' ≤ g max R'`;
  - bytes: `cwrel` (the old bytes are the recorded ones overlaid with the mask and the marks agree
    with them ⇒ the same for the new ones), `cwrel_app`, `cwrel_concat`, `cwrel_col`,
    `bover_inserts_col`, `bmark_ok_inserts_col`, `inserts_self_none`, `concat_imap_chunks`,
    `chunk_bover`, `length_list_slice_le`, `bt_bytes_elems_tree`, `bt_marks_elems_tree`, and
    `col_unblock_bytes` (from `hole_breg` of the old slice: the new bytes are the new recorded
    bytes overlaid with the new mask, also at the other, still blocked columns; the marks agree);
    `elem_bmask_leaf` (the mask of an element: the leaf's mask at its offset);
  - indexed equalizers: `proph_eqzs_list_i`, `proph_obs_dep_list_i`, `proph_eqzs_use_guarded_i`;
  - the rule (new item) `unblock_tctx_vplace_slice_col_own`: as `unblock_tctx_vplace_slice_col`
    with `pctx_box_whole K = true` instead of `is_Some (pctx_uend K)`; relation `x'.2 = x.2 ∧ ∃ xs,
    length xs = length (pctx_get K x.1) ∧ x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_col_finb K
    Ke x π)) (zip_with (pctx_set Ke) (pctx_get K x.1) xs) ∧ ∀ j y z, … vπ z π = place_rfn_den
    (blk_rfn …) π`. Proof: `vroot_xbacc_gen` (credits of the access from one receipt of the batch
    if there is a unique borrow above), the node unblocked, one receipt for the credits of the
    laters (`m`), of the equalizers and of the share (`share_guarded_list_c`), the others for the
    depth; the closer at `Some fb` with `hole_cond` from `col_unblock_bytes`.
- `slice_unblock_place.v` (internal): `share_guarded_list_c` (the credits of the share given
  exactly); `share_guarded_list` is its corollary (same statement).
- `examples/slice_absorb_dep_own.v`: `touch_box` (`fn touch_box<'a>(b: &'a mut Box<[(&'a mut
  u64, u64)]>, i: usize) -> &'a mut Box<[(&'a mut u64, u64)]> { 'β: { let r = &mut b[i].0;
  drop(r); } b }`): the `Owned`-mode absorb at `β`, `r` resolved, the column unblocked in `Owned`
  mode at the end of `β`, the elements folded, the box folded; specification: the elements of the
  returned borrow have the denotations of the current ones, and the final value is that of `b`.
  `!assumptions` line; manifest `@check unblock_tctx_vplace_slice_col_own`, `@print
  pctx_box_whole`, `@print vplace_col_finb`.

**Internal choices (recorded):**
- **A separate rule**, not the `Uniq` rule generalized to `is_Some (pctx_uend K) ∨ …`: the
  `Owned` relation writes the recorded bytes (`pctx_bset … (vplace_col_finb …)`); at the whole
  referent `pctx_bset` is the identity (`pctx_bset_uend`), so a generalized relation would be
  weaker in form only, but the examples of the `Uniq` rule would have to rewrite it. The `Uniq`
  rule keeps its statement.
- **`pctx_box_whole K` instead of `pctx_ltail K` (a gap, recorded, to do):** the closing with
  written bytes needs the recorded bytes of the slice (`hole_breg` is vacuous when the hole's region
  root is a unique borrow, and at a struct tail inside a box the recorded bytes are those of the
  struct). Not covered yet: a slice that is the tail of a struct with an unsized tail (`struct S {
  a: u64, t: [T] }`) behind `Box<S>` or `&mut S` (the absorb `_dep_own` covers them). Plan for
  them: for a box root, the same proof with the hole offset of the tail in the recorded bytes; for a
  unique-borrow root, a lemma that the bytes of an owned node at the positions where its mask is
  `None` do not depend on `π` (then `fb` := those bytes). No program typed before is lost.

**Next:** the column unblock at the hole of concatenation steps `Ks` (both modes), then items 2–5
of the work list (`AsSliceLty` forms, column freeze E10, the remaining examples, `PEIndex` bounds
check), then the `Owned` unblock at struct tails (above).

### Stage 4: state, fourteenth round (2026-12-28): byte agreement of the hole (toward the `Owned`-mode column unblock)

**Done (clean `make -j16 vos && make -j16 vok`; no printed statement changed; internal):**
- `pctx_acc.v`: the access results' `hole_agree K x r tπh` is now `hole_bagree K x r tπh ∧ hole_breg K x r
  tπh`. `hole_bagree` is the old content (the records above a hole without byte prophecies agree with
  its bytes). The new `hole_breg`: for the bytes `fb` recorded for the hole at its region root
  (`pctx_bget K n x = Some fb`, `n` the length of the hole's bytes), the bytes of the hole are `fb`
  overlaid with its mask (`prfn_breg r fb π`), and its marks, as the root sees them (`pctx_bmk K`, a new
  fixpoint along the path of `pctx_bget`: `pctx_rmk` of the steps below the root), agree with `fb`
  (`bmark_ok`). Proved at the root box of a region from the root's facts (`hole_agree_own_reg` takes the
  root's marks fact and `pctx_obgown_mself`), passed through every other step; vacuous inside a region
  without its root (`pctx_bget_reg`; `pctx_obgown_hole_agree` takes `pctx_in_region K`). Helper
  `list_slice_bover`. The consumers of the old agreement use `proj1` (place_own.v, place_puniq.v,
  place_deep.v).

**Why:** the column unblock in `Owned` mode (`Box<[T]>`, `pctx_ltail K`) must close the access with
written bytes (`ob = Some fb`): the masks of the real lenders' leaves shrink (`PlaceProph` → `PlaceIn`),
so `hole_cond None` (mask inclusion) fails, and `hole_ocond (Some fb)` needs the new bytes of the whole
slice to be `fb` overlaid with the new mask, also at the positions of the other (still prophetic)
columns. `hole_breg` gives exactly this for the old tree, with `fb` the recorded bytes of the slice.

**Plan for the `Owned`-mode column unblock (done in the fifteenth round, at `pctx_box_whole`):**
1. An element lemma as `elem_col_unblock` that also returns the tree relation: the new element tree is
   the old one with the leaf at its field offset (`pctx_hole_offset Ke y`) replaced by `bt_leaf fbs_j`
   (the bytes from the inheritance, constant), marks unchanged (the old leaf is a `bleaf`, no marks), and
   the leaf's final bytes: `fbs_j = fb π` for a real lender (`PlaceProph _ _ fb`, `place_rfn_bpin`), the
   old bytes for a phantom (`PlaceIn`, constant by `place_rfn_bdep` at `[]`, as in
   `unblock_tctx_vplace_deep`). Then the list (`elems_tree`, offsets `j * syn_bsize 𝔄 + o`).
2. `fb_new := ` the recorded bytes `fb_old` of the slice (`pctx_bget K n x₀ = Some fb_old`; a lemma
   `pctx_ltail K = true → is_Some (pctx_bget K n x)` is needed) with the column's final bytes inserted.
   `hole_ocond (Some fb_new)`: from `hole_breg` (old bytes = `prfn_breg r fb_old`), the new mask (the old
   one with `None` at the column), the new bytes at the column. `hole_rpin (Some fb_new)`: the marks are
   unchanged and `None` at the column; from `hole_breg`'s marks part, with `pctx_bmk K` the identity at
   `pctx_ltail` (no union step on the region path; a lemma). `hole_ucond` by `pctx_ltail_uexcl`.
3. The rule as `unblock_tctx_vplace_slice_col` with `pctx_ltail K = true` instead of `is_Some (pctx_uend
   K)`, the access `vroot_xbacc_gen` (as `unblock_tctx_vplace_deep`, credits from one receipt of the
   batch, `hole_xpre` at a slice-typed hole), the observations from `share_guarded_list` as in the
   `Uniq` rule, the closer at `Some fb_new`; relation: the new value `pctx_set (pctx_xset K x.1 (Some
   fb)) (zip_with (pctx_set Ke) (pctx_get K x.1) xs)` with `xs` as in the `Uniq` rule and `fb` the
   recorded bytes of the slice with, at the column of each element, the final bytes of its leaf (as
   `vplace_blk_finb` per element). A new rule (new item), or the `Uniq` rule generalized to `is_Some
   (pctx_uend K) ∨ pctx_ltail K = true` with `pctx_xset … (Some fb)` (at the whole referent of a unique
   borrow `pctx_bset` is the identity, `pctx_bset_uend`).
4. Example: the unblock of the `get_box` column (`'β: { let r = &mut b[i].0; drop(r); } b`).

**Next:** items 1–4 above (the rest of item 1 of the work list), then the column unblock at the hole of
`Ks`, then items 2–5 of the work list (`AsSliceLty` forms, column freeze, examples, `PEIndex` bounds
check).

### Stage 4: state, thirteenth round (2026-12-28): the D3 (b) absorb in `Owned` mode

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `bown_obs.v` (internal): `lty_pok k lt` (`lty_uniq_bor_ok` without the pointees of the pointer
  nodes `UniqLty`/`OwnPtrLty`, whose bytes are in another region, and with `ResUniqLty` at any
  position that is not fat; `lty_pknode`, `ltys_pok`, `lty_pok_struct`, `lty_uniq_bor_ok_pok`,
  `lty_pok_rsshape`, `ltype_bown_uin_sized_pok`, `fields_bown_sized_pok`); the pins of a node
  are now proved at it (`bown_pin_pok_stmt`, `ltype_bown_pin_pok_gen`); `ltype_bown_pin_gen` and
  `ltype_bown_pins` keep their statements (instances).
- `place_slice_uniq.v` (internal): `vplace_conv_genmW` gets a lifetime `κx` whose token the
  conversion also gets (the guard of `pctx_ulft K lt ⊓ κx`); `vplace_ghost_change_genmW` takes
  `lctx_lft_alive E L κx`. The existing uses take `κx := static`.
- `slice_absorb_dep_own.v` (new, after `slice_absorb_dep.v`):
  - the agreement of the bytes of a tree with its mask (`bpinned`): `lty_rfn_pinned` (from the
    pins `prfn_bpins_t`, for the refinement of an element place of a uniform slice place,
    `lty_colok false`; by induction on the place type: leaves, pointer nodes, structs without a
    tail (`fields_pinned`), unions (`urfn_pinned`), enums at any variant), `lty_colok_pok` (the
    pins of an element hold at `UIn`);
  - the change of a tree (`brel`: the new bytes are the old ones overlaid with the new mask, the
    mask inclusion, the marks kept), `brel_self`, `brel_inserts`, `brel_app`, `brel_concat`;
  - field contexts: `pctx_fields_hfat`, `_mode`, `_depth`, `_hinv`, `_region`, `_rmk`, `_uexcl`,
    `_noref`, `_swf_c`, `_in`, `_umsep`, `pctx_fields_frame_bk` (the frame keeps the backend),
    `pctx_fields_frame_xh` (it does not see the exclusive bytes of the hole);
  - one element: `elem_absorb_dep_own` (the leaf at `Ke` opened by `ltype_obown_gplug_open`, the
    frame changed by `pctx_obgown_change` to the leaf of the byte prophecy of a given variable
    before the resolution, so the new tree is fixed; the leaf closed once the variable is
    resolved), `elem_absorb_dep_bmask` (the new mask, by `prfn_bmask_plug`);
  - the node: `slice_absorb_dep_split_own` (for variables `ξs` given before: the new tree with
    `hole_cond None` against the old one, the ghost ownership of the other elements' leaves, and
    the new node once the observations are given back); `big_sepL2_of_total`;
  - the conversion `vplace_conv_slice_absorb_dep_own` (at `pctx_ltail K = true`; the fresh
    variables reserved by the enclosing unique borrows with half of their tokens, resolved with
    the whole tokens in the closing update; the laters of the ghost ownership stripped with `£ m`);
    `pctx_fat_uexcl`, `pctx_ltail_hasptr`, `pctx_ltail_uexcl`;
  - the rule (new item) `ghost_vplace_slice_absorb_dep_own` / `type_vplace_slice_absorb_dep_own_instr`:
    as `type_vplace_slice_absorb_dep_instr` at `pctx_ltail K = true`, with
    `lctx_lft_alive E L (ty_lft ty)` (the share needs the lifetime of the leaf type; Rust requires
    it: the column borrow `&'β mut T` needs `T: 'β` with `'β` alive).
- `examples/slice_absorb_dep_own.v` (new): `get_box` (`fn get_box<'a>(b: &'a mut Box<[(&'a mut
  u64, u64)]>, i: usize) -> &'a mut &'a mut u64 { &mut b[i].0 }`): the absorb in `Owned` mode at
  `PUniq α (POwn 0 PHole)` (the variables reserved by the borrow of the box); RustHorn's
  specification as `get`'s. `!require-only`/`!assumptions` in setup.txt; manifest `@check
  type_vplace_slice_absorb_dep_own_instr`.

**Internal choices (recorded):**
- **A separate `Owned`-mode rule** with the premise `lctx_lft_alive E L (ty_lft ty)` (the `Uniq`
  rule gets the lifetime from the guard of the referent's type, `pctx_ulft`, and keeps its
  statement). No program is excluded (see above).
- **The pins of the elements at `lty_pok`** instead of `lty_uniq_bor_ok`: in `Owned` mode the
  elements are at `UNone`, and `lty_uniq_bor_ok` asks for the pointees of boxes in elements at
  `URoot`, which `lty_colok` does not give; the pins never needed them.

**Next:** the column unblock in `Owned` mode (`vroot_xbacc_gen` with `Some fbs`, the final bytes
of the column in the relation) and at the hole of `Ks`; then items 3–6 of the eleventh round.

### Stage 4: state, twelfth round (2026-12-28): the column unblock of D3 (b) columns

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_place.v`: `unblock_tctx_vplace_slice_col` no longer has the premise `syn_pindep 𝔇`
  (a new item of this branch, generalized in place): it unblocks a column of any leaf type, also the
  columns made by the D3 (b) absorb (their entries `col_entries` are ordinary entries for it). The
  equalizers of the leaves become observations with the tokens of the dependencies of their new
  values: the ghost ownership of all leaves of the column is taken out of the node
  (`slice_ofty_gho_split`, `obown_plug_fields_gho`, `ofty_gho_split`), shared at a fresh lifetime
  (`share_guarded_list`: the generic form of the share of the eleventh round, with a consumer of the
  guarded tokens), and the list of equalizers is used at one opening of the guard
  (`proph_eqzs_use_guarded`, through `proph_eqzs_list`, one equalizer of lists, and
  `proph_obs_dep_list`). Receipts: the batch `S (pctx_vne K)` of the column still pays all; at the whole
  referent `1 ≤ pctx_vne K`, so one receipt of the depth raise gives the credits of the share after
  the guarded update (`cumulative_persistent_time_receipt_get_credits` raises the depth by one, so the
  final depth is unchanged). `eqzs_indep_obs` is gone. `proph_dep_incl`, `proph_grd_list` moved here
  from `slice_absorb_dep.v`; `share_resolve_list` is now an instance of `share_guarded_list`.
- `examples/slice_absorb_dep.v`: `touch_fst` (`fn touch_fst<'a>(a: &'a mut [(&'a mut u64, u64)], i:
  usize) -> &'a mut [(&'a mut u64, u64)] { 'β: { let r = &mut a[i].0; drop(r); } a }`): the D3 (b)
  absorb at `β`, `r` resolved, the column unblocked at the end of `β`; the specification: the returned
  borrow has the final value of `a`, and its current value has the denotation of the current value of
  `a` (`map vπ`; the values of the `&mut u64` fields differ in their variables). `!assumptions` line;
  manifest text of `unblock_tctx_vplace_slice_col` updated.
- `examples/slice_running.v` (new; `_CoqProject`, `!require-only` and `!assumptions` in setup.txt):
  `run`, the running example of M§3 with the swap and both unblocks (item 5, part): `&mut a[i].0` at a
  local `κ1`, absorbed; `a[k].1` incremented in the element `k` focused in `SliceLty S1`; `&mut a[j].1`
  at a local `κ2`, absorbed at `Kf1 κ1`; `*x` and `*y` swapped through the borrows; `y` and `x` dropped
  (resolved); at the end of `κ2` the column `.1` unblocked, at the end of `κ1` the column `.0`
  (`unblock_tctx_vplace_slice_col` twice, the first one with the other column still blocked); the
  elements folded and `a` returned. Specification: the returned borrow has the final value of `a` and
  the current value `run_res` (`a[k].1` incremented, then `a[i].0` and `a[j].1` swapped, for any `i`,
  `j`, `k`). Pitfall met: after a local lifetime (`type_newlft`), the transformers of the steps whose
  place contexts mention it (`pctx_get (PUniq α (PSliceAt (S1 κ1) …))`, the unblock relation at `Kf1
  κ1`) cannot instantiate the transformer evariable of the body (made before the lifetime); the example
  computes the place functions first (`tyseq'`/`tylet'` with `cbn [pctx_get pctx_set … pctx_vpath
  pctx_path]` before `reflexivity`, and `cbn` in the unblock relation).

**Findings for the `Owned`-mode D3 (b) absorb (next; not started):** in `Owned` mode the new tree must
be given with `hole_ok` (`hole_cond None`: the new bytes are the old ones overlaid with the new masks,
`hole_ocond`) before the closing update of `vplace_conv_genmW`. With no reservation (`ζl' = []`) the
whole conversion can run first (fresh variables, share and resolution, node closing), so the node
lemma only needs to return, with the new node, the byte and mark equations of its new tree:
`bt_bytes (tπ' π) = bover (prfn_bmask r' n π) (bt_bytes (tπ π))`, the marks kept, and the mask
inclusion. Per element this is the leaf `bt_leaf fbs` becoming `bt_leaf (PlaceGhostB x ξ π)` (the
overlay of its full mask, `hole_kcond_proph`), lifted through `struct_tree` of the fields of `Ke`
(`bt_fill` with the field masks, `fill_fields` in `prfn_bmask`) and `elems_tree` of the slice
(`bt_concat`, `fill_fields` at `j * syn_bsize`). No such lifting lemma exists yet (the existing
conversions keep the tree, `hole_keep`); an alternative is to express each element's change as a
hole change below a `PSliceAt` context and reuse `pctx_obgown_change`, iterated over the elements.

Also needed by it: the pins of the old node (`ltype_bown_pin_gen` gives `prfn_bpins_t`), turned into
"the tree bytes agree with the mask where it is `Some`" (no such lemma exists; an induction over the
syntactic types in the shape of `prfn_bmask`/`prfn_bpins_t`), for the positions outside the changed
leaves (other blocked columns). Estimate for the whole `Owned`-mode D3 (b) absorb: 500–800 lines.

**Findings for item 3 (`AsSliceLty` forms):** the absorb at `AsSliceLty n ty (SliceAtLty …)` needs an
`m` version of `asslice_concats_bconv`/`concats_bconv` (the inner conversion sees the blocking map and the
path, `fcode 0 ++ q` below `AsSliceLty`, and gets the receipt `⧖`), of `uniq_hole_conv_asslice_rfn`
(precondition on the map, `⊆` of the blocked lifetimes) and of `vhole_conv_asslice_rfn`; the column paths
there are `rc ++ fcode j ++ fcode 0 ++ q`.

**Next:** the list of the eleventh round below; of its item 2 only the `Owned`-mode D3 (b) absorb is
left (the column unblock of D3 (b) columns is done); items 3–6 unchanged, except that the running
example of item 5 is done (`examples/slice_running.v`).

### Stage 4: state, eleventh round (2026-12-28): item 2 (D3 (b) absorb) in `Uniq` mode

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `place_slice_uniq.v` (internal): `vplace_conv_genmW` / `vplace_ghost_change_genmW`, the conversion
  framework with an existential parameter `w` of the conversion (fresh variables): the new blocking map
  is `F w y ζm`, the conversion gives a fact `S w y ζm` and, with the new hole (in the closing update),
  an observation `Φ w y ζm`; transformer `… ∀ w, S w … → Φ w … π → post ((x.1, F w …) -:: f)`.
  `vplace_conv_genmF_W`; `vplace_ghost_change_genmF` is now its instance (same statement).
- `slice_absorb_dep.v` (new, after `slice_split_place.v`):
  - prophecy lemmas: `proph_resolve_open_list`, `proph_resolve_guarded_list` (one opening of a guard of
    the tokens of the dependencies resolves a list of fresh variables), `proph_grd_list`;
  - `phantom_cell x fbs` (the value of the variable of a phantom: the current value and the bytes of the
    leaf), `share_resolve_list`: the ghost ownership of a list of leaves is borrowed at a **fresh
    lifetime** `β0 ⊓ ty_lft ty`, shared in parallel (`big_sepL_share`), their prophecies give guarded
    tokens (`ty_shr_guard_proph`, `proph_grd_list`), all fresh variables are resolved at once, `β0`
    ends and the inheritance gives the ownership back; all within one batch of later credits
    (`£ (advance_credits D)`, from one package of the framework), independent of the length;
  - `ofty_phantom_dep_owned` (a blocked leaf from which nothing was lent at `PlaceGhost x ξ`, from the
    observation `π ξ = phantom_cell x fbs π`: its inheritance holds the bytes and the ghost ownership),
    `ofty_phantom_dep_split`, `obown_plug_fields_split` (a leaf below struct fields, at a new tree);
  - new printed definitions `col_entries rc q k ξs` / `col_entries_from` (the entries `(rc ++ fcode j ++
    q, ξs !! j)`, `j ≠ k`), consed in front of the blocking map (no filter needed: the lookups at the
    column paths of the other elements hit them first); lookup lemmas, `lty_rfn_absorb_dep_other`,
    `lty_rfn_absorb_dep_self`, `prfn_rsv_absorb_dep`;
  - the node lemma `slice_absorb_dep_split` (the focused slice place gives the ghost ownership of the
    other elements' leaves at `Ke` and their bytes, and becomes `SliceLty lt'` at the new map once the
    observations are given back), `big_sepL2_exist_l`, `big_sepL2_exist_new`, `big_sepL_omap_sel`,
    `big_sepL_imap'`, `proph_intro_uniq_list`, `lty_fold_plug_fields_lft`, `proph_obs_big_sepL`;
  - `vplace_conv_slice_absorb_dep_uniq` (the conversion at the whole referent of a unique borrow: the
    compound body opened by `cpd_rebody_gen`, the fresh variables (one per element, the one of `k`
    unused) reserved by the borrow with half of their tokens, then resolved with the whole tokens in the
    closing update);
  - the rule (new item) `ghost_vplace_slice_absorb_dep` / `type_vplace_slice_absorb_dep_instr`:
    `SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ)) → SliceLty (pctx_plug Ke
    (UniqBlocked ty κ))` for any `ty`, `Seq Skip Skip`, premises `pctx_fields Ke`, `lty_colok false lt`,
    `pctx_hnsl K`, `is_Some (pctx_uend K)`, `PctxNoShr K`, alive; transformer `∀ ξs, length ξs = length
    ys → (∀ j y, j ≠ k → ys !! j = Some y → (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ
    (pctx_get Ke y) π) → post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) k ξs ++ a.2)]`.
- `examples/slice_absorb_dep.v` (new): `get` (`fn get<'a>(a: &'a mut [(&'a mut u64, u64)], i: usize)
  -> &'a mut &'a mut u64 { &mut a[i].0 }`): RustHorn's specification (the final slice is the current one
  with `.0` of the element `i` at the final value of the result), proved with the observations of the
  absorb. `!require-only`/`!assumptions` in setup.txt; manifest `@check
  type_vplace_slice_absorb_dep_instr`, `@print col_entries`, `@print col_entries_from`.

**Internal choices (recorded):**
- **The share is at a fresh lifetime that ends inside the absorb**, not at the column lifetime `κ`: the
  inheritance of a borrow at `κ` would give the leaf back under a later at `†κ`, and a phantom's
  inheritance has no later credit to strip it (one credit per element; the length is not static). With
  the fresh lifetime, the borrow, the share, the resolution and the end of the lifetime are done for all
  elements at once with one batch of credits, and the phantoms hold the leaves themselves. No program is
  excluded; the rule needs no `κ` alive and no `ty_outlives_E`.
- The rule has no `syn_pindep` premise: it also applies to prophecy-independent leaf types (the
  `syn_pindep` absorb stays, with its simpler transformer).
- **`Uniq` mode only, for now** (`is_Some (pctx_uend K)`): the `Owned` mode (`Box<[(&mut u64, u64)]>`,
  `pctx_ltail K`) needs the `Owned` hole conversion with a new tree (the leaves become prophetic: their
  masks change, `hole_ok` with the `hole_kcond_proph` conditions as in the borrow rule). To do with item 3
  (see "Next"). Findings for it: `vplace_conv_genmW` returns the new tree `tπh'` with `hole_ok K (Owned _)
  None r r' tπh tπh'` before its closing update, so in `Owned` mode the whole conversion (no reservation,
  `ζl' = []`) runs first; `hole_cond` needs, pointwise in `π`, the new bytes to be the old ones overlaid
  with the new masks (`hole_kcond`): at the other elements' leaves the new tree is `bt_leaf (PlaceGhostB x
  ξ_j π)`, which is exactly the overlay of their new masks (`Some <$> PlaceGhostB …`), so the node lemma
  `slice_absorb_dep_split` must also give this relation of the trees (through `struct_tree` of the fields,
  `obown_plug_fields_split`, and `elems_tree`); the `▷^m` of the ghost ownership is stripped with `£ m` of
  the same batch (`m + d ≤ D`) and put back with `laterN_intro`.

**Next (in the order of the work list; each to a clean `vos` + `vok`):**
1. (done at slice-typed holes; the `AsSliceLty` forms with item 3.)
2. Rest of item 2: the D3 (b) absorb in `Owned` mode (above); the column unblock of a D3 (b) column
   (`unblock_tctx_vplace_slice_col` needs `syn_pindep`: the equalizers of the leaves given back become
   observations only with the tokens of their dependencies, from a share at a fresh lifetime as in
   `share_resolve_list`; the phantoms' equalizers are observations already).
3. The `AsSliceLty` absorb and `_blk` focus (and the `AsSliceLty` split/join/array `_blk` rules); the
   column unblock in `Owned` mode (`vroot_xbacc_gen` with `Some fbs`), at the hole of `Ks`, at
   `AsSliceLty`.
4. The column freeze (E10), with the conversion that accepts a new blocked lifetime.
5. The remaining examples (running example's swap and unblock, nested `a[i].0.x`/`a[j].0.y`, j1, `f`),
   Rust in comments, manifest entries; a from-end pattern example with a blocked column (`EndLength`
   split, then the focus at `Ks = PConcatR …`).
6. The `PEIndex` bounds check (row 4b), then stage 5.

### Stage 4: state, tenth round (2026-12-28): item 1 at slice-typed holes

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_split_place.v`:
  - the four split/join `_blk` rules of the ninth round now take concatenation steps `Ks`
    (`pctx_concats Ks`; `lt := pctx_plug Ks (SliceLty lte)` etc.), with the precondition on
    `pctx_get Ks (pctx_get K a.1)` and the relation `blk_split_rel (pctx_path Ks (pctx_vpath K)) …`;
    at `Ks = PHole` these are the ninth-round statements (new items, generalized in place).
    Internal: `concats_bconvF` (`concats_bconv` to a refinement at a new blocking map that agrees
    with the old one at the paths not below the hole; the sibling parts by
    `lty_rfn_blk_irrel_other`), `lty_rfn_split_rel_plug`, `blk_split_rel_out`;
  - new rule `ghost_vplace_slice_split_blk_end` / `type_vplace_slice_split_blk_end_instr`
    (`EndLength k`, premise `wp_meta (pctx_pos K) = true` as the `_elem` rule; the relation at
    `length (pctx_get Ks (pctx_get K a.1)) - k`);
  - new rules `ghost_vplace_slice_subslice_to_array_blk` /
    `type_vplace_slice_subslice_to_array_blk_instr` (`SliceLty lte → ArrayLty k lte` at the hole of
    `Ks`, `skips (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip)`, precondition
    length `= k`) and `ghost_vplace_slice_array_to_subslice_blk` /
    `type_vplace_slice_array_to_subslice_blk_instr` (back, `skips (lty_ncol lte …)`, premise `0 < k`):
    no re-keying (element `j` at `fcode j ++ q` in both), the node by `slice_to_array_bconv` /
    `array_to_slice_bconv` (already at any refinement of the `lty_rfn` form), the exclusive bytes by
    `hole_xok` (`pctx_xseen_slice_hole`), `pat_array_elem_sub`, `pat_slice_array_sub`;
  - for specifications: `blk_split_rel_roundtrip` (split and join back: the lookups below the
    elements are those before the split), `blk_split_rel_part0` (a split at `fcode 1 ++ q` keeps the
    lookups below the elements of the other part).
- `examples/slice_split.v` (new; `_CoqProject`, `!require-only` and `!assumptions` in setup.txt):
  `get_read` (`let r = &mut a[i].0; let _y = a[k].1; r` for `a: &mut [(u64, u64)]`, the read through
  the splits at `k` and `1` (`Ks1`), `a[k..k+1]` as an array, back and the joins; each of the three
  conversions is `skips 2`; the specification as `get`'s, proved through `blk_split_rel_roundtrip`
  twice).
- Manifest: the `@check` text of `type_vplace_slice_split_blk_path_instr` (`Ks`, the `_end` rule),
  `@check type_vplace_slice_subslice_to_array_blk_instr`.

**Internal choices (recorded):**
- **`array_to_subslice_blk` requires `0 < k`:** the blocked lifetimes of the new place must be among
  the old ones (`lty_blk_ok`), and `ArrayLty 0 lte` has none. A sub-slice of length `0` has no
  element to access, so no Rust program needs its array conversion; the `slice→array` direction has
  no such premise (a derivation should not convert a length-`0` sub-slice with blocked columns).
- **The array to slice direction mints `lty_ncol lte`** (one batch per column) instead of using
  `k * lty_num_receipts lte ≥ lty_ncol lte`, which fails for `SumAnyLty` elements (stage 7:
  `lty_num_receipts` takes the maximum of the variants, `lty_ncol` the sum).
- **The example of the "Next" list** (`let r = &mut a[i].0; let (b, c) = a.split_at_mut(k);`) is not
  accepted by Rust (`a.split_at_mut` reborrows all of `*a` while `r` is alive); `get_read` reads
  through sub-slices instead (a typing choice). Rust programs that need a split with a blocked column
  are from-end constant indices in patterns (`match *a { [.., (_, ref mut y)] => …, [] => … }` while
  `&mut a[i].0` is alive: `EndLength 1`, then the focus in the second part) and sub-slice places.
- **`AsSliceLty` variants deferred to item 3** (with the `AsSliceLty` absorb, which is what makes
  blocked columns at `AsSliceLty` reachable): they need `F` versions of `uniq_hole_conv_asslice_rfn`
  and `asslice_concats_bconv`, and the array hole may be below a union field (`hole_xok` with
  `slty_excl`, stage 9).

**Next (in the order of the work list; each to a clean `vos` + `vok`):**
1. (done at slice-typed holes; the `AsSliceLty` forms with item 3.)
2. The D3 (b) absorb for prophecy-dependent elements (share-based resolution, "Representation of
   decision 1").
3. The `AsSliceLty` absorb and `_blk` focus (and the `AsSliceLty` split/join/array `_blk` rules); the
   column unblock in `Owned` mode (`vroot_xbacc_gen` with `Some fbs`), at the hole of `Ks`, at
   `AsSliceLty`.
4. The column freeze (E10), with the conversion that accepts a new blocked lifetime.
5. The remaining examples (running example's swap and unblock, nested `a[i].0.x`/`a[j].0.y`, j1,
   `get` with `&mut u64` elements, `f`), Rust in comments, manifest entries; a from-end pattern
   example with a blocked column (`EndLength` split, then the focus at `Ks = PConcatR …`).
6. The `PEIndex` bounds check (row 4b), then stage 5.

### Stage 4: state, ninth round (2026-12-28): split and join with blocked columns (receipts (a), re-keying)

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- **Framework with a new blocking map (internal):** a conversion may produce the new place at a new
  blocking map `F y q ζm` (`y` the value of the hole, `q` its path) that agrees with the old one
  outside the paths below the hole: `vplace_conv_genmF`, `vplace_ghost_change_genmF`
  (place_slice_uniq.v; transformer `post ((x.1, F (pctx_get K x.1) x.2) -:: f)`, premise `∀ y ζm t,
  (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F y ζm) t = blk_lookup_opt ζm t`),
  `uniq_hole_convmF`, `uniq_hole_conv_slice_rfnmF`, `vplace_conv_gen_uniq_hole_rfnmF`
  (slice_uniq_place.v), `vhole_convmF`, `vplace_conv_gen_hole_rfnmF`,
  `vplace_ghost_change_hole_rfnmF` (place_proj_cases.v). The old lemmas are their instances at
  `F = λ _ _ ζm, ζm` (one-line proofs, same statements). `pctx_vrfn_blk_irrel` moved from
  slice_absorb_place.v to place_slice_uniq.v.
- `slice_split_place.v` (new, after `slice_unblock_place.v`):
  - new printed definition `blk_split_rel q k ζm ζm'` (the map `ζm'` of the parts of a slice place at
    `q` split at `k`, related to the map `ζm` of the whole: the same lookups at the paths not below
    `q`; below element `j < k` of part 0 (`r ++ fcode j ++ fcode 0 ++ q`) those below element `j` of
    the whole, below element `j` of part 1 those below element `k + j`);
  - internal: `ftail_rev`, `has_sfx`, `fdec` (decoding `r ++ fcode j ++ q`), `blk_rekey` (re-keying a
    map along a partial function on paths, dropping the entries without an image), `split_key`,
    `join_key` (inverse to each other on the kept paths, hence injective),
    `blk_split_rel_split`/`blk_split_rel_join` (the re-keyed maps satisfy the relation),
    `lty_rfn_blk_irrel_path` (`lty_rfn_blk_irrel` at two paths), `lty_rfn_split_rel` (the
    refinement of the split slice place at the re-keyed map is that of the whole),
    `ltype_obown_slice_rfns`, `slice_split_rfn_bconv`, `slice_join_rfn_bconv` (the nodes at any
    element refinements);
  - the rules (new items) `ghost_vplace_slice_split_blk_path` / `type_vplace_slice_split_blk_path_instr`,
    `…_split_blk_const…`, `ghost_vplace_slice_join_blk_path` / `type_vplace_slice_join_blk_path_instr`,
    `…_join_blk_const…`: premises (split) `lty_colok false lte`, `pctx_hnsl K`, `is_Some (pctx_uend K) ∨
    pctx_ltail K = true`, `PctxNoShr K`, alive; the split is `skips (lty_ncol lte (pctx_vne K)
    (pctx_vnmm K)) (Seq Skip Skip)` (decision (a): the second part's batch of each column minted by
    the `Skip`s), transformer `… ∀ ζm', blk_split_rel (pctx_vpath K) k a.2 ζm' → post -[(a.1, ζm')]`;
    the join `Seq Skip Skip`, `∀ ζm', blk_split_rel (pctx_vpath K) k ζm' a.2 → post …`.
  - Manifest: `@check type_vplace_slice_split_blk_path_instr`, `@check
    type_vplace_slice_join_blk_path_instr`, `@print blk_split_rel`.

**Internal choices (recorded):**
- **The re-keying is printed as a relation** (`blk_split_rel`, the transformer quantifies over the
  new map), not as the re-keying function: the specifications see only the lookups that the
  refinements of the parts make; the rules pick `blk_rekey (split_key q k) ζm` (resp. `join_key`).
  Entries at paths that are not below an element of the new place type are dropped by the
  re-keying (they are not looked up; keeping them could make the re-keying non-injective, e.g.
  stale entries of part 0 beyond its length).
- **Separate `_blk` rules** (as for the focus): the stage-2 `_elem` split/join rules keep their
  statements (they also work below a shared reference through the view dispatcher); a slice place
  with blocked columns is below no shared reference, so the pair covers every split and nothing is
  excluded. This realizes decision (a)'s "premise dropped" for the split and the join.
- **At the whole slice place only** (`Ks = PHole`, the absorb's form). Still to do: the split/join at
  the hole of concatenation steps `Ks` (needs an `F` version of `concats_bconv` /
  `uniq_hole_conv_slice_rfn` with `Ks`; the re-keying is at `pctx_path Ks q`), `EndLength` splits, at
  the slice place of an array (`AsSliceLty`), and slice→array (`subslice_to_array`): there **no
  re-keying** is needed (`lty_rfn (ArrayLty k lte)` refines element `j` at `fcode j ++ q`, as
  `SliceLty`), only the receipts `k * lty_num_receipts lte` more `Skip`s and a node lemma at any
  element refinements (`ltype_obown_array_slice` at the refinement `inr es`).

**Next (in the order of the work list; each to a clean `vos` + `vok`):**
1. Item 1, rest: slice→array with blocked columns (`subslice_to_array`/`array_to_subslice` `_blk`:
   no re-keying, `k * lty_num_receipts lte` more `Skip`s, a node lemma at any element refinements),
   the split/join at the hole of `Ks` and at `AsSliceLty` (the `F` version of `concats_bconv`),
   `EndLength` splits; an example (e.g. `let r = &mut a[i].0; let (b, c) = a.split_at_mut(k); …`).
2. The D3 (b) absorb for prophecy-dependent elements (share-based resolution, "Representation of
   decision 1").
3. The `AsSliceLty` absorb and `_blk` focus; the column unblock in `Owned` mode (`vroot_xbacc_gen`
   with `Some fbs`), at the hole of `Ks`, at `AsSliceLty`.
4. The column freeze (E10), with the conversion that accepts a new blocked lifetime.
5. The remaining examples (running example's swap and unblock, nested `a[i].0.x`/`a[j].0.y`, j1,
   `get` with `&mut u64` elements, `f`), Rust in comments, manifest entries.
6. The `PEIndex` bounds check (row 4b), then stage 5.

### Stage 4: state, eighth round (2026-12-28): column unblock

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_unblock_place.v` (new, after `slice_absorb_place.v`): `elem_col_unblock` (one element:
  the inheritance of its blocked leaf at `Ke` is fired; its guarded update at `ty_lft ty` gives
  back the leaf at a value `x'`, at depths not below the old ones (the other fields raised by
  `fields_obown_depth_mono`/`fields_ogbown_depth_mono`), with the `▷` equalizer of the denotation
  of the blocked leaf's refinement and `x'`), `elems_col_unblock` (the list: the guarded updates
  combined by `guarded_upd_sep`, the elements raised to the maximal depths), `slice_col_unblock_bown`
  (the `SliceLty` node), `eqzs_indep_obs` (equalizers with a `proph_indep` right side give
  observations, `proph_eqz_const_obs`), `lty_wfg_slice_col_unblock`, `pctx_hmode_uend`,
  `pctx_fields_in`, `pctx_fields_noshr`, `pctx_fields_swf`, and the rule (new item)
  `unblock_tctx_vplace_slice_col`: at `†κ`, `p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked
  ty κ)))` becomes `p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty)))`; premises `pctx_fields
  Ke`, `syn_pindep 𝔇`, `pctx_hnsl K`, `is_Some (pctx_uend K)`, `lctx_lft_alive E L (pctx_lft K ⊓
  ty_lft ty)`; relation: the blocking map unchanged, the new value `pctx_set K x.1 (zip_with
  (pctx_set Ke) (pctx_get K x.1) xs)` for a list `xs` of the length of the slice with `vπ z π =
  place_rfn_den (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π` at every
  element `j` (`y` the old element, `z` the new value at `Ke`). Proof: as
  `unblock_tctx_vplace_comp_deep` (`vroot_bacc_cpd_fat`, the closer `pctx_vbccloser` at the new
  depths and tree) with the guard handling of `unblock_tctx_vplace_deep`. The one batch `S
  (pctx_vne K)` of the column pays: one receipt for the credits of the access and the one later of
  all the equalizers, `pctx_vne K` to raise the depth (at the whole referent `pctx_dlev K ≤ pctx_vne
  K + 1`, `pctx_hmode_uend`). So D6 (a) is not needed (confirmed by the proof), also with an entry
  in several elements of the column.
- `examples/slice_unblock.v` (new; `!assumptions` line in setup.txt): `set_fst` (`fn set_fst<'a>(a:
  &'a mut [(u64, u64)], i: usize, v: u64) -> &'a mut [(u64, u64)] { 'β: { let r = &mut a[i].0; *r
  = v; } a }`: the element `i` focused, `.0` borrowed at `β` and absorbed, `r` written and resolved,
  at the end of `β` the column unblocked, the elements folded back; the specification: the returned
  borrow has the current value of `a` with `.0` of the element `i` at `v`, and the final value of
  `a`). Manifest: `@check unblock_tctx_vplace_slice_col`.

**Internal choices (recorded):**
- **`Uniq` mode at the whole referent only** (`is_Some (pctx_uend K)`; the `&mut [T]` case). The
  `Owned` case (`Box<[T]>`, `pctx_ltail K`) is still to do: the closer of `vroot_bacc_cpd_fat` in
  `Owned` mode keeps the recorded bytes up to the masks of the new refinement (`hole_ok (Owned _)
  None`), which shrink at a real lender; it needs the access that writes the bytes
  (`vroot_xbacc_gen` with `Some fbs`, as `unblock_tctx_vplace_deep`) and the final bytes of the
  column in the relation. Also still to do: the unblock at the hole of concatenation steps `Ks` and
  at the slice place of an array (`AsSliceLty`).
- The new value of the slice is `zip_with (pctx_set Ke) ys xs` with the list `xs` existential in the
  relation (the values come out of the guarded updates).

**Finding for the receipts of split / slice→array (decision (a)), next:** the general split
(`ConcatLty lt1 lt2 px`) refines its parts at the part-relative paths `fcode 0 ++ q` and `fcode 1 ++
q` (lpath.v, `lty_rfn (ConcatLty …)`), while the entries of the blocking map made by a borrow in a
focused element are at the absolute path `pctx_path Ke (fcode i ++ q)`. So a split of a slice place
with a blocked column changes the paths at which the real lender's leaf looks up its entry (the
phantoms of `syn_pindep` types are path-independent, `PlaceIn`): besides minting the `lty_ncol lt`
receipts of the second part with the `Skip`s, the split needs a transformer that re-keys the
entries of the column (from `rc ++ fcode j ++ q` to `rc ++ fcode j' ++ fcode b ++ q`), and the join
the converse; `slice→array` (`ArrayLty k`, field paths `fcode j`) the same. This is a choice of the
transformer of new rules (internal), not a printed change of an existing statement.

### Stage 4: state, seventh round (2026-12-28): focus with blocked columns, `get_incr`

**Done (clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `slice_uniq_place.v` (internal): `uniq_hole_conv_slice_rfn` takes `pat_blk_lfts (lty_pat X') ⊆
  pat_blk_lfts (lty_pat X)` instead of `= []` (the new pattern's `pat_ok` by `pat_ok_sub`);
  `uniq_hole_conv_slice` and `vhole_conv_concats_rfn` pass their `= []`.
- `place_proj_cases.v` (internal): `vhole_conv_concats_rfnm` (a `vhole_convm` at the hole of
  concatenation steps `Ks`, with `⊆` of the blocked lifetimes and `pctx_uend K = None → hole_xok
  K …` instead of equal exclusive bytes).
- `slice_absorb_place.v`: `pctx_concats_ne`, `lty_num_receipts_focus_concats` (the focused copy
  holds `lty_num_receipts lte` more receipts), `lty_blk_ok_plug_sub`, `pat_sliceat_elem_sub`,
  `pat_slice_elem_sub`, `pctx_xseen_slice_hole` (an unsized hole in `Owned` mode is at
  `pctx_ltail`, where no union sees its exclusive bytes); the rules (new items)
  `ghost_vplace_slice_focus_blk_path` / `type_vplace_slice_focus_blk_path_instr`,
  `…_focus_blk_const…`, `ghost_vplace_slice_unfocus_blk` / `type_vplace_slice_unfocus_blk_instr`:
  premises `lty_colok false lte`, `pctx_hnsl K`, `pctx_concats Ks`, `is_Some (pctx_uend K) ∨
  pctx_ltail K = true` (as the absorb), `PctxNoShr K`; the focus is the instruction `skips
  (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip)` (`typed_instr_of_ghost_skips`,
  the packages minted by `vplace_ghost_change_hole_rfnm` with `c`).
- `examples/slice_absorb.v`: `get_incr` (`fn get_incr<'a>(a: &'a mut [(u64, u64)], i: usize, k:
  usize) -> &'a mut u64 { let r = &mut a[i].0; a[k].1 = a[k].1.wrapping_add(1); r }`: absorb, then
  the element `k` focused in `SliceLty S1` (`skips 2 (Seq Skip Skip)`: one batch of the blocked
  column at `pctx_vne (PUniq α PHole) = 1`), `.1` read and written, unfocused, `a` given up);
  `!assumptions` line in setup.txt; manifest `@check` entries for the new rules.
- `examples/slice_absorb.v`: `two_cols` (`let x = &mut a[i].0; let y = &mut a[j].1; drop(y); x`,
  the first steps of the running example of M§3: two columns blocked by two absorbs, the second
  at `Kf1 α := PField PL +[UniqBlocked u64t α] PHole +[]`; `y` resolved by `uniq_resolve`; the
  specification: the final slice has `.0` of the element `i` at the final value of `x`, all else
  current). The blocking map has the two entries after the filters; the proof computes
  `blk_lookup_opt` at the two columns (`L0`, `L1`). `!assumptions` line.

**Internal choices (recorded):**
- **Separate rules for blocked columns** instead of dropping the premises `pat_blk_lfts (lty_pat
  lte) = []` and `∀ e mm, lty_ncol lte e mm = 0` from the stage-3 focus rules: the stage-3 rules
  also work below a shared reference (a change of the view, `type_change_vplace_view_ctx`), whose
  view branch cannot mint receipts and needs `lty_excl` unchanged; blocked leaves exist only below no
  shared reference (they come from borrows, `PctxNoShr`), so the `_blk` rules with `PctxNoShr K`
  cover every place that has blocked columns and exclude no Rust program (Rust has no `&mut`
  through `&`). Decision (a)'s "premise dropped" is realized by the pair of rules: every focus is
  typed by one of them. The stage-3 rules keep their printed statements and their `Seq Skip Skip`.
  The skips view dispatcher is therefore not needed for the focus. **Accepted by the orchestrator
  (2026-12-28).**
- **`is_Some (pctx_uend K) ∨ pctx_ltail K = true`** on the `_blk` rules (as on the absorb): the
  exclusive bytes of `SliceAtLty lte px lte` are those of the focused element (decision (a) of stage
  3), which differ from those of `SliceLty lte` (`[]`) once the elements have blocked leaves; the
  conversion needs that no union sees them (`hole_xok`), which holds at those positions
  (`pctx_xseen_slice_hole`). Every unsized hole is at one of them. **Accepted by the orchestrator
  (2026-12-28).**
- **D6 (a) is not needed** (see "Column unblock: findings"). **Accepted by the orchestrator
  (2026-12-28).**

**Column unblock: findings (not implemented yet).**
- Shape: an `unblock_tctx` rule at `†κ`, `p ◁ₗ pctx_plug K (pctx_plug Ks (SliceLty (pctx_plug Ke
  (UniqBlocked ty κ))))` to the same with `OfTy ty`, for `pctx_fields Ke`, `syn_pindep 𝔇`;
  relation: `x'.2 = x.2`, the elements' values at `Ke` replaced by values `y'_j` with `vπ y'_j π =
  place_rfn_den (blk_rfn (pctx_get Ke y_j) ζm (pctx_path Ke (fcode j ++ q))) π`. Proof skeleton as
  `unblock_tctx_vplace_comp_deep` (place_share_comp.v): `vroot_bacc_cpd_fat` (both modes; in
  `Uniq` mode at the whole referent through the compound body), a node-level conversion, the closer
  `pctx_vbccloser` at the new depths and tree.
- Node level: per element, down `Ke` with `ltype_obown_gstruct_field` (as `obown_plug_fields_wand`,
  but with an update), fire the leaf's inheritance (`uniq_blocked_owned_b`: `[†κ] ={lazyB}=∗
  fbytes_at ∗ guarded_upd @[ty_lft ty] (∃ d' g', ⧖((m + S d') max g') ∗ ofty_gho_b …)`), combine the
  guarded updates of all elements by induction on the list with `guarded_upd_sep` at the maximal
  depths (the pattern of `elems_bytes_list`, ltype.v), run it once with the guard of `ty_lft ty`
  (alive premise), and raise the other parts of the elements to the maximal depth
  (`ltype_bown_owned_depth_mono`).
- Observations: for `syn_pindep` leaf types the equalizers have a constant right side
  (`proph_indep`), so `proph_eqz_const_obs` (prophecy.v) gives the observations without tokens:
  no share and no per-element credits, one `£1` for the later of the whole list. So **D6 (a) is not
  needed** for the column unblock of prophecy-independent columns (also with several entries in the
  column); the D3 (b) columns need it only if their phantoms' observations are not recorded at the
  absorb.
- Bytes: at the whole referent of a unique borrow `hole_ok` is `True` (no byte condition). In
  `Owned` mode (`Box<[T]>`) the closer of `vroot_bacc_cpd_fat` keeps the recorded bytes up to the
  masks of the new refinement (`hole_ok … None`), while the lenders' final bytes differ: the `Owned`
  case needs the access that writes bytes (`vroot_xbacc_gen` with `Some fbs`, as
  `unblock_tctx_vplace_deep`) and final bytes of the column in the relation (as `vplace_blk_finb`).
  Order: `Uniq` mode first (the `&mut [T]` case), then `Owned`.
- A cheaper fallback when the column's lifetime is the only blocked lifetime of the slice place:
  unblock the whole place to `OfTy (slice_ty (lty_fold lte))` (`ltype_owned_bytes_unblock`,
  `slice_elems_unblock_of_elems`) and unfold again; it needs every blocked lifetime of the place dead,
  so it does not cover `let x = &mut a[i].0; let y = &mut a[j].1;` with `x`'s lifetime ending first.

### Stage 4: state, sixth round (2026-12-28): D4 filter, framework with the blocking map, absorb

**Done (no existing printed statement changed):**
- `lpath.v`: **D4 filter** (new printed definitions, needed by the absorb's transformer):
  `col_path rc q ko p` (`∃ j, ko ≠ Some j ∧ p = rc ++ fcode j ++ q`: the paths of the position
  `rc` of the elements of a slice place at `q`, except the element `k` if `ko = Some k`; decidable,
  `col_path_alt`), `blk_col_filter rc q ko ζm := filter (λ e, ¬ col_path rc q ko e.1) ζm`;
  `blk_lookup_opt_col_filter(_out/_in)`. Irrelevance lemmas: `lty_rfn_blk_irrel_other`,
  `fields_rfn_blk_irrel_other`, `pctx_rfn_blk_irrel` (the rest of `K` does not look up the
  paths below the hole, nor the paths without the suffix `q`). `ko: option nat` so that the
  column freeze (no exception) uses `None`.
- `uniq_util.v`: `uniq_blocked_owned_b_intro` (PH at a leaf: a blocked leaf refined by its
  current value from the bytes and ghost state of the unblocked leaf, given
  `⧖((m + S d) max g)`; its inheritance gives them back).
- **Framework with the blocking map (internal):** the preconditions of conversions may see the
  blocking map and the path of the hole, and the conversions get the receipt of the depths:
  - `place_slice_uniq.v`: `vplace_conv_genm` (precondition `P (pctx_get K x) ζm xl`, and the depth
    bound `dh < D ∧ gh ≤ D`); `vplace_conv_gen := vplace_conv_genm … (λ y _ xl, P y xl) …`;
    `vplace_ghost_change_genm` (transformer `P (pctx_get K x.1) x.2 xl ∧ …`), with
    `vplace_ghost_change_gen` its instance.
  - `slice_uniq_place.v`: `uniq_hole_convm` (precondition on value, map, path, context);
    `uniq_hole_conv := uniq_hole_convm … (λ x _ _ xl, P x xl) …`; `uniq_hole_conv_slice_rfnm`
    (at a slice-typed referent without concatenation steps; the new place's blocked lifetimes
    among the old ones, `pat_blk_lfts … ⊆ …`; the contents' conversion gets `⧖(S d max g)`);
    `vplace_conv_gen_uniq_hole_rfnm`, with `vplace_conv_gen_uniq_hole_rfn` its instance.
  - `place_proj_cases.v`: `vhole_convm` (in `Owned m` mode the conversion gets
    `⧖((m + S d) max g)` (from `⧖D` and `⧗(D+2)`, `cumulative_persistent_time_receipt`), the
    fact `pctx_vfat K → bk = []`, and `hole_xok` instead of equal exclusive bytes), `vhole_conv_m`,
    `vplace_conv_gen_hole_rfnm` (with `vplace_conv_gen_hole_rfn` its instance),
    `vplace_ghost_change_hole_rfnm`.
- `slice_absorb_place.v` (new): `lty_rfn_absorb_filter`, `lty_rfn_phantom_none`,
  `lty_rfn_absorb`, `ofty_phantom_bown`, `obown_plug_fields_wand`, `obown_plug_fields_phantom`,
  `slice_absorb_bconv` (the node: `SliceAtLty lt px lt'` to `SliceLty lt'` at a map without
  entries at the column paths of the other elements), `pctx_vrfn_blk_irrel`,
  `vplace_ghost_blk_map` (a change of the blocking map at which the refinement is the same),
  `lty_vrfn_absorb_filter`, `lty_ncol_plug_fields_eq`, `lty_num_receipts_plug_fields_ge`,
  `lty_num_receipts_absorb`, `lty_blk_ok_absorb`, `lty_wfg_slice_absorb`, `pat_blk_absorb`, and
  the rules (new items) `ghost_vplace_slice_absorb` / `type_vplace_slice_absorb_instr`:
  `pctx_plug K (SliceAtLty lt px lt') → pctx_plug K (SliceLty lt')` for `lt = pctx_plug Ke (OfTy
  ty)`, `lt' = pctx_plug Ke (UniqBlocked ty κ)`, `pctx_fields Ke`, `syn_pindep 𝔇`, `lty_colok
  false lt`, `pctx_hnsl K`, `is_Some (pctx_uend K) ∨ pctx_ltail K` (an unsized hole is always at
  such a position), transformer `post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K)
  (Some (px_len px 0)) a.2)]`. Proof: `vplace_ghost_blk_map` (the filter first; the other
  elements are unblocked at the column, so the refinement does not change), then
  `vplace_ghost_change_hole_rfnm` with the precondition "no entry at the column paths".

**Internal choices (recorded):**
- **The absorb is stated with `PctxNoShr K`** (an exception to the shr-fold convention): its input
  has a blocked leaf in the focused element, which no rule produces below a shared reference (the
  borrow needs `PctxNoShr`), and a phantom borrow cannot be made from a shared view. Rust has no
  counterpart (no `&mut` through `&`), so nothing is excluded. **Accepted (orchestrator,
  2026-12-28):** the absorb is part of a unique borrow, and unique borrows keep `PctxNoShr`
  (shr-fold generalized only fold/unfold/split/join). The "no `PctxNoShr` in new rules" convention
  applies to fold/unfold/split/join/convert/focus rules; borrow-like rules (absorb, the column
  freeze if it is a borrow) may keep it.
- **One borrowed position per absorb** (`lt' = pctx_plug Ke (UniqBlocked ty κ)` with `pctx_fields
  Ke`) instead of the general relation `⊑ᵇ`: each borrow is absorbed at once. Boxes, `&mut`, enums
  and unions on the path of `Ke` (stages 6–9) extend `pctx_fields`.
- **Only at a slice-typed hole without concatenation steps** (`Ks = PHole`;
  `uniq_hole_conv_slice_rfnm` has no `Ks`): the absorb inside a split slice place (a focus at the
  hole of `PConcatL`/`PConcatR`) is still to do (`rfn_conv` through `ConcatLty`, the paths
  `pctx_path Ks q`), and at the slice place of an array (`AsSliceLty`).
- **Prophecy-independent leaves only** (`syn_pindep 𝔇`), D3 (a); the D3 (b) variant (user
  decision 1: fresh, resolved, reserved variables for the other elements) is still to do.

**Next (stage 4), in this order:**
1. (done) Example `get`, see below.
2. **Column unblock** (done in `Uniq` mode at the whole referent, see "Stage 4: state, eighth round"; still to do: `Owned` mode, at the hole of `Ks`, at `AsSliceLty`) (M§3.4 rule 6) at `†κ`: `SliceLty (pctx_plug Ke (UniqBlocked ty κ)) →
   SliceLty (pctx_plug Ke (OfTy ty))`, new value `imap (λ j y, pctx_set Ke y (place_rfn_den
   (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π)) xs`. Every element's leaf is a
   `uniq_blocked_owned_b` (phantom or real: the same predicate, with `blk_rfn`), so the leaf step is
   uniform (fire the inheritance; the guarded update at the type's lifetime). The depths: each
   element comes back at its own `d' g'` with `⧖((m + S d') max g')`; the node is closed at the
   maximum over the elements (the persistent receipts combine by `max`; `ty_own_depth_mono`). The
   real lender's final value from its equalizer (`place_rfn_brel`). The vplace level as
   `unblock_tctx_vplace_deep` / `unblock_tctx_vplace_uniq` (place_puniq.v) at a slice-typed hole;
   in `Uniq` mode through `cpd_rebody` as `uniq_hole_conv_slice_rfnm`. D6 (a) (at most one
   prophetic element per column) is needed only if the receipts do not suffice; check with the
   first proof.
3. The absorb in its other forms: at the hole of concatenation steps `Ks`, at the slice place of an
   array (`AsSliceLty`), and the D3 (b) form for prophecy-dependent leaf types (user decision 1).
4. **Minting receipts (decision (a)), needed by the focus with blocked columns, the column freeze
   and the split/slice→array rules.** The focus: done in the seventh round (the `_blk` rules; the
   findings below were resolved that way). Still to do: the column freeze, split/slice→array
   (stage 5), the `_blk` focus at the slice place of an array (`AsSliceLty`).
   - Done: `vplace_ghost_change_genm` (place_slice_uniq.v) and `vplace_ghost_change_hole_rfnm`
     (place_proj_cases.v) take `c: nat`: `c + 2` packages, the premise
     `lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K)
     (pctx_vnmm K) + c`; the `c` packages `⧗(c * S (S D))` give `⧗c`, added to the place's
     receipts (`lty_vnrc_plug`). `vplace_ghost_change_gen` and the absorb use `c = 0`.
   - Next: the instruction `skips c (Seq Skip Skip)` (`typed_instr_of_ghost_skips`, place_ghost.v)
     with `c := lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)` for the focus (the copy of the
     element's receipts; `c` computes to `0` for elements without blocked leaves, so the existing
     examples keep `Seq Skip Skip`) and `S (pctx_vne K)` for the freeze of a `UniqBlocked` column.
     Findings for the focus with blocked leaves: (1) the view dispatcher
     (`type_change_vplace_view_ctx`, place_view.v) is stated for `Seq Skip Skip` (its view branch
     uses `type_skip2_instr`; there is no typing lemma for `skips c` yet: add `type_skips_instr`
     and generalize the dispatcher to `skips c (Seq Skip Skip)`); (2) `uniq_hole_conv_slice_rfn`
     (slice_uniq_place.v) and `vhole_conv_concats(_rfn)` (place_proj_cases.v) require
     `pat_blk_lfts (lty_pat X') = []` and `lty_excl X' = lty_excl X`: relax them to `pat_blk_lfts
     (lty_pat X') ⊆ pat_blk_lfts (lty_pat X)` (used only for `pat_ok`) and to `hole_xok` (through
     `vhole_convm`; `pctx_xseen K = false` at a slice-typed hole, as in the absorb), keeping the
     concatenation steps `Ks`; or state the blocked focus at `Ks = PHole` with
     `uniq_hole_conv_slice_rfnm`. `lty_blk_ok` as `lty_blk_ok_absorb`; `slice_focus_bconv` already
     works for any element with `lty_colok`.
5. `lty_excl (SliceAtLty …)` revisited (the absorb needs `pctx_xseen K = false` at the hole, which
   holds at every slice-typed hole), the column freeze (E10, `blk_col_filter … None`), examples
   (running example, nested `a[i].0.x`/`a[j].0.y`, j1, `get` with `&mut u64` elements, `f`),
   manifest `@check`/`@print` entries (`@print col_path`, `@print blk_col_filter`, `@check
   type_vplace_slice_absorb_instr`).
   State after the seventh round: the manifest entries are done; examples `get_incr` and
   `two_cols` (the running example's steps (1)–(5)) done. `lty_excl (SliceAtLty …)` is kept (the
   `_blk` rules and the absorb need only `pctx_xseen K = false`, from `pctx_xseen_slice_hole`). The
   column freeze needs, in `Uniq` mode at the whole referent, a `uniq_hole_conv_slice_rfnm` that
   accepts a new blocked lifetime (its `⊆` premise fails: the freeze adds `κ`; use the `pat_mix`
   form of the closers, with `lctx_lft_incl E L κ (pctx_blft K)`); it is needed by j3 (stage 7), not
   by j1. Still to do: the running example's swap and step (6) (needs the column unblock), nested
   `a[i].0.x`/`a[j].0.y` (`Ke` of two field steps; check the elaboration time of the nested element
   types, see the stage-2 pitfalls), j1, `get` with `&mut u64` elements (D3 (b)), `f` (stage 5).

**Example `get` (done):** `examples/slice_absorb.v` (`!assumptions` line in setup.txt):
`fn get<'a>(a: &'a mut [(u64, u64)], i: usize) -> &'a mut u64 { &mut a[i].0 }`: the elements
unfolded, the element `i` focused, `type_borrow_place_instr` at `PUniq α (PSliceAt P0
(VariableLength i) w (PField PL +[] PHole +[OfTy u64t]))`, `type_vplace_slice_absorb_instr`,
`tctx_drop_vplace_uniq`; RustHorn's specification (the final slice is the current one with `.0`
of the element `i` at the result's final value), proved by computing `blk_rfn` at the filtered map
(`blk_lookup_opt_col_filter`, `col_path_elem`). Manifest: `@print blk_lookup_opt`, `syn_pindep`,
`blk_rfn`, `col_path`, `blk_col_filter`; `@check type_vplace_slice_absorb_instr`.

### Stage 4: state, fifth round (2026-12-28; on `slice-unfold-wip`): the segment refactor, continued

**Changes of the design of the fourth round (internal; no printed change):**
- **Segments carry the chunks of their union**: `byte_segments := list (thin_ptr * list (nat *
  nat) * proph (list fbyte))`; a union pushes `(l, union_chs UL 𝔅l, bπ)`. `segs_agree` and
  `segs_change` only constrain the bytes in the chunks (`in_ranges chs k`). Reason: in a view the
  byte state `bπ` of a union is tied to the memory bytes `fbs` outside `X` and to the chunks
  `rc` (overlaid with the masks of the fields) only in its chunks. The write closer (closer 2)
  needs the old bytes of the hole in `bπ` to be not constant; this holds in the chunks (the
  chunk equation of `union_vpin_at`, `union_msep`: only the field of the hole has a mask there,
  `union_vpin_at_mask`, and the mask of a prophetic hole is not constant, `hole_nconst`), but not
  at bytes outside the chunks (padding of a field), where `bπ` may be constant. The closer
  without a write (closer 3) then rebuilds the union at `bπ'' := list_inserts o fb bπ`, which
  agrees with `bπ` in the chunks (by `segs_agree` of the hole), so the children move by
  `lty_view_segs_change`.
- **Closer 3 has the premise `pctx_uiok K`** (new fixpoint, `place_res_ops.v`): a union of the path
  whose field on the path may embed cells (`¬ syn_nocell`) has no union below it on the path in
  its region. Reason: the view of such a union keeps the byte facts (`lty_bfacts`, in `ubfacts`)
  of that field at its bytes; closer 3 writes the bytes of the hole into the bytes `fbs` of the
  union (they are guarded outside `X'`, and the hole leaves `X`), and the byte facts of a nested
  union in that field include those of all its valid sized fields (`ufields_bfacts`), whose
  bytes may overlap the hole (a sibling field refined by its current value, e.g. an `OfTy`
  leaf) and change. Without nested unions the byte facts move with `lty_bfacts_plug_iset`
  (new). Consequence: `unblock_tctx_oplace_res` (internal, used only by the examples
  `place_res.v` and `union_res_view.v`, which satisfy it by computation) has the premise
  `pctx_uiok K2`. No printed statement changes, no program is excluded today; for stage 9
  (unions inside slice elements in a resolved view), the unblock of a leaf refined by its current
  value below a cell-embedding field of a union that contains another union on the path is not
  covered (it would need the byte facts of the nested union to be kept with the bytes of its
  fields, or the apartness of the fields that overlap a blocked leaf).
- `unblock_tctx_oplace_res` is restated with `blk_rfn`: the new bytes are `match blk_rfn … with
  PlaceIn _ => no write (pctx_set) | PlaceProph _ _ fb => pctx_wset … (fb π) end`, the final value
  `place_rfn_den (blk_rfn …) π`. Proof: case `blk_rfn_cases`; prophetic: the old proof (closer
  2, with `place_ghostb_nconst`, new, for `hole_nconst`); current value: closer 3, the bytes of
  the hole from `proph_eqz_const_obs` + `proph_obs_sat` and the constancy of `segs_pin`.

**New lemmas** (`place_res_ops.v`): `union_fchunks_ext`, `union_vpin_at_mask`,
`lty_view_segs_mono`, `uvchild_view_segs_mono`, `pctx_uiok` (+ `pctx_uiok_nounion`),
`lty_bfacts_plug_iset`, `lty_bfacts_plug_noreg_same`, `place_ghostb_nconst`;
`union_vpin_bset` takes the byte state; (`place_res_view.v`): `view_leaf_pat_segs`.

**State (fifth round, 2026-12-28):** the segment refactor is done. `make -j16 vos && make -j16 vok`
is clean (commit on `slice-unfold-wip`, then `slice-unfold` fast-forwarded). Done lemma by
lemma:
- `ltype.v`: segments with chunks (`byte_segments`, `segs_agree`, `view_union` pushes
  `(l, union_chs UL 𝔅l, bπ)`).
- `place_res_view.v`: `segs_change`, `segs_tree_*`, `segs_pin_change`, `lty_view_segs_change`,
  new `view_leaf_pat_segs`; all creation lemmas check.
- `place_res_ops.v`: `view_pctx_acc_gen` (opening with `segsh` and the region inclusion; closer
  1 at `segsh`; closer 2 at any `segs'` with `segs_change`, `hole_nconst`, the new hole view at
  any segments; closer 3 with `hole_iok`, `pctx_uiok K`, `segs_agree segsh`), `view_pctx_acc`
  (the same three closers), `view_pctx_umsep_pure`, `view_pctx_valid_pure`,
  `view_pctx_dfits_pure`, `view_pctx_no_opened`, `view_pctx_shr_no_opened`, `vcleaf_view_gen`
  (the union case at the segment of the union), `union_vpin_bset` (explicit byte state),
  `unblock_tctx_oplace_res` (restated, both cases).
- downstream (`place_res_case.v`, `place_share.v`, `place_read.v`, `place_share_comp.v`,
  `place_res_rslv.v`, `view_discr.v`, examples `place_res.v`, `union_res_view.v`): the call sites
  get the segments (`_`, or `[]` at the referent of a resolved borrow), the destruct patterns the
  new components.

**Next (stage 4, in the order of the audit below):** D4 (the filter of the blocking map in the
absorb), the column unblock (both modes), the D6 (a) fact in the `SliceLty` node, the absorb
(blocking; the phantom siblings from `uniq_blocked_root_intro`, the prophecy-dependent siblings
with entries as in "Representation of decision 1"), the focus with its receipts (drop `∀ e mm,
lty_ncol lte e mm = 0`), `lty_excl (SliceAtLty …)` revisited, the column freeze (E10), the
examples (running example, nested fields, j1, `get`, `f`); then the `PEIndex` bounds check (row
4b).

### Stage 4: state, fourth round (2026-12-27; on `slice-unfold-wip`): the segment refactor

**Decision (orchestrator, 2026-12-27): option (a) in full** of "Decision (a) on
`unblock_tctx_oplace_res`" below: the segment refactor of `lty_view` (internal; no printed change;
nothing excluded; `union_res_view.v` `unblock_read` must keep working), designed so that stage 9
(unions inside slice elements) reuses it. If it turns out to need a change of an existing printed
statement or to exclude a program: stop and report.

**Design as implemented (internal; it refines the sketch of the third round):**
- `ltype.v`: `byte_segments := list (thin_ptr * proph (list fbyte))`, a new argument of
  `lty_view` after `m` (also of `view_leaf`, `uvchild`, `view_union`). An unfolded union pushes
  `(l, bπ)`, where `bπ` is the byte state of its pin, lifted out of the pure fact
  (`union_vpin_at UL rc rs X fbs bπ`; `union_vpin` is `∃ bπ, union_vpin_at …`). The pointer nodes
  start from `[]` (`view_own`, `view_uniq`, the children of `res_node`). Every other node passes
  the segments on. **Boxes do not push their bytes** (unlike the sketch): the unblock of a leaf
  refined by its current value closes the hole without a byte write (closer 3 below), so the bytes
  recorded in a box need no agreement.
- `segs_agree segs l bs π`: every segment `(ls, F)` has an offset `k` with `l = ls +ₗ k` and
  `F π !! (k + i) = Some b` for every byte `b` of `bs` at `i`. `segs_pin segs lr bπ l`: at
  `PlaceIn _`, the byte state is constant (`∀ π π', bπ π = bπ π'`) and agrees with `segs`;
  `True` at a prophetic refinement. `view_leaf` at `PatUniqBlocked α`: `∃ bπ, ⌜segs_pin segs lr bπ
  l⌝ ∗ &{κ} (uniq_blocked_fat_owned_b …)`.
- `place_res_view.v`: `segs_change segs segs'` (same locations; every byte that is constant in a
  segment of `segs` is the same in `segs'`) and the move lemma `lty_view_segs_change`. A leaf
  refined by its current value has constant bytes, so it survives a change of the segments at
  bytes that are not constant: the write closer (closer 2 below) changes the bytes of the unions of
  its path only at the hole, whose old bytes are those of a prophetic leaf (`PlaceGhostB`), not
  constant at any byte; so the siblings are moved with `lty_view_segs_change`, without layout
  reasoning.
- Creation of views (`place_res_view.v`): `share_view_stmt`, `share_view_bstmt`,
  `share_view_bstmt0` and the new `share_view_fsstmt` (a leaf at a fat position, at any segments)
  take `segs` and the premise `segs_tree segs l bπ` (the segments agree with the byte state of the
  place); `share_view_fstmt` (fat positions: the referent of a pointer and the tail of a struct
  there) has no segments (its view is at `[]`). The nodes derive the premise of their children from
  their tree equations and the lengths of the trees of their children (`segs_tree_slice`,
  `segs_tree_cons` (union, from `union_tpin`), `segs_tree_mid` (enum, `enum_rest_ok`),
  `segs_tree_elem` (slice elements, `elems_tree_at`), `segs_tree_app_l`/`_r` (split slices),
  `segs_tree_struct` (`tslice_struct_fill`, pbrel_nodes.v); the lengths from `ltype_bown_len` via
  `elems_trees_len`, `fields_bnode_trees_len`, taken out of the borrows by `bor_pure_get`). The
  blocked leaf (`share_view_funiq_blocked`) takes the constancy of its byte state out of the borrow
  (`place_rfn_bdep` at `PlaceIn`).

**State (commit `e1d0b723` on `slice-unfold-wip`; superseded by the fifth round above):** `make -j16 vos` builds (every statement has
its segments). Proofs: `ltype.v` and `place_res_view.v` check completely (on /tmp copies against
the `.vos`); every lemma of `place_res_view.v` with `lty_view` has `segs` (the creation lemmas with
`segs_tree`). `place_res_rslv.v`: statements at `[]` (the views made below a resolved borrow);
proofs not checked. `place_res_ops.v`: all statements have `segs`; `view_pctx_acc_gen` and
`view_pctx_acc` have their new statements (below; new definitions `hole_nconst`, `hole_iok`),
**their proofs are not adapted** (the induction must introduce `segs`, produce `segsh`, and prove
closers 2 and 3 as planned below); `unblock_tctx_oplace_res` keeps its old statement (to restate,
see below). `view_discr.v`, `place_read.v`, `place_res_case.v`, `place_share.v`,
`place_share_comp.v`: statements only (`place_read.v` line 1491 already names the hole's segments
`segsh`, to be introduced from `view_pctx_acc`); proofs not checked. Next: the proofs of
`place_res_ops.v` (first `uvchild_view_depth_mono` and the small lemmas, then
`view_pctx_acc_gen`), then `make -k -j16 vok` to list the rest. Helper: `ins.py
FILE NAME NARGS [ARG [LO HI]]` (insert `ARG` after the `NARGS`-th argument of `NAME`;
under zsh pass `LO HI` as two words) was used for the mechanical insertions.

**Plan for the rest (place_res_ops.v and after):**
- `view_pctx_acc_gen`: input view at `segs`; output `∃ dh gh segsh, ⌜… ∧ (pctx_in_region K → ∀ s,
  s ∈ segs → s ∈ segsh)⌝ ∗` the hole's view at `segsh` and the closers. Closer 1 (no byte write,
  `hole_vsame`): the new hole at `segsh`, the unions keep their `bπ` (masks unchanged). Closer 2
  (byte write, a fully masked hole): `∀ segs', segs_change segs segs' →` the plugged view at
  `segs'`; the new hole's view at any segments (`∀ sh, lty_view lt' … sh …`); new premise: the
  mask bytes of the old hole are not constant at any byte (`PlaceGhostB` of a prophecy variable:
  construct two assignments); at each union of the path, the new `bπ` is `list_inserts o fb bπ`
  (`union_vpin_bset`), equal outside the hole and, inside it, the old bytes are the hole's mask
  bytes (from `union_vpin_at` and `union_msep`), not constant; the siblings by
  `lty_view_segs_change`. Closer 3 (new: no byte write, a hole refined by its current value): the
  premises of closer 2 without the mask conditions, plus `∀ π, segs_agree segsh lh fb π` (from the
  leaf's `segs_pin` and the observation `fbs = bπ π` of the unblock, made pure by
  `proph_obs_sat`: both sides are constant); at a union of the region: `X' = X ∖ hole`, `fbs' :=
  list_inserts o fb fbs`, same `rc` and `bπ` (`bπ` at the hole is `fb` by the agreement); at a union
  above a pointer: as closer 1.
- `unblock_tctx_oplace_res`: case `blk_lookup_opt` (an entry: today's proof with
  `blk_rfn_entry`; none: `PlaceIn`, closer 3); conclusion restated with the final bytes of
  `oplace_blk_finb` style (`match blk_rfn … with PlaceIn _ => no write | PlaceProph _ _ fb => fb
  π end`); the examples `place_res.v`, `union_res_view.v` have entries.
- Then the other users of `lty_view` (place_res_case.v, place_res_rslv.v, view_discr.v,
  place_share_comp.v, place_share.v, place_read.v, place_res.v): mostly `segs` threaded through, the
  views made at `[]` (`segs_tree_nil`).

### Stage 4: state, third round (2026-12-27; on `slice-unfold-wip`)

`make -j16 vos` builds; `make -k -j16 vok` fails only in `place_res_ops.v`
(`unblock_tctx_oplace_res`). Fixed (no printed change):
- `lpath.v`: `blk_rfn_cases` (the refinement of a blocked leaf is `PlaceIn x` or `PlaceGhost x
  (blk_lookup ζm q)`).
- `place_own.v` `unblock_tctx_oplace`: the `enough` step closes by conversion
  (`rewrite Hfb; reflexivity`).
- `place_puniq.v` `unblock_tctx_vplace_deep` (the whole-referent case): `blk_rfn_cases`; the
  `PlaceIn` case is `False` (`uniq_blocked_uniq`), the other case is the old proof at `PlaceGhost`.
- `place_res_view.v` `share_view_uniq_leaf_gen`: for `UniqBlocked`, the borrowed body is turned
  into `⌜r' is prophetic⌝ ∗ ∃ tπ, cpd_own_t …` (`uniq_blocked_uniq` is `False` at `PlaceIn`), the
  pure part is dropped.

#### Decision (a) on `unblock_tctx_oplace_res`: analysis of the implementation (open)

Orchestrator decision (a) (2026-12-27): views keep the byte equality between the recorded bytes and
the memory bytes of blocked leaves at a current value. Findings while implementing it:
- The first closer of `view_pctx_acc_gen` (no byte write) needs `pctx_unode K2 = false ∨
  hole_vsame …`; `hole_vsame (UniqBlocked ty α) (OfTy ty)` fails at `lty_excl` (`seq 0 size` vs
  `[]`) and `lty_bfacts` (`True` vs `pbfrepr`), not at `lty_blft`/`lty_vknown` (equal). With no
  union on the path, the first closer closes the `PlaceIn` case with the refinement unchanged
  (the box nodes need no agreement: `view_own` keeps only `length bs`). So the agreement is needed
  only when a union is on the path (the second closer writes the memory bytes into every box and
  union node of the path).
- The agreement cannot be stated in `view_own`/`view_union` alone: the byte state `bπ` of the
  blocked leaf is existential inside the leaf's view (`view_leaf … (PatUniqBlocked α)`: `∃ bπ,
  &{κ} (uniq_blocked_fat_owned_b … bπ …)`), and a node of `lty_view` sees only the refinement and
  the location of its children. Some argument of `lty_view` has to carry the recorded bytes down
  (or the byte state up). Smallest design found: a list `S` of recorded-byte segments as a new
  argument of `lty_view` (after `m`): boxes push `(l', λ π, prfn_breg r' bs π)`, unions push
  `(l, bπu)` (the overlay of `union_vpin`, lifted out of the pure fact), `view_uniq`/`res_node`
  start with `[]`, the other nodes pass `S` on; the `PatUniqBlocked` leaf at `PlaceIn` keeps the
  observation that its byte state agrees with `S` at its range; the closers need a lemma moving a
  view to segments that agree (under an observation) on its range. Every statement and induction on
  `lty_view` (about 50 lemmas, most of `place_res_view.v` and `place_res_ops.v`, 8000 lines) gains
  `S`. Estimate: 2–4 agent-days.
- Cheaper options need approval: (b) the premise `pctx_unode K2 = false` on the internal
  `unblock_tctx_oplace_res` (excludes the example `union_res_view.v` `unblock_read`; the
  `place_res.v` example keeps working); (c) revert the `PlaceIn` default of `blk_rfn` (printed).

### Stage 4: state, second round (2026-12-27; on `slice-unfold-wip`)

`make -j16 vos` builds. `make -k -j16 vok` fails only in `place_own.v`, `place_puniq.v`,
`place_res_view.v`, `place_res_ops.v` (all examples pass against the `.vos`). Done:
- **`0 < k` of parts seen as arrays (internal choice, replaces the planned threading of `0 < k`
  through the callers):** the node records it: `asarray_node`/`asarray_bnode` have
  `⌜0 < k ∧ arr_split (arr_join k sh w es) = es⌝`, the frame `pctx_obgownb (PAsArray …)` has
  `⌜length xs = k ∧ 0 < k⌝`; so the opening lemmas get it from the node and the closing ones
  from the frame. `ltype_obownb_asarray`, `view_asarray_rfn`, `share_view_asarray` take `0 < k`;
  new `ltype_obownb_asarray_pos`; `lty_wfg_in_asarray` also gives `0 < k`. `lty_rok_rfn` and
  `lty_rok_plug` keep their statements: `lty_rok_arr_join`, `lty_rok_blk_in` (bown_obs.v) treat the
  empty array of a blocked leaf (at a current value). `arr_join_fit` has the `RSBlk` case.
- **D3 (a) final values (not printed: neither these definitions nor the unblock lemmas are in the
  manifest):** `vplace_blk_fin`/`oplace_blk_fin` are `place_rfn_den (blk_rfn …)`;
  `vplace_blk_finb`/`oplace_blk_finb` are `match blk_rfn … with PlaceIn y => λ _, default []
  (pctx_bget K (syn_vbsize y) …) | PlaceProph _ _ fb => fb end` (the recorded bytes; for an owned
  root `pctx_bget (GPOwn false 0 K)`, the box size does not matter). `unblock_tctx_vplace_deep`
  (place_puniq.v) is proved for both cases: the leaf refinement is kept as `blk_rfn …`
  (`place_rfn_brel_eqz`, `place_rfn_bdep` from the leaf); at `PlaceIn`, `hole_agree` gives
  `pctx_bagree` and `pctx_bset_bget_agree` (place_own.v) shows that the write is a no-op.
  `unblock_tctx_oplace` (place_own.v) is the same proof; its last step fails at line 915 (`by
  rewrite Hfb` after `enough`: the goal is the simplified pair form; compare with the vplace
  proof). Other fixes: `blk_rfn_dep` (lpath.v, used by `lty_blk_plain_dep` and the view of a
  blocked leaf), `prfn_pmeta_ublk` (and the hint database `solve_pmeta`, lstate.v/lpath.v;
  `solve_pmeta` still fails at some `UniqBlocked` accesses: use `by rewrite prfn_pmeta_ublk`),
  `solve_lshape` for `RSBlk`, `blk_rfn_wit` at the uses of `place_rfn_wit`, the `PlaceIn` case of
  `uniq_blocked_uniq` (`False`) by `destruct (blk_rfn …) eqn:Hbr` in place_resolve.v and
  place_res_rslv.v, examples `whole_referent.v` (the spec of the give-up is `place_rfn_den
  (blk_rfn …)`) and `pcell_borrows.v` (`pctx_bget` in the `cbn` list).
- **Remaining vok failures:** `place_puniq.v:2212` (the unblock of the whole referent,
  `uniq_blocked_uniq_unblock`: `place_rfn_rel (blk_rfn …)` instead of the `PlaceGhost` equalizer;
  the `PlaceIn` case is `False` there); `place_res_view.v:3076` (`share_view_uniq_leaf_gen`: the
  `llftl_bor_iff` of `uniq_blocked_uniq` at `blk_rfn …` needs a case split, the `PlaceIn` case is a
  borrow of `False`); `place_res_ops.v:4161` (`unblock_tctx_oplace_res`, **open decision below**).

#### Blocked leaves at a current value in views (`unblock_tctx_oplace_res`): orchestrator chose (a); its implementation is open, see "Stage 4: state, third round"

`unblock_tctx_oplace_res` (internal; used by the examples `place_res.v` and `union_res_view.v`)
unblocks a leaf inside the referent of a resolved unique borrow (a view). With D3 (a) its leaf can
be refined by `PlaceIn w` (a phantom: prophecy-independent type, no entry); phantoms reach views
through the printed `lty_res_uniq_cpd` (any compound referent, e.g. a slice with an absorbed
column). The node of the resolved borrow keeps `⟨π, (π ξ).1 = prfn_den (referent at x)⟩`. The
denotation of a box or union above the leaf contains the bytes recorded in the value (`bs`, the
chunks `rc`), overlaid by the masks of prophetic leaves. A `PlaceGhost` leaf masks its range, so
writing its final bytes keeps the denotation (today's proof). A `PlaceIn` leaf has no mask, so the
write of its memory bytes `fbs` keeps the denotation only if the recorded bytes at its range are
`fbs`. In `Owned`/`Uniq` mode this agreement comes from the byte trees (`hole_agree`); the views
do not keep it (`view_own`: only `length bs`; `view_union`/`union_vpin`: no constraint on the
exclusive range `X` of the children). Closing the hole without a byte write (the first closer of
`view_pctx_acc_gen`) needs `pctx_unode K2 = false` or `hole_vsame`, which fails (`lty_blft`,
`lty_vknown` of `UniqBlocked` vs `OfTy`). Options:
- (a) internal: the views keep the agreement (box and union nodes record that the bytes of their
  `PlaceIn` blocked descendants equal the recorded bytes, established from the trees when the view
  is made); a change of `view_own`/`view_union` and their lemmas (estimate 1–2 days). No printed
  change, nothing excluded.
- (b) premise `pctx_unode K2 = false` on `unblock_tctx_oplace_res` (closing without a byte write
  at `PlaceIn`); excludes the existing example `union_res_view.v` `unblock_read` (a `u32` leaf
  below a union in a resolved view): not acceptable without approval.
- (c) D3 (b) for every phantom (a fresh, resolved, reserved variable per sibling also at
  prophecy-independent types, as decision 1 does for the others): `blk_rfn` would then never be
  `PlaceIn` for a reachable state, but its printed default stays, so the lemma still has the case;
  only useful together with reverting the `PlaceIn` default (a change of the approved printed
  `blk_rfn`/`lty_rfn` representation of decision 1).
Recommendation: (a).

### Stage 4: state (first round)

On `slice-unfold-wip` (`make -j16 vos` builds; `make -j16 vok` fails at the callers of
`arr_join_split`, see the last bullet; superseded by the second round above):
- `lpath.v`: `blk_lookup_opt ζm q : option positive` (`blk_lookup` stays, with
  `blk_lookup_opt_Some`, `blk_lookup_opt_eq`); the new printed definition
  `blk_rfn x ζm q := match blk_lookup_opt ζm q with Some ζi => PlaceGhost x ζi | None => PlaceIn
  x end` and `lty_rfn (UniqBlocked _ _) = λ x ζm q, inl (blk_rfn x ζm q)` (D3 (a); a named
  definition, so that the proofs that treat the leaf refinement as an opaque `inl lr` keep working;
  manifest: `@print blk_lookup_opt`, `@print blk_rfn` to add); `lty_rfn_ublk_entry`,
  `lty_rfn_ublk_none`, `blk_rfn_entry`, `blk_lookup_opt_cons_eq`; `lty_rfn_blk_irrel` and
  `fields_rfn_blk_irrel` now take the agreement of `blk_lookup_opt` (internal).
- `ltype.v`: the shape `RSBlk` (`rshape_ok RSBlk r`: a current value or a prophetic leaf with fitting
  bytes), `lty_rshape (UniqBlocked _ _) = RSBlk`, `arr_join k RSBlk w es` (a current value if every
  element is one, otherwise the prophetic join); `prfns_in` moved before `arr_join`.
- `lpath.v` checks (on a /tmp copy): `blk_rfn_wit`, `syn_pindep`, `syn_pindep_indep`,
  `lty_rfn_ublk_none` (now with `syn_pindep 𝔄 = true`), the `UniqBlocked` cases of
  `lty_rfn_blk_irrel`, `lty_rfn_pmeta`, `lty_rfn_lshape`, `lty_blk_plain_dep`; `arr_join_split`.
- **Next: the callers of `arr_join_split`** (its new premise `sh = RSBlk → 0 < k`, see the
  internal choice below): `vok` fails at `bown_obs.v` `arr_join_fit` (the `destruct sh` needs the
  `RSBlk` case: as `RSProph`/`RSIn` by the first element) and at the `AsArrayLty` callers
  `vplace.v:491`, `pctx_tree.v:766`, `pctx_acc.v:2706` (and, not reached by the stopped `vok`,
  `bown_obs.v:325,400`, `pctx_acc.v:2724`, `pctx_tree.v:1049,2551`, `place_res_ops.v:676,1991,
  1998,2004,2206,4025`, `place_res_view.v:185`): each `arr_join_split; [|apply
  lty_rshape_array|…]` gets a third side goal `lty_rshape lt = RSBlk → 0 < k`; give it from
  `lty_wfg` (`lty_wknode (AsArrayLty k …)` is `0 < k`) by adding `0 < k` to those lemmas, or
  from `lty_rshape lt ≠ RSBlk` where the lemma is about a non-leaf. `make -j16 vok` stopped at the
  first errors; rerun it after these.
- Then item 1's remaining sites: `vplace_blk_fin`/`oplace_blk_fin` (printed; the final value
  `place_rfn_den (blk_rfn (pctx_get K _) x.2 (pctx_vpath K))`, D3 (a)'s approved strengthening)
  and `_finb` (internal, the final bytes via `pctx_bget`), `place_res_ops.v`,
  `place_puniq.v`, `place_own.v` (the `blk_lookup` sites listed in the audit).

**Internal choice (decided): blocked leaves of empty arrays.** `arr_split` of an array refinement
of length `0` is `[]` for a current value and for a prophetic leaf alike, so `arr_join` cannot tell
a phantom blocked leaf (`PlaceIn`) of type `[T; 0]` from a real one (`PlaceGhost`).
`arr_join_split` now has the premise `sh = RSBlk → 0 < k` (`arr_join_split_gen` is the old lemma
for the other shapes). Its users are the `AsArrayLty k` nodes, whose `lty_wfg` requires `0 < k`;
the internal lemmas at `AsArrayLty` (`ltype_obownb_asarray`, `view_asarray_rfn`, `lty_rok_rfn`,
`lty_rok_plug`, `pctx_acc_asarray`, the `PAsArray` cases of `ltype_obown_gplug_open`/`_close`,
`ltype_obown_plug_hole`, `view_pctx_*`) get `0 < k` (or `lty_rshape lt ≠ RSBlk`) where they
need it. The alternative, a special case of `blk_rfn` at zero-length arrays, would change the
printed form of D3 (a).

**Internal choice (settled on paper, not implemented): the final bytes without an entry.**
`vplace_blk_finb`/`oplace_blk_finb` (not printed) keep `PlaceGhostB` at the entry case; without
an entry they are the bytes recorded above the hole (`pctx_bget K (syn_vbsize y) x`, `[]` if none
is recorded, and then `pctx_bset` ignores them), and `vplace_blk_fin`/`oplace_blk_fin` are the
current value (`vπ y π`). In the unblock proofs, the blocked leaf at `PlaceIn y` gives `y1 = y` and
a constant byte state (`place_rfn_bdep` at `PlaceIn`), and `hole_agree` (the mask of `PlaceIn` is
empty) gives `pctx_bagree K x B`: writing the tree bytes `B` is a no-op and the recorded bytes are
`B`. `unblock_tctx_oplace_res` (place_res_ops.v, not printed) states its conclusion with
`blk_lookup` and `PlaceGhostB` directly; it gets the same defaults.

#### Decided (user, option (c)): phantom leaves of prophecy-dependent types

The analysis that led to decision 1 above:

D3 (a) refines a blocked leaf without an entry by its current value, `PlaceIn x`, whose denotation
`vπ x` depends on the prophecy variables inside `x` when the leaf type contains a unique borrow
(`proph_indep` fails, e.g. `UniqBlocked (&mut u64) α`). This breaks the printed rule
`tctx_drop_vplace_uniq` (place_resolve.v, "give up a unique-borrow place, no step (blocked or
prophecy-independent leaves)"): its premise `lty_blk_plain lt` is `True` at every `UniqBlocked`
leaf, and its proof pre-resolves the borrow's variable to `prfn_den (lty_rfn lt …)`, which needs
the denotation to depend only on the reserved variables (`lty_blk_plain_dep`). For a phantom leaf
of a prophecy-dependent type it depends on the variable of the nested borrow inside its value,
which is locked in the leaf's inheritance (not reserved, not owned): the lemma is false, and the
rule cannot be proved for such places. With entries only (today) the denotation is the reborrow's
variable, which is reserved. The audit item "D3 (a) is a vacuous strengthening" holds for the
unblock rules but not for this rule.

Options:
- **(a) Phantoms only at prophecy-independent leaf types.** The absorb and the column freeze
  require `proph_indep` of the types of the leaves they make blocked (`OfTy ty ⊑ᵇ UniqBlocked ty
  κ` only for prophecy-independent `ty`); the interpretation of a blocked leaf refined by a current
  value records that its denotation is constant (internal: the `PlaceIn` case of the pure facts of
  `uniq_blocked_owned_b`, today `place_rfn_bpin … = True`); the proof of
  `tctx_drop_vplace_uniq` takes the dependency of these leaves from the body, inside the
  pre-resolution callback. No printed statement changes. Excludes (for now) column borrows of a
  whole field whose type contains a unique borrow: `a: &mut [(&mut u64, u64)]`, `let r = &mut
  a[i].0;` (type `&mut &mut u64`). Reborrows through such a field (`&mut *a[i].0`, stage 8, whose
  blocked leaves are at the referent type `u64`) are not affected. A later variant of the absorb
  in the style of D3 (b) (a fresh variable per sibling, resolved at once to its value and
  reserved) could add them.
- (b) `lty_blk_plain (UniqBlocked (ty: type 𝔅) _) = proph_indep 𝔅`: a printed weakening of
  `tctx_drop_vplace_uniq`, which then excludes today's programs that give up a borrow while a
  blocked leaf of a prophecy-dependent type is inside its referent (e.g. `fn f(x: &mut (&mut u64,
  u64)) -> &mut &mut u64 { &mut x.0 }`). Not recommended.
- (c) D3 (b) instead of D3 (a) for all phantoms (a fresh, resolved and reserved variable per
  sibling): no printed change and no exclusion, at the cost of the heavier specifications of M§3.1.1
  (b), a variable per element in every column operation, and the reserved lists of the enclosing
  borrows growing with the length.

Recommendation: **(a)**. It keeps every existing statement, and the excluded programs (whole-field
column borrows of `&mut`-typed fields of slice elements) are rare; (c) remains possible for them
later.

### PEIndex: bounds check (user decision (b), 2026-12-27; to do before stage 5)

Add MiniRust's out-of-bounds check (`@minirust` lang/step/expressions.md L301–327 at 063d7841)
to `PEIndex` (`place_expr.v`): the place program reads the element count, from the metadata of
the slice pointer (as `PESubR` reads it at the flag `true`) or from the static count of an
array, and is stuck if `index ≥ count` (the index is a `usize`, so `index < 0` cannot happen; say
so in the comment). Then remove the deviation bullet "Index places" from
`design_docs/minirust-ops.md` and the deviation note in the `PEIndex` comment, and describe it as
faithful. The focus rules then need the length at the hole (premises/positions as required);
record which positions lose the focus (e.g. below steps that drop the metadata). These are new
rules; if an EXISTING printed statement must change, stop and report.

**Done (2026-12-28; clean `make -j16 vos && make -j16 vok`; no existing printed statement changed):**
- `place_expr.v`: the program of `PEIndex px sz q` (not at `EndLength`) is `pe_then (pe_place_p q)
  (index_ptr (Proj 0 "a") px sz)`, `index_ptr v px sz := let: "f" := v in if: px_cnt px < MetaOp "f"
  then ThinPtrOp "f" +ₗ px_expr px sz else stuck_term` (the same for `pe_place_a` and `pe_place_p`);
  `pe_wp` of `PEIndex` at the flag `true` of `q`, with `⌜∃ n, pm = PMLen n ∧ px_len px 0 < n⌝`;
  `index_ptr_then_closed`; the comment says faithful (the remaining deviation: `OffsetOp`, not
  `ptr_offset_inbounds`, as `PESubR`). `design_docs/minirust-ops.md`, bullet "Index places", updated.
- `lpath.v`: `pctx_mflag (PSliceAt _ px _ _) b = negb (px_end px)` (the slice place is evaluated with
  its metadata), `pctx_mokb (PSliceAt _ px _ K) c b` also requires `c = true`, `index_ctx` and the
  `PSliceAt` case of `pctx_ctx`; the lemmas on them (`pctx_mok_mono`, `pctx_mokb_flag`,
  `pctx_mflag_mok`, `pctx_mflag_thin`, `pctx_mok_sized`, `pctx_mflag_sized`, `pctx_ctx_eq`,
  `pctx_mok_app_l`).
- `lty_wf.v`: `lty_wknode s (SliceAtLty _ px _)` also has `wp_meta s = true` (the program has the
  metadata of the slice at the focus); `pctx_mok_of_wfg`, `pctx_nend_of_wfg`, `pctx_pclosed_of_wfg`.
- `pctx_acc.v` (`pctx_bptrs_pe_wp`), `pctx_tree.v` (`pctx_obgown_pe_wp_gen`), `place_pshr.v`
  (`pctx_sguards_pe_wp`): the `PSliceAt` cases give the metadata `PMLen (length x)` of the slice and the
  bound from `pctx_in`.
- The focus rules (`type_vplace_slice_focus_{path,const}_instr`, `type_vplace_asslice_focus_{path,const}_instr`,
  `type_vplace_slice_focus_blk_{path,const}_instr`, `type_vplace_asslice_focus_blk_{path,const}_instr`, and
  the `ghost_*` forms) have the new premise `wp_meta (pctx_pos K) = true` (before the liveness premise;
  `lty_wfg_slice_focus` takes it); every example proves it by `done`. **Positions that lose the focus:**
  those where the program has no metadata of the slice; at a slice-typed hole every position reached
  in practice has it (the referent or pointee of a pointer, a struct tail there, a part of a split slice
  place, the slice place of an array), so no example and no Rust program loses the focus.

**Findings for the implementation (analysis, 2026-12-28; implemented as above):** today `pe_place_a`/`pe_place_p`
of `PEIndex px sz q` compute the address from `pe_place_a q` (no metadata) and `pe_wp` of `PEIndex` is
`pe_wp false E q (λ l _, ⌜px_ok px⌝ ∗ Φ (l +ₗ px_len px 0 * sz) PMThin)`. The check reads the count from
`pe_place_p q` (as `PESubR` does at `m || px_end px`), so `pe_wp` of `PEIndex` becomes `pe_wp true E q (λ l
pm, ⌜px_ok px⌝ ∗ ⌜∃ n, pm = PMLen n ∧ px_len px 0 < n⌝ ∗ Φ …)` and the program gets a comparison that is
stuck when it fails (`index < count`; the index is a `usize`, so `index < 0` cannot happen). The
metadata at `m = true` is available at every position where a focus is typed: the whole referent of
`&mut [T]` / `Box<[T]>` (the fat pointer), a struct tail there (`PETail`/`PEField` at `MKLen`), a part
of a split slice place (`PESubL`/`PESubR` give `PMLen`), and the slice place of an array (`PEUnsize n`
gives `PMLen n`). The proof work is in `place_expr.v` (`pe_wp_mono`, the syntactic lemmas, the
`PEIndex` case of the soundness of `pe_wp`) and in the `PSliceAt` cases of the place-expression lemmas
of the contexts (`pctx_vexpr`/`pctx_vptr` with `pe_wp true` at the hole of the slice; the length comes
from `pctx_in` of `PSliceAt`, `px_len px 0 < length`). The focus rules already have `i < length` as a
precondition, so no rule should need a new premise; check that every `PSliceAt` access lemma can give
the metadata of the slice (`pe_wp true`) from its context.

### Stage 4: audit of the change sites (order of work)

Order of work (each step to a clean `vos` + `vok` before the next):
1. **D3 (a)**, `lpath.v`: a lookup with a default, `blk_lookup_opt ζm q : option positive`
   (`blk_lookup` stays for the existing uses), and `lty_rfn (UniqBlocked _ _) x ζm q =
   match blk_lookup_opt ζm q with Some ζi => inl (PlaceGhost x ζi) | None => inl (PlaceIn x)
   end`. `lty_rshape (UniqBlocked _ _)` becomes the new shape (`RSBlk`: `PlaceIn` or a prophetic
   leaf with fitting bytes); the lemmas on `lty_rshape` (`lty_rfn_rshape_in`, lpath.v:430, the
   `rshape_ok_fit` users) gain the case. Sites of `blk_lookup`: lpath.v (7), vplace.v (4:
   `vplace_blk_fin`, `oplace_blk_fin`, `_finb`), place_res_ops.v (4), place_puniq.v (2),
   place_own.v (1); proofs that compute the refinement of a blocked leaf to `PlaceGhost`
   (`PlaceGhost ` occurs in place_res_ops.v 18 times, place_puniq.v 8, lstate.v 6, uniq_util.v
   2, place_own.v 2): with an entry at the path (every existing producer conses one, audit item
   D3 above) the old computation holds by a rewriting lemma `lty_rfn_ublk_entry` (`blk_lookup_opt
   ζm q = Some ζi → …`); the borrow rules give that fact from the entry they cons.
   **Open point (internal, decide in stage 4):** `vplace_blk_finb`/`oplace_blk_finb` at a path
   without an entry. The final value defaults to the current value (approved), but the final
   bytes are not a function of the value (padding); the unblock conclusions quantify the bytes
   (`∀ fb, syn_sbytes … fb → …` in the examples) — check whether the conclusions can keep
   `PlaceGhostB` at the entry case only and take the memory's bytes otherwise (no printed change
   beyond the approved vacuous strengthening), else report.
2. **D4**: the absorb's filter of the blocking map, `ζm' = filter (λ e, ¬ sibling_path e.1)
   ζm` (M§3.1.2), with `fcode_suffix_ne`.
3. **Column unblock** (both modes, M§3.4 rule 6), as `unblock_tctx_vplace_deep` for all elements
   (`ltype_owned_bytes_unblock_gen` does it for `ArrayLty`); `scunblk_slice` for `ShrBlocked`
   columns is stage 5.
4. **D6 (a) fact** in the `SliceLty` node (at most one prophetic element per blocked position),
   checked by absorb.
5. **Absorb (blocking)**, M§3.4 rule 3: `SliceAtLty lt px lt' → SliceLty lt'` for `lt ⊑ᵇ lt'`;
   the phantom siblings from `uniq_blocked_root_intro` (uniq_util.v). Then drop the stage-3
   premise `∀ e mm, lty_ncol lte e mm = 0` of the focus (mint the `lty_ncol lt` receipts of the
   copy with the `Skip`s) and revisit `lty_excl (SliceAtLty …)` (the blocked columns of the
   other elements have exclusive bytes).
6. **Column freeze** (E10).
7. Examples: the running example of M§3 (`&mut a[i].0`, `a[k].1 += 1`, `&mut a[j].1`, swap),
   nested `a[i].0.x`/`a[j].0.y`, j1.

### Stage 3: last round (done)

- `place_res_ops.v`: the `PSliceAt` cases of `pctx_rfn_ext`, `view_pctx_acc_gen`,
  `view_pctx_valid_pure`, `pctx_rfn_den_unblock`; helpers `big_sepL_insert_triv` and
  `sliceat_node_acc` (the focused element of a `sliceat_node` at an `imap` refinement and the
  node rebuilt with another focused element at `<[k := y']> xs`, the other elements weakened).
- `place_res_view.v`: `sliceat_node_rfn`, `sliceat_bnode_rfn`, `lty_wfg_in_sliceat` (inside a
  referent the focused element has the folded type of the others, from `lty_uknode`),
  `share_view_sliceat` (the share view of a focused slice place, element-wise as
  `share_view_slice`), the `SliceAtLty` cases of `lty_view_depth_mono`, `lty_view_guard_proph`,
  `share_view_sshape_nil_gen`, `lty_share_view_gen`. **Cases of a new constructor (internal):**
  `lty_vsize (SliceAtLty _ _ _) = syn_vbsize x` (as `SliceLty`); printed `lty_sbl (SliceAtLty
  lt1 _ lt2) = lty_sbl lt1 ⊓ lty_sbl lt2` (as `ConcatLty`; the focused element may hold
  shared-blocked leaves).
- `place_fat.v`, `place_puniq.v`, `place_proj_rules.v`: the `PSliceAt`/`SliceAtLty` cases.
- `slice_focus_place.v`: the focus at the slice place of an array (new items):
  `type_vplace_asslice_focus_path_instr`, `type_vplace_asslice_focus_const_instr`,
  `type_vplace_asslice_unfocus_instr` (and `ghost_*`), at `AsSliceLty n ty (pctx_plug Ks
  (SliceLty lte))` at any hole, by `vhole_conv_asslice` (no `Sized` premise: the array gives it).
- `examples/slice_focus.v` (new; `!assumptions` lines in setup.txt): `incr_snd` (`b[k].1 += 1` at
  a run-time `k` in a `Box<[(u64, u64)]>`) and `incr_snd_uniq` (the same in the referent of a
  `&mut [(u64, u64)]`, `Uniq` mode): the elements unfolded, the element `k` focused, its field
  read and written at the place `PEIndex`, unfocused, folded back.
- Manifest: `@check` entries for the focus/unfocus rules (slice-typed hole and slice place of an
  array); the `place_expr` description names `Index`.

Typical `PSliceAt` case: as `PElem`/`PConcatR` with the hole at `nth (px_len px 0) xs w` (helpers in `lpath.v`,
`bmask_plug.v`, `pctx_tree.v`, `pctx_acc.v`, `place_res_ops.v` `sliceat_node_at`), `imap_ext` +
`case_decide` for refinements, `elems_bnode_focus` for the node, `elems_tree_*` for the trees,
`big_sepL2_insert_triv_l`/`_r` for the siblings after a change of the hole,
`ltype_bown_owned_depth_mono` for the siblings when the depth grows. When a `decide` sits under
the `λ j` of an element child, `cbn beta` first; `destruct (decide (k = k))` rather than
`rewrite decide_True`. Pitfall: `sed -i` on all `.v` files rewrites their timestamps (a full
rebuild follows); edit only the files that change.

Stage 3 per the staged plan (`SliceAtLty`, `PSliceAt`, `PEIndex`, focus, unfocus), see
"Stage 3: plan" below once started. The optional split-part version of the element-wise rules
(at the hole of concatenation steps `Ks`: `rfn_conv` through `ConcatLty`, `Forall2` on
`prfn_list`) is not done; a part of a split slice place is converted after the join.
