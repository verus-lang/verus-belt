# Slice leftovers (slice-leftovers): handover

Branch `slice-leftovers` (from `origin/main` 0a654e83). Implements the remaining items of
`design_docs/slice-followup-handover.md` ("Next") and of `design_docs/slice-unfold-handover.md`
("Follow-up", items 3–7), with bounded skips (`max_usize`) for per-element costs. Paths are
relative to `src/lambda_verus/typing/`.

## 1. Clean-up: one name `pctx_cfat` (done)

Two definitions had the name `pctx_cfat`: the flag of the hole of `vroot_bacc_cpd_fat`
(place_read.v: `if pctx_uend K is Some _ then true else pctx_vfat K`) and the tail-path predicate
of slice_unblock_own.v (printed, named by its manifest description). The one of place_read.v is
renamed `pctx_uvfat` (with `pctx_falign_uvfat`, `pctx_uvfat_falign` in place_share_comp.v); the
qualified uses `place_read.pctx_cfat` are gone. Internal (not printed). Clean `make -j16 vos &&
make -j16 vok`.

## 2. The zero-sized-element gap (done)

The per-element rules of slice-followup had the premise `0 < syn_bsize 𝔄`, because the length
bound came from the byte range of the slice (`max_usize_len`). Now it comes from the metadata of
the slice, a `usize`:
- place_ghost.v: `max_usize_slice_len : pm_valid (PMLen (length ys)) → length ys ≤ max_usize`
  replaces `max_usize_len`.
- place_puniq.v: `pctx_ptrs_uend_pm_valid` and `pctx_vbptrs_uend_pm_valid` moved here from
  place_raw.v; new `pctx_vbptrs_vrmeta_valid` (the metadata of the referent of the root pointer is
  valid: it is kept by `pctx_vbptrs` for a root box or unique borrow, thin otherwise) and
  `pctx_vbptrs_hole_pm_valid` (the metadata of the hole is valid when `is_Some (pctx_uend K) ∨
  pctx_ltail K = true`: the cell of the innermost unique borrow, or the root metadata along the
  tail path).
- place_slice_uniq.v: `vplace_conv_genmWIPX` gets the hypothesis `is_Some (pctx_uend K) ∨
  pctx_ltail K = true → pm_valid (syn_pmeta (pctx_get K x))`, proved in
  `vplace_ghost_change_genmWIPX` from the pointer cells of the access.
- The conversions use it (`Hpmv`); `share_absorb_case` takes the metadata fact. All the
  per-element rules have one of the two disjuncts as a premise already.
- **Printed changes (pure weakenings):** the premise `0 < syn_bsize 𝔄` is removed from
  `type_vplace_slice_share_absorb_gen_instr`, `type_vplace_slice_share_absorb_sumany_gen_instr`,
  `type_vplace_slice_uniq_unfold_instr`, `type_vplace_slice_uniq_unfold_own_instr`,
  `type_vplace_slice_uniq_absorb_instr`, `type_vplace_slice_uniq_share_absorb_instr`; the comment
  of `max_usize` changed. The examples lose their `M_bsize_pos` lemmas and the `syn_bsize`
  bullets.
- Clean `make -j16 vos && make -k -j16 vok`.

## 3a. Shared columns through `UniqLty` in `Owned` mode (`Box<[(&mut T, U)]>`) (done)

slice_uniq_share.v:
- `uniq_node_share` generalized to a backend `bk` and a mode `m` (`£(m + (1 + d))`: the laters
  of the body stripped first); `slice_uniq_share_bconv` to a mode `m` (credits `£(m + (1 + d))`
  per element); the `Uniq` callers at `0`.
- `vplace_conv_slice_uniq_share_absorb_own` (`vplace_conv_genmWIPX` at `pctx_ltail K`, bk `[]`,
  one package per element for `£(m + (1 + dh))`, the byte tree kept: `hole_cond_same`),
  `ghost_vplace_slice_uniq_share_absorb_own`; **new rule** (new item)
  `type_vplace_slice_uniq_share_absorb_own_instr` (premises as the `Uniq` rule with `pctx_hnsl K`
  and `pctx_ltail K = true` for `is_Some (pctx_uend K)`; instruction `skips max_usize (Seq Skip
  Skip)`).
- **Choice (recorded):** the column unblock in `Owned m` mode strips the `m` laters of the bodies
  of all the elements' borrows at once: `lgopen m E P Z := ∃ A, ▷^m A ∗ (A -∗ gopen E P Z)`
  (internal; `lgopen_mono`, `lgopen_intro`, `lgopen_sep`, `lgopen_run` with `£m` and `£1`), so the
  rule stays an `unblock_tctx` rule (no `Skip`s): the credits `£(pctx_vacc_cred K D) ∗ £(mh + 1)`
  come from the one receipt of the shared column's batch.
- `uniq_node_shr_unblock_open`, `elem_uniq_shr_unblock_open`, `elems_uniq_shr_unblock_open`,
  `slice_uniq_shr_unblock_bown` generalized to `bk m` with `lgopen`, at the same byte tree (the
  node keeps the tree of its pointer); `obown_plug_fields_lgopen` (an opening at a struct-field
  position, same tree and depths); the `Uniq` rule `unblock_tctx_vplace_slice_ushr` uses them at
  `[] 0` (`£0`).
- **New rule** (new item) `unblock_tctx_vplace_slice_ushr_own`: after `α`, `SliceLty (pctx_plug Kf
  (UniqLty (ShrBlocked (OfTy ty) α) β))` to `SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))` at
  `pctx_box_tail K = true`; premises `pctx_fields Kf`, `pctx_hnsl K`, `pctx_lft K` and `β` alive,
  `Sized 𝔄` (Rust requires it for slice elements); spec `x' = x` (the access `vroot_xbacc_gen`,
  closed with `ob = None` at the same tree).
- examples/slice_uniq_share_col_own.v (new): `sum_box_col` (`'γ: { let x = &*b[i].0; let y =
  &*b[j].0; s = *x + *y; } b[k].1 = s; s` for `b: &mut Box<[(&mut u64, u64)]>`; RustHorn's
  specification on the slice in the box). Manifest `@check` of both rules; setup `!assumptions …
  sum_box_col_type`, the module in `!require-only`.

## 4a. The unblock of a shared column of non-`Copy` leaves at a local lifetime (done, example only)

The stage-5 leftover "expected to work as is" holds: no new rule. examples/slice_share.v:
`get_set_box` (`fn get_set_box<'a>(v: &'a mut [(Box<u64>, u64)], i: usize, j: usize) -> u64 { let y
= { let x = &v[i].0; **x }; v[j].1 = y; y }`): the box `v[i].0` shared at a local lifetime `β`,
the share-absorb of a non-`Copy` leaf (`type_vplace_slice_share_absorb_gen_instr`, `skips
max_usize`), `**x` read through the shared box (`x` as a place, the box unfolded and folded back),
`x` dropped, at the end of `β` the compound unblock (`unblock_tctx_vplace_slice_comp` with
`scunblk_slice`, the box leaf by `cunblk_shr`), `v[j].1` written; RustHorn's specification. Note
for such examples: the transformer of the read through `x` mentions `β` (`pctx_get (PShr β _)`),
so it is closed by `simpl; reflexivity`. setup `!assumptions … get_set_box_type`.

## Closing (2026-12-30)

Closed on the state above (the remaining items are larger than a round each). `make clean`, then
`make -j16 vos`, `make -j16 vok` and `make -j16`: no errors, no "Solve Obligations tactic returned
error"; no `Admitted`/`admit` in the sources. `make interface-axioms`: `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (364 checked theorems); every
`!assumptions` module is in `!require-only`. `tools/interface/closure_check.py`: 0 missing. The
regenerated interface is committed.

Item-by-item diff of `design_docs/interface.md` against `origin/main` (0a654e83): 2 new items
(`type_vplace_slice_uniq_share_absorb_own_instr`, `unblock_tctx_vplace_slice_ushr_own`), 0 removed,
7 changed: the six rules that lose the premise `0 < syn_bsize 𝔄` (pure weakenings) and the
description of `max_usize` (its definition unchanged). Nothing needs approval.

## Printed changes against `origin/main` (0a654e83), final classification

| items | change | class |
|---|---|---|
| `type_vplace_slice_share_absorb_gen_instr`, `type_vplace_slice_share_absorb_sumany_gen_instr`, `type_vplace_slice_uniq_unfold_instr`, `type_vplace_slice_uniq_unfold_own_instr`, `type_vplace_slice_uniq_absorb_instr`, `type_vplace_slice_uniq_share_absorb_instr` | premise `0 < syn_bsize 𝔄` removed | pure weakening |
| `max_usize` | manifest description and source comment only (the bound from the metadata); definition unchanged | no change of meaning |
| `type_vplace_slice_uniq_share_absorb_own_instr`, `unblock_tctx_vplace_slice_ushr_own` | new rules (the shared column through `UniqLty` in `Owned` mode) | new items |
| `sum_box_col_type` (examples/slice_uniq_share_col_own.v) | new example | new item |
| `get_set_box_type` (examples/slice_share.v) | new example | new item |

## Remaining items (not done on this branch)

3. Stage-C rest: prophecy-dependent `&mut` referents (`syn_pindep 𝔇 = false`, the D3 (b)
   phantom at a default variable); such programs use the focus form.
4. The stage-4/5/6/7/2 leftovers of `design_docs/slice-unfold-handover.md` ("Follow-up", items
   3–7), less the non-`Copy` shared column (done on slice-followup) and the local-lifetime unblock
   of such a column (4a): the D3 (b) freeze; arrays that are struct fields (`&mut s.a[i].0`, the
   backend fact `pctx_xseen K = false → bk = []`, 400–700 lines); the `Owned`-mode column unblock
   at the slice place of an array (`Box<[T; n]>`); the column unblock at a split part in `Owned`
   mode below a unique borrow without a box; the `Owned`-mode compound unblock of a shared column
   at a slice-typed hole (`Box<[T]>`); an example of a split/sub-slice of a slice with a shared
   column; the tail/`AsSliceLty` forms of the `pctx_cpos` unblock; the `Owned`-mode form of
   `unblock_tctx_vplace_slice_col_sumany`; the split-part version of the element-wise rules
   (optional); the `Owned`-mode column unblock of `UniqLty (UniqBlocked ty α) β` columns (the
   analogue of 3a for reborrows, `Box<[(&mut T, U)]>` with `'γ: { let r = &mut *b[i].0; … }`).
5. Stage 9 column forms (`design_docs/slice-followup-handover.md`, "Stage 9 column forms:
   analysis").

## Round 2 (branch `slice-leftovers-2`, from `origin/main` b31fd389)

User direction (2026-12-30): finish all the remaining items, including stage 9, prioritizing those
that unblock a concrete Rust program (the example first); per-element costs by bounded skips.

### R2.1 The reborrow column in `Owned` mode (`Box<[(&mut T, U)]>`) (done)

The analogue of 3a for reborrows (item 4, last point). Clean `make -j16 vos && make -j16 vok`.
- slice_uniq_absorb.v: `uniq_node_phantom` and `slice_uniq_absorb_bconv` generalized to a backend
  `bk` and a mode `m` (`£(m + 1)` per element: the laters of the body, then the later credit of the
  rebody); the `Uniq` caller at `0`. `vplace_conv_slice_uniq_absorb_own` (`vplace_conv_genmWIPX` at
  `pctx_ltail K`, `c' = max_usize` packages, the byte tree kept: `hole_cond_same`),
  `ghost_vplace_slice_uniq_absorb_own`; **new rule** (new item)
  `type_vplace_slice_uniq_absorb_own_instr` (premises as the `Uniq` rule with `pctx_hnsl K` and
  `pctx_ltail K = true` for `is_Some (pctx_uend K)`; instruction `skips max_usize (Seq Skip Skip)`).
- slice_uniq_unblock.v: `lgopen` and its laws moved here from slice_uniq_share.v (no change);
  `uniq_node_unblock_open`, `obown_plug_fields_gopen`, `elem_uniq_unblock_open`,
  `elems_uniq_unblock_open`, `slice_uniq_unblock_bown` generalized to `bk m` with `lgopen`, and they
  now keep the byte tree (the node keeps the tree of its pointer; the `∃ tπ'` of their conclusions
  is the old tree); the `Uniq` rule uses them at `[] 0` (`£0`). New internal lemmas
  `pctx_ne_nmm_dlev` (`pctx_ne K e mm + pctx_nmm K e mm = e + mm + pctx_dlev K`),
  `pctx_dlev_vne_vnmm` (`pctx_dlev K ≤ pctx_vne K + pctx_vnmm K + 1`), `prfn_bmask_slice_ucol` (the
  masks of the elements do not change: those of unique-borrow nodes are empty).
- **New rule** (new item) `unblock_tctx_vplace_slice_ucol_own`: the column unblock of
  `unblock_tctx_vplace_slice_ucol` at `pctx_box_tail K = true`, same spec; premises `pctx_fields
  Kf`, `pctx_hnsl K`, `pctx_lft K ⊓ ty_lft ty` and `β` alive, `Sized 𝔄` (Rust requires it for slice
  elements).
- **Choice (recorded):** receipts of the `Owned` unblock. The column batch `S (pctx_vne K +
  pctx_vnmm K + 1)` pays: one receipt for the credits (access, `£mh` for the laters of the mode, the
  later of the openings, the later of the equalizers), one for the credits of the share of the new
  values (and one level of depth), and `pctx_vne K + pctx_vnmm K` for the new depth of the root
  (the referents may be deeper after the reborrow; `pctx_dlev_vne_vnmm`). No `Skip`s.
- examples/slice_uniq_reborrow_col_own.v (new): `set_ref_box_col` (`fn set_ref_box_col<'a, 'b>(b:
  &'a mut Box<[(&'b mut u64, u64)]>, i: usize, v: u64) { 'γ: { let r = &mut *b[i].0; *r = v; } }`):
  the borrows unfolded, `b[i]` focused, `*b[i].0` reborrowed at `γ`, the absorb in `Owned` mode,
  `*r` written, `r` resolved, at `†γ` the column unblock in `Owned` mode, the borrows folded, `b`
  given up; RustHorn's specification on the slice in the box. Manifest `@check` of both rules;
  setup `!assumptions … set_ref_box_col_type`, the module in `!require-only`.

### R2.2 The compound unblock of a shared column at the slice-typed hole in a box (done, example only)

The item "the `Owned`-mode compound unblock of a shared column at a slice-typed hole (`Box<[T]>`)"
needs no new rule below a unique borrow: `unblock_tctx_vplace_slice_comp` (`pctx_ulfts K ≠ []`,
`pctx_hnsl K`) applies at `K = PUniq α (POwn 0 PHole)`. examples/slice_share_box_col.v (new):
`get_set_inbox` (`fn get_set_inbox(b: &mut Box<[(u64, u64)]>, i: usize, j: usize) -> u64 { let y =
{ let x = &b[i].0; *x }; b[j].0 = y; y }`): the share-absorb in `Owned` mode
(`type_vplace_slice_share_absorb_instr` at `pctx_ltail`), at the end of the local lifetime the
compound unblock (`scunblk_slice`), `b[j].0` written, `b` given up; RustHorn's specification. setup
`!assumptions … get_set_inbox_type`, the module in `!require-only`. Clean `make -j16 vos && make
-j16 vok`. Not checked (recorded): the same for a box that is not below a unique borrow
(`pctx_ulfts K = []`, a `Box<[T]>` value), whose compound unblock goes through the owned-place
rules.

### R2.3 A split of a slice with a shared column (done, example only)

examples/slice_split_shared.v (new): `sum_last` (`fn sum_last<'a>(a: &'a mut [(u64, u64)], i: usize)
-> u64 { let x = &a[i].0; let [.., (_, y)] = *a else { unreachable!() }; ( *x ).wrapping_add(y) }`;
Rust accepts the pattern while `a[i].0` is shared): the share-absorb, the split at `EndLength 1`
with the shared column (`type_vplace_slice_split_blk_end_instr`, `skips 1`: `lty_ncol` of the
shared column is `shr_num_receipts 1 = 1`), the last part as an array and back
(`type_vplace_slice_subslice_to_array_blk_instr`, `type_vplace_slice_array_to_subslice_blk_instr`),
the join, `a` given up, `*x` read; RustHorn's specification. No new rule. setup `!assumptions …
sum_last_type`, the module in `!require-only`. Clean `make -j16 vos && make -j16 vok`.

### R2.4 The column unblock at the slice place of an array in a box, in `Owned` mode (`Box<[T; n]>`) (done)

Clean `make -j16 vos && make -j16 vok` (the rule file also as `.vo`).
- slice_unblock_arr_own.v (new): **new printed definition** `vplace_acol_finb` (as `vplace_col_finb`,
  for the elements `array_to_list (pctx_get K x.1)` at the paths `fcode j ++ fcode 0 ++ pctx_vpath
  K`, the bytes recorded for the array `pctx_bget K (n * syn_bsize 𝔄)`); internal
  `prfn_bmask_asslice` (the mask of the refinement of `AsSliceLty n aty (SliceLty X)` is that of the
  slice refinement of its elements, `prfn_bmask_array`), `ltype_bown_nonleaf_any`.
- **New rule** (new item) `unblock_tctx_vplace_asslice_col_own`: after `κ`, `AsSliceLty n aty
  (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))` to `AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy
  ty)))` at `pctx_box_tail K = true`; premises `pctx_fields Ke`, `pctx_hnsl K`, `pctx_lft K ⊓ ty_lft
  ty` alive, `Sized 𝔄`, `Sized 𝔇` (as `unblock_tctx_vplace_slice_col_own`); spec: the elements of
  the array at `zip_with (pctx_set Ke) (array_to_list (pctx_get K x.1)) xs` (`parray_set`), the
  bytes recorded in the box at `vplace_acol_finb K Ke x π`, each `xs !! j` at the denotation of the
  refinement of the blocked leaf. The proof is that of `unblock_tctx_vplace_slice_col_own` on the
  node of the slice place of the array (`ltype_obown_asslice_sshape`: the same tree, with the
  padding of the array layout), the masks converted by `prfn_bmask_asslice`.
- examples/slice_unblock_arr_box.v (new): `set_fst_boxarr` (`fn set_fst_boxarr<'a>(b: &'a mut
  Box<[(u64, u64); 4]>, i: usize, v: u64) { 'β: { let r = &mut b[i].0; *r = v; } }`): the array
  unfolded, the absorb in `Owned` mode (`type_vplace_asslice_absorb_instr` at `pctx_ltail`), at
  `†β` the new unblock, the array folded, `b` given up; RustHorn's specification on the array in the
  box. Manifest `@check unblock_tctx_vplace_asslice_col_own`, `@print vplace_acol_finb`; setup
  `!assumptions … set_fst_boxarr_type`, the module in `!require-only`.

### Closing of round 2 (2026-12-31)

Closed on the state above (context budget). `make clean`, then `make -j16 vos`, `make -j16 vok`
and `make -j16`: no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in
the sources. `make interface-axioms`: `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (368 checked theorems); every `!assumptions` module is in `!require-only`. `tools/interface/closure_check.py`: 0 missing.
The regenerated interface is committed.

Item-by-item diff of `design_docs/interface.md` against `origin/main` (b31fd389): 4 new items (`type_vplace_slice_uniq_absorb_own_instr`, `unblock_tctx_vplace_slice_ucol_own`, `unblock_tctx_vplace_asslice_col_own`, `vplace_acol_finb`), 0 removed, 0 changed (statements; source locations of items in the edited files may move). The four examples are new `!assumptions` entries. Nothing needs approval.

#### Printed changes against `origin/main` (b31fd389), final classification

| items | change | class |
|---|---|---|
| `type_vplace_slice_uniq_absorb_own_instr`, `unblock_tctx_vplace_slice_ucol_own` | new rules (the reborrow column in `Owned` mode) | new items |
| `unblock_tctx_vplace_asslice_col_own` | new rule (the column unblock at the slice place of an array in a box, `Owned` mode) | new item |
| `vplace_acol_finb` | new printed definition | new item |
| `set_ref_box_col_type`, `get_set_inbox_type`, `sum_last_type`, `set_fst_boxarr_type` | new examples | new items |

No existing printed statement changed.

#### Remaining items (not done on `slice-leftovers-2`)

1. Stage-C rest: prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`,
   e.g. `&mut [(&mut &mut T, U)]`: the D3 (b) phantom at a default variable); such programs use the
   focus form.
2. The D3 (b) freeze (a column of prophecy-dependent leaves; plan in
   `design_docs/slice-unfold-handover.md`, "Freeze of a column of prophecy-dependent leaves",
   500–800 lines); such joins use P3 signatures.
3. Arrays that are struct fields (`&mut s.a[i].0`; the backend fact `pctx_xseen K = false → bk =
   []`, plan in `design_docs/slice-unfold-handover.md`, 400–700 lines).
4. `Owned` unblocks still open: the column unblock at a split part in `Owned` mode below a unique
   borrow without a box (avoidable by joining first); the `Owned` form of
   `unblock_tctx_vplace_slice_col_sumany` (`Box<[(Option<…>, …)]>`: in the region of the element the
   bytes of the enum change, so it needs the byte machinery of `slice_unblock_own.v`
   (`vplace_col_finb`, `col_unblock_bytes`) at a `SumAnyLty` column; below a box in the payload the
   bytes do not change, as `unblock_tctx_vplace_slice_col_cpos_own`); the compound unblock of a
   shared column in a box value that is not below a unique borrow (`pctx_ulfts K = []`; not
   checked, see R2.2).
5. The tail/`AsSliceLty` forms of the `pctx_cpos` unblock (if a program needs them).
6. The split-part version of the element-wise rules (optional).
7. Stage 9 column forms (`design_docs/slice-followup-handover.md`, "Stage 9 column forms:
   analysis"): the exact-mask and field-focused column unfolds of unions, the column fold, u1 (the
   absorb through a union field, with the counting-storage exchange), r6, `slty_excl` (M§4.4),
   `lty_excl` of `SumAnyLty`.

## Round 3 (branch `slice-leftovers-3`, from `origin/main` 0a9437c5)

User direction (2026-12-30): finish all the remaining items of round 2, including stage 9, before
the next queue item; the Rust example first for each; per-element costs by bounded skips.

### R3.1 Boxes in the elements of the slice place of an array (`&mut [(Box<u64>, u64); n]`) (done)

The `AsSliceLty` form of the `pctx_cpos` unblock (item 5, first half), and the column box
unfold/fold that it needs at the slice place of an array. Clean `make -j16 vos && make -j16 vok`.
- slice_box_arr.v (new): `vhole_convh_asslice_rfn` (`vhole_conv_asslice_rfn` in the form of
  `vhole_convh`: the `Owned` case at the mode of the hole), `ghost_vplace_asslice_elem_convU`,
  `type_vplace_asslice_elem_convU_instr` (internal; as the slice-typed `elem_convU` rules).
- **New rules** (new items) `type_vplace_asslice_unfold_own_at_instr` (premises as
  `type_vplace_slice_unfold_own_at_instr` without `pctx_hnsl`: `pctx_uend K = None → pctx_hmode K 0
  = 1`) and `type_vplace_asslice_fold_own_at_instr` (by `type_vplace_asslice_elem_conv_instr`).
- **New rule** (new item) `unblock_tctx_vplace_asslice_col_cpos`: the proof of
  `unblock_tctx_vplace_asslice_col` with the cpos parts of `unblock_tctx_vplace_slice_col_cpos`
  (`slice_col_unblock_bown_cpos` with the valid range of the array, `slice_ofty_gho_split_cpos`,
  `share_guarded_list_c`, `pctx_cpos_wset`); spec: the array at `parray_set n (pctx_get K x.1)
  (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (array_to_list (pctx_get K x.1)) zs)`, each `zs !! j`
  at the denotation of the refinement of its blocked leaf at `pctx_path Ke (fcode j ++ fcode 0 ++
  pctx_vpath K)`.
- examples/slice_box_arr.v (new): `set_box_arr` (`fn set_box_arr<'a>(a: &'a mut [(Box<u64>, u64);
  4], i: usize, v: u64) -> &'a mut [(Box<u64>, u64); 4] { 'β: { let r = &mut *a[i].0; *r = v; } a
  }`); RustHorn's specification on `array_to_list`. Manifest `@check` of both new rules; setup
  `!assumptions … set_box_arr_type`, the module in `!require-only`.

### R3.2 Boxes in the elements of the unsized tail of a referent (`&mut T`, `struct T { len: usize, data: [(Box<u64>, u64)] }`) (done)

The tail form of the `pctx_cpos` unblock (item 5, second half). Clean `make -j16 vos && make -j16
vok`.
- **Printed change (pure weakening)**: `type_vplace_slice_unfold_own_at_instr`: the premise
  `pctx_uend K = None → pctx_hmode K 0 = 1` becomes `pctx_uend K = None → pctx_hmode K 0 = 1 ∨
  (pctx_hmode K 0 = 0 ∧ pctx_vfat K = true)`: at a fat position (the unsized tail of the referent
  of a unique borrow) the backend of the hole is `[]` (`pctx_vfat K → bk = []`, given by the
  accesses), so the boxes of the elements can be unfolded in `Owned 0` mode. Internally
  `vhole_convh` (slice_box_place.v) gives its `Owned` callback `pctx_vfat K → bk = []`
  (`vplace_conv_gen_hole_rfnh` passes it), and `ghost_vplace_slice_elem_convU` /
  `type_vplace_slice_elem_convU_instr` take `(pctx_uend K = None → ∀ bk, (pctx_vfat K → bk = []) →
  P (pctx_hmode K 0) bk)`. The three examples of slice_box.v at the pointee of a box (`Kb α`)
  discharge the weakened premise by `by intros; left`.
- **New rule** (new item) `unblock_tctx_vplace_slice_col_tail_cpos` (slice_box_arr.v): the proof of
  `unblock_tctx_vplace_slice_col_tail` with the cpos parts; spec as `unblock_tctx_vplace_slice_col_tail`
  with `pctx_wset Ke y z.1 z.2`.
- examples/slice_box_arr.v: `set_tail_box` (`fn set_tail_box<'a>(b: &'a mut T, i: usize, v: u64)
  -> &'a mut T { 'β: { let r = &mut *b.data[i].0; *r = v; } b }`): the tail as a slice place, the
  elements and the boxes of the column unfolded (the weakened premise at `Krd α`), the absorb in
  `Owned` mode below the box (`type_vplace_slice_absorb_instr` at `pctx_ltail`), the new unblock;
  RustHorn's specification. Manifest `@check unblock_tctx_vplace_slice_col_tail_cpos`, the
  description of `type_vplace_slice_unfold_own_at_instr` updated; setup `!assumptions …
  set_tail_box_type`.

### R3.3 The compound unblock of a shared column in a box value (`Box<[T]>`, no unique borrow above) (done)

The item "the compound unblock of a shared column in a box value that is not below a unique
borrow" of round 2 (item 4, last point), checked: it was not typable (`unblock_tctx_vplace_slice_comp`
needs `pctx_ulfts K ≠ []`, and the owned-path case of `unblock_tctx_vplace_comp` takes
`lty_cunblk`, which has no case for a slice node at the hole). Clean `make -j16 vos && make -j16
vok`.
- slice_share_own.v (new): **new rule** (new item) `unblock_tctx_oplace_slice_comp`: after `α`,
  `p ◁ₗown{n} pctx_plug K lt` to `p ◁ₗown{n} pctx_plug K lt'` for `slty_cunblk α _ lt lt'` at a
  slice-typed hole of an owned path (`PctxOwnedPath K`, `pctx_hnsl K`), value unchanged. The proof
  is that of `unblock_tctx_oplace_comp` (place_share_comp.v) with the `lty_xcunblk` lemmas
  (`xcunblk_bown`, `_excl`, `_wfg`, `_fold`, `_rfn`, the slice part of `cunblk_nrc_gen`); the path
  is well-formed by `pctx_swf_of_wf` with `pctx_hnsl K`. No receipt is needed on an owned path.
- examples/slice_share_own.v (new): `get_set_boxval` (`fn get_set_boxval(mut b: Box<[(u64, u64)]>,
  i: usize, j: usize) -> Box<[(u64, u64)]> { let y = { let x = &b[i].0; *x }; b[j].0 = y; b }`):
  the box as the owned place of its elements, the share-absorb at `pctx_ltail` at a local lifetime,
  at its end the new unblock, `b[j].0` written, the box returned; specification: both indices in
  bounds, the returned slice is `b` with `.0` of the element `j` at `b[i].0`. Manifest `@check
  unblock_tctx_oplace_slice_comp`; setup `!assumptions … get_set_boxval_type`, the module in
  `!require-only`.

### Item 4, first point (the column unblock at a split part below a unique borrow without a box): assessed, not done

Joining first covers the programs whose two parts have the same element place type at the end of
the lifetime (the `_blk` joins accept blocked columns, `type_vplace_slice_join_blk_path_instr`;
then the column unblock at the whole referent). It does not cover a split whose parts carry
different blocked columns when the first lifetime ends (e.g. `.0` of an element of the left part
blocked at `β`, `.1` of an element of the right part blocked at a longer `γ`: the parts cannot be
joined while `γ` lives, and `β` ends first). Such programs need the column unblock at the split
part itself, in `Owned 0` mode below the unique borrow (the hole is not the whole referent, so
`unblock_tctx_vplace_slice_col` does not apply, and `unblock_tctx_vplace_slice_col_own` needs the
bytes recorded in a box, `pctx_box_tail K`). Plan: as `unblock_tctx_vplace_slice_col_own`, with the
bytes written into the referent of the unique borrow through `vroot_bacc_cpd_fat` (the referent
is a cpd node: its value is updated, no bytes are recorded above the part), i.e. the `Uniq` access
of `unblock_tctx_vplace_slice_col_tail` with the concat steps of `Ks` opened and closed around
`slice_col_unblock_bown` (`ltype_obown_gplug_open`/`_close` at a `pctx_concats` context, as the
split rules do). Not a permanent exclusion: recorded as a remaining item.

### Closing of round 3 (2026-12-31)

Closed on the state above (context budget). `make clean`, then `make -j16 vos`, `make -j16 vok`
and `make -j16`: no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in
the sources. `make interface-axioms`: `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (371 checked theorems); every `!assumptions` module is in `!require-only`. `tools/interface/closure_check.py`: 0 missing.
The regenerated interface is committed.

#### Printed changes against `origin/main` (0a9437c5), final classification

| items | change | class |
|---|---|---|
| `type_vplace_slice_unfold_own_at_instr` | premise `pctx_uend K = None → pctx_hmode K 0 = 1` weakened to `pctx_uend K = None → pctx_hmode K 0 = 1 ∨ (pctx_hmode K 0 = 0 ∧ pctx_vfat K = true)`; manifest description updated | pure weakening |
| `type_vplace_asslice_unfold_own_at_instr` (with `type_vplace_asslice_fold_own_at_instr` in its text) | new rules (the column box unfold/fold at the slice place of an array) | new items |
| `unblock_tctx_vplace_asslice_col_cpos` | new rule (the column unblock through boxes at the slice place of an array, `&mut [T; n]`) | new item |
| `unblock_tctx_vplace_slice_col_tail_cpos` | new rule (the column unblock through boxes at the unsized tail of a referent) | new item |
| `unblock_tctx_oplace_slice_comp` | new rule (the compound unblock of a slice node on an owned path) | new item |
| `set_box_arr_type`, `set_tail_box_type` (examples/slice_box_arr.v), `get_set_boxval_type` (examples/slice_share_own.v) | new examples | new items |

Item-by-item diff of `design_docs/interface.md` against `origin/main` (0a9437c5): 4 new items (`type_vplace_asslice_unfold_own_at_instr`, `unblock_tctx_vplace_asslice_col_cpos`, `unblock_tctx_vplace_slice_col_tail_cpos`, `unblock_tctx_oplace_slice_comp`), 0 removed, 1 changed (`type_vplace_slice_unfold_own_at_instr`, the pure weakening above); source locations of items in edited files may move. The three examples are new `!assumptions` entries. Nothing needs approval.

#### Remaining items (not done on `slice-leftovers-3`)

1. Stage-C rest: prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`,
   e.g. `&mut [(&mut &mut T, U)]`: the D3 (b) phantom at a default variable); such programs use the
   focus form.
2. The D3 (b) freeze (a column of prophecy-dependent leaves; plan in
   `design_docs/slice-unfold-handover.md`, "Freeze of a column of prophecy-dependent leaves",
   500–800 lines); such joins use P3 signatures.
3. Arrays that are struct fields (`&mut s.a[i].0`; the backend fact `pctx_xseen K = false → bk =
   []`, plan in `design_docs/slice-unfold-handover.md`, 400–700 lines). Note: R3.2 passes the
   weaker fact `pctx_vfat K → bk = []` to the `Owned` callback of `vhole_convh`; the plan extends
   it to `pctx_xseen K = false`.
4. `Owned` unblocks still open: the column unblock at a split part below a unique borrow without a
   box (assessed above: needed when the parts cannot be joined first); the `Owned` form of
   `unblock_tctx_vplace_slice_col_sumany` (`Box<[(Option<…>, …)]>`; the byte machinery of
   `slice_unblock_own.v` at a `SumAnyLty` column); the `Owned` forms of the cpos unblock at the
   slice place of an array in a box (`Box<[(Box<u64>, u64); n]>`, a combination of
   `unblock_tctx_vplace_asslice_col_own` and `unblock_tctx_vplace_slice_col_cpos_own`), if a
   program needs it.
5. The split-part version of the element-wise rules (optional).
6. Stage 9 column forms (`design_docs/slice-followup-handover.md`, "Stage 9 column forms:
   analysis"): the exact-mask and field-focused column unfolds of unions, the column fold, u1 (the
   absorb through a union field, with the counting-storage exchange), r6, `slty_excl` (M§4.4),
   `lty_excl` of `SumAnyLty`.

## Round 4 (branch `slice-leftovers-4`, from `origin/main` 1152d9af)

User direction (2026-12-30): finish all the remaining items, including stage 9, before the next
queue item; the Rust example first for each; per-element costs by bounded skips. This round starts
with stage 9 (unions inside elements), the largest remaining block.

### R4.1 Stage 9: the column unfold (exact mask) and fold of unions (done)

slice_union_col.v (new). Clean `make -j16 vos && make -j16 vok`.
- Framework (internal): the `Owned` callback of `vhole_convh` (slice_box_place.v) also gets
  `lazyE ⊆ E` and `bk_wf bk`; the content callbacks of `uniq_hole_conv_slice_rfn` and
  `uniq_hole_conv_asslice_rfn` get `lazyE ⊆ E` (the callers ignore them). The allocation and the
  retirement of the counting storage of a union node need `↑bkN ⊆ E` and a well-formed backend.
- `elem_convV V lte lte'`: an element conversion for the elements whose value satisfies `V`, at any
  mode and well-formed backend; `elem_convV_plug` (through struct fields, with
  `obown_plug_fields_updP`, a persistent hypothesis of the conversion), `slice_elem_convV_obown`,
  `rfn_conv_slice_fmapV`, `ghost_vplace_slice_elem_convV`, `type_vplace_slice_elem_convV_instr`
  (obligation `Forall V` on the elements).
- **New rule** (new item) `type_vplace_slice_union_unfold_at_instr`: `SliceLty (pctx_plug Ke (OfTy
  (union_ty UL tyl)))` to `SliceLty (pctx_plug Ke (UnionLty UL tyl (uleaves tyl vm)))`, premises
  `uapart UL 𝔄l vm`, `pctx_fields Ke`, no blocked leaves, `pctx_hnsl K`, `TCForall Sized 𝔄l`,
  `Sized 𝔅`; instruction `Seq Skip Skip`; obligation `Forall (λ y, upat_p (pctx_get Ke y).2 = vm)
  (pctx_get K x.1)` (the column form of `type_unfold_vplace_union_instr`; each element's node
  allocates its own storage, `union_uofty_unfold_b`, at the same tree).
- The fold changes the byte tree of each element (the tree of a union node is not a leaf):
  `obown_plug_fields_updT` (a conversion at a new tree of the same bytes and marks, with a pure
  fact), `elem_union_fold` (`union_uofty_fold_b`: the valid fields of the value are those of the
  node), `slice_union_fold_obown` (the slice tree rebuilt, `elems_tree_same`),
  `vplace_conv_slice_union_fold` (a `vplace_conv` with `(=)`: at the whole referent of a unique
  borrow the node in the compound body, `cpd_rebody_gen`; in `Owned` mode at the mode of the hole,
  `hole_keep_bytes` at the new tree); the masks are learnt from the nodes, so no obligation.
- **New rule** (new item) `type_vplace_slice_union_fold_at_instr`: back, at any hole
  (`pctx_hnsl K`), spec unchanged.

### R4.2 Stage 9: the absorb through union fields (u1, the borrow returned) (done)

slice_union_absorb.v (new); the content callback of `uniq_hole_conv_slice_rfnmFI` also gets
`lazyE ⊆ E` and `ptr_valid_range l (syn_vbsize ys)` (internal; its callers ignore them).
- **New printed definition** (new item) `pctx_ucpos`: the positions of an element reached by the
  fields of structs (without an unsized tail) and the fields of unfolded unions.
- The other elements: `obown_ucpos_phantom` opens each element at `Ke` (`ltype_obown_gplug_open`),
  exchanges the bytes of the leaf out of the counting storage of its unions
  (`pctx_obgownb_xexch`: the frame at the exclusive bytes `seq 0 n` of the hole, the bytes at the
  backend `[]`), makes the blocked leaf (`ofty_phantom_bown`) and closes the element at the
  exclusive bytes of `UniqBlocked` (`ltype_obown_gplug_close`); `slice_absorb_ubconv` (the node);
  receipts as for `pctx_cpos` (`lty_num_receipts_absorb_ucpos`).
- **New rule** (new item) `type_vplace_slice_absorb_union_instr`: as
  `type_vplace_slice_absorb_instr` with `pctx_ucpos Ke` (which gives `PctxSwf Ke`, `pctx_ucpos_swf`), `PctxUExcl Ke` (the union
  fields on the way have no valid overlapping siblings), `lty_colok false lt' = true`, at the whole
  referent of a unique borrow (`is_Some (pctx_uend K)`: the elements at the backend `[]`);
  instruction `Seq Skip Skip`; the same spec (the column filter of the blocking map).
- **Choice (recorded):** `Uniq` mode only (the referent of `&mut [T]`); the `Owned` form (the
  pointee of `Box<[T]>`, the elements at a backend `bk` that need not be `[]`) is a remaining
  item.
- examples/slice_union_absorb.v (new): `get_x_incr` (`fn get_x_incr<'a>(a: &'a mut [(U, u32)], i:
  usize, k: usize) -> &'a mut u32 { let r = unsafe { &mut a[i].0.x }; a[k].1 =
  a[k].1.wrapping_add(1); r }`, `union U { x: u32, y: [u8; 4] }`; Rust accepts it: `.0.x` and
  `.1` are different fields): the elements unfolded, the unions of the column `.0` unfolded at
  "`x` valid" (R4.1), the element `i` focused, `x` borrowed at the hole of the focus
  (`type_borrow_place_instr`), the absorb through the union field, the element `k` focused in the
  slice place with the blocked column (`skips 2`), `.1` written, unfocused, `a` given up, the borrow
  returned; RustHorn's specification (every element has only `x` valid; the final value of `a`
  has the final value of the borrow in `x` of the element `i` and its final bytes in the bytes of
  the union, `uover (union_chs UL Ul) _ (union_offset UL Ul 0) (Some <$> bfit u32ₛ
  (uniq_bor_fbytes r π))`, and `.1` of the element `k` incremented).

### Remaining items (not done on `slice-leftovers-4`)

1. Stage 9, the rest: the column unblock through union fields (at the end of a local lifetime:
   per element the reverse exchange `pctx_obgownb_xret`, which needs `pctx_xfree Ke (syn_bsize
   𝔇)`, as a premise or derived; the element value through `pctx_bset` of the union bytes; plan:
   the proof of `unblock_tctx_vplace_slice_col_cpos` with the element step of
   `elem_col_unblock_cposs_gen` through `ltype_obown_gplug_open`/`_close` and `xret`); then u1 with
   a local lifetime (`'β: { let p = &mut a[i].0.x; a[j].1 += 1; *p += 1; }`, the column folded back
   by `type_vplace_slice_union_fold_at_instr`); the `Owned` forms of the union absorb and unblock
   (`Box<[(U, u32)]>`); the field-focused column unfold (`union_keep_only f`, a value-changing column
   conversion, `syn_nocell` of the invalidated fields); shared fields through union columns
   (`&a[i].0.x`); r6 (a rejection example, a comment in the u1 example); `slty_excl` (M§4.4) and
   `lty_excl` of `SumAnyLty` (only for slices below union fields / enums inside union fields of
   elements).
2. Stage-C rest: prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`,
   e.g. `&mut [(&mut &mut T, U)]`: the D3 (b) phantom at a default variable); such programs use the
   focus form.
3. The D3 (b) freeze (plan in `design_docs/slice-unfold-handover.md`); such joins use P3 signatures.
4. Arrays that are struct fields (`&mut s.a[i].0`; plan in `design_docs/slice-unfold-handover.md`).
5. `Owned` unblocks still open: the column unblock at a split part below a unique borrow without a
   box (assessed in round 3); the `Owned` form of `unblock_tctx_vplace_slice_col_sumany`; the
   `Owned` cpos unblock at the slice place of an array in a box, if a program needs it.
6. The split-part version of the element-wise rules (optional).

### Closing of round 4 (2026-12-31)

Closed on the state above (context budget). `make clean`, then `make -j16 vos`, `make -j16 vok`
and `make -j16`: no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in
the sources. `make interface-axioms`: `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (372 checked theorems); every `!assumptions` module is in `!require-only`.
`tools/interface/closure_check.py`: 0 missing. The regenerated interface is committed.

#### Printed changes against `origin/main` (1152d9af), final classification

| items | change | class |
|---|---|---|
| `type_vplace_slice_union_unfold_at_instr`, `type_vplace_slice_union_fold_at_instr` | new rules (the column unfold, exact mask, and fold of unions in slice elements) | new items |
| `type_vplace_slice_absorb_union_instr` | new rule (the absorb through union fields, at the referent of a unique borrow) | new item |
| `pctx_ucpos` | new printed definition | new item |
| `get_x_incr_type` (examples/slice_union_absorb.v) | new example (u1 with the borrow returned) | new item |

No existing printed statement changed: the item-by-item diff of `design_docs/interface.md` against
`origin/main` has 4 new items and the new example entry; the other differences are source line
numbers of items of place_proj_cases.v. The union absorb rule takes no `PctxSwf` premise
(`pctx_ucpos_swf` derives it).

## Round 5 (branch `slice-leftovers-5`, from `origin/main` d1e1bc34)

User direction (2026-12-30): finish all the remaining items, including stage 9, before the next
queue item; the Rust example first for each; per-element costs by bounded skips.

### R5.1 Stage 9: the column unblock through union fields, and u1 at a local lifetime (done)

slice_union_unblock.v (new). Clean `make -j16 vos && make -j16 vok`.
- `elem_col_unblock_ucpos` (one element, `pctx_ucpos Ke`, `PctxUExcl Ke`): the element opened at
  `Ke` (`ltype_obown_gplug_open`); the blocked leaf at the backend of the hole is the same at `[]`
  (`ltype_obownb_xleaf`); its inheritance gives back the bytes and the value; the frame changed
  to the new value (`pctx_obgown_change` with `Some fbs`: the bytes written into the unions of the
  value, `pctx_bset`); the new leaf built at `[]`, its bytes returned to the counting storages of
  the unions (`pctx_obgownb_xfree` gives `pctx_xfree Ke (syn_bsize 𝔇)` from the frame at the
  exclusive bytes `seq 0 n` of the blocked leaf, so no premise; then `pctx_obgownb_xret`), the
  leaf at the backend of the hole (`ofty_leaf_rebk`), the element closed
  (`ltype_obown_gplug_close`, the frame at `lty_excl (OfTy ty) = []`). It also gives `pctx_in Ke y`
  (from the frame), which the value lemmas need (`pctx_ucpos_wset`: through a union field
  `pctx_set` needs the field to be valid).
- `elems_col_unblock_ucpos`, `slice_col_unblock_bown_ucpos` (as the `pctx_cpos` ones, with
  `Forall (pctx_in Ke) ys`), `obown_plug_ucpos_gho` / `slice_ofty_gho_split_ucpos` (the ghost
  ownership of the leaves through the element opened at `Ke`, with the valid range of the
  slice), `ofty_gho_split_bk`, `lty_colok_plug_ucpos`, `lty_wfg_slice_col_unblock_ucpos`,
  `fmap_get_zip_wset_ucpos`, `pctx_ucpos_noshr`, `pctx_ucpos_noref` (internal).
- **New rule** (new item) `unblock_tctx_vplace_slice_col_union`: the statement of
  `unblock_tctx_vplace_slice_col_cpos` with `pctx_ucpos Ke` and `PctxUExcl Ke` for `pctx_cpos
  Ke`: after `κ`, at the whole referent of a unique borrow, `SliceLty (pctx_plug Ke (UniqBlocked
  ty κ))` to `SliceLty (pctx_plug Ke (OfTy ty))`; spec: the elements at `zip_with (λ y z,
  pctx_wset Ke y z.1 z.2)`, each `zs !! j` at the denotation of the refinement of its blocked
  leaf. The proof is that of the `pctx_cpos` rule (one receipt for the credits, the share of the
  new values with `share_guarded_list_c`, the other receipts for the depth); the rsv facts by
  `pctx_rfn_rsv_bset`.
- examples/slice_union_unblock.v (new): `incr_x` (`fn incr_x<'a>(a: &'a mut [(U, u32)], i: usize,
  k: usize) -> &'a mut [(U, u32)] { 'β: { let p = unsafe { &mut a[i].0.x }; a[k].1 =
  a[k].1.wrapping_add(1); *p = ( *p ).wrapping_add(1); } a }`): u1 at a local lifetime; at `†β`
  the new unblock, the unions folded back (`type_vplace_slice_union_fold_at_instr`), the elements
  folded, `a` returned; RustHorn's specification on the values as Rust sees them (`x` of the
  union and `.1`). r6 (`&a[j].0.y` while `a[i].0.x` is borrowed, rejected by Rust) is the comment
  of the module. Note for such examples: the reads and writes at a place whose type mentions the
  local lifetime have transformers that mention it (`pctx_get` of the focus), so they are closed
  by `simpl; reflexivity` instead of the `reflexivity` of `tylet`/`tyseq`, and the liveness of
  `pctx_lft` of the focus needs `cbn; solve_typing`. Manifest `@check
  unblock_tctx_vplace_slice_col_union`; setup `!assumptions … incr_x_type`, the module in
  `!require-only`.

### Closing of round 5 (2026-12-31)

Closed on the state above (context budget). `make clean`, then `make -j16 vos`, `make -j16 vok`
and `make -j16`: no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in
the sources. `make interface-axioms`: `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (373 checked theorems); every `!assumptions` module is in `!require-only`.
`tools/interface/closure_check.py`: 0 missing. The regenerated interface is committed.

#### Printed changes against `origin/main` (d1e1bc34), final classification

| items | change | class |
|---|---|---|
| `unblock_tctx_vplace_slice_col_union` | new rule (the column unblock through union fields, at the referent of a unique borrow) | new item |
| `incr_x_type` (examples/slice_union_unblock.v) | new example (u1 at a local lifetime) | new item |

No existing printed statement changed: the item-by-item diff of `design_docs/interface.md` against
`origin/main` has the new items only (and the generated header lines).

### Remaining items (not done on `slice-leftovers-5`)

1. Stage 9, the rest: the `Owned` forms of the union absorb and unblock (`Box<[(U, u32)]>`: the
   elements at a backend `bk` that need not be `[]`; the exchange `pctx_obgownb_xexch`/`_xret` at
   that backend, and in the unblock the bytes recorded in the box as in
   `unblock_tctx_vplace_slice_col_own`); the field-focused column unfold (`union_keep_only f`, a
   value-changing column conversion, `syn_nocell` of the invalidated fields); shared fields
   through union columns (`&a[i].0.x`: the share-absorb at a `pctx_ucpos` position, the shared
   leaf at the backend of the union field); `slty_excl` (M§4.4, a change of the printed
   `lty_excl`, design-approved) and `lty_excl` of `SumAnyLty` (only for slices below union fields
   / enums inside union fields of elements).
2. Stage-C rest: prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`,
   e.g. `&mut [(&mut &mut T, U)]`: the D3 (b) phantom at a default variable); such programs use the
   focus form.
3. The D3 (b) freeze (plan in `design_docs/slice-unfold-handover.md`); such joins use P3 signatures.
4. Arrays that are struct fields (`&mut s.a[i].0`; plan in `design_docs/slice-unfold-handover.md`).
5. `Owned` unblocks still open: the column unblock at a split part below a unique borrow without a
   box (assessed in round 3); the `Owned` form of `unblock_tctx_vplace_slice_col_sumany`; the
   `Owned` cpos unblock at the slice place of an array in a box, if a program needs it.
6. The split-part version of the element-wise rules (optional).

## Round 6 (branch `slice-leftovers-6`, from `origin/main` 5634130e)

User direction (2026-12-30): finish all the remaining items, including stage 9 (not `slty_excl`,
which changes the printed `lty_excl`: the user is being asked); the Rust example first for each;
per-element costs by bounded skips; smaller items first.

### R6.1 Stage 9: the absorb through union fields in `Owned` mode (`Box<[(U, u32)]>`) (done)

Clean `make -j16 vos && make -j16 vok`.
- place_proj_cases.v (internal): the `Owned` callbacks of `vhole_convm`, `vhole_convmF`,
  `vhole_convmFI` also get `lazyE ⊆ E` and `ptr_valid_range l (syn_vbsize y)` (both given by
  `vplace_conv_genmF`); the callers ignore them (two more intro names).
- **Printed change (pure weakening)**: `type_vplace_slice_absorb_union_instr`: the premise
  `is_Some (pctx_uend K)` becomes `is_Some (pctx_uend K) ∨ pctx_ltail K = true`. Along the tail
  path of the root in `Owned` mode the elements are at the backend `[]` (`pctx_vfat K → bk = []`),
  so the element step `obown_ucpos_phantom` is the same; the proof of the `Owned` case is that of
  `ghost_vplace_slice_absorb`. The two examples that used the rule discharge the premise by `left;
  by eexists`. Manifest description updated.
- examples/slice_union_absorb_own.v (new): `get_x_incr_box` (`fn get_x_incr_box<'a>(b: &'a mut
  Box<[(U, u32)]>, i: usize, k: usize) -> &'a mut u32 { let r = unsafe { &mut b[i].0.x }; b[k].1 =
  b[k].1.wrapping_add(1); r }`): the box unfolded, its pointee as a slice place, the elements and
  the unions of the column `.0` unfolded, `x` borrowed, the absorb in `Owned` mode, `b[k].1`
  written, `b` given up, the borrow returned; RustHorn's specification on the slice in the box.
  Note for such examples: `simpl` on the final goal is very slow (the transformers of the writes
  in the box mention the recorded bytes, `pctx_bset` with `pctx_hole_offset` of union layouts):
  reduce by `cbn` at the needed constants and drop the bytes (`f_equal Datatypes.snd`) first.
  setup `!assumptions … get_x_incr_box_type`, the module in `!require-only`.

### R6.2 The column unblock through boxes at the slice place of an array in a box, in `Owned` mode (`Box<[(Box<u64>, u64); n]>`) (done)

Item 5, last point (the `Owned` cpos unblock at the slice place of an array in a box); a Rust
program needs it. Clean `make -j16 vos && make -j16 vok`.
- slice_box_arr_own.v (new): **new rule** (new item) `unblock_tctx_vplace_asslice_col_cpos_own`:
  after `κ`, `AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))` to `AsSliceLty n aty
  (SliceLty (pctx_plug Ke (OfTy ty)))` at `pctx_ltail K = true`; premises `pctx_cpos Ke`,
  `pctx_in_region Ke = false` (the position goes through a box, so the bytes of the elements do not
  change), `pctx_lft K ⊓ ty_lft ty` alive; spec as `unblock_tctx_vplace_asslice_col_cpos` (the
  array at `parray_set n (pctx_get K x.1) (zip_with (λ y z, pctx_wset Ke y z.1 z.2) …)`). The
  proof is that of `unblock_tctx_vplace_slice_col_cpos_own` on the node of the slice place of the
  array (`ltype_obown_asslice_sshape`, the masks by `prfn_bmask_asslice`). `pctx_hnsl K` is derived
  (`pctx_hnsl_nslice`).
- examples/slice_box_arr_own.v (new): `set_box_boxarr` (`fn set_box_boxarr<'a>(b: &'a mut
  Box<[(Box<u64>, u64); 4]>, i: usize, v: u64) { 'β: { let r = &mut *b[i].0; *r = v; } }`): the
  box and the array unfolded, the boxes of the column unfolded
  (`type_vplace_asslice_unfold_own_at_instr` at `Kb α nb`), the absorb below the box in `Owned` mode
  (`type_vplace_asslice_absorb_instr` at `pctx_ltail`), `*r` written, `r` resolved, at `†β` the new
  unblock, everything folded back, `b` given up. RustHorn's specification on the values as Rust
  sees them (the final array is the denotation of an array whose values are the current ones with
  the pointee of the box of the element `i` at `v`: the bytes recorded in the boxes are not
  specified). Manifest `@check`; setup `!assumptions … set_box_boxarr_type`, the module in
  `!require-only`.

### `slty_excl` (recorded)

Coordinator message of 2026-12-31 (relaying the user): `slty_excl` is approved, the printed
`lty_excl` may change as the main design §4.4 describes (`AsSliceLty n` computes `slty_excl n lt'`
with the known `n`; also the `ConcatLty` case's `px_len px 0` approximation fixed). Not started on
this branch (closed before it); it stays late in the order. `lty_excl` of `SumAnyLty` changes the
same printed definition and is not covered by that message as relayed.

### Closing of round 6 (2026-12-31)

Closed on the state above (context budget). `make clean`, then `make -j16 vos`, `make -j16 vok`
and `make -j16`: no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in
the sources. `make interface-axioms`: `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (375 checked theorems); every `!assumptions` module is in `!require-only`.
`tools/interface/closure_check.py`: 0 missing. The regenerated interface is committed.

#### Printed changes against `origin/main` (5634130e), final classification

| items | change | class |
|---|---|---|
| `type_vplace_slice_absorb_union_instr` | premise `is_Some (pctx_uend K)` weakened to `is_Some (pctx_uend K) ∨ pctx_ltail K = true`; manifest description updated | pure weakening |
| `unblock_tctx_vplace_asslice_col_cpos_own` | new rule (the column unblock through boxes at the slice place of an array in a box, `Owned` mode) | new item |
| `get_x_incr_box_type` (examples/slice_union_absorb_own.v), `set_box_boxarr_type` (examples/slice_box_arr_own.v) | new examples | new items |

The other differences of `design_docs/interface.md` are source line numbers (place_proj_cases.v)
and the generated header. Nothing needs approval.

### Remaining items (not done on `slice-leftovers-6`)

1. Stage 9, the rest:
   - the `Owned` form of the column unblock through union fields (`Box<[(U, u32)]>` at a local
     lifetime: `'β: { let p = unsafe { &mut b[i].0.x }; … }`). Plan: the proof of
     `unblock_tctx_vplace_slice_col_own` with the element step of `elem_col_unblock_ucpos`, keeping
     the byte facts of `pctx_obgown_change` (`Hb`, `Hmk`: the new tree is the old one with `fbs` at
     `pctx_hole_offset Ke y`, `pctx_in_region Ke` holds at `pctx_ucpos`) instead of discarding them;
     `elem_bmask_leaf` and `col_unblock_bytes` at `pctx_ucpos Ke` (`prfn_bmask_plug` covers the
     union steps given `pctx_umsep`), with the element value `pctx_wset Ke y z.1 z.2` (the bytes
     also written into the chunks of the unions, so the mask of the new element needs a lemma on
     `prfn_bmask` after `pctx_bset` of a union chunk); spec as `unblock_tctx_vplace_slice_col_own`
     with `pctx_wset` (`vplace_col_finb` is general in `Ke`). About a round.
   - the field-focused column unfold (`union_keep_only f`: a value-changing column conversion; in
     `Uniq` mode the body of the borrow switched to the new value, as `vplace_conv_union_drop`, for
     every element; `syn_nocell` of the invalidated fields). Needed for u1 when the elements have
     different valid fields (`get_x_incr` requires every element to have only `x` valid).
   - shared fields through union columns (`&a[i].0.x`: the share-absorb at a `pctx_ucpos`
     position, the shared leaf at the backend of the union field).
   - `lty_excl` of `SumAnyLty` and `slty_excl` (M§4.4): both change the printed `lty_excl`
     (ltype.v); not started, pending the user's decision (the direction excludes `slty_excl` for
     this reason, and the `SumAnyLty` case is a change of the same printed definition).
2. Stage-C rest: prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`,
   e.g. `&mut [(&mut &mut T, U)]`: the D3 (b) phantom at a default variable); such programs use the
   focus form.
3. The D3 (b) freeze (plan in `design_docs/slice-unfold-handover.md`); such joins use P3 signatures.
4. Arrays that are struct fields (`&mut s.a[i].0`; plan in `design_docs/slice-unfold-handover.md`).
5. `Owned` unblocks still open: the column unblock at a split part below a unique borrow without a
   box (assessed in round 3; a generalization of `unblock_tctx_vplace_slice_col_tail` from
   `pctx_fat Kt` to tail paths with concatenation steps, `pctx_cfat`; place-level splits of `a`
   with columns blocked in a part come from the internal splits of slice patterns, and the programs
   whose parts are reborrows are already covered by the whole-referent rules); the `Owned` form of
   `unblock_tctx_vplace_slice_col_sumany` (`Box<[(Option<u64>, u64)]>`: the bytes of the enum in
   the region of the element change, so it needs the byte machinery of `slice_unblock_own.v` at a
   `SumAnyLty` column).
6. The split-part version of the element-wise rules (optional).

## Round 7 (branch `slice-leftovers-7`, from `origin/main` 168b815b)

User direction (2026-12-31): finish all the remaining items; `slty_excl` (M§4.4, a change of the
printed `lty_excl` at `AsSliceLty`/`ConcatLty`) is approved; the `SumAnyLty` case of `lty_excl` is
not (left untouched); the Rust example first for each; per-element costs by bounded skips; smaller
items first.

### R7.1 Stage 9: the column unblock through union fields in `Owned` mode (`Box<[(U, u32)]>`) (done)

slice_union_unblock_own.v (new). Clean `make -j16 vos && make -j16 vok`.
- slice_unblock_own.v (internal): `col_unblock_bytes_gen`, the byte lemma of the `Owned` column
  unblock for any column position: the new elements `ys'` and the bytes `Fb j` given back are
  parameters, with two hypotheses on the masks (the mask of an old element is that of its
  blocked leaf at the hole offset in the mask with an unblocked leaf; the mask of a new element is
  the latter with `None` at the hole). `col_unblock_bytes` (the struct-field case) is now its
  corollary (`elem_bmask_leaf`), with the same statement; its callers are unchanged.
- `elem_col_unblock_ucpos_own` (one element): the proof of `elem_col_unblock_ucpos` keeping the
  byte facts of `pctx_obgown_change` (the tree of the element is the old one with `fbs` at
  `pctx_hole_offset Ke y`; the marks with `None` there, `pctx_rmk_none`), the old bytes `bπ` of
  the leaf (`pctx_obgown_self`, the pin of a prophetic refinement), and the separation of the
  masks at the union steps (`pctx_obgownb_umsep`) for the mask lemmas.
- `elems_col_unblock_ucpos_own`, `slice_col_unblock_own_ucpos` (as the struct-field ones, with
  `zs: list (~~𝔇 * list fbyte)` and `Forall (pctx_in Ke)`); `elem_bmask_leaf_ucpos` (the mask
  plug law at a `pctx_ucpos` position, `prfn_bmask_plug` with `pctx_umsep`),
  `elem_bmask_wset_ucpos` (the mask of `pctx_rfn Ke (pctx_wset Ke y z.1 z.2) …` is that of the old
  element with an unblocked leaf: `pctx_ucpos_wset`, `pctx_rfn_bset`).
- **New rule** (new item) `unblock_tctx_vplace_slice_col_union_own`: after `κ`, `SliceLty
  (pctx_plug Ke (UniqBlocked ty κ))` to `SliceLty (pctx_plug Ke (OfTy ty))` at `pctx_box_tail K =
  true`; premises `pctx_ucpos Ke`, `PctxUExcl Ke`, `pctx_hnsl K`, `pctx_lft K ⊓ ty_lft ty` alive,
  `Sized 𝔄`, `Sized 𝔇`; spec: the elements at `zip_with (λ y z, pctx_wset Ke y z.1 z.2)`, the bytes
  recorded in the box at `vplace_col_finb K Ke x π`, each `zs !! j` at the denotation of the
  refinement of its blocked leaf. The proof is that of `unblock_tctx_vplace_slice_col_own` with the
  lemmas above (one receipt for the credits, one for the share, the others for the depth).
- examples/slice_union_unblock_own.v (new): `incr_x_box` (`fn incr_x_box<'a>(b: &'a mut Box<[(U,
  u32)]>, i: usize, k: usize) { 'β: { let p = unsafe { &mut b[i].0.x }; b[k].1 =
  b[k].1.wrapping_add(1); *p = ( *p ).wrapping_add(1); } }`): u1 at a local lifetime in a box;
  RustHorn's specification on the values as Rust sees them (every element has only `x` valid; the
  final slice in the box has `x` of the element `i` and `.1` of the element `k` incremented).
  Notes for such examples: the write at `b[k].1` (whose place type mentions `β`) is closed by
  `cbn [pctx_bset pctx_set pctx_get pctx_hole_offset pctx_in_region]; reflexivity` (a `simpl`
  there does not finish: the recorded bytes of the box with union layouts); in the final goal the
  values of the elements are compared through a small lemma (`vals_wset`, proved by conversion)
  instead of `simpl` on `pctx_wset`; the element types of the rules
  (`structₛ EL ([] ++ …)`) differ syntactically from those of the specification, so
  `destruct (l !! j) eqn:H` is followed by `rewrite ?H`. Manifest `@check
  unblock_tctx_vplace_slice_col_union_own`; setup `!assumptions … incr_x_box_type`, the module in
  `!require-only`.

### The `Owned` form of `unblock_tctx_vplace_slice_col_sumany` (`Box<[(Option<u64>, u64)]>`): plan (not started)

Assessed on this branch, not implemented (closed for the context budget). The pieces:
- An element step `elem_col_unblock_cposs_own`: `elem_col_unblock_cposs_gen` (slice_unblock_box.v)
  keeping, as `elem_col_unblock_ucpos_own` does, the old bytes `bπ` of the leaf (outside the
  guarded update, with `place_rfn_bpin` and `pctx_obgown_self`) and the byte facts of
  `pctx_obgown_change` in the region case (the tree of the element is the old one with `fbs` at
  `pctx_hole_offset Kf y`, the marks with `None` there: `pctx_rmk_none`); out of the region (a box
  on the path) the tree is unchanged, as now.
- A sumany element step on top of it (`obown_sumany_at` at the variant `j`, `obown_sumany_set_other`
  at the others, as `elem_col_unblock_sumany`), and the list/node lemmas.
- A further generalization of `col_unblock_bytes_gen` (slice_unblock_own.v): the offset and the
  written bytes per element as functions (`off j y`, `Fb j`, the old mask piece `Lo j y` of the same
  length as `Fb j`, the mask with an unblocked leaf `M0 j y`), the element masks given by `lty_rfn X`
  and `lty_rfn X'` directly. For a sumany column: at the variant `j` in the region, `off` the hole
  offset of `pctx_app Ke (PSum EL tyl j a Kc)`, `Fb` the bytes given back, `Lo` the mask of the
  blocked refinement (`prfn_bmask_plug`; no union step, so `pctx_umsep` holds); otherwise `Fb = Lo =
  []` (out of the region the masks are equal: a `pctx_cposs` form of `pctx_cpos_bmask_bset`). The
  new masks by `sumany_col_wset_some`, `pctx_rfn_bset` and the plug law at `PlaceIn`.
- A new printed definition for the final bytes recorded in the box (as `vplace_col_finb`, with the
  hole of each element at variant `j` at `pctx_app Ke (PSum … Kc)` and nothing written for the
  other elements), and the rule at `pctx_box_tail K = true` with the spec of
  `unblock_tctx_vplace_slice_col_sumany` and the recorded bytes, proved as
  `unblock_tctx_vplace_slice_col_union_own`.
- The example: `fn f<'a>(b: &'a mut Box<[(Option<u64>, u64)]>, i: usize, k: usize) { 'β: { if let
  Some(r) = &mut b[i].0 { b[k].1 += 1; *r += 1; } } }` (the absorb `type_vplace_slice_absorb_sumany_instr`
  at `pctx_ltail`); about a round.

### `lty_excl`: `slty_excl` and the `SumAnyLty` case (approved, not started)

Coordinator message of 2026-12-31 (relaying the user: "Make the slty_excl change and any relevant
changes to lty_excl"): besides `slty_excl` (M§4.4: `AsSliceLty n` computes the exclusive bytes of
its `n` elements, `slty_excl n lt'`, which also replaces the `px_len px 0` approximation of
`ConcatLty`/`SliceAtLty` by the known length), the `SumAnyLty` case of `lty_excl` is approved: the
static over-approximation (the union of the exclusive bytes of the variants at their offsets), and
any other case of `lty_excl` that the union/slice work needs. Each changed case is to be listed in
the printed-change table. Suggested example: `union U { a: Option<u32>, b: u64 }` in `v: &mut [(U,
u32)]`, the `Some` payload of `v[i].0.a` borrowed while `v[k].1` is written.

Not started on this branch: the message arrived during the closing build. Scope found (for the next
round): `lty_excl` (ltype.v) is the exclusive-byte list `Xh` carried by every frame
(`pctx_obgown … (lty_excl lt) …`, `vroot_bframe`, `hole_xok`, `pctx_excl`, pctx_acc.v/pctx_xacc.v), so
the change rebuilds everything above ltype.v. The lemmas computed by recursion on `lty` that need the
new cases: `lty_excl_forget`, `lty_excl_xleaf` (pctx_acc.v), `lty_shrinb_excl`, `crleaf_excl_gen`
(place_res_ops.v), `lty_colok_excl` (place_slice.v), `lty_excl_sliceat_elem` (slice_focus_place.v),
`lty_excl_struct_ofty`, `lty_excl_array_ofty`, `lty_excl_plug_concats`; then the union-node exchange
lemmas (`pctx_obgownb_xexch`/`_xret`/`_xfree`, `ltype_obownb_xleaf`) at a slice node / an enum node
below a union field (the elements' blocked leaves own their bytes in memory at any backend), and
the column absorb/unblock rules through a union field into the slice place of an array or into a
`SumAnyLty` payload (`pctx_ucpos` extended by `PAsSlice`/`PSum` steps). Estimated one to two rounds.

### Closing of round 7 (2026-12-31)

Closed on the state above (context budget). `make clean`, then `make -j16 vos`, `make -j16 vok`
and `make -j16`: no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in
the sources. `make interface-axioms`: `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (376 checked theorems); every `!assumptions` module is in `!require-only`.
`tools/interface/closure_check.py`: 0 missing. The regenerated interface is committed.

#### Printed changes against `origin/main` (168b815b), final classification

| items | change | class |
|---|---|---|
| `unblock_tctx_vplace_slice_col_union_own` | new rule (the column unblock through union fields in `Owned` mode) | new item |
| `incr_x_box_type` (examples/slice_union_unblock_own.v) | new example | new item |

No existing printed statement changed: the item-by-item diff of `design_docs/interface.md` against
`origin/main` has the new rule and the count of checked theorems (375 to 376) only.

### Remaining items (not done on `slice-leftovers-7`)

1. `lty_excl`: `slty_excl` and the `SumAnyLty` case (approved; scope above), with the column
   absorb/unblock through union fields into the slice place of an array / an enum payload and the
   example `union U { a: Option<u32>, b: u64 }` in `v: &mut [(U, u32)]`.
2. Stage 9, the rest: the field-focused column unfold (a value-changing column conversion: the
   column form of `vplace_conv_union_leaf_drop`, `syn_nocell` of the invalidated fields; in `Uniq`
   mode the elements' values in the body switched, as the column fold does with
   `cpd_rebody_gen`); shared fields through union columns (`&a[i].0.x`).
3. The `Owned` form of `unblock_tctx_vplace_slice_col_sumany` (plan above).
4. Stage-C rest: prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`).
5. The D3 (b) freeze (plan in `design_docs/slice-unfold-handover.md`); such joins use P3 signatures.
6. Arrays that are struct fields (`&mut s.a[i].0`; plan in `design_docs/slice-unfold-handover.md`).
7. The column unblock at a split part in `Owned` mode below a unique borrow without a box (a
   generalization of `unblock_tctx_vplace_slice_col_tail` to tail paths with concatenation steps).
8. The split-part version of the element-wise rules (optional).

## Round 8 (branches `slice-leftovers-8` (clean states) and `slice-leftovers-8-wip`, from `origin/main` c6d616a7)

User direction (2026-12-31): "Make the slty_excl change and any relevant changes to lty_excl."
The printed `lty_excl` may change: `slty_excl` for `AsSliceLty n` (known `n`, also fixing the
`px_len px 0` approximation of `ConcatLty`), the `SumAnyLty` case as a static over-approximation,
and any other case the union/slice work needs; each changed case goes in the printed-change table.

### R8.1 `slty_excl` (done; clean `make -j16 vos && make -j16 vok`)

The design (ltype.v, lpath.v, pctx_acc.v, pctx_xacc.v):
- `slty_excl (m: option nat) lt` (ltype.v): the exclusive bytes at a known length `m` of a slice
  place. `lty_excl lt` is now a notation for `slty_excl None lt` (the printed name stays).
  `AsSliceLty n _ lt'` is `slty_excl (Some n) lt'`; `AsArrayLty` and the children of structs,
  sums, arrays, unions and the focused element go back to `None`. At `Some n`: `SliceLty lt'` is
  the exclusive bytes of its `n` elements at `j * syn_bsize 𝔅`; `ConcatLty l r px` is `l` at
  `Some (px_len px n `min` n)` (the length of `take`, so that a split of a uniform slice has the
  exclusive bytes of the whole without a side condition: `slty_excl_concat_slice`) and `r` at
  `Some (n - px_len px n)` shifted by `px_len px n * syn_bsize 𝔅`; `SliceAtLty lt0 px lt_x` is the
  focused element at `px_len px 0` followed by the other `n - 1` elements (`lt0`). At `None`
  every case is as before (`SliceLty` gives `[]`).
- `lty_xexcl lt := λ m, slty_excl m lt`: the exclusive bytes as a function of the length. Frames
  carry `Xh: option nat → list nat` (`pctx_obgownb … Xh …`); `pctx_sexcl m K Xh` (lpath.v) is the
  exclusive bytes of a plugged place at the root length `m` (`slty_excl_plug`,
  `lty_excl_plug : lty_excl (pctx_plug K lt) = pctx_excl K (lty_xexcl lt)`, `lty_xexcl_plug`);
  `pctx_shlen m K` is the length at which the hole is seen (`pctx_sexcl_hlen`).
  `hole_xok K lt lt'` is `pctx_xseen K → slty_excl (pctx_hlen K) lt' = slty_excl (pctx_hlen K)
  lt` (the length at which the frame sees the hole only; see "R8.1 repairs" below); the
  unconditional premises of `vhole_conv`, `tctx_oplace_change_bhole`, … are `lty_xexcl lt' =
  lty_xexcl lt` (at every length).
- Helpers: `slty_excl_sized`, `lty_xexcl_sized(_eq)`, `lty_xexcl_nil`, `lty_xexcl_ext`,
  `lty_xexcl_concat_slice`, `lty_xexcl_asslice_eq` (ltype.v); tactics `slty_excl_nil` and
  `xexcl_solve` (after `End ltype_own`: goals `slty_excl m lt = []` and `lty_xexcl lt' = lty_xexcl
  lt` when both sides are empty or `lt'` is a split of the uniform `lt`), `hole_xok_solve`
  (after `End pctx_acc`);
  `lty_xexcl_slice_eq` (place_slice.v); `elem_conv`, `elem_convU`, `elem_conv_noview`,
  `elem_convV` have a last conjunct `lty_xexcl lte' = lty_xexcl lte` (projections
  `elem_conv_xexcl` etc. give `lty_xexcl (SliceLty lte') = lty_xexcl (SliceLty lte)`).
- Internal choice recorded: `min` in the left part of `ConcatLty`/`PConcatL` (above). Without it the
  uniform split rules (`ghost_vplace_asslice_split_path_elem` etc., whose elements have no blocked
  leaves by `pat_blk_lfts` only, which admits `DropBlocked`) would need a new premise.

### R8.1 repairs (done): `hole_xok` at the length at which the frame sees the hole

- `hole_xok K lt lt'` (pctx_acc.v) is `pctx_xseen K → slty_excl (pctx_hlen K) lt' = slty_excl
  (pctx_hlen K) lt`: an equality at the length at which the unions of the frame see the hole
  only (the orchestrator's choice of 2027-01-01: not stronger than needed). It is internal (no
  printed statement mentions it); it is weaker than the function equality of the WIP and, at
  `pctx_hlen K = None`, it is the equality of `lty_excl` of `origin/main`.
- `pctx_xseen_shlen` (below a union step the length of the hole does not depend on the length
  of the root), `pctx_obgownb_xh_hlen` (a frame reads the exclusive bytes `Xh` of the hole at
  `pctx_hlen K` only: every union node evaluates `pctx_excl K' Xh`, which reads `Xh` at
  `pctx_shlen None K' = pctx_hlen K`), `pctx_obgownb_xok` (the frame at `lty_xexcl lt` is the
  frame at `lty_xexcl lt'` under `hole_xok K lt lt'`), `hole_xok_of_eq`, `hole_xcond_step` (a
  step that keeps the seeing unions and the length: `pctx_acc_asslice`), the tactic
  `hole_xok_solve` (after `End pctx_acc`). `hole_xhook_shared` closes at `lty_xexcl lt'`.
- The group-1 goals were at the whole referent of a unique borrow (`pctx_uend K = Some κu`):
  there no union sees the hole (`pctx_uend_xseen`), so the column unblock rules at a slice
  place of known length below a union field are not reached by them; no ghost step was needed.
- `pctx_fat_xseen` (slice_unblock_own.v): a frame of tail fields sees no exclusive bytes (the
  side goal of `ltype_obown_gplug_close` at `lty_xexcl Sl'`, slice_unblock_own.v, slice_box_arr.v).
- `cunblk_excl_gen` (`rewrite ?H` for every length), `lty_cunblk_excl` (`proj1`), and the
  other proofs that gave `lty_xexcl lt' = lty_xexcl lt` for a `hole_xok` goal now go through
  `hole_xok_of_eq` (place_opened, place_union, place_shrblk_conv, place_proj_cases,
  place_share_comp, place_res_rslv, slice_box_place, slice_union_col, …).

### The `SumAnyLty` case of `lty_excl`: stopped (design question for the user)

Orchestrator decision (2027-01-01): option (b), the static over-approximation (the exclusive
bytes of every component at its offset, `concat (imap (λ i ks, (λ k, enum_offset EL 𝔅l i + k) <$>
ks) (hcmap (λ _ lt, lty_excl lt) lts))`) with `hole_xok` an inclusion where needed and a ghost step
moving the extra bytes out of the union's counting, so that `tctx_oplace_sum_sumany` and
`type_sum_sumany_vplace_instr` keep their statements; option (a) (every component without
exclusive bytes below a seen union) ruled out; stop if (b) needs a non-weakening change to an
existing printed statement or excludes a program.

Finding (not implemented, the case stays in `_ => []`): (b) cannot keep the two printed
statements.
- An exclusive byte of a union field has the empty counter in the union's storage (`bkslots`,
  `union_excl`): nothing at the backend `γ :: bk` of the field can own it; the leaf that owns
  it owns it in memory at any backend (`lty_xleaf`). The interpretation of `SumAnyLty` at the
  current variant `j` (`sum_any_bnodeb`) is the rest bytes of `j` (`enum_rest_atb bk`: `bkbytes
  bk`, tokens at `γ :: bk`) and component `j` at `bk`; the other components own nothing. Every
  byte of the enum is a byte of the rest of `j` or of the payload of `j`.
- So the extra bytes of the over-approximation (those of other components that are not
  exclusive bytes of component `j`) are, at variant `j`, owned by the rest of `j` or by
  component `j`, both at tokens of `γ`: the ghost step has no owner for them outside the
  counting. Moving them out needs (i) a changed `sum_any_bnodeb`: the rest of `j` owns the
  bytes of the static exclusive set outside the payload of `j` in memory (`enum_rest_atb []` at
  those bytes), (ii) the extra bytes outside the payload of `j`: the other components' exclusive
  bytes inside the payload of `j` must be exclusive bytes of component `j` (for `enum E {
  A(&mut u32), B(u64) }` with `A` blocked, the conversion at variant `B` fails), (iii) the union
  fields above the hole without valid siblings covering the extra bytes (their counters at
  count 1, as `pctx_obgownb_xexch` needs `PctxUExcl K`). (ii) and (iii) are new premises of
  `tctx_oplace_sum_sumany`, `type_sum_sumany_vplace_instr` (and the internal
  `oplace_elt_sum_sumany_rc`, `vplace_conv_sum_sumany`) below a seen union: not pure weakenings.
  An inclusion form of `hole_xok` does not help: a union must know exactly the bytes owned in
  memory (an undercount leaves a byte both in the storage and in a blocked leaf's borrow, an
  overcount leaves a byte of a token-holding leaf without a counter).
- The example `match u.a { Some(ref mut x) => r = x, None => r = &mut other }` below a seen
  union is not typable today either: the conversion of the `Some` path has component `i = Some`
  with exclusive bytes, which `PctxNoExclBlockedUnderUnion K [lty_excl (lts +!! i)]` rejects.
  Option (a) would reject the `None` path as well; today's rules reject the `Some` path.

Options for the user:
1. (b') the over-approximation with (i) and the computed premises (ii), (iii) on the join rules
   below a seen union (`PctxNoExclBlockedUnderUnion`-style, decided by computation, true on
   every path without such a union step). Typable then: `Option<&mut T>`-like enums (the
   payload of the other variants holds no exclusive byte of another component); not typable:
   joins below a seen union where a blocked component's bytes overlap the non-exclusive
   payload of the current variant, or a valid sibling field covers them. Internal work:
   `sum_any_bnodeb`, a partial version of `pctx_obgownb_xexch`/`_xret` (a subset of the bytes
   of the hole, count 1), the two join rules. Several rounds.
2. Exclusive bytes as a function of the value (the variant of each `SumAnyLty` node): exact, no
   new premise on the join rules; the frames' `Xh` and the union nodes' slots depend on the
   value of the hole. A large redesign of the frames (`pctx_obgownb`, `pctx_sexcl`).
3. Keep `SumAnyLty` at `[]` (today): the column of the `Some` payloads of a union field of the
   elements (the R8.2 example) stays untypable below a union.

### R8.2 (not started; waits for the `SumAnyLty` decision for its enum-payload part)

The column absorb/unblock through a union field into the slice place of an array or an enum
payload, and the example `union U { a: Option<u32>, b: u64 }` in `v: &mut [(U, u32)]` (the `Some`
payload of `v[i].0.a` borrowed while `v[k].1` is written). The enum payload part needs the
`SumAnyLty` case of `lty_excl` (above). The array part (a column of the slice place of an array
below a union field: `pctx_hlen K = Some n`) needs new rules (no existing rule reaches it: the
existing column rules at a seen union are at `pctx_hlen K = None`, or at the whole referent of a
unique borrow) and a partial exchange at the union node: the bytes of the column move between
the union's counting and the blocked leaves (a version of `pctx_obgownb_xexch`/`_xret` for a
subset of the bytes of the hole, whose counters are at count 1: no valid sibling covers them).

## Round 9 (branches `slice-leftovers-9` (clean states) and `slice-leftovers-9-wip`, from `origin/main` 91226de8)

Scope (coordinator, 2027-01-02): the vexcl examples 1, 3, 4 (and 2) of `design_docs/vexcl-design.md`
§4; then R8.2's array part; then the rest of the queue (round 7's remaining items).

### R9.1 The vexcl examples (joins of enums at any variant below a union field)

examples/union_sum_join.v (new). No new rule, no changed rule: the joins below a seen union
hold after the vexcl merge (D4: `PctxNoExclBlockedUnderUnion` removed).
- `pick_a_type` (example 1): `match u.a { Some(ref mut x) => r = x, None => r = other }; *r =
  ( *r ).wrapping_add(1)` for `u: &mut U`, `union U { a: Option<u32>, b: u64 }`, `other: &mut u32`
  (one lifetime `'a`). (IL) at `b`, (U) at `a`; `type_case_vplace_deep` at `PUniq α (PUnionF …
  PHole)`; at `Some` the payload borrowed at `α` through `PSum` below the union field, `other`
  resolved, the join by `type_sum_sumany_vplace_instr`; at `None` the join by
  `type_sum_sumany_vplace_skips_instr` (2 steps) and `r = other`. The continuation gives `u` up
  at the joined place (`tctx_drop_vplace_uniq`, the enum at any variant below the union field)
  and increments `*r`. RustHorn's specification on the valid fields of the union.
- `pick_e_type` (example 3): `union W { e: E, raw: [u64; 2] }`, `enum E { A(u32), B(u64) }`
  (payloads overlapping across the variants): the same at `A`/`B`.
- `pick_po_type` (example 4): `union U2 { p: P, w: u64 }`, `struct P { o: Option<u32>, n: u32
  }`: the join at `p.o`, then `u.p.n = 3` (the write below the union whose sibling is the enum at
  any variant with a blocked payload), `*r` incremented.
- Internal choices: the join at the outer lifetime `α` instead of a local one (the Rust
  function's `r` has a local region; the typing with `α` is a valid choice since `u` is not used
  after the join), and `u` given up at the joined place instead of an `Endlft`/unblock/fold
  sequence (the unblock below a union in the `Some` variant is covered by other examples).
- Notes for such examples: the continuation specification that mentions `pctx_bset` is a
  definition with `simpl never` (`k_po_spec`): `pe_simpl_subst` (a `simpl`) does not finish on it
  otherwise; the transformer of the write at a union field is closed by `cbn [pctx_bset pctx_set
  pctx_get pctx_hole_offset pctx_in_region]; reflexivity` (as in round 7); in the final proofs,
  `cbn - [uniq_bor_future lty_rfn prfn_den]` keeps the future of the borrow (rewrite with
  `uniq_bor_future_eq` and `uniq_prvar_app_irrel` in the hypothesis), and `rewrite decide_True`
  does not match the dependent `if` of `lty_rfn_union`: `case_decide` instead. `cbn -[` is parsed
  as the notation `-[`: write `cbn - [`.
- Example 2 (the slice element, `v: &mut [(U, u32)]`, the match on `v[i].0.a`, `v[i].1 = 5`,
  `*r` incremented): the typing derivation goes through with the existing rules (focus of the
  element, (IL) and (U) at the focused element's union, `type_case_vplace_deep` and both joins at
  `PSliceAt … (PField … (PUnionF …))`, the write of `.1` at the focused element, `v` given up
  with the element focused). The proof of its RustHorn specification (the final value through
  the refinement of `SliceAtLty` after the write, `vals_den`) is not finished: it is on
  `slice-leftovers-9-wip` (examples/union_sum_join_slice.v, not in `_CoqProject`, with
  `Admitted`). What is left: the two cases of the final implication (the current value after
  `pctx_bset`/`pctx_set` at the focused element is a large computed term; a lemma computing it,
  as `vals_den`, is the way).

### R8.2's array part: assessed, not started

The column absorb/unblock for a slice place of known length below a union field (`union U { a:
[(u32, u32); 4], b: [u8; 32] }`, `&mut u.a[i].0` while writing `u.a[k].1`). What is needed:
- The absorb `type_vplace_slice_absorb_union_instr` / `ghost_vplace_slice_absorb_union`
  (slice_union_absorb.v) and the unblock rules have `is_Some (pctx_uend K) ∨ pctx_ltail K = true`:
  their proofs use `pctx_xseen K = false`. At `K = … PUnionF … (PAsSlice …)` the union above sees
  the hole at `pctx_hlen K = Some 4`, and the exclusive bytes of the hole change: from the focused
  element's column (`slty_vexcl (Some 4) (SliceAtLty lt px lt')`) to the columns of all 4
  elements (`SliceLty lt'`). So the frame's union node must give the counters of the column
  bytes of the other elements to their phantom blocked leaves: a partial version of
  `pctx_obgownb_xexch` (pctx_xacc.v:1024; it exchanges all the bytes of the hole, from `λ _, []`
  to `λ _, seq 0 (length fbs)`) for a subset `S` of the hole's offsets (`Xh` from `X0` to `X0 ∪
  S`, the bytes of `S` at count 1 under `PctxUExcl K`), and the reverse (`_xret`) for the unblock.
- New printed rules (new items): the absorb and the column unblock at `pctx_hlen K = Some n`
  below a seen union, with `PctxUExcl K` (no valid sibling covers the array), in `Uniq` mode
  first.
- Estimate: one round for the partial exchange and the absorb, one for the unblock and the
  example.

### Closing of round 9 (2027-01-02)

Closed after R9.1 (context budget). `make clean`, then `make -j16 vos`, `make -j16 vok` and
`make -j16`: no errors, no "Solve Obligations tactic returned error"; no `Admitted`/`admit` in
the sources of `slice-leftovers-9`. `make interface-axioms`: `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (379 checked theorems); every
`!assumptions` module is in `!require-only`. `tools/interface/closure_check.py`: 0 missing. The
regenerated interface is committed.

#### Printed changes against `origin/main` (91226de8), final classification

| items | change | class |
|---|---|---|
| `pick_a_type`, `pick_e_type`, `pick_po_type` (examples/union_sum_join.v) | new examples | new items |

No existing printed statement changed: the diff of `design_docs/interface.md` against
`origin/main` has the status lines only (the count of checked theorems 376 to 379).

### Remaining items (not done on `slice-leftovers-9`)

1. Example 2's specification proof (above, on the WIP branch).
2. R8.2's array part (above); its enum-payload part (a column of `Some` payloads of a union field
   of the elements) also needs the partial exchange.
3. The `Owned` form of `unblock_tctx_vplace_slice_col_sumany` (plan in round 7).
4. Stage 9, the rest: the field-focused column unfold; shared fields through union columns.
5. Prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`).
6. The D3 (b) freeze (plan in `design_docs/slice-unfold-handover.md`).
7. Arrays that are struct fields (`&mut s.a[i].0`; plan in `design_docs/slice-unfold-handover.md`).
8. The column unblock at a split part in `Owned` mode below a unique borrow without a box.
9. The split-part version of the element-wise rules (optional).

## Round 10 (branch `slice-leftovers-10`, from `origin/main` 45e3644b)

Scope (coordinator, 2027-01-02): vexcl example 2; R8.2's array part; then the rest of the queue.

### R10.1 vexcl example 2: the join at the union field of a focused slice element (done)

examples/union_sum_join_slice.v (from the draft b434af5d of `slice-leftovers-9-wip`, now in
`_CoqProject`): `pick_at_type`, `match v[i].0.a { Some(ref mut x) => r = x, None => r = other };
v[i].1 = 5; *r = ( *r ).wrapping_add(1)` for `v: &mut [(U, u32)]`, `union U { a: Option<u32>, b:
u64 }`. The RustHorn specification is proved (no new rule). Lemmas of the proof:
- `cur_write`: the current value of `v` after the write of `v[i].1` (`pctx_bset`/`pctx_set` at
  `PUniq α (Kel1 α vi)`) is `<[ii := -[phd (nth ii cur wE); 5]]> cur` (at `ii = px_len
  (VariableLength vi) 0 < length cur`); `fut_write`, `fut_irrel`: the future value depends on the
  prophecy variable only (`uniq_prvar_app_irrel`, the proof irrelevance of the inhabitant).
- `vals_den` (from the draft): the values as Rust sees them of the refinement of the
  `SliceAtLty` after the write.
- Notes for such proofs: after `destruct a0 as [[]|[a|[]]]` (the variant), `simpl` then
  `rewrite /k_at_spec; cbn - [uniq_bor_future lty_rfn prfn_den pctx_bset pctx_set]` keeps the
  goal small; the element types of the rules differ syntactically from those of the
  specification (`structₛ EL ([] ++ …)`), so `lia` does not identify `length ys` across them
  (use `exact`), `destruct (nth k ys wE) … eqn:Hn; rewrite ?Hn` instead of `destruct`, and
  `rewrite uniq_bor_future_eq` fails where `rewrite /uniq_bor_future /=` and `proof_irrel` on
  the two inhabitants work; `blk_lookup_opt` at a symbolic path: `cbn; by rewrite decide_True`.
  A `do'` binder breaks the parser (`do` is a keyword).

### R10.2 R8.2's array part: implemented, stopped at a design question

Done (internal lemmas and rules, nothing printed):
- pctx_xacc.v: `pctx_svexcl_app` (the exclusive bytes of a region context at `X' ≡ₚ X ++ Z`, with
  the bound on `Z` only; `pctx_svexcl_perm` is its corollary at `X = []`), and the partial
  exchange `pctx_obgownb_xexchp`: the bytes `fbs` at the offset `k` of the hole at the backend of
  the hole, below unions without valid siblings (`PctxUExcl K`), give the bytes at the backend of
  the root and the frame at `λ _, X1` for any `X1 ≡ₚ X0 ++ seq k (length fbs)`; it outputs
  `pctx_ufit K nh`. With `fbs = []` it is the permutation invariance of a frame's exclusive
  bytes.
- slice_uniq_place.v: `uniq_hole_conv_cpd_rfnmFI` (the conversion of a compound referent, not at
  a fat position); `uniq_hole_conv_slice_rfnmFI` is its corollary (same statement).
- slice_union_arr.v (new): `obown_ucpos_phantom_bk` (the phantom blocked leaf of an element at
  any backend: the bytes of the leaf at the backend of the element, and the element from these
  bytes in memory), `big_sepL2_fold_upd` (a pass over the elements of a node threading the
  frame), `asslice_absorb_union_bconv` (the absorb at `pctx_plug Ka (AsSliceLty n tya
  (SliceAtLty lt px lt'))` at the backend `[]`: the frame of `Ka` goes from the exclusive bytes
  `col_mix … 0` to `col_mix … n`, one element per step), `asslice_ucpos_bconv` and
  `vhole_conv_asslice_ucpos_rfnI` (a conversion at the slice place of an array below union
  fields at the same refinement whose exclusive bytes are a permutation of the old ones), and
  the rules `ghost_vplace_asslice_absorb_union` / `type_vplace_asslice_absorb_union_instr`,
  `ghost_vplace_asslice_focus_blk_union_path` / `type_vplace_asslice_focus_blk_union_path_instr`,
  `ghost_vplace_asslice_unfocus_blk_union` / `type_vplace_asslice_unfocus_blk_union_instr`
  (premises: `pctx_ucpos Ka`, `PctxUExcl Ka`, `is_Some (pctx_uend K) ∨ pctx_ltail K = true`, and
  those of the existing `asslice` rules; the focus/unfocus ones without concatenation steps).
- Internal choices: the exchange at constant `Xh` (the general ones by
  `pctx_obgownb_xh_hlen`); the frame's permutations by `pctx_obgownb_xexchp` at `[]` instead of a
  separate permutation lemma for frames; the conversions at the hole of `K` (the union
  referent, where no union sees the hole) with the frame of `Ka` opened inside
  (`ltype_obown_gplug_open`).

Finding (why stopped): a focused element is not well formed below a union field. `lty_wknode`
requires `wp_meta s = true` at `SliceAtLty` (the program has the metadata of the slice);
`wpos_child` (the position of a union field) sets `wp_meta` to `false` and `wpos_slice` (the
slice place of an array) keeps it. So `type_vplace_asslice_focus_path_instr` (and the const and
`blk` forms) cannot be applied below a union field: in the draft example (`union U { a: [(u32,
u32); 4], b: [u8; 32] }`, `&mut u.a[i].0` while writing `u.a[k].1`) the typing goes through the
invalidation of `b`, the unfold at `a`, `type_unfold_vplace_asslice_instr` and the unfold of the
elements, and stops at the focus on `u.a[i]`: its premise `wp_meta (pctx_pos (PUniq α (PUnionF
UL Utl +[None; None] 0 wA PHole))) = true` is `false = true`. The new rules are sound but not
reached, so they are not in the manifest.

Design question for the user: should the slice place of an array have the metadata of its
slice wherever the array is (its length `n` is static; the program of the place is `PEUnsize n`,
whose metadata is the constant `n`)? That is a change of the printed `wpos_slice` (or of the
position of `AsSliceLty`'s child in `lty_wfg`, and `pctx_gpos` at `PAsSlice`), a weakening of the
well-formedness but a change of printed definitions; the soundness obligations are at the uses
of `wp_meta` (the index checks of `PEIndex` against the metadata). With it, the example and the
unblock (a partial `pctx_obgownb_xret`, the reverse exchange) are the remaining work of R8.2's
array part. The same question concerns remaining item 6 (arrays that are struct fields: a field
that is not the unsized tail of a struct has no metadata either, `wpos_field`). Note: the record
of the `wp_meta` premise in `design_docs/slice-unfold-handover.md` ("no example and no Rust program
loses the focus") does not hold for arrays at a union field or at a field that is not the tail of
a struct (`u.a[i]`, `s.a[i]` with `a: [T; n]`).

### Remaining items (not done on `slice-leftovers-10`)

1. R8.2's array part: the decision above; then the example, the column unblock below a union
   field (partial `_xret`), the manifest entries of the new rules. Its enum-payload part (a
   column of `Some` payloads of a union field) also needs the partial exchange.
2. The `Owned` form of `unblock_tctx_vplace_slice_col_sumany` (plan in round 7).
3. Stage 9, the rest: the field-focused column unfold; shared fields through union columns.
4. Prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`).
5. The D3 (b) freeze (plan in `design_docs/slice-unfold-handover.md`).
6. Arrays that are struct fields (`&mut s.a[i].0`; plan in `design_docs/slice-unfold-handover.md`).
7. The column unblock at a split part in `Owned` mode below a unique borrow without a box.
8. The split-part version of the element-wise rules (optional).

### Closing of round 10 (2027-01-02)

`make clean`, then `make -j16 vos`, `make -j16 vok` and `make -j16`: no errors, no "Solve
Obligations tactic returned error"; no `Admitted`/`admit` in the sources. `make interface-axioms`:
`functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (380
checked theorems); every `!assumptions` module is in `!require-only`.
`tools/interface/closure_check.py`: 0 missing. The regenerated interface is committed.

#### Printed changes against `origin/main` (45e3644b), final classification

| items | change | class |
|---|---|---|
| `pick_at_type` (examples/union_sum_join_slice.v) | new example | new item |

No existing printed statement changed: the diff of `design_docs/interface.md` against `origin/main`
has the status lines only (the count of checked theorems 379 to 380). The rules of
slice_union_arr.v are not printed (see R10.2).

## Round 11 (branch `slice-leftovers-11`, from `origin/main` d86db771)

Scope (coordinator, 2027-01-02): the items that do not depend on the pending question on the
metadata of the slice place of an array (`wp_meta` at `PAsSlice`; R8.2's array part and arrays
as struct fields are not touched, nor `wpos_slice`, `pctx_gpos`, `lty_wknode`, `lty_wfg`), in
order: the `Owned` form of `unblock_tctx_vplace_slice_col_sumany`; the rest of stage 9; the
prophecy-dependent `&mut` referents in column form; the D3 (b) freeze; the `Owned` unblock at a
split part below a unique borrow without a box; the split-part element-wise rules.

### R11.1 The `Owned` form of `unblock_tctx_vplace_slice_col_sumany` (`Box<[(Option<u64>, u64)]>`) (done)

slice_enum_unblock_own.v (new). The plan of round 7, with these internal choices:
- `col_unblock_bytes_at` (slice_unblock_own.v, internal): the byte lemma of the `Owned` column
  unblock for any element place types `lt`, `lt'`, with the offset `off j y`, the written bytes
  `Fb j`, the old mask piece `Lo j y` (of the length of `Fb j`) and the mask with an unblocked
  leaf `M0 j y` as parameters, the element masks given by `lty_rfn lt` and `lty_rfn lt'`.
  `col_unblock_bytes_gen` is now its corollary (same statement; its proof of about a hundred
  lines is replaced by the instantiation), so `col_unblock_bytes` and the union form are
  unchanged.
- The position of the column is reached by the fields of structs only (`pctx_fields Ke`,
  `pctx_fields Kc`, no box below the column): every element at variant `j` has its leaf in the
  region of the element, which is what the byte lemma needs. The `Uniq` rule keeps `pctx_cpos`
  (boxes allowed); the `Owned` form with boxes inside the elements (out of the region the tree
  of the element does not change, as `elem_col_unblock_cposs_gen` records) is a remaining item.
- `elem_col_unblock_cposs_own` (the leaf at a `pctx_cposs` position in the region: the proof of
  `elem_col_unblock_cposs_gen` keeping the old bytes `bπ` of the leaf and the byte facts of
  `pctx_obgown_change`), `pctx_cposs_umsep`, `elem_bmask_leaf_cposs` (the mask plug law there).
- Section `sumany_own`: `sumany_col_off` (the offset of the leaf of an element at variant `j`, `0`
  otherwise), `sumany_col_lo`, `sumany_col_m0` (the masks of the byte lemma per element),
  `elem_col_unblock_sumany_own` (at variant `j` through `obown_sumany_at` and
  `elem_col_unblock_cposs_own`; at another variant nothing changes and nothing is written), the
  list and node lemmas (`elems_col_unblock_sumany_own`, `slice_col_unblock_sumany_own`, with the
  receipt `R` of the union form: `d' ≤ d ∨ m + S d' ≤ R'`, because the element at another variant
  gives no receipt), `elem_bmask_sumany_old`/`_new`.
- The equalizer of an element is on options of pairs (the final value and the old bytes of the
  blocked leaf, at variant `j`); `big_sepL_omap_dep_pair` gives the dependency of the shared
  values for `proph_eqzs_use_guarded_i`.
- **New printed definition** (new item) `vplace_sumany_col_finb`: the bytes recorded for the slice
  in the box after the unblock: as `vplace_col_finb`, at the offset of the leaf in the payload
  (`pctx_hole_offset (pctx_app Ke (PSum EL tyl j a Kc)) y`) of every element at variant `j` whose
  blocked leaf was lent from (`PlaceProph`); the other elements keep their bytes.
- **New rule** (new item) `unblock_tctx_vplace_slice_col_sumany_own`: after `κ`, `SliceLty
  (pctx_plug Ke (SumAnyLty EL lts'))` to `SliceLty (pctx_plug Ke (SumAnyLty EL lts))` at
  `pctx_box_tail K = true`; premises `pctx_fields Ke`, `pctx_fields Kc`, `lts +!! j = pctx_plug Kc
  (OfTy ty)`, `lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))`, `pctx_hnsl K`,
  `pctx_lft K ⊓ ty_lft ty` alive, `Sized 𝔄`, `Sized 𝔇`; the spec of
  `unblock_tctx_vplace_slice_col_sumany` with `pctx_bset K x.1 0 (vplace_sumany_col_finb …)`.
  The proof is that of `unblock_tctx_vplace_slice_col_union_own` with the sumany pieces of the
  `Uniq` rule (well-formedness, receipts, reservations, patterns, the ghost ownership split).
- examples/slice_enum_unblock_own.v (new): `bump_some_box_type` (`fn bump_some_box<'a>(b: &'a mut
  Box<[(Option<u64>, u64)]>, i: usize, k: usize) { 'β: { match b[i].0 { Some(ref mut x) => { b[k].1
  = b[k].1.wrapping_add(1); *x = 5; } None => {} } } }`): the box unfolded, the column lifted,
  the focus, `type_case_vplace_sumany_deep`; at `Some` the payload borrowed at `β`, the absorb
  `type_vplace_slice_absorb_sumany_instr` at `pctx_ltail`, the write of `b[k].1`, `*x = 5`, the
  unblock by the new rule, `b` given up with the column lifted; at `None` the unfocus and `b`
  given up. RustHorn's specification on the slice in the box (at `Some` the element `i` has `5`
  and the element `k` has `.1` incremented; at `None` unchanged).
  Notes for such proofs: `simpl` on the whole final transformer does not finish within 50 minutes
  (it did in the `Uniq` example); `cbn [compose id trans_upper trans_tail psepl psepr papp]`, the
  destruct of the borrow, `cbn [Ol to_xsum phd psepr plookup compose id fin_S_inv]` at each
  variant (the local definition `Ol` must be unfolded for `to_xsum`), then `fold (px_len
  (VariableLength vk) 0) in H` (one hypothesis per `fold`) before `rewrite Hkk`; inside a bullet
  `-`, nested bullets need `+`; `lia` does not identify `length ys` across the element types of
  the rules and of the specification (`exact Hk`).

### Stage 9, the rest: assessed, not started

- The field-focused column unfold (`union_keep_only f`): no element-wise conversion framework
  changes the value (`elem_conv`, `elem_convU`, `elem_convV`, `elem_conv_noview` keep it). The
  column form of `vplace_conv_union_leaf_drop` (`y' = (y.1, pset y.2 j None)` per element, with
  `syn_nocell (𝔄l !!ₗ j)`) needs a new framework `elem_conv` with a value function (in `Uniq` mode
  the body of the borrow switched for every element, as the column fold does with
  `cpd_rebody_gen`); then the invalidations of every field but `f` and
  `type_vplace_slice_union_unfold_at_instr` at the mask of `f` give `union_keep_only f`. About a
  round; the example is u1 with elements of different valid fields.
- Shared fields through union columns (`&a[i].0.x`): the share-absorb at a `pctx_ucpos` position
  (the shared leaf at the backend of the union field); not assessed further.

### Remaining items (not done on `slice-leftovers-11`)

1. Pending the user's decision on the metadata of the slice place of an array (`wp_meta` at
   `PAsSlice`): R8.2's array part (slice_union_arr.v; the example, the partial `_xret`, the
   manifest entries) and arrays that are struct fields (`&mut s.a[i].0`).
2. The `Owned` form of the sumany column unblock with boxes inside the elements (`pctx_cpos Ke`,
   `pctx_cpos Kc` instead of `pctx_fields`; below a box the tree of the element does not change).
3. Stage 9, the rest (assessed above): the field-focused column unfold; shared fields through
   union columns.
4. Prophecy-dependent `&mut` referents in the column form (`syn_pindep 𝔇 = false`, the D3 (b)
   phantom).
5. The D3 (b) freeze (plan in `design_docs/slice-unfold-handover.md`).
6. The column unblock at a split part in `Owned` mode below a unique borrow without a box (plan in
   round 3).
7. The split-part version of the element-wise rules (optional).

### Closing of round 11 (2027-01-02)

`make clean`, then `make -j16 vos`, `make -j16 vok` and `make -j16`: no errors, no "Solve
Obligations tactic returned error"; no `Admitted`/`admit` in the sources. `make interface-axioms`:
`functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (381
checked theorems); every `!assumptions` module is in `!require-only`.
`tools/interface/closure_check.py`: 0 missing. The regenerated interface is committed.

#### Printed changes against `origin/main` (d86db771), final classification

| items | change | class |
|---|---|---|
| `unblock_tctx_vplace_slice_col_sumany_own` | new rule (the column unblock through an enum at any variant in `Owned` mode) | new item |
| `vplace_sumany_col_finb` | new definition (the bytes recorded in the box after that unblock) | new item |
| `bump_some_box_type` (examples/slice_enum_unblock_own.v) | new example | new item |

No existing printed statement changed: the diff of `design_docs/interface.md` against `origin/main`
has the new items, two moved source locations (slice_unblock_own.v) and the status lines only.

## Metadata of the slice place of an array (branch `slice-leftovers-meta-wip`, from `origin/main` 946a21c1)

Scope (user decision of 2027-01-02): `wpos_asslice` (the slice place of an array always has the
metadata of its slice) in `pctx_gpos` at `PAsSlice` and in the `AsSliceLty` case of `lty_wfg`;
then R8.2's array part and arrays that are struct fields.

### State: stopped at a design question (nothing printed committed)

Done on the WIP branch (no `Admitted`; `make -j8 vos` passes; proofs not all repaired):
- lty_wf.v: `wpos_asslice` as approved, used in `lty_wfg` (`AsSliceLty`) and `pctx_gpos`
  (`PAsSlice`); the `wpos` comment; `lty_wfg_vshape` repaired; `pctx_nendm_of_wfg` (below).
- The consequence found: `lty_wknode` allows a split at `EndLength` wherever `wp_meta` holds, so
  below `wpos_asslice` the slice place of an array may now be split at `EndLength` also below a
  union field (and at a field that is not the tail of a struct). Before, the region of a union
  (from the union field down to the next pointer) had no such split (`pctx_nend`, a conjunct of
  `pctx_tpmok`, hence of `PctxSwf`, derived from `lty_wf` by `pctx_swf_of_wfg` for every place
  rule). Internal repair started: `pctx_nendm m K` and `pctx_hoffsetm m K` thread the static
  length `m` of the slice below `PAsSlice` (as `pctx_sexcl` does), with the notations
  `pctx_nend K`/`pctx_hoffset K` at `None`; `pctx_hole_offset_hoffsetm`,
  `pctx_thin_ptr_hoffsetm`, the `pctx_sexcl`/`pctx_svexcl` lemmas at the length `mx`,
  `pctx_nendm_of_wfg` (with `wp_view s = false` and `wp_part` at a known length).
- The blocker: `lty_vknown` (printed; the knownness of the bytes of the fields of a union in its
  view, `view_union`'s `nu`) of `ConcatLty l r (EndLength k)` requires `lty_excl r = []`. With an
  `EndLength` split in a union field, a write that removes the exclusive bytes of a hole in `r`
  (`hole_bok` in `view_pctx_acc_gen`, place_res_ops.v) turns the field from unknown to known, and
  the union view then needs `X ⊆ union_excl` for the new known field, which does not follow:
  `lty_vknown_plug_eq` is false there (its proof fails at the `PAsSlice` case).

### Options for the user

- (a) Keep `EndLength` splits out of the slice place of an array where the array has no metadata:
  e.g. the `AsSliceLty` case of `lty_wfg` also requires, when `wp_meta s = false`, no split at
  `EndLength` in `lt'` (a new conjunct; `pctx_nend` and `lty_vknown` unchanged, the internal
  length threading above is then not needed). No Rust program is excluded: at a static length
  `n` a split at `EndLength k` is the split at `ConstLength (n - k)`.
- (b) A known-length form of `lty_vknown` (`slty_vknown m`, no `EndLength` condition below
  `AsSliceLty`): a change of a printed definition that strengthens the union-view invariant
  (`nu`), with the proofs of every union view to redo; much larger.

Recommendation: (a).
