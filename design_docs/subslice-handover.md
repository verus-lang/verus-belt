# Subslice implementation: handover

Branch `subslice` (worktree `~/verus-belt-subslice`), based on
`memory-model` d349ba5b, with `memory-model` b3f0ac7f merged in (memory guard of
`tools/coqc-timeout`). Design: `design_docs/subslice.md` (decisions in §7; deviation 7.1).
Pushed to `share` after every stage.

## Done

- A1 (796e0911): `AsArrayLty`/`PAsArray`/`PEAsArray` in every fixpoint and induction lemma.
- A2 (901fdbb2): conversions between a nonempty sub-slice and the array of its elements.
- A3: `PjSubslice from to from_end`, `sub_len`, `sub_wit`, the contexts `Ksub`/`Kss`
  (`place_proj_base.v`); `pu_subslice_uarr` with the ghost steps
  `proj_subslice_uarr_unfold`/`_fold` (`place_proj.v`); views of `AsArrayLty`/`PAsArray`
  (`lty_vin`, `pctx_vin`, `pctx_feq`, `shr_pctx_view`, `shr_view_array_of_elems`) and
  `pj_subslice_array` with its cases in the `proj_ctx` lemmas; the cases of `solve_proj_unf`
  and `solve_proj_ctx`; examples `read_rest`, `borrow_mid`, `share_mid`
  (`examples/subslice.v`); manifest. Deviation 7.2 in `subslice.md`.

- B1 (narrow, user decision option 1; deviation 7.3 in `subslice.md`): `prfn_list` of a leaf
  `inl (PlaceIn xs)` is the list of its elements; `slice_join sh es` re-joins the refinement of a
  part from its elements (`ltype.v`); the parts of `ConcatLty` are interpreted at a fat position
  (`v = true`) with the refinements of their shapes (`concat_node`/`concat_bnode`/view take
  `lty_rshape` of the parts); leaf parts (`lty_pshape`) are admitted as siblings of the hole in
  `pctx_swf`, `pctx_in`, `pctx_read`, `pctx_ogown`, `pctx_obgown`; `slice_bytes_unblock` at
  `v = true` for any `prfn_sjok` refinement. `lty_wfg` is unchanged: leaf parts are well-formed
  only in views. Rules `tctx_vplace_shr_slice_to_ofty`/`_ofty_to_slice` (`place_slice.v`);
  examples `view_rest`, `view_rest_back` (`examples/subslice.v`).

- B2, step 1 (deviation 7.4 in `subslice.md`): `pj_subslice_slice` (`PjSubslice from 0 true` on
  a slice: the right part `PConcatR (SliceLty ty) K (ConstLength from)`, hole
  `OfTy (slice_ty ty)`) with its cases in the `proj_ctx` lemmas and `solve_proj_ctx`;
  `pctx_rtail` (right parts below a shared reference) as a disjunct of `pctx_stail`, the share at
  it (`type_share_vplace_shr_rtail`, `place_fat.v`); examples `share_rest`, and
  `share_box_rest`/`share_uniq_rest` (the pointee of a box or the referent of a unique borrow
  shared and blocked as a whole, the part shared from its view) (`examples/subslice.v`).

## Known pitfall (the 2026-12-02 crash)

The machine crash was a runaway elaboration of the statement of `read_rest`:
`parray_set 3 (sub_wit 3) …` with the element type of `sub_wit` left implicit makes Coq unify
`~~ (arrayₛ 3 ?𝔄)` with `plist ~~ (replicate 3 i32ₛ)`, which takes more than 15 GB. Always
give the element type: `sub_wit (𝔄:=i32ₛ) 3`.

The tactics match `array_ty ?n _` syntactically: give the type of the root as `array_ty n ty`,
not as a local definition (`A4`), in the arguments of the rules.

## Next steps

- Deferred (user decision 2026-12-02): the rest of B2 (blocking only a part), with D6/B3;
  see `subslice.md` §7.5. B3 and C deferred.
- Merged into `memory-model` (see the merge commit).
