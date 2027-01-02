# Value-dependent exclusive bytes (vexcl): handover

Branches: `vexcl` (clean states), `vexcl-wip` (non-building work in progress), from
`origin/slice-leftovers-8` (4fd64b9d) with `origin/vexcl-design` merged
(`design_docs/vexcl-design.md`). Paths are relative to `src/lambda_verus/typing/`.

## User decisions (2027-01-01)

D1–D7 of `design_docs/vexcl-design.md` §7 approved as recommended:
- D1 (a): the parameter is the place's refinement `r: prfn 𝔄` (structure only); the value form
  is derived through `lty_rfn`.
- D2 (a): the length parameter `m` of round 8 is kept.
- D3 (b): the printed `lty_excl` gets the `SumAnyLty` case, the static over-approximation
  (every component at its offset), used only as an emptiness test (neutral printed change).
- D4 (a): `PctxNoExclBlockedUnderUnion` is removed from the 11 printed rules of the design and
  the class is deleted (pure weakenings).
- D5 (a): `hole_xok` at values, guarded by the rule's relation (and the variant of the old
  hole).
- D6 (a): right after R8.1, before R8.2.
- D7 (a): examples 1, 3, 4 of the design's §4, plus example 2 (the slice element) if it needs
  no new rules.

## Stage V1 (ltype.v): done

- `slty_excl`: new case `SumAnyLty EL lts` (D3 (b)): `concat (imap (λ j ks, (λ k, enum_offset
  EL 𝔅l j + k) <$> ks) (hcmap (λ _ lt, slty_excl None lt) lts))`.
- `slty_vexcl m lt : prfn 𝔄 → list nat`: the cases of `slty_excl`, each child at the
  refinement that `ltype_obownb` gives it (struct fields `rs`, the payload of a sum, the
  component `j` of `to_xsum s` for `SumAnyLty`, the elements `prfn_list r !! j` of slices,
  `slice_join (lty_rshape _) (take/drop …)` for the parts of a split, `parray_to_list` for
  `AsSliceLty`, `arr_join` for `AsArrayLty`, the entries `rs -!! j` of a union). At a
  refinement of another shape (where the node is `False`) the value is the static one.
  Internal choice: the static fallback (not `[]`) at such refinements, so that
  `slty_vexcl_static` holds at every refinement.
- `ults_vexcl lts rs` (the fields' lists at the entries), `ults_rvexcl`, `lty_vxexcl lt r :=
  λ m, slty_vexcl m lt r` (the `Xh` of a frame).
- `lty_sumany_free` (no `SumAnyLty` outside pointees), `slty_vexcl_static` (then
  `slty_vexcl = slty_excl` at every refinement), `slty_vexcl_sub` (the exclusive bytes at a
  refinement are among the static ones), `slty_vexcl_nil`, `union_excl_sub`,
  `ults_vexcl_lookup(_inv)`, `hcmap_hzip_hmap(_lookup(_inv)|_sub)`.
- `union_cnode UL bk cs Xs p r …`: `Xs` is a function of the entries
  (`plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → list (list nat)`), evaluated at the `rs` the node
  destructs; `ltype_obownb`/`ltype_own_ogcp` pass `ults_vexcl lts`. `view_union` keeps the
  static `ults_excl` (views contain no `SumAnyLty`).
- `union_owned_bytes_unblock` repaired (`ults_vexcl_lookup_inv`).

## Stage V2 (lpath.v, bmask_plug.v, pctx_tree.v, pctx_acc.v, pctx_xacc.v): done

Done:
- lpath.v: `hvexcl lts rs` (struct fields at their refinements), `slty_vexcl_struct`,
  `hvexcl_app`, `hvexcl_cons`, `ults_vexcl_set`, `ults_vexcl_insert_pset`,
  `ults_vexcl_insert_uentries_pset`, `slty_vexcl_rsblk`.
- lpath.v: `pctx_svexcl m K x ζm q Xh`: `pctx_sexcl` with the siblings at their refinements
  (`lty_rfn` at the values in `x`, at `ζm` and the paths of the frame: exactly the refinements
  at which the frame owns them, so the plug lemma needs no independence of `ζm`/`q`); `[]` at
  a sum or union step whose value is of another variant (the frame is `False` there).
  `pctx_vexcl`, `uf_vexcl os i K xs y ζm q Xh` (the fields' lists at a `PUnionF` step:
  `<[i := pctx_vexcl K y ζm (fcode i ++ q) Xh]> (ults_vexcl os (uentries_rfn os ζm q xs))`),
  `pctx_svexcl_union`, `pctx_svexcl_ext`.
- lpath.v: `slty_vexcl_plug`: `slty_vexcl m (pctx_plug K lt) (pctx_rfn K x ζm q r) =
  pctx_svexcl m K x ζm q (lty_vxexcl lt r)` under `pctx_in K x`, `pctx_swf K`,
  `prfn_lshape lt r` (`PAsArray`: a hole of shape `RSBlk` by `slty_vexcl_rsblk`, otherwise
  `arr_join_split`).
- lpath.v: the `PUnionF` step of `pctx_obgownb`: slots and `uxnd` at `uf_vexcl os i K x.2 y ζm
  q Xh`. The static `pctx_sexcl`/`pctx_excl`/`slty_excl_plug`/`lty_excl_plug` are still in the
  file (used by not yet repaired files: place_res_ops.v, slice_*; delete them once unused).
- bmask_plug.v: `pctx_svexcl_bset` (the bytes recorded above the hole are not read),
  `uf_vexcl_bset`, `pctx_svexcl_xset`; `pctx_in_bset` moved here from place_own.v (used by
  pctx_acc.v).
- pctx_tree.v: `ltype_obown_union_field` at `slty_vexcl None C rC` and `ults_vexcl os
  (uentries_rfn os ζm q x.2)`; `ltype_obown_gplug_open`/`_close` with the frame at
  `lty_vxexcl lt r` (union case by `slty_vexcl_plug`, `pctx_in` from `pctx_obgownb_in`);
  `pctx_obgown_ochange` (union case: `uf_vexcl_bset`).
- pctx_acc.v:
  - `slty_excl_forget` has the `SumAnyLty` case; `slty_vexcl_forget`, `lty_vxexcl_forget`,
    `lty_vxexcl_xleaf`.
  - `lty_topin lt y` (the top-level variant of a sum place) and `ltype_obownb_topin` (the node
    at `lty_rfn lt y` gives it).
  - `hole_rxok K lt r lt' r'` (refinement level: `pctx_xseen K → slty_vexcl (pctx_hlen K) lt'
    r' = slty_vexcl (pctx_hlen K) lt r`), used by the closers; `hole_xok K lt lt' R` (value
    level, D5 (a): for all values `y y'` related by `R` at which the old hole may be owned,
    `lty_topin lt y`, the equality at `lty_rfn lt y ζm q` and `lty_rfn lt' y' ζm q`);
    `hole_xok_rxok`, `hole_xok_mono`, `hole_rxok_of_eq`/`hole_xok_of_eq` (now with the
    premises `lty_sumany_free lt`, `lty_sumany_free lt'`), `hole_rxok_of_nil`,
    `hole_xok_of_nil`, `hole_xok_unseen`, `pctx_svexcl_noreg`, `pctx_vexcl_noreg`.
  - `pctx_obgownb_xh`, `pctx_obgownb_xh_hlen` (union step through `uf_vexcl`),
    `pctx_obgownb_xok` (at `hole_rxok`, frames at `lty_vxexcl lt rh`).
  - `hole_xcond xb K lt r lt' r' p'` (the shared case is `hole_rxok K lt r lt' r'`),
    `hole_xcond_step`; `pctx_gcloser`'s condition `hole_xcond xb K lt r lt' r' p'`;
    `pctx_gclose_frame` takes `pctx_xseen K → slty_vexcl (pctx_hlen K) lt' r' = Xh (pctx_hlen
    K)`; `hole_xhook` at `lty_vxexcl lt r` (the returned `Xh'` at the new refinement, at
    `pctx_hlen K`); `hole_xhook_shared`; `pctx_acc_union` (the hole below a pointer: `Hex` by
    `slty_vexcl_plug`, `pctx_svexcl_noreg`, `pctx_svexcl_xset`, with `pctx_in K y` from the
    result of the access); `vroot_bown_gplug_open(_rfn)`/`_close`/`_close_retype` at
    `lty_vxexcl`.
  - `hole_xok_solve` (places without `SumAnyLty`: `hole_xok_of_eq` with the sumany-free
    goals by `simpl; tauto`, or at `pctx_hlen K` after `slty_vexcl_static`).

- pctx_xacc.v (checks completely):
  - `pctx_xfree K x ζm q n` (at the values, as `pctx_svexcl`: at a `PUnionF` step of the value
    `y` of the field, `pctx_vexcl K y ζm (fcode i ++ q) (λ _, [])`; `True` at a sum or union step
    of another variant); `pctx_xfree_ufit` takes `pctx_in K x`.
  - `elem_of_pctx_svexcl`, `elem_of_pctx_vexcl`, `pctx_svexcl_perm`, `pctx_vexcl_perm`,
    `pctx_vexcl_nodup` (premise `pctx_in K x`); the static `elem_of_pctx_sexcl`,
    `pctx_sexcl_perm`, `pctx_excl_nodup` are deleted (place_res_ops.v:2320, :2523 still use
    `elem_of_pctx_excl`: repair with `elem_of_pctx_vexcl`).
  - `pctx_obgownb_xexch`, `_xret`, `_xfree` at `uf_vexcl` (the siblings at
    `ults_vexcl os (uentries_rfn os ζm q x.2)`, `pctx_in K y` from `pctx_obgownb_in` of the inner
    frame); `union_excl_nosibs` at `ults_vexcl os rs`; `union_xr` at `ults_vexcl lts rs`.
  - `hole_xhook_excl` at `lty_vxexcl` (`lty_vxexcl_forget`, `lty_vxexcl_xleaf`,
    `slty_vexcl_forget`).
  - Section `vxeq` (end of the file): `lty_vxeq lt lt'` (the static equality `lty_xexcl lt' =
    lty_xexcl lt` and the equality of `slty_vexcl` at `lty_rfn` of every value, same map and
    path), `lty_vxeq_of_eq` (sumany-free places), `lty_vxeq_refl`, `lty_vxeq_xexcl`,
    `hole_xok_of_vxeq`, `slty_vexcl_concat_rfn` (the exclusive bytes of a split slice at its
    refinement, under `lty_rpshape` of the parts); tactic `vxeq_solve`.

Internal choices recorded:
- Two levels of the hole condition: the closers and frames at refinements (`hole_rxok`), the
  conversion frameworks at values with the rule's relation (`hole_xok K lt lt' R`). The guard
  of D5 (a) is `lty_topin lt y` (only the top-level variant: the only guard the join rules
  need, `SumLty i → SumAnyLty`), obtained from the old hole's ownership
  (`ltype_obownb_topin`) where a framework turns `hole_xok` into `hole_rxok`.
- `slty_vexcl` at a refinement of another shape is the static value (not `[]`), so that
  `slty_vexcl_static` holds at every refinement; `pctx_svexcl` is `[]` at a sum/union step of
  another variant (the frame is `False`), and the plug lemma is stated under `pctx_in K x`.

## Stage V3: done (clean `make -j16 vos && make -j16 vok`, round 3)

Statements repaired (all files elaborate):
- place_puniq.v: `vplace_conv_pre`/`vplace_conv_bmix` at `hole_xok K lt lt' (λ y y', P y ∧ f y y')`;
  `vplace_conv_sized` takes `hole_xok K lt lt' f`; `vplace_conv_same` takes `hole_xok K lt lt' (=)`;
  new `hole_bown_topin` (the old hole gives `pctx_xseen K → lty_topin lt y`: in `Uniq` mode by
  `pctx_uend_xseen`, in `Owned` mode by `ltype_obownb_topin`) and `hole_xok_rxok_seen`; the
  consumer `vplace_ghost_change_bmix_gen` passes `hole_xok_rxok_seen` to the closer (its 10th
  premise is now `[%]`). Imports `bmask_plug` (for `pctx_in_bset`). Checks completely.
- place_sum_any.v: `oplace_elt_change_bhole(_rc)` at `hole_xok K lt lt' (λ y y', y = pctx_get K
  x.1.2 ∧ y' = y)` (topin from the hole's ownership); new `slty_vexcl_sumany_sum`,
  `hole_xok_sum_sumany`, `hole_xok_sumany_sum`, `hole_xok_ofty_sumany`; the premises
  `(pctx_xseen K → lty_excl (lts +!! i) = [])` of `oplace_elt_sum_sumany(_rc)` and
  `oplace_elt_sumany_sum(_rc)` removed; D4 done in this file (class and its instances deleted).
  Checks completely.
- place_sum_any_deep.v: `vplace_conv_node_same(_bmix)` at `hole_xok K lt lt' (λ y y', P y ∧ y =
  y')`; `vplace_conv_sum_sumany`/`vplace_conv_sumany_sum` without the emptiness premise; D4
  done (the class arguments of the printed rules removed). elaborated_drop.v:959 instance
  removed. Proofs not checked yet.
- place_opened.v: `vplace_conv_r` at `hole_xok K lt lt' f`, consumer as place_puniq.v;
  `opened_conv` takes `∀ m r, slty_vexcl m lt' r = slty_vexcl m lt r` (was `lty_xexcl`).
- place_slice_uniq.v: `hole_xokm K lt lt' G` (new; the condition for a conversion that keeps the
  value and takes the new refinement at the blocking map `G y ζm`), with `hole_xokm_rxok`,
  `hole_xokm_of_eq`, `hole_xokm_of_nil`, `hole_xokm_unseen`; `vplace_conv_genm` at `hole_xok K lt
  lt' (λ y y', y' = y)` (convertible to `hole_xokm K lt lt' (λ _ ζm, ζm)`, so
  `vplace_conv_genm` is still `vplace_conv_genmF` at the identity); `genmF`/`genmFI` at
  `hole_xokm K lt lt' F`, `genmW`/`WI`/`WIP`/`WIPX` at `∀ w, hole_xokm K lt lt' (F w)`; the
  consumer `vplace_ghost_change_genmWIPX` uses `hole_bown_topin` and `hole_xokm_rxok`. Checks
  completely.
- place_read.v: `pctx_vbccloser` takes `hole_rxok K lt r lt' r'` (was `hole_xok K lt lt'`); the
  union node at `ults_vexcl lts rs`. Checks completely. lty_forget.v: the union nodes at
  `ults_vexcl ults rs`. Checks completely.
- place_proj_cases.v: `vhole_conv`'s conjunct is `lty_vxeq lt lt'` (was `lty_xexcl lt' =
  lty_xexcl lt`); `vhole_convm` at `hole_xok K lt lt' (λ y y', y' = y)`; `vhole_convmF`/`FI` at
  `hole_xokm K lt lt' (λ y ζm, F y (pctx_vpath K) ζm)`; the concats/asslice producers take
  `lty_vxeq X X'`; new `lty_vxeq_plug_concats`, `slty_vexcl_prfn_list(_gen)`,
  `lty_vxeq_asslice`. Proofs not checked yet.
- place_union.v: `vplace_at_change_hole(_gen)` at `hole_xok K lt lt' (λ y y', y' = y)`, consumer
  with `hole_bown_topin`; local tactic `hole_xok_uofty` (`hole_xok_of_nil` for the leaves of the
  valid fields). Proofs not checked yet.

Internal choices recorded (V3):
- `hole_xokm` for the frameworks with a new blocking map (`genmF`…`genmWIPX`, `vhole_convmF`):
  `hole_xok` compares the old and the new refinement at the same map, and the independence of
  `slty_vexcl m lt (lty_rfn lt y ζm q)` from `ζm`/`q` is not available (see the open problem
  below). All current producers of these frameworks with a nontrivial map prove it by
  `pctx_xseen K = false` (`pctx_uend_xseen`, `pctx_ltail_xseen`).
- `lty_vxeq` (static and value equality) for the conversions that keep the value: the static
  half is needed where a refinement of another shape falls back to `slty_excl` (slice elements
  beyond the length, a sum of another variant).
- The relation of each framework: `(λ y y', P y ∧ f y y')` (`vplace_conv_pre`), `f`
  (`vplace_conv_r`), `(λ y y', y' = y)` (value-keeping), `(λ y y', y = pctx_get K x.1.2 ∧ y' =
  y)` (`oplace_elt_change_bhole`).

Open problem found in V3 (solved in round 2, see below):
- The value equality of `lty_vxeq` for abstract element places needs that `slty_vexcl m lt
  (lty_rfn lt y ζm q)` does not depend on the path `q` (and on `ζm`): e.g. `lty_vxeq (SliceLty
  lte) (ConcatLty (SliceLty lte) (SliceLty lte) px)` (the uniform split,
  `ghost_vplace_asslice_split_path_elem` and the other split/join rules) compares element `j` at
  path `fcode j ++ fcode 0 ++ q` with element `j` at `fcode j ++ q`. This independence does not
  hold for ill-shaped places: a `ConcatLty` whose left part is a blocked leaf has a refinement
  list of another length at another map (`blk_rfn` is `PlaceGhost` or `PlaceIn`), which shifts
  the right part. Plan: a recursive shape predicate `lty_vshape` (every `ConcatLty` part and
  every `AsSliceLty`/`AsArrayLty` content `lty_rpshape`, recursively through all children),
  the lemma `slty_vexcl_rfn_irrel : lty_vshape lt → slty_vexcl m lt (lty_rfn lt y ζm q) =
  slty_vexcl m lt (lty_rfn lt y ζm' q')` (induction with `lty_ind'`, the slice cases by
  `slty_vexcl_concat_rfn`, `slty_vexcl_prfn_list`, `list_lookup_imap`), and `lty_vshape` from
  `lty_wf` (or as a premise of `lty_vxeq`'s value half where the producers have it). With it,
  `hole_xokm` can go (the new map does not matter) and `lty_vxeq` of the splits follows from the
  element equality.

## Round 2 of V3 (2027-01-01, on `vexcl-wip`)

The open problem is solved:
- lpath.v: `lty_vshape` (every `ConcatLty` part and every `AsSliceLty` content is
  `lty_rpshape`, recursively outside pointees); `slty_vexcl_rfn_irrel : lty_vshape lt →
  slty_vexcl m lt (lty_rfn lt y ζm q) = slty_vexcl m lt (lty_rfn lt y ζm' q')` (helpers
  `hvexcl_fields_rfn_irrel`, `ults_vexcl_urfn_irrel`; the `AsArrayLty` case by
  `slty_vexcl_rsblk`/`arr_join_split`, no shape premise needed there). `slty_vexcl_prfn_list`
  (from place_proj_cases.v) and `slty_vexcl_concat_rfn` (from pctx_xacc.v) moved here.
- lty_wf.v: `lty_wfg_vshape : wp_view s = false → lty_wfg s lt → lty_vshape lt`, `lty_wf_vshape`.
- Internal choice: `hole_xokm` is kept. It is not redundant: replacing it by `hole_xok` needs
  `lty_vshape` of the new hole at every producer, and every producer proves `hole_xokm` by
  `pctx_xseen K = false` anyway.
- place_proj_cases.v: `lty_vxeq_sym`, `slty_vexcl_concat_slice_inr`, `lty_vxeq_concat_slice`
  (uniform split at a length that does not depend on the length of the slice, elements
  without blocked leaves; by `lty_rfn_concat_slice_elem`), used by the split/join rules.

Other repairs of this round (all internal; no printed statement changed):
- place_res_view.v: the loop was `set_solver` after `hcmap_lookup_inv` on the new `ults_vexcl`
  slots (line ~2995); now `ults_vexcl_lookup_inv`. The file checks completely (per-sentence
  timing: slowest `Qed` 32 s).
- place_own.v: `oplace_change_bhole_res`, `tctx_oplace_change_bhole_rel`,
  `tctx_oplace_change_bhole` take `hole_xok K lt lt' f` (was `lty_xexcl lt' = lty_xexcl lt`),
  the frame converted by `pctx_obgownb_xok` with `ltype_obownb_topin`; consumers
  (place_res.v, place_sum.v, slice_own_place.v, maybe_moved.v, place_own.v) by
  `hole_xok_solve`/`hole_xok_of_nil`/`hole_xok_of_xnil`.
- place_res_rslv.v: the field `lty_res_excl` of the record `lty_res` is `lty_vxeq lt lt'`
  (`lty_res` is printed as `decl` only, so no printed change); `fields_res_vexcl`;
  `type_resolve_place_instr` uses its value half.
- place_res_ops.v: `hole_vsame`'s exclusive-bytes conjunct is `lty_vknown lt' → ∀ m,
  slty_excl m lt ⊆ slty_excl m lt'` (the views bound their exclusive bytes only when the bytes
  are known, `view_union`'s `nu`); new `pctx_sexcl_mono_vknown`; `hole_vsame_nil` without its
  emptiness premise (needed for `wp_view_case_sumany`: with D3 (b) the static bytes of
  `SumAnyLty` are those of every component).
- place_slice.v: `lty_colok_sexcl` has the `SumAnyLty` case.
- pctx_acc.v: tactic `hole_rxok_solve` (closer conditions `hole_xcond false`), lemma
  `hole_xok_of_xnil`; pctx_xacc.v: `lty_vxeq_of_xnil`; place_sum_any.v:
  `hole_xok_sumany_ofty`; place_union.v imports `bmask_plug`.

## Round 3 of V3 (2027-01-01, on `vexcl-wip`)

The length-dependent split/join point and the value versions of the recursion lemmas are done;
all files check (see the build state below).

Internal choices recorded (round 3):
- Well-formedness guard. `hole_xok`, `hole_xokm` and the value half of `lty_vxeq` hold only for
  a well-formed old hole, `lty_wfs lt := ∃ s, lty_wfg s lt` (pctx_acc.v, with `lty_wfs_plug`).
  The consumers of the conditions have the well-formedness of the whole place (`lty_wf` in the
  place interpretations): `hole_xok_rxok`, `hole_xokm_rxok` and `hole_xok_rxok_seen` take it.
  This is what the splits and joins at a length that depends on the length of the slice
  (`EndLength`) need: a well-formed uniform slice place has `lty_colok` elements, whose
  exclusive bytes are `[]` when they have no blocked leaves (`lty_colok_sexcl`), so both sides
  are `[]` at every refinement. The planned lemma "no blocked leaves ⇒ no exclusive bytes" does
  not hold without `lty_colok` (`DropBlocked` is a leaf with exclusive bytes and pattern
  `PatLeaf`), and the printed rules have no `lty_colok` premise.
- With the guard, `lty_vxeq` is no longer symmetric: `lty_vxeq_sym` and
  `slty_vexcl_concat_slice_inr` are deleted; `lty_vxeq_concat_slice` (split, any `px`) and
  `lty_vxeq_slice_concat` (join) replace them (place_proj_cases.v).
- `lty_topin` has a union case: the valid entries of the value are those of the place
  (`union_cnode` is `False` otherwise); needed for the drop of a valid entry
  (`vplace_conv_union_node_drop`).
- The views keep the static bytes: the static `elem_of_pctx_sexcl`/`elem_of_pctx_excl` are
  back in pctx_xacc.v (used by the union views in place_res_ops.v).

New lemmas: `lty_vxeq_slice_elem`, `hole_xok_slice_elem` (place_proj_cases.v) and the wrappers
`elem_conv_vxeq`/`elem_conv_hole_xok` (slice_elem_place.v), `elem_convU_*` (slice_box_place.v),
`elem_conv_noview_*` (slice_enum_place.v), `elem_convV_*` (slice_union_col.v);
`lty_vxeq_sliceat_focus`/`_unfocus`, `lty_xexcl_slice_of_nil` (slice_focus_place.v);
`cunblk_vexcl_gen`, `lty_cunblk_vxexcl`, `xcunblk_vexcl`, `xcunblk_vxexcl` (place_share_comp.v;
the static `lty_cunblk_excl`, `xcunblk_excl` are deleted); `ults_vexcl_set_none` (lpath.v);
`ults_vexcl_uofty` (place_union_node.v); `lty_xexcl_sumany_ofty` (slice_enum_place.v).
`vhole_convh` (slice_box_place.v) and `vhole_convh_asslice_rfn` (slice_box_arr.v) take
`lty_vxeq` (was the static equality).

`cpd_rebody_gen` audit (design §2.2): `cpd_rebody_gen` (pctx_acc.v) is generic in the new
node; its users (pctx_acc.v, place_puniq.v, place_read.v, place_share.v,
slice_absorb_dep_box.v, slice_enum_share.v) build the new body with the interpretation lemmas,
whose union nodes are at `ults_vexcl` of the new refinement, and all of them check: no new
premise was needed.

## Plan of the remaining work

V3: done (rounds 1–3). The emptiness lemmas of the design §5 (`lty_shrinb_excl`,
`crleaf_excl_gen`, `lty_colok_excl`, `lty_excl_struct_ofty`, `lty_excl_array_ofty`) stay static:
they are used through `slty_vexcl_nil` (static `[]` gives `[]` at every refinement).

V4 (state of round 3):
- Done: D4 in the code (the class is deleted; the internal emptiness premises of
  `oplace_elt_sum_sumany(_rc)`, `oplace_elt_sumany_sum(_rc)`, `vplace_conv_sum_sumany`,
  `vplace_conv_sumany_sum` are removed); the manifest: the `@print PctxNoExclBlockedUnderUnion`
  entry, the prose sentence of the enums-at-any-variant section and the clauses on the class in
  the descriptions of the 10 rules are removed; the description of `lty_excl` gives the
  `SumAnyLty` case (D3 (b)).
- Not started: the examples 1, 3, 4 of the design §4 (and 2 if it needs no new rule), with Rust
  in comments, RustHorn specs, manifest `@check` and `!assumptions` entries. Plan for
  example 1 (`union U { a: Option<u32>, b: u64 }`, `u: &mut U`): (IL) at `b` and (U) at `a` below
  the borrow as `set_a_mut` in examples/union.v; the case on `u.a` (`type_case_vplace_sum_deep`
  at `K = PUniq α (PUnionF UL tyl os 0 w PHole)`); the reborrow of the payload at a local
  lifetime in the `Some` arm; the join by `type_sum_sumany_vplace_skips_instr` (as
  `join_skip_uniq` in examples/sum_any_uniq.v) below the union field; after `Endlft`,
  `type_sumany_vplace_elim`, `unblock_tctx_vplace_deep`, the folds of the payload, the enum and
  (F) the union. Examples 3 and 4 follow the same shape (3: `union W { e: E, raw: [u8; 16] }`,
  4: the write to the sibling `u.p.n` between the join and the use of `r`).

Printed changes of the vexcl work (against origin/main, all approved or weakenings):
| item | change | class |
|---|---|---|
| `lty_excl` (printed `Fixpoint`, `slty_excl`) | new case `SumAnyLty EL lts` (every component at its offset) | D3 (b), approved; neutral |
| `PctxNoExclBlockedUnderUnion` | deleted | D4 (a), approved |
| `tctx_oplace_sum_sumany`, `type_sum_sumany_oplace_instr`, `tctx_incl_oplace_sumany_elim`, `tctx_oplace_sumany_map`, `tctx_oplace_sumany_sum`, `unblock_tctx_oplace_sumany`, `type_sum_sumany_vplace_instr`, `type_sum_sumany_vplace_skips_instr`, `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`, `type_case_vplace_sumany_deep` | premise `PctxNoExclBlockedUnderUnion …` removed | D4 (a), pure weakenings |
| `slty_excl` (printed with `lty_excl`, now `Notation lty_excl lt := slty_excl None lt`) | the length parameter `m` | R8.1 (slice-leftovers round 8), not this work; newly printed entry (closure check) |
| prose of the enums-at-any-variant section, descriptions of the rules above, of `lty_excl` | the sentences on the class removed; `lty_excl`'s `SumAnyLty` case described | prose |

Closing state (round 3): `make clean`, then clean `make -j16 vos`, `make -j16 vok` and
`make -j16` (no errors, no "Solve Obligations tactic returned error", no admits);
`make interface-axioms` with only the three allowed axioms; closure check 0 missing (after the
new `@print slty_excl` entry); every `!assumptions` example module in `!require-only`.

Then R8.2's array part and the rest of the slice-leftovers queue
(`design_docs/slice-leftovers-handover.md`, "Round 8", "R8.2", and the remaining items of
round 7).
