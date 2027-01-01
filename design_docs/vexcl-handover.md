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

## Stage V3: in progress (clean `make -j16 vos` at 30193a22; the proofs of many files after pctx_xacc.v fail, list below)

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

Open problem found in V3 (decide in the next round):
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

## Proof errors of the first `make -k -j16 vok` (at 30193a22)

The first error of each file (the files after them in the same file are not checked; the
files that depend on a failing `.vok` are still checked, against `.vos`). `place_res_view.v`
was killed by `coqc-timeout` after 2700 s (a tactic loops; it builds union nodes by hand at
lines ~2809, ~2995, ~3022 with `ults_excl`: repair to `ults_vexcl lts rs` first, then look for
the loop).
  - `place_own.v:499: The LHS of Hx | (lty_xexcl lt') | does not match any subterm of the goal`
  - `place_forget.v:136: No applicable tactic.`
  - `place_deep.v:268: No applicable tactic.`
  - `place_res.v:370: No applicable tactic.`
  - `slice_own_place.v:185: Tactic failure: iFrame: cannot frame | (pctx_obgown false true false K2 (lty_size lt) (prfn_pmeta r) | (m + 1) x ζm (false :: q) r tπh (lty_vxexcl lt r) [] tπ' | (Init.Nat.pred `
  - `place_sum_any_deep.v:176: No applicable tactic.`
  - `place_res_rslv.v:895: No applicable tactic.`
  - `place_slice.v:387: (in proof lty_colok_sexcl): Attempt to save an incomplete proof | (there are remaining open goals).`
  - `place_union_node.v:390: | In environment | o, v, iv : bool | d, g : nat | vm := | (λ (X : syn_type) (o : (λ H : syn_type, option (type H)) X),`
  - `place_shrblk_conv.v:158: | In environment | 𝔅, 𝔄 : syn_type | Hr : | ∀ (x : ~~ 𝔅) (ζm : blk_map) (q : lpath), prfn_lconv (lty_rfn lt x ζm q) x | Hc :`
  - `place_opened.v:251: No applicable tactic.`
  - `place_res_case.v:385: No applicable tactic.`
  - `slice_focus_place.v:135: | In environment | 𝔄, 𝔅 : syn_type | lt := pctx_plug Ks (SliceLty lte) : lty (sliceₛ 𝔄) | lt' := pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) : lty (sliceₛ 𝔄) | Unabl`
  - `place_union.v:881: No applicable tactic.`
  - `place_proj_cases.v:452: No applicable tactic.`
  - `place_share_comp.v:1507: | In environment | d, g : nat | Hs : | ∀ i : fin (length 𝔄l), | match lts +!! i with`
  - `slice_elem_place.v:312: No applicable tactic.`
  - `slice_uniq_share.v:120: The LHS of (proj2 (pctx_uend_xseen K κ Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_box_place.v:243: No applicable tactic.`
  - `slice_box_arr.v:44: The variable lty_excl_plug_concats was not found in the current | environment.`
  - `slice_uniq_col.v:234: The LHS of (proj2 (pctx_uend_xseen K κ Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_share_place.v:332: The LHS of (proj2 (pctx_uend_xseen K κ Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_unblock_place.v:507: The LHS of (proj2 (pctx_uend_xseen K κu Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_union_absorb.v:179: The RHS of Hfl | (syn_bsize 𝔇) | does not match any subterm of the goal`
  - `slice_union_unblock.v:166: The LHS of Hx | (lty_xexcl (UniqBlocked ty κ)) | does not match any subterm of the goal`
  - `slice_share_own.v:35: The RHS of (xcunblk_excl α lt lt' Hx) | (lty_xexcl lt) | does not match any subterm of the goal`
  - `slice_union_unblock_own.v:122: The LHS of Hx | (lty_xexcl (UniqBlocked ty κ)) | does not match any subterm of the goal`
  - `slice_uniq_absorb.v:218: The LHS of (proj2 (pctx_uend_xseen K κ Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_enum_place.v:188: No applicable tactic.`
  - `slice_absorb_dep_box.v:237: Hx is used in hypothesis _the_hidden_goal_.` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_unblock_own.v:1208: | The LHS of (pctx_obgownb_xh Kt _ _ _ _ _ _ _ _ _ (lty_xexcl Sl') | (lty_xexcl Sl)) | (pctx_obgownb _ _ _ _ Kt _ _ _ _ _ _ _ _ (lty_xexcl Sl') _ _ _ _ _ _) | does not match `
  - `slice_uniq_unblock.v:527: The LHS of (proj2 (pctx_uend_xseen K κu Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_enum_share.v:233: The LHS of (proj2 (pctx_uend_xseen K κu Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_enum_unblock.v:722: The LHS of (proj2 (pctx_uend_xseen K κu Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `slice_union_col.v:415: The LHS of lty_xexcl_plug | (lty_xexcl (pctx_plug _ _)) | does not match any subterm of the goal`
  - `place_res_ops.v:2320: The variable elem_of_pctx_excl was not found in the current | environment.`
  - `slice_unblock_box.v:567: The LHS of (proj2 (pctx_uend_xseen K κu Hu)) | (pctx_xseen K) | does not match any subterm of the goal` — repaired after this run (`hole_xokm_unseen`/`hole_xok_unseen` with `pctx_uend_xseen`/`pctx_ltail_xseen`, `rewrite /hole_rxok`); the file checks completely (fast check against `.vos`).
  - `place_fat.v:1993: | The LHS of (vroot_bframe_xh K _ _ _ _ _ _ (lty_xexcl lt) (lty_xexcl lt')) | (vroot_bframe K _ _ _ _ _ _ (lty_xexcl lt) _ _ _ _ _ _) | does not match any subterm of the goal`

Common causes and repairs:
- `rewrite … Hx` with `Hx : lty_xexcl lt' = lty_xexcl lt` at a frame: the frames are at
  `lty_vxexcl lt r` now; use `pctx_obgownb_xok`/`vroot_bframe_xh` with `hole_rxok` (from
  `hole_xok_rxok(_seen)`, `hole_xokm_rxok`, `lty_vxeq`), and change the internal premise of
  the lemma to the relation form (`oplace_change_bhole_res` in place_own.v:459: `hole_xok K lt
  lt' f` with the topin of the hole from `ltype_obownb_topin`).
- "No applicable tactic" at `apply hole_xok_of_eq`/`by intros _`/`xexcl_solve` for a
  `hole_xok` goal: `hole_xok_solve`, `hole_xok_of_nil`, `hole_xok_unseen`, or the value lemmas
  (`hole_xok_of_vxeq` with `vxeq_solve`).
- `lty_excl_plug_concats` is replaced by `lty_vxeq_plug_concats` (place_proj_cases.v).
- `elem_of_pctx_excl` (place_res_ops.v) is `elem_of_pctx_vexcl` (the `PUnionF` step at
  `uentries_rfn` of the entries, with `pctx_in`).
- The closers at refinements (`pctx_vbccloser`, `pctx_vbcloser_gen`) take `hole_rxok`.

## Plan of the remaining work

V3, rest:
1. The open problem above (`lty_vshape`, `slty_vexcl_rfn_irrel`): needed for the value half
   of `lty_vxeq` at abstract element places (the split/join rules, `elem_conv*`), and it would
   let `hole_xokm` go.
2. The proof errors listed above, in the build order; the files with union nodes built by hand
   (place_res_ops.v, place_union_node.v, place_res_view.v, place_share_comp.v, bown_obs.v
   (builds), place_read.v (done), lty_forget.v (done)): `Xs` of `union_cnode` is
   `ults_vexcl lts` (a function of the entries), at the `rs` the node destructs.
3. The value versions of the recursion lemmas of the design §5 (`lty_cunblk_excl`,
   `lty_shrinb_excl`, `crleaf_excl_gen`, `lty_colok_excl`, `lty_excl_sliceat_elem`,
   `lty_excl_struct_ofty`, `lty_excl_array_ofty`, the `elem_conv*` conjunct `lty_xexcl lte' =
   lty_xexcl lte` → `lty_vxeq lte lte'`).
4. The `cpd_rebody_gen` audit (design §2.2).

V4: D4 is done in the code (place_sum_any.v, place_sum_any_deep.v, elaborated_drop.v; the class
is deleted; the internal emptiness premises of `oplace_elt_sum_sumany(_rc)`,
`oplace_elt_sumany_sum(_rc)`, `vplace_conv_sum_sumany`, `vplace_conv_sumany_sum` are removed).
Remaining: the prose sentence on `PctxNoExclBlockedUnderUnion` in the manifest/interface; the
examples 1, 3, 4 of the design §4 (2 if no new rule is needed), with Rust in comments, RustHorn
specs, manifest `@check`, `!assumptions`; the printed-change table (D3: `lty_excl`'s
`SumAnyLty` case; D4: the 11 weakenings and the deleted class); closing.

Then R8.2's array part and the rest of the slice-leftovers queue
(`design_docs/slice-leftovers-handover.md`, "Round 8", "R8.2", and the remaining items of
round 7).
