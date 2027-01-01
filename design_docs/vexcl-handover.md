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

## Stage V2 (lpath.v, bmask_plug.v, pctx_tree.v, pctx_acc.v, pctx_xacc.v): in progress

State of `vexcl-wip` (see the commit message): `ltype.v`, `lpath.v`, `bmask_plug.v`,
`pctx_tree.v`, `pctx_acc.v` check completely (`make …/pctx_acc.vok` and `.vok` of the files
before it); `pctx_xacc.v` and everything after it is not repaired yet (nothing after
`pctx_acc.v` was compiled against the new statements).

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

Internal choices recorded:
- Two levels of the hole condition: the closers and frames at refinements (`hole_rxok`), the
  conversion frameworks at values with the rule's relation (`hole_xok K lt lt' R`). The guard
  of D5 (a) is `lty_topin lt y` (only the top-level variant: the only guard the join rules
  need, `SumLty i → SumAnyLty`), obtained from the old hole's ownership
  (`ltype_obownb_topin`) where a framework turns `hole_xok` into `hole_rxok`.
- `slty_vexcl` at a refinement of another shape is the static value (not `[]`), so that
  `slty_vexcl_static` holds at every refinement; `pctx_svexcl` is `[]` at a sum/union step of
  another variant (the frame is `False`), and the plug lemma is stated under `pctx_in K x`.

## Plan of the remaining work

V2, rest (pctx_xacc.v):
1. `pctx_xfree K n` reads `pctx_excl K (λ _, [])`: make it `pctx_xfree K x ζm q n` with
   `pctx_vexcl K y ζm (fcode i ++ q) (λ _, [])` at a `PUnionF` step (at the value `y` of the
   field), and `pctx_ufit` unchanged.
2. `elem_of_pctx_sexcl`, `pctx_sexcl_perm`, `pctx_excl_nodup`: the same statements for
   `pctx_svexcl mx K x ζm q` (the proofs are the same inductions; `PSum`/`PUnionF` destruct the
   variant first; the `PSliceAt` siblings are the `match xs !! j …` terms). Then
   `pctx_obgownb_xexch`, `_xret`, `_xfree`: replace `pctx_excl K X` by `pctx_vexcl K y ζm
   (fcode i ++ q) X` and `ults_excl os` by `ults_vexcl os (uentries_rfn os ζm q x.2)` (the
   lengths: `length (ults_vexcl …) = length 𝔄l` by `length_hcmap`).
3. `hole_xhook_excl`: `lty_xexcl_forget`/`lty_xexcl_xleaf` → `lty_vxexcl_forget`/
   `lty_vxexcl_xleaf`; the returned `Xh'` condition at `pctx_hlen K`.

V3 (call sites, in the build order after pctx_xacc.v): every conversion framework whose
Prop conjunct was `hole_xok K lt lt'` (vplace_conv_pre, vplace_conv_bmix (place_puniq.v),
vhole_convm/F/FI (place_proj_cases.v), the definitions in place_slice_uniq.v, place_opened.v,
slice_box_place.v `vhole_convh`, vplace_conv_gen*, `oplace_elt_change_bhole_rc`
(place_sum_any.v), `vplace_conv_node_same(_bmix)` (place_sum_any_deep.v)) gets the relation
of its conversion as `R` (`(=)` for same-value conversions; `λ y y', P y ∧ f y y'` for
`vplace_conv_pre`); its consumer takes `lty_topin lt y` from the old hole
(`ltype_obownb_topin`, in `Owned` mode; in `Uniq` mode no union sees the hole,
`pctx_uend_xseen`) and passes `hole_xok_rxok` to the closer. Instances: `hole_xok_of_eq` (two
new goals `lty_sumany_free _`, by `simpl; tauto` for concrete place types), `hole_xok_of_nil`,
`hole_xok_unseen`, `hole_xok_solve`; abstract place types need the value versions of the
recursion lemmas listed in the design §5 (`lty_cunblk_excl`, `lty_shrinb_excl`,
`crleaf_excl_gen`, `lty_colok_excl`, `lty_excl_sliceat_elem`, `lty_excl_struct_ofty`,
`lty_excl_array_ofty`, `lty_excl_plug_concats`, the `elem_conv*` conjunct
`lty_xexcl lte' = lty_xexcl lte`): state them at `slty_vexcl` of `lty_rfn` at related values.
The files with union nodes built by hand (place_res_ops.v, place_union_node.v, place_union.v,
place_res_view.v, place_share_comp.v, lty_forget.v, bown_obs.v, place_read.v): `Xs` of
`union_cnode` is now `ults_vexcl lts` (a function of the entries); lemmas that used
`lty_excl_plug`/`ults_excl` rewrite with `slty_vexcl_plug`, `ults_vexcl_set`,
`ults_vexcl_lookup(_inv)`, `slty_vexcl_union`. Then the `cpd_rebody_gen` audit (design §2.2).

V4: remove `PctxNoExclBlockedUnderUnion` (place_sum_any.v, place_sum_any_deep.v,
elaborated_drop.v:959; the 11 printed rules of design §3), the internal premises
`(pctx_xseen K → lty_excl (lts +!! i) = [])` of `oplace_elt_sum_sumany_rc`,
`vplace_conv_sum_sumany`, `oplace_elt_sumany_sum(_rc)`, `vplace_conv_sumany_sum` (their
`hole_xok` at the relation of the conversion and the guard `lty_topin`: at a value of variant
`i`, `slty_vexcl m (SumAnyLty EL lts) (lty_rfn _ y …) = slty_vexcl m (SumLty EL tyl i (lts +!! i))
(lty_rfn _ y …)`); examples 1, 3, 4 of the design §4 (2 if no new rule is needed); the
printed-change table (D3: `lty_excl`'s `SumAnyLty` case; D4: the 11 weakenings and the deleted
class); closing.

Then R8.2's array part and the rest of the slice-leftovers queue
(`design_docs/slice-leftovers-handover.md`, "Round 8", "R8.2", and the remaining items of
round 7).
