# Unfolded slice elements (slice-unfold): handover

Branch `slice-unfold` (from `origin/main` d7f05d15, the merge of shr-fold). Implements
`design_docs/slice-unfold-design.md` ("M", decisions D1–D7, D9, D10 as recommended) and
`design_docs/slice-unfold-d8-design.md` ("E", decisions E1–E12 as recommended: E5 (a'), the
others (a); E12 (a): stages 0–9 on this branch, one merge at the end). Paths are relative to
`src/lambda_verus/typing/`.

## Status

| stage | content | status |
|---|---|---|
| 0 | audit, re-check of both designs against d7f05d15, this handover | done |
| 1 | D1 (a): `SliceLty (lt: lty 𝔄)`; every fixpoint and lemma case; `lty_colok`, `lty_ncol` | in progress, on `slice-unfold-wip` (see "Stage 1: state") |
| 2 | element-wise conversions; `ArrayLty n lt ⇄ SliceLty lt`; `AsSliceLty n ty (SliceLty lt)`; general split/join without `UniqBlocked` | not started |
| 3 | `SliceAtLty`, `PSliceAt`, `PEIndex`; focus, unfocus | not started |
| 4 | D3 (a), D4, column unblock, D6 (a) fact, absorb (blocking), column freeze (E10) | not started |
| 5 | shared columns: share-absorb, reads, `scunblk_slice` | not started |
| 6 | boxes in elements | not started |
| 7 | enums in elements (`SumAnyLty`) | not started |
| 8 | `&mut` in elements (`Uniq`-mode phantom) | not started |
| 9 | unions in elements | not started |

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
| focus, unfocus, absorb, share-absorb, column freeze, column unblock, element-wise conversions, `ArrayLty ⇄ SliceLty`, generalized split/join, column box/enum/uniq/union conversions, column give-up | new rules | new items (M§3.4, E§3–7) |
| `lty_rfn (UniqBlocked)`, `oplace_blk_fin`, `vplace_blk_fin` (and `_finb`), `blk_lookup` use | a default (current value) at paths without an entry; the unblock conclusions strengthen vacuously | approved (D3 (a)) |
| `lty_rshape (UniqBlocked)` | new shape (`PlaceIn` or prophetic) | approved (D3 (a)) |
| `lty_excl (AsSliceLty n ty (SliceLty lt))` | `slty_excl n lt` (stage 9) | approved (M§4.4, E§6.4) |
| existing `SliceLty ty` split/join rules | kept, as instances at `OfTy` | approved (D10) |
| examples | new | new items |

## Stage 1: state

On `slice-unfold-wip` (does not build). Done:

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
  ones. `ltype_own_bown` and `ltype_bown_owned_depth_mono` now revert `o`.
  All proofs of `ltype.v` pass (checked with `allerr.py` against the `.vos` of its dependencies).
- `lpath.v`: `lty_rfn` (`imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) xs`), `lty_blk_plain`
  (`lty_blk_plain lt`), the new `lty_ncol` and `lty_num_receipts (SliceLty lt) = lty_ncol lt`
  (E7 (a)). Fixed proofs: `lty_rfn` blocking-map independence (≈l.357), the two `length`
  lemmas (`length_imap`), the three `lty_uok`/`lty_uniq_bor_ok` lemmas (≈l.1195–1240),
  `lty_uok_feq`. Still failing at the last check: the `lty_blk_plain` dependence lemma (≈l.2287:
  the `SliceLty` bullet must follow the `ArrayLty` one, with `imap`) — re-run `allerr.py`.
- `lty_wf.v`: `lty_has_ublk`, `lty_colok b lt` (E§2.1: slice places and tails only below a box,
  `b = true`; E6 (a) through `lty_has_ublk`), `lty_wfg (SliceLty lt) = Sized 𝔄' ∧ lty_wfg
  (wpos_child …) lt ∧ lty_colok false lt = true`, `lty_nouq`, `lty_shrinb` (`lty_shrinb false
  lt`). Proofs not yet checked.
- `bown_obs.v`: `lty_rok` (`∀ j e, es !! j = Some e → lty_rok lt (pat_nth p 0) e`). Proofs not
  checked.
- `place_res_view.v`: `lty_sbl`. `place_resolve.v`: `lty_mfreeb (SliceLty lt) = lty_ofty lt`
  (E9 (a): fold first), `lty_dclosed`, `lty_resolve_slice` at `SliceLty (OfTy ty)`.
  `lty_omem_gen (SliceLty _)` is unchanged (the cells of the elements at the stride); the
  `SliceLty` case of `ltype_own_gcp_omem` needs, for a non-`OfTy` element, either the
  `ArrayLty`-style recursive definition (`if lty_sized lt then lty_omem_gen M m lt PMThin … else
  True` per element, with a rewriting lemma at `OfTy`) or the `lty_ofty` restriction in the
  lemma; to decide when the proof is done (internal either way).

Remaining for stage 1, in dependency order (from `.Makefile.coq.d`): the proofs of `lpath.v`
(≈l.2287), `lty_wf.v`, `bown_obs.v`, `place_resolve.v`, then `place_slice.v`,
`place_slice_uniq.v`, `place_view.v`, `place_res_view.v`, `place_res_ops.v`,
`place_proj_base.v`, `place_forget_gen.v`, `slice_uniq_place.v`, `place_proj_cases.v`,
`place_share.v`, `slice_own_place.v`, `place_root.v`, `place_share_comp.v`, `tstruct_place.v`,
`place_fat.v`, `place_proj.v`, `place_shrblk_conv.v`, `place_proj_rules.v`, the 29 examples with
`SliceLty`, and the files with `lty_ind'` inductions but no `SliceLty` (`lty_forget.v`,
`pctx_acc.v`, `pctx_tree.v`, `pctx_xacc.v`, `bown_frepr.v`, `view_discr.v`,
`place_sum_any.v`). Method that worked for `ltype.v`/`lpath.v`: `make -j16 vos` (stops at the
first statement error, builds every `.vos` before it), then `~/vb-scratch/dt/allerr.py FILE` on
each file in order; in each failing induction, name the 12th case of the intro pattern (`𝔄 lte
IHe`) and copy the `ArrayLty` bullet without the length (`take`/`drop`, `⌜length _ = n⌝`,
`replicate`, `pat_nth p j` → `pat_nth p 0`); statements `SliceLty ty` → `SliceLty (OfTy ty)`;
at `OfTy` the rewriting facts `lty_rfn (SliceLty (OfTy ty)) xs ζm q = inr ((λ x, inl (PlaceIn
x)) <$> xs)` (`imap` vs `fmap`), `lty_vin (SliceLty (OfTy ty)) xs` (`Forall_true`), and the
`Uniq`-mode `⌜True⌝ ∗`.

## Next steps

Finish stage 1 (above). Original recommended order: ltype.v (constructor, `lty_core`, `lty_pat`, `lty_otoks`,
`lty_fold`, `lty_ind'`, `lty_feq`, `lty_ufeq`, `lty_vin`, `lty_excl`, `lty_view`,
`ltype_own_ogcp`, `ltype_obownb` and their lemmas by induction, copying the `ArrayLty` cases);
then lpath.v (`lty_rfn`, `lty_num_receipts` → `lty_ncol`, the `pctx` functions are unchanged);
then lty_wf.v, bown_obs.v, place_resolve.v, place_res_view.v; then the files with `SliceLty ty`
in statements (`sed 's/SliceLty \([a-z0-9_]*\)/SliceLty (OfTy \1)/'`, then by hand), and the
examples.
