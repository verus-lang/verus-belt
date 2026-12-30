# Unfolded slice elements, follow-up (slice-followup): handover

Branch `slice-followup` (from `origin/main` 85e71c28). Implements the follow-up list of
`design_docs/slice-unfold-handover.md` ("Closing (2026-12-29)", "Follow-up", items 1–7) with the
user decision below. Paths are relative to `src/lambda_verus/typing/`.

## User decision (2026-12-29)

"A slice is bounded in length because the length has to fit in usize. Thus the total number of
receipts needed is still bounded."

- A per-element receipt or credit cost of a column (one batch per element, where the length is not
  static) is paid by packages minted by the rule's `Skip`s: `skips (c * max_usize)` for a static
  per-element amount `c` (a number of packages, each `⧗(S (S D))` at the depth `D`, which gives
  `£(advance_credits D)` and receipts), using that the slice has at most `max_usize` elements.
- Applied to (1) the column form of `&mut` elements (stage 8: the `UniqLty` column unfold/fold,
  E3 (a) phantoms inside the siblings' borrows, absorb/unblock through a `&mut` field; examples m1,
  m2, k) and (2) shared columns of non-`Copy` fields (stage 5: the share-absorb without `Copy`).
- The dormant flag `col` of the interpretation and the plain unique-borrow nodes are removed
  first, so that the printed `ltype_obownb` declaration is back to its form before slice-unfold.

## Representation (internal choices, stage B)

- `max_usize` (place_ghost.v): `Z.to_nat (int_modulus usize - 1)`, the largest `usize`. It stays
  symbolic: `PTR_SIZE` is sealed, so no tactic computes it, and `Arguments max_usize : simpl
  never`. `skips (c * max_usize) e` is a stuck term for `cbn`/`simpl`.
- **Where the length bound comes from.** `max_usize_len`: `0 < sz → ptr_valid_range l (n * sz) →
  n ≤ max_usize`. The conversions of the column rules get `ptr_valid_range lh (syn_vbsize ys)`
  (`vplace_conv_genmWIPX`, from the pointer steps of the place, `pctx_vbptrs_hvalid`), which for a
  slice of `length ys` elements of size `syn_bsize 𝔄` is `length ys * syn_bsize 𝔄`. So the rules
  that pay per element have the premise `0 < syn_bsize 𝔄` (the elements are not zero-sized). The
  metadata bound `pm_valid` (`int_in_range usize (length ys)`) is only kept for the root pointer
  (`pctx_vbptrs`), not at inner pointer steps (`pctx_bptrs`), so it is not used. Gap (recorded, not
  permanent): columns of zero-sized elements whose rules pay per element (e.g. a non-`Copy`
  zero-sized field shared in the column form); plan: keep `pm_valid` at the inner pointer steps of
  `pctx_bptrs` and pass it to the conversions.
- `pkg_split_list` (place_ghost.v): `length xs ≤ k → ⧗(k * c) -∗ [∗ list] _ ∈ xs, ⧗c`.
- `vplace_conv_genmWIPX` / `vplace_ghost_change_genmWIPX` (place_slice_uniq.v): the conversion of
  `vplace_conv_genmWIP` that also gets `c'` packages `⧗(c' * S (S D))`; the ghost change takes
  `c + c' + 2` packages (`c` for the receipts of the place, as before). `vplace_ghost_change_genmWIP`
  is its instance at `c' = 0`.

## Stage A: removal of the dormant `col` flag (done)

`git revert` of the stage-8 commit 1023ecb6 for the sources and the manifest (no later commit had
touched those files): `ltype_own_cogcp`/`ltype_obowncb`, `uniq_col_node`, `uniq_col_bnodeb`,
`uniq_plain_child`, `uniq_col_node_bown`, the plain case of `ltype_owned_bytes_unblock_gen`, the
`col`-generalized lemmas and `lty_couniq`, `ltype_obowncb_col(_eq)`, `ltype_own_cogcp_col(_eq)`,
`ltype_obowncb_colok_in` are gone; the manifest entry is again `@decl ltype_obownb`. Clean
`make -j16 vos && make -j16 vok`.

## Stage B: the share-absorb of non-`Copy` leaves (stage 5, item 4) (done)

Clean `make -j16 vos && make -j16 vok`.
- place_ghost.v: `max_usize`, `max_usize_len`, `pkg_split_list`; lang.v: `subst_skips`,
  `is_closed_skips`; tyapply.v: `push_subst_in` and `solve_closed_pe` push substitutions into, and
  prove the closedness of, `skips k e` for a `k` that is not a numeral (`max_usize`), so that a
  program with `skips max_usize …` is substituted without unfolding `skips`; numerals behave as
  before.
- place_slice_uniq.v: `vplace_conv_genmWIPX` (the conversion also gets `⧗(c' * (2 + D))`),
  `vplace_conv_genmWIP_WIPX`, `vplace_ghost_change_genmWIPX` (`c + c' + 2` packages);
  `vplace_ghost_change_genmWIP` is its instance at `c' = 0`.
- slice_share_place.v: `gen_share_list` (the leaves shared one by one with `ofty_owned_share_atb`,
  `£(m + (d + 1))` each: the laters of the ghost ownership, the share, and the credit kept by the
  inheritance), `share_list_pkg` (a `Copy` type: `copy_share_list`; otherwise one package per
  leaf, turned into `£(advance_credits D)` by `pkg_credits`), `length_omap_imap_le`,
  `share_absorb_case` (the length bound, `max_usize_len`); the conversions
  `vplace_conv_slice_share_absorb_uniq`/`_own` take `c'` and `inhabited (Copy ty) ∨ (max_usize ≤
  c' ∧ 0 < syn_bsize 𝔄)`; `ghost_vplace_slice_share_absorb_pkg` (`0 + c' + 2` packages); the
  printed `ghost_vplace_slice_share_absorb` / `type_vplace_slice_share_absorb_instr` keep their
  statements (instances at `c' = 0`, `Copy`); **new rule** (new item)
  `type_vplace_slice_share_absorb_gen_instr`: no `Copy`, instruction `skips max_usize (Seq Skip
  Skip)`, new premise `0 < syn_bsize 𝔄`.
- slice_enum_share.v: the same for a component of an enum (`share_sel_share` with `c'` packages,
  `ghost_vplace_slice_share_absorb_sumany_pkg`); **new rule** (new item)
  `type_vplace_slice_share_absorb_sumany_gen_instr`; the printed `Copy` rule unchanged.
- examples/slice_share.v: `share_box` (`fn share_box<'a>(v: &'a mut [(Box<u64>, u64)], i: usize,
  j: usize) -> &'a Box<u64> { let x = &v[i].0; v[j].1 = v[j].1.wrapping_add(1); x }`): the box
  `v[i].0` shared, the share-absorb of a non-`Copy` leaf, `v[j].1` written while the column is
  shared, `v` given up, `x` returned; RustHorn's specification. `0 < syn_bsize` of the element by
  `struct_offset_bound` (a `u64` field). Manifest: `@print max_usize`, `@check` of the two new
  rules; setup.txt: `!assumptions … share_box_type`.
- Not done (recorded): the compound unblock of a shared column of non-`Copy` leaves at a local
  lifetime (`scunblk_slice` fires the `ShrBlocked` leaves by `unblock_shr_blocked_bown`, whose
  inheritance now holds its credit; expected to work as is, not tried in an example); the
  `Owned`-mode compound unblock at a slice-typed hole (`Box<[T]>`) and an example of a split of a
  slice with a shared column (stage-5 leftovers, unchanged).

## Stage C: the column form of `&mut` elements (stage 8, item 1) (begun)

### Done (clean `make -j16 vos && make -j16 vok`)

- slice_uniq_col.v (new): the column unfold and fold of the unique borrows at a position `Ke`
  (struct fields, `pctx_fields Ke`) of every element, at the whole referent of a unique borrow
  (`is_Some (pctx_uend K)`), with normal unique-borrow nodes (receipts `⧗2` each).
  - `tok_open E C P Z` (internal): an access to a token `C` under any timeless guard of `P`;
    `tok_open_list`: the tokens of a list of accesses at once (the guard split in halves, one per
    access, `frac_split_guard_in_half`); the list version of `proph_idx_bor_gen_tok_acc` of the
    plan.
  - `uniq_ofty_unfold_open` / `elem_uniq_unfold_open` / `slice_uniq_unfold_open`: each element's
    leaf `OfTy (&uniq{κ'} ty)` at `Owned 0` gives the token of its prophecy variable
    (`elem_uprvar Ke x`) and, when it is given back, the node (`uniq_ofty_unfold_bown`) with the
    receipts `⧗2` of one package.
  - `vplace_conv_slice_uniq_unfold` (`vplace_conv_genmWIPX` with `c' = max_usize` packages,
    `max_usize_len` with `0 < syn_bsize 𝔄`, `pkg_split_list`): the enclosing borrow rebodied by
    `cpd_rebody_gen` and reserved on `ζl' = elem_uprvar Ke <$> ys` (`prfn_rsv_slice_uniq_unfold`),
    whose tokens go out to the framework (the borrows further out) and come back to the closer of
    `cpd_rebody_gen`, whose view shift gives them back to the elements' bodies.
  - **New rule** (new item) `type_vplace_slice_uniq_unfold_instr`: instruction `skips max_usize
    (Seq Skip Skip)`, premises `pctx_fields Ke`, `pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy
    (&uniq{κ'} ty)))) = []`, `is_Some (pctx_uend K)`, `κ'` and `pctx_lft K` alive, `0 < syn_bsize
    𝔄`; value unchanged.
  - The fold: `uniq_ofty_fold_bown_same` (the leaf at the tree of the node), `elem_uniq_fold`,
    `slice_uniq_fold`, `vplace_conv_slice_uniq_fold` (`vplace_conv` with the value relation
    `Forall2 (fold_rel Ke)`, the reservation kept; no per-element cost: the receipts of the nodes
    are dropped); **new rule** (new item) `type_vplace_slice_uniq_fold_instr` (`Seq Skip Skip`,
    spec `∀ ys', Forall2 (fold_rel Ke) (pctx_get K x.1) ys' → post -[(pctx_set K x.1 ys', x.2)]`);
    **new printed definition** `fold_rel` (the depths and the index of the value of the borrow at
    `Ke` changed, E4).
- examples/slice_uniq_column.v (new): `incr_col` (`*a[i].0 += 1; *a[i].0` for `a: &mut [(&mut
  u64, u64)]` in the column form: the column `.0` unfolded at once, the element `i` focused, its
  referent written through the node, unfocused, the column folded back, `a` given up; RustHorn's
  specification as for `incr_ref`).

### Not done; findings and plan for the rest of stage C

- **The absorb of a real lender (m1: `let x = &mut *a[i].0; a[j].1 += 1; *x += 1;`).** After the
  reborrow, element `i` is `(UniqLty (UniqBlocked u64 κ) β, OfTy u64)` with an entry in `ζm`; the
  uniform column needs the siblings at the same place type, whose refinement at a path without an
  entry is `PlaceIn` (D3 (a), `blk_rfn`). In `Uniq` mode a `UniqBlocked` leaf is
  `uniq_blocked_uniq` (ltype.v), which is `False` at `PlaceIn`: so the absorb needs the `Uniq`-mode
  phantom, an interpretation change of `uniq_blocked_uniq` at `PlaceIn` (internal; the
  interpretation is printed only as `@decl`). Two options, both internal:
  (i) the plan's: `cpd_own κ ξi ty (PatUniqBlocked α) (leaf_cnode ty) (inl lr)` for both cases (the
  sibling's body rebodied at the pinned pattern at its current value, not reserved; one opening per
  sibling, paid by packages);
  (ii) `⧖(S d `max` g) ∗ ofty_uniq κ ξi ty (PlaceIn x) d g tid l` (the unchanged body; no opening
  at the absorb or the unblock, no per-element cost).
  Sites that dismiss `PlaceIn` today and need the case (found): `uniq_blocked_uniq_unblock`
  (ltype.v), `leaf_uniq_mobs` (bown_obs.v), `giveup_vplace_uniq_ctask` (place_res_rslv.v),
  `tctx_drop_vplace_uniq` (place_resolve.v), `share_view_uniq_leaf_gen` (place_res_view.v),
  `unblock_tctx_vplace_uniq` (place_puniq.v; its spec `vplace_blk_fin` is the current value at
  `PlaceIn`, so the case is provable). With (i), `cpd_own_mobs` and `cpd_leaf_preresolve` (whose
  side condition holds at `PlaceIn`) cover three of them uniformly, and the view site can take the
  `ShrBlocked` branch's form; (ii) needs the `OfTy` arguments at each site. Then: the absorb rule
  below `PUniq β` (a position `pctx_app Kf (PUniq β PHole)`, not a `pctx_cpos`), the column unblock
  (element `i` as `unblock_tctx_vplace_uniq` at the element, the siblings back to `PatLeaf`), m1,
  m2, k.
- The `Owned`-mode column unfold (`Box<[(&mut T, U)]>`; one credit batch for the facts outside
  the laters, `big_sepL_laterN`) is not done.

## Next

Stage C, the rest (above: the `Uniq`-mode phantom of `uniq_blocked_uniq`, the absorb below
`PUniq`, the column unblock, m1, m2, k; the `Owned`-mode column unfold), then the other items of
the follow-up list (stage 9 column forms u1, r6, `slty_excl`, `lty_excl` of `SumAnyLty`; the
stage-4/5/6/7/2 leftovers), with bounded skips wherever a per-element cost was the blocker.

## Printed changes against `origin/main` (85e71c28) so far

| items | change | class |
|---|---|---|
| `ltype_obownb` | `@decl` of the interpretation's header again (the notation `ltype_obowncb false` and the declaration `ltype_obowncb` are gone) | approved (user decision 2026-12-29: the printed declaration back to its form before slice-unfold) |
| `type_vplace_slice_share_absorb_gen_instr`, `type_vplace_slice_share_absorb_sumany_gen_instr` | new rules (no `Copy`, `skips max_usize`, premise `0 < syn_bsize 𝔄`) | new items |
| `max_usize` | new printed definition | new item |
| `share_box_type` (examples/slice_share.v) | new example | new item |
| `type_vplace_slice_uniq_unfold_instr`, `type_vplace_slice_uniq_fold_instr` | new rules (the column unfold with `skips max_usize`, premise `0 < syn_bsize 𝔄`; the column fold with `fold_rel`) | new items |
| `fold_rel` | new printed definition | new item |
| `incr_col_type` (examples/slice_uniq_column.v) | new example | new item |

No existing printed statement changed otherwise (the `Copy` share-absorb rules keep their text).
