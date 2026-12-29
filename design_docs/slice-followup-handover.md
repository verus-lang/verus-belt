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

## Representation (internal choices)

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

## Stage B: the share-absorb of non-`Copy` leaves (stage 5, item 4)

Plan: `gen_share_list` (slice_share_place.v): the leaves of a list shared one by one with
`ofty_owned_share_atb` (its inheritance keeps one credit for the later of the lifetime logic),
`£(m + (d + 1))` per leaf; `share_list_pkg`: either `copy_share_list` (a `Copy` type) or
`gen_share_list` with one package per leaf (`£(advance_credits D)`). The conversions
`vplace_conv_slice_share_absorb_uniq`/`_own` take `c'` packages and `inhabited (Copy ty) ∨
(max_usize ≤ c' ∧ 0 < syn_bsize 𝔄)`; the printed rule `type_vplace_slice_share_absorb_instr`
(`Copy`, `Seq Skip Skip`) keeps its statement; the new rule
`type_vplace_slice_share_absorb_gen_instr` (any leaf type, `skips max_usize (Seq Skip Skip)`,
premise `0 < syn_bsize 𝔄`) is a new item. The same for the `SumAnyLty` component
(slice_enum_share.v).

## Stage C: the column form of `&mut` elements (stage 8, item 1)

Plan (normal nodes in columns; no plain nodes):
- the column unfold `OfTy (&uniq{κ'} ty) → UniqLty (OfTy ty) κ'` element-wise, with the receipts
  `⧗(2 + m)` of every element's node from `(2 + m) * max_usize` receipts (`skips`), the facts
  outside the laters of all elements with one credit batch, and the reservation of every element's
  prophecy variable (`ζl'` the list of `uniq_prvar y_j ξ_j`; the guard split into one part per
  element); in `Uniq` mode at the whole referent this needs a rebody of the enclosing borrow with
  the reservation (as `vplace_conv_uniq_unfold_uniq`, for a list);
- the absorb of a real lender (E3 (a)): the siblings' referents become phantoms
  `UniqBlocked u64 κ` inside their own borrows (a rebody of each sibling's borrow at the pinned
  pattern, credits per element from packages);
- the column unblock at `†κ` (each sibling's borrow rebodied at `PatLeaf`);
- examples m1, m2, k.

## Next

Stage B, then stage C, then the other items of the follow-up list (stage 9 column forms u1, r6,
`slty_excl`, `lty_excl` of `SumAnyLty`; the stage-4/5/6/7/2 leftovers), with bounded skips wherever
a per-element cost was the blocker.
