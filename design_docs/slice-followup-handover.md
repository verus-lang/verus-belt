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

## Stage C: the column form of `&mut` elements (stage 8, item 1) (not started)

Normal unique-borrow nodes in columns (no plain nodes). Findings and plan (2026-12-29, from the
code; nothing implemented yet):
- **Column unfold** `SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))) → SliceLty (pctx_plug Ke
  (UniqLty (OfTy ty) κ'))`, `Ke` struct fields (`pctx_fields`), first at the whole referent of a
  unique borrow (`Uniq` mode, m1's `a: &mut [(&mut u64, u64)]`), then in `Owned` mode at the
  pointee of a box. Per element as `vplace_conv_uniq_unfold_own` (place_puniq.v): the facts
  `ty_vvalid`/`vptr_ok` of the referent from the leaf's ghost ownership (in `Uniq` mode the
  elements are at `Owned 0`: no laters; in `Owned m` mode one batch `£m` for all elements,
  `big_sepL_laterN`), the node's receipts `⧗(2 + m)` from one package per element (`⧗(2 + D)` with
  `m ≤ D`: `c' = max_usize` packages of `vplace_conv_genmWIPX`, `pkg_split_list`,
  `max_usize_len` with `0 < syn_bsize 𝔄`, true as the element holds a pointer), then
  `uniq_ofty_unfold_bown` at the leaf below `Ke` (an `obown_plug_fields_upd` variant with
  resources).
- **Reservations:** the new refinement of every element's node needs its prophecy variable
  `uniq_prvar y_j ξ_j` reserved (`prfn_rsv_uniq_leaf`), so `ζl'` is the list of all of them, with
  the tokens of every element's body borrow at once: a list version of
  `proph_idx_bor_gen_tok_acc` (util/proph_bor.v), by induction with
  `fractional.frac_split_guard_in_half` (one half of the guard per element, recombined by the
  closing). In `Uniq` mode the enclosing borrow is rebodied by `cpd_rebody_gen` (as in
  `vplace_conv_slice_share_absorb_uniq`), whose `Close` takes the reservation list and its tokens
  (`q:+[ζl']`).
- **Column fold** (back to `OfTy (&uniq …)`): as `uniq_ofty_fold_bown` per element, the receipts
  dropped; the value changes per element (E4: `∀ ms, length ms = length xs → post (zip_with …)`).
- **Absorb of a real lender (E3 (a))**: after `&mut *a[i].0` (the focused copy's node normal, its
  referent `UniqBlocked u64 κ`), each sibling's borrow is opened and its body rebodied at the
  pinned pattern `PatUniq (PatUniqBlocked κ)` at its current value (`PlaceIn`), not reserved, in
  `Uniq κ'` mode below the node; the laters of the openings cost credits per element: one package
  per element (`skips max_usize`).
- **Column unblock at `†κ`**: each sibling's borrow rebodied at `PatLeaf` (packages per element as
  above); element `i`'s referent takes the lender's final value.
- Examples m1 (`let x = &mut *a[i].0; a[j].1 += 1; *x += 1;`), m2 (shares through the elements'
  `&mut`), k.

## Next

Stage C, then the other items of the follow-up list (stage 9 column forms u1, r6,
`slty_excl`, `lty_excl` of `SumAnyLty`; the stage-4/5/6/7/2 leftovers), with bounded skips wherever
a per-element cost was the blocker.

## Printed changes against `origin/main` (85e71c28) so far

| items | change | class |
|---|---|---|
| `ltype_obownb` | `@decl` of the interpretation's header again (the notation `ltype_obowncb false` and the declaration `ltype_obowncb` are gone) | approved (user decision 2026-12-29: the printed declaration back to its form before slice-unfold) |
| `type_vplace_slice_share_absorb_gen_instr`, `type_vplace_slice_share_absorb_sumany_gen_instr` | new rules (no `Copy`, `skips max_usize`, premise `0 < syn_bsize 𝔄`) | new items |
| `max_usize` | new printed definition | new item |
| `share_box_type` (examples/slice_share.v) | new example | new item |

No existing printed statement changed otherwise (the `Copy` share-absorb rules keep their text).
