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

## Stage C: the column form of `&mut` elements (stage 8, item 1) (m1, m2, k done)

### Done (round 1, clean `make -j16 vos && make -j16 vok`)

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

### Done (round 2, clean `make -j16 vos && make -j16 vok`)

- **Orchestrator decision (2026-12-30, recorded):** for the `PlaceIn` case of `uniq_blocked_uniq`,
  whichever of (i)/(ii) is sound and simpler, preferring (ii) (no per-element cost); otherwise (i)
  with bounded-skips packages; no change to an existing printed statement other than pure
  weakenings, no program excluded.
- **(ii) does not work** (tried, not committed): the share view of `UniqLty (UniqBlocked ty α) κ'`
  (`share_view_uniq_blk`, `lty_view` of a `PatUniqBlocked` leaf: `view_leaf`, a full borrow of the
  `Owned` blocked leaf `uniq_blocked_fat_owned_b`) needs, at `PlaceIn`, a borrow of a blocked leaf
  whose inheritance gives the referent back only once `α` has ended; from the unblocked body
  (`ofty_uniq`, a borrow of the referent itself) no such borrow can be made (the lender of the
  borrow would get back a blocked leaf). (ii) also needs, at the unblock, the time receipt or a
  premise. So **(i)** is implemented: `uniq_blocked_uniq κ ξi ty α lr := cpd_own κ ξi ty
  (PatUniqBlocked α) (leaf_cnode ty) (inl lr)` for both cases (ltype.v; the interpretation is
  printed only as `@decl`, so no printed change).
- The sites: `uniq_blocked_uniq_unblock` and `leaf_uniq_unblock` (ltype.v) now give an equalizer
  `▷ (place_rfn_den lr :== vπ x)` at a new value `x` (at `PlaceIn` the unblocked value is not the
  same syntactic value), which is what their callers (`ltype_uniq_unblock_fold`,
  `unblock_tctx_vplace_uniq`) used; `leaf_uniq_mobs` unchanged (`cpd_own_mobs`);
  `giveup_vplace_uniq_ctask` (place_res_rslv.v) and `tctx_drop_vplace_uniq` (place_resolve.v):
  `cpd_leaf_preresolve` with `blk_rfn_dep` at both refinements; `share_view_uniq_leaf_gen`
  (place_res_view.v): the `UniqBlocked` branch takes the `ShrBlocked` branch's form;
  `unblock_tctx_vplace_uniq` (place_puniq.v): no case split (its spec `vplace_blk_fin` is the
  current value at `PlaceIn`). All internal.
- slice_uniq_absorb.v (new): `uniq_blocked_fat_owned_b_intro` (a blocked fat leaf at its current
  value from its bytes and ghost ownership), `ofty_uniq_phantom` (the body of a unique borrow at
  `κ ⊒ α` of a leaf at its current value rebodied as the phantom: `ofty_uniq_cpd`, `cpd_rebody_gen`,
  one later credit, no reserved variable), `uniq_node_phantom` (the `Owned` node of the borrow),
  `obown_plug_fields_upd`, `big_sepL2_upd_thread`, `slice_uniq_absorb_bconv`,
  `vplace_conv_slice_uniq_absorb` (`vplace_conv_genmWIPX` with `c' = max_usize` packages, one later
  credit per element, `Pp := α ⊑ β`, `κx := β`), `ghost_vplace_slice_uniq_absorb` and **new rule**
  (new item) `type_vplace_slice_uniq_absorb_instr`: `SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty)
  β)) px (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))` to `SliceLty (pctx_plug Kf (UniqLty
  (UniqBlocked ty α) β))`, instruction `skips max_usize (Seq Skip Skip)`, spec as
  `type_vplace_slice_absorb_instr` with the filter at `pctx_path (pctx_app Kf (PUniq β PHole)) []`;
  premises `pctx_fields Kf`, `syn_pindep 𝔇 = true`, `lty_colok false lt = true`, `is_Some
  (pctx_uend K)`, `pctx_lft K` and `β` alive, `lctx_lft_incl E L α β`, `0 < syn_bsize 𝔄`
  (`Sized 𝔄`: Rust requires it for slice elements).
- examples/slice_uniq_column.v: `reborrow_col` (m1 in the returning form: `fn reborrow_col<'a,
  'b>(a: &'a mut [(&'b mut u64, u64)], i: usize, k: usize) -> &'a mut u64 { let r = &mut
  *a[i].0; a[k].1 = a[k].1.wrapping_add(1); r }`): column unfold of `.0`, focus `i`, reborrow,
  absorb, `_blk` focus of `k`, write, unfocus, `a` dropped (`tctx_drop_vplace_uniq`) while the
  reborrow lives; RustHorn's specification (the final value of `a`: `a[k].1` incremented, the
  referent of `a[i].0` at the final value of `r`). Manifest `@check
  type_vplace_slice_uniq_absorb_instr`, setup `!assumptions … reborrow_col_type`.

### Done (round 3, clean `make -j16 vos && make -j16 vok`)

- **Choice for the column unblock (recorded):** the per-element later is taken in parallel, as the
  orchestrator preferred: the borrows of all the elements are opened at once (the guard split in
  halves, one per element), one later credit strips the laters of all their bodies, and one share
  of all the referents at a fresh lifetime observes the new values. So the unblock stays an
  `unblock_tctx` rule (no program step, no `Skip`s); the alternative of a new instruction-level
  unblock rule was not needed.
- slice_uniq_unblock.v (new):
  - `gopen E P Z` (internal): an opening under any timeless guard of `P`, behind one later; once the
    later is stripped, `Z G'` (which gives the guard back when it is closed). `gopen_mono`,
    `gopen_intro`, `gopen_sep` (two openings at once: the guard split in halves), `gopen_run` (one
    later credit).
  - `uniq_blocked_uniq_unblock_open`: the opening form of `uniq_blocked_uniq_unblock` (the body of
    the borrow opened, the blocked leaf unblocked; the value and its ghost ownership given out; the
    body closed at any depths not below those of the value).
  - `uniq_node_unblock_open` (the node `UniqLty (UniqBlocked ty α) β` in `Owned 0` mode, closed at
    `UniqLty (OfTy ty) β` at `uniq_bor_set_current v x`), `obown_plug_fields_gopen` (an opening at a
    position `Ke` of an element, struct fields), `elem_uniq_unblock_open`,
    `elems_uniq_unblock_open` (the list, `gopen_sep` per element, the depths the maxima),
    `slice_uniq_unblock_bown`, `lty_wfg_slice_ucol_unblock`.
  - **New printed definition** `elem_set_ucur Kf y x := pctx_set Kf y (uniq_bor_set_current
    (pctx_get Kf y) x)`.
  - **New rule** (new item) `unblock_tctx_vplace_slice_ucol`: after `α`, `SliceLty (pctx_plug Kf
    (UniqLty (UniqBlocked ty α) β))` to `SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))`; premises
    `pctx_fields Kf`, `pctx_hnsl K`, `is_Some (pctx_uend K)`, `pctx_lft K ⊓ ty_lft ty` and `β`
    alive, `Sized 𝔄` (Rust requires it for slice elements; no `Sized` on the referent type); spec:
    `x'.2 = x.2`, `∃ zs, length zs = length (pctx_get K x.1) ∧ x'.1 = pctx_set K x.1 (zip_with
    (elem_set_ucur Kf) (pctx_get K x.1) zs) ∧ ∀ j y z, … → vπ z π = place_rfn_den (blk_rfn
    (uniq_bor_current (pctx_get Kf y)) x.2 (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π`.
    Receipts: the column batch `S (pctx_vne K + pctx_vnmm K + 1)` of the blocked leaves pays the
    credits (access, the later of the bodies, the later of the equalizers, the share) and the depth.
- examples/slice_uniq_column.v: `set_ref_col` (k-like: `fn set_ref_col<'a, 'b>(a: &'a mut [(&'b
  mut u64, u64)], i: usize, v: u64) -> &'a mut [(&'b mut u64, u64)] { 'γ: { let r = &mut *a[i].0;
  *r = v; } a }`): column unfold of `.0`, focus `i`, reborrow at a local `γ`, absorb, write through
  `r`, `r` resolved, at `†γ` the column unblock, the column `.0` and the elements folded, `a`
  returned; RustHorn's specification (the denotations of the elements: the referent of `a[i].0` at
  `v`, the final value of `a[i].0` unchanged; the final value of `a` that of the result). Manifest
  `@check unblock_tctx_vplace_slice_ucol`, `@print elem_set_ucur`; setup `!assumptions …
  set_ref_col_type`.

### Done (round 4)

- examples/slice_uniq_column.v: `incr_both_col` (m1 in full: `'γ: { let x = &mut *a[i].0; a[k].1
  += 1; *x += 1; } a`: column unfold of `.0`, focus `i`, reborrow at a local `γ`, absorb, `_blk`
  focus of `k`, write of `a[k].1`, unfocus, `*x` incremented, `x` resolved, at `†γ` the column
  unblock, the borrows `.0` and the elements folded, `a` returned) and `reset_whole_col` (k: `'γ:
  { let r = &mut *a[i].0; *r = v; } 'δ: { let s = &mut a[i].0; **s += 1; } a`: after the column
  unblock and the fold of `.0`, the elements are folded and unfolded again (the place type of the
  element is then syntactically `M0`), `a[i].0` focused and borrowed whole at `δ`, the D3 (b)
  absorb (`type_vplace_slice_absorb_dep_instr`), `*s` unfolded, `**s` written, `*s` folded, `s`
  resolved, at `†δ` the column unblock (`unblock_tctx_vplace_slice_col`); a copy of `i` for the
  second focus, `copy_val_tctx_incl`); RustHorn's specifications. No new rule (as expected).
  Notes for writing such examples: a transformer that mentions a local lifetime needs `simpl;
  reflexivity` instead of the `reflexivity` of `tylet`/`tyseq` (the evar was created before the
  lifetime); the focus rules consume the index value.
- slice_uniq_share.v (new): m2, the share-absorb through `UniqLty`.
  - `uniq_node_share`: the node `UniqLty (OfTy ty) β` in `Owned 0` mode at a current value, to
    `UniqLty (ShrBlocked (OfTy ty) α) β`: the body of the borrow shared at `α`
    (`uniq_body_lift_share`, the existing lemma of the nested share at the whole referent), the
    shared view dropped; it takes `⧖(d max g)` and `£(1 + d)`.
  - `slice_uniq_share_bconv`, `lty_rfn_ushare` (the refinement does not change:
    `lty_rfn_share_absorb` at `pctx_app Kf (PUniq β PHole)`), `lty_num_receipts_ushare`,
    `vplace_conv_slice_uniq_share_absorb` (`vplace_conv_genmWIPX` with `c' = max_usize` packages,
    one package per element for `£(1 + dh)`, `⧖(dh max gh)` from `⧖D`; `κx := α`, `Pp := α ⊑ β ∗
    α ⊑ ty_lft ty`), `ghost_vplace_slice_uniq_share_absorb`.
  - **New rule** (new item) `type_vplace_slice_uniq_share_absorb_instr`: `SliceAtLty (pctx_plug Kf
    (UniqLty (OfTy ty) β)) px (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))` to `SliceLty
    (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))`, instruction `skips max_usize (Seq Skip
    Skip)`, spec `λ post '-[a], post -[a]`; premises `pctx_fields Kf`, `lty_colok false lt = true`,
    `is_Some (pctx_uend K)`, `elctx_sat E L (ty_outlives_E ty α)`, `pctx_lft K` and `α` alive,
    `lctx_lft_incl E L α β`, `0 < syn_bsize 𝔄`, `Sized 𝔄` (Rust requires it for slice elements).
    No `syn_pindep` premise: a share does not reserve a variable.
- examples/slice_uniq_share_col.v (new): `share_two_col` (m2: `let x = &*a[i].0; let y =
  &*a[j].0; *x + *y` for `a: &mut [(&mut u64, u64)]`: column unfold of `.0`, focus `i`, the share
  of `*a[i].0` by the generic rule (`type_share_place_instr`, `lty_sleaf_ofty`), the share-absorb
  through the borrows, `_blk` focus of `j`, the share of the shared-blocked `*a[j].0`
  (`lty_sleaf_shrblk_ofty`), unfocus, both read, `a` given up while the column is shared
  (`tctx_drop_vplace_uniq`); RustHorn's specification).

### Done (round 5, clean `make -j16 vos && make -j16 vok`): the `Owned`-mode column unfold

- **Choice (recorded):** two packages per element, `skips (max_usize * 2)` (written `max_usize *
  2`, so that `cbn` does not unfold the product): in `Owned m` mode the token of each element's
  variable is under the `▷^m` of the ghost ownership of its leaf, so each element needs `£m` (one
  package, `pkg_credits`) besides the receipts `⧗(2 + m)` of its node (the other package). The
  tokens still go out to the framework (the borrows further out reserve them).
- slice_uniq_col.v: `uniq_ofty_unfold_open`, `elem_uniq_unfold_open`, `slice_uniq_unfold_open`,
  `slice_uniq_close`, `elem_uniq_fold`, `slice_uniq_fold` generalized to a backend `bk` and a mode
  `m` (the `Uniq`-mode callers at `[] 0`, with `£0` from `lc_zero`); `prfn_bmask_pctx_fields`,
  `imap_Forall2_eq`, `prfn_bmask_elem_uniq`, `prfn_bmask_slice_uniq` (the masks of the leaves and
  nodes are empty, for `hole_cond_same_bytes`); `vplace_conv_slice_uniq_unfold_own`
  (`vplace_conv_genmWIPX` at `pctx_ltail K`, `c' = max_usize * 2`), `vplace_conv_slice_uniq_fold_own`.
  **New rules** (new items) `type_vplace_slice_uniq_unfold_own_instr` (premises as the `Uniq` rule
  with `pctx_hnsl K`, `pctx_ltail K = true` for `is_Some (pctx_uend K)`; instruction `skips
  (max_usize * 2) (Seq Skip Skip)`) and `type_vplace_slice_uniq_fold_own_instr` (`Seq Skip Skip`,
  the spec of the `Uniq` fold).
- examples/slice_uniq_column_own.v (new): `incr_box_col` (`*b[i].0 += 1; *b[i].0` for `b: &mut
  Box<[(&mut u64, u64)]>`; RustHorn's specification on the slice in the box). Manifest `@check` of
  both rules; setup `!assumptions … incr_box_col_type`.

### Done (round 6, clean `make -j16 vos && make -j16 vok`): the unblock of a shared column through `UniqLty`

- **Choice (recorded):** as `unblock_tctx_vplace_slice_ucol`, the borrows of all the elements are
  opened at once (`gopen`), so that one later credit strips the laters of all their bodies; no
  `Skip`s. The credits come from the column batch of the shared-blocked leaves
  (`shr_num_receipts` = 1 below a unique borrow): the access credits of the hole and the later
  credit of the openings. The value does not change (the inheritance of each share gives the
  referent back at its current value).
- slice_uniq_share.v: `cpd_own_unblock_fold_open` (the opening form of `cpd_own_unblock_fold_gen`:
  the body of the borrow opened behind one later), `shr_blocked_uniq_unblock_open`,
  `uniq_node_shr_unblock_open`, `elem_uniq_shr_unblock_open` (`obown_plug_fields_gopen` with the
  depths kept), `elems_uniq_shr_unblock_open`, `slice_uniq_shr_unblock_bown`,
  `lty_wfg_slice_ushr_unblock`, `lty_rfn_slice_ushr_unblock` (the refinements are equal).
  **New rule** (new item) `unblock_tctx_vplace_slice_ushr`: after `α`, `SliceLty (pctx_plug Kf
  (UniqLty (ShrBlocked (OfTy ty) α) β))` to `SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))`;
  premises `pctx_fields Kf`, `pctx_hnsl K`, `is_Some (pctx_uend K)`, `pctx_lft K` and `β` alive,
  `Sized 𝔄` (Rust requires it for slice elements); spec `x' = x`.
- examples/slice_uniq_share_col.v: `sum_into_col` (`'γ: { let x = &*a[i].0; let y = &*a[j].0; s =
  *x + *y; } a[k].1 = s; a`: the shares at a local lifetime, at its end the column unblocked, `a[k].1`
  written, the column and the elements folded, `a` returned; RustHorn's specification). Note: the
  transformer of a step whose place context mentions the local lifetime is unified with an evar
  created before it; `change` it to a form without the lifetime (`pctx_vloc`/`pctx_get` of the
  context with the unblocked element type, `lty_size (OfTy _)`). Manifest `@check
  unblock_tctx_vplace_slice_ushr`; setup `!assumptions … sum_into_col_type`.
- Not done: the same in `Owned` mode (`Box<[(&mut T, U)]>` with a shared column), if a program
  needs it (plan: as the rule, at `pctx_ltail K`, the hole in `Owned m` mode).

### Not done (stage C), plan

- Prophecy-dependent referents (`syn_pindep 𝔇 = false`, e.g. `&mut [(&mut &mut T, U)]`): the
  phantom at a default variable (D3 (b) form) is not done; such programs use the focus form.

## Stage 9 column forms: analysis (2026-12-30, not implemented)

Looked at before the closing; each item is larger than one round, so the branch was closed on the
state of stage C. What the implementation needs:
- **Exact-mask column unfold** (`SliceLty (pctx_plug Ke (OfTy (union_ty UL tyl)))` to `SliceLty
  (pctx_plug Ke (UnionLty UL tyl (uleaves tyl vm)))`, obligation `Forall (λ y, upat_p (pctx_get Ke
  y).2 = vm) xs`): an element conversion as `elem_convU` (slice_box_place.v), with a condition on
  the value of each element (for `lty_vin`, `rfn_conv` via `lty_rfn_union_uofty`, and the
  conversion). The conversion of each element is `union_uofty_unfold_b`, which allocates the
  counting storage of the node: it needs `↑bkN ⊆ E` and `bk_wf bk`. Neither is given to the
  callbacks today: the `Owned` case of `vhole_convh` and the callback of
  `uniq_hole_conv_slice_rfn` quantify over every mask. Plan: give the callback of
  `uniq_hole_conv_slice_rfn` the premise `lazyE ⊆ E` (three callers: place_proj_cases.v twice,
  slice_box_place.v; the `Uniq` case is at `bk = []`), and a variant of `vhole_convh` /
  `vplace_conv_gen_hole_rfnh` whose `Owned` callback gets `lazyE ⊆ E` and `bk_wf bk` (both
  available in `vplace_conv_gen`: `HE`, `#Wf`). About 250 lines, no example gains by itself.
- **Column fold:** `union_uofty_fold_b` gives the leaf at a new tree `λ _, bt_leaf fbs` (the tree of
  a union node is not a leaf, `union_tpin`), but the element-conversion framework keeps the tree.
  Needs a tree-changing element conversion (same bytes and no marks per element, the slice tree
  rebuilt from the new element trees, `hole_keep_bytes`), in both the `Uniq` case (new contents in
  `cpd_rebody`) and the `Owned` case.
- **Field-focused unfold:** changes every element's value (`union_keep_only f`); needs a
  value-changing column conversion (as `vplace_conv_genmF`, with a relation), and `syn_nocell` of
  the invalidated fields as `vplace_conv_union_drop`.
- **u1 (absorb through a union field):** `pctx_cpos` has no `PUnionF` step; the phantom
  `UniqBlocked` leaf in field `x` of each sibling needs the exclusive exchange of the sibling's
  storage (its counter and tokens of the bytes of `x` for the points-to, `bkslots`): new lemmas in
  the union-counting layer, then the absorb conversion at such positions.
- **r6** is a rejection example (`&a[j].0.y` while `a[i].0.x` is borrowed): no rule; a comment in
  the u1 example once u1 exists.
- **`slty_excl`:** `lty_excl (AsSliceLty n ty (SliceLty lt))` is `[]` today (the `SliceLty` case);
  M§4.4 makes it the exclusive bytes of the `n` elements. A change of the printed `lty_excl`
  (design-approved, M§4.4); it matters only for the slice place of an array below a union field
  with blocked elements. `lty_excl (SumAnyLty _ _)`: only if enum fields inside union fields of
  elements are needed (stage 0, point 17).

## Next (follow-up, after the merge of this branch)

1. Stage 9 column forms as analyzed above (unfold, fold, field-focused unfold, u1, r6,
   `slty_excl`, `lty_excl` of `SumAnyLty`).
2. Stage C rests: prophecy-dependent referents (`syn_pindep 𝔇 = false`, the D3 (b) phantom at a
   default variable); the `Owned`-mode unblock of a shared column (`Box<[(&mut T, U)]>`).
3. The zero-sized-element gap (keep `pm_valid` at the inner pointer steps of `pctx_bptrs` and pass
   it to the conversions, so that the per-element rules lose `0 < syn_bsize 𝔄`).
4. The stage-4/5/6/7/2 leftovers of `design_docs/slice-unfold-handover.md` ("Follow-up", items
   3–7), with bounded skips wherever a per-element cost is the blocker.

## Closing (2026-12-30)

`make clean`, then `make -j16 vos`, `make -j16 vok` and `make -j16`: no errors, no "Solve
Obligations tactic returned error"; no `Admitted`/`admit` in the sources. `make interface-axioms`:
`functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (362
checked theorems). `tools/interface/closure_check.py`: 0 missing. setup.txt: the modules
`examples.slice_uniq_column_own` and `examples.slice_uniq_share_col` added to `!require-only`
(their `!assumptions` lines were not found before).

Item-by-item diff of `design_docs/interface.md` against `origin/main` (85e71c28): 13 new items, 1
removed (`ltype_obowncb`), 6 changed: `ltype_obownb` (approved, below), `pctx_cfat` (no source
change: two definitions have this name, and the report now shows the one of slice_unblock_own.v,
which its manifest description names; it showed the one of place_read.v), `memcpy`,
`borrow_uniq`, `assume`, `array_repeat` (source line numbers only: `subst_skips` and
`is_closed_skips` in lang.v). Nothing needs approval.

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
| `type_vplace_slice_uniq_absorb_instr` | new rule (the absorb of a reborrow of the whole referent of an element's unique borrow, `skips max_usize`) | new item |
| `reborrow_col_type` (examples/slice_uniq_column.v) | new example | new item |
| `unblock_tctx_vplace_slice_ucol` | new rule (the column unblock of `UniqLty (UniqBlocked ty α) β` columns) | new item |
| `elem_set_ucur` | new printed definition | new item |
| `set_ref_col_type` (examples/slice_uniq_column.v) | new example | new item |
| `incr_both_col_type`, `reset_whole_col_type` (examples/slice_uniq_column.v) | new examples (m1, k) | new items |
| `type_vplace_slice_uniq_share_absorb_instr` | new rule (the share-absorb through the unique borrows of a column, `skips max_usize`) | new item |
| `share_two_col_type` (examples/slice_uniq_share_col.v) | new example (m2) | new item |
| `type_vplace_slice_uniq_unfold_own_instr`, `type_vplace_slice_uniq_fold_own_instr` | new rules (the column unfold and fold in `Owned` mode, `skips (max_usize * 2)`) | new items |
| `incr_box_col_type` (examples/slice_uniq_column_own.v) | new example | new item |
| `unblock_tctx_vplace_slice_ushr` | new rule (the column unblock of `UniqLty (ShrBlocked (OfTy ty) α) β` columns) | new item |
| `sum_into_col_type` (examples/slice_uniq_share_col.v) | new example | new item |

| `ltype_obowncb` | removed (the declaration of the dormant flag) | approved (same decision) |
| `pctx_cfat` | the report shows the definition of slice_unblock_own.v (named by its manifest description) instead of the same-named one of place_read.v; no source change | report correction |
| `memcpy`, `borrow_uniq`, `assume`, `array_repeat` | source line numbers only | no change |

No existing printed statement changed otherwise (the `Copy` share-absorb rules keep their text).
