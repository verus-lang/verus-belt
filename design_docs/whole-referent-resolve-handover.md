# Whole-referent resolve: handover

Branch `whole-referent-resolve` (worktree `~/verus-belt-wref`), from
`memory-model` at `e59895c1`. Plan: `design_docs/blocked-referent-resolve.md` (stages S0–S4,
decisions B1–B5 approved: (L) for the shared case, fat roots covered, B4 out of scope).
Deviations from the plan are recorded in its last section.

## Status

- [x] S0: compound shared-blocked whole referent (`lty_blkleafb (ShrBlocked lt' _) = lty_ofty lt'`; nested case of `lty_share_view_gen`; example `giveup_whole_uniq` in `examples/compound_uniq.v`).
- [x] S1+S2 (one change, see the deviations in the plan, §9): the mutable lift and the reserved-blocked whole referent; examples in `examples/whole_referent.v`.
- [x] S3: shared-blocked leaf whole referent by (L) (see §9 of the plan); with it the B3 part of S4 (`lty_blkleafb` deleted, `lty_nblkin` renamed `lty_no_opened`, `lty_nblkref` deleted).
- [x] S4: cleanup (orphans deleted: `lstate_inj`, `guards_lft_meet`, `unblock_shr_blocked_owned`, `ltype_vown_uniq`, `unblock_shr_blocked_vown_ofty`, `pat_ok_mono`), examples (`examples/whole_referent.v`: `reborrow`, `reborrow_nested`, `rsv_give`, `reborrow_field`, `share_give`; `compound_uniq.giveup_whole_uniq`), B3 (done with S3).

## Approach of the mutable lift (S1)

In `Uniq` mode the interpretation of a leaf depends on its pattern (`leaf_uniq`). At the
pattern `PatUniqBlocked α` the leaf is now a one-node compound body (`uniq_blocked_uniq`):
`cpd_own κ ξi ty (PatUniqBlocked α) (λ p, bleaf (rleaf_bown false 0 ty p)) (inl lr)`, the node
being the `Owned 0` blocked leaf at a fat position (the node of `ltype_obown` of the leaf),
with a later credit for the conversion back. The prophecy variable of the borrow stays with the
owner, reserved on the variable of the reborrow.

- Creation (`borrow_wp_uniq`): the body is converted to a one-node compound body at the
  unblocked leaf (`ofty_uniq_cpd`), opened (`cpd_rebody_gen`), the leaf is borrowed as an
  `Owned 0` leaf (as `borrow_wp_fat`), and the body is closed at the blocked node, reserved on
  `[ζ]` with the token of the new variable.
- Unblock: `uniq_blocked_uniq_unblock` (from `cpd_own_unblock_fold`) gives the old shape of the
  inheritance.
- Give-up: pre-resolution through the reservation (`cpd_leaf_preresolve`).
- Nested: `share_view_uniq_blk`/`share_view_uniq_rsvblk`; the view of a nested borrow keeps the
  token guard only at `lty_tokleafb`.

## Log

- S0 done: vos+vok 9m24s, clean, no OOM. The leaf branches of `tctx_drop_vplace_uniq` and
  `giveup_vplace_uniq_ctask` close the compound shared-blocked case explicitly.
- Tool note: `coq-goals` uses the `.vo` files of the dependencies; after a change of a
  dependency, use a copy that runs `coqc -vok` (the `.vos` files), with `REPO` set to the worktree.
- S1+S2 done: vos+vok 12m08s, clean, no OOM. One runaway `iApply` (unification of
  `cpd_contents_blk_leaf` against the goal, minutes) fixed by explicit arguments. Internal
  statement changes: `leaf_uniq_unblock` (+`proph_ctx`, `uniq_ctx`, `£1`),
  `view_pctx_acc` (disjunctive premise), `unblock_tctx_oplace_res` (+`pctx_uend K2 = None`).
- S3 done: vos+vok 8m56s (incremental), clean, no OOM.
- S4 done: vos+vok 14m02s, clean. Next: full `make clean && make -j16`, `make interface`, `make interface-axioms`, merge.
- Final: clean `make clean && make -j16` 48m16s; `make interface` and `make interface-axioms` (175 checks, 4m00s) pass; no new orphans; no `Admitted`. Merged into `memory-model`.
