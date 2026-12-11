# P3: exact union guards in the compound share — handover (branch `exact-unions`)

Worktree: `~/verus-belt-p3`, branch `exact-unions`, from `memory-model` at
`5214bf84`. Plan: `design_docs/exact-bytes.md` §9.3; implementation notes: §9.8.

## Rules

As `design_docs/followups-handover.md` (AGENT-WORKFLOW.md; `make -j16 vos && make -j16 vok` per
stage; full `make clean && make -j16` only before the merge; §11 comment style; §12 interface
scope; accepted axioms only; no `Admitted`; push to `share` only). Public statements may only get
weaker premises or more precise posts; any other change: stop and report.

## Status (newest last)

### UPDATE 0
- Worktree created; clean full build `make -j16`: exit 0, 47:30.

### UPDATE 1 (stage A: exact guards; `prfn_sval` an equation at unions)
- `bytes_xgrd`/`vbytes_xgrd` (own.v): guards at given frozen bytes, with `_grd`, `_grd_mono`,
  `_later_mono`, `_trans_r`, `_same`, `_sized`.
- Exact compositions: `fields_frz_xgrd`, `guards_fields_xfrz`, `bytes_xgrd_struct_r`
  (bytes_comb.v); `bytes_xgrd_sum_r`, `bytes_xgrd_union_r` (place_res_ops.v; `bytes_grd_union_r`
  deleted); `fields_frz_xgrd_array`, `bytes_xgrd_array_r` (place_pshr.v). The old `bytes_grd_*_r`
  are derived from them.
- ltype.v: `shr_blocked_owned_b`/`rshr_blocked_owned_b` keep the guard at their bytes `fbs`
  (`bytes_xgrd`/`vbytes_xgrd`); `shr_zsview` takes the tree `tπ` and keeps a guard at frozen bytes
  `fbs` with `syn_sized 𝔄 → ∀ π, bt_bytes (tπ π) = fbs`.
- place_share_comp.v: `node_xgrd` (slice nodes: per element, `fbs = concat fbss`, element
  lengths), `node_xsview` (at the tree); `shrin_share_stmt` returns `node_xsview … tπ`; every case
  gives the guard at the bytes of its tree. The union case takes the shared value `(rc, ponly i
  (Some y'))` from `ufield_ok` and `prfn_sval_bmask`. Deleted: `grd_extract_frz`,
  `node_zgrd`, `node_szview`, `shr_proc_wand_guard`.
- bytes_layout.v: `prfn_sval` at an unfolded union is `y.1 = s.1 ∧ (field exact)`;
  `prfn_sval_union`: `∃ z, prfn_sval r z ∧ y = (rc, ponly i (Some z))`; `prfn_sden` and
  `prfn_sval_nu_den` deleted; `prfn_sval_den`: `prfn_sval r y → ∀ π, prfn_den r π = vπ y π`.
- Example spec change: `share_whole_union` (examples/compound_box_union.v), more precise post.
- Build: `make -j16 vos && make -j16 -k vok`: exit 0 (11 min after the edits), no admits.
  Commit 97da1ff9.

### UPDATE 2 (stage B: unions in live `&uniq` referents; analysis of the exact rules)
- `lty_ucpd` (and the `UniqLty` case of `lty_shrinb`, weaker): referent `lty_shrinb true ∧
  lty_nouq` (new `lty_nouq`, manifest); `lty_rfn_ushrin_rsv` (replaces `lty_rfn_shrin_rsv`).
- New examples `share_whole_union_field`, `share_whole_uniq_cpd_union_field`
  (compound_box_union.v).
- Not done (decision needed): unions in `lty_shrinb false` / views / `lty_vcl`: the exact
  rules give the value of the place, but the value of an unfolded union may have other `Some`
  entries, while the shared value is at `ponly`; `lty_rfn_sval_exact` is false there. Options in
  exact-bytes.md §9.8 ((a) relational, recommended now; (b) normalized-value exact rules ~1 day;
  (c) an invariant on union values ~2 days). `lty_cunblk` union case: independent, not done.

### UPDATE 3 (final steps)
- memory-model merged in (a94588cd: manifest/report reorganization only; manifest merged
  cleanly, report regenerated).
- `make clean && make -j16`: exit 0, 47:21 (from scratch); after deleting the new orphans
  `guards_fields_frz`, `lty_shrin_nouq`, `lty_rfn_shrin_rsv` (tools/unused_items.py; the remaining
  `pctx_wty_moved_strong` is older), incremental `make -j16`: exit 0, 36:43. No `Admitted`.
- `make interface-axioms`: exit 0 (3:52), 169 checks, only the accepted axioms.
