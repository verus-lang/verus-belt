# Multi-variant sum places (`SumAnyLty`): handover

Branch `multi-variant-sum` (worktree `~/verus-belt-msum`), based on
`memory-model` a73f2b47. Design: `design_docs/multi-variant-sum.md` (decisions D1–D12 approved,
stages S1–S3; S4 deferred; deviations in its last section). Pushed to `share` after every stage.

## Status

- S1 (done): constructor `SumAnyLty EL lts` (last constructor of `lty`, last hypothesis of
  `lty_ind'`), its cases in the fixpoints and the induction lemmas; `sum_any_node`/`_bnode`;
  M1 (`sumany_sum_obown`, `sumany_sum_own`); tactic `sumany_case` (`ltype.v`). Flag F7: every
  lemma that moves a place below a unique borrow has an `lty_uok`/`lty_bok` premise at a kind
  other than `UNone`, which `SumAnyLty` never satisfies (`lty_uknode`); no `Uniq` interpretation
  was needed. Full build clean (baseline clean build of the branch point: 46m42s).
- S2 (done): `place_sum_any.v`: element-level hole change with receipts
  (`oplace_elt_change_bhole_rc`), the core element conversions (`oplace_elt_sum_sumany(_rc)`,
  `oplace_elt_sumany_sum(_rc)`); rules `tctx_oplace_sum_sumany` (join), `tctx_oplace_ofty_sumany`,
  `tctx_incl_oplace_sumany_elim` (M-incl), `tctx_fold_oplace_sumany`, `tctx_oplace_sumany_map`
  (M-map), `tctx_oplace_sumany_sum` (ghost case); `discr_rest`, `sumany_discr`,
  `wp_get_discr_rest`, `wp_get_discr_oplace_sum`, `type_case_oplace_sumany`; `unblock_tctx_cons`,
  `unblock_tctx_oplace_sumany(1)`; `lty_resolve_sumany`; `lty_forget` case (`lty_forget.v`).
  Helper for examples: `lty_wf_to_sum_sumany`. Optional Skip-receipt variant of the join not
  done (the examples have equal receipts in both variants).
- S3 (done): `edt_ok_enum_any`, `edrop_enum_any_stmt` (`elaborated_drop.v`); `discr_rest_tagged`,
  `sumany_discr_tagged`, `lty_wf_to_sumany` (`place_sum_any.v`); examples
  `move_join_drop_type`, `borrow_join_unblock_type` (`examples/sum_any.v`); manifest entries and
  `!assumptions` lines; interface regenerated.
- Final steps (done): `memory-model` had not moved; unused items deleted
  (`ltype_own_sum_pinj`, `sumany_sum_own`); `make clean && make -j16` in 47m04s; axiom check
  passed (only the accepted axioms; it took about 1h50 in one coqtop session, longer than the 1h
  bound of a first attempt); merged into `memory-model` with `--no-ff`.

## Notes for the next steps

- The interpretation of a component carries `⌜lty_otoks lt q = []⌝` (no opened nodes at its
  pattern), so that `ltype_obown_split` holds; `lty_wfg` requires `lty_noopen` of the components.
- In proofs by `lty_ind'`, the SumAny case is usually: `sumany_case r j r' IHs IHj` (after
  `iRevert` of the hypothesis), then the proof of the `SumLty` case with `IHj`.
- Recursive calls on components go through `hmap`/`hcmap` (`lty_rfn`, `lty_rok`, interpretations),
  `foldr and True (hcmap …)` (`lty_uok`, `lty_wfg`; `foldr_and_hcmap`), `foldr max 0 (hcmap …)`
  (`lty_nrc`; `max_hlist_with` is not accepted by the guard checker).

- Examples: keep the layout of the enum out of `simpl` (`remember (syn_mty (enumₛ EL El))`, as
  `simpl` on it computes the layout of the enum, which takes minutes and gigabytes); give the
  contexts of `unblock_tctx_oplace`/the fold rules explicitly (a `_` context makes the
  unification of `pctx_plug ?K _` with a compound place very slow); use `typed_body_impl` before
  `type_case_oplace` (otherwise its transformer is unified with the final specification).
