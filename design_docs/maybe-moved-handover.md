# Maybe-moved places and drop flags: handover

Branch `maybe-moved` (worktree `~/verus-belt-mm`), from `memory-model` at
359e4b04. Design: `design_docs/maybe-moved.md` (from `maybe-moved-design` 7bfc92c3; all of
D1-D12 approved). Stages S1-S5 as in §6 of the design.

## State

- S1 (done): `typing/drop_flag.v`: the flag token (`dflag_tok`), the flag element
  `f ◁ᵇ{φ, lk} o` (`dflag_own`), `f ◁ᵇ{φ} b`; `typed_body_dflag_new`, `tctx_dflag_abandon`,
  `tctx_dflag_weaken`, `tctx_dflag_known`, `type_dflag_read_instr`, `type_dflag_write_instr`,
  `wp_if_dflag`, `type_if_dflag`.
- S2 (done): the `MaybeMoved φ ty` constructor (last constructor of `lty`): interpretations
  (`Owned` only; `∃ b, dflag_tok φ (1/2) b ∗` the leaf `OfTy ty` if `b`, `Moved ty` otherwise,
  at the same pattern), the laws `ltype_own_maybe_moved`/`ltype_obown_maybe_moved`, every
  fixpoint, `lty_wfg` (`Sized ∧ wp_view = false`; `lty_uknode`/`lty_bknode`: only `UNone`),
  `lty_forget` True, `lty_mfreeb`/`lty_omem_gen` as `OfTy`, the peek case, every induction
  lemma. `lty_ind'` gives the hypotheses of `OfTy ty` and `Moved ty` for the case
  `MaybeMoved φ ty` (tactics `mm_case`, `mm_ihcase`, `mm_fill` in `ltype.v`).
- S3 (done): `hole_bconv_res` and the iProp-level `oplace_change_bhole_res` (place_own.v;
  `tctx_oplace_change_bhole_rel` is its instance at `True`); `typing/maybe_moved.v`:
  `lty_wf_to_maybe_moved_elim` (the elimination needs no well-formedness premise),
  `tctx_maybe_moved_intro` (+ `_init`, `_moved`), `oplace_maybe_moved_elim`,
  `tctx_maybe_moved_elim`, `type_if_maybe_moved` (no premise).
- S4 (done): `ECond (f: val) t` (edt, `edt_ind'`, `edt_unwinds`, `edrop`: the read of the flag
  is written `pe_addr (PEDeref (syn_kind boolₛ) (PELocal f))`, Σ-independent), `edt_okf E L Fs`
  (`edt_ok := edt_okf []`, notations) with `edt_ok_cond`, `dflags Fs`, the semantic premise
  `dflags_in Fs T` of `edrop_stmt`/`edrop_fields_stmt` (a flag of `Fs` can be taken out of the
  frame and put back), `edrop_cond_stmt`, `type_elaborated_drop_flags` (context
  `p ◁ₗown{n} lt +:: dflags Fs h++ T`), `type_elaborated_drop` its instance at `Fs = []`.
  The examples' explicit constructor arguments gained the `Fs` argument.
- S5 (done): examples `cond_drop_type` and `match_drop_type` (`examples/maybe_moved.v`),
  manifest entries and `!assumptions` lines, the deviations in §10 of the design doc; unused
  items deleted (`pctx_wty_moved_strong` is an older orphan, kept); full build (47 min), interface
  report with the axiom check (166 theorems: `functional_extensionality_dep`, `eq_rect_eq`,
  `classic`).
- Not done (optional or not cheap): `tctx_maybe_moved_forget`; the niche-layout variant of the
  second example (§10.11 of the design doc).

## Notes

- `dflag_tok` is defined in `ltype.v` (the interpretation of `MaybeMoved` needs it).
- The flag local's pointee context is written `POwn 1 (PHole (𝔅:=boolₛ))` (the type of the
  hole is not inferred).
