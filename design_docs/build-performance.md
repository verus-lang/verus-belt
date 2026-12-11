# Build performance (branch `build-speed`, 2026-11-08)

Goal: the clean full build had grown from ~30 min to well over 40 min (at `-j8`); find where
the time goes and make it faster without changing any definition or lemma statement. The
earlier round of performance work is "Step 7: performance" in
[verus-belt-phase3-design.md](verus-belt-phase3-design.md).

## Measurements

Clean `make TIMING=1 -j8` on the 8-core, 15 GB machine. The wall time of each file is
recorded by a wrapper around `tools/coqc-timeout` (`COQC=...`), and the critical path is
computed from `.Makefile.coq.d`. The peak memory of a single `coqc` is ~3.3 GB before
and ~2 GB after.

| | before (`95d9f03`) | after |
|---|---|---|
| wall time of the clean build | 2508 s (41.8 min) | 1402 s (23.4 min) |
| CPU time over all files | 6728 s | 4171 s |
| CPU time of `typing/examples/` | 3384 s | 1277 s |
| critical path | 2452 s | 1394 s |

The ten slowest files, before and after:

| file | before | after |
|---|---|---|
| `typing/examples/pcell_borrows.v` | 733 s | 127 s |
| `typing/pctx_acc.v` | 428 s | 63 s |
| `typing/examples/pcell_parts.v` | 316 s | 82 s |
| `typing/examples/pcell_move.v` | 238 s | 46 s |
| `typing/examples/own.v` | 238 s | 52 s |
| `typing/examples/array.v` | 181 s | 84 s |
| `typing/examples/place_res.v` | 167 s | 58 s |
| `typing/examples/new.v` | 143 s | 39 s |
| `typing/examples/place_own.v` | 135 s | 51 s |
| `typing/examples/place_deep.v` | 135 s | 34 s |

| slowest after | before | after |
|---|---|---|
| `typing/examples/pcell_borrows.v` | 733 s | 127 s |
| `typing/protocol.v` | 111 s | 109 s |
| `typing/place_pshr.v` | 86 s | 85 s |
| `typing/examples/array.v` | 181 s | 84 s |
| `typing/examples/slice.v` | 121 s | 82 s |
| `typing/examples/pcell_parts.v` | 316 s | 82 s |
| `typing/examples/niche.v` | 97 s | 81 s |
| `typing/place_puniq.v` | 90 s | 80 s |
| `lifetime/lifetime_full.v` | 103 s | 76 s |
| `typing/ltype.v` | 77 s | 76 s |

Before, the build was bounded by the chain `lifetime_full.v → type.v → … → ltype.v →
lpath.v → pctx_acc.v → place_*.v → place_share.v` followed by `pcell_borrows.v` (11 min
alone, of which 637 s was one `Qed`). After, it is bounded by the same chain of library
files (~1270 s, no file above 90 s) followed by `pcell_borrows.v` (127 s).

## Root causes and fixes

1. **Typing derivations through the proof mode (most of the examples).** Bisecting the
   `Qed`s (the rest of the derivation closed by a local axiom) showed a cost per step that
   grows with the position of the step, and a profile of the kernel (`eu-stack` samples of
   `coqc`) showed the time in `Typeops.execute`, branch typing and guard checking, not in
   conversion. Cause: every `iApply` goes through the proof mode, whose proof terms mention
   the goal several times; the goal contains the predicate transformer of the derivation, an
   evar that is instantiated step by step with the composition of the transformers of all
   the later steps (and, at `type_endlft`, with the unblock relations). So the proof term
   has a quadratic number of copies of the transformer, which the kernel re-typechecks one
   by one. (Instantiating a single relation `?f` in `pcell_borrows`, without any
   conversion, cost 62 s at `Qed`.) Fix (`typing/tyapply.v`): `tyapply r` applies a rule
   `Ps → (A -∗ B)` at the level of Coq (`eapply` through `emp_valid_wand_apply`), leaving
   `Ps` and `⊢ A`, and `tyexact r` a rule without continuation (`type_jump`); the
   `Closed`/`IntoVecVal` side conditions are solved by type classes, as `iApply` does. The
   examples use them for `type_seq`, `type_let`, `typed_body_tctx_incl`, `type_jump`,
   `typed_body_impl`, `type_newlft`, `type_endlft` and `type_new_bytes` (a mechanical
   replacement; `iIntros (v)` after `type_let` is kept). `swap_snd_n_type` (`new.v`):
   `Qed` 92 s → 12 s; `pcell_borrows_type`: 637 s → 84 s.
2. **`pctx_acc.v`: failing `apply`s.** In `pctx_acc` and `vroot_acc`,
   `destruct K; first [apply <hole case> | apply <compound case> | done]` took 100 s and
   264 s: a failing `apply` of the lemma of another case unfolds `pctx_acc_stmt` /
   `pctx_vacc_res`. Now one tactic per constructor. 428 s → 63 s for the file.
3. **`examples/own.v`: `wp_bind`'s `simpl`.** `wp_bind` ends with `simpl` on the whole
   goal, and the `Qed` spent ~50 s per `wp_bind` converting the goal with its simplified
   form; refolding the box at the end (`rebuild … by iApply "HΦ"`) cost another 27 s + its
   conversion. Now `wp_bind_nosimpl` (`typing/tyapply.v`; reduces only `fill`) and the box
   is not refolded. 238 s → 52 s.
4. Single slow tactics on the critical path:
   - `place_res_ops.v`: a `lia` with the whole context took 33 s; now `clear -` the depth
     hypotheses first (2 s).
   - `lifetime_full.v`: four `set_solver` calls choosing a dead atom (`A ∩ sd ≠ ∅` from
     `A ⊆ sa' ∪ sd` and `A ⊈ sa'`) took 27 s together; now a helper lemma
     `subseteq_not_subseteq_inter_ne`.
   - `place_puniq.v`: `iApply (uniq_ofty_unfold_own … _ _ _ _ …)` took 10 s to unify the
     conclusion; the depths and the location are now given explicitly (0.05 s).
   - `examples/tstruct.v`: `simpl_subst` took 60 s, stuck on the partial reduction of
     `ty_bsize S3_ty`; the size is hidden by a `set` during `simpl_subst`.

The fixes keep the line numbers of all items (the interface report quotes file:line), so
`make interface` changes only the header of `design_docs/interface.md`.

## Remaining hot spots

- **The chain of library files** (~1270 s) now bounds the wall time; the cost there is
  spread over many `Qed`s of 2–10 s (e.g. `place_pshr.v`, `place_puniq.v`, `ltype.v`,
  `lpath.v`: 50–85 s each, about half in `Qed`s). Splitting the long files, or making
  the examples depend on fewer of them, would shorten it.
- **`Print Assumptions`** in the examples: ~860 s CPU in total, 13–35 s per call even for
  small lemmas (each call traverses all the proof terms the lemma depends on). Done in the
  follow-up below (branch `example-cleanup`).
- **Size of the type indices.** The predicate transformers and contexts carry syntactic
  types such as `structₛ (c_layout [MInt i32; …]) […]`, which the notations of the
  examples (`Pt`, `TL`, `Pₛ`, …) expand in every copy. Done in the follow-up below.
- **`wp_bind`'s `simpl`** (`lang/proofmode.v`) may cost elsewhere too; replacing it by a
  reduction of `fill` only is a global change of goal shapes, not done here.
- `lifetime_internals/ra.v` (`lt_assoc`: a 216-case `destruct` with `set_solver`, 9 s) and
  `typing/protocol.v` (109 s, off the critical path) were not looked at in detail.

## Follow-up: example clean-up (branch `example-cleanup`, 2026-11-09)

The two proposals above, approved on 2026-11-09. No library file changed.

1. **`Print Assumptions`** is kept only at the end of `typing/examples/pcell_borrows.v`
   (the most complete example: a box made into a `PCell`, `borrow_mut` with a reborrow
   below it, `borrow`, a move of the cell after the borrows end, `into_inner`; it uses most
   of the place rules and the lifetime rules). The other 25 example files lost their 61 calls.
   The axiom table of `design_docs/interface.md` does not depend on them:
   `tools/interface/gen_interface.py` issues its own `Print Assumptions` for every
   `!assumptions` line of the manifest, so it is unchanged. `README.md` now points to
   `pcell_borrows.v` for the printed axioms.
2. **Local Definitions for the example types.** In 26 example files, the `Notation`s for
   struct/enum/array types, their layouts and their lists of syntactic types became
   `Local Definition`s (lists annotated `: syn_typel`), as `cm`/`CL`/`Cl` already were in
   `pcell_borrows.v`: e.g. `Pl`, `PL`, `Pₛ`, `Pt`, `Tl`, `TL`, `tri`, `Tt`, `Sl`, `SL`,
   `Sₛ`, `St`, `Ol`, `OL`, `RL`, `XL`, `Xt α`, `opt_pair`, `opt_ref α`, `optt`, `optₛ`,
   `At`, `Aₛ`, `Bt`, `Bₛ`, `boxt`, `cellt`, `pairt`, `pm`, `permt`, `ct`, `pair_ty`,
   `opt_ty`. The example statements now mention these definitions (same meaning, by
   δ-conversion). No proof needed a change: unification, `destruct` and type-class search
   unfold the definitions when needed, and `simpl` no longer expands them in the program,
   the contexts and the predicate transformers. Kept as notations: the one-word
   abbreviations (`i32t`, `i32ₛ`, `usizet`, `u8`, `NL`), the aliases (`pairₛ := Pₛ` in
   `place_res.v`), the lifetime contexts (`E`, `L`), the path contexts of the slice
   examples (`Ks1`, `Ks2`, `Kel`, `Kshr`, `Kuniq`, used by `rewrite /=` lemmas such as
   `Kel_vexpr`), and the global notations of the list type (`list.v`).

### Measurements

Clean `make -j8` (without `TIMING`), wall time per file recorded by a wrapper around
`tools/coqc-timeout`. "after (1)" is the state with only the `Print Assumptions` removed
(the example files rebuilt against the same library, `-j6`).

| | before (`c266647`) | after |
|---|---|---|
| wall time of the clean build | 1412 s | 1379 s |
| CPU time over all files | 4267 s | 3376 s |
| CPU time of `typing/examples/` | 1312 s | 436 s |

The wall time hardly changes: it is bounded by the chain of library files (~1270 s, see
above); the examples now all finish within it except `pcell_borrows.v` (99 s, of which
57 s `Qed` and 30 s its `Print Assumptions`).

| file | before | after (1) | after (1)+(2) |
|---|---|---|---|
| `pcell_borrows.v` | 126 s | 126 s | 99 s |
| `array.v` | 85 s | 21 s | 19 s |
| `slice.v` | 82 s | — | 14 s |
| `pcell_parts.v` | 82 s | 45 s | 35 s |
| `niche.v` | 81 s | 11 s | 12 s |
| `place_pshr.v` | 74 s | 9 s | 9 s |
| `slice_borrow.v` | 71 s | 11 s | 11 s |
| `slice_index.v` | 62 s | 12 s | 11 s |
| `place_res.v` | 59 s | 18 s | 17 s |
| `own.v` | 52 s | 41 s | 12 s |
| `place_own.v` | 51 s | 15 s | 14 s |
| `pcell_move.v` | 46 s | 30 s | 26 s |
| `function.v` | 46 s | 9 s | 9 s |
| `discr_frozen.v` | 43 s | 9 s | 9 s |
| `new.v` | 40 s | 16 s | 13 s |
| `place_deep.v` | 34 s | 14 s | 12 s |
| `uniq_partial.v` | 33 s | 5 s | 5 s |
| `pcell_example.v` | 31 s | 11 s | 12 s |
| `get_some_first.v` | 30 s | 15 s | 13 s |
| `unwind.v` | 27 s | — | 8 s |

(`slice.v` and `unwind.v` lost only their `Print Assumptions`; the files below 25 s gain
proportionally.) Most of the gain is (1); (2) matters where the types are large and the
derivations long: `own.v` (41 → 12 s), `pcell_borrows.v` (`Qed` 84 → 57 s), `pcell_parts.v`,
`pcell_move.v`, `new.v`.

The slowest files are now all library files (`protocol.v` 111 s, `place_pshr.v` 86 s,
`place_puniq.v` 80 s, `ltype.v` 76 s, `lifetime_full.v` 76 s) except `pcell_borrows.v`.

## Measurement after stage 1 of rule-simplification.md (branch `simplify-s1b`, 2026-11-11)

Clean `make -j8` (after `make clean`), wall time per file recorded by a wrapper around
`tools/coqc-timeout` (`COQC=…`). The wrapper's CPU times (`times` of the shell) came out as 0,
so the "CPU" row is the sum of the per-file wall times (one `coqc` per file, at most 8 at once
on the 8 cores; this is how close the two are in the measurement above).

| | after the example clean-up | after stage 1 (`simplify-s1` + `simplify-s1b`) |
|---|---|---|
| wall time of the clean build | 1379 s | 1551 s (+12 %) |
| sum of the per-file times | 3376 s (CPU) | 3702 s (+10 %) |
| of which `typing/examples/` | 436 s | 617 s |

The ten slowest files:

| file | before | after stage 1 |
|---|---|---|
| `typing/pctx_acc.v` | 63 s | 107 s |
| `typing/protocol.v` | 111 s | 102 s |
| `typing/examples/pcell_borrows.v` | 99 s | 100 s |
| `typing/place_puniq.v` | 80 s | 93 s |
| `typing/ltype.v` | 76 s | 90 s |
| `typing/place_pshr.v` | 86 s | 82 s |
| `lifetime/lifetime_full.v` | 76 s | 78 s |
| `typing/lpath.v` | 50–85 s | 76 s |
| `typing/place_share.v` | — | 69 s |
| `typing/place_res_ops.v` | — | 61 s |

No file regressed by more than 2×. The largest growth is `pctx_acc.v` (1.7×); compiled alone
against the same dependencies, the file at `memory-model` `91cd5b1` (after stage 1, before
`simplify-s1b`) takes 101 s and now 108 s, so the growth came with the earlier changes of the
access lemmas (stage 0/1 and the place-type work since `build-speed`), not with the
`syn_vsized` plumbing of `simplify-s1b` (+7 %). The comparison is not with the state just
before stage 0: the library also gained the M7 (b), G5 and slice work of 2026-11-09/10
(`ltype.v`, `place_puniq.v`, `place_share.v`, …) in between. Files unchanged since the
earlier measurement (`protocol.v`, `lifetime_full.v`) vary by −8 % and +2 %. The examples grew
(436 → 617 s, also over the same span; no single example is above 100 s); the growth was not
broken down per change.
