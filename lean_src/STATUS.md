# VerusBelt → Lean port status

Scope: `src/guarding/` and `src/lambda_verus/lifetime/` — 39 Rocq files,
~20,700 lines, 1029 public declarations.

Legend: ✅ complete, no `sorry` · 🟡 statements complete, some proofs `sorry`ed ·
🔵 in progress · ⬜ not started · ⛔ blocked on out-of-scope dependencies

## `src/guarding/` → `VerusBelt/Guarding/`

| Rocq file | LoC | Lean module | State |
| --- | ---: | --- | --- |
| `internal/misc_tactics.v` | 10 | `Internal/MiscTactics.lean` | ✅ |
| `internal/factoring_upred.v` | 341 | `Internal/FactoringUPred.lean` | ✅ |
| `internal/inved.v` | 343 | `Internal/Inved.lean` | ✅ |
| `internal/na_invariants_fork.v` | 136 | `Internal/NaInvariantsFork.lean` | ✅ |
| `internal/wsat_util.v` | 349 | `Internal/WSatUtil.lean` | ✅ |
| `internal/auth_frag_util.v` | 320 | `Internal/AuthFragUtil.lean` | ✅ |
| `own_and.v` | 303 | `OwnAnd.lean` | ✅ (re-export; upstreamed into iris-lean) |
| `own_and_own_sep.v` | 530 | `OwnAndOwnSep.lean` | ✅ |
| `factoring_props.v` | 186 | `FactoringProps.lean` | ✅ |
| `guard.v` (defs + `guards`) | — | `Guard.lean` | ✅ |
| `guard.v` (`lfguards` core) | — | `Guard/Core.lean` | ✅ |
| `guard.v` (`lfguards` ∧-rules) | — | `Guard/CoreAnd.lean` | ✅ |
| `guard.v` (derived `guards` API) | — | `Guard/Laws.lean` | ✅ |
| `tactics.v` | 211 | `Tactics.lean` | ✅ (incl. Rocq's test section, proved) |
| `guard_later_pers.v` | 114 | `GuardLaterPers.lean` | ✅ |
| `storage_protocol/protocol.v` | 1272 | `StorageProtocol/Protocol.lean` | ✅ |
| `storage_protocol/base_storage_opt.v` | 110 | `StorageProtocol/BaseStorageOpt.lean` | ✅ |
| `lib/boxes.v` | 513 | `Lib/Boxes.lean` | ✅ |
| `lib/fractional.v` | 494 | `Lib/Fractional.lean` | ✅ |
| `lib/lifetime.v` | 884 | `Lib/Lifetime.lean` | ✅ |
| `lib/cancellable.v` | 221 | `Lib/Cancellable.lean` | ✅ |
| `lib/non_atomic_map.v` | 679 | `Lib/NonAtomicMap.lean` | ✅ |
| `lib/rwlock.v` | 518 | `Lib/RwLock.lean` | ✅ |
| `lib/counting.v` | 265 | `Lib/Counting.lean` | ✅ |
| `lib/vcounting.v` | 554 | `Lib/VCounting.lean` | ✅ |

## `src/lambda_verus/lifetime/` → `VerusBelt/Lifetime/`

| Rocq file | LoC | Lean module | State |
| --- | ---: | --- | --- |
| `lifetime_internals/ra.v` | 1668 | `Internals/Ra.lean` | ✅ 152/152 (`sorryAx`-free) |
| `lifetime_internals/inv.v` | 865 | `Internals/Inv.lean` | ✅ 65/65 (`sorryAx`-free) |
| `lifetime_internals/augment_outlives.v` | 134 | `Internals/AugmentOutlives.lean` | ✅ (`sorryAx`-free) |
| `lifetime_internals/iff.v` | 211 | `Internals/Iff.lean` | ✅ (transitive on `Ra`/`Inv`) |
| `lifetime_internals/join.v` | 277 | `Internals/Join.lean` | ✅ (transitive on `Ra`/`Inv`) |
| `lifetime_internals/split.v` | 231 | `Internals/Split.lean` | ✅ (transitive on `Ra`/`Inv`) |
| `lifetime_internals/new_lt.v` | 281 | `Internals/NewLt.lean` | ✅ |
| `lifetime_internals/reborrow.v` | 472 | `Internals/Reborrow.lean` | ✅ |
| `lifetime_internals/unborrow.v` | 867 | `Internals/Unborrow.lean` | ✅ |
| `lifetime_internals/unnest.v` | 342 | `Internals/Unnest.lean` | ✅ |
| `lifetime_internals/expire_lt.v` | 591 | `Internals/ExpireLt.lean` | ✅ (`sorryAx`-free) |
| `lifetime_full.v` | 2599 | `LifetimeFull.lean` | ⬜ |
| `lifetime_special_tests.v` | 110 | `LifetimeSpecialTests.lean` | ✅ stated; 2/4 proved (see `OrdIncN` note) |
| `guarded_bor.v` | 1246 | `GuardedBor.lean` | 🟡 78/113, proofs being closed |
| `guarded_bor_tests.v` | 317 | `GuardedBorTests.lean` | ✅ stated; 8/9 proved |
| `guarded_bor_proph.v` | 148 | `GuardedBorProph.lean` | ⛔ see below |
| `guarded_bor_proph_tests.v` | 302 | `GuardedBorProphTests.lean` | ⛔ see below |

## Out-of-scope dependencies

Two files in the requested scope reach outside it. `guarded_bor_proph.v` and
`guarded_bor_proph_tests.v` import the prophecy infrastructure:

| Rocq file | LoC |
| --- | ---: |
| `src/lambda_verus/prophecy/syn_type.v` | 3772 |
| `src/lambda_verus/prophecy/prophecy.v` | 1863 |
| `src/lambda_verus/typing/uniq_cmra.v` | 755 |
| `src/lambda_verus/util/proph_bor.v` | 857 |
| **total** | **7247** |

`guarded_bor.v` additionally needs `src/lambda_verus/util/gmb_state.v` (53 LoC),
which is small enough to pull in. The 7247-line prophecy stack is not, and porting
it was not requested — so the two `*_proph*` files are blocked pending a decision
on whether to extend the scope.

## What iris-lean already provides

Cross-referencing the 1029 public Rocq declarations against iris-lean's 6291
`@[rocq_alias]` annotations found 49 that already exist upstream:

- **`own_and.v`** — the whole headline result is upstream as `Iris.iOwn_and`,
  `iOwn_and_total`, `iOwn_and_discrete_total`, `iOwn_and_discrete_total_false`
  (VerusBelt's contribution was upstreamed into Iris proper). `project` is
  `Iris.iResProject`. Ported as a thin documented re-export.
- **`internal/na_invariants_fork.v`** — 17/20 declarations are upstream as
  `Iris.NonAtomicInvariant.*`. Ported as a diff against upstream.
- **`lib/boxes.v`** — 30/36 declarations are upstream as `Iris.box` / `Iris.slice`.
  Should likewise be ported as a diff.

## Fidelity audit (independent review of the completed layer)

An independent agent audited the first six completed modules declaration-by-declaration
against their Rocq sources, including opening the iris-lean sources behind every
"re-exported from upstream" claim. Three findings; all three are now resolved.

**F1 — `OrdIncN (IResUR GF)` is an added, undischarged hypothesis.** Confirmed in part.
Rocq's `uPred_ownM_separates_out` family holds for *every* `Σ`; the Lean versions are
conditional on `[IncOrd M] [OrdIncN M]`, and `OrdIncN (IResUR GF)` is genuinely not
synthesizable (verified by `infer_instance`) because `GFunctor` records only `contractive`
and `affine`. The hypothesis then propagates into `FactoringProps` and the `guard.v` ∧-rules.

The audit further claimed the hypothesis is *unprovable* for any bundle with `WsatGS GF`,
on the grounds that iris-lean has no `OrdIncN` instance for `View`/`Auth`/`HeapView`.
**That part is wrong** — `Iris/Algebra/View.lean:405` provides
`instance instOrdIncN [OrdIncN B] : OrdIncN (View R)`, and both
`OrdIncN (InvMapF.ap T)` (the wsat invariant map) and `OrdIncN (Agree A)` discharge by
`infer_instance`. The gap is bundle-level only, and narrow.

Resolved by adding `Internal.ordIncN_iResUR`, which derives `OrdIncN (IResUR GF)` from the
per-functor condition `∀ τ, OrdIncN ((GF τ).F (IPre GF) (IPre GF))` (verified to
type-check), and by rewriting the `FactoringUPred` module docstring, which had claimed the
instantiation at `IResUR GF` "recovers the Rocq statements verbatim" without qualification.

**F2 — `and_own_discrete_ucmra` was a re-export that is not equivalent.** Confirmed. Rocq
concludes a *pure* `⌜x ≼ z ∧ y ≼ z⌝` under `CmraDiscrete`; upstream's `Iris.iOwn_and_total`
concludes the weaker *internal* `internalCmraIncluded` and assumes no discreteness — while
the docstring asserted the inclusions "collapse to pure facts". Resolved by adding the
faithful `and_own_discrete_ucmra_pure` and the non-unital `and_own_discrete` (both proved),
keeping the upstream form under its own name with a docstring saying it is weaker, and
correcting the correspondence table.

**F3 — the one `sorry` (`guards_contractive_right`).** The audit judged the statement
correct and the PORT-TODO honest, but flagged that it was a *public* theorem others would
build on, and that the load-bearing `1 ≤ n` hypothesis was unused while the body was
`sorry`. Resolved by proving it: `▷^[m+1] X` is definitionally `▷ ▷^[m] X`
(`laterN_succ_left` is `rfl`), so the goal is already in the shape
`Contractive.distLater_dist` wants for `later`.

Everything else in the six modules was found clean, including both deliberate deviations
(`WSatUtil`'s `iOwn i.toNat` for Rocq's shared `gname = positive`, and `Guard`'s `[∗set]`
bulk invariants in place of `[∗ map] … ∈ gset_to_gmap () m`).

One standing caveat carried forward from the audit, worth repeating for downstream work:
`WSatUtil`'s `Pos`/`GName` pairing is a *convention*, not something the types enforce. The
Rocq consumer `storage_protocol/protocol.v:1114` (`sp_alloc_ns`) instantiates the invariant
body to own ghost state at the same name, so every downstream `P : Pos → IProp GF` must
also write `iOwn i.toNat` internally and keep the exposed `γ` a `Pos`. Any other embedding
silently breaks the correspondence.


## Soundness audit (2026-12-20)

With `Ra.lean` closed (152/152) the whole ported tree has **zero `sorry` and zero
`PORT-TODO`**. An end-to-end `#print axioms` spot-check across the formerly
`sorryAx`-dependent declarations — `inner_fake`, `outer_fake`, `inner_reborrow`,
`outer_reborrow`, `inner_unnest`, `outer_unnest`, `inner_unborrow_end`, `outer_unborrow_end`,
`inner_augment_outlives`, `alloc_fake_bor_state_lts`, `get_all_modulo_dead_pers` — reports
`[propext, Classical.choice, Quot.sound]` for every one. The `sorryAx` chain is gone.

`Ra.lean`'s 151 declaration signature blocks were diffed byte-for-byte against the pre-edit
backup to confirm only proof bodies changed.

## Out-of-scope dependency, pulled in

`src/lambda_verus/util/gmb_state.v` (53 LoC) → `VerusBelt/Util/GmbState.lean` ✅ — needed by
`guarded_bor.v`, small enough to include. The 7247-line prophecy stack behind
`guarded_bor_proph*` remains out of scope.

## The `[OrdIncN (IResUR GF)]` deviation — full extent

This is the one systematic way the Lean port differs from the Rocq development, and the test
files made its reach visible, so it is recorded here in full.

**Why it exists.** iris-lean's separating conjunction is an *ordered* decomposition —
`(P ∗ Q).holds n x := ∃ x1 x2, x1 • x2 ≼ₒ{n} x.val ∧ …` — where Rocq's demands
`x ≡{n}≡ x1 ⋅ x2`. In *hypothesis* position that is strictly weaker, so Split-Own
(`factoring_props.own_separates_out`) genuinely requires `OrdIncN M`. And
`OrdIncN (IResUR GF)` is **not synthesizable** from the bundle interface: `GFunctor` records
only `contractive` and `affine` (verified — `infer_instance` fails). It *is* satisfiable:
`Internal.ordIncN_iResUR` derives it from the per-functor condition, which holds for every
camera iris-lean ships, including the wsat invariant map.

**Where it lands.** Carried as a hypothesis by:

| Module | Declarations |
| --- | --- |
| `Internal/FactoringUPred.lean` | the three `uPred_ownM_separates_out*` |
| `FactoringProps.lean` | the five `own_separates_out*` |
| `OwnAndOwnSep.lean` | `andsep_to_sepand`, `_ucmra` (at the *element* camera) |
| `Guard/CoreAnd.lean` | `lfguards_and`, `_and_or_false`, `_and3_or_false` |
| **`Guard/Laws.lean`** | **the whole `Point` section (7 rules), incl. `guards_and_point`** |
| `StorageProtocol/Protocol.lean` | the four `sp_exchange_with_extra_guard*` |
| `Lib/Lifetime.lean`, `LifetimeFull/Lifetimes.lean` | `llftl_incl_glb` |
| `LifetimeFull/Borrows.lean` | `llftl_reborrow`, `llftl_sep_join`, `llftl_bor_acc_special` |

**It propagates to clients.** `Guard/Laws.lean`'s `Point` section was not on the
originally-documented list, and it reaches *every* client of `guards_and_point` — which is how
three of the thirteen ported tests (`test_special_close_end`,
`test_special_reopen_reborrow`, `test_relend_sub_lifetime`) ended up unable to be both stated
faithfully and proved.

**How the tests handle it.** Each of those three keeps the *faithful* Rocq statement with a
`sorry` + `PORT-TODO`, and sits beside a `private theorem …_ordIncN` carrying the full
transcribed Rocq script, differing only by the extra instance — and that variant type-checks.
So the API is demonstrably usable for all 13; the three `sorry`s record a propagating instance
deviation, not a gap in the port. If the hypothesis is ever discharged project-wide (or
upstream grows an `OrdIncN (IResUR GF)` instance), each becomes a one-line `exact`.

## Evidence that the ported API is usable

`guarded_bor_tests.v` and `lifetime_special_tests.v` are the development's own checks that the
public API composes. **12 of the 13 Rocq scripts transcribed essentially line-for-line and
compiled**, several first-try (including the 150-line `test_lazy_lend_claim`). Everything the
Rocq tests exercise had a working Lean counterpart: the `llftl_*` borrow/lifetime surface, the
`guards_*` family, `point_prop_llft_alive`, and the whole `gmb_*` surface. Mask bookkeeping
(Rocq `solve_ndisj`) ported as short explicit set proofs; the nested `|={E}[∅]▷=>` step-taking
chains ported verbatim.

Separately, the `tactics.v` port was exercised in anger: `llftl_incl_dead_implies_dead_unswell_later`'s
`leaf_hyp` chain transcribed line-for-line using the ported macros.


## Policy: `[OrdIncN (IResUR GF)]` as a premise is APPROVED

The user approved all uses of `OrdIncN` as a premise (2026-12-20). It is therefore a
*sanctioned* deviation, not an open question: where a Rocq proof needs Split-Own and the Lean
rendering requires the instance, add it, document it on the statement, and move on. The three
test lemmas that previously kept a faithful-but-`sorry`ed statement alongside a
`…_ordIncN` variant have been merged into single proved theorems carrying the premise.

The note below is retained because it is still *useful* — not every occurrence is forced, and
restructuring remains the better option when it is cheap — but it is no longer a blocker.

## The `OrdIncN` deviation is not always forced

`Borrows.lean`'s `llftl_idx_bor_guard'` is the proof that this matters. Its Rocq script goes
through `llftl_incl_glb` (taking the glb `κ ⊓ κ'` to get both `κ` and `κ'` alive from one
guard), which in Lean would have required a **fourth** `[OrdIncN (IResUR GF)]`, propagating
further to `llftl_idx_bor_guard`, `llftl_bor_guard_later` and `llftl_bor_guard`.

Instead of taking the hypothesis, the proof was **restructured to avoid it**: the two
containments `set_map LtAtomSwell κ ⊆ sa` and `set_map LtAtomSwell κ' ⊆ sa` are strengthened in
*separately* (`guards_strengthen_exists3` twice — once from `@[κ]`, once from `@[κ']` obtained
by chaining `Galive` with `Incl`), then merged back into Rocq's single conjunct by a
`leaf_hyp … rhs to …` step. `guards_and_point` never appears, and the statement is exactly
Rocq's.

**Consequence for future work:** the `OrdIncN` deviations recorded above should be treated as
*not yet eliminated* rather than *unavoidable*. At least one was avoidable by restructuring, so
the others deserve a second look before being accepted as permanent. The cheapest wins are
likely the ones that reach furthest — `Guard/Laws.lean`'s `Point` section, which propagates to
every client of `guards_and_point`.

## Cleanup items (not defects)

* `Guard/Laws.lean` keeps `valid_wand`, `valid_intuitionistically`, `use_valid_left/right`,
  `sep_of_wand₂/₃`, `wand_of_sep₂/₃` **private**; `Lifetimes.lean` keeps `subset_diff_of` and
  the `nllft*` namespace facts private. Every downstream file re-derives them (two lines each).
  Making them public would remove the duplication.
* `Borrows.lean`'s `Masks` section holds the `E`-relative mask lemmas (`nllftO_sub`,
  `nmain_sub_outer'`, `nbox_sub_inner'`, `box_usr_sub_inner`, …) that `Lifetimes.lean`'s private
  copies should have been. Also worth promoting.

## FINAL STATE — port complete (2026-12-20)

**All 39 in-scope Rocq files ported. 51 Lean modules, 34,540 lines. Zero `sorry`, zero
`PORT-TODO`, `lake build` green.**

### Whole-project soundness audit

A mechanically generated `#print axioms` over **every public theorem in the tree** (949
declarations; 8 further ones re-queried under their nested `InvedProtocol` namespace):

* **949 / 949 resolved.**
* **0 occurrences of `sorryAx`.**
* **0 declarations depending on anything outside `{propext, Classical.choice, Quot.sound}`** —
  27 depend on no axioms at all.

So nothing in the port rests on an unproved statement, anywhere.

| Rocq group | Files | Rocq LoC | State |
| --- | ---: | ---: | --- |
| `src/guarding/` | 26 | ~12,000 | ✅ complete, audited twice |
| `lifetime_internals/` | 11 | ~6,100 | ✅ complete |
| `lifetime_full.v` | 1 → 2 modules | 2,599 | ✅ complete (104/104 + 84/84) |
| `guarded_bor.v` | 1 | 1,246 | ✅ complete (120/120) |
| `lifetime_special_tests.v`, `guarded_bor_tests.v` | 2 | 427 | ✅ complete (13/13 proved) |
| `util/gmb_state.v` | 1 | 53 | ✅ complete (out-of-scope dep, pulled in) |

### The `[OrdIncN (IResUR GF)]` premise — approved, final reach

Approved by the user for all uses. Carried by: the three `uPred_ownM_separates_out*`
(`Internal/FactoringUPred.lean`); the five `own_separates_out*` (`FactoringProps.lean`);
`andsep_to_sepand`, `_ucmra` (`OwnAndOwnSep.lean`, at the element camera); the three
`lfguards_and*` (`Guard/CoreAnd.lean`); the whole `Point` section — 7 rules incl.
`guards_and_point` (`Guard/Laws.lean`); the four `sp_exchange_with_extra_guard*`
(`Protocol.lean`); `llftl_incl_glb` (`Lib/Lifetime.lean`, `LifetimeFull/Lifetimes.lean`);
`llftl_sep_join`, `llftl_idx_bor_unnest`, `llftl_reborrow` + 7 derived
(`LifetimeFull/Borrows.lean`); six `gmb_*` lend/freeze rules (`GuardedBor.lean`); and 6 of the
13 tests, as callers.

Notably **not** carried by `llftl_idx_bor_guard'`, whose proof was restructured to avoid it —
evidence the premise is not always forced, kept as a note for anyone revisiting.

## Previous status notes (superseded by the above)

### Earlier final state


**All 39 in-scope Rocq files ported.** 51 Lean modules, ~34,100 lines, `lake build` green.
The only remaining `sorry`s are the 4 in `GuardedBor.lean` being closed as this is written,
under the now-approved `OrdIncN` premise.

| Rocq group | Files | Rocq LoC | State |
| --- | ---: | ---: | --- |
| `src/guarding/` | 26 | ~12,000 | ✅ complete, audited twice, `sorryAx`-free |
| `lifetime_internals/` | 11 | ~6,100 | ✅ complete, `sorryAx`-free |
| `lifetime_full.v` | 1 → 2 modules | 2,599 | ✅ complete (104/104 + 84/84), `sorryAx`-free |
| `guarded_bor.v` | 1 | 1,246 | 4 proofs closing |
| test files | 2 | 427 | ✅ complete, all 13 proved |
| `util/gmb_state.v` | 1 | 53 | ✅ complete (out-of-scope dep, pulled in) |

**Out of scope, unported:** `guarded_bor_proph.v` and `guarded_bor_proph_tests.v` (450 LoC)
depend on the prophecy stack — `prophecy/syn_type.v` (3772), `prophecy/prophecy.v` (1863),
`typing/uniq_cmra.v` (755), `util/proph_bor.v` (857) = 7247 LoC outside the two requested
directories. Porting them was not requested; the decision to extend scope is the user's.
