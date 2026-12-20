/-
Port of `src/guarding/tactics.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws

@[expose] public section

/-!
# `guarding.tactics` — the `leaf_*` tactic suite

The Rocq file is two layers:

1. a handful of `Local Lemma` helpers (`guard_weaken_helper_*`,
   `guard_goal_helper_*`, `lguards_open_helper`, `guards_open_helper`) that are
   thin wrappers around `guards_transitive_additive` / `guards_open_later` /
   `guards_open` with an arithmetic `replace … by lia` step, and
2. a set of `Tactic Notation`s built on top of them.

Both layers are ported. The helpers become ordinary Lean theorems (they are
*not* `private`: the macros below expand to applications of them, and a
`private` name would be inaccessible from importing modules — Rocq's `Local`
has no such restriction for `Ltac`). The tactic notations become Lean 4
`macro`s, following `VerusBelt/Guarding/Internal/MiscTactics.lean`.

## How the tactics transfer

Rocq's `iPoseProof (lem _ _ Q with "g []") as "g2"` relies on

* unification of the `_` arguments against the hypothesis `g`, and
* the `[]` specialisation pattern, which turns the remaining wand premise into
  a side goal.

iris-lean has exact counterparts of both: `ihave g2 := lem _ _ Q $$ g []` uses
the same `[]` spec pattern (see `Iris/ProofMode/Patterns/SpecPattern.lean`), and
`iHaveCore` runs `forallMetaTelescope` over the Lean-level arguments of the
term, registering every argument it cannot solve as a new goal. So the pure
side conditions (`E ⊆ E'`, `n ≤ m`, `F ⊆ E`) that Rocq leaves behind are left
behind in Lean too.

**Goal order.** In every `leaf_hyp` / `leaf_goal` tactic the pure side
conditions come *first* (they are pushed by `iHaveCore` before the proof-mode
subgoal is created), exactly as in the Rocq scripts, where
`leaf_hyp "g2" mask to E as "g3". { set_solver. }` discharges the mask
inclusion immediately.

**Argument syntax.** Rocq's `open_constr(Q)` becomes `term:max`, i.e. `Q` must
be atomic or parenthesised (`iprop(B ∗ C)`, `(E)`, `20`, `∅`). This is forced:
the `laters plus`/`laters minus` forms are followed by further keywords, and a
full-`term` slot would swallow them as a function application. Rocq's
`constr(g1)` / `constr(g2)` — which are hypothesis *name strings* — become
plain identifiers, and `constr(pat)` becomes an `icasesPat`.

Rocq `%I` ascriptions disappear; where the Rocq scripts write
`leaf_hyp "g1" lhs to (A ∗ D)%I as "g2"`, the Lean spelling is
`leaf_hyp g1 lhs to iprop(A ∗ D) as g2` (see PORTING.md on `iprop(…)`
notation slots).

The secondary keywords are `nonReservedSymbol`s (`&"rhs"`, `&"laters"`, …) so
that `rhs`, `lhs`, `mask`, `laters`, `plus` and `minus` stay usable as ordinary
identifiers elsewhere in the project.

**Antiquotation trap.** Splicing an `ident` into a `specPat` or `icasesPat`
slot must be written `$g:ident`. The `$(⟨g.raw⟩)` spelling also type-checks (and
pretty-prints identically!) but produces a node that `SpecPat.parse` /
`iCasesPat.parse` reject with `Macro.throwUnsupported`, which surfaces as the
thoroughly misleading `error: Unexpected syntax  icases+keep … with …`.

Every Rocq tactic in `tactics.v` is ported; none had to be dropped or faked.

## Tests

Rocq's `Section TacticsTests` (`tactics.v:133-211`) is carried over as a section
of `private theorem`s at the end of this file: they are the regression tests for
the macros. `test_leaf_hyp` / `test_leaf_hyp2` / `test_leaf_goal` /
`test_leaf_goal2` mirror the Rocq statements exactly; their *side goals* are
discharged with `guards_weaken_sep_l` instead of Rocq's `leaf_by_sep; iIntros
…; iFrame` scripts, and `leaf_by_sep` / `leaf_by_sep_except0` get dedicated
tests instead. `test_leaf_open` / `test_leaf_open_laters` drop the `□ (B → C)`
payload of the Rocq originals, which plays no role in exercising the tactic.
-/

namespace VerusBelt.Guarding

open Iris Iris.BI OFE

section TacticsHelpers

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]

local stepindex Nat
local bi (IProp GF)

/-- `guarding.tactics.guard_weaken_helper_right`.

Weaken the right-hand side of a guard hypothesis. (Rocq proves this from
`guards_transitive_additive` with `replace (n + 0) with n`; in Lean `n + 0` is
definitionally `n`, so this *is* `guards_transitive_left`.) -/
theorem guard_weaken_helper_right (A B C : IProp GF) (E : CoPset) (n : Nat) :
    ⊢ iprop((A &&{E; n}&&> B) -∗ (B &&{E}&&> C) -∗ (A &&{E; n}&&> C)) :=
  guards_transitive_left E A B C n

/-- `guarding.tactics.guard_weaken_helper_right_laters_plus`. -/
theorem guard_weaken_helper_right_laters_plus (A B C : IProp GF) (E : CoPset) (n m : Nat) :
    ⊢ iprop((A &&{E; n}&&> B) -∗ (B &&{E; m}&&> C) -∗ (A &&{E; n + m}&&> C)) :=
  guards_transitive_additive E A B C n m

/-- `guarding.tactics.guard_weaken_helper_left`.

Weaken the left-hand side of a guard hypothesis. -/
theorem guard_weaken_helper_left (A B C : IProp GF) (E : CoPset) (n : Nat) :
    ⊢ iprop((B &&{E; n}&&> C) -∗ (A &&{E}&&> B) -∗ (A &&{E; n}&&> C)) := by
  iintro #y #x
  iapply guards_transitive_right E A B C n
  · iexact x
  · iexact y

/-- `guarding.tactics.guard_weaken_helper_left_laters_plus`. -/
theorem guard_weaken_helper_left_laters_plus (A B C : IProp GF) (E : CoPset) (n m : Nat) :
    ⊢ iprop((B &&{E; n}&&> C) -∗ (A &&{E; m}&&> B) -∗ (A &&{E; n + m}&&> C)) := by
  -- Rocq: `replace (n + m) with (m + n) by lia`.
  have h := guards_transitive_additive E A B C m n
  rw [Nat.add_comm m n] at h
  iintro #y #x
  iapply h
  · iexact x
  · iexact y

/-- `guarding.tactics.guard_goal_helper_right`.

Weaken the left-hand side of a guard *goal*. (Rocq's `replace (0 + n) with n`;
in Lean this is `guards_transitive_right`.) -/
theorem guard_goal_helper_right (A B C : IProp GF) (E : CoPset) (n : Nat) :
    ⊢ iprop((A &&{E}&&> B) -∗ (B &&{E; n}&&> C) -∗ (A &&{E; n}&&> C)) :=
  guards_transitive_right E A B C n

/-- `guarding.tactics.guard_goal_helper_left`.

Weaken the right-hand side of a guard *goal*. -/
theorem guard_goal_helper_left (A B C : IProp GF) (E : CoPset) (n : Nat) :
    ⊢ iprop((B &&{E}&&> C) -∗ (A &&{E; n}&&> B) -∗ (A &&{E; n}&&> C)) := by
  iintro #y #x
  iapply guards_transitive_left E A B C n
  · iexact x
  · iexact y

/-- `guarding.tactics.guard_goal_helper_right_laters_minus`. -/
theorem guard_goal_helper_right_laters_minus (A B C : IProp GF) (E : CoPset) (n m : Nat)
    (le : m ≤ n) :
    ⊢ iprop((A &&{E; m}&&> B) -∗ (B &&{E; n - m}&&> C) -∗ (A &&{E; n}&&> C)) := by
  -- Rocq: `replace (m + (n - m)) with n by lia`.
  have h := guards_transitive_additive E A B C m (n - m)
  have e : m + (n - m) = n := by omega
  rw [e] at h
  exact h

/-- `guarding.tactics.guard_goal_helper_left_laters_minus`. -/
theorem guard_goal_helper_left_laters_minus (A B C : IProp GF) (E : CoPset) (n m : Nat)
    (le : m ≤ n) :
    ⊢ iprop((B &&{E; m}&&> C) -∗ (A &&{E; n - m}&&> B) -∗ (A &&{E; n}&&> C)) := by
  -- Rocq: `replace (n - m + m) with n by lia`.
  have h := guards_transitive_additive E A B C (n - m) m
  have e : n - m + m = n := by omega
  rw [e] at h
  iintro #y #x
  iapply h
  · iexact x
  · iexact y

/-- `guarding.tactics.lguards_open_helper`.

This is `guards_open_later` verbatim; Rocq restates it only so that the
`leaf_open_laters` tactic has a fixed head constant to `iMod`. -/
theorem lguards_open_helper (P Q : IProp GF) (E F : CoPset) (n : Nat) (su : F ⊆ E) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ P ={E, E \ F}=∗
      ▷^[n] (|={E \ F}=> (Q ∗ (Q ={E \ F, E}=∗ P)))) :=
  guards_open_later P Q E F n su

/-- `guarding.tactics.guards_open_helper`.

This is `guards_open` verbatim; see `lguards_open_helper`. -/
theorem guards_open_helper (P Q : IProp GF) (E F : CoPset) (su : F ⊆ E) :
    ⊢ iprop((P &&{F}&&> Q) -∗ P ={E, E \ F}=∗ (Q ∗ (Q ={E \ F, E}=∗ P))) :=
  guards_open P Q E F su

end TacticsHelpers

/-! ### The `leaf_*` tactics -/

section Tactics

open Lean Elab Tactic Iris.ProofMode

/-- `leaf_hyp g rhs to Q as g2` — weaken the right-hand side of the guard
hypothesis `g : A &&{E; n}&&> B` to `Q`, naming the result `g2`. Leaves the
side goal `B &&{E}&&> Q`.

Rocq: `leaf_hyp g1 rhs to Q as g2`. -/
macro "leaf_hyp " g1:ident &" rhs" " to " Q:term:max " as " g2:ident : tactic =>
  `(tactic| ihave $g2:ident := guard_weaken_helper_right _ _ $Q $$ $g1:ident [])

/-- `leaf_hyp g rhs to Q laters plus n as g2` — as `leaf_hyp … rhs to …`, but
the side guard `B &&{E; n}&&> Q` may itself take `n` laters, which are added to
the laters of `g`.

Rocq: `leaf_hyp g1 rhs to Q laters plus n as g2`. -/
macro "leaf_hyp " g1:ident &" rhs" " to " Q:term:max
    &" laters" &" plus" n:term:max " as " g2:ident : tactic =>
  `(tactic| ihave $g2:ident := guard_weaken_helper_right_laters_plus _ _ $Q _ _ $n $$ $g1:ident [])

/-- `leaf_hyp g lhs to Q as g2` — weaken the left-hand side of the guard
hypothesis `g : B &&{E; n}&&> C` to `Q`, naming the result `g2`. Leaves the
side goal `Q &&{E}&&> B`.

Rocq: `leaf_hyp g1 lhs to Q as g2`. -/
macro "leaf_hyp " g1:ident &" lhs" " to " Q:term:max " as " g2:ident : tactic =>
  `(tactic| ihave $g2:ident := guard_weaken_helper_left $Q $$ $g1:ident [])

/-- `leaf_hyp g lhs to Q laters plus n as g2`.

Rocq: `leaf_hyp g1 lhs to Q laters plus n as g2`. -/
macro "leaf_hyp " g1:ident &" lhs" " to " Q:term:max
    &" laters" &" plus" n:term:max " as " g2:ident : tactic =>
  `(tactic| ihave $g2:ident := guard_weaken_helper_left_laters_plus $Q _ _ _ _ $n $$ $g1:ident [])

/-- `leaf_hyp g mask to E as g2` — widen the mask of the guard hypothesis `g`
to `E`. Leaves the pure side goal `E₀ ⊆ E`, where `E₀` is `g`'s mask.

Rocq: `leaf_hyp g1 mask to E as g2`. -/
macro "leaf_hyp " g1:ident &" mask" " to " E:term:max " as " g2:ident : tactic =>
  `(tactic| ihave $g2:ident := guards_weaken_mask _ $E _ _ $$ $g1:ident)

/-- `leaf_hyp g laters to n as g2` — raise the later count of the guard
hypothesis `g` to `n`. Leaves the pure side goal `n₀ ≤ n`.

Rocq: `leaf_hyp g1 laters to n as g2`. -/
macro "leaf_hyp " g1:ident &" laters" " to " n:term:max " as " g2:ident : tactic =>
  `(tactic| ihave $g2:ident := lguards_weaken_later _ _ _ _ $n $$ $g1:ident)

/-- `leaf_goal rhs to Q` — on a goal `A &&{E; n}&&> C`, reduce to
`A &&{E; n}&&> Q` plus the side goal `Q &&{E}&&> C`.

Rocq: `leaf_goal rhs to Q`. -/
macro "leaf_goal " &"rhs" " to " Q:term:max : tactic =>
  `(tactic| iapply guard_goal_helper_left _ $Q)

/-- `leaf_goal lhs to Q` — on a goal `A &&{E; n}&&> C`, reduce to
`Q &&{E; n}&&> C` plus the side goal `A &&{E}&&> Q`.

Rocq: `leaf_goal lhs to Q`. -/
macro "leaf_goal " &"lhs" " to " Q:term:max : tactic =>
  `(tactic| iapply guard_goal_helper_right _ $Q)

/-- `leaf_goal lhs to Q laters minus n` — as `leaf_goal lhs to Q`, but the
`A &&{E; n}&&> Q` step is allowed `n` of the goal's laters, leaving `n₀ - n` for
the remainder. Also leaves the pure side goal `n ≤ n₀`.

Rocq: `leaf_goal lhs to Q laters minus n`. -/
macro "leaf_goal " &"lhs" " to " Q:term:max &" laters" &" minus" n:term:max : tactic =>
  `(tactic| iapply guard_goal_helper_right_laters_minus _ $Q _ _ _ $n)

/-- `leaf_goal rhs to Q laters minus n`.

Rocq: `leaf_goal rhs to Q laters minus n`. -/
macro "leaf_goal " &"rhs" " to " Q:term:max &" laters" &" minus" n:term:max : tactic =>
  `(tactic| iapply guard_goal_helper_left_laters_minus _ $Q _ _ _ $n)

/-- `leaf_goal mask to E` — on a goal `P &&{E'; n}&&> Q`, reduce to
`P &&{E; n}&&> Q` plus the pure side goal `E ⊆ E'`.

Rocq: `leaf_goal mask to E`. -/
macro "leaf_goal " &"mask" " to " E:term:max : tactic =>
  `(tactic| iapply guards_weaken_mask $E)

/-- `leaf_goal laters to n` — on a goal `P &&{E; m}&&> Q`, reduce to
`P &&{E; n}&&> Q` plus the pure side goal `n ≤ m`.

Rocq: `leaf_goal laters to n`. -/
macro "leaf_goal " &"laters" " to " n:term:max : tactic =>
  `(tactic| iapply lguards_weaken_later _ _ _ $n)

/-- `leaf_by_sep` — prove a guard goal `P &&{E; n}&&> Q` from the "separating"
view `□ (P -∗ ▷^[n] (Q ∗ (Q -∗ P)))`, stripping the `□`.

Rocq: `leaf_by_sep` = `iApply lguards_weaken; iModIntro`. -/
macro "leaf_by_sep" : tactic =>
  `(tactic| (iapply lguards_weaken; imodintro))

/-- `leaf_by_sep_except0` — as `leaf_by_sep`, but the separating view is only
required up to `◇`: `□ (P -∗ ▷^[n] ◇ (Q ∗ (Q -∗ P)))`.

Rocq: `leaf_by_sep_except0` = `iApply lguards_weaken_except0; iModIntro`. -/
macro "leaf_by_sep_except0" : tactic =>
  `(tactic| (iapply lguards_weaken_except0; imodintro))

/-- `leaf_open g with sel as pat` — open the guard `g : P &&{F}&&> Q` using the
hypothesis `sel : P`, destructing the resulting `Q ∗ (Q ={E \ F, E}=∗ P)` with
`pat`. Leaves the pure side goal `F ⊆ E`.

Rocq: `leaf_open g with sel as pat`. -/
macro "leaf_open " g:ident " with " sel:ident " as " pat:icasesPat : tactic =>
  `(tactic| imod guards_open_helper $$ $g:ident $sel:ident with $pat)

/-- `leaf_open_laters g with sel as pat` — as `leaf_open`, for a guard carrying
`n` laters; `pat` destructs the `▷^[n] |={E \ F}=> (Q ∗ …)` that comes back.

Rocq: `leaf_open_laters g with sel as pat`. -/
macro "leaf_open_laters " g:ident " with " sel:ident " as " pat:icasesPat : tactic =>
  `(tactic| imod lguards_open_helper $$ $g:ident $sel:ident with $pat)

end Tactics

/-! ### Tests (`tactics.v:133-211`) -/

section TacticsTests

open Iris.Std.LawfulSet

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]

local stepindex Nat
local bi (IProp GF)

/-- `guarding.tactics.test_leaf_hyp`. -/
private theorem test_leaf_hyp (A B C D : IProp GF) (E : CoPset) :
    (A &&{(∅ : CoPset); 3}&&> iprop(B ∗ C)) ⊢ iprop(A ∗ D) &&{E; 20}&&> B := by
  iintro #g
  leaf_hyp g rhs to B as g1
  · iapply guards_weaken_sep_l (∅ : CoPset) B C 0
  leaf_hyp g1 lhs to iprop(A ∗ D) as g2
  · iapply guards_weaken_sep_l (∅ : CoPset) A D 0
  leaf_hyp g2 mask to E as g3
  · exact fun x h => absurd h mem_empty
  leaf_hyp g3 laters to 20 as g4
  · omega
  iexact g4

/-- `guarding.tactics.test_leaf_hyp2`. -/
private theorem test_leaf_hyp2 (A B C D : IProp GF) :
    (A &&{(∅ : CoPset); 3}&&> iprop(B ∗ C)) ⊢ iprop(A ∗ D) &&{(∅ : CoPset); 20}&&> B := by
  iintro #g
  leaf_hyp g rhs to B laters plus 2 as g1
  · iapply guards_weaken_sep_l (∅ : CoPset) B C 2
  leaf_hyp g1 lhs to iprop(A ∗ D) laters plus 4 as g2
  · iapply guards_weaken_sep_l (∅ : CoPset) A D 4
  leaf_hyp g2 laters to 20 as g4
  · omega
  iexact g4

/-- `guarding.tactics.test_leaf_goal`. -/
private theorem test_leaf_goal (A B C D : IProp GF) (E : CoPset) :
    (A &&{(∅ : CoPset); 3}&&> iprop(B ∗ C)) ⊢ iprop(A ∗ D) &&{E; 20}&&> B := by
  iintro #g
  leaf_goal rhs to iprop(B ∗ C)
  · iapply guards_weaken_sep_l E B C 0
  · leaf_goal lhs to A
    · iapply guards_weaken_sep_l E A D 0
    · leaf_goal mask to (∅ : CoPset)
      · exact fun x h => absurd h mem_empty
      · leaf_goal laters to 3
        · omega
        · iexact g

/-- `guarding.tactics.test_leaf_goal2`. -/
private theorem test_leaf_goal2 (A B C D : IProp GF) (E : CoPset) :
    (A &&{(∅ : CoPset); 3}&&> iprop(B ∗ C)) ⊢ iprop(A ∗ D) &&{E; 20}&&> B := by
  iintro #g
  leaf_goal lhs to A laters minus 1
  · omega
  · iapply guards_weaken_sep_l E A D 1
  · leaf_goal rhs to iprop(B ∗ C) laters minus 3
    · omega
    · iapply guards_weaken_sep_l E B C 3
    · leaf_goal mask to (∅ : CoPset)
      · exact fun x h => absurd h mem_empty
      · leaf_goal laters to 3
        · omega
        · iexact g

/-- Exercises `leaf_by_sep` (the Rocq tests use it only inside the side goals of
`leaf_hyp` / `leaf_goal`). -/
private theorem test_leaf_by_sep (P : IProp GF) (E : CoPset) : ⊢ P &&{E}&&> P := by
  leaf_by_sep
  iintro p
  simp only [BIBase.laterN, Nat.repeat]
  isplitl [p]
  · iexact p
  · iintro q
    iexact q

/-- Exercises `leaf_by_sep_except0`. -/
private theorem test_leaf_by_sep_except0 (P : IProp GF) (E : CoPset) : ⊢ P &&{E}&&> P := by
  leaf_by_sep_except0
  iintro p
  simp only [BIBase.laterN, Nat.repeat]
  imodintro
  isplitl [p]
  · iexact p
  · iintro q
    iexact q

/-- `guarding.tactics.test_leaf_open`, simplified: the Rocq test uses a guarded
`□ (B → C)` purely to have something to apply, which adds nothing here. -/
private theorem test_leaf_open (A B : IProp GF) (E : CoPset) :
    iprop((A &&{E}&&> B) ∗ A) ⊢ iprop(|={E}=> A) := by
  iintro ⟨#g, a⟩
  leaf_open g with a as ⟨b, back⟩
  · exact fun x h => h
  imod back $$ b with p
  imodintro
  iexact p

/-- `guarding.tactics.test_leaf_open2`, simplified in the same way. -/
private theorem test_leaf_open_laters (A B : IProp GF) (E : CoPset) (n : Nat) :
    iprop((A &&{E; n}&&> B) ∗ A) ⊢ iprop(|={E, E \ E}=> ▷^[n] (|={E \ E, E}=> A)) := by
  iintro ⟨#g, a⟩
  leaf_open_laters g with a as lats
  · exact fun x h => h
  imodintro
  inext
  imod lats with ⟨b, back⟩
  imod back $$ b with p
  imodintro
  iexact p

end TacticsTests

end VerusBelt.Guarding
