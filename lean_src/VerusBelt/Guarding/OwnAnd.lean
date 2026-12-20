/-
Port of `src/guarding/own_and.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.own_and`

The Rocq file `src/guarding/own_and.v` proves the "conjunction rule for `own`":

```coq
Lemma and_own (γ : gname) (x y : A) :
  (own γ x ∧ own γ y) ⊢ ∃ z , own γ z
      ∗ uPred_cmra_incl (Some x) (Some z)
      ∗ uPred_cmra_incl (Some y) (Some z).
```

These results have since been upstreamed into Iris proper (`iris.base_logic.lib.own`), and
iris-lean carries them as `Iris.iOwn_and` and friends. This module therefore does not
re-prove them: it records the correspondence and provides the VerusBelt spellings as
abbreviations so that downstream ports read like the Rocq originals.

`uPred_cmra_incl a b := ∃ c, b ≡ a ⋅ c` is iris-lean's `Iris.BI.internalCmraIncluded`,
written `iprop(a ≼ b)`.

| Rocq (`guarding.own_and`)              | iris-lean                              |
| -------------------------------------- | -------------------------------------- |
| `uPred_cmra_incl`                       | `Iris.BI.internalCmraIncluded` (`≼`)   |
| `project`                               | `Iris.iResProject`                     |
| `project_op`                            | `Iris.iResProject_op`                  |
| `project_iRes_singleton`                | `Iris.iResProject_iSingleton`          |
| `and_own`                               | `Iris.iOwn_and`                        |
| `and_own_discrete`                      | `and_own_discrete` (pure, via `internalCmraIncluded_discrete`) |
| `and_own_discrete_ucmra`                | `and_own_discrete_ucmra_pure` (faithful); `Iris.iOwn_and_total` is the weaker internal form |
| `and_own_discrete_ucmra_specific`       | `Iris.iOwn_and_discrete_total`         |
| `and_own_discrete_ucmra_contradiction`  | `Iris.iOwn_and_discrete_total_false`   |
-/

namespace VerusBelt.Guarding

open Iris Iris.BI OFE

section OwnAnd

variable {GF : BundledGFunctors} {F : COFE.OFunctorPre} [RFunctorContractive F] [ElemG GF F]
variable {γ : GName}

local stepindex Nat
local bi (IProp GF)

/-- `guarding.own_and.and_own`.

The conjunction of two `own`s at the same ghost name yields a common upper bound `z`
together with internal-inclusion witnesses for both conjuncts. -/
theorem and_own [OrdIncN (F.ap (IProp GF))] (a1 a2 : F.ap (IProp GF)) :
    (iOwn γ a1 ∧ iOwn γ a2) ⊢
      ∃ c, iOwn γ c ∗ (some a1 ≼ some c) ∗ (some a2 ≼ some c) :=
  iOwn_and

/-- `guarding.own_and.and_own_discrete_ucmra`, with the inclusions still *internal*.

Note this is **weaker than the Rocq lemma of that name**, which concludes a pure
`⌜x ≼ z ∧ y ≼ z⌝` under a `CmraDiscrete` hypothesis. This is upstream's form: it drops
discreteness and keeps `≼` as `internalCmraIncluded`. For the faithful statement use
`and_own_discrete_ucmra_pure` below. -/
theorem and_own_discrete_ucmra [OrdIncN (F.ap (IProp GF))] [IsTotal (F.ap (IProp GF))]
    (a1 a2 : F.ap (IProp GF)) :
    (iOwn γ a1 ∧ iOwn γ a2) ⊢ ∃ c, iOwn γ c ∗ (a1 ≼ c) ∗ (a2 ≼ c) :=
  iOwn_and_total

/-- `guarding.own_and.and_own_discrete_ucmra` — the faithful, *pure* form.

For a discrete camera the internal inclusions really do collapse to pure facts, which is
what the Rocq lemma asserts. -/
theorem and_own_discrete_ucmra_pure [ORA.Discrete (F.ap (IProp GF))]
    [OrdIncN (F.ap (IProp GF))] [IsTotal (F.ap (IProp GF))] (a1 a2 : F.ap (IProp GF)) :
    (iOwn γ a1 ∧ iOwn γ a2) ⊢ ∃ c, iOwn γ c ∗ ⌜a1 ≼ c ∧ a2 ≼ c⌝ := by
  refine (and_own_discrete_ucmra a1 a2).trans (exists_mono fun c => sep_mono_right ?_)
  exact (sep_mono internalCmraIncluded_discrete.mp
    internalCmraIncluded_discrete.mp).trans pure_sep.mp

/-- `guarding.own_and.and_own_discrete` — the non-unital corollary, in the `Option` camera.

Rocq states this for a plain (non-unital) `A`, where the common upper bound is only
available as `Some x ≼ Some z`. -/
theorem and_own_discrete [ORA.Discrete (F.ap (IProp GF))]
    [OrdIncN (F.ap (IProp GF))] (a1 a2 : F.ap (IProp GF)) :
    (iOwn γ a1 ∧ iOwn γ a2) ⊢
      ∃ c, iOwn γ c ∗ ⌜some a1 ≼ some c ∧ some a2 ≼ some c⌝ := by
  refine (and_own a1 a2).trans (exists_mono fun c => sep_mono_right ?_)
  exact (sep_mono internalCmraIncluded_discrete.mp
    internalCmraIncluded_discrete.mp).trans pure_sep.mp

/-- `guarding.own_and.and_own_discrete_ucmra_specific`.

If `z` is below every valid common upper bound of `x` and `y`, then owning `x` and `y`
simultaneously entails owning `z`. -/
theorem and_own_discrete_ucmra_specific [ORA.Discrete (F.ap (IProp GF))]
    [OrdInc (F.ap (IProp GF))] [IsTotal (F.ap (IProp GF))] {a1 a2 c : F.ap (IProp GF)}
    (h : ∀ w, ✓ w → a1 ≼ w → a2 ≼ w → c ≼ w) :
    (iOwn γ a1 ∧ iOwn γ a2) ⊢ iOwn γ c :=
  iOwn_and_discrete_total h

/-- `guarding.own_and.and_own_discrete_ucmra_contradiction`.

If `x` and `y` have no valid common upper bound, owning both at once is contradictory. -/
theorem and_own_discrete_ucmra_contradiction [ORA.Discrete (F.ap (IProp GF))]
    [OrdInc (F.ap (IProp GF))] [IsTotal (F.ap (IProp GF))] {a1 a2 : F.ap (IProp GF)}
    (h : ∀ w, ✓ w → a1 ≼ w → a2 ≼ w → False) :
    (iOwn γ a1 ∧ iOwn γ a2) ⊢ False :=
  iOwn_and_discrete_total_false h

end OwnAnd

end VerusBelt.Guarding
