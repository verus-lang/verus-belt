/-
Port of `src/guarding/guard_later_pers.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws

@[expose] public section

/-!
# `guarding.guard_later_pers` — stripping a `▷` from the RHS of a guard

Say you have `P &&{E}&&> ▷ Q` and you want to eliminate the `▷`. If `Q` is
timeless, `guards_remove_later` does it. What if `Q` is the conjunction of a
timeless part and a persistent part? Persistent props can be moved in and out
of guards easily, so you can eliminate the `▷` by moving the persistent part
out, removing the later, then moving the persistent part back in. The class
`LaterGuardExtractable` automates finding such a decomposition.

## Port notes

* Rocq's record fields `extract_pers` / `extract_timeless` are `iProp`-valued,
  so they are named `extractPers` / `extractTimeless` per this project's
  convention; `lg_pers` / `lg_timeless` / `lg_split` keep their Rocq spelling.
* Rocq registers every field of a `Class` as an instance, so `lg_pers` and
  `lg_timeless` are globally available there. They are deliberately **not**
  `attribute [instance]` here: their heads are the projections
  `LaterGuardExtractable.extractPers` / `.extractTimeless`, which an instance
  search would have to unfold to match anything useful, and the users in this
  file need them only locally (`haveI := ex.lg_pers`).
* Rocq's `(pers: Persistent P)` / `(tl: Timeless T)` / `(ex: LaterGuardExtractable S)`
  explicit binders become instance-implicit binders.
-/

namespace VerusBelt.Guarding

open Iris Iris.BI OFE

section GuardLaterPers

variable {GF : BundledGFunctors}

local stepindex Nat
local bi (IProp GF)

/-- `guarding.guard_later_pers.LaterGuardExtractable`.

A decomposition of `P` into a timeless part and a persistent part. The point is
that the persistent part can be pulled out of a guard, so that
`guards_remove_later` applies to what is left. -/
class LaterGuardExtractable (P : IProp GF) where
  /-- `guarding.guard_later_pers.extract_pers`. -/
  extractPers : IProp GF
  /-- `guarding.guard_later_pers.extract_timeless`. -/
  extractTimeless : IProp GF
  /-- `guarding.guard_later_pers.lg_pers`. -/
  lg_pers : Persistent extractPers
  /-- `guarding.guard_later_pers.lg_timeless`. -/
  lg_timeless : Timeless extractTimeless
  /-- `guarding.guard_later_pers.lg_split`. -/
  lg_split : P ⊣⊢ iprop(extractTimeless ∗ extractPers)

/-- `guarding.guard_later_pers.later_guard_extractable_pers`: a persistent `P`
decomposes as `True ∗ P`. -/
instance later_guard_extractable_pers (P : IProp GF) [pers : Persistent P] :
    LaterGuardExtractable P where
  extractPers := P
  extractTimeless := iprop(True)
  lg_pers := pers
  lg_timeless := inferInstance
  lg_split := true_sep_flip

/-- `guarding.guard_later_pers.later_guard_extractable_timeless`: a timeless `T`
decomposes as `T ∗ True`. -/
instance later_guard_extractable_timeless (T : IProp GF) [timeless : Timeless T] :
    LaterGuardExtractable T where
  extractPers := iprop(True)
  extractTimeless := T
  lg_pers := inferInstance
  lg_timeless := timeless
  lg_split := sep_true_flip

/-- `guarding.guard_later_pers.later_guard_extractable_sep`: decompositions
combine over `∗`. -/
instance later_guard_extractable_sep (P1 P2 : IProp GF)
    [lg1 : LaterGuardExtractable P1] [lg2 : LaterGuardExtractable P2] :
    LaterGuardExtractable iprop(P1 ∗ P2) where
  extractPers := iprop(lg1.extractPers ∗ lg2.extractPers)
  extractTimeless := iprop(lg1.extractTimeless ∗ lg2.extractTimeless)
  lg_pers := by
    haveI := lg1.lg_pers; haveI := lg2.lg_pers; infer_instance
  lg_timeless := by
    haveI := lg1.lg_timeless; haveI := lg2.lg_timeless; infer_instance
  -- `rw [lg1.lg_split.to_eq]` is not available: the right-hand side mentions
  -- `extractTimeless P1`, so abstracting `P1` gives an ill-typed motive.
  lg_split := (sep_congr lg1.lg_split lg2.lg_split).trans sep_sep_sep_comm

section Extract

variable {hlc : HasLC} [InvGS_gen hlc GF]

/-- `guarding.guard_later_pers.extract_later1`. -/
theorem extract_later1 (X T P : IProp GF) (E F : CoPset) [Persistent P] [Timeless T]
    (su : F ⊆ E) :
    ⊢ iprop(iprop(X ∗ (X &&{F}&&> iprop(▷ (T ∗ P)))) ={E}=∗
      iprop(X ∗ ▷ (X &&{F}&&> iprop(T ∗ P)))) := by
  iintro ⟨x, #g⟩
  -- `▷ (T ∗ P) &&{F}&&> ▷ T`, i.e. Rocq's `g1` after `setoid_rewrite bi.later_sep`.
  have g1 : ⊢ iprop(▷ (T ∗ P)) &&{F}&&> iprop(▷ T) := by
    rw [(BI.later_sep : iprop(▷ (T ∗ P)) ⊣⊢ iprop(▷ T ∗ ▷ P)).to_eq]
    exact guards_weaken_sep_l F iprop(▷ T) iprop(▷ P) 0
  ihave #g3 : (X &&{F}&&> iprop(▷ T)) $$ []
  · iapply guards_transitive F X iprop(▷ (T ∗ P)) iprop(▷ T)
    · iexact g
    · iapply g1
  ihave #g4 : (X &&{F}&&> T) $$ []
  · iapply guards_transitive F X iprop(▷ T) T
    · iexact g3
    · iapply guards_remove_later T F
  imod guards_extract_persistent X iprop(▷ (T ∗ P)) iprop(▷ P) E F su $$ g x []
    with ⟨x2, #p⟩
  · iintro tp
    iapply BI.later_mono sep_elim_right
    iexact tp
  imodintro
  isplitl [x2]
  · iexact x2
  · inext
    iapply guards_include_pers P X T F 0
    · iexact p
    · iexact g4

/-- `guarding.guard_later_pers.extract_later`. -/
theorem extract_later (X S : IProp GF) (E F : CoPset) [ex : LaterGuardExtractable S]
    (su : F ⊆ E) :
    ⊢ iprop(iprop(X ∗ (X &&{F}&&> iprop(▷ S))) ={E}=∗ iprop(X ∗ ▷ (X &&{F}&&> S))) := by
  haveI := ex.lg_pers
  haveI := ex.lg_timeless
  rw [ex.lg_split.to_eq]
  exact extract_later1 X ex.extractTimeless ex.extractPers E F su

end Extract

end GuardLaterPers

end VerusBelt.Guarding
