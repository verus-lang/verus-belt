/-
Port of `src/lambda_verus/lifetime/lifetime_internals/expire_lt.v` from the VerusBelt
Rocq development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Lifetime.Internals.NewLt
public import VerusBelt.Lifetime.Internals.Unborrow
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.expire_lt` — expiring a lifetime atom

This is the last of the `lifetime_internals` support files.  It contains the rules that
*kill* a lifetime atom `k`, i.e. move it from `alive` to `dead`:

* `inner_instant_kill_lt` / `outer_instant_kill_lt` — killing an atom that was never
  alive in the first place (`k ∉ alive ∪ dead`), which costs nothing;
* `inner_kill_lt` — the real thing: take every invalidated borrow out of the box, run
  one step of the chain of future view shifts, and put the revalidated borrows back;
* `inner_kill_lt_unswell` — the cheaper variant for a non-`swell` atom, which needs no
  box surgery at all because `boxmap` does not change (`boxmap_unswell_eq`);
* `inner_kill_lt_maybe_swell` — the two combined, under a `▷?b`;
* `outer_kill_lt_step1` / `outer_kill_lt_step2` — the two phases of killing at the
  `outerInv` level, threading the `Delayed` token;
* `outer_unborrow_atomic` — the `outerInv` wrapper for `inner_unborrow_atomic`.

## Porting notes

* stdpp's `map_imap : (K → A → option B) → M A → M B` is **`Iris.Std.bindAlter`** — the
  same argument order, and it is a *field* of `Iris.Std.PartialMap`, with
  `Iris.Std.LawfulPartialMap.get?_bindAlter` as its characterisation.  stdpp's
  `map_lookup_imap` / `map_imap_empty` / `map_imap_insert` / `map_imap_delete` have no
  counterparts; the three that are needed are re-derived here as `bindAlter_empty`,
  `bindAlter_insert_some`, `bindAlter_insert_none`.
* stdpp's `from_option f d o` is `Option.elim o d f` — note the argument order flips.
* Rocq's `Local Instance`s `dead_pers` and `modulo_dead_pers` are already available as
  `Ra.pers_dead2` and `Ra.pers_modulo_dead2`, so they are not re-declared.
* `▷?b P` is `▷^[Bool.toNat b] P`, and iris-lean's `▷?` notation takes its body at
  `term:40`, so `▷?b |={E}=> …` has to be written `▷?b (|={E}=> …)`.
* `Nbox ∪ NllftUsr ∪ NllftUsr2` is left-associated in both developments.
* `inv_get_alive_dead_disj` is stated in Rocq as `inner_inv γ γd …` (the second ghost
  name of `inner_inv` is the *outlives* name `γo`); this is a harmless naming slip in
  the Rocq source — the lemma is parametric in both names — and is reproduced verbatim.
* **`∪` at a concrete map type picks the wrong instance.** `GmapOf V` is
  `Std.ExtTreeMap SliceName V compare`, which carries its own
  `Std.ExtTreeMap.instUnionOfTransCmp`; `Guarding.Lib.slice_empty_many` /
  `slice_fill_many` are stated over an abstract `M` and therefore use
  `Iris.Std.PartialMap.instUnion`.  The two are *not* defeq, so every union coming out
  of those two rules has to be written `@Union.union (GmapOf Bool)
  Iris.Std.PartialMap.instUnion _ _`, and `get?_union` has to be restated through the
  local `get?_unionP` to make `simp`/`rw` match.

## Status

All 19 public declarations are closed, with no `sorry`; `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` for each — in particular no `sorryAx`, so
nothing here leans on an open proof in `Ra.lean` / `Inv.lean` / `NewLt.lean` /
`Unborrow.lean`.
-/

namespace VerusBelt.Lifetime.Internals

-- `Iris.box` / `Iris.slice` are the *upstream* boxes; this file needs the
-- guarding-based fork from `VerusBelt.Guarding.Lib`, so the upstream names are hidden.
open Iris hiding box slice
open Iris.BI Iris.Std OFE
open Iris.BI.BigSepM Iris.BI.BigSepS
open VerusBelt.Guarding.Lib (slice box)

section FullBorrows

local stepindex Nat

variable {GF : BundledGFunctors} [LlftLogicGS GF] {hlc : HasLC} [InvGS_gen hlc GF]
  [Iris.BoxG GF]
variable (γ γo γd : GName)

local bi (IProp GF)

/-! ## Reading pure facts off the inner invariant -/

/-- `lifetime_internals.expire_lt.inv_get_alive_dead_disj`. -/
theorem inv_get_alive_dead_disj (alive dead blocked : LtAtomSet) :
    innerInv γ γd alive dead blocked ⊢ ⌜alive ## dead⌝ := by
  simp only [innerInv]
  refine exists_elim fun mbs => exists_elim fun mprops => exists_elim fun Ptotal =>
    exists_elim fun outlives => ?_
  refine (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans
    (sep_elim_right.trans sep_elim_left)))).trans ?_
  exact pure_mono fun h => h.2.1.1

/-- `lifetime_internals.expire_lt.inv_get_outlives_condition`. -/
theorem inv_get_outlives_condition (alive dead blocked : LtAtomSet)
    (outlives : OutlivesSet) :
    innerInv γ γo alive dead blocked ∗ Outlives γo outlives ⊢
      ⌜∀ o : LtAtomSet × LtAtom, o ∈ outlives →
        o.1 ⊆ alive ∪ dead ∧ o.2 ∈ alive ∪ dead⌝ := by
  simp only [innerInv]
  refine sep_exists_right.1.trans (exists_elim fun mbs => ?_)
  refine sep_exists_right.1.trans (exists_elim fun mprops => ?_)
  refine sep_exists_right.1.trans (exists_elim fun Ptotal => ?_)
  refine sep_exists_right.1.trans (exists_elim fun ol => ?_)
  iintro ⟨⟨-, -, -, -, %pures, -, outl⟩, Outl⟩
  icases (outlives_agree γo outlives ol) $$ [$Outl $outl] with %heq
  ipureintro
  subst heq
  exact pures.2.1.2.2.2.2.2

/-- `lifetime_internals.expire_lt.inv_get_outlives_consistent`. -/
theorem inv_get_outlives_consistent (alive dead blocked : LtAtomSet)
    (outlives : OutlivesSet) :
    innerInv γ γo alive dead blocked ∗ Outlives γo outlives ⊢
      ⌜outlivesConsistent dead outlives⌝ := by
  simp only [innerInv]
  refine sep_exists_right.1.trans (exists_elim fun mbs => ?_)
  refine sep_exists_right.1.trans (exists_elim fun mprops => ?_)
  refine sep_exists_right.1.trans (exists_elim fun Ptotal => ?_)
  refine sep_exists_right.1.trans (exists_elim fun ol => ?_)
  iintro ⟨⟨-, -, -, -, %pures, -, outl⟩, Outl⟩
  icases (outlives_agree γo outlives ol) $$ [$Outl $outl] with %heq
  ipureintro
  subst heq
  exact pures.2.2

/-! ## Pure set lemmas -/

set_option linter.unusedVariables false in
/-- `lifetime_internals.expire_lt.lemma_set6`. -/
theorem lemma_set6 (al' dd' alive dead : LtAtomSet) (h1 : al' ⊆ alive ∪ dead)
    (h2 : al' ## dead) : al' ⊆ alive := by
  intro x hx
  rcases LawfulSet.mem_union.mp (h1 x hx) with h | h
  · exact h
  · exact (h2 x ⟨hx, h⟩).elim

/-- `lifetime_internals.expire_lt.outlives_consistent_instant_kill`. -/
theorem outlives_consistent_instant_kill (alive dead blocked : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (k : LtAtom)
    (hk : k ∉ alive ∪ dead) (hwf : mapWf alive dead blocked outlives mbs)
    (hoc : outlivesConsistent dead outlives) :
    outlivesConsistent (dead ∪ {k}) outlives := by
  intro o ho hin
  rcases LawfulSet.mem_union.mp hin with h | h
  · exact fun hdisj => hoc o ho h
      (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left hdisj)
  · exact absurd ((LawfulSet.mem_singleton.mp h) ▸ (hwf.2.2.2.2.2 o ho).2) hk

/-- `lifetime_internals.expire_lt.outlives_consistent_preserved_on_kill`. -/
theorem outlives_consistent_preserved_on_kill (outlives : OutlivesSet)
    (dead : LtAtomSet) (k : LtAtom)
    (ho : ∀ other : LtAtomSet, (other, k) ∈ outlives → ¬(other ## (dead ∪ {k})))
    (hoc : outlivesConsistent dead outlives) :
    outlivesConsistent (dead ∪ {k}) outlives := by
  rintro ⟨o1, o2⟩ hoin hin
  rcases LawfulSet.mem_union.mp hin with h | h
  · exact fun hdisj => hoc (o1, o2) hoin h
      (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left hdisj)
  · exact ho o1 ((LawfulSet.mem_singleton.mp h) ▸ hoin)

-- `hka` and `hkd` are part of the Rocq statement (its `set_solver` uses them) but the
-- Lean proof does not need them.
set_option linter.unusedVariables false in
/-- `lifetime_internals.expire_lt.set_lemma7`. -/
theorem set_lemma7 (other alive dead : LtAtomSet) (k : LtAtom) (hka : k ∉ alive)
    (hkd : k ∈ dead) (hsub : ¬(other ⊆ alive))
    (hsub2 : other ⊆ (alive ∪ {k}) ∪ (dead \ {k})) :
    ¬(other ## ((dead \ {k}) ∪ {k})) := by
  intro hdisj
  obtain ⟨x, hx1, hx2⟩ := not_subset_eq_get other alive hsub
  rcases LawfulSet.mem_union.mp (hsub2 x hx1) with h | h
  · rcases LawfulSet.mem_union.mp h with h' | h'
    · exact hx2 h'
    · exact hdisj x ⟨hx1, LawfulSet.mem_union.mpr (Or.inr h')⟩
  · exact hdisj x ⟨hx1, LawfulSet.mem_union.mpr (Or.inl h)⟩

/-! ## `bindAlter` (stdpp's `map_imap`) plumbing -/

/-- stdpp's `map_imap_empty`. -/
theorem bindAlter_empty {K : Type _} {M : Type _ → Type _}
    [Iris.Std.LawfulFiniteMap M K] {A B : Type _} (f : K → A → Option B) :
    Iris.Std.bindAlter f (∅ : M A) = (∅ : M B) :=
  (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := M)).mp fun k => by
    simp only [Iris.Std.LawfulPartialMap.get?_bindAlter,
      Iris.Std.LawfulPartialMap.get?_empty, Option.bind]

/-- stdpp's `map_imap_insert`, the `Some` case. -/
theorem bindAlter_insert_some {K : Type _} {M : Type _ → Type _}
    [Iris.Std.LawfulFiniteMap M K] {A B : Type _} (f : K → A → Option B)
    (m : M A) (i : K) (x : A) (b : B) (hf : f i x = some b) :
    Iris.Std.bindAlter f (Iris.Std.insert m i x)
      = Iris.Std.insert (Iris.Std.bindAlter f m) i b :=
  (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := M)).mp fun k => by
    by_cases hk : i = k
    · subst hk
      simp only [Iris.Std.LawfulPartialMap.get?_bindAlter,
        Iris.Std.get?_insert_eq (M := M) (k := i) rfl, Option.bind, hf]
    · simp only [Iris.Std.LawfulPartialMap.get?_bindAlter,
        Iris.Std.get?_insert_ne (M := M) hk]

/-- stdpp's `map_imap_insert`, the `None` case (combined with `delete_notin`). -/
theorem bindAlter_insert_none {K : Type _} {M : Type _ → Type _}
    [Iris.Std.LawfulFiniteMap M K] {A B : Type _} (f : K → A → Option B)
    (m : M A) (i : K) (x : A) (hnone : Iris.Std.get? m i = none) (hf : f i x = none) :
    Iris.Std.bindAlter f (Iris.Std.insert m i x) = (Iris.Std.bindAlter f m : M B) :=
  (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := M)).mp fun k => by
    by_cases hk : i = k
    · subst hk
      simp only [Iris.Std.LawfulPartialMap.get?_bindAlter,
        Iris.Std.get?_insert_eq (M := M) (k := i) rfl, Option.bind, hf, hnone]
    · simp only [Iris.Std.LawfulPartialMap.get?_bindAlter,
        Iris.Std.get?_insert_ne (M := M) hk]

omit [LlftLogicGS GF] [InvGS_gen hlc GF] [Iris.BoxG GF] in
/-- Frame an affine resource past a `▷^[n]`.  This is what Rocq's
`iModIntro; iNext; iMod "X"; iModIntro` does to the `Delayed` tokens in
`outer_kill_lt_step2`, where `n` is the symbolic `Bool.toNat b`. -/
private theorem laterN_frame_trans {n : Nat} {A B R : IProp GF}
    (h : iprop(A ∗ R) ⊢ B) : iprop((▷^[n] A) ∗ R) ⊢ ▷^[n] B :=
  (sep_mono_right (laterN_intro n)).trans ((laterN_sep n).2.trans (laterN_mono n h))

omit [LlftLogicGS GF] [InvGS_gen hlc GF] [Iris.BoxG GF] in
/-- `lifetime_internals.expire_lt.big_sepM_imap`. -/
theorem bigSepM_imap {K : Type _} {M : Type _ → Type _} [Iris.Std.LawfulFiniteMap M K]
    [DecidableEq K] {A B : Type _} (f : K → A → Option B) (Φ : K → B → IProp GF)
    (m : M A) :
    ([∗map] k ↦ y ∈ Iris.Std.bindAlter f m, Φ k y) ⊣⊢
      ([∗map] k ↦ y ∈ m, ((f k y).elim (iprop(emp) : IProp GF) (Φ k))) := by
  induction m using Iris.Std.LawfulFiniteMap.induction_on with
  | hemp =>
    rw [bindAlter_empty f]
    exact bigSepM_empty.trans bigSepM_empty.symm
  | hins i x m hnone ih =>
    have hbnone : Iris.Std.get? (Iris.Std.bindAlter f m) i = (none : Option B) := by
      rw [Iris.Std.LawfulPartialMap.get?_bindAlter, hnone]; rfl
    cases hfi : f i x with
    | some b =>
      rw [bindAlter_insert_some f m i x b hfi,
        (bigSepM_insert (M := M) (Φ := Φ) hbnone).to_eq,
        (bigSepM_insert (M := M)
          (Φ := fun k y => ((f k y).elim (iprop(emp) : IProp GF) (Φ k))) hnone).to_eq,
        hfi]
      exact sep_congr .rfl ih
    | none =>
      rw [bindAlter_insert_none f m i x hnone hfi,
        (bigSepM_insert (M := M)
          (Φ := fun k y => ((f k y).elim (iprop(emp) : IProp GF) (Φ k))) hnone).to_eq,
        hfi]
      exact ih.trans emp_sep.symm

/-! ## Emptying and filling the whole box at once -/

omit [LlftLogicGS GF] [InvGS_gen hlc GF] [Iris.BoxG GF] in
/-- `Iris.Std.LawfulPartialMap.get?_union`, restated so that the `∪` is pinned to
`Iris.Std.PartialMap.instUnion`.  At a *concrete* map type such as `GmapOf`, `∪`
otherwise elaborates to `Std.ExtTreeMap.instUnionOfTransCmp`, which is a different
(non-defeq) function, and then neither `rw` nor `simp` matches the goals coming out of
`Guarding.Lib.slice_empty_many` / `slice_fill_many`. -/
private theorem get?_unionP {K V : Type _} {M : Type _ → Type _}
    [Iris.Std.LawfulPartialMap M K] {m₁ m₂ : M V} {key : K} :
    Iris.Std.get? (m₁ ∪ m₂) key
      = (Iris.Std.get? m₁ key).orElse (fun _ => Iris.Std.get? m₂ key) :=
  Iris.Std.LawfulPartialMap.get?_union

/-- The anonymous Rocq λ `box_take_all_invalidate` feeds to `slice_empty_many`: the
proposition stored at `sn`, if `sn` is invalidated by killing `k`. -/
private def invalidatedProps (alive dead : LtAtomSet) (k : LtAtom)
    (mprops : GmapOf (IProp GF)) (sn : SliceName) (bs : BorState) : Option (IProp GF) :=
  match invalidated alive dead k bs with
  | true => some (match mpGet mprops sn with
      | some P => P
      | none => (iprop(True) : IProp GF))
  | false => none

/-- The anonymous Rocq λ `box_put_all_revalidate` feeds to `slice_fill_many`. -/
private def revalidatedProps (alive dead : LtAtomSet) (k : LtAtom)
    (mprops : GmapOf (IProp GF)) (sn : SliceName) (bs : BorState) : Option (IProp GF) :=
  match revalidated alive dead k bs with
  | true => some (match mpGet mprops sn with
      | some P => P
      | none => (iprop(True) : IProp GF))
  | false => none

omit [LlftLogicGS GF] in
/-- `lifetime_internals.expire_lt.box_take_all_invalidate`. -/
theorem box_take_all_invalidate (alive dead : LtAtomSet) (k : LtAtom)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (Ptotal : IProp GF)
    (hunb : ∀ (sn : SliceName) (bl al de : LtAtomSet),
      bsGet mbs sn = some (Unborrow bl al de) → k ∉ al)
    (hdom : Iris.Std.PartialMap.dom (M := GmapOf) mbs
      = Iris.Std.PartialMap.dom (M := GmapOf) mprops) :
    box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal
        ∗ ([∗map] sn ↦ Q ∈ mprops, slice Nbox sn Q)
      ={(↑Nbox : CoPset)}=∗
        (box (M := GmapOf) Nbox (boxmap (alive \ {k}) dead mbs) Ptotal
          ∗ (▷ fullBorrowsInvalidatedVia alive dead k mbs mprops)) := by
  -- Characterisation of the family of slices that gets emptied.
  have hQsome : ∀ (sn : SliceName) (Q : IProp GF),
      Iris.Std.get? (M := GmapOf)
          (Iris.Std.bindAlter (M := GmapOf) (invalidatedProps alive dead k mprops) mbs) sn
        = some Q →
      ∃ bs, bsGet mbs sn = some bs ∧ invalidated alive dead k bs = true
        ∧ Q = (match mpGet mprops sn with
            | some P => P
            | none => (iprop(True) : IProp GF)) := by
    intro sn Q hm
    rw [Iris.Std.LawfulPartialMap.get?_bindAlter] at hm
    cases hmbs : Iris.Std.get? (M := GmapOf) mbs sn with
    | none => rw [hmbs] at hm; simp only [Option.bind] at hm; cases hm
    | some bs =>
      rw [hmbs] at hm
      simp only [Option.bind] at hm
      cases hinv : invalidated alive dead k bs with
      | false => rw [invalidatedProps, hinv] at hm; cases hm
      | true =>
        rw [invalidatedProps, hinv] at hm
        exact ⟨bs, hmbs, hinv, (Option.some.inj hm).symm⟩
  -- Side condition 1 of `slice_empty_many`: every emptied slice is currently full.
  have hf : ∀ (sn : SliceName) (Q : IProp GF),
      Iris.Std.get? (M := GmapOf)
          (Iris.Std.bindAlter (M := GmapOf) (invalidatedProps alive dead k mprops) mbs) sn
        = some Q →
      Iris.Std.get? (M := GmapOf) (boxmap alive dead mbs) sn = some true := by
    intro sn Q hm
    obtain ⟨bs, hmbs, hinv, -⟩ := hQsome sn Q hm
    simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
    rw [show Iris.Std.get? (M := GmapOf) mbs sn = some bs from hmbs, Option.map_some]
    cases bs with
    | Borrow al de =>
      simp only [invalidated] at hinv
      obtain ⟨h1, h2, -⟩ := of_decide_eq_true hinv
      exact congrArg some (decide_eq_true ⟨h1, h2⟩)
    | Unborrow bl al de =>
      simp only [invalidated] at hinv
      obtain ⟨-, -, h3⟩ := of_decide_eq_true hinv
      exact absurd h3 (hunb sn bl al de hmbs)
  -- The box's boolean map after emptying.
  have hboxeq : @Union.union (GmapOf Bool) Iris.Std.PartialMap.instUnion
        (Iris.Std.PartialMap.map (M := GmapOf) (fun _ : IProp GF => false)
          (Iris.Std.bindAlter (M := GmapOf) (invalidatedProps alive dead k mprops) mbs))
        (boxmap alive dead mbs)
      = boxmap (alive \ {k}) dead mbs := by
    refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf)).mp fun sn => ?_
    simp only [get?_unionP, Iris.Std.LawfulPartialMap.get?_map, boxmap,
      Iris.Std.LawfulPartialMap.get?_bindAlter]
    generalize Iris.Std.get? (M := GmapOf) mbs sn = o
    cases o with
    | none => rfl
    | some bs =>
      cases bs with
      | Unborrow bl al de =>
        cases hinv : invalidated alive dead k (Unborrow bl al de) with
        | false => simp only [Option.bind, invalidatedProps, hinv]; rfl
        | true => simp only [Option.bind, invalidatedProps, hinv]; rfl
      | Borrow al de =>
        cases hinv : invalidated alive dead k (Borrow al de) with
        | false =>
          simp only [Option.bind, invalidatedProps, hinv]
          refine congrArg some (bool_decide_equiv _ _ ?_)
          simp only [invalidated] at hinv
          have hnot := of_decide_eq_false hinv
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun x hx => LawfulSet.mem_diff.mpr ⟨h1 x hx, fun hmm => ?_⟩, h2⟩
            exact hnot ⟨h1, h2, (LawfulSet.mem_singleton.mp hmm) ▸ hx⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun x hx => (LawfulSet.mem_diff.mp (h1 x hx)).1, h2⟩
        | true =>
          simp only [Option.bind, invalidatedProps, hinv]
          simp only [invalidated] at hinv
          obtain ⟨-, -, h3⟩ := of_decide_eq_true hinv
          refine (congrArg some (decide_eq_false fun hc => ?_)).symm
          exact (LawfulSet.mem_diff.mp (hc.1 k h3)).2 (LawfulSet.mem_singleton.mpr rfl)
  -- Turning the emptied family into `full_borrows_invalidated_via`.
  have hsum : iprop(▷ [∗map] _sn ↦ Q ∈ Iris.Std.bindAlter (M := GmapOf)
        (invalidatedProps alive dead k mprops) mbs, Q) ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops := by
    simp only [fullBorrowsInvalidatedVia, borrowSum]
    refine later_mono ((bigSepM_imap (M := GmapOf)
      (invalidatedProps alive dead k mprops) (fun _ Q => Q) mbs).1.trans
      (bigSepM_mono ?_))
    intro sn bs _
    cases hinv : invalidated alive dead k bs with
    | false => simp only [invalidatedProps, hinv]; exact true_intro
    | true =>
      simp only [invalidatedProps, hinv]
      cases mpGet mprops sn with
      | none => exact .rfl
      | some P => exact .rfl
  -- The `slice` witnesses for the emptied family.
  have hslices : iprop([∗map] sn ↦ Q ∈ mprops, slice Nbox sn Q) ⊢
      ∀ sn : SliceName, ∀ Q : IProp GF,
        ⌜Iris.Std.get? (M := GmapOf)
            (Iris.Std.bindAlter (M := GmapOf) (invalidatedProps alive dead k mprops) mbs) sn
          = some Q⌝ -∗ slice Nbox sn Q := by
    iintro sl %sn %Q %hm
    obtain ⟨bs, hmbs, -, hQeq⟩ := hQsome sn Q hm
    cases hmp : mpGet mprops sn with
    | none =>
      exfalso
      have h1 : Iris.Std.PartialMap.dom (M := GmapOf) mbs sn := by
        simp only [Iris.Std.PartialMap.dom]
        rw [show Iris.Std.get? (M := GmapOf) mbs sn = some bs from hmbs]
        rfl
      rw [hdom] at h1
      simp only [Iris.Std.PartialMap.dom] at h1
      rw [show Iris.Std.get? (M := GmapOf) mprops sn = none from hmp] at h1
      exact Bool.noConfusion h1
    | some Q0 =>
      simp only [hmp] at hQeq
      subst hQeq
      iapply (bigSepM_lookup (M := GmapOf)
        (Φ := fun s q => Guarding.Lib.slice Nbox s q) hmp)
      iexact sl
  have hsem : iprop((∀ sn : SliceName, ∀ Q : IProp GF,
          ⌜Iris.Std.get? (M := GmapOf)
              (Iris.Std.bindAlter (M := GmapOf) (invalidatedProps alive dead k mprops) mbs)
                sn = some Q⌝ -∗ slice Nbox sn Q)
        ∗ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
      |={(↑Nbox : CoPset)}=>
        ((▷ [∗map] _sn ↦ Q ∈ Iris.Std.bindAlter (M := GmapOf)
              (invalidatedProps alive dead k mprops) mbs, Q)
          ∗ box (M := GmapOf) Nbox
              (@Union.union (GmapOf Bool) Iris.Std.PartialMap.instUnion
                (Iris.Std.PartialMap.map (M := GmapOf) (fun _ : IProp GF => false)
                  (Iris.Std.bindAlter (M := GmapOf)
                    (invalidatedProps alive dead k mprops) mbs))
                (boxmap alive dead mbs)) Ptotal) :=
    Guarding.Lib.slice_empty_many (M := GmapOf) (E := (↑Nbox : CoPset)) (q := false)
      (f := boxmap alive dead mbs) (P := Ptotal) (N := Nbox) _ (fun _ h => h) hf
  refine entails_wand ?_
  iintro ⟨bx, slices⟩
  ihave sl2 := hslices $$ slices
  imod hsem $$ [$sl2 $bx] with ⟨H, bx2⟩
  imodintro
  isplitl [bx2]
  · rw [hboxeq]
    iexact bx2
  · iapply hsum
    iexact H

omit [LlftLogicGS GF] in
/-- `lifetime_internals.expire_lt.box_put_all_revalidate`. -/
theorem box_put_all_revalidate (alive dead : LtAtomSet) (k : LtAtom)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (Ptotal : IProp GF)
    (hdom : Iris.Std.PartialMap.dom (M := GmapOf) mbs
      = Iris.Std.PartialMap.dom (M := GmapOf) mprops) :
    box (M := GmapOf) Nbox (boxmap (alive \ {k}) dead mbs) Ptotal
        ∗ (▷ fullBorrowsRevalidatedVia alive dead k mbs mprops)
        ∗ ([∗map] sn ↦ Q ∈ mprops, slice Nbox sn Q)
      ={(↑Nbox : CoPset)}=∗
        box (M := GmapOf) Nbox (boxmap (alive \ {k}) (dead ∪ {k}) mbs) Ptotal := by
  have hQsome : ∀ (sn : SliceName) (Q : IProp GF),
      Iris.Std.get? (M := GmapOf)
          (Iris.Std.bindAlter (M := GmapOf) (revalidatedProps alive dead k mprops) mbs) sn
        = some Q →
      ∃ bs, bsGet mbs sn = some bs ∧ revalidated alive dead k bs = true
        ∧ Q = (match mpGet mprops sn with
            | some P => P
            | none => (iprop(True) : IProp GF)) := by
    intro sn Q hm
    rw [Iris.Std.LawfulPartialMap.get?_bindAlter] at hm
    cases hmbs : Iris.Std.get? (M := GmapOf) mbs sn with
    | none => rw [hmbs] at hm; simp only [Option.bind] at hm; cases hm
    | some bs =>
      rw [hmbs] at hm
      simp only [Option.bind] at hm
      cases hrev : revalidated alive dead k bs with
      | false => rw [revalidatedProps, hrev] at hm; cases hm
      | true =>
        rw [revalidatedProps, hrev] at hm
        exact ⟨bs, hmbs, hrev, (Option.some.inj hm).symm⟩
  -- Side condition 1 of `slice_fill_many`: every filled slice is currently empty.
  have hf : ∀ (sn : SliceName) (Q : IProp GF),
      Iris.Std.get? (M := GmapOf)
          (Iris.Std.bindAlter (M := GmapOf) (revalidatedProps alive dead k mprops) mbs) sn
        = some Q →
      Iris.Std.get? (M := GmapOf) (boxmap (alive \ {k}) dead mbs) sn = some false := by
    intro sn Q hm
    obtain ⟨bs, hmbs, hrev, -⟩ := hQsome sn Q hm
    simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
    rw [show Iris.Std.get? (M := GmapOf) mbs sn = some bs from hmbs, Option.map_some]
    cases bs with
    | Borrow al de =>
      simp only [revalidated] at hrev
      obtain ⟨-, h2, -⟩ := of_decide_eq_true hrev
      exact congrArg some (decide_eq_false fun hc => hc.2 h2)
    | Unborrow bl al de => rfl
  -- The box's boolean map after filling.
  have hboxeq : @Union.union (GmapOf Bool) Iris.Std.PartialMap.instUnion
        (Iris.Std.PartialMap.map (M := GmapOf) (fun _ : IProp GF => true)
          (Iris.Std.bindAlter (M := GmapOf) (revalidatedProps alive dead k mprops) mbs))
        (boxmap (alive \ {k}) dead mbs)
      = boxmap (alive \ {k}) (dead ∪ {k}) mbs := by
    refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf)).mp fun sn => ?_
    simp only [get?_unionP, Iris.Std.LawfulPartialMap.get?_map, boxmap,
      Iris.Std.LawfulPartialMap.get?_bindAlter]
    generalize Iris.Std.get? (M := GmapOf) mbs sn = o
    cases o with
    | none => rfl
    | some bs =>
      cases bs with
      | Unborrow bl al de =>
        simp only [Option.bind, revalidatedProps, revalidated]
        rfl
      | Borrow al de =>
        cases hrev : revalidated alive dead k (Borrow al de) with
        | false =>
          simp only [Option.bind, revalidatedProps, hrev]
          refine congrArg some (bool_decide_equiv _ _ ?_)
          simp only [revalidated] at hrev
          have hnot := of_decide_eq_false hrev
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun hd => h2 (LawfulSet.disjoint_subset_right
              LawfulSet.union_subset_left hd)⟩
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun hd => h2 fun x ⟨hx1, hx2⟩ => ?_⟩
            rcases LawfulSet.mem_union.mp hx2 with h | h
            · exact hd x ⟨hx1, h⟩
            · exact hnot ⟨h1, hd, (LawfulSet.mem_singleton.mp h) ▸ hx1⟩
        | true =>
          simp only [Option.bind, revalidatedProps, hrev]
          simp only [revalidated] at hrev
          obtain ⟨h1, -, h3⟩ := of_decide_eq_true hrev
          refine (congrArg some (decide_eq_true ⟨h1, fun hd => ?_⟩)).symm
          exact hd k ⟨h3, LawfulSet.mem_union.mpr
            (Or.inr (LawfulSet.mem_singleton.mpr rfl))⟩
  -- Turning `full_borrows_revalidated_via` into the family to be filled.
  have hsum : iprop(▷ fullBorrowsRevalidatedVia alive dead k mbs mprops) ⊢
      ▷ [∗map] _sn ↦ Q ∈ Iris.Std.bindAlter (M := GmapOf)
          (revalidatedProps alive dead k mprops) mbs, Q := by
    simp only [fullBorrowsRevalidatedVia, borrowSum]
    refine later_mono ((bigSepM_mono ?_).trans
      (bigSepM_imap (M := GmapOf) (revalidatedProps alive dead k mprops)
        (fun _ Q => Q) mbs).2)
    intro sn bs _
    cases hrev : revalidated alive dead k bs with
    | false => simp only [revalidatedProps, hrev]; exact Affine.affine
    | true =>
      simp only [revalidatedProps, hrev]
      cases mpGet mprops sn with
      | none => exact .rfl
      | some P => exact .rfl
  -- The `slice` witnesses for the filled family.
  have hslices : iprop([∗map] sn ↦ Q ∈ mprops, slice Nbox sn Q) ⊢
      ∀ sn : SliceName, ∀ Q : IProp GF,
        ⌜Iris.Std.get? (M := GmapOf)
            (Iris.Std.bindAlter (M := GmapOf) (revalidatedProps alive dead k mprops) mbs)
              sn = some Q⌝ -∗ slice Nbox sn Q := by
    iintro sl %sn %Q %hm
    obtain ⟨bs, hmbs, -, hQeq⟩ := hQsome sn Q hm
    cases hmp : mpGet mprops sn with
    | none =>
      exfalso
      have h1 : Iris.Std.PartialMap.dom (M := GmapOf) mbs sn := by
        simp only [Iris.Std.PartialMap.dom]
        rw [show Iris.Std.get? (M := GmapOf) mbs sn = some bs from hmbs]
        rfl
      rw [hdom] at h1
      simp only [Iris.Std.PartialMap.dom] at h1
      rw [show Iris.Std.get? (M := GmapOf) mprops sn = none from hmp] at h1
      exact Bool.noConfusion h1
    | some Q0 =>
      simp only [hmp] at hQeq
      subst hQeq
      iapply (bigSepM_lookup (M := GmapOf)
        (Φ := fun s q => Guarding.Lib.slice Nbox s q) hmp)
      iexact sl
  have hsfm : iprop((∀ sn : SliceName, ∀ Q : IProp GF,
          ⌜Iris.Std.get? (M := GmapOf)
              (Iris.Std.bindAlter (M := GmapOf) (revalidatedProps alive dead k mprops) mbs)
                sn = some Q⌝ -∗ slice Nbox sn Q)
        ∗ (▷ [∗map] _sn ↦ Q ∈ Iris.Std.bindAlter (M := GmapOf)
              (revalidatedProps alive dead k mprops) mbs, Q)
        ∗ box (M := GmapOf) Nbox (boxmap (alive \ {k}) dead mbs) Ptotal) ⊢
      |={(↑Nbox : CoPset)}=> box (M := GmapOf) Nbox
        (@Union.union (GmapOf Bool) Iris.Std.PartialMap.instUnion
          (Iris.Std.PartialMap.map (M := GmapOf) (fun _ : IProp GF => true)
            (Iris.Std.bindAlter (M := GmapOf) (revalidatedProps alive dead k mprops) mbs))
          (boxmap (alive \ {k}) dead mbs)) Ptotal :=
    Guarding.Lib.slice_fill_many (M := GmapOf) (E := (↑Nbox : CoPset)) (q := false)
      (f := boxmap (alive \ {k}) dead mbs) (P := Ptotal) (N := Nbox) _ (fun _ h => h) hf
  refine entails_wand ?_
  iintro ⟨bx, reval, slices⟩
  ihave sl2 := hslices $$ slices
  ihave H := hsum $$ reval
  imod hsfm $$ [$sl2 $H $bx] with bx2
  imodintro
  rw [hboxeq]
  iexact bx2

/-! ## Killing a lifetime atom, inner invariant -/

/-- `lifetime_internals.expire_lt.inner_instant_kill_lt`. -/
theorem inner_instant_kill_lt (alive dead blocked : LtAtomSet) (k : LtAtom)
    (hk : k ∉ alive ∪ dead) :
    Dead γ k ∗ (▷ innerInv γ γo alive dead blocked)
      ={(∅ : CoPset)}=∗ (▷ innerInv γ γo alive (dead ∪ {k}) blocked) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) :=
    fun _ => by unfold Outlives; infer_instance
  have hka : k ∉ alive := fun h => hk (LawfulSet.mem_union.mpr (Or.inl h))
  have hkd : k ∉ dead := fun h => hk (LawfulSet.mem_union.mpr (Or.inr h))
  have hopen : ▷ innerInv γ γo alive dead blocked ⊢
      ∃ m : GmapBorState, ∃ mp : GmapOf (IProp GF), ∃ Pt : IProp GF, ∃ ol : OutlivesSet,
        (▷ AuthBorState γ m) ∗ (▷ ModuloDead γ dead)
          ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
          ∗ (▷ futureVs γ alive dead ol m mp)
          ∗ (▷ ⌜Iris.Std.PartialMap.dom (M := GmapOf) m
                = Iris.Std.PartialMap.dom (M := GmapOf) mp
              ∧ mapWf alive dead blocked ol m ∧ outlivesConsistent dead ol⌝)
          ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
          ∗ (▷ Outlives γo ol) := by
    simp only [innerInv]
    exact later_exists.2.trans (exists_mono fun _ => later_exists.2.trans
      (exists_mono fun _ => later_exists.2.trans (exists_mono fun _ =>
        later_exists.2.trans (exists_mono fun _ =>
          later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
            (later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
              (later_sep.1.trans (sep_mono_right later_sep.1)))))))))))))
  have hclose : ∀ (m : GmapBorState) (mp : GmapOf (IProp GF)) (Pt : IProp GF)
      (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf alive (dead ∪ {k}) blocked ol m → outlivesConsistent (dead ∪ {k}) ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ (dead ∪ {k})
        ∗ (▷ box (M := GmapOf) Nbox (boxmap alive (dead ∪ {k}) m) Pt)
        ∗ (▷ futureVs γ alive (dead ∪ {k}) ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ Outlives γo ol) ⊢ ▷ innerInv γ γo alive (dead ∪ {k}) blocked) := by
    intro m mp Pt ol hd hw ho
    simp only [innerInv]
    iintro ⟨a, mo, b, v, sl, o⟩
    inext
    iexists m, mp, Pt, ol
    isplitl [a]
    · iexact a
    · isplitl [mo]
      · iexact mo
      · isplitl [b]
        · iexact b
        · isplitl [v]
          · iexact v
          · isplitl []
            · ipureintro
              exact ⟨hd, hw, ho⟩
            · isplitl [sl]
              · iexact sl
              · iexact o
  refine entails_wand ?_
  iintro ⟨Dead, Inv⟩
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  imod outl with outl
  imod (modulo_dead_new γ k dead) $$ [$Dead $Mod] with Mod2
  have hbox : boxmap alive (dead ∪ {k}) mbs = boxmap alive dead mbs := by
    refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf)).mp fun sn => ?_
    simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
    cases hm : Iris.Std.get? (M := GmapOf) mbs sn with
    | none => rfl
    | some bs =>
      cases bs with
      | Unborrow bl al de => rfl
      | Borrow al de =>
        have hsub : (al ∪ de) ⊆ alive ∪ dead := (hwf.2.2.2.1 sn (Borrow al de) hm).1
        refine congrArg some (bool_decide_equiv _ _ (and_congr_right' (not_congr ?_)))
        constructor
        · exact fun hdisj x ⟨hx1, hx2⟩ =>
            hdisj x ⟨hx1, LawfulSet.mem_union.mpr (Or.inl hx2)⟩
        · refine fun hdisj x ⟨hx1, hx2⟩ => ?_
          rcases LawfulSet.mem_union.mp hx2 with h | h
          · exact hdisj x ⟨hx1, h⟩
          · exact hk (hsub k (LawfulSet.mem_union.mpr (Or.inr
              ((LawfulSet.mem_singleton.mp h) ▸ hx1))))
  ihave vs2 := (later_mono (llfb_fb_vs_for_new_lt' γ alive dead blocked outlives alive dead
    mbs mprops k hwf rfl hwf.1 hka hkd)) $$ vs
  imodintro
  iapply (hclose mbs mprops Ptotal outlives hdom
    (map_wf_new_lt_dead alive dead blocked outlives mbs k hk hwf)
    (outlives_consistent_instant_kill alive dead blocked outlives mbs k hk hwf hoc))
  rw [hbox]
  iframe

/-- `lifetime_internals.expire_lt.inner_kill_lt`. -/
theorem inner_kill_lt (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (k : LtAtom) (hk_alive : k ∈ alive) (hk_not_blocked : k ∉ blocked)
    (houtlives : ∀ other : LtAtomSet, (other, k) ∈ outlives →
      ¬(other ## (dead ∪ {k}))) :
    (▷ innerInv γ γo alive dead blocked) ∗ Outlives γo outlives ∗ Dead γ k
      ={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
        ▷ (|={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
          ((▷ innerInv γ γo (alive \ {k}) (dead ∪ {k}) blocked)
            ∗ Outlives γo outlives)) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) :=
    fun _ => by unfold Outlives; infer_instance
  have hsubNbox : (↑Nbox : CoPset)
      ⊆ (↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) :=
    fun x hx => Std.LawfulSet.mem_union.mpr
      (Or.inl (Std.LawfulSet.mem_union.mpr (Or.inl hx)))
  have hsubUsr : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)
      ⊆ (↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) := by
    intro x hx
    rcases Std.LawfulSet.mem_union.mp hx with h | h
    · exact Std.LawfulSet.mem_union.mpr
        (Or.inl (Std.LawfulSet.mem_union.mpr (Or.inr h)))
    · exact Std.LawfulSet.mem_union.mpr (Or.inr h)
  have hopen : ▷ innerInv γ γo alive dead blocked ⊢
      ∃ m : GmapBorState, ∃ mp : GmapOf (IProp GF), ∃ Pt : IProp GF, ∃ ol : OutlivesSet,
        (▷ AuthBorState γ m) ∗ (▷ ModuloDead γ dead)
          ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
          ∗ (▷ futureVs γ alive dead ol m mp)
          ∗ (▷ ⌜Iris.Std.PartialMap.dom (M := GmapOf) m
                = Iris.Std.PartialMap.dom (M := GmapOf) mp
              ∧ mapWf alive dead blocked ol m ∧ outlivesConsistent dead ol⌝)
          ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
          ∗ (▷ Outlives γo ol) := by
    simp only [innerInv]
    exact later_exists.2.trans (exists_mono fun _ => later_exists.2.trans
      (exists_mono fun _ => later_exists.2.trans (exists_mono fun _ =>
        later_exists.2.trans (exists_mono fun _ =>
          later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
            (later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
              (later_sep.1.trans (sep_mono_right later_sep.1)))))))))))))
  have hclose : ∀ (m : GmapBorState) (mp : GmapOf (IProp GF)) (Pt : IProp GF)
      (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf (alive \ {k}) (dead ∪ {k}) blocked ol m →
      outlivesConsistent (dead ∪ {k}) ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ (dead ∪ {k})
        ∗ (▷ box (M := GmapOf) Nbox (boxmap (alive \ {k}) (dead ∪ {k}) m) Pt)
        ∗ (▷ futureVs γ (alive \ {k}) (dead ∪ {k}) ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ Outlives γo ol)
        ⊢ ▷ innerInv γ γo (alive \ {k}) (dead ∪ {k}) blocked) := by
    intro m mp Pt ol hd hw ho
    simp only [innerInv]
    iintro ⟨a, mo, bb, v, sl, o⟩
    inext
    iexists m, mp, Pt, ol
    isplitl [a]
    · iexact a
    · isplitl [mo]
      · iexact mo
      · isplitl [bb]
        · iexact bb
        · isplitl [v]
          · iexact v
          · isplitl []
            · ipureintro
              exact ⟨hd, hw, ho⟩
            · isplitl [sl]
              · iexact sl
              · iexact o
  refine entails_wand ?_
  iintro ⟨Inv, Outl, Dead⟩
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %ol, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  imod outl with outl
  icases (BI.persistent_entails_right (outlives_agree γo outlives ol))
    $$ [$Outl $outl] with ⟨%hoeq, Outl1, outl1⟩
  subst hoeq
  have hoc2 : outlivesConsistent (dead ∪ {k}) outlives :=
    outlives_consistent_preserved_on_kill outlives dead k houtlives hoc
  have hunb : ∀ (sn : SliceName) (bl al de : LtAtomSet),
      bsGet mbs sn = some (Unborrow bl al de) → k ∉ al := by
    intro sn bl al de hsn hkal
    have hf := hwf.2.2.2.1 sn (Unborrow bl al de) hsn
    refine houtlives bl (hf.2.2.1 k hkal) fun x ⟨hx1, hx2⟩ => ?_
    rcases LawfulSet.mem_union.mp hx2 with h | h
    · exact hwf.1 x ⟨hwf.2.1 x (hf.1 x hx1), h⟩
    · exact hk_not_blocked ((LawfulSet.mem_singleton.mp h) ▸ (hf.1 x hx1))
  have hvsstep : iprop(futureVs γ alive dead outlives mbs mprops
        ∗ ModuloDeadPers γ k) ⊢
      ((▷ fullBorrowsInvalidatedVia alive dead k mbs mprops)
        ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
          ((▷ fullBorrowsRevalidatedVia alive dead k mbs mprops)
            ∗ futureVs γ (alive \ {k}) (dead ∪ {k}) outlives mbs mprops)) := by
    iintro ⟨v, MD⟩
    icases MD with #MD
    ihave H := (future_vs_def γ alive dead outlives mbs mprops).mp $$ v
    ihave H2 := H $$ %k %⟨hk_alive, hoc2⟩ MD
    icases H2 with ⟨-, H3⟩
    iexact H3
  have htake : iprop(box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal
        ∗ ([∗map] sn ↦ Q ∈ mprops, slice Nbox sn Q)) ⊢
      |={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
        (box (M := GmapOf) Nbox (boxmap (alive \ {k}) dead mbs) Ptotal
          ∗ (▷ fullBorrowsInvalidatedVia alive dead k mbs mprops)) :=
    (wand_entails (box_take_all_invalidate alive dead k mbs mprops Ptotal hunb hdom)).trans
      (fupd_mask_mono hsubNbox)
  have hrevmm : iprop(|={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
        ((▷ fullBorrowsRevalidatedVia alive dead k mbs mprops)
          ∗ futureVs γ (alive \ {k}) (dead ∪ {k}) outlives mbs mprops)) ⊢
      |={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
        ((▷ fullBorrowsRevalidatedVia alive dead k mbs mprops)
          ∗ futureVs γ (alive \ {k}) (dead ∪ {k}) outlives mbs mprops) :=
    fupd_mask_mono hsubUsr
  have hput : iprop(box (M := GmapOf) Nbox (boxmap (alive \ {k}) dead mbs) Ptotal
        ∗ (▷ fullBorrowsRevalidatedVia alive dead k mbs mprops)
        ∗ ([∗map] sn ↦ Q ∈ mprops, slice Nbox sn Q)) ⊢
      |={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
        box (M := GmapOf) Nbox (boxmap (alive \ {k}) (dead ∪ {k}) mbs) Ptotal :=
    (wand_entails (box_put_all_revalidate alive dead k mbs mprops Ptotal hdom)).trans
      (fupd_mask_mono hsubNbox)
  imod (modulo_dead_new γ k dead) $$ [$Dead $Mod] with Mod2
  icases (get_all_modulo_dead_pers γ (dead ∪ {k})) $$ Mod2 with ⟨Mod3, Deads⟩
  ihave MDk := Deads $$ %k
    %(LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr rfl)))
  icases MDk with #MDk
  imodintro
  inext
  icases slices with #slices
  imod htake $$ [$bx $slices] with ⟨bx2, inval⟩
  ihave vs1 := hvsstep $$ [$vs $MDk]
  ihave vs2 := vs1 $$ inval
  imod hrevmm $$ vs2 with ⟨reval, vs3⟩
  imod hput $$ [$bx2 $reval $slices] with bx3
  imodintro
  isplitl [auth Mod3 bx3 vs3 outl1]
  · iapply (hclose mbs mprops Ptotal outlives hdom
      (map_wf_preserved_on_kill alive dead blocked outlives k mbs hk_not_blocked hwf)
      hoc2)
    isplitl [auth]
    · iexact auth
    · isplitl [Mod3]
      · iexact Mod3
      · isplitl [bx3]
        · iexact bx3
        · isplitl [vs3]
          · iexact vs3
          · isplitl []
            · iexact slices
            · iexact outl1
  · iexact Outl1

/-- `lifetime_internals.expire_lt.boxmap_unswell_eq`. -/
theorem boxmap_unswell_eq (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (k : LtAtom) (hnot : ¬ swell k)
    (hwf : mapWf alive dead blocked outlives mbs) :
    boxmap alive dead mbs = boxmap (alive \ {k}) (dead ∪ {k}) mbs := by
  refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf)).mp fun sn => ?_
  simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
  cases hm : Iris.Std.get? (M := GmapOf) mbs sn with
  | none => rfl
  | some bs =>
    cases bs with
    | Unborrow bl al de => rfl
    | Borrow al de =>
      have hs := swell_set_of_map_wf alive dead blocked outlives mbs sn al de hwf hm
      have hd := swell_set_of_map_wf_de alive dead blocked outlives mbs sn al de hwf hm
      have hkal : k ∉ al := fun h => hnot (hs k h)
      have hkde : k ∉ de := fun h => hnot (hd k h)
      refine congrArg some (bool_decide_equiv _ _ ?_)
      constructor
      · rintro ⟨ha, hde⟩
        refine ⟨fun x hx => LawfulSet.mem_diff.mpr ⟨ha x hx, fun hmm =>
          hkal ((LawfulSet.mem_singleton.mp hmm) ▸ hx)⟩, ?_⟩
        exact fun hdisj => hde fun x ⟨hx1, hx2⟩ =>
          hdisj x ⟨hx1, LawfulSet.mem_union.mpr (Or.inl hx2)⟩
      · rintro ⟨ha, hde⟩
        refine ⟨fun x hx => (LawfulSet.mem_diff.mp (ha x hx)).1, ?_⟩
        refine fun hdisj => hde fun x ⟨hx1, hx2⟩ => ?_
        rcases LawfulSet.mem_union.mp hx2 with h | h
        · exact hdisj x ⟨hx1, h⟩
        · exact hkde ((LawfulSet.mem_singleton.mp h) ▸ hx1)

/-- `lifetime_internals.expire_lt.inner_kill_lt_unswell`. -/
theorem inner_kill_lt_unswell (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (k : LtAtom) (hnotswell : ¬ swell k) (hk_alive : k ∈ alive)
    (hk_not_blocked : k ∉ blocked)
    (houtlives : ∀ other : LtAtomSet, (other, k) ∈ outlives →
      ¬(other ## (dead ∪ {k}))) :
    (▷ innerInv γ γo alive dead blocked) ∗ Outlives γo outlives ∗ Dead γ k
      ={(↑Nbox : CoPset)}=∗
        ((▷ innerInv γ γo (alive \ {k}) (dead ∪ {k}) blocked)
          ∗ Outlives γo outlives) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) :=
    fun _ => by unfold Outlives; infer_instance
  have hopen : ▷ innerInv γ γo alive dead blocked ⊢
      ∃ m : GmapBorState, ∃ mp : GmapOf (IProp GF), ∃ Pt : IProp GF, ∃ ol : OutlivesSet,
        (▷ AuthBorState γ m) ∗ (▷ ModuloDead γ dead)
          ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
          ∗ (▷ futureVs γ alive dead ol m mp)
          ∗ (▷ ⌜Iris.Std.PartialMap.dom (M := GmapOf) m
                = Iris.Std.PartialMap.dom (M := GmapOf) mp
              ∧ mapWf alive dead blocked ol m ∧ outlivesConsistent dead ol⌝)
          ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
          ∗ (▷ Outlives γo ol) := by
    simp only [innerInv]
    exact later_exists.2.trans (exists_mono fun _ => later_exists.2.trans
      (exists_mono fun _ => later_exists.2.trans (exists_mono fun _ =>
        later_exists.2.trans (exists_mono fun _ =>
          later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
            (later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
              (later_sep.1.trans (sep_mono_right later_sep.1)))))))))))))
  have hclose : ∀ (m : GmapBorState) (mp : GmapOf (IProp GF)) (Pt : IProp GF)
      (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf (alive \ {k}) (dead ∪ {k}) blocked ol m →
      outlivesConsistent (dead ∪ {k}) ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ (dead ∪ {k})
        ∗ (▷ box (M := GmapOf) Nbox (boxmap (alive \ {k}) (dead ∪ {k}) m) Pt)
        ∗ (▷ futureVs γ (alive \ {k}) (dead ∪ {k}) ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ Outlives γo ol)
        ⊢ ▷ innerInv γ γo (alive \ {k}) (dead ∪ {k}) blocked) := by
    intro m mp Pt ol hd hw ho
    simp only [innerInv]
    iintro ⟨a, mo, bb, v, sl, o⟩
    inext
    iexists m, mp, Pt, ol
    isplitl [a]
    · iexact a
    · isplitl [mo]
      · iexact mo
      · isplitl [bb]
        · iexact bb
        · isplitl [v]
          · iexact v
          · isplitl []
            · ipureintro
              exact ⟨hd, hw, ho⟩
            · isplitl [sl]
              · iexact sl
              · iexact o
  refine entails_wand ?_
  iintro ⟨Inv, Outl, Dead⟩
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %ol, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  imod outl with outl
  icases (BI.persistent_entails_right (outlives_agree γo outlives ol))
    $$ [$Outl $outl] with ⟨%hoeq, Outl1, outl1⟩
  subst hoeq
  have hoc2 : outlivesConsistent (dead ∪ {k}) outlives :=
    outlives_consistent_preserved_on_kill outlives dead k houtlives hoc
  imod (modulo_dead_new γ k dead) $$ [$Dead $Mod] with Mod2
  icases (get_all_modulo_dead_pers γ (dead ∪ {k})) $$ Mod2 with ⟨Mod3, Deads⟩
  ihave MDk := Deads $$ %k
    %(LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr rfl)))
  have hvsstep : iprop(futureVs γ alive dead outlives mbs mprops
        ∗ ModuloDeadPers γ k) ⊢
      futureVs γ (alive \ {k}) (dead ∪ {k}) outlives mbs mprops := by
    iintro ⟨v, MD⟩
    icases MD with #MD
    ihave H := (future_vs_def γ alive dead outlives mbs mprops).mp $$ v
    ihave H2 := H $$ %k %⟨hk_alive, hoc2⟩ MD
    icases H2 with ⟨H3, -⟩
    ihave H4 := H3 $$ %hnotswell
    iexact H4
  ihave vs2 := ((sep_mono_right (later_intro (P := ModuloDeadPers (GF := GF) γ k))).trans
    (later_sep.2.trans (later_mono hvsstep))) $$ [$vs $MDk]
  imodintro
  isplitl [auth Mod3 bx vs2 slices outl1]
  · iapply (hclose mbs mprops Ptotal outlives hdom
      (map_wf_preserved_on_kill alive dead blocked outlives k mbs hk_not_blocked hwf)
      hoc2)
    rw [← boxmap_unswell_eq alive dead blocked outlives mbs k hnotswell hwf]
    iframe
  · iexact Outl1

/-- `lifetime_internals.expire_lt.inner_kill_lt_maybe_swell`. -/
theorem inner_kill_lt_maybe_swell (alive dead blocked : LtAtomSet)
    (outlives : OutlivesSet) (k : LtAtom) (b : Bool) (hswell : swell k → b = true)
    (hk_alive : k ∈ alive) (hk_not_blocked : k ∉ blocked)
    (houtlives : ∀ other : LtAtomSet, (other, k) ∈ outlives →
      ¬(other ## (dead ∪ {k}))) :
    (▷ innerInv γ γo alive dead blocked) ∗ Outlives γo outlives ∗ Dead γ k
      ={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
        ▷?b (|={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
          ((▷ innerInv γ γo (alive \ {k}) (dead ∪ {k}) blocked)
            ∗ Outlives γo outlives)) := by
  cases b with
  | true =>
    exact inner_kill_lt γ γo alive dead blocked outlives k hk_alive hk_not_blocked
      houtlives
  | false =>
    have hnotswell : ¬ swell k := fun h => Bool.noConfusion (hswell h)
    have hsub : (↑Nbox : CoPset)
        ⊆ (↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) :=
      fun x hx => Std.LawfulSet.mem_union.mpr
        (Or.inl (Std.LawfulSet.mem_union.mpr (Or.inl hx)))
    exact entails_wand
      ((wand_entails (inner_kill_lt_unswell γ γo alive dead blocked outlives k hnotswell
          hk_alive hk_not_blocked houtlives)).trans
        ((fupd_mask_mono hsub).trans (fupd_mono fupd_intro)))

/-! ## Killing a lifetime atom, outer invariant -/

/-- `lifetime_internals.expire_lt.outer_instant_kill_lt`. -/
theorem outer_instant_kill_lt (alive dead blocked : LtAtomSet) (k : LtAtom)
    (hk : k ∉ alive ∪ dead) :
    Dead γ k ∗ (▷ outerInv γ γo γd alive dead blocked)
      ={(∅ : CoPset)}=∗ (▷ outerInv γ γo γd alive (dead ∪ {k}) blocked) := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  haveI : Inhabited (LtAtom × LtAtomSet) := ⟨(defaultDead, ∅)⟩
  have hka : k ∉ alive := fun h => hk (LawfulSet.mem_union.mpr (Or.inl h))
  have hkd : k ∉ dead := fun h => hk (LawfulSet.mem_union.mpr (Or.inr h))
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right later_exists.2).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right later_sep.1).trans ?_
  rcases opt_k with _ | ⟨k', alive'⟩
  · iintro ⟨Dead, D, Inv⟩
    imod D with D2
    imod (inner_instant_kill_lt γ γo alive dead blocked k hk) $$ [$Dead $Inv] with Inv2
    imodintro
    inext
    iexists (none : Option (LtAtom × LtAtomSet))
    isplitl [D2]
    · iexact D2
    · iexact Inv2
  · refine (sep_mono_right (sep_mono_right later_sep.1)).trans ?_
    iintro ⟨Dead, D, Inv, Hp⟩
    imod D with D2
    imod Hp with %hp
    obtain ⟨hk'alive, hk'dead, haliveeq⟩ := hp
    have hkne : k ≠ k' := fun h => hkd (h ▸ hk'dead)
    have hfresh : k ∉ (alive ∪ {k'}) ∪ (dead \ {k'}) := by
      intro hmem
      rcases LawfulSet.mem_union.mp hmem with h | h
      · rcases LawfulSet.mem_union.mp h with h' | h'
        · exact hka h'
        · exact hkne (LawfulSet.mem_singleton.mp h')
      · exact hkd (LawfulSet.mem_diff.mp h).1
    have hset : (dead ∪ ({k} : LtAtomSet)) \ {k'} = (dead \ {k'}) ∪ {k} := by
      refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp hx
        rcases LawfulSet.mem_union.mp h1 with h | h
        · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr ⟨h, h2⟩))
        · exact LawfulSet.mem_union.mpr (Or.inr h)
      · rcases LawfulSet.mem_union.mp hx with h | h
        · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp h
          exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inl h1), h2⟩
        · refine LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inr h), fun hm => ?_⟩
          exact hkne (((LawfulSet.mem_singleton.mp h) ▸ rfl : x = k).symm.trans
            (LawfulSet.mem_singleton.mp hm))
    imod (inner_instant_kill_lt γ γo (alive ∪ {k'}) (dead \ {k'}) blocked k hfresh)
      $$ [$Dead $Inv] with Inv2
    imodintro
    inext
    iexists (some (k', alive'))
    isplitl [D2]
    · iexact D2
    · dsimp only
      rw [hset]
      isplitl [Inv2]
      · iexact Inv2
      · ipureintro
        exact ⟨hk'alive, LawfulSet.mem_union.mpr (Or.inl hk'dead), haliveeq⟩

/-- `lifetime_internals.expire_lt.outer_kill_lt_step1`. -/
theorem outer_kill_lt_step1 (alive dead blocked : LtAtomSet) (k : LtAtom)
    (hkalive : k ∈ alive) (hkdead : k ∉ dead) :
    (▷ outerInv γ γo γd alive dead blocked) ∗ Delayed γd none
      ={(↑Nbox : CoPset)}=∗
        ((▷ outerInv γ γo γd (alive \ {k}) (dead ∪ {k}) blocked)
          ∗ Delayed γd (some (k, alive \ {k}))) := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  have halive : (alive \ ({k} : LtAtomSet)) ∪ {k} = alive := by
    refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
    · rcases LawfulSet.mem_union.mp hx with h | h
      · exact (LawfulSet.mem_diff.mp h).1
      · exact (LawfulSet.mem_singleton.mp h) ▸ hkalive
    · rcases Decidable.em (x = k) with hxk | hxk
      · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr hxk))
      · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr
          ⟨hx, fun hm => hxk (LawfulSet.mem_singleton.mp hm)⟩))
  have hdead : (dead ∪ ({k} : LtAtomSet)) \ {k} = dead := by
    refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp hx
      rcases LawfulSet.mem_union.mp h1 with h | h
      · exact h
      · exact absurd h h2
    · exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inl hx),
        fun hm => hkdead ((LawfulSet.mem_singleton.mp hm) ▸ hx)⟩
  refine entails_wand ?_
  simp only [outerInv]
  refine ((sep_mono_left later_exists.2).trans sep_exists_right.1).trans
    (exists_elim fun opt_k => ?_)
  refine (sep_mono_left later_sep.1).trans ?_
  iintro ⟨⟨D, Inv⟩, Delay⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delay]
    with ⟨%heq, D3, Delay2⟩
  subst heq
  imod (delayed_update γd none none (some (k, alive \ {k}))) $$ [$D3 $Delay2]
    with ⟨D4, Delay3⟩
  imodintro
  isplitl [D4 Inv]
  · inext
    iexists (some (k, alive \ ({k} : LtAtomSet)))
    isplitl [D4]
    · iexact D4
    · dsimp only
      rw [halive, hdead]
      isplitl [Inv]
      · iexact Inv
      · ipureintro
        exact ⟨fun h => (LawfulSet.mem_diff.mp h).2 (LawfulSet.mem_singleton.mpr rfl),
          LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr rfl)), rfl⟩
  · iexact Delay3

/-- `lifetime_internals.expire_lt.outer_kill_lt_step2`. -/
theorem outer_kill_lt_step2 (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (k : LtAtom) (alive' : LtAtomSet) (b : Bool) (hswell : swell k → b = true)
    (hblocked : k ∉ blocked)
    (houtlives : ∀ other : LtAtomSet, (other, k) ∈ outlives → ¬(other ⊆ alive')) :
    (▷ outerInv γ γo γd alive dead blocked)
        ∗ Outlives γo outlives
        ∗ Dead γ k
        ∗ Delayed γd (some (k, alive'))
      ={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
        ▷?b (|={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
          ((▷ outerInv γ γo γd alive dead blocked)
            ∗ Outlives γo outlives
            ∗ Delayed γd none)) := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  haveI : Inhabited (LtAtom × LtAtomSet) := ⟨(defaultDead, ∅)⟩
  have hsplit : iprop(▷ (innerInv γ γo (alive ∪ {k}) (dead \ {k}) blocked
        ∗ ⌜k ∉ alive ∧ k ∈ dead ∧ alive' = alive⌝)) ⊢
      (▷ innerInv γ γo (alive ∪ {k}) (dead \ {k}) blocked)
        ∗ (▷ ⌜k ∉ alive ∧ k ∈ dead ∧ alive' = alive⌝) := later_sep.1
  have hgetoc : iprop((▷ innerInv γ γo (alive ∪ {k}) (dead \ {k}) blocked)
        ∗ Outlives γo outlives) ⊢
      ▷ ⌜∀ o : LtAtomSet × LtAtom, o ∈ outlives →
          o.1 ⊆ (alive ∪ {k}) ∪ (dead \ {k}) ∧ o.2 ∈ (alive ∪ {k}) ∪ (dead \ {k})⌝ :=
    (sep_mono_right later_intro).trans (later_sep.2.trans
      (later_mono (inv_get_outlives_condition γ γo (alive ∪ {k}) (dead \ {k}) blocked
        outlives)))
  refine entails_wand ?_
  simp only [outerInv]
  refine ((sep_mono_left later_exists.2).trans sep_exists_right.1).trans
    (exists_elim fun opt_k => ?_)
  refine (sep_mono_left later_sep.1).trans ?_
  iintro ⟨⟨D, Inv⟩, Outl, Dead, Delay⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd (some (k, alive')) opt_k))
    $$ [$Delay $D2] with ⟨%heq, Delay2, D3⟩
  subst heq
  dsimp only
  icases hsplit $$ Inv with ⟨Inv1, Hp⟩
  imod Hp with %hp
  obtain ⟨hkalive, hkdead, haliveeq⟩ := hp
  have hol1 : ∀ other : LtAtomSet, (other, k) ∈ outlives → ¬(other ⊆ alive) :=
    haliveeq ▸ houtlives
  icases (BI.persistent_entails_right hgetoc) $$ [$Inv1 $Outl] with ⟨Hoc0, Inv2, Outl2⟩
  imod Hoc0 with %Hoc
  have hkin : k ∈ alive ∪ ({k} : LtAtomSet) :=
    LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr rfl))
  have hol2 : ∀ other : LtAtomSet, (other, k) ∈ outlives →
      ¬(other ## ((dead \ ({k} : LtAtomSet)) ∪ {k})) := fun other hin =>
    set_lemma7 other alive dead k hkalive hkdead (hol1 other hin) (Hoc (other, k) hin).1
  have halive2 : (alive ∪ ({k} : LtAtomSet)) \ {k} = alive := by
    refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp hx
      rcases LawfulSet.mem_union.mp h1 with h | h
      · exact h
      · exact absurd h h2
    · exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inl hx),
        fun hm => hkalive ((LawfulSet.mem_singleton.mp hm) ▸ hx)⟩
  have hdead2 : (dead \ ({k} : LtAtomSet)) ∪ {k} = dead := by
    refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
    · rcases LawfulSet.mem_union.mp hx with h | h
      · exact (LawfulSet.mem_diff.mp h).1
      · exact (LawfulSet.mem_singleton.mp h) ▸ hkdead
    · rcases Decidable.em (x = k) with hxk | hxk
      · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr hxk))
      · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr
          ⟨hx, fun hm => hxk (LawfulSet.mem_singleton.mp hm)⟩))
  imod (delayed_update γd (some (k, alive')) (some (k, alive')) none) $$ [$Delay2 $D3]
    with ⟨Delay3, D4⟩
  have hkill := inner_kill_lt_maybe_swell (GF := GF) (hlc := hlc) γ γo (alive ∪ {k})
    (dead \ {k}) blocked outlives k b hswell hkin hblocked hol2
  rw [halive2, hdead2] at hkill
  imod hkill $$ [$Inv2 $Outl2 $Dead] with X
  imodintro
  iapply (laterN_frame_trans (n := b.toNat)
    (A := iprop(|={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
      ((▷ innerInv γ γo alive dead blocked) ∗ Outlives γo outlives)))
    (R := iprop(Delayed γd none ∗ Delayed γd none)))
  · iintro ⟨Y, D5, Del5⟩
    imod Y with ⟨Inv3, Outl3⟩
    imodintro
    isplitl [D5 Inv3]
    · inext
      iexists (none : Option (LtAtom × LtAtomSet))
      isplitl [D5]
      · iexact D5
      · iexact Inv3
    · isplitl [Outl3]
      · iexact Outl3
      · iexact Del5
  · isplitl [X]
    · iexact X
    · isplitl [D4]
      · iexact D4
      · iexact Delay3

/-! ## The outer wrapper for the atomic unborrow -/

/-- `lifetime_internals.expire_lt.outer_unborrow_atomic`. -/
theorem outer_unborrow_atomic (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (sn : SliceName) (bl al de : LtAtomSet) (P : IProp GF)
    (hal : al ⊆ alive) (hde : ¬(de ## dead))
    (hol : ∀ k : LtAtom, k ∈ al → (bl, k) ∈ outlives) :
    Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ Outlives γo outlives
        ∗ OwnBorState γ sn (Borrow al de)
        ∗ slice Nbox sn P
      ={(↑Nbox : CoPset),(∅ : CoPset)}=∗ (▷ P)
        ∗ (∀ Q : IProp GF,
            (▷ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
                ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P))
              ∗ (▷ Q)
            ={(∅ : CoPset),(↑Nbox : CoPset)}=∗ ∃ sn2 : SliceName,
              Delayed γd none
                ∗ (▷ outerInv γ γo γd alive dead blocked)
                ∗ Outlives γo outlives
                ∗ OwnBorState γ sn2 (Borrow al de)
                ∗ slice Nbox sn2 Q) := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right (sep_mono_left later_exists.2)).trans ?_
  refine (sep_mono_right sep_exists_right.1).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right (sep_mono_left later_sep.1)).trans ?_
  iintro ⟨Delay, ⟨D, Inv⟩, Outl, OwnBor, Sl⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delay]
    with ⟨%heq, D3, Delay2⟩
  subst heq
  imod (inner_unborrow_atomic γ γo alive dead blocked outlives sn bl al de P hal hde hol)
    $$ [$Inv $Outl $OwnBor $Sl] with ⟨HP, H⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · iintro %Q ⟨qvs, HQ⟩
    ihave H2 := H $$ %Q
    imod H2 $$ [$qvs $HQ] with ⟨%sn2, Inv2, Outl2, OwnBor2, Sl2⟩
    imodintro
    iexists sn2
    isplitl [Delay2]
    · iexact Delay2
    · isplitl [D3 Inv2]
      · inext
        iexists (none : Option (LtAtom × LtAtomSet))
        isplitl [D3]
        · iexact D3
        · iexact Inv2
      · iframe

end FullBorrows

end VerusBelt.Lifetime.Internals
