/-
Port of `src/lambda_verus/lifetime/lifetime_internals/new_lt.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.new_lt` — adding a fresh lifetime atom to the invariant

Creating a new lifetime atom `k` extends the `alive` set of the full-borrow invariant.
The bulk of the work is pushing the fresh atom through the chain of future view shifts
(`futureVs`), which is done by strong induction on the remaining alive set.

## Porting notes

* `set_lemma3` / `set_lemma4` / `set_lemma5` are Rocq's `set_solver` one-liners; they
  are kept as separate declarations because the Rocq proofs name them.
* Rocq's `induction my_alive as [my_alive IH] using set_ind_strong` is applied in term
  form, `refine set_ind_strong (fun X => ∀ d, …) ?_ my_alive my_dead …`, which keeps the
  hypotheses that do not depend on the generalised `my_dead` outside the motive.

## Status

All eight declarations are closed, with no `sorry`; `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` for each — in particular no `sorryAx`, so
nothing here leans on the still-open parts of `Ra.lean` / `Inv.lean`.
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

/-! ## Pure set-theoretic helpers -/

/-- Rocq's `set_solver` obtains a witness from `¬ (s ## t)` for free; in Lean the step
goes through `disjoint_intersection` + `nonempty_iff`. -/
private theorem not_disjoint_get {S A : Type _} [LawfulFiniteSet S A] {s t : S}
    (h : ¬ (s ## t)) : ∃ x, x ∈ s ∧ x ∈ t := by
  have h' : s ∩ t ≠ ∅ := fun he => h (LawfulSet.disjoint_intersection.mpr he)
  obtain ⟨x, hx⟩ := LawfulSet.nonempty_iff.mp h'
  exact ⟨x, LawfulSet.mem_inter.mp hx⟩

/-- `lifetime_internals.new_lt.outlives_consistent_okay_on_kill_fresh`. -/
theorem outlives_consistent_okay_on_kill_fresh (alive dead blocked : LtAtomSet)
    (outlives : OutlivesSet) (m : GmapBorState) (my_dead : LtAtomSet) (k_new : LtAtom)
    (hal : k_new ∉ alive) (hde : k_new ∉ dead)
    (hwf : mapWf alive dead blocked outlives m)
    (hoc : outlivesConsistent (my_dead ∪ {k_new}) outlives) :
    outlivesConsistent my_dead outlives := by
  intro o ho hin
  have h := hoc o ho (LawfulSet.mem_union.mpr (Or.inl hin))
  intro hdisj
  obtain ⟨x, hx1, hx2⟩ := not_disjoint_get h
  rcases LawfulSet.mem_union.mp hx2 with hxd | hxk
  · exact hdisj x ⟨hx1, hxd⟩
  · have hxk' : x = k_new := LawfulSet.mem_singleton.mp hxk
    subst hxk'
    rcases LawfulSet.mem_union.mp ((hwf.2.2.2.2.2 o ho).1 x hx1) with h' | h'
    · exact hal h'
    · exact hde h'

/-- `lifetime_internals.new_lt.set_lemma3`. -/
theorem set_lemma3 (k_new : LtAtom) (alive dead al de : LtAtomSet)
    (hal : k_new ∉ alive) (hde : k_new ∉ dead) (hsub : al ∪ de ⊆ alive ∪ dead) :
    k_new ∉ al := by
  intro hk
  rcases LawfulSet.mem_union.mp (hsub k_new (LawfulSet.mem_union.mpr (Or.inl hk)))
    with h | h
  · exact hal h
  · exact hde h

/-- `lifetime_internals.new_lt.set_lemma4`. -/
theorem set_lemma4 (k : LtAtom) (my_alive my_dead : LtAtomSet) (hk : k ∈ my_alive) :
    (my_alive \ {k}) ∪ (my_dead ∪ {k}) = my_alive ∪ my_dead := by
  refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
  · rcases LawfulSet.mem_union.mp hx with h | h
    · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mp h).1)
    · rcases LawfulSet.mem_union.mp h with h' | h'
      · exact LawfulSet.mem_union.mpr (Or.inr h')
      · exact LawfulSet.mem_union.mpr
          (Or.inl ((LawfulSet.mem_singleton.mp h') ▸ hk))
  · rcases Decidable.em (x = k) with hxk | hxk
    · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr
        (Or.inr (LawfulSet.mem_singleton.mpr hxk))))
    · rcases LawfulSet.mem_union.mp hx with h | h
      · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr
          ⟨h, fun hm => hxk (LawfulSet.mem_singleton.mp hm)⟩))
      · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr (Or.inl h)))

/-- `lifetime_internals.new_lt.set_lemma5`. -/
theorem set_lemma5 (k k_new : LtAtom) (my_alive : LtAtomSet) (hne : k ≠ k_new) :
    (my_alive \ {k}) ∪ {k_new} = (my_alive ∪ {k_new}) \ {k} := by
  refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
  · rcases LawfulSet.mem_union.mp hx with h | h
    · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp h
      exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inl h1), h2⟩
    · have hxk : x = k_new := LawfulSet.mem_singleton.mp h
      subst hxk
      exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inr h),
        fun hm => hne (LawfulSet.mem_singleton.mp hm).symm⟩
  · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp hx
    rcases LawfulSet.mem_union.mp h1 with h | h
    · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr ⟨h, h2⟩))
    · exact LawfulSet.mem_union.mpr (Or.inr h)

/-! ## Pushing a fresh atom through the future view shifts -/

/-- `invalidated` only becomes *more* true as the dead set grows (Rocq discharges this
inline with `bool_decide_eq_true` + `set_solver`). -/
private theorem invalidated_mono_dead {alive dead dead' : LtAtomSet} {k : LtAtom}
    {bs : BorState} (hsub : dead ⊆ dead')
    (h : invalidated alive dead k bs = true) : invalidated alive dead' k bs = true := by
  cases bs <;>
  · simp only [invalidated] at h ⊢
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    exact decide_eq_true
      ⟨h1, fun hd => h2 (LawfulSet.disjoint_subset_right hsub hd), h3⟩

/-- `invalidated` only becomes *more* true as the alive set grows. -/
private theorem invalidated_mono_alive {alive alive' dead : LtAtomSet} {k : LtAtom}
    {bs : BorState} (hsub : alive ⊆ alive')
    (h : invalidated alive dead k bs = true) : invalidated alive' dead k bs = true := by
  cases bs <;>
  · simp only [invalidated] at h ⊢
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨LawfulSet.subset_trans h1 hsub, h2, h3⟩

/-- Dually, `revalidated` only becomes *less* true as the dead set grows. -/
private theorem revalidated_anti_dead {alive dead dead' : LtAtomSet} {k : LtAtom}
    {bs : BorState} (hsub : dead ⊆ dead')
    (h : revalidated alive dead' k bs = true) : revalidated alive dead k bs = true := by
  cases bs with
  | Unborrow bl al de =>
    simp only [revalidated] at h
    exact Bool.noConfusion h
  | Borrow al de =>
    simp only [revalidated] at h ⊢
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨h1, LawfulSet.disjoint_subset_right hsub h2, h3⟩

omit [Iris.BoxG GF] in
/-- `lifetime_internals.new_lt.llfb_fb_vs_for_new_lt'`.

Adding `k_new` to the *dead* set is harmless, because nothing in the invariant can
mention an atom that is neither alive nor dead. -/
theorem llfb_fb_vs_for_new_lt' (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (my_alive my_dead : LtAtomSet) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (k_new : LtAtom)
    (hwf : mapWf alive dead blocked outlives mbs)
    (hsame : my_alive ∪ my_dead = alive ∪ dead)
    (hdisj : my_alive ## my_dead)
    (hka : k_new ∉ alive) (hkd : k_new ∉ dead) :
    futureVs γ my_alive my_dead outlives mbs mprops ⊢
      futureVs γ my_alive (my_dead ∪ {k_new}) outlives mbs mprops := by
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, X ∪ d = alive ∪ dead → X ## d →
      (futureVs γ X d outlives mbs mprops ⊢
        futureVs γ X (d ∪ {k_new}) outlives mbs mprops))
    ?_ my_alive my_dead hsame hdisj
  intro my_alive IH my_dead hsame hdisj
  have hswap : ∀ a b : LtAtom, (my_dead ∪ {a}) ∪ {b} = (my_dead ∪ {b}) ∪ {a} := by
    intro a b
    rw [← LawfulSet.union_assoc, ← LawfulSet.union_assoc,
      LawfulSet.union_comm (s₁ := ({a} : LtAtomSet))]
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive (my_dead ∪ {k_new}) outlives mbs mprops).to_eq]
  iintro Hvs %k %hpure #Dead
  have hkne : k ≠ k_new := by
    rintro rfl
    rcases LawfulSet.mem_union.mp
      (hsame ▸ (LawfulSet.mem_union.mpr (Or.inl hpure.1))) with h | h
    · exact hka h
    · exact hkd h
  have hdisj' : (my_alive \ {k}) ## (my_dead ∪ {k}) := by
    intro x ⟨hx1, hx2⟩
    obtain ⟨hxa, hxk⟩ := LawfulSet.mem_diff.mp hx1
    rcases LawfulSet.mem_union.mp hx2 with h | h
    · exact hdisj x ⟨hxa, h⟩
    · exact hxk h
  have hsame' : (my_alive \ {k}) ∪ (my_dead ∪ {k}) = alive ∪ dead :=
    (set_lemma4 k my_alive my_dead hpure.1).trans hsame
  have hoc2 : outlivesConsistent ((my_dead ∪ {k}) ∪ {k_new}) outlives := by
    rw [hswap k k_new]; exact hpure.2
  have hp2 : k ∈ my_alive ∧ outlivesConsistent (my_dead ∪ {k}) outlives :=
    ⟨hpure.1, outlives_consistent_okay_on_kill_fresh alive dead blocked outlives mbs
      (my_dead ∪ {k}) k_new hka hkd hwf hoc2⟩
  have hinvmono : ▷ fullBorrowsInvalidatedVia my_alive (my_dead ∪ {k_new}) k mbs mprops ⊢
      ▷ fullBorrowsInvalidatedVia my_alive my_dead k mbs mprops := by
    simp only [fullBorrowsInvalidatedVia]
    exact later_mono (borrow_sum_equiv _ _ mbs mprops
      (fun _ _ _ h => invalidated_mono_dead LawfulSet.union_subset_left h))
  have hrevmono : ▷ fullBorrowsRevalidatedVia my_alive my_dead k mbs mprops ⊢
      ▷ fullBorrowsRevalidatedVia my_alive (my_dead ∪ {k_new}) k mbs mprops := by
    simp only [fullBorrowsRevalidatedVia]
    exact later_mono (borrow_sum_equiv _ _ mbs mprops
      (fun _ _ _ h => revalidated_anti_dead LawfulSet.union_subset_left h))
  rw [hswap k_new k]
  isplit
  · iintro %hns
    ihave Hv := Hvs $$ %k %hp2 Dead
    icases Hv with ⟨Hv, -⟩
    ihave Hv2 := Hv $$ %hns
    iapply (IH k hpure.1 (my_dead ∪ {k}) hsame' hdisj')
    iexact Hv2
  · iintro inval
    ihave Hv := Hvs $$ %k %hp2 Dead
    icases Hv with ⟨-, Hv⟩
    ihave inval2 := hinvmono $$ inval
    imod Hv $$ inval2 with ⟨reval, vs⟩
    imodintro
    isplitl [reval]
    · iapply hrevmono
      iexact reval
    · iapply (IH k hpure.1 (my_dead ∪ {k}) hsame' hdisj')
      iexact vs

omit [Iris.BoxG GF] in
/-- `lifetime_internals.new_lt.llfb_fb_vs_for_new_lt`.

Adding `k_new` to the *alive* set. -/
theorem llfb_fb_vs_for_new_lt (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (my_alive my_dead : LtAtomSet) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (k_new : LtAtom)
    (hwf : mapWf alive dead blocked outlives mbs)
    (hsame : my_alive ∪ my_dead = alive ∪ dead)
    (hdisj : my_alive ## my_dead)
    (hka : k_new ∉ alive) (hkd : k_new ∉ dead) :
    futureVs γ my_alive my_dead outlives mbs mprops ⊢
      futureVs γ (my_alive ∪ {k_new}) my_dead outlives mbs mprops := by
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, X ∪ d = alive ∪ dead → X ## d →
      (futureVs γ X d outlives mbs mprops ⊢
        futureVs γ (X ∪ {k_new}) d outlives mbs mprops))
    ?_ my_alive my_dead hsame hdisj
  intro my_alive IH my_dead hsame hdisj
  have hknotin : k_new ∉ my_alive := by
    intro hk
    rcases LawfulSet.mem_union.mp
      (hsame ▸ (LawfulSet.mem_union.mpr (Or.inl hk))) with h | h
    · exact hka h
    · exact hkd h
  have hdiff : (my_alive ∪ {k_new}) \ {k_new} = my_alive := by
    refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp hx
      rcases LawfulSet.mem_union.mp h1 with h | h
      · exact h
      · exact absurd h h2
    · exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inl hx),
        fun hm => hknotin ((LawfulSet.mem_singleton.mp hm) ▸ hx)⟩
  rw [(future_vs_def γ (my_alive ∪ {k_new}) my_dead outlives mbs mprops).to_eq]
  iintro Hvs %k %hpure #Dead
  by_cases hkeq : k = k_new
  · subst hkeq
    have hrevfalse : ∀ (i : SliceName) (x : BorState), bsGet mbs i = some x →
        revalidated (my_alive ∪ {k}) my_dead k x = false := by
      intro i x hi
      cases x with
      | Unborrow bl al de => rfl
      | Borrow al de =>
        simp only [revalidated]
        refine decide_eq_false fun h => ?_
        have hmem : k ∈ alive ∪ dead :=
          (hwf.2.2.2.1 i (Borrow al de) hi).1 k
            (LawfulSet.mem_union.mpr (Or.inr h.2.2))
        rcases LawfulSet.mem_union.mp hmem with hh | hh
        · exact hka hh
        · exact hkd hh
    rw [hdiff]
    isplit
    · iintro %hns
      iapply (llfb_fb_vs_for_new_lt' γ alive dead blocked outlives my_alive my_dead mbs
        mprops k hwf hsame hdisj hka hkd)
      iexact Hvs
    · iintro inval
      iclear inval
      imodintro
      isplitl []
      · unfold fullBorrowsRevalidatedVia
        inext
        iapply (borrow_sum_empty (revalidated (my_alive ∪ {k}) my_dead k) mbs mprops
          hrevfalse)
      · iapply (llfb_fb_vs_for_new_lt' γ alive dead blocked outlives my_alive my_dead mbs
          mprops k hwf hsame hdisj hka hkd)
        iexact Hvs
  · ihave Hvs2 := (future_vs_def γ my_alive my_dead outlives mbs mprops).mp $$ Hvs
    have hkin : k ∈ my_alive := by
      rcases LawfulSet.mem_union.mp hpure.1 with h | h
      · exact h
      · exact absurd (LawfulSet.mem_singleton.mp h) hkeq
    have hp2 : k ∈ my_alive ∧ outlivesConsistent (my_dead ∪ {k}) outlives :=
      ⟨hkin, hpure.2⟩
    have hdisj' : (my_alive \ {k}) ## (my_dead ∪ {k}) := by
      intro x ⟨hx1, hx2⟩
      obtain ⟨hxa, hxk⟩ := LawfulSet.mem_diff.mp hx1
      rcases LawfulSet.mem_union.mp hx2 with h | h
      · exact hdisj x ⟨hxa, h⟩
      · exact hxk h
    have hsame' : (my_alive \ {k}) ∪ (my_dead ∪ {k}) = alive ∪ dead :=
      (set_lemma4 k my_alive my_dead hkin).trans hsame
    have hinvmono :
        ▷ fullBorrowsInvalidatedVia (my_alive ∪ {k_new}) my_dead k mbs mprops ⊢
          ▷ fullBorrowsInvalidatedVia my_alive my_dead k mbs mprops := by
      simp only [fullBorrowsInvalidatedVia]
      exact later_mono (borrow_sum_equiv _ _ mbs mprops
        (fun _ _ _ h => invalidated_mono_alive LawfulSet.union_subset_left h))
    have hrevmono : ▷ fullBorrowsRevalidatedVia my_alive my_dead k mbs mprops ⊢
        ▷ fullBorrowsRevalidatedVia (my_alive ∪ {k_new}) my_dead k mbs mprops := by
      simp only [fullBorrowsRevalidatedVia]
      refine later_mono (borrow_sum_equiv _ _ mbs mprops ?_)
      intro i x hi h
      cases x with
      | Unborrow bl al de => exact h
      | Borrow al de =>
        simp only [revalidated] at h ⊢
        obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
        refine decide_eq_true ⟨fun y hy => ?_, h2, h3⟩
        obtain ⟨hy1, hy2⟩ := LawfulSet.mem_diff.mp (h1 y hy)
        refine LawfulSet.mem_diff.mpr ⟨?_, hy2⟩
        rcases LawfulSet.mem_union.mp hy1 with hh | hh
        · exact hh
        · exact absurd ((LawfulSet.mem_singleton.mp hh) ▸ hy)
            (set_lemma3 k_new alive dead al de hka hkd
              (hwf.2.2.2.1 i (Borrow al de) hi).1)
    rw [← set_lemma5 k k_new my_alive hkeq]
    isplit
    · iintro %hns
      ihave Hv := Hvs2 $$ %k %hp2 Dead
      icases Hv with ⟨Hv, -⟩
      ihave Hv2 := Hv $$ %hns
      iapply (IH k hkin (my_dead ∪ {k}) hsame' hdisj')
      iexact Hv2
    · iintro inval
      ihave Hv := Hvs2 $$ %k %hp2 Dead
      icases Hv with ⟨-, Hv⟩
      ihave inval2 := hinvmono $$ inval
      imod Hv $$ inval2 with ⟨reval, vs⟩
      imodintro
      isplitl [reval]
      · iapply hrevmono
        iexact reval
      · iapply (IH k hkin (my_dead ∪ {k}) hsame' hdisj')
        iexact vs

/-! ## The invariant-level rules -/

/-- `lifetime_internals.new_lt.inner_new_lt`. -/
theorem inner_new_lt (alive dead blocked : LtAtomSet) (k : LtAtom)
    (hk : k ∉ alive ∪ dead) :
    (▷ innerInv γ γo alive dead blocked) ={(↑Nbox : CoPset)}=∗
      (▷ innerInv γ γo (alive ∪ {k}) dead blocked) := by
  have hka : k ∉ alive := fun h => hk (LawfulSet.mem_union.mpr (Or.inl h))
  have hkd : k ∉ dead := fun h => hk (LawfulSet.mem_union.mpr (Or.inr h))
  have key : innerInv γ γo alive dead blocked ⊢
      innerInv γ γo (alive ∪ {k}) dead blocked := by
    simp only [innerInv]
    refine exists_mono fun mbs => exists_mono fun mprops => exists_mono fun Ptotal =>
      exists_mono fun outlives => ?_
    refine BI.pure_elim _ (sep_elim_right.trans (sep_elim_right.trans
      (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))) fun hpures => ?_
    obtain ⟨hdom, hwf, hoc⟩ := hpures
    have hbox : boxmap (alive ∪ {k}) dead mbs = boxmap alive dead mbs := by
      refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf)).mp fun sn => ?_
      simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
      cases hm : Iris.Std.get? (M := GmapOf) mbs sn with
      | none => rfl
      | some bs =>
        cases bs with
        | Unborrow bl al de => rfl
        | Borrow al de =>
          have hsub : (al ∪ de) ⊆ alive ∪ dead :=
            (hwf.2.2.2.1 sn (Borrow al de) hm).1
          refine congrArg some (bool_decide_equiv _ _ (and_congr_left' ?_))
          constructor
          · intro h x hx
            rcases LawfulSet.mem_union.mp (h x hx) with hh | hh
            · exact hh
            · exact absurd ((LawfulSet.mem_singleton.mp hh) ▸ hx)
                (set_lemma3 k alive dead al de hka hkd hsub)
          · exact fun h => LawfulSet.subset_trans h LawfulSet.union_subset_left
    refine sep_mono_right (sep_mono_right (sep_mono ?_ (sep_mono ?_ (sep_mono_left ?_))))
    · rw [hbox]
    · exact llfb_fb_vs_for_new_lt γ alive dead blocked outlives alive dead mbs mprops k
        hwf rfl hwf.1 hka hkd
    · exact pure_mono fun h =>
        ⟨h.1, map_wf_new_lt alive dead blocked outlives mbs k hk h.2.1, h.2.2⟩
  exact entails_wand ((later_mono key).trans fupd_intro)

/-- `lifetime_internals.new_lt.outer_new_lt`. -/
theorem outer_new_lt (alive dead blocked : LtAtomSet) (k : LtAtom)
    (hk : k ∉ alive ∪ dead) :
    (▷ outerInv γ γo γd alive dead blocked) ∗ Delayed γd none
      ={(↑Nbox : CoPset)}=∗
        (▷ outerInv γ γo γd (alive ∪ {k}) dead blocked) ∗ Delayed γd none := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine ((sep_mono_left later_exists.2).trans sep_exists_right.1).trans
    (exists_elim fun opt_k => ?_)
  refine (sep_mono_left later_sep.1).trans ?_
  iintro ⟨⟨D, Inv⟩, Delayed⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delayed]
    with ⟨%heq, D3, Delayed2⟩
  subst heq
  imod (inner_new_lt γ γo alive dead blocked k hk) $$ Inv with Inv3
  imodintro
  isplitl [D3 Inv3]
  · inext
    iexists (none : Option (LtAtom × LtAtomSet))
    isplitl [D3]
    · iexact D3
    · iexact Inv3
  · iexact Delayed2

end FullBorrows

end VerusBelt.Lifetime.Internals
