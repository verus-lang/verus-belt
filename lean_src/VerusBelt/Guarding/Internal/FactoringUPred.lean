/-
Port of `src/guarding/internal/factoring_upred.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.internal.factoring_upred`

Three "split-own" lemmas: from `P` together with a wand `P -∗ ownM x` one can *separate out*
the `ownM x` and keep a wand `ownM x -∗ P` that restores `P`.

The Rocq proofs are raw model-level proofs (`uPred.unseal`) manipulating `uPred_holds P n x`
with the validity side condition carried separately. iris-lean's `UPred M` instead bundles the
resource with its validity (`ValidAt M n`) and is stated over *ordered* resource algebras, so
these proofs are redone rather than transcribed:

* `uPred_sep` in iris-lean is `∃ x1 x2, x1 • x2 ≼ₒ{n} x ∧ …` rather than
  `∃ x1 x2, x ≡{n}≡ x1 ⋅ x2 ∧ …`. This makes the `▷^m` lemma *easier*: the Rocq proof needs
  `cmra_extend` to rebuild an exact decomposition at index `n - m`, whereas here the ordered
  decomposition can simply be weakened.
* `UPred.mono` is stated with the ORA order `≼ₒ{n}` (`OrderN`), not `≼{n}` (`IncludedN`).
  Going from `ownM x` at a resource to an explicit remainder `z` therefore needs
  `OrdIncN M` (`x ≼ₒ{n} y → x ≼{n} y`), and climbing from a sub-resource to a bigger one needs
  every element to be increasing, i.e. `IncOrd M`.

## The `OrdIncN` side condition

`IncOrd (IResUR GF)` is an instance in iris-lean (`Iris.instIncOrdIResUR`), so it costs
nothing. `OrdIncN (IResUR GF)` is **not** an instance and is **not synthesizable for a
general bundle**:

```lean
example (GF : BundledGFunctors) : OrdIncN (IResUR GF) := by infer_instance
-- failed to synthesize instance of type class OrdIncN (IResUR GF)
```

The gap is narrow and purely bundle-level: `GFunctor` (`Iris/Algebra/IProp.lean`) carries
only `contractive` and `affine`, so there is no route from the bundle interface to
`∀ τ, OrdIncN ((GF τ).F …)`. It is **not** a gap in any particular camera — `Agree`,
`GenMap`, `View`/`Auth`/`HeapView`, `Option`, `Prod`, `Csum`, `Heap`,
`ReservationMap` and `DynReservationMap` all carry `OrdIncN` instances whenever their base
does, including the wsat invariant-map functor (`OrdIncN (InvMapF.ap T)` discharges by
`infer_instance`).

So the condition is satisfiable for every bundle the guarding development actually uses;
it simply has to be supplied. `ordIncN_iResUR` below is the generic discharge route.

**Therefore, unlike the Rocq originals, the three theorems below are conditional.** Rocq's
`uPred_ownM_separates_out` and friends hold for *every* `Σ`; the Lean versions hold for
every `M` satisfying `[IncOrd M] [OrdIncN M]`. At `M := IResUR GF` (so `UPred M = IProp GF`)
the statements then read exactly as the Rocq ones, but the `OrdIncN (IResUR GF)` obligation
travels with them and is propagated as a `variable` by `VerusBelt.Guarding.FactoringProps`
and by `guard.v`'s ∧-rules. Discharge it with `ordIncN_iResUR` at the concrete bundle.
-/

namespace VerusBelt.Guarding.Internal

open Iris Iris.BI OFE ORA

section FactoringUPred

-- VerusBelt is ℕ-step-indexed throughout; these proofs use `n - m`, `n + 1` and `omega`.
local stepindex Nat

/-- Discharge route for the `OrdIncN (IResUR GF)` side condition that the lemmas below
carry (see the module docstring).

`OrdIncN (IResUR GF)` is not synthesizable from the bundle interface, because `GFunctor`
records only `contractive` and `affine`. It *is* implied by the corresponding per-functor
condition, which holds for every camera iris-lean ships (`Agree`, `GenMap`, `View`/`Auth`/
`HeapView`, `Option`, `Prod`, `Csum`, `Heap`, `ReservationMap`, `DynReservationMap` each
carry `OrdIncN` whenever their base does). At a concrete bundle the hypothesis therefore
discharges by `infer_instance`. -/
theorem ordIncN_iResUR {GF : BundledGFunctors}
    [∀ τ : GType, OrdIncN ((GF τ).F (IPre GF) (IPre GF))] : OrdIncN (IResUR GF) := by
  unfold IResUR; infer_instance


variable {M : Type _} [UORA M]

local bi (UPred M)

/-! ## Model-level characterisation of `▷^[m]`

Replaces the Rocq `Local` helpers `uPred_holds_later_m`, `uPred_holds_later_m2` and
`uPred_holds_later_m3`, which are merged into a single `iff`. -/

/-- `guarding.internal.factoring_upred.uPred_holds_later_m3`.

`▷^[m] P` holds at step index `n` exactly when either `n < m` (the later is still "in the
future") or `P` holds at `n - m` of the same resource. Subsumes `uPred_holds_later_m`
(the `n < m` direction) and `uPred_holds_later_m2` (the `n ≥ m` direction). -/
theorem laterN_holds_iff (m : Nat) {P : UPred M} :
    ∀ (n : Nat) (x : ValidAt M n),
      (BIBase.laterN m P).holds n x ↔ (n < m ∨ P.holds (n - m) (x.le (Nat.sub_le n m))) := by
  induction m with
  | zero =>
    intro n x
    refine ⟨Or.inr, ?_⟩
    rintro (hc | h)
    · omega
    · exact h
  | succ m ih =>
    intro n x
    constructor
    · intro h
      match n with
      | 0 => exact Or.inl (Nat.succ_pos m)
      | n + 1 =>
        rcases (ih _ _).mp (h n (Nat.lt_succ_self n)) with hlt | hP
        · exact Or.inl (by omega)
        · exact Or.inr (P.mono hP (ordN_refl _) (by omega))
    · intro h k hk
      refine (ih _ _).mpr ?_
      rcases h with hlt | hP
      · exact Or.inl (by omega)
      · by_cases hkm : k < m
        · exact Or.inl hkm
        · exact Or.inr (P.mono hP (ordN_refl _) (by omega))

/-! ## Separating out an `ownM` -/

/-- The common "restore `P`" half of the three `separates_out` lemmas.

If `P` holds of `x2` at index `n` and `x1 • x2 ≡{k}≡ x • z` for some `k ≤ n`, then `z` is
enough to turn `ownM x` back into `P` at index `k`. -/
theorem wand_ownM_recover [IncOrd M] {P : UPred M} {x x1 x2 z : M} {n k : Nat}
    (hkn : k ≤ n) (hz : x1 • x2 ≡{k}≡ x • z) {hv2 : ✓{n} x2} (t2 : P.holds n ⟨x2, hv2⟩)
    {hvz : ✓{k} z} : (iprop(UPred.ownM x -∗ P)).holds k ⟨z, hvz⟩ := by
  intro n' x' hn' _ huh
  refine P.mono t2 ?_ (Nat.le_trans hn' hkn)
  calc x2 ≼ₒ{n'} x1 • x2 := ordN_op_right n' x1 x2
    _ ≡{n'}≡ x • z := hz.le hn'
    _ ≡{n'}≡ z • x := op_commN
    _ ≼ₒ{n'} z • x' := op_monoN_right_ord z huh

/-- `guarding.internal.factoring_upred.uPred_ownM_separates_out` (Split-Own).

```coq
Lemma uPred_ownM_separates_out x (P : iProp Σ)
  : (P -∗ uPred_ownM x) ∗ P ⊢ (uPred_ownM x) ∗ ((uPred_ownM x) -∗ P).
```
-/
theorem uPred_ownM_separates_out [IncOrd M] [OrdIncN M] (x : M) (P : UPred M) :
    (P -∗ UPred.ownM x) ∗ P ⊢ UPred.ownM x ∗ (UPred.ownM x -∗ P) := by
  intro n x0 h
  obtain ⟨x1, x2, hsum, t1, t2⟩ := h
  have hv12 : ✓{n} (x1 • x2) := validN_of_ordN hsum x0.property
  have t11 : x ≼ₒ{n} x1 • x2 := t1 n x2 (Nat.le_refl n) hv12 t2
  obtain ⟨z, hz⟩ := OrdIncN.ordN_incN t11
  exact ⟨x, z, ordN_of_dist_of_ordN hz.symm hsum, ordN_refl x,
    wand_ownM_recover (Nat.le_refl n) hz t2⟩

/-- `guarding.internal.factoring_upred.uPred_ownM_separates_out_except0` (Split-Own-Except0).

```coq
Lemma uPred_ownM_separates_out_except0 x (P : iProp Σ)
  : (P -∗ ◇ uPred_ownM x) ∗ P ⊢ (◇ uPred_ownM x) ∗ (uPred_ownM x -∗ P).
```
-/
theorem uPred_ownM_separates_out_except0 [IncOrd M] [OrdIncN M] (x : M) (P : UPred M) :
    (P -∗ ◇ UPred.ownM x) ∗ P ⊢ (◇ UPred.ownM x) ∗ (UPred.ownM x -∗ P) := by
  intro n x0 h
  obtain ⟨x1, x2, hsum, t1, t2⟩ := h
  have hv12 : ✓{n} (x1 • x2) := validN_of_ordN hsum x0.property
  have t11 := t1 n x2 (Nat.le_refl n) hv12 t2
  rcases t11 with hlf | t11
  · -- `▷ False`: keep the whole resource and hand back `emp`.
    refine ⟨unit, x0.val, unit_left_id.dist.to_ordN, Or.inl hlf, ?_⟩
    intro n' x' hn' _ _
    refine P.mono t2 ?_ hn'
    calc x2 ≼ₒ{n'} x1 • x2 := ordN_op_right n' x1 x2
      _ ≼ₒ{n'} x0.val := hsum.le hn'
      _ ≼ₒ{n'} x0.val • x' := ordN_op_left n' x0.val x'
  · obtain ⟨z, hz⟩ := OrdIncN.ordN_incN t11
    exact ⟨x, z, ordN_of_dist_of_ordN hz.symm hsum, Or.inr (ordN_refl x),
      wand_ownM_recover (Nat.le_refl n) hz t2⟩

/-- `guarding.internal.factoring_upred.uPred_ownM_separates_out_except0_later`.

```coq
Lemma uPred_ownM_separates_out_except0_later x (P : iProp Σ) (m: nat)
  : (P -∗ ▷^m ◇ uPred_ownM x) ∗ P ⊢ ▷^m ((◇ uPred_ownM x) ∗ (uPred_ownM x -∗ P)).
```
-/
theorem uPred_ownM_separates_out_except0_later [IncOrd M] [OrdIncN M] (x : M) (P : UPred M)
    (m : Nat) :
    (P -∗ ▷^[m] ◇ UPred.ownM x) ∗ P ⊢ ▷^[m] ((◇ UPred.ownM x) ∗ (UPred.ownM x -∗ P)) := by
  intro n x0 h
  obtain ⟨x1, x2, hsum, t1, t2⟩ := h
  have hv12 : ✓{n} (x1 • x2) := validN_of_ordN hsum x0.property
  have t11 := t1 n x2 (Nat.le_refl n) hv12 t2
  refine (laterN_holds_iff m n x0).mpr ?_
  rcases (laterN_holds_iff m n ⟨x1 • x2, hv12⟩).mp t11 with hlt | t11
  · exact Or.inl hlt
  refine Or.inr ?_
  have hkn : n - m ≤ n := Nat.sub_le n m
  rcases t11 with hlf | t11
  · refine ⟨unit, x0.val, unit_left_id.dist.to_ordN, Or.inl hlf, ?_⟩
    intro n' x' hn' _ _
    refine P.mono t2 ?_ (Nat.le_trans hn' hkn)
    calc x2 ≼ₒ{n'} x1 • x2 := ordN_op_right n' x1 x2
      _ ≼ₒ{n'} x0.val := hsum.le (Nat.le_trans hn' hkn)
      _ ≼ₒ{n'} x0.val • x' := ordN_op_left n' x0.val x'
  · obtain ⟨z, hz⟩ := OrdIncN.ordN_incN t11
    exact ⟨x, z, ordN_of_dist_of_ordN hz.symm (hsum.le hkn), Or.inr (ordN_refl x),
      wand_ownM_recover hkn hz t2⟩

end FactoringUPred

end VerusBelt.Guarding.Internal
