/-
Port of `src/guarding/internal/auth_frag_util.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.OwnAnd

@[expose] public section

/-!
# `guarding.internal.auth_frag_util`

Utility lemmas about the authoritative camera `auth C` (iris-lean: `Iris.Auth C`) and the
interaction between `●`/`◯` and the `own`-conjunction rule of `guarding.own_and`.

Two systematic differences from the Rocq original:

* iris-lean's OFEs are *Leibniz*: `≡` is `Eq`. Every `≡` of the Rocq source therefore
  becomes `=` here, which makes several of the `View`-projection arguments much shorter.
* iris-lean is ORA-based, so the order `≼ₒ` and the extension inclusion `≼` are distinct
  in general. Rocq's plain CMRAs correspond to the case where they agree, which is the
  `[IsInc C]` (`IncOrd` + `OrdInc` + `OrdIncN`) assumption carried by this section.
-/

namespace VerusBelt.Guarding.Internal

open Iris Iris.BI Iris.Auth OFE

local stepindex Nat

/-- The resource functor whose application is `Auth C`; iris-lean's spelling of Rocq's
`authUR C` as a `gFunctor`.

Rocq's `Context {m : inG Σ (authUR C)}` becomes `[ElemG GF (AuthCF C)]`, and
`(AuthCF C).ap (IProp GF)` reduces to `Auth C` (everything in sight is an `abbrev`), so
`iOwn (F := AuthCF C) γ (● p)` type-checks with `p : C`. -/
abbrev AuthCF (C : Type) [UORA C] : COFE.OFunctorPre := Iris.Auth.AuthRF (constOF C)

section AuthFragUtil

variable {C : Type} [UORA C] [IsInc C] [ORA.Discrete C]
variable {GF : BundledGFunctors} [ElemG GF (AuthCF C)]

local bi (IProp GF)

/-! ## Decomposing a valid frame of `● p` -/

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.auth_op_rhs_is_frag`.

Anything that can be composed with a full authoritative element is a fragment. -/
theorem auth_op_rhs_is_frag (p : C) (z : Auth C) (val : ✓ ((● p) • z)) : ∃ q, z = ◯ q := by
  refine ⟨View.frag z, ?_⟩
  obtain ⟨za, zf⟩ := z
  match za with
  | none => rfl
  | some (dq, ag) =>
    exfalso
    exact absurd (DFrac.valid_own_op (dq := dq) (q := 1) val.1) (by simp)

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.view_op_rw`.

The componentwise description of `•` on `View`. In iris-lean this is definitional. -/
theorem view_op_rw (x w : Option (DFrac × Agree C)) (y z : C) :
    (View.mk (R := AuthViewRel (A := C)) x y) • View.mk w z = View.mk (x • w) (y • z) := rfl

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.rhs_has_auth`.

If a valid `● x ⋅ q1` can be split off a fragment `◯ y`, the remainder `q2` still contains
the full authoritative element. -/
theorem rhs_has_auth (x y : C) (q1 q2 : Auth C) (v : ✓ ((● x) • q1))
    (eq : (● x) • q1 = (◯ y) • q2) : ∃ r, q2 = (● x) • r := by
  obtain ⟨q, rfl⟩ := auth_op_rhs_is_frag x q1 v
  refine ⟨◯ (View.frag q2), ?_⟩
  have hauth : View.auth q2 = some (DFrac.own 1, toAgree x) :=
    (congrArg View.auth eq).symm
  obtain ⟨q2a, q2f⟩ := q2
  simp only at hauth
  subst hauth
  show (View.mk _ _ : Auth C) = View.mk _ _
  rw [View.mk.injEq]
  exact ⟨rfl, ORA.ucmra_unit_left_id.symm⟩

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.auth_op_rhs2_is_frag`. -/
theorem auth_op_rhs2_is_frag (k p : C) (z : Auth C) (val : ✓ (((◯ k) • (● p)) • z)) :
    ∃ q, z = ◯ q := by
  rw [← ORA.assoc'] at val
  exact auth_op_rhs_is_frag p z (ORA.valid_op_right _ _ val)

/-! ## Inclusion bookkeeping -/

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.incl_lemma1`.

If `q` is absorbed by `p` and `r` is below `p`, then `q ⋅ r` is still below `p`. -/
theorem incl_lemma1 (p q r : C) (cond : p • q = p) (inc : r ≼ p) : q • r ≼ p := by
  obtain ⟨z, hz⟩ := inc
  refine ⟨z, ?_⟩
  rw [← ORA.assoc', ← hz, ORA.comm', cond]

/-! ## Conjuring a fragment out of an absorbed element -/

/-- `guarding.internal.auth_frag_util.auth_conjure_frag`.

If `q` is absorbed by the authoritative element `p` (`p ⋅ q ≡ p`), a fragment `◯ q` can be
conjured out of thin air. -/
theorem auth_conjure_frag (γ : GName) (p q : C) (cond : p • q = p) :
    iOwn (F := AuthCF C) γ (● p) ==∗
      iOwn (F := AuthCF C) γ (● p) ∗ iOwn (F := AuthCF C) γ (◯ q) := by
  rw [← iOwn_op.to_eq]
  have hupd : (● p : Auth C) ~~> (● p : Auth C) • (◯ q) := by
    refine Update.discrete_total.mpr fun z valpz => ?_
    obtain ⟨r, rfl⟩ := auth_op_rhs_is_frag p z valpz
    obtain ⟨hinc, hvalp⟩ := Auth.auth_both_valid_discrete.mp valpz
    rw [← ORA.assoc', ← Auth.frag_op]
    exact Auth.auth_both_valid_discrete.mpr ⟨incl_lemma1 p q r cond hinc, hvalp⟩
  iintro H
  iapply iOwn_update hupd
  iexact H

/-- `guarding.internal.auth_frag_util.val_faf`.

Validity of `◯ a ⋅ ● s ⋅ ◯ b` forces `a ⋅ b ≼ s`. -/
theorem val_faf (a s b : C) (h : ✓ (((◯ a) • (● s)) • (◯ b) : Auth C)) : a • b ≼ s := by
  rw [ORA.comm' (x := (◯ a : Auth C)), ← ORA.assoc', ← Auth.frag_op] at h
  exact (Auth.auth_both_valid_discrete.mp h).1

/-! ## The nondeterministic frame-preserving update -/

/-- `guarding.internal.auth_frag_util.own_sep_auth_incll_nondet`.

Given `◯ p1` and the authority `● state`, and a rule that turns any frame `z` with
`p1 ⋅ z ≡ state` into some valid replacement `p2`, we may update to `◯ p2 ∗ ● (p2 ⋅ z)`. -/
theorem own_sep_auth_incll_nondet (γ : GName) (p1 state : C) (output_ok : C → C → Prop)
    (cond : ∀ z, p1 • z = state → ∃ p2, output_ok p2 z ∧ ✓ (p2 • z)) :
    iOwn (F := AuthCF C) γ (◯ p1) ∗ iOwn (F := AuthCF C) γ (● state) ==∗
      ∃ z p2, ⌜output_ok p2 z ∧ p1 • z = state⌝ ∗
        iOwn (F := AuthCF C) γ (◯ p2) ∗ iOwn (F := AuthCF C) γ (● (p2 • z)) := by
  have hupd : ((◯ p1 : Auth C) • (● state)) ~~>:
      fun y => ∃ z p2, output_ok p2 z ∧ p1 • z = state ∧
        y = ((◯ p2 : Auth C) • (● (p2 • z))) := by
    refine UpdateP.discrete_total.mpr fun w valpw => ?_
    obtain ⟨q, rfl⟩ := auth_op_rhs2_is_frag p1 state w valpw
    obtain ⟨z0, hz0⟩ := val_faf p1 state q valpw
    have hstate : p1 • (q • z0) = state := by rw [ORA.assoc', ← hz0]
    obtain ⟨p2, oo, hvalid⟩ := cond (q • z0) hstate
    refine ⟨(◯ p2 : Auth C) • (● (p2 • (q • z0))), ⟨q • z0, p2, oo, hstate, rfl⟩, ?_⟩
    rw [ORA.comm' (x := (◯ p2 : Auth C)), ← ORA.assoc', ← Auth.frag_op]
    refine Auth.auth_both_valid_discrete.mpr ⟨⟨z0, ?_⟩, hvalid⟩
    rw [ORA.assoc']
  iintro H
  imod (iOwn_op.mpr.trans (iOwn_updateP hupd)) $$ H with ⟨%a, %Heq, G⟩
  obtain ⟨z, p2, oo, heq, rfl⟩ := Heq
  iexists z
  iexists p2
  icases iOwn_op.mp $$ G with ⟨G1, G2⟩
  isplitl []
  · ipureintro
    exact ⟨oo, heq⟩
  · iframe

/-! ## The conjunction rule for `●`/`◯` -/

/-- `guarding.internal.auth_frag_util.auth_frag_incl`.

In any valid `z` that contains both `● x` and `◯ y`, we have `y ≼ x`. -/
theorem auth_frag_incl (x y : C) (z : Auth C) (e1 : (● x : Auth C) ≼ z)
    (e2 : (◯ y : Auth C) ≼ z) (val : ✓ z) : y ≼ x := by
  obtain ⟨t1, l1⟩ := e1
  obtain ⟨t2, l2⟩ := e2
  rw [l1] at l2 val
  have D : ✓ ((● x : Auth C) • t1) := l1 ▸ val
  obtain ⟨r, hr⟩ := rhs_has_auth x y t1 t2 D l2
  rw [hr, ORA.assoc', ORA.comm' (x := (◯ y : Auth C))] at l2
  rw [l2] at val
  exact (Auth.auth_both_valid_discrete.mp (ORA.valid_op_left val)).1

/-- `guarding.internal.auth_frag_util.auth_frag_conjunct`.

The conjunction of `own γ (● x)` and `own γ (◯ y)` entails the pure fact `y ≼ x`. -/
theorem auth_frag_conjunct (x y : C) (γ : GName) :
    (iOwn (F := AuthCF C) γ (● x) ∧ iOwn (F := AuthCF C) γ (◯ y)) ⊢ ⌜y ≼ x⌝ := by
  by_cases h : y ≼ x
  · exact BI.pure_intro h
  · refine Entails.trans ?_ BI.false_elim
    refine and_own_discrete_ucmra_contradiction (γ := γ) fun w hw h1 h2 => ?_
    exact h (auth_frag_incl x y w h1 h2 hw)

/-! ## Disjointness of a fragment from the authoritative part -/

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.auth_frag_disjointness_helper`. -/
theorem auth_frag_disjointness_helper (q r : C) (a b : Auth C)
    (eq1 : (◯ q) • a = (● r) • b) : (◯ q : Auth C) ≼ b := by
  obtain ⟨aa, af⟩ := a
  obtain ⟨ba, bf⟩ := b
  refine ⟨View.mk ba af, ?_⟩
  have hfrag : (q • af : C) = HasUnit.unit • bf := congrArg View.frag eq1
  rw [ORA.ucmra_unit_left_id] at hfrag
  show (View.mk _ _ : Auth C) = View.mk _ _
  rw [View.mk.injEq]
  exact ⟨rfl, hfrag.symm⟩

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.auth_frag_disjointness`. -/
theorem auth_frag_disjointness (q r : C) :
    ∀ p0 p3 r1 r2 : Auth C, ✓ (p0 • p3) → (◯ q) • r1 = p0 • p3 → (● r) • r2 = p0 →
      ∃ m : Auth C, (● r) • m = p0 ∧ (◯ q : Auth C) ≼ m • p3 := by
  intro p0 p3 r1 r2 _val eq1 eq2
  refine ⟨r2, eq2, ?_⟩
  rw [← eq2] at eq1
  refine auth_frag_disjointness_helper q r r1 (r2 • p3) ?_
  rw [eq1, ORA.assoc']

/-! ## The largest fragment contained in an element -/

omit [IsInc C] [ORA.Discrete C] in
/-- `guarding.internal.auth_frag_util.view_frag_included_frag`.

Every `z : auth C` has a greatest fragment below it, namely `◯ (view_frag_proj z)`.

The Rocq statement is phrased with the raw `◯V`/`view_frag_proj`; in iris-lean `Auth.frag`
*is* `View.Frag` and `view_frag_proj` is the structure projection `View.frag`. -/
theorem view_frag_included_frag (z : Auth C) :
    ∃ bz, (∀ b, (◯ b : Auth C) ≼ z → b ≼ bz) ∧ (◯ bz : Auth C) ≼ z := by
  refine ⟨View.frag z, ?_, ⟨View.mk (View.auth z) UORA.unit, ?_⟩⟩
  · rintro b ⟨w, rfl⟩
    exact ⟨View.frag w, rfl⟩
  · obtain ⟨za, zf⟩ := z
    show (View.mk _ _ : Auth C) = View.mk _ _
    rw [View.mk.injEq]
    exact ⟨rfl, ORA.unit_right_id.symm⟩

end AuthFragUtil

end VerusBelt.Guarding.Internal
