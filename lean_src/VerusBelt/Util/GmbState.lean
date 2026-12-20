/-
Port of `src/lambda_verus/util/gmb_state.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.FactoringProps
public import VerusBelt.Guarding.OwnAnd

@[expose] public section

/-!
# `util.gmb_state` — the `a` side of the guarded mutable borrows, and where it is stored

The state of the `a` side of an instance of the guarded mutable borrows
(`lifetime/guarded_bor.v`): the contents are at placement `s` (`GmbHere s`), with a mover
who has to put back contents at `t` (`GmbMoving t`), or the instance is destroyed.

The `a` side of an instance is an element of `excl_authR (leibnizO (gmb_sstate S T))` at a
key, in an *a-store* (`GmbAStore`): either a ghost name of its own per instance
(`inGGmbAStore`), or a component of a camera shared with other resources (the cells of the
fancy bytes keep it next to the heap bytes, in the camera of `heap_bytes_name`,
`lang/heap.v`, so that a conjunction of the bytes and the cell rights of disjoint values is
their separating conjunction). A key is allocated fresh among infinitely many choices.

## Porting notes

* `excl_authR (leibnizO X)` is `Iris.ExclAuth.ExclAuthR (A := DiscreteO X)`
  (= `Iris.Auth (Option (Iris.Excl (DiscreteO X)))`).
* `pred_infinite` is `PredInfinite`.
* Rocq's `gas_own_proper` field (`a ≡ b → gas_own k a ⊣⊢ gas_own k b`) is **vacuous**
  here: iris-lean's OFE is Leibniz, so `a ≡ b` *is* `a = b`. It is therefore not a class
  field; it is re-derived below as the theorem `GmbAStore.gas_own_proper`, so downstream
  files can still use that name.
* Rocq's `Global Arguments gas_own : simpl never` has no counterpart: `simp` does not
  unfold a structure projection applied to an opaque instance anyway.
* `point_prop` / `point_prop_own` are `VerusBelt.Guarding.pointProp` / `pointProp_own`;
  `and_own_discrete_ucmra` is `VerusBelt.Guarding.and_own_discrete_ucmra_pure` (the
  faithful, *pure* form — see `VerusBelt/Guarding/OwnAnd.lean`).
-/

namespace VerusBelt.Util

open Iris Iris.BI OFE

local stepindex Nat

/-! ## The state of the `a` side -/

/-- `util.gmb_state.gmb_sstate`.

The contents are at placement `s` (`GmbHere s`), with a mover who has to put back contents
at `t` (`GmbMoving t`), or the instance is destroyed (`GmbDestroyed`). -/
inductive GmbSState (S T : Type) where
  /-- `util.gmb_state.GmbHere`. -/
  | GmbHere : S → GmbSState S T
  /-- `util.gmb_state.GmbMoving`. -/
  | GmbMoving : T → GmbSState S T
  /-- `util.gmb_state.GmbDestroyed`. -/
  | GmbDestroyed : GmbSState S T

export GmbSState (GmbHere GmbMoving GmbDestroyed)

/-- `util.gmb_state.gmb_sstate_inhabited`. -/
instance gmbSState_inhabited (S T : Type) : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩

/-! ## The a-store -/

/-- The camera `excl_authR (leibnizO X)` that an a-store stores at each key. -/
abbrev ExclAuthOf (X : Type) : Type := ExclAuth.ExclAuthR (A := DiscreteO X)

/-- `util.gmb_state.gmb_astore`.

A bundle abstracting "an `excl_auth` at a key": the a-store may be a ghost name of its own
per instance (`inGGmbAStore`) or a component of a camera shared with other resources. -/
class GmbAStore (GF : BundledGFunctors) (X : Type) where
  /-- `util.gmb_state.gas_own`. -/
  gas_own : GName → ExclAuthOf X → IProp GF
  /-- `util.gmb_state.gas_own_op`. -/
  gas_own_op (k : GName) (a b : ExclAuthOf X) :
    gas_own k (a • b) ⊣⊢ iprop(gas_own k a ∗ gas_own k b)
  /-- `util.gmb_state.gas_own_valid`. -/
  gas_own_valid (k : GName) (a : ExclAuthOf X) : gas_own k a -∗ ⌜✓ a⌝
  /-- `util.gmb_state.gas_own_update`. -/
  gas_own_update (k : GName) (a b : ExclAuthOf X) : a ~~> b → (gas_own k a ==∗ gas_own k b)
  /-- `util.gmb_state.gas_own_alloc`. -/
  gas_own_alloc (I : GName → Prop) (a : ExclAuthOf X) : PredInfinite I → ✓ a →
    ⊢ |==> (∃ k, iprop(⌜I k⌝ ∗ gas_own k a))
  /-- `util.gmb_state.gas_own_and`. -/
  gas_own_and (k : GName) (a b : ExclAuthOf X) :
    iprop(gas_own k a ∧ gas_own k b) ⊢ ∃ c, iprop(gas_own k c ∗ ⌜a ≼ c ∧ b ≼ c⌝)
  /-- `util.gmb_state.gas_own_timeless`. -/
  gas_own_timeless (k : GName) (a : ExclAuthOf X) : BI.Timeless (gas_own k a)
  /-- `util.gmb_state.gas_own_point`. -/
  gas_own_point (k : GName) (a : ExclAuthOf X) : Guarding.pointProp (gas_own k a)

export GmbAStore (gas_own gas_own_op gas_own_valid gas_own_update gas_own_alloc gas_own_and
  gas_own_timeless gas_own_point)

attribute [instance] GmbAStore.gas_own_timeless

/-- `util.gmb_state.gas_own_proper`.

Rocq states this as a class field, `a ≡ b → gas_own k a ⊣⊢ gas_own k b`. Since iris-lean's
OFE is Leibniz (`OFE.eq_dist' : x = y ↔ ∀ n, x ≡{n}≡ y`), the premise is plain equality and
the statement is a `congrArg`, so it is derived here rather than assumed. -/
theorem GmbAStore.gas_own_proper {GF : BundledGFunctors} {X : Type} [GmbAStore GF X]
    (k : GName) (a b : ExclAuthOf X) (h : a = b) :
    gas_own (GF := GF) k a ⊣⊢ gas_own (GF := GF) k b := h ▸ .rfl

/-! ## One ghost name per key -/

/-- `util.gmb_state.inG_gmb_astore`.

The canonical a-store: one ghost name per key, with `gas_own := own`. -/
instance inGGmbAStore {GF : BundledGFunctors} {X : Type}
    [ElemG GF (constOF (ExclAuthOf X))] : GmbAStore GF X where
  gas_own k a := iOwn (F := constOF (ExclAuthOf X)) k a
  gas_own_op _ _ _ := iOwn_op
  gas_own_valid _ _ := entails_wand (iOwn_cmraValid.trans internalCmraValid_discrete.mp)
  gas_own_update _ _ _ h := entails_wand (iOwn_update h)
  gas_own_alloc I a hI ha :=
    iOwn_alloc_strong (F := constOF (ExclAuthOf X)) a I (fun N => hI.exists_ge N) ha
  gas_own_and k a b :=
    Guarding.and_own_discrete_ucmra_pure (F := constOF (ExclAuthOf X)) (γ := k) a b
  gas_own_timeless _ _ := iOwn_timeless
  gas_own_point k a := Guarding.pointProp_own (F := constOF (ExclAuthOf X)) k a

end VerusBelt.Util
