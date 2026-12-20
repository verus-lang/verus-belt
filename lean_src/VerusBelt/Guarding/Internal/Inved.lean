/-
Port of `src/guarding/internal/inved.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.internal.inved`

The `Inved` construction: from a *protocol* `P` — a resource algebra equipped with an
"internal invariant" predicate `pinv` — it builds the unital resource algebra
`InvedProtocol P`, whose elements are `Nah` (the unit) and `Inved a` for `a : P`, and
where `Inved a` is valid exactly when `a` can be completed to something satisfying `pinv`.

## Differences from the Rocq development

* iris-lean's OFEs are **Leibniz**: `OFE.eq_dist' : x = y ↔ ∀ n, dist n x y`. There is no
  separate setoid `≡`, so all of the Rocq file's `Equiv`/`Proper`/`Equivalence` plumbing
  collapses. In particular `inved_protocol_equiv` is (propositionally) Lean equality — see
  `InvedProtocol.equiv_iff_eq` — and `internal_inv_proper` holds for free.
* Rocq's `RAMixin` is `#rocq_ignore`d by iris-lean ("Bundled record of RA laws; Lean passes
  them as arguments to `CMRA.ofDiscrete`"). Its `assoc`/`comm` laws live in `Iris.HasOp` and
  its `pcore_idemp` law lives in `Iris.HasPCore`, so `InternalProtocolMixin` only carries the
  remaining laws.
* iris-lean is ORA-based, so the resource algebra is produced through `Iris.CMRAData` /
  `Iris.ORA.ofCMRAData` (which installs the extension inclusion as the ORA order) rather
  than through `discreteR`.

| Rocq (`guarding.internal.inved`)  | Lean                                                   |
| --------------------------------- | ------------------------------------------------------ |
| `InternalPInv`                     | `InternalPInv`                                          |
| `InvedProtocol`, `Nah`, `Inved`    | `InvedProtocol`, `.Nah`, `.Inved`                       |
| `inved_protocol_equiv`             | `InvedProtocol.Equiv` (+ `InvedProtocol.equiv_iff_eq`)  |
| `inved_protocol_equivalence`       | `InvedProtocol.equiv_equivalence`                       |
| `inved_protocol_pcore`             | `InvedProtocol.pcore`                                   |
| `inved_protocol_valid`             | `InvedProtocol.Valid`                                   |
| `inved_protocol_op`                | `InvedProtocol.op` / `InvedProtocol.instHasOp`          |
| `inved_incl_to_incl`               | `inved_incl_to_incl`                                    |
| `incl_to_inved_incl`               | `incl_to_inved_incl`                                    |
| `InternalProtocolMixin`            | `InternalProtocolMixin`                                 |
| `inved_protocol_ra_mixin`          | `InvedProtocol.cmraData`                                |
| `inved_protocolO`                  | `InvedProtocol.instCOFE`                                |
| `inved_protocolR`                  | `InvedProtocol.instCMRA`                                |
| `inved_protocol_unit`              | `InvedProtocol.instHasUnit`                             |
| `inved_protocol_ucmra_mixin`       | `InvedProtocol.ucmraData`                               |
| `inved_protocolUR`                 | `InvedProtocol.instUCMRA`                               |
-/

namespace VerusBelt.Guarding.Internal

open Iris Iris.OFE Iris.ORA

local stepindex Nat

/-- `guarding.internal.inved.InternalPInv`.

The "internal invariant" predicate carried by a protocol. -/
class InternalPInv (P : Type _) where
  pinv : P → Prop

export InternalPInv (pinv)

/-- `guarding.internal.inved.InvedProtocol`.

`Nah` is the unit; `Inved a` is "the protocol state `a`, held inside the invariant". -/
inductive InvedProtocol (P : Type _) where
  | Nah : InvedProtocol P
  | Inved : P → InvedProtocol P

namespace InvedProtocol

variable {P : Type _}

/-! ## The (discrete) OFE -/

/-- `guarding.internal.inved.inved_protocol_equiv`.

The Rocq development equips `InvedProtocol P` with the equivalence relation lifted from
`P`'s setoid. iris-lean's OFEs are Leibniz, so this relation is recorded only to witness
the correspondence; `equiv_iff_eq` shows it *is* equality. -/
@[simp] protected def Equiv : InvedProtocol P → InvedProtocol P → Prop
  | .Nah, .Nah => True
  | .Nah, .Inved _ => False
  | .Inved _, .Nah => False
  | .Inved a, .Inved b => a = b

theorem equiv_iff_eq {x y : InvedProtocol P} : InvedProtocol.Equiv x y ↔ x = y := by
  cases x <;> cases y <;> simp

/-- `guarding.internal.inved.inved_protocol_equivalence`. -/
theorem equiv_equivalence : Equivalence (InvedProtocol.Equiv (P := P)) where
  refl x := by cases x <;> simp
  symm {x y} h := by cases x <;> cases y <;> simp_all
  trans {x y z} h₁ h₂ := by cases x <;> cases y <;> cases z <;> simp_all

/-- `guarding.internal.inved.inved_protocolO`: the discrete OFE on `InvedProtocol P`. -/
instance instCOFE : COFE (InvedProtocol P) := COFE.ofDiscrete _

instance instDiscrete : OFE.Discrete (InvedProtocol P) := ⟨fun h => h⟩

/-! ## The resource algebra operations -/

/-- `guarding.internal.inved.inved_protocol_op`. -/
@[simp] protected def op [HasOp P] :
    InvedProtocol P → InvedProtocol P → InvedProtocol P
  | .Nah, y => y
  | .Inved a, .Nah => .Inved a
  | .Inved a, .Inved b => .Inved (a • b)

/-- The `Op` structure of `guarding.internal.inved.inved_protocol_op`.  Associativity and
commutativity are part of iris-lean's `HasOp`; they follow from `P`'s. -/
instance instHasOp [HasOp P] : HasOp (InvedProtocol P) where
  op := InvedProtocol.op
  assoc {x y z} := by
    cases x <;> cases y <;> cases z <;> simp [Op.assoc]
  comm {x y} := by
    cases x <;> cases y <;> simp [Op.comm]

@[simp] theorem op_Nah_left [HasOp P] (y : InvedProtocol P) : (Nah : InvedProtocol P) • y = y :=
  rfl

@[simp] theorem op_Inved_Nah [HasOp P] (a : P) :
    (Inved a : InvedProtocol P) • (Nah : InvedProtocol P) = Inved a := rfl

@[simp] theorem op_Inved_Inved [HasOp P] (a b : P) :
    (Inved a : InvedProtocol P) • (Inved b : InvedProtocol P) = Inved (a • b) := rfl

/-- `guarding.internal.inved.inved_protocol_pcore`.

`Inved a` has core `Inved (core a)`, falling back to `Inved ε` when `a` has no core. -/
@[simp] protected def pcore [HasPCore P] [HasUnit P] :
    InvedProtocol P → Option (InvedProtocol P)
  | .Nah => some .Nah
  | .Inved a =>
    match HasPCore.pcore a with
    | some t => some (.Inved t)
    | none => some (.Inved HasUnit.unit)

/-- `guarding.internal.inved.inved_protocol_valid`.

`Inved a` is valid when `a` has a frame satisfying the protocol's internal invariant. -/
@[simp] protected def Valid [HasOp P] [InternalPInv P] : InvedProtocol P → Prop
  | .Nah => True
  | .Inved a => ∃ b, pinv (a • b)

/-- `guarding.internal.inved.inved_protocol_unit`. -/
instance instHasUnit : HasUnit (InvedProtocol P) := ⟨.Nah⟩

@[simp] theorem unit_eq : (HasUnit.unit : InvedProtocol P) = .Nah := rfl

/-! ## Inclusion -/

/-- `guarding.internal.inved.inved_incl_to_incl`. -/
theorem _root_.VerusBelt.Guarding.Internal.inved_incl_to_incl [HasOp P] (a b : P)
    (mle : (.Inved a : InvedProtocol P) ≼ .Inved b) : a ≼ b ∨ b = a := by
  obtain ⟨z, hz⟩ := mle
  cases z with
  | Nah => exact Or.inr (InvedProtocol.Inved.inj hz)
  | Inved p => exact Or.inl ⟨p, InvedProtocol.Inved.inj hz⟩

/-- `guarding.internal.inved.incl_to_inved_incl`. -/
theorem _root_.VerusBelt.Guarding.Internal.incl_to_inved_incl [HasOp P] (a b : P)
    (mle : a ≼ b) : (.Inved a : InvedProtocol P) ≼ .Inved b := by
  obtain ⟨z, hz⟩ := mle
  exact ⟨.Inved z, congrArg InvedProtocol.Inved hz⟩

end InvedProtocol

/-- `guarding.internal.inved.InternalProtocolMixin`.

The laws a protocol `P` must satisfy for `InvedProtocol P` to be a unital resource algebra.

Relative to the Rocq record this drops:
* the `assoc`/`comm` fields of `RAMixin` (they live in `Iris.HasOp`),
* the `pcore_idemp` field of `RAMixin` (it lives in `Iris.HasPCore`),
* the three `Proper` fields of `RAMixin` and `internal_inv_proper`, which hold for free
  because iris-lean's OFE equality is Lean equality.

`protocol_unit_left_id` is kept as `unit_left_id`.  Note that, exactly as in Rocq, `ε` is
*not* required to be valid, nor to be its own core. -/
class InternalProtocolMixin (P : Type _) [HasOp P] [HasPCore P] [HasValid P] [HasUnit P]
    [InternalPInv P] : Prop where
  /-- `RAMixin.ra_pcore_l`. -/
  pcore_op_left {x cx : P} : HasPCore.pcore x = some cx → cx • x = x
  /-- `RAMixin.ra_pcore_mono`. -/
  pcore_mono {x y cx : P} : x ≼ y → HasPCore.pcore x = some cx →
    ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy
  /-- `RAMixin.ra_valid_op_l`. -/
  valid_op_left {x y : P} : ✓ (x • y) → ✓ x
  /-- `InternalProtocolMixin.protocol_unit_left_id`. -/
  unit_left_id {x : P} : (HasUnit.unit : P) • x = x

namespace InvedProtocol

variable {P : Type _} [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [InternalPInv P]
variable [InternalProtocolMixin P]

omit [HasOp P] [HasValid P] [InternalPInv P] [InternalProtocolMixin P] in
/-- The core of `InvedProtocol P` is total: `Nah` is its own core and `Inved a` falls back to
`Inved ε`.  (Rocq gets this from the shape of `inved_protocol_pcore`.) -/
theorem pcore_eq_some (x : InvedProtocol P) : ∃ cx, InvedProtocol.pcore x = some cx := by
  cases x with
  | Nah => exact ⟨Nah, rfl⟩
  | Inved a =>
    cases h : HasPCore.pcore a with
    | none => exact ⟨Inved HasUnit.unit, by simp [InvedProtocol.pcore, h]⟩
    | some t => exact ⟨Inved t, by simp [InvedProtocol.pcore, h]⟩

/-- A unit with a core is its own core; `inved.v:208-212`. -/
theorem pcore_unit_eq {u : P} (h : HasPCore.pcore (HasUnit.unit : P) = some u) :
    u = HasUnit.unit := by
  have h1 := InternalProtocolMixin.pcore_op_left h
  rw [Op.comm] at h1
  exact (InternalProtocolMixin.unit_left_id (x := u)).symm.trans h1

omit [HasPCore P] [HasValid P] [HasUnit P] [InternalProtocolMixin P] in
/-- `RAMixin.ra_valid_op_l` for `InvedProtocol P`; `inved.v:277-288`. -/
theorem valid_op_left' {x y : InvedProtocol P} :
    InvedProtocol.Valid (x • y) → InvedProtocol.Valid x := by
  cases x with
  | Nah => intro _; trivial
  | Inved a =>
    cases y with
    | Nah => simp
    | Inved b =>
      simp only [op_Inved_Inved, InvedProtocol.Valid]
      rintro ⟨c, hc⟩
      exact ⟨b • c, by rw [Op.assoc]; exact hc⟩

/-- `RAMixin.ra_pcore_idemp` for `InvedProtocol P`; `inved.v:192-213`. -/
theorem pcore_idem' {x cx : InvedProtocol P} (h : InvedProtocol.pcore x = some cx) :
    InvedProtocol.pcore cx = some cx := by
  cases x with
  | Nah => cases h; rfl
  | Inved a =>
    cases hpa : HasPCore.pcore a with
    | some t =>
      rw [InvedProtocol.pcore, hpa] at h
      cases h
      simp [InvedProtocol.pcore, HasPCore.pcore_idem hpa]
    | none =>
      rw [InvedProtocol.pcore, hpa] at h
      cases h
      cases hpu : HasPCore.pcore (HasUnit.unit : P) with
      | none => simp [InvedProtocol.pcore, hpu]
      | some u => simp [InvedProtocol.pcore, hpu, pcore_unit_eq hpu]

/-- `RAMixin.ra_pcore_l` for `InvedProtocol P`; `inved.v:184-191`. -/
theorem pcore_op_left' {x cx : InvedProtocol P} (h : InvedProtocol.pcore x = some cx) :
    cx • x = x := by
  cases x with
  | Nah => cases h; rfl
  | Inved a =>
    cases hpa : HasPCore.pcore a with
    | some t =>
      rw [InvedProtocol.pcore, hpa] at h
      cases h
      exact congrArg Inved (InternalProtocolMixin.pcore_op_left hpa)
    | none =>
      rw [InvedProtocol.pcore, hpa] at h
      cases h
      exact congrArg Inved InternalProtocolMixin.unit_left_id

/-- The frame law for the core of `InvedProtocol P`, i.e. `CMRAData.pcore_op_mono`.  This is
iris-lean's form of `RAMixin.ra_pcore_mono`; `inved.v:214-276`. -/
theorem pcore_op_mono' {x cx : InvedProtocol P} (h : InvedProtocol.pcore x = some cx)
    (y : InvedProtocol P) : ∃ cy, InvedProtocol.pcore (x • y) = some (cx • cy) := by
  cases x with
  | Nah =>
    cases h
    obtain ⟨cy, hcy⟩ := pcore_eq_some y
    exact ⟨cy, by simpa using hcy⟩
  | Inved a =>
    cases hpa : HasPCore.pcore a with
    | none =>
      rw [InvedProtocol.pcore, hpa] at h
      cases h
      cases y with
      | Nah => exact ⟨Nah, by simp [InvedProtocol.pcore, hpa]⟩
      | Inved b =>
        cases hpab : HasPCore.pcore (a • b) with
        | none => exact ⟨Nah, by simp [InvedProtocol.pcore, hpab]⟩
        | some u =>
          refine ⟨Inved u, ?_⟩
          simp only [op_Inved_Inved, InvedProtocol.pcore, hpab]
          rw [InternalProtocolMixin.unit_left_id]
    | some t =>
      rw [InvedProtocol.pcore, hpa] at h
      cases h
      cases y with
      | Nah => exact ⟨Nah, by simp [InvedProtocol.pcore, hpa]⟩
      | Inved b =>
        obtain ⟨cy, hcy, d, hd⟩ := InternalProtocolMixin.pcore_mono (ORA.inc_op_left a b) hpa
        refine ⟨Inved d, ?_⟩
        simp only [op_Inved_Inved, InvedProtocol.pcore, hcy]
        rw [hd]

/-- `guarding.internal.inved.inved_protocol_ra_mixin`.

The resource-algebra laws of `InvedProtocol P`, in the shape iris-lean consumes them. -/
@[instance_reducible] def cmraData : CMRAData (InvedProtocol P) where
  toHasOp := InvedProtocol.instHasOp
  pcore := InvedProtocol.pcore
  Valid := InvedProtocol.Valid
  ValidN _ := InvedProtocol.Valid
  op_ne.ne _ _ _ h := by rw [(h : _ = _)]
  pcore_ne h hcx := ⟨_, (h : _ = _) ▸ hcx, .rfl⟩
  validN_ne h hv := (h : _ = _) ▸ hv
  valid_iff_validN := (forall_const _).symm
  validN_lt h _ := h
  validN_op_left := valid_op_left'
  pcore_idem := pcore_idem'
  pcore_op_left := pcore_op_left'
  extend _ h := ⟨_, _, h, .rfl, .rfl⟩
  pcore_op_mono := pcore_op_mono'

/-- `guarding.internal.inved.inved_protocolR`. -/
instance instCMRA : CMRA (InvedProtocol P) := ORA.ofCMRAData InvedProtocol.cmraData

/-- The core of `InvedProtocol P` is total (`inved_protocol_pcore` always returns `some`).
Rocq does not record this, but iris-lean's `IsTotal`-indexed lemmas need it. -/
instance instIsTotal : IsTotal (InvedProtocol P) where
  total := pcore_eq_some

instance instORADiscrete : ORA.Discrete (InvedProtocol P) where
  discrete_valid := id
  discrete_ord h := h

/-- `guarding.internal.inved.inved_protocol_ucmra_mixin`. -/
@[instance_reducible] def ucmraData : UCMRAData (InvedProtocol P) where
  toHasUnit := InvedProtocol.instHasUnit
  unit_valid := trivial
  unit_left_id := rfl
  pcore_unit := rfl

/-- `guarding.internal.inved.inved_protocolUR`. -/
instance instUCMRA : UCMRA (InvedProtocol P) := UORA.ofUCMRAData InvedProtocol.ucmraData

end InvedProtocol

end VerusBelt.Guarding.Internal
