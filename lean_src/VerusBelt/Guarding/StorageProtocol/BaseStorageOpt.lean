/-
Port of `src/guarding/storage_protocol/base_storage_opt.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Guarding.StorageProtocol.Protocol

@[expose] public section

/-!
# `guarding.storage_protocol.base_storage_opt`

The simplest useful *base* (storage) resource algebra for a storage protocol: an option-like
three-element algebra `BaseOpt S` whose elements are "nothing stored" (`Empty`), "`s` is
stored" (`Full s`), and the invalid element `Fail`. Composition is partial: two `Full`s
collide into `Fail`, which is the only invalid element. This is the `B` of
`StorageMixin P B` for protocols that govern a single piece of storage, e.g.
`guarding.lib.rwlock`.

## Representation notes / deviations from the Rocq source

* **`base_opt_equiv` is not ported.** Rocq declares
  `Instance base_opt_equiv {S} : Equiv (BaseOpt S) := λ x y, x = y`, i.e. the discrete
  setoid. iris-lean's OFEs are Leibniz (`OFE.eq_dist'`), so `≡` *is* `=` and the instance
  carries no information; see the `PORTING.md` notes on Leibniz OFEs. Every Rocq `≡` in this
  file therefore becomes `=`.
* **`base_opt_ra_mixin`:** Rocq's `RAMixin` record has no Lean counterpart
  (`#rocq_ignore RAMixin`). Its `assoc`/`comm` fields live in `Iris.HasOp`, its
  `pcore_idemp` field in `Iris.HasPCore`, and its three `Proper` fields are vacuous under a
  Leibniz OFE. What is left is exactly the three laws that
  `StorageMixin`/`StorageMixinII` ask of the base algebra, and `base_opt_ra_mixin` below
  packages those as a conjunction so downstream `StorageMixinII` instances can cite it the
  way the Rocq ones do.
* `BaseOpt S` is deliberately **not** made a `CMRA`/`UCMRA`: `pcore` is constantly `none`,
  so `Unital.pcore_unit` (`pcore ε = some ε`) fails. That is also why the Rocq file proves
  only an `RAMixin` plus the two unit laws, and why `StorageMixin` spells
  `base_unit_left_id` out as a separate field instead of demanding a `ucmra`.

## Correspondence table

| Rocq (`guarding.storage_protocol.base_storage_opt`) | Lean                                 |
| --------------------------------------------------- | ------------------------------------ |
| `BaseOpt`, `Empty`, `Full`, `Fail`                    | `BaseOpt`, `BaseOpt.Empty`, `.Full`, `.Fail` |
| `base_opt_equiv`                                      | vacuous (Leibniz OFE); not ported    |
| `base_opt_pcore`                                      | `BaseOpt.instHasPCore`               |
| `base_opt_valid`                                      | `BaseOpt.instHasValid`               |
| `base_opt_op`                                         | `BaseOpt.op` / `BaseOpt.instHasOp`   |
| `base_opt_unit`                                       | `BaseOpt.instHasUnit`                |
| `base_opt_op_comm`, `base_opt_op_assoc`               | `base_opt_op_comm`, `base_opt_op_assoc` |
| `base_opt_valid_op_l`                                 | `base_opt_valid_op_l`                |
| `base_opt_unit_left_id`, `base_opt_unit_right_id`     | same names                           |
| `base_opt_ra_mixin`                                   | `base_opt_ra_mixin` (conjunction, see above) |
| `base_opt_prop_map`                                   | `baseOptPropMap`                     |
| `wf_prop_base_base_opt`                               | `wf_prop_base_base_opt`              |
-/

namespace VerusBelt.Guarding.StorageProtocol

open Iris Iris.BI Iris.ORA OFE

/-! ## The `BaseOpt` carrier -/

/-- `base_storage_opt.v`'s `BaseOpt`.

```coq
Inductive BaseOpt (S: Type) :=
  | Empty : BaseOpt S
  | Full : S -> BaseOpt S
  | Fail : BaseOpt S.
```

Note `BaseOpt.Empty` shadows Lean's `Empty` if the namespace is opened; keep it qualified. -/
inductive BaseOpt (S : Type _) where
  | Empty : BaseOpt S
  | Full : S → BaseOpt S
  | Fail : BaseOpt S

namespace BaseOpt

variable {S : Type _}

/-- `base_storage_opt.v`'s `base_opt_pcore`:

```coq
Global Instance base_opt_pcore {S} : PCore (BaseOpt S) | 0 := λ x , None.
```

(Rocq comment: "pcore doesn't matter".) `pcore_idem` is vacuous. -/
instance instHasPCore : HasPCore (BaseOpt S) where
  pcore _ := none
  pcore_idem h := by cases h

/-- `base_storage_opt.v`'s `base_opt_valid`:

```coq
Global Instance base_opt_valid {S} : Valid (BaseOpt S) | 0 :=
    λ x , match x with Empty => True | Full _ => True | Fail => False end.
``` -/
@[simp] protected def Valid : BaseOpt S → Prop
  | .Empty => True
  | .Full _ => True
  | .Fail => False

instance instHasValid : HasValid (BaseOpt S) where
  Valid := BaseOpt.Valid

/-- `base_storage_opt.v`'s `base_opt_op`:

```coq
Global Instance base_opt_op {S} : Op (BaseOpt S) | 0 := λ x y ,
  match x with
    | Empty => y
    | Full x => match y with Empty => Full x | Full _ => Fail | Fail => Fail end
    | Fail => Fail
  end.
``` -/
@[simp] protected def op : BaseOpt S → BaseOpt S → BaseOpt S
  | .Empty, y => y
  | .Full x, .Empty => .Full x
  | .Full _, .Full _ => .Fail
  | .Full _, .Fail => .Fail
  | .Fail, _ => .Fail

/-- The `Op`/`assoc`/`comm` bundle. Associativity and commutativity are fields of
iris-lean's `HasOp`, so Rocq's `base_opt_op_assoc` / `base_opt_op_comm` are discharged
here and re-exported below. -/
instance instHasOp : HasOp (BaseOpt S) where
  op := BaseOpt.op
  assoc {x y z} := by cases x <;> cases y <;> cases z <;> rfl
  comm {x y} := by cases x <;> cases y <;> rfl

/-- `base_storage_opt.v`'s `base_opt_unit`:

```coq
Global Instance base_opt_unit {S} : Unit (BaseOpt S) | 0 := Empty.
``` -/
instance instHasUnit : HasUnit (BaseOpt S) := ⟨.Empty⟩

@[simp] theorem unit_eq : (HasUnit.unit : BaseOpt S) = .Empty := rfl

end BaseOpt

/-! ## The algebraic laws -/

section Laws

variable {S : Type _}

/-- `base_storage_opt.v`'s `base_opt_op_comm`. -/
theorem base_opt_op_comm (a b : BaseOpt S) : a • b = b • a := Op.comm

/-- `base_storage_opt.v`'s `base_opt_op_assoc`. -/
theorem base_opt_op_assoc (a b c : BaseOpt S) : a • (b • c) = (a • b) • c := Op.assoc

/-- `base_storage_opt.v`'s `base_opt_valid_op_l`. -/
theorem base_opt_valid_op_l (a b : BaseOpt S) : ✓ (a • b) → ✓ a := by
  cases a <;> cases b <;> simp_all [HasValid.Valid, HasOp.op]

/-- `base_storage_opt.v`'s `base_opt_unit_left_id`. -/
theorem base_opt_unit_left_id (a : BaseOpt S) : (HasUnit.unit : BaseOpt S) • a = a := rfl

/-- `base_storage_opt.v`'s `base_opt_unit_right_id`. -/
theorem base_opt_unit_right_id (a : BaseOpt S) : a • (HasUnit.unit : BaseOpt S) = a := by
  cases a <;> rfl

/-- `base_storage_opt.v`'s `base_opt_ra_mixin`:

```coq
Definition base_opt_ra_mixin S : RAMixin (BaseOpt S).
```

Rocq's `RAMixin` has no Lean counterpart (see the module docstring); what survives are
exactly the three fields that `StorageMixin`/`StorageMixinII` require of the base algebra
(`base_pcore_op_left`, `base_pcore_mono`, `base_valid_op_left`), which this conjunction
packages. The first two are vacuous because `pcore` is constantly `none`; the third is
`base_opt_valid_op_l`. -/
theorem base_opt_ra_mixin (S : Type _) :
    (∀ {x cx : BaseOpt S}, HasPCore.pcore x = some cx → cx • x = x)
      ∧ (∀ {x y cx : BaseOpt S}, x ≼ y → HasPCore.pcore x = some cx →
          ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy)
      ∧ (∀ {x y : BaseOpt S}, ✓ (x • y) → ✓ x) :=
  ⟨(fun {_ _} h => nomatch h), (fun {_ _ _} _ h => nomatch h),
    (fun {x y} => base_opt_valid_op_l x y)⟩

end Laws

/-! ## The storage interpretation -/

section BaseOptMap

local stepindex Nat

variable {GF : BundledGFunctors} {S : Type _}

local bi (IProp GF)

/-- `base_storage_opt.v`'s `base_opt_prop_map`.

```coq
Definition base_opt_prop_map {Σ: gFunctors} {S} (s_map : S -> iProp Σ) :=
    λ (a: BaseOpt S) ,
      match a with Empty => (True)%I | Full s => s_map s | Fail => (False)%I end.
```

(Rocq comment on the `Fail` case: "doesn't actually matter".) -/
def baseOptPropMap (s_map : S → IProp GF) : BaseOpt S → IProp GF
  | .Empty => iprop(True)
  | .Full s => s_map s
  | .Fail => iprop(False)

/-- `base_storage_opt.v`'s `wf_prop_base_base_opt`.

```coq
Lemma wf_prop_base_base_opt {Σ: gFunctors} {S} (s_map : S -> iProp Σ)
    : wf_prop_map (base_opt_prop_map s_map).
```

Rocq's three-conjunct `wf_prop_map` has only two conjuncts in Lean (the `Proper` one is
vacuous), so the Rocq `split`/`typeclasses eauto` for properness disappears. -/
theorem wf_prop_base_base_opt (s_map : S → IProp GF) :
    wfPropMap (baseOptPropMap (GF := GF) s_map) := by
  refine ⟨rfl, ?_⟩
  rintro (_ | a | _) (_ | b | _) val
  -- `Empty • y`: `f y = True ∗ f y`
  · exact (true_sep (P := iprop(True))).symm.to_eq
  · exact (true_sep (P := s_map b)).symm.to_eq
  · exact (true_sep (P := (iprop(False) : IProp GF))).symm.to_eq
  -- `Full a • Empty`: `f (Full a) = f (Full a) ∗ True`
  · exact (sep_true (P := s_map a)).symm.to_eq
  -- `Full a • Full b = Fail` and the remaining `Fail` cases are invalid
  · exact absurd val (by simp [HasValid.Valid, HasOp.op])
  · exact absurd val (by simp [HasValid.Valid, HasOp.op])
  · exact absurd val (by simp [HasValid.Valid, HasOp.op])
  · exact absurd val (by simp [HasValid.Valid, HasOp.op])
  · exact absurd val (by simp [HasValid.Valid, HasOp.op])

end BaseOptMap

end VerusBelt.Guarding.StorageProtocol
