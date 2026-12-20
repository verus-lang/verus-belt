/-
Port of `src/guarding/lib/fractional.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard
public import VerusBelt.Guarding.Guard.Laws
public import VerusBelt.Guarding.StorageProtocol.Protocol

@[expose] public section

/-!
# `guarding.lib.fractional`

A *fractional* storage protocol: the protocol algebra is `Frac = Option Qp` (positive
rationals under addition, plus a unit), the base ("storage") algebra is `Nat`, a protocol
state `Some q` is legal exactly when `q` is an integer (`isInt`), and a legal state `q`
governs `⌈q⌉` copies of a proposition `Q` (`family Q n = Q ∗ … ∗ Q`, `n` times).
Instantiating `StorageMixinII (Option Qp) Nat` then yields `stoFrac` / `ownFrac` with
allocation, deposit, withdraw, guard and halving rules.

## This file is unrelated to `Iris/BI/Lib/Fractional.lean`

iris-lean's `Iris/BI/Lib/Fractional.lean` is its port of **Iris's own**
`iris/bi/lib/fractional.v`, which defines the `Fractional Φ` / `AsFractional P Φ q`
typeclasses for predicates `Φ : Qp → PROP`. That is a completely different development
from `guarding/lib/fractional.v`, which builds a Qp-indexed *storage protocol*. All the
`fractional_*` entries in `porting_map.txt` (`fractional_sep`, `fractional_half`,
`fractional_split`, …) belong to the Iris file. **Nothing here is re-exported from it.**
The name match is a coincidence.

## Representation notes / deviations from the Rocq source

* **Rationals.** Rocq uses `Q` (unreduced rationals, compared with `==`) and `Qc`
  (canonical rationals, compared with `=`), with `Qp_to_Qc : Qp → Qc` and
  `inject_Z : Z → Q`. Lean's `Rat` is *always* canonical, so `Qc` and `Q` coincide,
  `==` becomes `=`, and the whole `Qred` / `Q2Qc` / `Qc_decomp` / `Qreduction.Qred_correct`
  plumbing of the Rocq proofs disappears. `Qp_to_Qc q` is just `q.val : Rat` (iris-lean's
  `Qp` is `{ q : Rat // 0 < q }`, see `Iris/Algebra/Frac.lean`), `inject_Z z` is the
  `Int → Rat` coercion, and `Qceiling` is `Rat.ceil`. Consequently
  `Qceiling_plus_1` is literally Lean core's `Rat.ceil_add_one`, `Qle_ceiling` is
  `Rat.le_ceil`, `Qceiling_lt` is `Rat.ceil_lt` and `Qceiling_Z` is `Rat.ceil_intCast`;
  the ported lemmas below are kept only for the name correspondence.
* **`Valid Qp` differs from Rocq.** The Rocq file installs
  `Local Instance frac_valid_instance : Valid Qp := λ x, True`, whereas iris-lean's
  `CMRA Qp` (`Iris.instCMRAQp`) has `✓ x ↔ x.val ≤ 1`. Declaring a competing
  `HasValid Qp` instance would clash with it, so this port uses iris-lean's. That is
  sound here: `Valid Qp` is consumed only through
  `StorageMixinII.protocol_valid_op_left_ii : ✓ (x • y) → ✓ x` on `P = Option Qp`, which
  holds for iris-lean's predicate too (`x.val + y.val ≤ 1 → x.val ≤ 1`), and
  `InvedProtocol`'s own validity is defined from `pinv` alone
  (`InvedProtocol.Valid`, `InvedProtocol.valid_op_left'` even `omit`s `HasValid P`), so
  nothing downstream observes the difference. **The one visible consequence is that
  `✓ (Some q : Option Qp)` now means `q.val ≤ 1` rather than `True`; no lemma in this file
  or in `protocol.v` depends on that.**
* **`PCore (Option Qp)` differs from Rocq.** `guarding/lib/fractional.v` installs
  `Instance option_pcore {T} : PCore (option T) := λ t , None`, shadowing Iris's own
  `option_pcore_instance` (`λ ma, Some (ma ≫= pcore)`). iris-lean only has the latter
  (`Iris.Option.raHasPCore`, `pcore x = some (x.bind pcore)`), so this port uses it. Both
  `StorageMixinII` core laws still go through, because `pcore` on `Qp` is `none`, hence
  `pcore (x : Option Qp) = some none` for every `x`, and `none • x = x`, `none ≼ none`.
* **`Op`/`Valid`/`Unit` on `Option Qp` agree exactly.** Rocq's `option_op`, `option_valid`
  and `option_unit` are pointwise identical to `Iris.Option.raHasOp`,
  `Iris.Option.raHasValid` and `Iris.ucmraOption`'s `unit = none` (checked against
  `src/iris/iris/algebra/cmra.v:1388-1398,1493`, which the Rocq file duplicates).
* **The `Nat` algebra comes from `Iris.CommMonoidLike`.** iris-lean `#rocq_ignore`s
  `nat_ra_mixin`, `nat_op_instance`, `nat_pcore_instance`, `nat_valid_instance` and
  `nat_unit_instance` with "Use the (ℕ, +) Constant Core CMRA", i.e. the **scoped**
  instances of `Iris.CommMonoidLike` in `Iris/Algebra/Numbers.lean`
  (`op = (+)`, `pcore _ = some 0`, `Valid _ = True`, `unit = 0`). This file therefore does
  `open scoped Iris.CommMonoidLike`, and **any downstream file that wants to state
  something about this protocol must do the same**, otherwise `CMRA Nat` cannot be
  synthesised. Rocq's `nat_pcore_instance := λ _, None` differs from the Constant Core's
  `λ _, Some 0`; as with `Option`, both satisfy `StorageMixinII`'s two core laws
  (`0 • x = x` and `pcore` monotonicity between `some 0`s).
* **`≡` is `=`.** All of the Rocq file's `Equiv`/`Equivalence`/`Proper` plumbing
  (`option_equiv`, `frac_equiv_instance`, `frac_equivalence_instance`,
  `option_equivalence_instance`, `nat_equiv_instance`, and the two `Proper` fields of
  `StorageMixinII`) is vacuous under iris-lean's Leibniz OFE; see the individual notes.
* **`wfPropMap` has two conjuncts, not three.** `protocol.v`'s `wf_prop_map` drops its
  `Proper` conjunct in the Lean port, so `wf_prop_map_family` proves `⟨f_unit, f_op⟩`.
* **`sp_logicΣ` / `subG_frac_logicΣ` have no counterpart** (iris-lean `#rocq_ignore`s
  `subG`, "Superseded by `ElemG`"), exactly as for `protocol.v`'s `sp_logicΣ`.
* **`γ : Pos`.** Following `protocol.v`'s Lean port, `spSto`/`spOwn` take the invariant
  index `γ : Pos` and use `γ.toNat` as the ghost name; Rocq's `{[γ]}` is `({γ} : CoPset)`.

## Correspondence table

| Rocq (`guarding.lib.fractional`)       | Lean                                               |
| -------------------------------------- | -------------------------------------------------- |
| `frac`                                   | `Frac` (`= Option Qp`)                              |
| `is_int`, `frac_inv`                     | `isInt`, `fracInv`                                  |
| `ceil_ge_1`                              | `ceil_ge_1`                                         |
| `option_op`, `option_valid`              | `Iris.Option.raHasOp`, `Iris.Option.raHasValid`     |
| `option_unit`, `option_pcore`            | `Iris.ucmraOption`, `Iris.Option.raHasPCore`        |
| `option_equiv`, `option_ra_mixin`        | `Iris.cmraOption` (Leibniz OFE; see notes)          |
| `frac_*_instance`, `frac_ra_mixin`       | `Iris.instCMRAQp`                                   |
| `nat_*_instance`, `nat_ra_mixin`         | `Iris.CommMonoidLike` scoped instances              |
| `frac_interp_instance`                   | `fracInterp`                                        |
| `frac_storage_mixin_ii`                  | `fracStorageMixinII`                                |
| `sep_pow`, `sep_pow_additive`            | `sepPow`, `sepPow_additive`                         |
| `family`, `wf_prop_map_family`           | `family`, `wfPropMap_family`                        |
| `q_le_add_1`, `q_lt_add_1`, `injz_p1`    | `q_le_add_1`, `q_lt_add_1`, `injz_p1`               |
| `Qceiling_plus_1`                        | `Qceiling_plus_1` (= `Rat.ceil_add_one`)            |
| `is_int_plus_1`, `is_int_minus_1`, `is_int_1` | `isInt_plus_1`, `isInt_minus_1`, `isInt_one`   |
| `Z_to_nat_plus_1`, `Qceiling_qp_ge_0`    | `Z_to_nat_plus_1`, `Qceiling_qp_ge_0`               |
| `nat_ge_to_exists`, `nat_ceil_ge_1`      | `nat_ge_to_exists`, `nat_ceil_ge_1`                 |
| `to_nat_add_1`                           | `to_nat_add_1`                                      |
| `frac_logicG`                            | `FracLogicG`                                        |
| `sto_frac`, `own_frac`, `half`           | `stoFrac`, `ownFrac`, `half`                        |
| `frac_alloc`, `frac_deposit`, `frac_join`| `frac_alloc`, `frac_deposit`, `frac_join`           |
| `frac_withdraw`, `frac_guard`            | `frac_withdraw`, `frac_guard`                       |
| `frac_alloc2`, `frac_split_in_half'`     | `frac_alloc2`, `frac_split_in_half'`                |
| `frac_split_in_half`                     | `frac_split_in_half`                                |
| `frac_split_guard_in_half`               | `frac_split_guard_in_half`                          |
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI Iris.ORA OFE
open VerusBelt.Guarding VerusBelt.Guarding.Internal VerusBelt.Guarding.StorageProtocol

/-! ## The protocol algebra `Frac = Option Qp` -/

/-- `fractional.v`'s `frac`:

```coq
Definition frac := option Qp.
```

An `abbrev` so that iris-lean's `Option` camera instances apply transparently. -/
abbrev Frac := Option Qp

/-- `fractional.v`'s `is_int`:

```coq
Definition is_int (q: Qp) := inject_Z (Qceiling (Qp_to_Qc q)) == Qp_to_Qc q.
```

`Qp_to_Qc q` is `q.val : Rat`, `Qceiling` is `Rat.ceil`, `inject_Z` is the `Int → Rat`
coercion, and `==` is `=` because Lean's `Rat` is canonical. -/
def isInt (q : Qp) : Prop := ((q.val.ceil : Int) : Rat) = q.val

/-- `fractional.v`'s `frac_inv`:

```coq
Global Instance frac_inv : SPInv frac := λ t , match t with
  | None => True
  | Some q => is_int q
end.
``` -/
instance fracInv : SPInv Frac where
  sp_inv t := match t with
    | none => True
    | some q => isInt q

/-- `fractional.v`'s `ceil_ge_1`:
`(Qceiling (Qp_to_Qc q) >= 1)%Z`. -/
theorem ceil_ge_1 (q : Qp) : 1 ≤ q.val.ceil := by
  have h : (0 : Int) < q.val.ceil := Rat.lt_ceil_iff.mpr (by exact_mod_cast q.2)
  omega

/-!
### The `option` and `Qp` algebra instances

Rocq's

```coq
Instance option_unit {T}  : Unit (option T) := None.
Instance option_pcore {T} `{p: PCore T} : PCore (option T) := λ t , None.
Instance option_op {T} `{Op T} : Op (option T) := λ a b , …
Instance option_valid {T} `{Valid T} : Valid (option T) := λ a , …
Instance option_equiv {T} `{p: Equiv T} : Equiv (option T) := λ a b , …
Definition option_ra_mixin {T} … (m: RAMixin T) : RAMixin (option T).
Local Instance frac_valid_instance : Valid Qp := λ x, True.
Local Instance frac_pcore_instance : PCore Qp := λ _, None.
Local Instance frac_op_instance : Op Qp := λ x y, (x + y)%Qp.
Local Instance frac_equiv_instance : Equiv Qp := λ x y, x = y.
Local Instance frac_equivalence_instance : @Equivalence Qp (≡).
Local Instance option_equivalence_instance {T} … : @Equivalence (option T) (≡).
Definition frac_ra_mixin : RAMixin Qp.
Local Instance nat_valid_instance : Valid nat := λ x, True.
Local Instance nat_pcore_instance : PCore nat := λ _, None.
Local Instance nat_op_instance : Op nat := λ x y, (x + y)%nat.
Local Instance nat_equiv_instance : Equiv nat := λ x y, x = y.
Local Instance nat_unit_instance : Unit nat := 0%nat.
Definition nat_ra_mixin : RAMixin nat.
```

all duplicate structure iris-lean already has, and iris-lean explicitly `#rocq_ignore`s
most of these names (`frac_ra_mixin` → "Use CMRA instance"; the `nat_*` family → "Use the
(ℕ, +) Constant Core CMRA"; `option_unit_instance` → "Use UCMRA instance"). They are
therefore *not* redefined; see the module docstring for the two places where the Lean
instance is genuinely different from the Rocq one (`Valid Qp` and `PCore (Option _)`), and
`fracStorageMixinII` below for the proof that the differences do not matter.

`option_equiv`, `frac_equiv_instance`, `frac_equivalence_instance`,
`option_equivalence_instance` and `nat_equiv_instance` are all vacuous: iris-lean's OFE
equivalence *is* Lean equality (`OFE.eq_dist'`), so there is no setoid to install and
nothing to prove reflexive/symmetric/transitive.
-/

section FracAlgebra

local stepindex Nat

open scoped Iris.CommMonoidLike

/-- Rocq's `option_op`, defining equation 1. `Iris.Option.raHasOp` (`= optionOp`) is
exactly Iris's own `option_op_instance` (`src/iris/iris/algebra/cmra.v:1395`), which the
Rocq file duplicates. -/
theorem option_op_some_some {T : Type _} [HasOp T] (a b : T) :
    optionOp (some a) (some b) = some (HasOp.op a b) := rfl

/-- Rocq's `option_op`, defining equation 2. -/
theorem option_op_none_left {T : Type _} [HasOp T] (b : Option T) :
    optionOp none b = b := rfl

/-- Rocq's `option_op`, defining equation 3. -/
theorem option_op_none_right {T : Type _} [HasOp T] (a : Option T) :
    optionOp a none = a := by cases a <;> rfl

/-- Rocq's `option_valid`, defining equation 1 (`Iris.Option.raHasValid`). -/
theorem option_valid_some {T : Type _} [HasValid T] (a : T) :
    optionValid (some a) = (✓ a) := rfl

/-- Rocq's `option_valid`, defining equation 2. -/
theorem option_valid_none {T : Type _} [HasValid T] :
    optionValid (none : Option T) = True := rfl

/-- Rocq's `option_pcore` is `λ t, None`; iris-lean's `Iris.Option.raHasPCore` is instead
Iris's `option_pcore_instance`, `λ ma, Some (ma ≫= pcore)`. **They differ** — see the
module docstring. Since `pcore` on `Qp` is `none`, both collapse to a constant on
`Option Qp`, which is why `fracStorageMixinII`'s core laws hold either way. -/
theorem option_pcore_eq {T : Type _} [HasPCore T] (a : Option T) :
    Iris.Option.raHasPCore.pcore a = some (a.bind HasPCore.pcore) := rfl

/-- Re-export of Rocq's `option_unit`: iris-lean's `Iris.ucmraOption` has `unit = none`. -/
theorem option_unit_eq {T : Type _} [ORA T] : (HasUnit.unit : Option T) = none := rfl

/-- Rocq's `frac_op_instance` (`λ x y, (x + y)%Qp`) agrees with iris-lean's `CMRA Qp`. -/
theorem frac_op_eq (x y : Qp) : x • y = x + y := rfl

/-- Rocq's `frac_valid_instance` is `λ x, True`; iris-lean's `CMRA Qp` instead has
`✓ x ↔ x.val ≤ 1`. **They differ** — see the module docstring for why nothing in this
development observes the difference. -/
theorem frac_valid_eq (x : Qp) : ✓ x ↔ x.val ≤ 1 := Iff.rfl

/-- Rocq's `frac_pcore_instance` (`λ _, None`) agrees with iris-lean's `CMRA Qp`. -/
theorem frac_pcore_eq (x : Qp) : HasPCore.pcore x = none := rfl

/-- Rocq's `nat_op_instance` (`λ x y, (x + y)%nat`) agrees with the (ℕ, +) Constant Core
CMRA. -/
theorem nat_op_eq (x y : Nat) : HasOp.op x y = x + y := rfl

/-- Rocq's `nat_pcore_instance` is `λ _, None`; the (ℕ, +) Constant Core CMRA instead has
`pcore _ = some 0`. **They differ**, but — exactly as for `Option` — both satisfy
`StorageMixinII`'s two core laws, since `0 • x = x` and `some 0 ≼ some 0`. -/
theorem nat_pcore_eq (x : Nat) : HasPCore.pcore x = some 0 := rfl

/-- Rocq's `nat_valid_instance` (`λ x, True`) agrees with the (ℕ, +) Constant Core CMRA. -/
theorem nat_valid_eq (x : Nat) : ✓ x := trivial

/-- Rocq's `nat_unit_instance` (`0%nat`) agrees with the (ℕ, +) Constant Core UCMRA. -/
theorem nat_unit_eq : (HasUnit.unit : Nat) = 0 := rfl

/-- `fractional.v`'s `frac_interp_instance`:

```coq
Local Instance frac_interp_instance : SPInterp (option Qp) nat := λ qopt ,
  match qopt with
  | None => 0%nat
  | Some q => Z.to_nat (Qceiling (Qp_to_Qc q))
  end.
``` -/
instance fracInterp : SPInterp Frac Nat where
  sp_interp qopt := match qopt with
    | none => 0
    | some q => q.val.ceil.toNat

/-- `fractional.v`'s `option_ra_mixin`:

```coq
Definition option_ra_mixin {T} `{Equiv T, PCore T, Op T, Valid T}
    {equ: @Equivalence T (≡)} (m: RAMixin T) : RAMixin (option T).
```

Rocq's `RAMixin` record is `#rocq_ignore`d by iris-lean, so there is nothing to build: the
generic construction "`RAMixin T → RAMixin (option T)`" is `Iris.cmraOption : ORA (Option α)`
(given `[ORA α]`), recorded here for the name correspondence. -/
@[instance_reducible] def option_ra_mixin (T : Type _) [ORA T] : ORA (Option T) := inferInstance

/-- `fractional.v`'s `frac_ra_mixin` (`RAMixin Qp`).

`porting_ignores.txt` records `frac_ra_mixin  Use CMRA instance`: the Lean counterpart is
`Iris.instCMRAQp`. -/
@[instance_reducible] def frac_ra_mixin : CMRA Qp := inferInstance

/-- `fractional.v`'s `nat_ra_mixin` (`RAMixin nat`).

`porting_ignores.txt` records `nat_ra_mixin  Use the (ℕ, +) Constant Core CMRA`: the Lean
counterpart is `Iris.CommMonoidLike.instCMRA` at `α := Nat`. -/
@[instance_reducible] def nat_ra_mixin : CMRA Nat := inferInstance

/-- `fractional.v`'s `frac_storage_mixin_ii`:

```coq
Global Instance frac_storage_mixin_ii : @StorageMixinII (option Qp) nat
    option_equiv option_pcore option_op option_valid _ _ _ _ _ _ _ _ _ _.
```

Every field is an instance of a generic ORA law, because `Option Qp` is a `UORA` and `Nat`
(Constant Core) is a `UCMRA`; `interp_val_ii` is trivial because `✓` on `Nat` is `True`.
The two Rocq/Lean instance mismatches noted in the module docstring (`Valid Qp` and
`PCore (Option _)`) are exactly what the `pcore` and `valid_op_left` fields would notice,
and both laws hold for iris-lean's choices. -/
instance fracStorageMixinII : StorageMixinII Frac Nat where
  protocol_pcore_op_left_ii := ORA.pcore_op_left
  protocol_pcore_mono_ii := ORA.pcore_mono
  protocol_valid_op_left_ii := ORA.valid_op_left
  base_pcore_op_left_ii := ORA.pcore_op_left
  base_pcore_mono_ii := ORA.pcore_mono
  base_valid_op_left_ii := ORA.valid_op_left
  protocol_unit_left_id_ii := ORA.unit_left_id
  base_unit_left_id_ii := ORA.unit_left_id
  interp_val_ii _ _ := trivial

end FracAlgebra

/-! ## `sep_pow` and the proposition family -/

section SepPow

local stepindex Nat

variable {GF : BundledGFunctors}

local bi (IProp GF)

/-- `fractional.v`'s `sep_pow`:

```coq
Fixpoint sep_pow {Σ} (n: nat) (P: iProp Σ) : iProp Σ :=
  match n with
    | 0%nat => (True)%I
    | S k => (bi_sep P (sep_pow k P))%I
  end.
``` -/
def sepPow (n : Nat) (P : IProp GF) : IProp GF :=
  match n with
  | 0 => iprop(True)
  | k + 1 => iprop(P ∗ sepPow k P)

@[simp] theorem sepPow_zero (P : IProp GF) : sepPow 0 P = iprop(True) := rfl

@[simp] theorem sepPow_succ (k : Nat) (P : IProp GF) :
    sepPow (k + 1) P = iprop(P ∗ sepPow k P) := rfl

/-- `fractional.v`'s `sep_pow_additive`:
`sep_pow (a + b) Q ≡ (sep_pow a Q ∗ sep_pow b Q)%I`.

Rocq's `≡` between `iProp Σ` terms is `⊣⊢`; in Lean it is additionally Leibniz equality,
recoverable with `BIBase.BiEntails.to_eq`. -/
theorem sepPow_additive (a b : Nat) (Q : IProp GF) :
    sepPow (a + b) Q ⊣⊢ iprop(sepPow a Q ∗ sepPow b Q) := by
  induction b with
  | zero => exact sep_true.symm
  | succ b ih =>
    show sepPow (a + b + 1) Q ⊣⊢ iprop(sepPow a Q ∗ iprop(Q ∗ sepPow b Q))
    refine .trans (sep_congr_right ih) ?_
    exact sep_left_comm

/-- `fractional.v`'s `family`:

```coq
Definition family {Σ} (Q: iProp Σ) (n: nat) : iProp Σ := sep_pow n Q.
``` -/
def family (Q : IProp GF) (n : Nat) : IProp GF := sepPow n Q

section WfFamily

open scoped Iris.CommMonoidLike

/-- `fractional.v`'s `wf_prop_map_family`: `wf_prop_map (family Q)`.

Rocq proves three conjuncts; the Lean `wfPropMap` has only two (the `Proper` one is
vacuous under the Leibniz OFE), so the `Proper` step disappears. -/
theorem wfPropMap_family (Q : IProp GF) : wfPropMap (family Q) := by
  refine ⟨rfl, fun a b _ => ?_⟩
  exact (sepPow_additive a b Q).to_eq

end WfFamily

end SepPow

/-! ## Pure arithmetic about `Rat.ceil` -/

/-- `fractional.v`'s `q_le_add_1`: `Qle a b → Qle (a + 1) (b + 1)`. -/
theorem q_le_add_1 (a b : Rat) (is_le : a ≤ b) : a + 1 ≤ b + 1 := by
  grind

/-- `fractional.v`'s `q_lt_add_1`: `Qlt a b → Qlt (a + 1) (b + 1)`. -/
theorem q_lt_add_1 (a b : Rat) (is_le : a < b) : a + 1 < b + 1 := by
  grind

/-- `fractional.v`'s `injz_p1`: `inject_Z z + 1 == inject_Z (z + 1)`.

Lean's `Rat` is canonical, so Rocq's `==` is `=`. -/
theorem injz_p1 (z : Int) : ((z : Rat)) + 1 = ((z + 1 : Int) : Rat) := by
  push_cast
  rfl

/-- `fractional.v`'s `Qceiling_plus_1`: `Qceiling (q + 1) = Qceiling q + 1`.

This is Lean core's `Rat.ceil_add_one`; the Rocq file's eight-line proof from
`Qle_ceiling` / `Qceiling_lt` is unnecessary. -/
theorem Qceiling_plus_1 (q : Rat) : (q + 1).ceil = q.ceil + 1 := Rat.ceil_add_one

/-- `fractional.v`'s `is_int_1`: `is_int (1%Qp)`. -/
theorem isInt_one : isInt (1 : Qp) := by
  show ((((1 : Qp).val).ceil : Int) : Rat) = ((1 : Qp).val)
  rw [Qp.val_one]
  show (((1 : Rat).ceil : Int) : Rat) = (1 : Rat)
  rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl, Rat.ceil_intCast]

/-- `fractional.v`'s `Z_to_nat_plus_1`: `Z.ge x 0 → Z.to_nat (x + 1) = Z.to_nat x + 1`. -/
theorem Z_to_nat_plus_1 (x : Int) (x_ge_0 : x ≥ 0) : (x + 1).toNat = x.toNat + 1 := by
  omega

/-- `fractional.v`'s `Qceiling_qp_ge_0`: `Z.ge (Qceiling (Qp_to_Qc q)) 0`. -/
theorem Qceiling_qp_ge_0 (q : Qp) : q.val.ceil ≥ 0 := by
  have := ceil_ge_1 q
  omega

/-- `fractional.v`'s `nat_ge_to_exists`: `x ≥ a → ∃ z : nat, x = a + z`. -/
theorem nat_ge_to_exists (x a : Nat) (h : x ≥ a) : ∃ z : Nat, x = a + z :=
  ⟨x - a, by omega⟩

/-- `fractional.v`'s `nat_ceil_ge_1`: `Z.to_nat (Qceiling (Qp_to_Qc q)) >= 1`. -/
theorem nat_ceil_ge_1 (q : Qp) : q.val.ceil.toNat ≥ 1 := by
  have := ceil_ge_1 q
  omega

/-- The `Qp`-level bridge behind `is_int_plus_1` / `is_int_minus_1` / `to_nat_add_1`:
`Qceiling (Qp_to_Qc (1 + q)) = Qceiling (Qp_to_Qc q) + 1`.

In Rocq this is spelled out three times (`fractional.v:212-235`, `242-281`, `310-325`) via
`Qp.to_Qc_inj_add` and `Qreduction.Qred_correct`; in Lean `(1 + q).val = 1 + q.val` holds
by `rfl`, so it is one `rw` away from `Rat.ceil_add_one`. -/
theorem ceil_one_add (q : Qp) : ((1 : Qp) + q).val.ceil = q.val.ceil + 1 := by
  show ((1 : Rat) + q.val).ceil = q.val.ceil + 1
  rw [Rat.add_comm]
  exact Rat.ceil_add_one

/-- `fractional.v`'s `is_int_plus_1`: `is_int q → is_int (1%Qp + q)`. -/
theorem isInt_plus_1 (q : Qp) (q_is_int : isInt q) : isInt ((1 : Qp) + q) := by
  show ((((1 : Qp) + q).val.ceil : Int) : Rat) = ((1 : Qp) + q).val
  rw [ceil_one_add]
  show (((q.val.ceil + 1 : Int)) : Rat) = (1 : Rat) + q.val
  rw [← injz_p1, (q_is_int : ((q.val.ceil : Int) : Rat) = q.val)]
  exact Rat.add_comm _ _

/-- `fractional.v`'s `is_int_minus_1`: `is_int (1 + q) → is_int q`. -/
theorem isInt_minus_1 (q : Qp) (q_p1_is_int : isInt ((1 : Qp) + q)) : isInt q := by
  have h : (((((1 : Qp) + q).val.ceil : Int)) : Rat) = ((1 : Qp) + q).val := q_p1_is_int
  rw [ceil_one_add] at h
  show ((q.val.ceil : Int) : Rat) = q.val
  have h2 : (((q.val.ceil + 1 : Int)) : Rat) = (1 : Rat) + q.val := h
  rw [← injz_p1] at h2
  grind

/-- `fractional.v`'s `to_nat_add_1`:
`Z.to_nat (Qceiling (Qp_to_Qc q)) + 1 = Z.to_nat (Qceiling (Qp_to_Qc (1 + q)))`. -/
theorem to_nat_add_1 (q : Qp) :
    q.val.ceil.toNat + 1 = ((1 : Qp) + q).val.ceil.toNat := by
  rw [ceil_one_add, Z_to_nat_plus_1 _ (Qceiling_qp_ge_0 q)]

/-! ## The fractional storage logic -/

section Frac

local stepindex Nat

open scoped Iris.CommMonoidLike

/-- `fractional.v`'s `frac_logicG` (and, vacuously, `frac_logicΣ` / `subG_frac_logicΣ`).

```coq
Class frac_logicG Σ := {
  #[local] frac_sp_inG :: sp_logicG (storage_mixin_from_ii frac_storage_mixin_ii) Σ
}.
Definition frac_logicΣ : gFunctors := #[ sp_logicΣ (storage_mixin_from_ii frac_storage_mixin_ii) ].
Global Instance subG_frac_logicΣ {Σ} : subG frac_logicΣ Σ → frac_logicG Σ.
```

As with `protocol.v`'s `sp_logicG`, iris-lean `#rocq_ignore`s `subG` ("Superseded by
`ElemG`"), so `frac_logicΣ` and `subG_frac_logicΣ` have no counterpart: a client simply
supplies `[ElemG GF (AuthCF (InvedProtocol Frac))]`. This is an `abbrev` rather than a
one-field `class` so that the single field *is* the instance, matching Rocq's `::`. -/
abbrev FracLogicG (GF : BundledGFunctors) := ElemG GF (AuthCF (InvedProtocol Frac))

variable {GF : BundledGFunctors} [FracLogicG GF]
variable {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- `fractional.v`'s `sto_frac`:

```coq
Definition sto_frac (γ: gname) (Q: iProp Σ) := sp_sto (sp_i := frac_sp_inG) γ (family Q).
``` -/
def stoFrac (γ : Pos) (Q : IProp GF) : IProp GF := spSto (P := Frac) γ (family Q)

/-- `fractional.v`'s `own_frac`:

```coq
Definition own_frac (γ: gname) (qp: Qp) := sp_own (sp_i := frac_sp_inG) γ (Some qp).
``` -/
def ownFrac (γ : Pos) (qp : Qp) : IProp GF := spOwn γ (some qp : Frac)

/-- `stoFrac` is persistent. Rocq gets this for free from `protocol.v`'s `pers_sto`
(`sto_frac` is a transparent `Definition`); in Lean `stoFrac` is a `def` that instance
search does not see through, so the instance has to be restated. -/
instance pers_stoFrac (γ : Pos) (Q : IProp GF) : Persistent (stoFrac γ Q) := by
  unfold stoFrac
  infer_instance

omit [FracLogicG GF] in
/-- `family R 1` is `R ∗ True`, hence `R`. The Rocq proofs inline this as a `setoid_rewrite`
of a locally asserted `R ⊣⊢ family R 1`. -/
theorem family_one (R : IProp GF) : family R 1 = R :=
  (sep_true (P := R)).to_eq

/-! ### SP-Alloc for fractions -/

/-- `fractional.v`'s `frac_alloc`. -/
theorem frac_alloc (N : Namespace) (E : CoPset) (Q : IProp GF) :
    ⊢ |={E}=> ∃ γ : Pos, stoFrac γ Q ∗ ⌜γ ∈ (↑N : CoPset)⌝ := by
  have hpi : sp_rel (none : Frac) (0 : Nat) := ⟨trivial, rfl⟩
  have h := sp_alloc_ns (B := Nat) (none : Frac) (0 : Nat) (family Q) E N hpi
    (wfPropMap_family Q)
  unfold stoFrac
  refine ((true_intro (P := (emp : IProp GF))).trans (wand_entails h)).trans
    (fupd_mono (exists_mono fun γ => ?_))
  exact (sep_mono_right sep_elim_left).trans sep_comm.mp

/-! ### SP-Deposit / SP-Withdraw / SP-Guard for fractions -/

/-- `fractional.v`'s `frac_deposit`. -/
theorem frac_deposit (R : IProp GF) (γ : Pos) :
    stoFrac γ R ⊢ R ={({γ} : CoPset)}=∗ ownFrac γ 1 := by
  have hd : storageProtocolDeposit (B := Nat) (none : Frac) (some 1 : Frac) 1 := by
    rw [eq_storage_protocol_deposit_ii]
    intro q hq
    cases q with
    | none => exact ⟨isInt_one, trivial, rfl⟩
    | some q => exact ⟨isInt_plus_1 q hq, trivial, to_nat_add_1 q⟩
  have h := sp_deposit (B := Nat) (none : Frac) (some 1 : Frac) 1 γ (family R) hd
  rw [family_one] at h
  unfold stoFrac ownFrac
  refine BI.wand_intro ?_
  refine (sep_mono_left BI.persistent_sep_dup.mp).trans (sep_assoc.mp.trans ?_)
  refine (sep_mono_right (sep_mono (sp_own_unit (B := Nat) γ (family R)) later_intro)).trans ?_
  exact (sep_mono_left h).trans wand_elim_left

/-- `fractional.v`'s `frac_join`. -/
theorem frac_join (q1 q2 : Qp) (γ : Pos) :
    iprop(ownFrac γ q1 ∗ ownFrac γ q2) ⊣⊢ ownFrac γ (q1 + q2) := by
  unfold ownFrac
  have h : (some (q1 + q2) : Frac) = (some q1 : Frac) • (some q2 : Frac) := rfl
  rw [h]
  exact (sp_own_op (B := Nat) (some q1 : Frac) (some q2 : Frac) γ).symm

/-- `fractional.v`'s `frac_withdraw`. -/
theorem frac_withdraw (R : IProp GF) (γ : Pos) :
    stoFrac γ R ⊢ ownFrac γ 1 ={({γ} : CoPset)}=∗ iprop(▷ R) := by
  have hw : storageProtocolWithdraw (B := Nat) (some 1 : Frac) (none : Frac) 1 := by
    rw [eq_storage_protocol_withdraw_ii]
    intro q hq
    cases q with
    | none => exact ⟨trivial, rfl⟩
    | some q => exact ⟨isInt_minus_1 q hq, (to_nat_add_1 q).symm⟩
  have h := sp_withdraw (B := Nat) (some 1 : Frac) (none : Frac) 1 γ (family R) hw
  rw [family_one] at h
  exact h.trans (wand_mono_right (fupd_mono sep_elim_right))

/-- `fractional.v`'s `frac_guard`. -/
theorem frac_guard (R : IProp GF) (γ : Pos) (q : Qp) :
    stoFrac γ R ⊢ (ownFrac γ q &&{({γ} : CoPset)}&&> iprop(▷ R)) := by
  have hg : storageProtocolGuards (B := Nat) (some q : Frac) 1 := by
    rw [eq_storage_protocol_guards_ii]
    intro q0 _
    refine nat_ge_to_exists _ 1 ?_
    cases q0 with
    | none => exact nat_ceil_ge_1 q
    | some q0 => exact nat_ceil_ge_1 (q + q0)
  have h := sp_guard (B := Nat) (some q : Frac) 1 γ ({γ} : CoPset) (family R) hg
    (Std.LawfulSet.mem_singleton.mpr rfl)
  rw [family_one] at h
  exact h

/-! ### Allocating a full fraction, and halving -/

/-- `fractional.v`'s `frac_alloc2`. -/
theorem frac_alloc2 (N : Namespace) (R : IProp GF) (E : CoPset)
    (HE : (↑N : CoPset) ⊆ E) :
    R ⊢ |={E}=> iprop(∃ γ : Pos, ownFrac γ 1
      ∗ □ (ownFrac γ 1 ={(↑N : CoPset)}=∗ iprop(▷ R))
      ∗ (∀ q : Qp, ownFrac γ q &&{(↑N : CoPset)}&&> iprop(▷ R))) := by
  iintro HP
  imod frac_alloc N E R with ⟨%γ, #sto, %Hns⟩
  have hsub : ({γ} : CoPset) ⊆ (↑N : CoPset) :=
    fun _ hx => (Std.LawfulSet.mem_singleton.mp hx) ▸ Hns
  imod Iris.fupd_mask_subseteq (fun x hx => HE x (hsub x hx)) with Hb
  imod frac_deposit R γ $$ sto HP with H1
  imod Hb
  imodintro
  iexists γ
  isplitl [H1]
  · iexact H1
  · isplitl []
    · imodintro
      iintro Ho1
      iapply Iris.fupd_mask_mono (E1 := ({γ} : CoPset)) hsub
      iapply frac_withdraw R γ
      · iexact sto
      · iexact Ho1
    · iintro %q
      iapply guards_weaken_mask ({γ} : CoPset) (↑N : CoPset) (ownFrac γ q) iprop(▷ R) 0 hsub
      iapply frac_guard R γ q
      iexact sto

/-- `fractional.v`'s `half`:

```coq
Definition half γ := own_frac γ (1 / 2)%Qp.
``` -/
def half (γ : Pos) : IProp GF := ownFrac γ (Qp.half 1)

/-- `fractional.v`'s `frac_split_in_half'`. -/
theorem frac_split_in_half' (N : Namespace) (R : IProp GF) (E : CoPset)
    (HE : (↑N : CoPset) ⊆ E) :
    R ⊢ |={E}=> iprop(∃ γ : Pos, half γ ∗ half γ
      ∗ (half γ &&{(↑N : CoPset)}&&> iprop(▷ R))
      ∗ □ (half γ -∗ half γ ={(↑N : CoPset)}=∗ iprop(▷ R))) := by
  iintro HP
  imod frac_alloc2 N R E HE $$ HP with ⟨%γ, F, #back, G⟩
  have hsplit : ownFrac (GF := GF) γ 1 ⊣⊢ iprop(half γ ∗ half γ) := by
    show _ ⊣⊢ iprop(ownFrac γ (Qp.half 1) ∗ ownFrac γ (Qp.half 1))
    have h := (frac_join (GF := GF) (Qp.half 1) (Qp.half 1) γ).symm
    rwa [Qp.half_add_half] at h
  icases hsplit.mp $$ F with ⟨F1, F2⟩
  imodintro
  iexists γ
  isplitl [F1]
  · iexact F1
  · isplitl [F2]
    · iexact F2
    · isplitl [G]
      · unfold half
        ihave G2 := G $$ %(Qp.half 1)
        iexact G2
      · imodintro
        iintro Fa Fb
        ihave Fc : ownFrac (GF := GF) γ 1 $$ [Fa Fb]
        · iapply hsplit.mpr
          isplitl [Fa]
          · iexact Fa
          · iexact Fb
        iapply back $$ Fc

/-- `fractional.v`'s `frac_split_in_half`. -/
theorem frac_split_in_half (N : Namespace) (R : IProp GF) (E : CoPset) [BI.Timeless R]
    (HE : (↑N : CoPset) ⊆ E) :
    R ⊢ |={E}=> iprop(∃ γ : Pos, half γ ∗ half γ
      ∗ (half γ &&{(↑N : CoPset)}&&> R)
      ∗ □ (half γ -∗ half γ ={(↑N : CoPset)}=∗ R)) := by
  iintro HP
  imod frac_split_in_half' N R E HE $$ HP with ⟨%γ, A, B, #C, #D⟩
  imodintro
  iexists γ
  isplitl [A]
  · iexact A
  · isplitl [B]
    · iexact B
    · isplitl []
      · iapply guards_remove_later_rhs (half γ) R (↑N : CoPset)
        iexact C
      · imodintro
        iintro Ha Hb
        imod D $$ Ha Hb with HR
        imod HR with HR2
        imodintro
        iexact HR2

/-- `fractional.v`'s `frac_split_guard_in_half`. -/
theorem frac_split_guard_in_half (N : Namespace) (G R : IProp GF) (E : CoPset)
    [BI.Timeless G] (HE : (↑N : CoPset) ⊆ E) :
    ⊢ G -∗ (G &&{(↑N : CoPset)}&&> R) -∗ |={E}=> iprop(∃ γ : Pos, half γ ∗ half γ
      ∗ (half γ &&{(↑N : CoPset)}&&> R)
      ∗ □ (half γ -∗ half γ ={(↑N : CoPset)}=∗ G)) := by
  iintro HG #Hguard
  imod frac_split_in_half N G E HE $$ HG with ⟨%γ, H1, H2, #C, #D⟩
  imodintro
  iexists γ
  isplitl [H1]
  · iexact H1
  · isplitl [H2]
    · iexact H2
    · isplitl []
      · iapply guards_transitive (↑N : CoPset) (half γ) G R
        · iexact C
        · iexact Hguard
      · iexact D

end Frac

end VerusBelt.Guarding.Lib


