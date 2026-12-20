/-
Port of `src/guarding/storage_protocol/protocol.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Internal.Inved
public import VerusBelt.Guarding.Internal.AuthFragUtil
public import VerusBelt.Guarding.Internal.WSatUtil
public import VerusBelt.Guarding.FactoringProps
public import VerusBelt.Guarding.OwnAndOwnSep
public import VerusBelt.Guarding.OwnAnd
public import VerusBelt.Guarding.Guard
public import VerusBelt.Guarding.Guard.Laws

@[expose] public section

/-!
# `guarding.storage_protocol.protocol`

The *storage protocol* layer. A storage protocol is a pair of resource algebras `P`
("protocol") and `B` ("base" / storage) together with a relation `sp_rel : P → B → Prop`
saying which storage contents `b` a protocol state `p` is allowed to govern. From a
`StorageMixin P B` this file builds the camera `auth (inved_protocol P)`, allocates it
alongside an Iris invariant, and derives the storage-protocol rules SP-Guard, SP-Exchange,
SP-Deposit, SP-Withdraw, SP-Update, SP-Alloc, SP-Sep, SP-Unit, SP-Valid and SP-PointProp.

## Representation notes / deviations from the Rocq source

* **Ghost names are `Pos`, not `GName`.** Rocq's `gname` and the Iris invariant index are
  both `positive`, so `sp_sto γ f` writes `own γ …` and `ownI γ …` with literally the same
  `γ`. iris-lean has `GName = Nat` while invariant indices live in `Pos`, so this port
  takes `γ : Pos` and writes `iOwn γ.toNat …` alongside `ownI γ …`. That is exactly the
  convention of `VerusBelt.Guarding.Internal.ownI_alloc_and_simultaneous_own_alloc_ns`,
  which `sp_alloc_ns` consumes; `γ ∈ (E : CoPset)` also only typechecks at `Pos`. The
  convention is *not* enforced by the types — any other embedding silently breaks the
  correspondence with `wsat_util`.
* **iris-lean's OFEs are Leibniz** (`OFE.eq_dist' : x = y ↔ ∀ n, dist n x y`), so every
  Rocq `≡` becomes `=`. All of the Rocq file's `Proper`/`Equivalence` plumbing
  (`sp_rel_proper`, `base_ra_op_proper`, `base_ra_valid_proper`, `sm_interp_proper`,
  `sm_pinv_proper`, `inved_proper`, `valid_proper_base`) is therefore either vacuous or
  `congrArg`; see the notes at each one.
* **Rocq's `RAMixin` has no Lean counterpart** (`#rocq_ignore RAMixin`): its `assoc`/`comm`
  laws live in `Iris.HasOp`, its `pcore_idemp` law in `Iris.HasPCore`, and its three
  `Proper` laws are vacuous. `StorageMixin` / `StorageMixinII` therefore spell out the
  remaining laws of `RAMixin P` and `RAMixin B` as individual fields.
* **`SPRel`'s base type `B` is an `outParam`.** Rocq's `Local Instance sp_rel_pinv {P B}
  {ir : SPRel P B} : InternalPInv P` leaves `B` to be guessed by typeclass resolution; Lean
  rejects such an instance ("cannot find synthesization order") unless `B` is an output of
  `SPRel`. Each protocol has exactly one base algebra, so this is faithful. Likewise for
  `SPInterp`. A practical consequence worth knowing: `spOwn γ p` determines `P` from `p`
  and then `B` through the `outParam`, but `spSto γ f` determines only `B`, so uses of
  `spSto` generally need `(P := …)`.
* **`sp_logicΣ` / `subG_sp_logicΣ` have no counterpart.** iris-lean `#rocq_ignore`s `subG`
  ("Superseded by `ElemG`"), so Rocq's `sp_logicG storage_mixin Σ` is just the instance
  argument `[ElemG GF (AuthCF (InvedProtocol P))]`, recorded here as `SPLogicG`.

## Correspondence table

| Rocq (`guarding.storage_protocol.protocol`)   | Lean                                                 |
| --------------------------------------------- | ---------------------------------------------------- |
| `SPRel`, `SPInv`, `SPInterp`                    | `SPRel`, `SPInv`, `SPInterp`                          |
| `StorageMixin`, `StorageMixinII`                | `StorageMixin`, `StorageMixinII`                      |
| `wf_prop_map`                                   | `wfPropMap`                                           |
| `storage_protocol_guards`, …                    | `storageProtocolGuards`, …                            |
| `storage_protocol_guards_ii`, …                 | `storageProtocolGuardsII`, …                          |
| `sp_rel_of_ii`                                  | `spRelOfII`                                           |
| `sp_rel_pinv`                                   | `spRelPInv`                                           |
| `internal_protocol_mixin_storage_mixin`         | `internalProtocolMixin_of_storageMixin`               |
| `sp_logicG`                                     | `SPLogicG` (= `ElemG GF (AuthCF (InvedProtocol P))`)  |
| `sp_sto`, `sp_own`, `sp_own_eq`                 | `spSto`, `spOwn`, `spOwn_unseal`                      |
-/

namespace VerusBelt.Guarding.StorageProtocol

open Iris Iris.BI Iris.ORA OFE
open VerusBelt.Guarding VerusBelt.Guarding.Internal
open InvedProtocol (Nah Inved)

/-! ## The protocol interface classes -/

/-- `protocol.v`'s `SPRel`: which storage contents a protocol state may govern.

```coq
Class SPRel (P : Type) (B : Type) := sp_rel : P → B → Prop.
```

`B` is an `outParam`: see the module docstring. -/
class SPRel (P : Type _) (B : outParam (Type _)) where
  sp_rel : P → B → Prop

export SPRel (sp_rel)

/-- `protocol.v`'s `SPInv`: the "is a legal protocol state" predicate of a *functional*
storage protocol.

```coq
Class SPInv (P : Type) := sp_inv : P → Prop.
``` -/
class SPInv (P : Type _) where
  sp_inv : P → Prop

export SPInv (sp_inv)

/-- `protocol.v`'s `SPInterp`: the storage contents determined by a protocol state.

```coq
Class SPInterp (P : Type) (B : Type) := sp_interp : P → B.
``` -/
class SPInterp (P : Type _) (B : outParam (Type _)) where
  sp_interp : P → B

export SPInterp (sp_interp)

/-! ## `StorageMixin` -/

/-- `protocol.v`'s `StorageMixin`.

```coq
Class StorageMixin P B
    `{Equiv P, PCore P, Op P, Valid P, Unit P} {equ_p: @Equivalence P (≡)}
    `{Equiv B, PCore B, Op B, Valid B, Unit B, SPRel P B} {equ_b: @Equivalence B (≡)}
:= {
    protocol_ra_mixin: RAMixin P;        (* ignore valid *)
    base_ra_mixin: RAMixin B;            (* ignore core *)
    protocol_unit_left_id : LeftId equiv (ε : P) op;
    base_unit_left_id : LeftId equiv (ε : B) op;
    sp_rel_proper: Proper ((≡) ==> (≡) ==> (↔)) sp_rel;
    interp_val: ∀ (p: P) (b: B) , sp_rel p b → ✓ b;
}.
```

The two `RAMixin` records are spelled out field by field: `assoc`/`comm` are carried by
`Iris.HasOp`, `pcore_idemp` by `Iris.HasPCore`, and the three `Proper` fields of `RAMixin`
together with `sp_rel_proper` are vacuous because iris-lean's OFE equivalence is Lean
equality. -/
class StorageMixin (P B : Type _)
    [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [SPRel P B]
    [HasOp B] [HasPCore B] [HasValid B] [HasUnit B] : Prop where
  /-- `RAMixin.ra_pcore_l` for `P`. -/
  protocol_pcore_op_left {x cx : P} : HasPCore.pcore x = some cx → cx • x = x
  /-- `RAMixin.ra_pcore_mono` for `P`. -/
  protocol_pcore_mono {x y cx : P} : x ≼ y → HasPCore.pcore x = some cx →
    ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy
  /-- `RAMixin.ra_valid_op_l` for `P`. -/
  protocol_valid_op_left {x y : P} : ✓ (x • y) → ✓ x
  /-- `RAMixin.ra_pcore_l` for `B` (Rocq: "ignore core"). -/
  base_pcore_op_left {x cx : B} : HasPCore.pcore x = some cx → cx • x = x
  /-- `RAMixin.ra_pcore_mono` for `B` (Rocq: "ignore core"). -/
  base_pcore_mono {x y cx : B} : x ≼ y → HasPCore.pcore x = some cx →
    ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy
  /-- `RAMixin.ra_valid_op_l` for `B`. -/
  base_valid_op_left {x y : B} : ✓ (x • y) → ✓ x
  /-- `StorageMixin.protocol_unit_left_id`. -/
  protocol_unit_left_id {x : P} : (HasUnit.unit : P) • x = x
  /-- `StorageMixin.base_unit_left_id`. -/
  base_unit_left_id {x : B} : (HasUnit.unit : B) • x = x
  /-- `StorageMixin.interp_val`. -/
  interp_val (p : P) (b : B) : sp_rel p b → ✓ b

/-- `protocol.v`'s `StorageMixinII` — the "functional" presentation, in which a legal
protocol state `p` determines its storage contents as `sp_interp p`.

```coq
Class StorageMixinII P B
    `{Equiv P, PCore P, Op P, Valid P, Unit P} {equ_p: @Equivalence P (≡)}
    `{Equiv B, PCore B, Op B, Valid B, Unit B, SPInv P, SPInterp P B}
    {equ_b: @Equivalence B (≡)}
:= { protocol_ra_mixin_ii; base_ra_mixin_ii; protocol_unit_left_id_ii;
     base_unit_left_id_ii; sp_inv_proper_ii; sp_interp_proper_ii; interp_val_ii }.
```

`sp_inv_proper_ii` and `sp_interp_proper_ii` are vacuous in Lean (Leibniz OFE). -/
class StorageMixinII (P B : Type _)
    [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [SPInv P] [SPInterp P B]
    [HasOp B] [HasPCore B] [HasValid B] [HasUnit B] : Prop where
  /-- `RAMixin.ra_pcore_l` for `P`. -/
  protocol_pcore_op_left_ii {x cx : P} : HasPCore.pcore x = some cx → cx • x = x
  /-- `RAMixin.ra_pcore_mono` for `P`. -/
  protocol_pcore_mono_ii {x y cx : P} : x ≼ y → HasPCore.pcore x = some cx →
    ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy
  /-- `RAMixin.ra_valid_op_l` for `P`. -/
  protocol_valid_op_left_ii {x y : P} : ✓ (x • y) → ✓ x
  /-- `RAMixin.ra_pcore_l` for `B`. -/
  base_pcore_op_left_ii {x cx : B} : HasPCore.pcore x = some cx → cx • x = x
  /-- `RAMixin.ra_pcore_mono` for `B`. -/
  base_pcore_mono_ii {x y cx : B} : x ≼ y → HasPCore.pcore x = some cx →
    ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy
  /-- `RAMixin.ra_valid_op_l` for `B`. -/
  base_valid_op_left_ii {x y : B} : ✓ (x • y) → ✓ x
  /-- `StorageMixinII.protocol_unit_left_id_ii`. -/
  protocol_unit_left_id_ii {x : P} : (HasUnit.unit : P) • x = x
  /-- `StorageMixinII.base_unit_left_id_ii`. -/
  base_unit_left_id_ii {x : B} : (HasUnit.unit : B) • x = x
  /-- `StorageMixinII.interp_val_ii`. -/
  interp_val_ii (p : P) : sp_inv p → ✓ (sp_interp p : B)

/-! ## `wf_prop_map` -/

section PropMap

local stepindex Nat

variable {GF : BundledGFunctors}
variable {B : Type _} [HasOp B] [HasValid B] [HasUnit B]

local bi (IProp GF)

/-- `protocol.v`'s `wf_prop_map`.

```coq
Definition wf_prop_map (f: B → iProp Σ) :=
    Proper ((≡) ==> (≡)) f
    ∧ f ε ≡ (True)%I
    ∧ (∀ a b , ✓(a ⋅ b) → f (a ⋅ b) ≡ (f a ∗ f b) % I).
```

The `Proper` conjunct is dropped: `≡` on `B` is Lean equality and `≡` on `IProp GF` is Lean
equality (iris-lean's OFEs are Leibniz), so that conjunct is `congrArg` and carries no
information. The remaining two conjuncts use `=` for the same reason; convert a `⊣⊢` proof
with `BIBase.BiEntails.to_eq`. -/
def wfPropMap (f : B → IProp GF) : Prop :=
  f (HasUnit.unit : B) = iprop(True) ∧
  ∀ a b : B, ✓ (a • b) → f (a • b) = iprop(f a ∗ f b)

end PropMap

/-! ## The storage-protocol relations -/

section StorageRelations

variable {P B : Type _} [HasOp P] [SPRel P B] [HasOp B] [HasValid B]

/-- `protocol.v`'s `storage_protocol_guards`. -/
def storageProtocolGuards (p : P) (b : B) : Prop :=
  ∀ (q : P) (t : B), sp_rel (p • q) t → b ≼ t

/-- `protocol.v`'s `storage_protocol_exchange`. -/
def storageProtocolExchange (p1 p2 : P) (b1 b2 : B) : Prop :=
  ∀ (q : P) (t1 : B), sp_rel (p1 • q) t1 →
    ∃ t2, sp_rel (p2 • q) t2 ∧ ✓ (t1 • b1) ∧ t1 • b1 = t2 • b2

/-- `protocol.v`'s `storage_protocol_update`. -/
def storageProtocolUpdate (p1 p2 : P) : Prop :=
  ∀ (q : P) (t1 : B), sp_rel (p1 • q) t1 → sp_rel (p2 • q) t1

/-- `protocol.v`'s `storage_protocol_withdraw`. -/
def storageProtocolWithdraw (p1 p2 : P) (b2 : B) : Prop :=
  ∀ (q : P) (t1 : B), sp_rel (p1 • q) t1 → ∃ t2, sp_rel (p2 • q) t2 ∧ t1 = t2 • b2

/-- `protocol.v`'s `storage_protocol_deposit`. -/
def storageProtocolDeposit (p1 p2 : P) (b1 : B) : Prop :=
  ∀ (q : P) (t1 : B), sp_rel (p1 • q) t1 →
    ∃ t2, sp_rel (p2 • q) t2 ∧ ✓ (t1 • b1) ∧ t1 • b1 = t2

/-- `protocol.v`'s `storage_protocol_exchange_nondeterministic`. -/
def storageProtocolExchangeNondeterministic (p1 : P) (b1 : B)
    (output_ok : P → B → Prop) : Prop :=
  ∀ (q : P) (t1 : B), sp_rel (p1 • q) t1 →
    ∃ p2 b2 t2, output_ok p2 b2 ∧ sp_rel (p2 • q) t2 ∧ ✓ (t1 • b1) ∧ t1 • b1 = t2 • b2

end StorageRelations

/-! ## The storage-protocol relations, functional presentation -/

section StorageRelationsII

variable {P B : Type _} [HasOp P] [SPInv P] [SPInterp P B] [HasOp B] [HasValid B]

/-- `protocol.v`'s `storage_protocol_guards_ii`. -/
def storageProtocolGuardsII (p : P) (b : B) : Prop :=
  ∀ q : P, sp_inv (p • q) → b ≼ (sp_interp (p • q) : B)

/-- `protocol.v`'s `storage_protocol_exchange_ii`. -/
def storageProtocolExchangeII (p1 p2 : P) (b1 b2 : B) : Prop :=
  ∀ q : P, sp_inv (p1 • q) → sp_inv (p2 • q) ∧ ✓ ((sp_interp (p1 • q) : B) • b1)
    ∧ (sp_interp (p1 • q) : B) • b1 = (sp_interp (p2 • q) : B) • b2

/-- `protocol.v`'s `storage_protocol_update_ii`. -/
def storageProtocolUpdateII (p1 p2 : P) : Prop :=
  ∀ q : P, sp_inv (p1 • q) → sp_inv (p2 • q) ∧
    (sp_interp (p1 • q) : B) = (sp_interp (p2 • q) : B)

/-- `protocol.v`'s `storage_protocol_withdraw_ii`. -/
def storageProtocolWithdrawII (p1 p2 : P) (b2 : B) : Prop :=
  ∀ q : P, sp_inv (p1 • q) → sp_inv (p2 • q) ∧
    (sp_interp (p1 • q) : B) = (sp_interp (p2 • q) : B) • b2

/-- `protocol.v`'s `storage_protocol_deposit_ii`. -/
def storageProtocolDepositII (p1 p2 : P) (b1 : B) : Prop :=
  ∀ q : P, sp_inv (p1 • q) → sp_inv (p2 • q) ∧ ✓ ((sp_interp (p1 • q) : B) • b1)
    ∧ (sp_interp (p1 • q) : B) • b1 = (sp_interp (p2 • q) : B)

/-- `protocol.v`'s `storage_protocol_exchange_nondeterministic_ii`. -/
def storageProtocolExchangeNondeterministicII (p1 : P) (b1 : B)
    (output_ok : P → B → Prop) : Prop :=
  ∀ q : P, sp_inv (p1 • q) → ∃ p2 b2, output_ok p2 b2 ∧ sp_inv (p2 • q)
    ∧ ✓ ((sp_interp (p1 • q) : B) • b1)
    ∧ (sp_interp (p1 • q) : B) • b1 = (sp_interp (p2 • q) : B) • b2

end StorageRelationsII

/-! ## Relating the two presentations -/

/-- `protocol.v`'s `sp_rel_of_ii`.

```coq
Global Instance sp_rel_of_ii : SPRel P B := λ p b , sp_inv p ∧ sp_interp p ≡ b.
``` -/
instance spRelOfII (P B : Type _) [SPInv P] [SPInterp P B] : SPRel P B where
  sp_rel p b := sp_inv p ∧ (sp_interp p : B) = b

section StorageRelationsIILemmas

variable {P B : Type _} [HasOp P] [SPInv P] [SPInterp P B] [HasOp B] [HasValid B]

/-!
Rocq's `base_ra_op_proper` and `base_ra_valid_proper` (`protocol.v:157-175`) are
`Proper ((≡) ==> (≡) ==> (≡)) op` and `Proper ((≡) ==> (↔)) valid` on `B`. Both are vacuous
here — `≡` is Lean equality — so they are not ported; the Rocq proofs' `setoid_rewrite`s
become `rw`.
-/

omit [HasValid B] in
/-- `protocol.v`'s `eq_storage_protocol_guards_ii`. -/
theorem eq_storage_protocol_guards_ii (p : P) (b : B) :
    storageProtocolGuards p b ↔ storageProtocolGuardsII p b := by
  constructor
  · exact fun Q q spi => Q q _ ⟨spi, rfl⟩
  · rintro Q q t ⟨hi, rfl⟩
    exact Q q hi

/-- `protocol.v`'s `eq_storage_protocol_exchange_ii`. -/
theorem eq_storage_protocol_exchange_ii (p1 p2 : P) (b1 b2 : B) :
    storageProtocolExchange p1 p2 b1 b2 ↔ storageProtocolExchangeII p1 p2 b1 b2 := by
  constructor
  · intro Q q hspi
    obtain ⟨b, ⟨hbi, hbin⟩, hc1, hceq⟩ := Q q (sp_interp (p1 • q)) ⟨hspi, rfl⟩
    exact ⟨hbi, hc1, by rw [hbin]; exact hceq⟩
  · rintro Q q t1 ⟨hspi, rfl⟩
    obtain ⟨hspi2, hval, heq2⟩ := Q q hspi
    exact ⟨sp_interp (p2 • q), ⟨hspi2, rfl⟩, hval, heq2⟩

omit [HasOp B] [HasValid B] in
/-- `protocol.v`'s `eq_storage_protocol_update_ii`. -/
theorem eq_storage_protocol_update_ii (p1 p2 : P) :
    storageProtocolUpdate (B := B) p1 p2 ↔ storageProtocolUpdateII (B := B) p1 p2 := by
  constructor
  · intro Q q hspi
    obtain ⟨h1, h2⟩ := Q q (sp_interp (p1 • q)) ⟨hspi, rfl⟩
    exact ⟨h1, h2.symm⟩
  · rintro Q q t1 ⟨hspi, rfl⟩
    obtain ⟨hspi2, heq2⟩ := Q q hspi
    exact ⟨hspi2, heq2.symm⟩

omit [HasValid B] in
/-- `protocol.v`'s `eq_storage_protocol_withdraw_ii`. -/
theorem eq_storage_protocol_withdraw_ii (p1 p2 : P) (b2 : B) :
    storageProtocolWithdraw p1 p2 b2 ↔ storageProtocolWithdrawII p1 p2 b2 := by
  constructor
  · intro Q q hspi
    obtain ⟨b, ⟨hba, hbb⟩, hc⟩ := Q q (sp_interp (p1 • q)) ⟨hspi, rfl⟩
    exact ⟨hba, by rw [hbb]; exact hc⟩
  · rintro Q q t1 ⟨hspi, rfl⟩
    obtain ⟨hspi2, heq2⟩ := Q q hspi
    exact ⟨sp_interp (p2 • q), ⟨hspi2, rfl⟩, heq2⟩

/-- `protocol.v`'s `eq_storage_protocol_deposit_ii`. -/
theorem eq_storage_protocol_deposit_ii (p1 p2 : P) (b1 : B) :
    storageProtocolDeposit p1 p2 b1 ↔ storageProtocolDepositII p1 p2 b1 := by
  constructor
  · intro Q q hspi
    obtain ⟨b, ⟨hbi, hbin⟩, hc1, hceq⟩ := Q q (sp_interp (p1 • q)) ⟨hspi, rfl⟩
    exact ⟨hbi, hc1, by rw [hbin]; exact hceq⟩
  · rintro Q q t1 ⟨hspi, rfl⟩
    obtain ⟨hspi2, hval, heq2⟩ := Q q hspi
    exact ⟨sp_interp (p2 • q), ⟨hspi2, rfl⟩, hval, heq2⟩

/-- `protocol.v`'s `eq_storage_protocol_exchange_nondeterministic_ii`. -/
theorem eq_storage_protocol_exchange_nondeterministic_ii (p1 : P) (b1 : B)
    (output_ok : P → B → Prop) :
    storageProtocolExchangeNondeterministic p1 b1 output_ok ↔
      storageProtocolExchangeNondeterministicII p1 b1 output_ok := by
  constructor
  · intro Q q hspi
    obtain ⟨p2, b2, t2, hoo, ⟨ha, hb⟩, hval, heq⟩ := Q q (sp_interp (p1 • q)) ⟨hspi, rfl⟩
    exact ⟨p2, b2, hoo, ha, hval, by rw [hb]; exact heq⟩
  · rintro Q q t1 ⟨hinv, rfl⟩
    obtain ⟨p2, b2, hoo, hspinv, hval, heq⟩ := Q q hinv
    exact ⟨p2, b2, sp_interp (p2 • q), hoo, ⟨hspinv, rfl⟩, hval, heq⟩

end StorageRelationsIILemmas

/-- `protocol.v`'s `storage_mixin_from_ii`.

```coq
Global Instance storage_mixin_from_ii … (storage_mixin_ii: StorageMixinII P B)
  : StorageMixin P B.
``` -/
instance storage_mixin_from_ii {P B : Type _}
    [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [SPInv P] [SPInterp P B]
    [HasOp B] [HasPCore B] [HasValid B] [HasUnit B] [StorageMixinII P B] :
    StorageMixin P B where
  protocol_pcore_op_left := StorageMixinII.protocol_pcore_op_left_ii (B := B)
  protocol_pcore_mono := StorageMixinII.protocol_pcore_mono_ii (B := B)
  protocol_valid_op_left := StorageMixinII.protocol_valid_op_left_ii (B := B)
  base_pcore_op_left := StorageMixinII.base_pcore_op_left_ii (P := P)
  base_pcore_mono := StorageMixinII.base_pcore_mono_ii (P := P)
  base_valid_op_left := StorageMixinII.base_valid_op_left_ii (P := P)
  protocol_unit_left_id := StorageMixinII.protocol_unit_left_id_ii (B := B)
  base_unit_left_id := StorageMixinII.base_unit_left_id_ii (P := P)
  interp_val := by
    rintro p b ⟨h1, rfl⟩
    exact StorageMixinII.interp_val_ii (B := B) p h1

/-! ## Instantiating the `Inved` construction -/

/-- `protocol.v`'s `sp_rel_pinv`.

```coq
Local Instance sp_rel_pinv {P B : Type} {ir: SPRel P B} : InternalPInv P :=
  λ p , ∃ b , sp_rel p b.
```

This is a legal Lean instance only because `SPRel`'s `B` is an `outParam`. -/
instance spRelPInv {P B : Type _} [SPRel P B] : InternalPInv P where
  pinv p := ∃ b : B, sp_rel p b

/-- `protocol.v`'s `internal_protocol_mixin_storage_mixin`.

```coq
Local Definition internal_protocol_mixin_storage_mixin … (storage_mixin : StorageMixin P B)
    : InternalProtocolMixin P.
```

The Rocq proof's only real content is `internal_inv_proper`, which iris-lean's
`InternalProtocolMixin` does not carry (Leibniz OFE); the remaining fields are exactly the
non-`HasOp`/`HasPCore` part of `RAMixin P`, plus `protocol_unit_left_id`. -/
instance internalProtocolMixin_of_storageMixin {P B : Type _}
    [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [SPRel P B]
    [HasOp B] [HasPCore B] [HasValid B] [HasUnit B] [StorageMixin P B] :
    InternalProtocolMixin P where
  pcore_op_left := StorageMixin.protocol_pcore_op_left (B := B)
  pcore_mono := StorageMixin.protocol_pcore_mono (B := B)
  valid_op_left := StorageMixin.protocol_valid_op_left (B := B)
  unit_left_id := StorageMixin.protocol_unit_left_id (B := B)

section SPLogic

local stepindex Nat

/-- `protocol.v`'s `sp_logicG` (and, vacuously, `sp_logicΣ` / `subG_sp_logicΣ`).

```coq
Class sp_logicG … (storage_mixin: StorageMixin P B) Σ := {
  #[local] sp_authG :: inG Σ (authUR (inved_protocolUR
                          (internal_protocol_mixin_storage_mixin storage_mixin)))
}.
Definition sp_logicΣ … : gFunctors := #[ GFunctor (authUR (inved_protocolUR …)) ].
Global Instance subG_sp_logicΣ … : subG (sp_logicΣ storage_mixin) Σ → sp_logicG storage_mixin Σ.
```

iris-lean `#rocq_ignore`s `subG` ("Superseded by `ElemG`"), so `sp_logicΣ` and
`subG_sp_logicΣ` have no counterpart: a client simply supplies
`[ElemG GF (AuthCF (InvedProtocol P))]`. -/
abbrev SPLogicG (GF : BundledGFunctors) (P B : Type)
    [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [SPRel P B]
    [HasOp B] [HasPCore B] [HasValid B] [HasUnit B] [StorageMixin P B] :=
  ElemG GF (AuthCF (InvedProtocol P))

/-- `protocol.v`'s `my_discrete`:
`CmraDiscrete (inved_protocolR (internal_protocol_mixin_storage_mixin storage_mixin))`.

In Lean this is `VerusBelt.Guarding.Internal.InvedProtocol.instORADiscrete`, already an
instance; recorded here for the name correspondence. -/
theorem my_discrete (P B : Type _)
    [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [SPRel P B]
    [HasOp B] [HasPCore B] [HasValid B] [HasUnit B] [StorageMixin P B] :
    ORA.Discrete (InvedProtocol P) := inferInstance

end SPLogic

/-! ## Algebraic facts about `Inved P` -/

section InvedOps

variable {P : Type _} [HasOp P]

/-- `protocol.v`'s `inved_op` (a `Local Lemma`): `Inved (a ⋅ b) ≡ Inved a ⋅ Inved b`. -/
theorem inved_op (a b : P) :
    (Inved (a • b) : InvedProtocol P) = (Inved a : InvedProtocol P) • Inved b := rfl

/-- `protocol.v`'s `op_nah`. -/
theorem op_nah (p1 state : P)
    (h : (Inved p1 : InvedProtocol P) • (Nah : InvedProtocol P) = Inved state) :
    p1 = state := InvedProtocol.Inved.inj h

/-- `protocol.v`'s `op_inved_inved`. -/
theorem op_inved_inved (p1 p2 p : P)
    (h : (Inved p1 : InvedProtocol P) • (Inved p2 : InvedProtocol P) = Inved p) :
    p1 • p2 = p := InvedProtocol.Inved.inj h

end InvedOps

/-! ## Algebraic facts needing the storage mixin -/

section StorageAlgebra

local stepindex Nat

variable {P B : Type _}
variable [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [sprel : SPRel P B]
variable [HasOp B] [HasPCore B] [HasValid B] [HasUnit B]
variable [storage_mixin : StorageMixin P B]

include storage_mixin in
/-- `protocol.v`'s `op_unit`: `p ⋅ ε ≡ p`. -/
theorem op_unit (p : P) : p • (HasUnit.unit : P) = p := by
  rw [Op.comm]; exact StorageMixin.protocol_unit_left_id (B := B)

include storage_mixin in
/-- `protocol.v`'s `op_unit_base`: `b ⋅ ε ≡ b`. -/
theorem op_unit_base (b : B) : b • (HasUnit.unit : B) = b := by
  rw [Op.comm]; exact StorageMixin.base_unit_left_id (P := P)

include storage_mixin in
/-- `protocol.v`'s `pcore_inved_unit`: `pcore (Inved ε) ≡ Some (Inved ε)`. -/
theorem pcore_inved_unit :
    HasPCore.pcore (Inved (HasUnit.unit : P) : InvedProtocol P)
      = some (Inved (HasUnit.unit : P)) := by
  show InvedProtocol.pcore _ = _
  cases hc : HasPCore.pcore (HasUnit.unit : P) with
  | none => simp [InvedProtocol.pcore, hc]
  | some p =>
    have k := StorageMixin.protocol_pcore_op_left (B := B) hc
    rw [Op.comm, StorageMixin.protocol_unit_left_id (B := B)] at k
    simp [InvedProtocol.pcore, hc, k]

include storage_mixin in
/-- `protocol.v`'s `incl_of_inved_incl_assumes_unital`. -/
theorem incl_of_inved_incl_assumes_unital (p1 p2 : P)
    (incll : (Inved p1 : InvedProtocol P) ≼ Inved p2) : p1 ≼ p2 := by
  rcases inved_incl_to_incl p1 p2 incll with h | h
  · exact h
  · exact ⟨HasUnit.unit, by rw [op_unit (B := B) p1, h]⟩

include storage_mixin in
/-- `protocol.v`'s `valid_inved_of_pinv` (a `Local Lemma`). -/
theorem valid_inved_of_pinv (p : P) (pi : pinv p) : ✓ (Inved p : InvedProtocol P) :=
  ⟨HasUnit.unit, by rw [op_unit (B := B) p]; exact pi⟩

include storage_mixin in
/-- `protocol.v`'s `own_sep_inv_incll_helper_nondet`. -/
theorem own_sep_inv_incll_helper_nondet (p1 st : P) (t1 : B) (output_ok : P → P → Prop)
    (cond : ∀ q : P, sp_rel (p1 • q) t1 → ∃ p2 t2, output_ok p2 q ∧ sp_rel (p2 • q) t2) :
    ∀ z : InvedProtocol P, sp_rel st t1 → ✓ (Inved st : InvedProtocol P) →
      (Inved p1 : InvedProtocol P) • z = Inved st →
      ∃ p2, output_ok p2 (match z with | Inved z0 => z0 | Nah => HasUnit.unit)
        ∧ ✓ ((Inved p2 : InvedProtocol P) • z) := by
  intro z inv _v eq
  cases z with
  | Nah =>
    have eq' : p1 = st := InvedProtocol.Inved.inj eq
    subst eq'
    have pi2 : sp_rel (p1 • (HasUnit.unit : P)) t1 := by
      rw [op_unit (B := B) p1]; exact inv
    obtain ⟨p2, bq, oo, c⟩ := cond HasUnit.unit pi2
    exact ⟨p2, oo, HasUnit.unit, bq, c⟩
  | Inved p =>
    have eq' : p1 • p = st := InvedProtocol.Inved.inj eq
    have pinv1 : sp_rel (p1 • p) t1 := eq' ▸ inv
    obtain ⟨p2, bq, oo, c⟩ := cond p pinv1
    exact ⟨p2, oo, HasUnit.unit, bq, by rw [op_unit (B := B) (p2 • p)]; exact c⟩

end StorageAlgebra

/-! ## Two pure BI helpers -/

section BIHelpers

local stepindex Nat

variable {GF : BundledGFunctors}

local bi (IProp GF)

/-- `protocol.v`'s `apply_timeless_rhs4`. -/
theorem apply_timeless_rhs4 (X Y Z W V : IProp GF) [BI.Timeless Z] [BI.Timeless W] :
    iprop(X ∧ (Y ∗ ▷ (Z ∗ W ∗ V))) ⊢ iprop(◇ (X ∧ (Y ∗ Z ∗ W ∗ ▷ V))) := by
  refine .trans (BI.and_intro (and_elim_l.trans except0_intro) (and_elim_r.trans ?_))
    except0_and.mpr
  refine (sep_mono_right ?_).trans except0_frame_left
  refine later_sep.mp.trans ?_
  refine (sep_mono BI.Timeless.timeless later_sep.mp).trans ?_
  refine (sep_mono_right (sep_mono_left BI.Timeless.timeless)).trans ?_
  exact (sep_mono_right except0_frame_right).trans except0_sep.mpr

/-- `protocol.v`'s `and_rhs3_entails`. -/
theorem and_rhs3_entails (X Y Z W V : IProp GF) :
    iprop(X ∧ (Y ∗ Z ∗ W ∗ V)) ⊢ W :=
  and_elim_r.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))

/-! ### Three helpers for `sp_exchange_with_extra_guard_nondeterministic_with_later`

These factor the `guards`-level and pure-BI parts of `protocol.v:755` out of the main proof.
They are new (the Rocq proof inlines them) and `private`, so they do not add to the public
API; see `PORTING.md`'s note that Rocq `Local`/unnamed helpers may be restructured. -/

/-- The `guards` prologue of `protocol.v:755`: `guards_from_ownI` + `guards_true` +
`guards_transitive` + `lguards_weaken_later` + `lguards_open_two_simultaneously`, at the
mask pair `(E, E \ E)` rewritten to `(E, ∅)`, with the invariant body `Iv` left abstract. -/
private theorem open_inv_two_simultaneously {hlc : HasLC} [InvGS_gen hlc GF]
    (Iv G Q : IProp GF) (γ : Pos) (E : CoPset) (n : Nat) (is_in : γ ∈ E) :
    ⊢ iprop(ownI γ Iv -∗ (G &&{E; n}&&> Q) -∗ G ={E, ∅}=∗
      (∃ T : IProp GF, T ∗ (T -∗ ▷^[n] ◇ (▷ Iv ∗ (▷ Iv -∗ T)))
        ∗ (T -∗ ▷^[n] ◇ (Q ∗ (Q -∗ T))) ∗ (T ={∅, E}=∗ G))) := by
  have he : (E \ E : CoPset) = ∅ := Std.LawfulSet.ext fun z =>
    ⟨fun hz => absurd (Std.LawfulSet.mem_diff.mp hz).1 (Std.LawfulSet.mem_diff.mp hz).2,
      fun hz => absurd hz Std.LawfulSet.mem_empty⟩
  have hopen := lguards_open_two_simultaneously (GF := GF) G iprop(▷ Iv) Q E E n
    (fun _ hz => hz)
  rw [he] at hopen
  iintro #o #gu g
  ihave #gg : (G &&{E; n}&&> iprop(▷ Iv)) $$ [o]
  · iapply lguards_weaken_later G iprop(▷ Iv) E 0 n (Nat.zero_le n)
    iapply guards_transitive E G iprop(True) iprop(▷ Iv)
    · iapply guards_true E G 0
    · iapply guards_from_ownI Iv γ E is_in
      iexact o
  iapply hopen
  · iexact gg
  · iexact gu
  · iexact g

/-- The `iAssert` of `protocol.v:755`: the two views of the opened `T` are combined into one
conjunction — this is where Rocq's `iSplit` duplicates `T` — and the `▷`/`◇` bookkeeping
(`bi.later_exist_except_0`, `bi.except_0_sep`, `bi.except_0_and`, `bi.sep_exist_l`,
`bi.and_exist_l`) is folded in. -/
private theorem open_two_views_combine {X : Type _} (Q T : IProp GF) (n : Nat)
    (Body : X → IProp GF) :
    iprop(T ∗ (T -∗ ▷^[n] ◇ (▷ (∃ st : X, Body st) ∗ (▷ (∃ st : X, Body st) -∗ T)))
        ∗ (T -∗ ▷^[n] ◇ (Q ∗ (Q -∗ T)))) ⊢
      iprop(▷^[n] ◇ (∃ st : X, Q ∧ ((▷ (∃ st : X, Body st) -∗ T) ∗ ▷ Body st))) := by
  have hsplit : iprop(Q ∧ ((▷ (∃ st : X, Body st) -∗ T) ∗ (∃ st : X, iprop(▷ Body st))))
      ⊢ iprop(∃ st : X, Q ∧ ((▷ (∃ st : X, Body st) -∗ T) ∗ ▷ Body st)) :=
    (and_mono_right sep_exists_left.mp).trans and_exists_left.mp
  refine (BI.and_intro ?_ ?_).trans
    ((laterN_and n).mpr.trans (laterN_mono n (except0_and.mpr.trans (except0_mono hsplit))))
  · exact ((sep_mono_right sep_elim_right).trans (sep_comm.mp.trans wand_elim_left)).trans
      (laterN_mono n (except0_mono sep_elim_left))
  · refine ((sep_mono_right sep_elim_left).trans
      (sep_comm.mp.trans wand_elim_left)).trans (laterN_mono n ?_)
    refine except0_sep.mp.trans (sep_comm.mp.trans ?_)
    refine Entails.trans (sep_mono_right ?_) except0_sep.mpr
    exact (except0_mono later_exists_except0).trans except0_idem.mp

/-- Split-Own specialised to a conjunction whose left conjunct is the `own` itself: Rocq's
`own_separates_out γ x (own γ x ∧ R)` together with the `iIntros "[k _]"` that discharges
its `P -∗ own γ x` premise.

Carries `[OrdIncN (IResUR GF)]`, which is what iris-lean's Split-Own needs and which is
*not* synthesizable from the bundle interface — see `FactoringUPred.lean`. -/
private theorem and_own_separates_out [OrdIncN (IResUR GF)] {F : COFE.OFunctorPre}
    [RFunctorContractive F] [ElemG GF F] (γ : GName) (a : F.ap (IProp GF)) (R : IProp GF) :
    iprop(iOwn γ a ∧ R) ⊢ iprop(iOwn γ a ∗ (iOwn γ a -∗ (iOwn γ a ∧ R))) :=
  (emp_sep.mpr.trans (sep_mono_left (BI.wand_intro (Q := iprop(iOwn γ a ∧ R))
    (emp_sep.mp.trans and_elim_l)))).trans (own_separates_out γ a _)

end BIHelpers

/-! ## `sp_own` and the `own`-level rules -/

section StorageOwn

local stepindex Nat

variable {P B : Type}
variable [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [sprel : SPRel P B]
variable [HasOp B] [HasPCore B] [HasValid B] [HasUnit B]
variable [storage_mixin : StorageMixin P B]
variable {GF : BundledGFunctors} [ElemG GF (AuthCF (InvedProtocol P))]

local bi (IProp GF)

open Iris.Auth

/-- `protocol.v`'s `sp_own` (SP-Own).

```coq
Local Definition sp_own_def (γ: gname) (p: P) : iProp Σ := own γ (◯ (Inved p)).
```

The Rocq source `seal`s this; sealing has no Lean counterpart, so `spOwn` is an ordinary
`def` and `spOwn_unseal` is its definitional unfolding (mirroring `guards_unseal`). -/
def spOwn (γ : Pos) (p : P) : IProp GF :=
  iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved p)

/-- `protocol.v`'s `sp_own_eq`. -/
theorem spOwn_unseal {γ : Pos} {p : P} :
    spOwn (GF := GF) γ p = iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved p) := rfl

/-- `protocol.v`'s `pers_own_frag_inved_unit` (a `Local Instance`). -/
instance pers_own_frag_inved_unit (γ : Pos) :
    Persistent (iOwn (GF := GF) (F := AuthCF (InvedProtocol P)) γ.toNat
      (◯ Inved (HasUnit.unit : P))) := by
  haveI : CoreId (Inved (HasUnit.unit : P) : InvedProtocol P) := ⟨pcore_inved_unit (B := B)⟩
  infer_instance

/-- `protocol.v`'s `auth_frag_conjunct_to_incl`. -/
theorem auth_frag_conjunct_to_incl (γ : Pos) (p state : P) (W : IProp GF) :
    iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved p)
      ∧ (iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved state) ∗ W))
      ⊢ ⌜p ≼ state⌝ := by
  iintro Hx
  ihave Ht : iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved state)
      ∧ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved p)) $$ [Hx]
  · isplit
    · icases Hx with ⟨-, Ha, -⟩
      iexact Ha
    · icases Hx with ⟨Ha, -⟩
      iexact Ha
  icases auth_frag_conjunct _ _ _ $$ Ht with %incll
  ipureintro
  exact incl_of_inved_incl_assumes_unital (B := B) _ _ incll

/-- `protocol.v`'s `own_sep_inv_incll_nondet`. -/
theorem own_sep_inv_incll_nondet (γ : Pos) (p1 state : P) (t1 : B)
    (output_ok : P → P → Prop)
    (cond : ∀ q : P, sp_rel (p1 • q) t1 → ∃ p2 t2, output_ok p2 q ∧ sp_rel (p2 • q) t2)
    (pi : sp_rel state t1) :
    iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved p1)
      ∗ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved state)) ==∗
      ∃ z p2 : P, ⌜output_ok p2 z ∧ state = p1 • z⌝
        ∗ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved p2)
        ∗ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved (p2 • z)) := by
  have hcond : ∀ z : InvedProtocol P, (Inved p1 : InvedProtocol P) • z = Inved state →
      ∃ p2' : InvedProtocol P,
        (match p2' with
          | Inved a => output_ok a (match z with | Inved z0 => z0 | Nah => HasUnit.unit)
          | Nah => False) ∧ ✓ (p2' • z) := by
    intro z equi
    obtain ⟨p2, oo, hv⟩ := own_sep_inv_incll_helper_nondet (B := B) p1 state t1 output_ok cond z
      pi (valid_inved_of_pinv (B := B) state ⟨t1, pi⟩) equi
    exact ⟨Inved p2, oo, hv⟩
  refine (own_sep_auth_incll_nondet γ.toNat (Inved p1) (Inved state) _ hcond).trans
    (wand_mono_right (BIUpdate.mono ?_))
  iintro ⟨%z, %p2', %heq, Hfrag, Hauth⟩
  obtain ⟨big_oo, heq2⟩ := heq
  cases p2' with
  | Nah => exact big_oo.elim
  | Inved p2 =>
    cases z with
    | Nah =>
      have hp : p1 = state := InvedProtocol.Inved.inj heq2
      iexists (HasUnit.unit : P)
      iexists p2
      isplitl []
      · ipureintro
        exact ⟨big_oo, by rw [op_unit (B := B) p1, hp]⟩
      · isplitl [Hfrag]
        · iexact Hfrag
        · have he : (Inved (p2 • (HasUnit.unit : P)) : InvedProtocol P)
              = (Inved p2 : InvedProtocol P) • (Nah : InvedProtocol P) := by
            rw [op_unit (B := B) p2, InvedProtocol.op_Inved_Nah]
          rw [he]
          iexact Hauth
    | Inved pz =>
      iexists pz
      iexists p2
      isplitl []
      · ipureintro
        exact ⟨big_oo, (InvedProtocol.Inved.inj heq2).symm⟩
      · isplitl [Hfrag]
        · iexact Hfrag
        · rw [inved_op p2 pz]
          iexact Hauth

/-- `protocol.v`'s `own_inved_op_both`. -/
theorem own_inved_op_both (a b : P) (γ : Pos) :
    iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved a)
      ∗ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved b))
      ⊣⊢ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved (a • b)) := by
  rw [inved_op, Auth.frag_op]
  exact iOwn_op.symm

/-- `protocol.v`'s `own_inved_op`. -/
theorem own_inved_op (a b : P) (γ : Pos) :
    iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved a)
      ∗ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved b))
      ⊢ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved (a • b)) :=
  (own_inved_op_both (B := B) a b γ).mp

/-- `protocol.v`'s `own_inved_op_split`. -/
theorem own_inved_op_split (a b : P) (γ : Pos) :
    iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved (a • b))
      ⊢ iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved a)
        ∗ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved b)) :=
  (own_inved_op_both (B := B) a b γ).mpr

/-- `protocol.v`'s `auth_inved_conjure_unit` (a `Local Lemma`). -/
theorem auth_inved_conjure_unit (γ : Pos) (state : P) :
    iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved state) ==∗
      iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved state)
        ∗ iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved (HasUnit.unit : P))) := by
  refine auth_conjure_frag _ _ _ ?_
  rw [← inved_op, op_unit (B := B)]

/-! ### SP-Sep -/

/-- `protocol.v`'s `sp_own_op` (SP-Sep). -/
theorem sp_own_op (a b : P) (γ : Pos) :
    spOwn (GF := GF) γ (a • b) ⊣⊢ iprop(spOwn γ a ∗ spOwn γ b) :=
  (own_inved_op_both (B := B) a b γ).symm

/-- `protocol.v`'s `sp_own_and`. -/
theorem sp_own_and (x y : P) (γ : Pos) :
    iprop(spOwn γ x ∧ spOwn γ y) ⊢ ∃ z : P, ⌜x ≼ z ∧ y ≼ z⌝ ∗ spOwn (GF := GF) γ z := by
  unfold spOwn
  iintro H
  icases and_own_discrete_ucmra_pure _ _ $$ H with ⟨%z, HJ, %ht⟩
  obtain ⟨hxz, hyz⟩ := ht
  obtain ⟨bz, hf, hle⟩ := view_frag_included_frag z
  cases bz with
  | Nah =>
    exfalso
    obtain ⟨z2, hz2⟩ := hf (Inved x) hxz
    cases z2 <;> simp at hz2
  | Inved bz =>
    obtain ⟨z2, rfl⟩ := hle
    icases iOwn_op.mp $$ HJ with ⟨HJ1, -⟩
    iexists bz
    isplitl []
    · ipureintro
      exact ⟨incl_of_inved_incl_assumes_unital (B := B) _ _ (hf (Inved x) hxz),
        incl_of_inved_incl_assumes_unital (B := B) _ _ (hf (Inved y) hyz)⟩
    · iexact HJ1

/-- `protocol.v`'s `sp_own_and_specific`. -/
theorem sp_own_and_specific (x y z : P) (γ : Pos)
    (Hw : ∀ w : P, x ≼ w ∧ y ≼ w → z ≼ w) :
    iprop(spOwn γ x ∧ spOwn γ y) ⊢ spOwn (GF := GF) γ z := by
  refine (sp_own_and (B := B) x y γ).trans ?_
  iintro ⟨%w, %hw, Hown⟩
  obtain ⟨z1, rfl⟩ := Hw w hw
  icases (sp_own_op (B := B) z z1 γ).mp $$ Hown with ⟨H1, -⟩
  iexact H1

/-! ### SP-PointProp, SP-Valid and the small congruences -/

/-- `protocol.v`'s `point_prop_p_own` (SP-PointProp). -/
theorem point_prop_p_own (γ : Pos) (p : P) : pointProp (spOwn (GF := GF) γ p) :=
  pointProp_own _ _

/-- `protocol.v`'s `sp_own_valid` (SP-Valid). -/
theorem sp_own_valid (γ : Pos) (p : P) :
    spOwn (GF := GF) γ p ⊢ ⌜∃ (q : P) (b : B), sp_rel (p • q) b⌝ := by
  unfold spOwn
  exact iOwn_cmraValid.trans
    (internalCmraValid_discrete.mp.trans (pure_mono fun h => Auth.frag_valid.mp h))

/-!
Rocq's `proper_sp_own` is `Proper ((≡) ==> (⊣⊢)) (sp_own γ)`; since `≡` on `P` is Lean
equality it degenerates to `congrArg`, recorded below for the name correspondence.
-/

/-- `protocol.v`'s `proper_sp_own`, as plain congruence (`≡` is `=` in Lean). -/
theorem proper_sp_own (γ : Pos) {x y : P} (h : x = y) :
    spOwn (GF := GF) γ x ⊣⊢ spOwn γ y := h ▸ .rfl

/-- `protocol.v`'s `timeless_sp_own`. -/
instance timeless_sp_own (γ : Pos) (a : P) : BI.Timeless (spOwn (GF := GF) γ a) := by
  unfold spOwn
  infer_instance

/-- `protocol.v`'s `sp_own_mono`. -/
theorem sp_own_mono (γ : Pos) (a1 a2 : P) (h : a2 ≼ a1) :
    spOwn (GF := GF) γ a1 ⊢ spOwn γ a2 := by
  obtain ⟨t, rfl⟩ := h
  exact (sp_own_op (B := B) a2 t γ).mp.trans sep_elim_left

/-- `protocol.v`'s `mono_sp_own'` (`Proper (flip (≼) ==> (⊢)) (sp_own γ)`). -/
theorem mono_sp_own' (γ : Pos) {a1 a2 : P} (h : a2 ≼ a1) :
    spOwn (GF := GF) γ a1 ⊢ spOwn γ a2 := sp_own_mono (B := B) γ a1 a2 h

/-- `protocol.v`'s `sp_own_core_persistent`. -/
theorem sp_own_core_persistent (γ : Pos) (a : P) (Ha : HasPCore.pcore a = some a) :
    Persistent (spOwn (GF := GF) γ a) := by
  haveI : CoreId (Inved a : InvedProtocol P) := by
    refine ⟨?_⟩
    show InvedProtocol.pcore _ = _
    simp [InvedProtocol.pcore, Ha]
  unfold spOwn
  infer_instance

end StorageOwn

/-! ## The storage logic -/

section StorageLogic

local stepindex Nat

variable {P B : Type}
variable [HasOp P] [HasPCore P] [HasValid P] [HasUnit P] [sprel : SPRel P B]
variable [HasOp B] [HasPCore B] [HasValid B] [HasUnit B]
variable [storage_mixin : StorageMixin P B]
variable {GF : BundledGFunctors} [ElemG GF (AuthCF (InvedProtocol P))]
variable {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

open Iris.Auth

/-!
Rocq's `sm_interp_proper`, `sm_pinv_proper` and `inved_proper` (`protocol.v:343-362`) are
`Proper` instances for `sp_rel`, `pinv` and `Inved` with respect to `≡`. All three are
vacuous in Lean (`≡` is `=`), so they are not ported.
-/

/-- `protocol.v`'s `sp_sto` (SP-Sto): the storage-protocol invariant at ghost name `γ`,
interpreting storage contents through `f`.

```coq
Definition sp_sto (γ: gname) (f: B → iProp Σ) : iProp Σ :=
    ⌜ wf_prop_map f ⌝ ∗ own γ (◯ (Inved ε)) ∗
    ownI γ (∃ (state_t: P * B) , own γ (● (Inved (fst state_t)))
        ∗ ⌜ sp_rel (fst state_t) (snd state_t) ⌝ ∗ (f (snd state_t))).
```

`γ : Pos` doubles as the invariant index and (through `Pos.toNat`) as the ghost name; see
the module docstring. -/
def spSto (γ : Pos) (f : B → IProp GF) : IProp GF :=
  iprop(⌜wfPropMap f⌝ ∗
    iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved (HasUnit.unit : P)) ∗
    ownI γ iprop(∃ st : P × B,
      iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
      ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2))

/-- `protocol.v`'s `pers_sto`. -/
instance pers_sto (γ : Pos) (f : B → IProp GF) :
    Persistent (spSto (P := P) (GF := GF) γ f) := by
  unfold spSto
  infer_instance

/-- `protocol.v`'s `proper_sp_sto`
(`Proper (pointwise_relation _ (⊣⊢) ==> (⊣⊢)) (sp_sto γ)`), restated as a
`⊣⊢`-congruence (pointwise `≡` on `B → iProp Σ` is pointwise `=` in Lean). -/
theorem proper_sp_sto (γ : Pos) (f1 f2 : B → IProp GF) (prel : ∀ b, f1 b ⊣⊢ f2 b) :
    spSto (P := P) (GF := GF) γ f1 ⊣⊢ spSto (P := P) γ f2 := by
  have h : f1 = f2 := funext fun b => (prel b).to_eq
  subst h
  exact .rfl

/-! ### SP-Guard -/

/-- `protocol.v`'s `sp_guard` (SP-Guard).

```coq
Lemma sp_guard (p: P) (b: B) (γ: gname) (E: coPset) (f: B → iProp Σ)
  (g: storage_protocol_guards p b) (is_in: γ ∈ E)
  : sp_sto γ f ⊢ (sp_own γ p &&{ E }&&> ▷ f b).
``` -/
theorem sp_guard (p : P) (b : B) (γ : Pos) (E : CoPset) (f : B → IProp GF)
    (g : storageProtocolGuards p b) (is_in : γ ∈ E) :
    spSto (P := P) γ f ⊢ (spOwn γ p &&{E}&&> iprop(▷ f b)) := by
  haveI : Inhabited (P × B) := ⟨(HasUnit.unit, HasUnit.unit)⟩
  refine BI.pure_elim (wfPropMap f) (by unfold spSto; exact sep_elim_left) fun wfm => ?_
  -- Step 1 (Rocq: `guards_from_ownI` + `bi.later_exist` + `guards_true` + `guards_transitive`):
  -- the stored `ownI` becomes a guard of the `▷`-distributed invariant body.
  have step1 : (ownI (GF := GF) γ iprop(∃ st : P × B,
      iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
        ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2)) ⊢
      spOwn γ p &&{E}&&> iprop(∃ st : P × B, iprop(▷ iprop(
        iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
          ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2))) := by
    iintro #o
    iapply guards_transitive E (spOwn γ p) iprop(True) iprop(∃ st : P × B, iprop(▷ iprop(
      iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
        ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2)))
    · iapply guards_true E (spOwn γ p) 0
    · rw [(later_exists (PROP := IProp GF) (Φ := fun st : P × B => iprop(
        iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
          ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2))).to_eq]
      iapply guards_from_ownI _ γ E is_in
      iexact o
  -- Step 2 (Rocq: `guards_strengthen_exists_with_lhs`): the guarded existential additionally
  -- carries the persistent `▷ ⌜p ≼ state.1⌝`, extracted with `auth_frag_conjunct_to_incl`.
  have step2 := guards_strengthen_exists_with_lhs (GF := GF) (X := P × B) (spOwn γ p)
      (fun st : P × B => iprop(▷ ⌜p ≼ st.1⌝))
      (fun st : P × B => iprop(▷ iprop(
        iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
          ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2)))
      E 0 (fun st => (and_mono_left BI.later_intro).trans
        (later_and.mpr.trans (later_mono
          (auth_frag_conjunct_to_incl (B := B) γ p st.1
            iprop(⌜sp_rel st.1 st.2⌝ ∗ f st.2)))))
  -- Step 3 (Rocq: the big `Equ` assertion): the strengthened existential *is* `▷ f b`
  -- separated from the wand that puts it back.
  have Equ : iprop(∃ st : P × B, iprop(▷ iprop(
        iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
          ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2)) ∗ iprop(▷ ⌜p ≼ st.1⌝))
      ⊣⊢ iprop(iprop(▷ f b) ∗ iprop(▷ iprop(f b -∗ iprop(∃ st : P × B,
        iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
          ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2) ∗ ⌜p ≼ st.1⌝)))) := by
    constructor
    · refine exists_elim fun st => ?_
      refine (later_sep.mpr.trans (later_mono ?_)).trans later_sep.mp
      refine BI.pure_elim (sp_rel st.1 st.2)
        (sep_elim_left.trans (sep_elim_right.trans sep_elim_left)) fun hrel => ?_
      refine BI.pure_elim (p ≼ st.1) sep_elim_right fun hincl => ?_
      obtain ⟨z, hz⟩ := hincl
      obtain ⟨bz, hbz⟩ := g z st.2 (hz ▸ hrel)
      have hval : ✓ (b • bz) := hbz ▸ StorageMixin.interp_val (B := B) st.1 st.2 hrel
      have hsplit : f st.2 = iprop(f b ∗ f bz) := by
        rw [hbz]; exact wfm.2 b bz hval
      rw [hsplit]
      iintro ⟨⟨Ha, %hr, Hfb, Hfbz⟩, %hi⟩
      isplitl [Hfb]
      · iexact Hfb
      · iintro Hfb2
        iexists st
        isplitl [Ha Hfbz Hfb2]
        · isplitl [Ha]
          · iexact Ha
          · isplitl []
            · ipureintro; exact hr
            · rw [hsplit]
              isplitl [Hfb2]
              · iexact Hfb2
              · iexact Hfbz
        · ipureintro; exact hi
    · refine (later_sep.mpr.trans (later_mono (sep_comm.mp.trans wand_elim_left))).trans ?_
      exact later_exists.mpr.trans (exists_mono fun _ => later_sep.mp)
  refine ((sep_elim_right.trans sep_elim_right).trans step1).trans (step2.trans ?_)
  rw [Equ.to_eq]
  exact guards_weaken_rhs_sep_l E (spOwn γ p) iprop(▷ f b) _ 0

/-! ### SP-Exchange -/

/-- `protocol.v`'s `sp_exchange_nondeterministic`. -/
theorem sp_exchange_nondeterministic (p1 : P) (b1 : B) (output_ok : P → B → Prop)
    (γ : Pos) (f : B → IProp GF)
    (exchng : storageProtocolExchangeNondeterministic p1 b1 output_ok) :
    spSto (P := P) γ f ⊢ iprop(spOwn γ p1 ∗ ▷ f b1) ={({γ} : CoPset)}=∗
      ∃ p2 b2, ⌜output_ok p2 b2⌝ ∗ spOwn γ p2 ∗ iprop(▷ f b2) := by
  simp only [spSto, spOwn, fupd, uPred_fupd]
  iintro ⟨%wfm, Hunit, #Hm⟩ ⟨Hp, Hf⟩ ⟨Hw, HE⟩
  icases ownI_open $$ [$Hw $Hm $HE] with ⟨Hw2, Hlatp, HD⟩
  imod later_exists_except0 $$ Hlatp with ⟨%st, Hlat⟩
  icases later_sep.mp $$ Hlat with ⟨>Hois, Hlat⟩
  icases later_sep.mp $$ Hlat with ⟨>%ps, Hfi⟩
  have hcond : ∀ q : P, sp_rel (p1 • q) st.2 →
      ∃ (p2' : P) (t2' : B),
        (∃ b2 t2, output_ok p2' b2 ∧ sp_rel (p2' • q) t2 ∧ ✓ (st.2 • b1)
          ∧ st.2 • b1 = t2 • b2) ∧ sp_rel (p2' • q) t2' := by
    intro q hq
    obtain ⟨p2', b2, t2, oo, pix, vix, eq⟩ := exchng q st.2 hq
    exact ⟨p2', t2, ⟨b2, t2, oo, pix, vix, eq⟩, pix⟩
  imod own_sep_inv_incll_nondet γ p1 st.1 st.2 _ hcond ps $$ [$Hp $Hois]
    with ⟨%z, %p2, %hbig, Hp2, Hois2⟩
  obtain ⟨⟨b2, t2, oo, pix, vix, interp_eq⟩, incll⟩ := hbig
  have hf2 : ✓ (t2 • b2) := interp_eq ▸ vix
  have hsplit : iprop(▷ f st.2 ∗ ▷ f b1) ⊢ iprop(▷ f t2 ∗ ▷ f b2) := by
    refine (later_sep.mpr.trans (later_mono ?_)).trans later_sep.mp
    rw [← wfm.2 st.2 b1 vix, interp_eq, wfm.2 t2 b2 hf2]
  icases hsplit $$ [$Hfi $Hf] with ⟨Hfi2, Hfb⟩
  ihave Hinv : iprop(▷ ∃ st0 : P × B,
      iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st0.1)
        ∗ ⌜sp_rel st0.1 st0.2⌝ ∗ f st0.2) $$ [Hois2 Hfi2]
  · inext
    iexists ((p2 • z, t2) : P × B)
    isplitl [Hois2]
    · iexact Hois2
    · isplitl []
      · ipureintro; exact pix
      · iexact Hfi2
  icases ownI_close $$ [$Hw2 $Hm $Hinv $HD] with ⟨Hw3, HEout⟩
  imodintro
  isplitl [Hw3]
  · iexact Hw3
  · isplitl [HEout]
    · iexact HEout
    · iexists p2
      iexists b2
      isplitl []
      · ipureintro; exact oo
      · isplitl [Hp2]
        · iexact Hp2
        · iexact Hfb

/-- `protocol.v`'s `sp_exchange` (SP-Exchange). -/
theorem sp_exchange (p1 p2 : P) (b1 b2 : B) (γ : Pos) (f : B → IProp GF)
    (exchng : storageProtocolExchange p1 p2 b1 b2) :
    spSto (P := P) γ f ⊢ iprop(spOwn γ p1 ∗ ▷ f b1) ={({γ} : CoPset)}=∗
      iprop(spOwn γ p2 ∗ iprop(▷ f b2)) := by
  have hnd : storageProtocolExchangeNondeterministic p1 b1 (fun p b => p = p2 ∧ b = b2) := by
    intro q t1 hpi
    obtain ⟨t2, h1, h2, h3⟩ := exchng q t1 hpi
    exact ⟨p2, b2, t2, ⟨rfl, rfl⟩, h1, h2, h3⟩
  refine (sp_exchange_nondeterministic p1 b1 _ γ f hnd).trans
    (wand_mono_right (fupd_mono ?_))
  iintro ⟨%p0, %b0, %heq, Hown, Hf⟩
  obtain ⟨rfl, rfl⟩ := heq
  isplitl [Hown] <;> iassumption

/-- `protocol.v`'s `sp_exchange_with_extra_guard_nondeterministic_with_later`, **plus** the
instance argument `[OrdIncN (IResUR GF)]`.

The Rocq proof goes through Split-Own (`factoring_props.own_separates_out`) to recover the
`own γ (◯ Inved q)` it hands to the exchange. In iris-lean, Split-Own
(`Internal.uPred_ownM_separates_out`, hence `FactoringProps.own_separates_out` and every
`pointProp`-based rule in `Guard/Laws.lean`) genuinely needs `[OrdIncN M]` — iris-lean's
`sep` splits *below* the ORA order, so "subtract a resource and name the remainder" is not
available at a general ORA. And `OrdIncN (IResUR GF)` is **not** synthesizable from the
bundle interface (`FactoringUPred.lean` documents the failing `infer_instance`).

This lemma is therefore the full Rocq result under that extra hypothesis; the
public `sp_exchange_with_extra_guard_nondeterministic_with_later` below is a one-line alias of
this lemma and carries the same hypothesis; it is
resolved by adding that hypothesis, matching `Guard/Laws.lean`'s `Point` section. -/
private theorem sp_exchange_with_extra_guard_nondeterministic_with_later_of_ordIncN
    [OrdIncN (IResUR GF)]
    (p1 q : P) (b1 : B) (output_ok : P → B → Prop) (γ : Pos) (f : B → IProp GF)
    (G : IProp GF) (E : CoPset) (n : Nat)
    (exchng : storageProtocolExchangeNondeterministic (p1 • q) b1
      (fun p2_q b2 => ∃ p2, p2_q = p2 • q ∧ output_ok p2 b2))
    (gname_in_e : γ ∈ E) :
    iprop(spSto (P := P) γ f ∗ (G &&{E; n}&&> spOwn γ q)) ⊢
      iprop(G ∗ spOwn γ p1 ∗ ▷ f b1) ={E, ∅}=∗
        iprop(▷^[n] (|={∅, E}=> ∃ p2 b2,
          ⌜output_ok p2 b2⌝ ∗ G ∗ spOwn γ p2 ∗ iprop(▷ f b2))) := by
  simp only [spSto, spOwn]
  iintro ⟨⟨%wfm, #ounit, #Hm⟩, #gu⟩ ⟨Hg, Hp, Hfb1⟩
  -- Open the stored invariant and the extra guard simultaneously.
  imod open_inv_two_simultaneously
      iprop(∃ st : P × B, iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
        ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2))
      G (iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved q)) γ E n gname_in_e
      $$ Hm gu Hg
    with ⟨%T, Ht, Htinv, Htown, Hback⟩
  -- Combine the two views of `T` into one conjunction over a single `state0`.
  ihave Hx : iprop(▷^[n] ◇ (∃ st : P × B,
      iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved q) ∧
        ((▷ (∃ st0 : P × B, iprop(
              iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st0.1)
                ∗ ⌜sp_rel st0.1 st0.2⌝ ∗ f st0.2)) -∗ T)
          ∗ ▷ iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
              ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2)))) $$ [Ht Htinv Htown]
  · iapply open_two_views_combine (X := P × B)
      (iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved q)) T n
      (fun st : P × B => iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
        ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2))
    isplitl [Ht]
    · iexact Ht
    · isplitl [Htinv]
      · iexact Htinv
      · iexact Htown
  imodintro
  inext
  imod Hx with ⟨%st, Hx2⟩
  -- Strip the `▷` off the timeless parts of the invariant body.
  imod apply_timeless_rhs4 (GF := GF) _ _ _ _ _ $$ Hx2 with Hx3
  -- `sp_rel state0.1 state0.2` is pure, so it can be read off without consuming `Hx3`.
  icases BI.persistent_entails_right (and_rhs3_entails (GF := GF) _ _ _ _ _) $$ Hx3
    with ⟨%ps, Hx4⟩
  -- Move the authoritative element to the front of the right conjunct.
  ihave Hy : iprop(iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved q) ∧
      (iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1) ∗
        ((▷ (∃ st0 : P × B, iprop(
              iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st0.1)
                ∗ ⌜sp_rel st0.1 st0.2⌝ ∗ f st0.2)) -∗ T)
          ∗ ⌜sp_rel st.1 st.2⌝ ∗ ▷ f st.2))) $$ [Hx4]
  · iapply and_mono_right (sep_left_comm (PROP := IProp GF)).mp
    iexact Hx4
  -- `◯ Inved q` is disjoint from the authoritative part, so the latter separates out …
  icases andsep_to_sepand_ucmra (GF := GF) (F := AuthCF (InvedProtocol P)) γ.toNat
      (◯ Inved q) (● Inved st.1) _ (auth_frag_disjointness (Inved q) (Inved st.1))
      $$ Hy with ⟨Hauth, Hy2⟩
  -- … and Split-Own peels the fragment off the remaining conjunction.
  icases and_own_separates_out (GF := GF) γ.toNat (◯ Inved q) _ $$ Hy2 with ⟨Hq, Hz⟩
  ihave Hpq : iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (◯ Inved (p1 • q)) $$ [Hp Hq]
  · iapply own_inved_op (B := B) p1 q γ
    isplitl [Hp]
    · iexact Hp
    · iexact Hq
  -- Run the exchange on `p1 ⋅ q`.
  have hcond : ∀ r : P, sp_rel ((p1 • q) • r) st.2 →
      ∃ (p2_q : P) (t2' : B),
        (∃ (p2 : P) (b2 t2 : B), p2_q = p2 • q ∧ output_ok p2 b2
          ∧ sp_rel ((p2 • q) • r) t2 ∧ ✓ (st.2 • b1) ∧ st.2 • b1 = t2 • b2)
        ∧ sp_rel (p2_q • r) t2' := by
    intro r hr
    obtain ⟨p2_q, b2, t2, ⟨p2, heq, oo⟩, hpix, hvix, hinterp⟩ := exchng r st.2 hr
    exact ⟨p2 • q, t2, ⟨p2, b2, t2, rfl, oo, heq ▸ hpix, hvix, hinterp⟩, heq ▸ hpix⟩
  imod own_sep_inv_incll_nondet (B := B) γ (p1 • q) st.1 st.2
      (fun p2_q r => ∃ (p2 : P) (b2 t2 : B), p2_q = p2 • q ∧ output_ok p2 b2
        ∧ sp_rel ((p2 • q) • r) t2 ∧ ✓ (st.2 • b1) ∧ st.2 • b1 = t2 • b2)
      hcond ps $$ [$Hpq $Hauth]
    with ⟨%z, %p2_q, %hbig, Hfrag, Hauth2⟩
  obtain ⟨⟨p2, b2, t2, p2_q_eq, oo, pix, iix, interp_eq⟩, incll⟩ := hbig
  subst p2_q_eq
  -- Give the `q` part back, recovering the rest of the opened invariant.
  icases own_inved_op_split (B := B) p2 q γ $$ Hfrag with ⟨Hp2, Hq2⟩
  icases Hz $$ Hq2 with ⟨-, Hgt, -, Hfi⟩
  -- Re-split the storage along `state0.2 ⋅ b1 ≡ t2 ⋅ b2`.
  have hval2 : ✓ (t2 • b2) := interp_eq ▸ iix
  have hsplit2 : iprop(iprop(▷ f st.2) ∗ iprop(▷ f b1))
      ⊢ iprop(iprop(▷ f t2) ∗ iprop(▷ f b2)) := by
    refine (later_sep.mpr.trans (later_mono ?_)).trans later_sep.mp
    rw [← wfm.2 st.2 b1 iix, interp_eq, wfm.2 t2 b2 hval2]
  icases hsplit2 $$ [$Hfi $Hfb1] with ⟨Hft2, Hfb2⟩
  -- Hand the refilled invariant back through `T`.
  ihave Hinv : iprop(▷ (∃ st0 : P × B, iprop(
      iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st0.1)
        ∗ ⌜sp_rel st0.1 st0.2⌝ ∗ f st0.2))) $$ [Hauth2 Hft2]
  · inext
    iexists (((p2 • q) • z, t2) : P × B)
    isplitl [Hauth2]
    · iexact Hauth2
    · isplitl []
      · ipureintro; exact pix
      · iexact Hft2
  ihave Htt : T $$ [Hgt Hinv]
  · iapply Hgt
    iexact Hinv
  imod Hback $$ Htt with Hg2
  imodintro
  iexists p2
  iexists b2
  isplitl []
  · ipureintro; exact oo
  · isplitl [Hg2]
    · iexact Hg2
    · isplitl [Hp2]
      · iexact Hp2
      · iexact Hfb2

/-- `protocol.v`'s `sp_exchange_with_extra_guard_nondeterministic_with_later`.

**Deviation from Rocq:** carries the extra instance hypothesis `[OrdIncN (IResUR GF)]`.
Rocq's proof opens the stored invariant and the extra guard with
`lguards_open_two_simultaneously`, which yields the two views of the opened `T` as a
*conjunction*, and then needs both `own γ (◯ Inved q)` and the rest of the invariant out of
it — i.e. Split-Own (`factoring_props.own_separates_out`). In iris-lean `sep` decomposes
*below* the ORA order, so Split-Own genuinely requires `[OrdIncN M]`, and
`OrdIncN (IResUR GF)` is not synthesizable from the bundle interface. This is the same
hypothesis `Guard/Laws.lean` carries across its whole `Point` section, for the same reason;
discharge it at a concrete bundle with `Internal.ordIncN_iResUR`. The obstruction is
structural (the conjunction is intrinsic to `open_two_simultaneously`), not a missing lemma. -/
theorem sp_exchange_with_extra_guard_nondeterministic_with_later [OrdIncN (IResUR GF)]
    (p1 q : P) (b1 : B) (output_ok : P → B → Prop) (γ : Pos) (f : B → IProp GF)
    (G : IProp GF) (E : CoPset) (n : Nat)
    (exchng : storageProtocolExchangeNondeterministic (p1 • q) b1
      (fun p2_q b2 => ∃ p2, p2_q = p2 • q ∧ output_ok p2 b2))
    (gname_in_e : γ ∈ E) :
    iprop(spSto (P := P) γ f ∗ (G &&{E; n}&&> spOwn γ q)) ⊢
      iprop(G ∗ spOwn γ p1 ∗ ▷ f b1) ={E, ∅}=∗
        iprop(▷^[n] (|={∅, E}=> ∃ p2 b2,
          ⌜output_ok p2 b2⌝ ∗ G ∗ spOwn γ p2 ∗ iprop(▷ f b2))) := by
  exact sp_exchange_with_extra_guard_nondeterministic_with_later_of_ordIncN
    p1 q b1 output_ok γ f G E n exchng gname_in_e

/-- `protocol.v`'s `sp_exchange_with_extra_guard_nondeterministic`. -/
theorem sp_exchange_with_extra_guard_nondeterministic [OrdIncN (IResUR GF)]
    (p1 q : P) (b1 : B) (output_ok : P → B → Prop) (γ : Pos) (f : B → IProp GF)
    (G : IProp GF) (E : CoPset)
    (exchng : storageProtocolExchangeNondeterministic (p1 • q) b1
      (fun p2_q b2 => ∃ p2, p2_q = p2 • q ∧ output_ok p2 b2))
    (gname_in_e : γ ∈ E) :
    iprop(spSto (P := P) γ f ∗ (G &&{E}&&> spOwn γ q)) ⊢
      iprop(G ∗ spOwn γ p1 ∗ ▷ f b1) ={E}=∗
        ∃ p2 b2, ⌜output_ok p2 b2⌝ ∗ G ∗ spOwn γ p2 ∗ iprop(▷ f b2) := by
  refine (sp_exchange_with_extra_guard_nondeterministic_with_later p1 q b1 output_ok γ f G E 0
    exchng gname_in_e).trans (wand_mono_right ?_)
  exact fupd_mono laterN_0.mp |>.trans fupd_trans

/-- `protocol.v`'s `sp_exchange_with_extra_guard`. -/
theorem sp_exchange_with_extra_guard [OrdIncN (IResUR GF)] (p1 p2 q : P) (b1 b2 : B) (γ : Pos)
    (f : B → IProp GF) (G : IProp GF) (E : CoPset)
    (exchng : storageProtocolExchange (p1 • q) (p2 • q) b1 b2) (gname_in_e : γ ∈ E) :
    iprop(spSto (P := P) γ f ∗ (G &&{E}&&> spOwn γ q)) ⊢
      iprop(G ∗ spOwn γ p1 ∗ ▷ f b1) ={E}=∗ iprop(G ∗ spOwn γ p2 ∗ iprop(▷ f b2)) := by
  have hnd : storageProtocolExchangeNondeterministic (p1 • q) b1
      (fun p2_q b2' => ∃ p2', p2_q = p2' • q ∧ (p2' = p2 ∧ b2' = b2)) := by
    intro q0 t1 hpi
    obtain ⟨t2, h1, h2, h3⟩ := exchng q0 t1 hpi
    exact ⟨p2 • q, b2, t2, ⟨p2, rfl, rfl, rfl⟩, h1, h2, h3⟩
  refine (sp_exchange_with_extra_guard_nondeterministic p1 q b1
    (fun p b => p = p2 ∧ b = b2) γ f G E hnd gname_in_e).trans
    (wand_mono_right (fupd_mono ?_))
  iintro ⟨%p0, %b0, %heq, HG, Hown, Hf⟩
  obtain ⟨rfl, rfl⟩ := heq
  isplitl [HG]
  · iexact HG
  · isplitl [Hown] <;> iassumption

/-- `protocol.v`'s `sp_exchange_with_extra_guard_with_later`. -/
theorem sp_exchange_with_extra_guard_with_later [OrdIncN (IResUR GF)] (p1 p2 q : P) (b1 b2 : B) (γ : Pos)
    (f : B → IProp GF) (G : IProp GF) (E : CoPset) (n : Nat)
    (exchng : storageProtocolExchange (p1 • q) (p2 • q) b1 b2) (gname_in_e : γ ∈ E) :
    iprop(spSto (P := P) γ f ∗ (G &&{E; n}&&> spOwn γ q)) ⊢
      iprop(G ∗ spOwn γ p1 ∗ ▷ f b1) ={E, ∅}=∗
        iprop(▷^[n] (|={∅, E}=> G ∗ spOwn γ p2 ∗ iprop(▷ f b2))) := by
  have hnd : storageProtocolExchangeNondeterministic (p1 • q) b1
      (fun p2_q b2' => ∃ p2', p2_q = p2' • q ∧ (p2' = p2 ∧ b2' = b2)) := by
    intro q0 t1 hpi
    obtain ⟨t2, h1, h2, h3⟩ := exchng q0 t1 hpi
    exact ⟨p2 • q, b2, t2, ⟨p2, rfl, rfl, rfl⟩, h1, h2, h3⟩
  refine (sp_exchange_with_extra_guard_nondeterministic_with_later p1 q b1
    (fun p b => p = p2 ∧ b = b2) γ f G E n hnd gname_in_e).trans
    (wand_mono_right (fupd_mono (laterN_mono n (fupd_mono ?_))))
  iintro ⟨%p0, %b0, %heq, HG, Hown, Hf⟩
  obtain ⟨rfl, rfl⟩ := heq
  isplitl [HG]
  · iexact HG
  · isplitl [Hown] <;> iassumption

/-! ### SP-Unit -/

/-- `protocol.v`'s `sp_own_unit` (SP-Unit). -/
theorem sp_own_unit (γ : Pos) (f : B → IProp GF) :
    spSto (P := P) γ f ⊢ spOwn γ (HasUnit.unit : P) := by
  unfold spSto spOwn
  iintro ⟨-, Hu, -⟩
  iexact Hu

/-! ### SP-Deposit, SP-Withdraw, SP-Update

Rocq's `valid_proper_base` (`protocol.v:1041`) is `Proper ((≡) ==> impl) valid` on `B`; it
is vacuous in Lean and is not ported.
-/

/-- `protocol.v`'s `sp_deposit` (SP-Deposit). -/
theorem sp_deposit (p1 p2 : P) (b1 : B) (γ : Pos) (f : B → IProp GF)
    (exchng : storageProtocolDeposit p1 p2 b1) :
    spSto (P := P) γ f ⊢ iprop(spOwn γ p1 ∗ ▷ f b1) ={({γ} : CoPset)}=∗ spOwn γ p2 := by
  have hex : storageProtocolExchange p1 p2 b1 (HasUnit.unit : B) := by
    intro q t1 hpi
    obtain ⟨t2, h1, h2, h3⟩ := exchng q t1 hpi
    exact ⟨t2, h1, h2, by rw [op_unit_base (P := P) t2]; exact h3⟩
  exact (sp_exchange p1 p2 b1 _ γ f hex).trans
    (wand_mono_right (fupd_mono sep_elim_left))

/-- `protocol.v`'s `sp_withdraw` (SP-Withdraw). -/
theorem sp_withdraw (p1 p2 : P) (b2 : B) (γ : Pos) (f : B → IProp GF)
    (exchng : storageProtocolWithdraw p1 p2 b2) :
    spSto (P := P) γ f ⊢ spOwn γ p1 ={({γ} : CoPset)}=∗
      iprop(spOwn γ p2 ∗ iprop(▷ f b2)) := by
  have hex : storageProtocolExchange p1 p2 (HasUnit.unit : B) b2 := by
    intro q t1 hpi
    obtain ⟨t2, h1, h2⟩ := exchng q t1 hpi
    refine ⟨t2, h1, ?_, ?_⟩
    · rw [op_unit_base (P := P) t1]
      exact StorageMixin.interp_val (B := B) _ _ hpi
    · rw [op_unit_base (P := P) t1]; exact h2
  refine BI.pure_elim (wfPropMap f) (by unfold spSto; exact sep_elim_left) fun hwf => ?_
  have hu : (spOwn (GF := GF) γ p1) ⊢ iprop(spOwn γ p1 ∗ ▷ f (HasUnit.unit : B)) := by
    rw [hwf.1]
    exact sep_emp.mpr.trans (sep_mono_right (true_intro.trans later_intro))
  exact (sp_exchange p1 p2 (HasUnit.unit : B) b2 γ f hex).trans (wand_mono hu .rfl)

/-- `protocol.v`'s `sp_update` (SP-Update).

Rocq note: "It should be possible to do the update at mask `∅`, but this requires changing
the underlying auth resource slightly." -/
theorem sp_update (p1 p2 : P) (γ : Pos) (f : B → IProp GF)
    (exchng : storageProtocolUpdate (B := B) p1 p2) :
    spSto (P := P) γ f ⊢ spOwn γ p1 ={({γ} : CoPset)}=∗ spOwn γ p2 := by
  have hw : storageProtocolWithdraw p1 p2 (HasUnit.unit : B) := fun q t1 hpi =>
    ⟨t1, exchng q t1 hpi, (op_unit_base (P := P) t1).symm⟩
  exact (sp_withdraw p1 p2 _ γ f hw).trans (wand_mono_right (fupd_mono sep_elim_left))

/-! ### SP-Alloc -/

/-- `protocol.v`'s `sp_alloc_ns` (SP-Alloc, with a namespace).

```coq
Lemma sp_alloc_ns (p: P) (b: B) (f: B → iProp Σ) E (N: namespace)
    (pi: sp_rel p b) (wf: wf_prop_map f)
: ⊢ f b ={E}=∗ ∃ γ , ⌜ γ ∈ (↑ N : coPset) ⌝ ∗ sp_sto γ f ∗ sp_own γ p.
```

The invariant index and the ghost name coincide in Rocq (`gname = positive`); here the
allocated `γ : Pos` indexes the invariant while `γ.toNat` names the ghost state, matching
`ownI_alloc_and_simultaneous_own_alloc_ns`. -/
theorem sp_alloc_ns (p : P) (b : B) (f : B → IProp GF) (E : CoPset) (N : Namespace)
    (pi : sp_rel p b) (wf : wfPropMap f) :
    ⊢ f b ={E}=∗ ∃ γ : Pos, ⌜γ ∈ (↑N : CoPset)⌝ ∗ spSto (P := P) γ f ∗ spOwn γ p := by
  have hval : ✓ ((● Inved p : Auth (InvedProtocol P)) •
      ((◯ Inved (HasUnit.unit : P)) • (◯ Inved p))) := by
    rw [← Auth.frag_op, ← inved_op, StorageMixin.protocol_unit_left_id (B := B)]
    exact Auth.auth_both_valid_discrete.mpr
      ⟨⟨Nah, rfl⟩, valid_inved_of_pinv (B := B) p ⟨b, pi⟩⟩
  have hinf : Std.LawfulSet.setInfinite (↑N : CoPset) :=
    Std.LawfulSet.not_finite_infinite.mp (nclose_infinite N)
  simp only [spSto, spOwn, fupd, uPred_fupd]
  iintro Hf ⟨Hw, HE⟩
  imod ownI_alloc_and_simultaneous_own_alloc_ns
      (F := AuthCF (InvedProtocol P))
      (fun i : Pos => iprop(∃ st : P × B,
        iOwn (F := AuthCF (InvedProtocol P)) i.toNat (● Inved st.1)
          ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2))
      ((● Inved p : Auth (InvedProtocol P)) •
        ((◯ Inved (HasUnit.unit : P)) • (◯ Inved p)))
      (↑N) hinf hval $$ Hw
    with ⟨%γ, %hin, Hclose, HI, Ha⟩
  icases iOwn_op $$ Ha with ⟨Hauth, Ha⟩
  icases iOwn_op $$ Ha with ⟨Hu, Hfrag⟩
  ihave Hbody : iprop(∃ st : P × B,
      iOwn (F := AuthCF (InvedProtocol P)) γ.toNat (● Inved st.1)
        ∗ ⌜sp_rel st.1 st.2⌝ ∗ f st.2) $$ [Hauth Hf]
  · iexists ((p, b) : P × B)
    isplitl [Hauth]
    · iexact Hauth
    · isplitl []
      · ipureintro; exact pi
      · iexact Hf
  ihave Hw : wsat $$ [Hclose Hbody]
  · iapply Hclose
    iapply later_intro
    iexact Hbody
  imodintro
  isplitl [Hw]
  · iexact Hw
  · isplitl [HE]
    · iexact HE
    · iexists γ
      isplitl []
      · ipureintro; exact hin
      · isplitl [Hu HI]
        · isplitl []
          · ipureintro; exact wf
          · isplitl [Hu]
            · iexact Hu
            · iexact HI
        · iexact Hfrag

/-- `protocol.v`'s `sp_alloc`. -/
theorem sp_alloc (p : P) (b : B) (f : B → IProp GF) (E : CoPset)
    (pi : sp_rel p b) (wf : wfPropMap f) :
    ⊢ f b ={E}=∗ ∃ γ : Pos, spSto (P := P) γ f ∗ spOwn γ p :=
  (sp_alloc_ns p b f E nroot pi wf).trans
    (wand_mono_right (fupd_mono (exists_mono fun _ => sep_elim_right)))

/-! ### Mask-weakened variants -/

/-- `protocol.v`'s `fupd_singleton_mask_frame` (a `Local Lemma`). -/
theorem fupd_singleton_mask_frame (γ : Pos) (X Y Z : IProp GF) (E : CoPset)
    (premise : X ⊢ Y ={({γ} : CoPset)}=∗ Z) (is_in : γ ∈ E) :
    X ⊢ Y ={E}=∗ Z :=
  premise.trans (wand_mono_right (fupd_mask_mono
    (fun _ hx => (Std.LawfulSet.mem_singleton.mp hx) ▸ is_in)))

/-- `protocol.v`'s `sp_exchange'`. -/
theorem sp_exchange' (p1 p2 : P) (b1 b2 : B) (γ : Pos) (f : B → IProp GF) (E : CoPset)
    (exchng : storageProtocolExchange p1 p2 b1 b2) (gname_in_e : γ ∈ E) :
    spSto (P := P) γ f ⊢ iprop(spOwn γ p1 ∗ ▷ f b1) ={E}=∗
      iprop(spOwn γ p2 ∗ iprop(▷ f b2)) :=
  fupd_singleton_mask_frame γ _ _ _ E (sp_exchange p1 p2 b1 b2 γ f exchng) gname_in_e

/-- `protocol.v`'s `sp_deposit'`. -/
theorem sp_deposit' (p1 p2 : P) (b1 : B) (γ : Pos) (f : B → IProp GF) (E : CoPset)
    (exchng : storageProtocolDeposit p1 p2 b1) (gname_in_e : γ ∈ E) :
    spSto (P := P) γ f ⊢ iprop(spOwn γ p1 ∗ ▷ f b1) ={E}=∗ spOwn γ p2 :=
  fupd_singleton_mask_frame γ _ _ _ E (sp_deposit p1 p2 b1 γ f exchng) gname_in_e

/-- `protocol.v`'s `sp_withdraw'`. -/
theorem sp_withdraw' (p1 p2 : P) (b2 : B) (γ : Pos) (f : B → IProp GF) (E : CoPset)
    (exchng : storageProtocolWithdraw p1 p2 b2) (gname_in_e : γ ∈ E) :
    spSto (P := P) γ f ⊢ spOwn γ p1 ={E}=∗ iprop(spOwn γ p2 ∗ iprop(▷ f b2)) :=
  fupd_singleton_mask_frame γ _ _ _ E (sp_withdraw p1 p2 b2 γ f exchng) gname_in_e

/-- `protocol.v`'s `sp_update'`. -/
theorem sp_update' (p1 p2 : P) (γ : Pos) (f : B → IProp GF) (E : CoPset)
    (exchng : storageProtocolUpdate (B := B) p1 p2) (gname_in_e : γ ∈ E) :
    spSto (P := P) γ f ⊢ spOwn γ p1 ={E}=∗ spOwn γ p2 :=
  fupd_singleton_mask_frame γ _ _ _ E (sp_update p1 p2 γ f exchng) gname_in_e

end StorageLogic

end VerusBelt.Guarding.StorageProtocol
