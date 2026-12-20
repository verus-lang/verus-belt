/-
Port of `src/guarding/lib/rwlock.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws
public import VerusBelt.Guarding.StorageProtocol.Protocol
public import VerusBelt.Guarding.StorageProtocol.BaseStorageOpt

@[expose] public section

/-!
# `guarding.lib.rwlock` — a resource logic for implementing a reader-writer lock

The protocol algebra `RwLock S` governs a single piece of storage (`BaseOpt S`): the lock's
*fields* `Central e r x` (exclusive-flag, reader count, value), the exclusive-acquisition
tokens `ExcPending`/`ExcGuard`, and the shared-acquisition tokens `ShPending`/`ShGuard m`.

## Representation notes / deviations from the Rocq source

* **Rocq's `*` is left-associative, Lean's `×` is right-associative.** Rocq's
  `Exc (bool * Z * S)` is therefore `Exc ((Bool × Int) × S)`, and `Yes (e, r, x)` is
  `Exc.Yes ((e, r), x)`. This port spells that out.
* **`Op` is `Iris.HasOp`, which bundles `assoc` and `comm`.** Rocq declares
  `Instance free_op : Op (AgN S)` and proves `free_op_comm` / `free_op_assoc` separately;
  here the standalone lemmas `free_op_assoc` / `free_op_comm` (and the `exc_*` / `rw_*`
  analogues) come first and the `HasOp` instance is built from them.
* **`rwlock_equiv` is Leibniz equality already** (`λ a b, a = b` in Rocq), so there is
  nothing to install: iris-lean's OFEs *are* Leibniz. The declaration is recorded for the
  name correspondence.
* **Rocq's `RAMixin` has no Lean counterpart** (`assoc`/`comm` live in `Iris.HasOp`,
  `pcore_idem` in `Iris.HasPCore`, the `Proper` fields are vacuous); `rwlock_ra_mixin`
  records the three remaining laws.
* **`rwlock_logicΣ` / `subG_rwlock_logicΣ` have no counterpart** (iris-lean `#rocq_ignore`s
  `subG`, superseded by `ElemG`); a client supplies `[RwLockLogicG S GF]`.
* **`EqDecision S` becomes `DecidableEq S`**; `free_eqdec` / `exc_eqdec` / `rwlock_eqdec`
  are the `deriving DecidableEq` instances.
* **`exc_pending γ` / `exc_guard γ` / `sh_pending γ` do not mention `S` in their types**, so
  — exactly like `spSto`'s `P` (see `PORTING.md`) — every use site must pin it:
  `exc_pending (S := S) γ`.

## Correspondence table

| Rocq (`guarding.lib.rwlock`)         | Lean                                             |
| ------------------------------------ | ------------------------------------------------ |
| `AgN`, `Empty`/`Have`/`Conflict`      | `AgN`, `AgN.Empty`/`.Have`/`.Conflict`            |
| `Exc`, `Unknown`/`Yes`/`Fail`         | `Exc`, `Exc.Unknown`/`.Yes`/`.Fail`               |
| `RwLock`, `Rwl`                       | `RwLock`, `RwLock.Rwl`                            |
| `free_op`/`exc_op`/`rw_op`             | `freeOp`/`excOp`/`rwOp` + the `HasOp` instances   |
| `free_count`, `rwlock_sp_inv`, `rwlock_interp` | `freeCount`, the `SPInv`/`SPInterp` instances |
| `rwlock_logicG`                       | `RwLockLogicG`                                    |
| `fields`/`exc_pending`/`exc_guard`/`sh_pending`/`sh_guard`/`rw_lock_inst` | `fields`/`exc_pending`/`exc_guard`/`sh_pending`/`sh_guard`/`rw_lock_inst` |
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI Iris.ORA OFE
open VerusBelt.Guarding VerusBelt.Guarding.Internal VerusBelt.Guarding.StorageProtocol
open InvedProtocol (Nah Inved)

local stepindex Nat

/-! ## The "agreement with a count" algebra `AgN` -/

/-- `rwlock.v`'s `AgN`. -/
inductive AgN (S : Type) where
  | Empty : AgN S
  | Have (m : S) (n : Nat) : AgN S
  | Conflict : AgN S
  deriving DecidableEq

/-- `rwlock.v`'s `free_eqdec`. -/
instance free_eqdec {S : Type} [DecidableEq S] : DecidableEq (AgN S) := inferInstance

/-- `rwlock.v`'s `free_op` (the raw operation). -/
def freeOp {S : Type} [DecidableEq S] : AgN S → AgN S → AgN S
  | .Empty, y => y
  | .Conflict, _ => .Conflict
  | .Have m x, .Empty => .Have m x
  | .Have m x, .Have n y => if m = n then .Have m (x + y + 1) else .Conflict
  | .Have _ _, .Conflict => .Conflict

/-- `rwlock.v`'s `free_op_comm`. -/
theorem free_op_comm {S : Type} [DecidableEq S] (x y : AgN S) : freeOp x y = freeOp y x := by
  cases x <;> cases y <;> simp only [freeOp] <;> grind [freeOp]

/-- `rwlock.v`'s `free_op_assoc`. -/
theorem free_op_assoc {S : Type} [DecidableEq S] (x y z : AgN S) :
    freeOp x (freeOp y z) = freeOp (freeOp x y) z := by
  cases x <;> cases y <;> cases z <;> simp only [freeOp] <;> grind [freeOp]

/-- The `Iris.HasOp` instance of `rwlock.v`'s `free_op`. -/
instance free_op {S : Type} [DecidableEq S] : HasOp (AgN S) where
  op := freeOp
  assoc := free_op_assoc _ _ _
  comm := free_op_comm _ _

/-! ## The "exclusive" algebra `Exc` -/

/-- `rwlock.v`'s `Exc`. -/
inductive Exc (S : Type) where
  | Unknown : Exc S
  | Yes (s : S) : Exc S
  | Fail : Exc S
  deriving DecidableEq

/-- `rwlock.v`'s `exc_eqdec`. -/
instance exc_eqdec {S : Type} [DecidableEq S] : DecidableEq (Exc S) := inferInstance

/-- `rwlock.v`'s `exc_op` (the raw operation). -/
def excOp {S : Type} : Exc S → Exc S → Exc S
  | .Unknown, y => y
  | .Fail, _ => .Fail
  | .Yes m, .Unknown => .Yes m
  | .Yes _, _ => .Fail

/-- `rwlock.v`'s `exc_op_comm`. -/
theorem exc_op_comm {S : Type} (x y : Exc S) : excOp x y = excOp y x := by
  cases x <;> cases y <;> rfl

/-- `rwlock.v`'s `exc_op_assoc`. -/
theorem exc_op_assoc {S : Type} (x y z : Exc S) : excOp x (excOp y z) = excOp (excOp x y) z := by
  cases x <;> cases y <;> cases z <;> rfl

/-- The `Iris.HasOp` instance of `rwlock.v`'s `exc_op`. -/
instance exc_op {S : Type} : HasOp (Exc S) where
  op := excOp
  assoc := exc_op_assoc _ _ _
  comm := exc_op_comm _ _

/-! ## The protocol algebra `RwLock` -/

/-- `rwlock.v`'s `RwLock`.

Rocq's `Rwl : Exc (bool * Z * S) -> Exc () -> Exc () -> nat -> AgN S -> RwLock S`; note the
left-associated product. -/
inductive RwLock (S : Type) where
  | Rwl (c : Exc ((Bool × Int) × S)) (ep : Exc Unit) (eg : Exc Unit) (sp : Nat) (sg : AgN S) :
      RwLock S

/-- `rwlock.v`'s `rwlock_eqdec`. -/
instance rwlock_eqdec {S : Type} [DecidableEq S] : DecidableEq (RwLock S) := by
  intro a b
  cases a with
  | Rwl c ep eg sp sg => cases b with
    | Rwl c' ep' eg' sp' sg' =>
      exact decidable_of_iff (c = c' ∧ ep = ep' ∧ eg = eg' ∧ sp = sp' ∧ sg = sg')
        (by constructor <;> grind)

section RwLockAlgebra

variable {S : Type} [DecidableEq S]

/-- `rwlock.v`'s `rw_op` (the raw operation). -/
def rwOp : RwLock S → RwLock S → RwLock S
  | .Rwl c ep eg sp sg, .Rwl c' ep' eg' sp' sg' =>
      .Rwl (excOp c c') (excOp ep ep') (excOp eg eg') (sp + sp') (freeOp sg sg')

/-- `rwlock.v`'s `rw_op_comm`. -/
theorem rw_op_comm (x y : RwLock S) : rwOp x y = rwOp y x := by
  cases x; cases y
  simp only [rwOp, RwLock.Rwl.injEq]
  exact ⟨exc_op_comm _ _, exc_op_comm _ _, exc_op_comm _ _, Nat.add_comm _ _, free_op_comm _ _⟩

/-- `rwlock.v`'s `rw_op_assoc`. -/
theorem rw_op_assoc (x y z : RwLock S) : rwOp x (rwOp y z) = rwOp (rwOp x y) z := by
  cases x; cases y; cases z
  simp only [rwOp, RwLock.Rwl.injEq]
  exact ⟨exc_op_assoc _ _ _, exc_op_assoc _ _ _, exc_op_assoc _ _ _, (Nat.add_assoc _ _ _).symm,
    free_op_assoc _ _ _⟩

/-- The `Iris.HasOp` instance of `rwlock.v`'s `rw_op`. -/
instance rw_op : HasOp (RwLock S) where
  op := rwOp
  assoc := rw_op_assoc _ _ _
  comm := rw_op_comm _ _

/-- `rwlock.v`'s `Central`. -/
def Central (e : Bool) (r : Int) (x : S) : RwLock S :=
  .Rwl (.Yes ((e, r), x)) .Unknown .Unknown 0 .Empty

/-- `rwlock.v`'s `ExcPending`. -/
def ExcPending : RwLock S := .Rwl .Unknown (.Yes ()) .Unknown 0 .Empty

/-- `rwlock.v`'s `ExcGuard`. -/
def ExcGuard : RwLock S := .Rwl .Unknown .Unknown (.Yes ()) 0 .Empty

/-- `rwlock.v`'s `ShPending`. -/
def ShPending : RwLock S := .Rwl .Unknown .Unknown .Unknown 1 .Empty

/-- `rwlock.v`'s `ShGuard`. -/
def ShGuard (m : S) : RwLock S := .Rwl .Unknown .Unknown .Unknown 0 (.Have m 0)

/-- `rwlock.v`'s `free_count`. -/
def freeCount : AgN S → Nat
  | .Empty => 0
  | .Have _ n => n + 1
  | .Conflict => 0

/-- `rwlock.v`'s `rwlock_sp_inv`. -/
instance rwlock_sp_inv : SPInv (RwLock S) where
  sp_inv rw :=
    match rw with
    | .Rwl _ .Fail _ _ _ => False
    | .Rwl _ _ .Fail _ _ => False
    | .Rwl _ _ _ _ .Conflict => False
    | .Rwl (.Yes ((e, r), x)) ep eg sp sg =>
        r = ((sp + freeCount sg : Nat) : Int)
        ∧ (e = false → ep = .Unknown ∧ eg = .Unknown)
        ∧ (e = true → (ep = .Yes () ∨ eg = .Yes ()) ∧ ¬(ep = .Yes () ∧ eg = .Yes ()))
        ∧ (eg = .Yes () → sg = .Empty)
        ∧ (match sg with | .Have m _ => x = m | _ => True)
    | _ => False

/-- `rwlock.v`'s `rwlock_unit`. -/
instance rwlock_unit : HasUnit (RwLock S) :=
  ⟨.Rwl .Unknown .Unknown .Unknown 0 .Empty⟩

/-- `rwlock.v`'s `rwlock_interp`. -/
instance rwlock_interp : SPInterp (RwLock S) (BaseOpt S) where
  sp_interp rw :=
    match rw with
    | .Rwl (.Yes ((_, _), x)) _ .Unknown _ _ => .Full x
    | _ => .Empty

/-- `rwlock.v`'s `rwlock_pcore`. -/
instance rwlock_pcore : HasPCore (RwLock S) where
  pcore _ := none
  pcore_idem h := by exact absurd h (by simp)

/-- `rwlock.v`'s `rwlock_valid`. -/
instance rwlock_valid : HasValid (RwLock S) where
  Valid _ := True

/-- `rwlock.v`'s `rwlock_equiv`.

```coq
Global Instance rwlock_equiv {S} `{EqDecision S} : Equiv (RwLock S) := λ a b , a = b.
```

Already Lean equality; recorded for the name correspondence only. -/
def RwLock.Equiv (a b : RwLock S) : Prop := a = b

/-- `rwlock.v`'s `rw_unit_dot`. -/
theorem rw_unit_dot (a : RwLock S) : rwOp a (HasUnit.unit : RwLock S) = a := by
  cases a with
  | Rwl c ep eg sp sg =>
    show RwLock.Rwl _ _ _ _ _ = _
    simp only [RwLock.Rwl.injEq]
    refine ⟨?_, ?_, ?_, Nat.add_zero _, ?_⟩
    · cases c <;> rfl
    · cases ep <;> rfl
    · cases eg <;> rfl
    · cases sg <;> rfl

/-- `rwlock.v`'s `rw_unit_dot_left`. -/
theorem rw_unit_dot_left (a : RwLock S) : rwOp (HasUnit.unit : RwLock S) a = a := by
  cases a with
  | Rwl c ep eg sp sg =>
    show RwLock.Rwl _ _ _ _ _ = _
    simp only [RwLock.Rwl.injEq]
    exact ⟨rfl, rfl, rfl, Nat.zero_add _, rfl⟩

omit [DecidableEq S] in
/-- `rwlock.v`'s `rw_init_valid`. -/
theorem rw_init_valid (x : S) : sp_inv (Central false 0 x) := by
  refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp), fun h => absurd h (by simp),
    trivial⟩

omit [DecidableEq S] in
/-- `rwlock.v`'s `rwlock_valid_interp`. -/
theorem rwlock_valid_interp (p : RwLock S) : ✓ (sp_interp p : BaseOpt S) := by
  cases p with
  | Rwl c ep eg sp sg =>
    cases c with
    | Unknown => trivial
    | Fail => trivial
    | Yes p0 => cases eg <;> trivial

/-- `rwlock.v`'s `rwlock_ra_mixin`.

Rocq's `RAMixin` record has no Lean counterpart; `assoc`/`comm` live in `Iris.HasOp`,
`pcore_idem` in `Iris.HasPCore`, and the `Proper` fields are vacuous. -/
theorem rwlock_ra_mixin (S : Type) [DecidableEq S] :
    (∀ {x cx : RwLock S}, HasPCore.pcore x = some cx → cx • x = x) ∧
    (∀ {x y cx : RwLock S}, x ≼ y → HasPCore.pcore x = some cx →
      ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy) ∧
    (∀ {x y : RwLock S}, ✓ (x • y) → ✓ x) :=
  ⟨fun h => absurd h (by simp [HasPCore.pcore]), fun _ h => absurd h (by simp [HasPCore.pcore]),
    fun _ => trivial⟩

/-! ### The protocol moves -/

/-- `rwlock.v`'s `rw_mov_exc_begin`. -/
theorem rw_mov_exc_begin (rc : Int) (x : S) :
    storageProtocolUpdateII (B := BaseOpt S) (Central false rc x)
      ((Central true rc x : RwLock S) • ExcPending) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, Central, ExcPending, HasOp.op, rwOp, excOp,
      freeOp, freeCount] <;> grind

/-- `rwlock.v`'s `rw_mov_exc_acquire`. -/
theorem rw_mov_exc_acquire (exc : Bool) (x : S) :
    storageProtocolWithdrawII ((Central exc 0 x : RwLock S) • ExcPending)
      ((Central exc 0 x : RwLock S) • ExcGuard) (BaseOpt.Full x) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, Central, ExcPending, ExcGuard, HasOp.op, rwOp, excOp,
      freeOp, freeCount] <;> grind

/-- `rwlock.v`'s `rw_mov_exc_release`. -/
theorem rw_mov_exc_release (exc : Bool) (rc : Int) (x y : S) :
    storageProtocolDepositII ((Central exc rc y : RwLock S) • ExcGuard)
      (Central false rc x) (BaseOpt.Full x) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, Central, ExcGuard, HasOp.op, rwOp, excOp,
      freeOp, freeCount, HasValid.Valid] <;>
    grind [BaseOpt.instHasOp, HasOp.op]

/-- `rwlock.v`'s `rw_mov_shared_begin`. -/
theorem rw_mov_shared_begin (exc : Bool) (rc : Int) (x : S) :
    storageProtocolUpdateII (B := BaseOpt S) (Central exc rc x)
      ((Central exc (rc + 1) x : RwLock S) • ShPending) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, Central, ShPending, HasOp.op, rwOp, excOp,
      freeOp, freeCount] <;> grind

/-- `rwlock.v`'s `rw_mov_shared_acquire`. -/
theorem rw_mov_shared_acquire (rc : Int) (x : S) :
    storageProtocolUpdateII (B := BaseOpt S) ((Central false rc x : RwLock S) • ShPending)
      ((Central false rc x : RwLock S) • ShGuard x) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, Central, ShPending, ShGuard, HasOp.op, rwOp, excOp,
      freeOp, freeCount] <;> grind

/-- `rwlock.v`'s `rw_mov_shared_release`. -/
theorem rw_mov_shared_release (exc : Bool) (rc : Int) (x y : S) :
    storageProtocolUpdateII (B := BaseOpt S) ((Central exc rc x : RwLock S) • ShGuard y)
      (Central exc (rc - 1) x) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, Central, ShGuard, HasOp.op, rwOp, excOp,
      freeOp, freeCount] <;> grind

/-- `rwlock.v`'s `rw_mov_shared_retry`. -/
theorem rw_mov_shared_retry (exc : Bool) (rc : Int) (x : S) :
    storageProtocolUpdateII (B := BaseOpt S) ((Central exc rc x : RwLock S) • ShPending)
      (Central exc (rc - 1) x) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, Central, ShPending, HasOp.op, rwOp, excOp,
      freeOp, freeCount] <;> grind

/-- `rwlock.v`'s `rw_mov_shared_borrow`. -/
theorem rw_mov_shared_borrow (x : S) :
    storageProtocolGuardsII (ShGuard x) (BaseOpt.Full x) := by
  rintro ⟨c, ep, eg, sp, sg⟩ hq
  refine ⟨HasUnit.unit, ?_⟩
  rw [base_opt_unit_right_id]
  revert hq
  cases c <;> cases ep <;> cases eg <;> cases sg <;>
    simp_all [SPInv.sp_inv, SPInterp.sp_interp, ShGuard, HasOp.op, rwOp, excOp,
      freeOp, freeCount] <;> grind

/-- `rwlock.v`'s `rwlock_storage_mixin_ii`. -/
instance rwlock_storage_mixin_ii : StorageMixinII (RwLock S) (BaseOpt S) where
  protocol_pcore_op_left_ii h := absurd h (by simp [HasPCore.pcore])
  protocol_pcore_mono_ii _ h := absurd h (by simp [HasPCore.pcore])
  protocol_valid_op_left_ii _ := trivial
  base_pcore_op_left_ii h := absurd h (by simp [HasPCore.pcore])
  base_pcore_mono_ii _ h := absurd h (by simp [HasPCore.pcore])
  base_valid_op_left_ii := base_opt_valid_op_l _ _
  protocol_unit_left_id_ii := rw_unit_dot_left _
  base_unit_left_id_ii := base_opt_unit_left_id _
  interp_val_ii p _ := rwlock_valid_interp p

end RwLockAlgebra

/-! ## The rwlock logic -/

/-- `rwlock.v`'s `rwlock_logicG` (and, vacuously, `rwlock_logicΣ` /
`subG_rwlock_logicΣ`). -/
class RwLockLogicG (S : Type) [DecidableEq S] (GF : BundledGFunctors) where
  rwlock_sp_inG : ElemG GF (AuthCF (InvedProtocol (RwLock S)))

attribute [reducible, instance] RwLockLogicG.rwlock_sp_inG

section RwlockLogic

variable {S : Type} [DecidableEq S]
variable {GF : BundledGFunctors} [RwLockLogicG S GF]
variable {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- `rwlock.v`'s `fields`. -/
noncomputable def fields (γ : Pos) (e : Bool) (r : Int) (x : S) : IProp GF :=
  spOwn (B := BaseOpt S) γ (Central e r x)

/-- `rwlock.v`'s `exc_pending`. -/
noncomputable def exc_pending (γ : Pos) : IProp GF :=
  spOwn (B := BaseOpt S) γ (ExcPending (S := S))

/-- `rwlock.v`'s `exc_guard`. -/
noncomputable def exc_guard (γ : Pos) : IProp GF :=
  spOwn (B := BaseOpt S) γ (ExcGuard (S := S))

/-- `rwlock.v`'s `sh_pending`. -/
noncomputable def sh_pending (γ : Pos) : IProp GF :=
  spOwn (B := BaseOpt S) γ (ShPending (S := S))

/-- `rwlock.v`'s `sh_guard`. -/
noncomputable def sh_guard (γ : Pos) (m : S) : IProp GF :=
  spOwn (B := BaseOpt S) γ (ShGuard m)

/-- `rwlock.v`'s `rw_lock_inst`. -/
noncomputable def rw_lock_inst (γ : Pos) (f : S → IProp GF) : IProp GF :=
  spSto (P := RwLock S) γ (baseOptPropMap f)

/-! ### Rw-Init -/

/-- `rwlock.v`'s `rw_new`. -/
theorem rw_new (x : S) (f : S → IProp GF) (E : CoPset) :
    ⊢ f x ={E}=∗ ∃ γ : Pos, iprop(rw_lock_inst γ f ∗ fields γ false 0 x) := by
  exact sp_alloc (B := BaseOpt S) (Central false 0 x) (BaseOpt.Full x) (baseOptPropMap f) E
    ⟨rw_init_valid x, rfl⟩ (wf_prop_base_base_opt f)

/-- `rwlock.v`'s `rw_new_ns`. -/
theorem rw_new_ns (x : S) (f : S → IProp GF) (E : CoPset) (N : Namespace) :
    ⊢ f x ={E}=∗ ∃ γ : Pos,
      iprop(⌜γ ∈ (↑N : CoPset)⌝ ∗ rw_lock_inst γ f ∗ fields γ false 0 x) := by
  exact sp_alloc_ns (B := BaseOpt S) (Central false 0 x) (BaseOpt.Full x) (baseOptPropMap f) E N
    ⟨rw_init_valid x, rfl⟩ (wf_prop_base_base_opt f)

/-! ### Rw-Exc-Begin -/

/-- `rwlock.v`'s `rw_exc_begin`. -/
theorem rw_exc_begin (γ : Pos) (f : S → IProp GF) (rc : Int) (x : S) (E : CoPset)
    (in_e : γ ∈ E) :
    rw_lock_inst γ f ⊢ fields γ false rc x ={E}=∗
      iprop(fields γ true rc x ∗ exc_pending (S := S) γ) := by
  refine (sp_update' (B := BaseOpt S) (Central false rc x)
    ((Central true rc x : RwLock S) • ExcPending) γ _ E ?_ in_e).trans
    (wand_mono_right (fupd_mono ?_))
  · exact (eq_storage_protocol_update_ii _ _).mpr (rw_mov_exc_begin rc x)
  · exact (sp_own_op (B := BaseOpt S) _ _ γ).mp

/-! ### Rw-Exc-Acquire -/

/-- `rwlock.v`'s `rw_exc_acquire`. -/
theorem rw_exc_acquire (γ : Pos) (f : S → IProp GF) (exc : Bool) (x : S) (E : CoPset)
    (in_e : γ ∈ E) :
    rw_lock_inst γ f ⊢ iprop(fields γ exc 0 x ∗ exc_pending (S := S) γ) ={E}=∗
      iprop(fields γ exc 0 x ∗ exc_guard (S := S) γ ∗ iprop(▷ f x)) := by
  refine (sp_withdraw' (B := BaseOpt S) ((Central exc 0 x : RwLock S) • ExcPending)
      ((Central exc 0 x : RwLock S) • ExcGuard) (BaseOpt.Full x) γ _ E ?_ in_e).trans
    (wand_mono (sp_own_op (B := BaseOpt S) _ _ γ).mpr (fupd_mono ?_))
  · exact (eq_storage_protocol_withdraw_ii _ _ _).mpr (rw_mov_exc_acquire exc x)
  · exact (sep_mono_left (sp_own_op (B := BaseOpt S) _ _ γ).mp).trans sep_assoc.mp

/-! ### Rw-Exc-Release -/

/-- `rwlock.v`'s `rw_exc_release`. -/
theorem rw_exc_release (γ : Pos) (f : S → IProp GF) (exc : Bool) (rc : Int) (x y : S)
    (E : CoPset) (in_e : γ ∈ E) :
    rw_lock_inst γ f ⊢
      iprop(fields γ exc rc y ∗ exc_guard (S := S) γ ∗ iprop(▷ f x)) ={E}=∗
        fields γ false rc x := by
  refine (sp_deposit' (B := BaseOpt S) ((Central exc rc y : RwLock S) • ExcGuard)
      (Central false rc x) (BaseOpt.Full x) γ _ E ?_ in_e).trans
    (wand_mono_left ?_)
  · exact (eq_storage_protocol_deposit_ii _ _ _).mpr (rw_mov_exc_release exc rc x y)
  · exact sep_assoc.mpr.trans (sep_mono_left (sp_own_op (B := BaseOpt S) _ _ γ).mpr)

/-! ### Rw-Shared-Begin -/

/-- `rwlock.v`'s `rw_shared_begin`. -/
theorem rw_shared_begin (γ : Pos) (f : S → IProp GF) (exc : Bool) (rc : Int) (x : S)
    (E : CoPset) (in_e : γ ∈ E) :
    rw_lock_inst γ f ⊢ fields γ exc rc x ={E}=∗
      iprop(fields γ exc (rc + 1) x ∗ sh_pending (S := S) γ) := by
  refine (sp_update' (B := BaseOpt S) (Central exc rc x)
    ((Central exc (rc + 1) x : RwLock S) • ShPending) γ _ E ?_ in_e).trans
    (wand_mono_right (fupd_mono ?_))
  · exact (eq_storage_protocol_update_ii _ _).mpr (rw_mov_shared_begin exc rc x)
  · exact (sp_own_op (B := BaseOpt S) _ _ γ).mp

/-! ### Rw-Shared-Acquire -/

/-- `rwlock.v`'s `rw_shared_acquire`. -/
theorem rw_shared_acquire (γ : Pos) (f : S → IProp GF) (rc : Int) (x : S) (E : CoPset)
    (in_e : γ ∈ E) :
    rw_lock_inst γ f ⊢ iprop(fields γ false rc x ∗ sh_pending (S := S) γ) ={E}=∗
      iprop(fields γ false rc x ∗ sh_guard γ x) := by
  refine (sp_update' (B := BaseOpt S) ((Central false rc x : RwLock S) • ShPending)
    ((Central false rc x : RwLock S) • ShGuard x) γ _ E ?_ in_e).trans
    (wand_mono (sp_own_op (B := BaseOpt S) _ _ γ).mpr (fupd_mono ?_))
  · exact (eq_storage_protocol_update_ii _ _).mpr (rw_mov_shared_acquire rc x)
  · exact (sp_own_op (B := BaseOpt S) _ _ γ).mp

/-! ### Rw-Shared-Release -/

/-- `rwlock.v`'s `rw_shared_release`. -/
theorem rw_shared_release (γ : Pos) (f : S → IProp GF) (exc : Bool) (rc : Int) (x y : S)
    (E : CoPset) (in_e : γ ∈ E) :
    rw_lock_inst γ f ⊢ iprop(fields γ exc rc x ∗ sh_guard γ y) ={E}=∗
      fields γ exc (rc - 1) x := by
  refine (sp_update' (B := BaseOpt S) ((Central exc rc x : RwLock S) • ShGuard y)
    (Central exc (rc - 1) x) γ _ E ?_ in_e).trans
    (wand_mono_left (sp_own_op (B := BaseOpt S) _ _ γ).mpr)
  exact (eq_storage_protocol_update_ii _ _).mpr (rw_mov_shared_release exc rc x y)

/-! ### Rw-Shared-Retry -/

/-- `rwlock.v`'s `rw_shared_retry`. -/
theorem rw_shared_retry (γ : Pos) (f : S → IProp GF) (exc : Bool) (rc : Int) (x : S)
    (E : CoPset) (in_e : γ ∈ E) :
    rw_lock_inst γ f ⊢ iprop(fields γ exc rc x ∗ sh_pending (S := S) γ) ={E}=∗
      fields γ exc (rc - 1) x := by
  refine (sp_update' (B := BaseOpt S) ((Central exc rc x : RwLock S) • ShPending)
    (Central exc (rc - 1) x) γ _ E ?_ in_e).trans
    (wand_mono_left (sp_own_op (B := BaseOpt S) _ _ γ).mpr)
  exact (eq_storage_protocol_update_ii _ _).mpr (rw_mov_shared_retry exc rc x)

/-! ### Rw-Shared-Guard -/

/-- `rwlock.v`'s `rw_borrow_back`. -/
theorem rw_borrow_back (γ : Pos) (f : S → IProp GF) (x : S) :
    rw_lock_inst γ f ⊢ (sh_guard γ x &&{({γ} : CoPset)}&&> iprop(▷ f x)) := by
  refine sp_guard (B := BaseOpt S) (ShGuard x) (BaseOpt.Full x) γ _ (baseOptPropMap f)
    ((eq_storage_protocol_guards_ii _ _).mpr (rw_mov_shared_borrow x))
    (Std.LawfulSet.mem_singleton.mpr rfl)

end RwlockLogic

end VerusBelt.Guarding.Lib
