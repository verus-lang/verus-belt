/-
Port of `src/guarding/guard.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.guard` — the guarding (Leaf) modality

This is the keystone of the guarding development. It defines

* `storageInv i`  = `∃ P, ownI i P ∗ ▷ P`     — invariant `i`, *open*
* `knowInv i`     = `∃ P, ownI i P`           — invariant `i` exists
* `storageBulkInv m` / `knowBulkInv m` — the same, over a whole `PosSet`
* `lguardsWith P Q X n` = `∀ T, P ∗ (P -∗ X ∗ T) -∗ ▷^n ◇ (Q ∗ (Q -∗ X ∗ T))`
* `lfguards P Q m n`    = `lguardsWith P Q (storageBulkInv m) n ∗ knowBulkInv m`
* `guards n E P Q`, written `P &&{E; n}&&> Q`

## Deviation from the Rocq source

The Rocq file defines the bulk invariants with a `gmap` big-op over
`gset_to_gmap () m` and then spends ~130 lines proving the `gset_to_gmap`
plumbing (`gset_to_gmap_union`, `gset_to_gmap_disj`, and `..._empty` /
`..._singleton` / `..._union` for both bulk invariants). iris-lean has genuine
`[∗set]` big-ops (`Iris.BigSepSet`), so the bulk invariants are defined directly
over `PosSet` here and that plumbing collapses into direct appeals to
`bigSepS_empty`, `bigSepS_singleton`, `bigSepS_union` and `bigSepS_insert`.
-/

namespace VerusBelt.Guarding

open Iris Iris.BI Iris.BI.BigSepS OFE

section Guard

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]

local stepindex Nat
local bi (IProp GF)

/-! ### Bulk invariants -/

/-- `guarding.guard.storage_inv`: invariant `i`, together with its (open) contents. -/
def storageInv (i : Pos) : IProp GF := iprop(∃ P, ownI i P ∗ ▷ P)

/-- `guarding.guard.know_inv`: knowledge that invariant `i` has been allocated. -/
def knowInv (i : Pos) : IProp GF := iprop(∃ P, ownI i P)

/-- `guarding.guard.storage_bulk_inv`: `storageInv` over a whole set of invariant names. -/
def storageBulkInv (m : PosSet) : IProp GF := iprop([∗set] i ∈ m, storageInv i)

/-- `guarding.guard.know_bulk_inv`: `knowInv` over a whole set of invariant names. -/
def knowBulkInv (m : PosSet) : IProp GF := iprop([∗set] i ∈ m, knowInv i)

instance knowInv_persistent (i : Pos) : Persistent (knowInv (GF := GF) i) := by
  unfold knowInv; infer_instance

instance knowBulkInv_persistent (m : PosSet) : Persistent (knowBulkInv (GF := GF) m) := by
  unfold knowBulkInv; infer_instance

/-- `guarding.guard.know_bulk_inv_empty`. -/
theorem knowBulkInv_empty : knowBulkInv (GF := GF) ∅ ⊣⊢ emp := bigSepS_empty

/-- `guarding.guard.storage_bulk_inv_empty`. -/
theorem storageBulkInv_empty : storageBulkInv (GF := GF) ∅ ⊣⊢ emp := bigSepS_empty

/-- `guarding.guard.know_bulk_inv_singleton`. -/
theorem knowBulkInv_singleton {i : Pos} : knowBulkInv (GF := GF) {i} ⊣⊢ knowInv i :=
  bigSepS_singleton

/-- `guarding.guard.storage_bulk_inv_singleton`. -/
theorem storageBulkInv_singleton {i : Pos} : storageBulkInv (GF := GF) {i} ⊣⊢ storageInv i :=
  bigSepS_singleton

/-- `guarding.guard.know_bulk_inv_union`. -/
theorem knowBulkInv_union {E F : PosSet} (h : E ## F) :
    knowBulkInv (GF := GF) (E ∪ F) ⊣⊢ knowBulkInv E ∗ knowBulkInv F :=
  bigSepS_union h

/-- `guarding.guard.storage_bulk_inv_union`. -/
theorem storageBulkInv_union {E F : PosSet} (h : E ## F) :
    storageBulkInv (GF := GF) (E ∪ F) ⊣⊢ storageBulkInv E ∗ storageBulkInv F :=
  bigSepS_union h

/-- `guarding.guard.know_bulk_inv_singleton_union`. -/
theorem knowBulkInv_singleton_union {i : Pos} {X : PosSet} (h : i ∉ X) :
    knowBulkInv (GF := GF) ({i} ∪ X) ⊣⊢ knowInv i ∗ knowBulkInv X :=
  (knowBulkInv_union (Std.LawfulSet.disjoint_singleton_left.mpr h)).trans (sep_congr_left knowBulkInv_singleton)

/-- `guarding.guard.storage_bulk_inv_singleton_union`. -/
theorem storageBulkInv_singleton_union {i : Pos} {X : PosSet} (h : i ∉ X) :
    storageBulkInv (GF := GF) ({i} ∪ X) ⊣⊢ storageInv i ∗ storageBulkInv X :=
  (storageBulkInv_union (Std.LawfulSet.disjoint_singleton_left.mpr h)).trans (sep_congr_left storageBulkInv_singleton)

/-! ### The guarding modality -/

/-- `guarding.guard.lguards_with`.

`P` guards `Q` *relative to the ambient resource `X`*: from `P`, plus a way of
giving back `X` (and an arbitrary frame `T`) in exchange for `P`, we can produce
`Q` and a way of giving back `X ∗ T` in exchange for `Q` — after `n` laters, up
to `◇`. -/
def lguardsWith (P Q X : IProp GF) (n : Nat) : IProp GF :=
  iprop(∀ T, P ∗ (P -∗ X ∗ T) -∗ ▷^[n] ◇ (Q ∗ (Q -∗ X ∗ T)))

/-- `guarding.guard.lfguards`: `lguardsWith` instantiated at the bulk invariant for
the *finite* mask `m`, which is additionally known to be allocated. -/
def lfguards (P Q : IProp GF) (m : PosSet) (n : Nat) : IProp GF :=
  iprop(lguardsWith P Q (storageBulkInv m) n ∗ knowBulkInv m)

@[inherit_doc] notation:99 P " &&{" E "; " n "}&&$> " Q:200 => lfguards P Q E n

/-- `guarding.guard.lguards_with_proper`, as non-expansiveness. -/
instance lguardsWith_ne {n : Nat} :
    NonExpansive₃ (fun P Q X => lguardsWith (GF := GF) P Q X n) where
  ne _ _ _ hP _ _ hQ _ _ hX :=
    forall_ne fun _ =>
      wand_ne.ne (sep_ne.ne hP (wand_ne.ne hP (sep_ne.ne hX .rfl)))
        ((laterN_ne n).ne (except0_ne.ne (sep_ne.ne hQ (wand_ne.ne hQ (sep_ne.ne hX .rfl)))))

/-- `guarding.guard.lfguards_proper`, as non-expansiveness. -/
instance lfguards_ne {m : PosSet} {n : Nat} :
    NonExpansive₂ (fun P Q => lfguards (GF := GF) P Q m n) where
  ne _ _ _ hP _ _ hQ := sep_ne.ne (lguardsWith_ne.ne hP hQ .rfl) .rfl

/-! ### `guards`

`guards n E P Q`, written `P &&{E; n}&&> Q`, is the public guarding arrow: it
existentially closes `lfguards` over a *finite* set `m` of invariant names
contained in the mask `E`, and makes the whole thing persistent.

The Rocq source `seal`s this definition. Sealing is a Rocq performance device
with no exact Lean counterpart; here `guards` is an ordinary `def` and
`guards_unseal` is its (definitional) unfolding equation, so proofs can mirror
the Rocq ones' `rewrite guards_unseal`. -/
def guards (n : Nat) (E : CoPset) (P Q : IProp GF) : IProp GF :=
  iprop(□ (∃ m : PosSet, ⌜∀ x, x ∈ m → x ∈ E⌝ ∗ lfguards P Q m n))

/-- `guarding.guard.guards_unseal`. -/
theorem guards_unseal {n : Nat} {E : CoPset} {P Q : IProp GF} :
    guards n E P Q = iprop(□ (∃ m : PosSet, ⌜∀ x, x ∈ m → x ∈ E⌝ ∗ lfguards P Q m n)) :=
  rfl

/-- `P &&{E}&&> Q` — the guarding arrow at later-count `0`. -/
notation:99 P " &&{" E "}&&> " Q:200 => guards 0 E P Q

/-- `P &&{E; n}&&> Q` — the guarding arrow with later-count `n`. -/
notation:99 P " &&{" E "; " n "}&&> " Q:200 => guards n E P Q

/-- `guarding.guard.guards_persistent`. -/
instance guards_persistent {n : Nat} {E : CoPset} {P Q : IProp GF} :
    Persistent (guards n E P Q) := by
  unfold guards; infer_instance

/-- `guarding.guard.guards_nonexpansive2` (subsumes `guards_proper`). -/
instance guards_ne {n : Nat} {E : CoPset} :
    NonExpansive₂ (guards (GF := GF) n E) where
  ne _ _ _ hP _ _ hQ :=
    intuitionistically_ne.ne (exists_ne fun _ => sep_ne.ne .rfl (lfguards_ne.ne hP hQ))

/-- `guarding.guard.guards_contractive_right_if_n_ge_1`.

With at least one later, `guards` is contractive in its right-hand side: in
`lguardsWith P Q X n` every occurrence of `Q` sits under `▷^[n]`.

Rocq states this as a `Global Instance`. Here `hn : 1 ≤ n` is an explicit hypothesis, so
it cannot be an instance — apply it by hand, or `let` it into scope where contractivity
needs to be found by synthesis. -/
theorem guards_contractive_right {n : Nat} {E : CoPset} {P : IProp GF} (hn : 1 ≤ n) :
    Contractive (guards (GF := GF) n E P) where
  distLater_dist {k Q1 Q2} h := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine intuitionistically_ne.ne (exists_ne fun _ => sep_ne.ne .rfl ?_)
    refine sep_ne.ne (forall_ne fun _ => wand_ne.ne .rfl ?_) .rfl
    -- `▷^[m+1] X` is *definitionally* `▷ ▷^[m] X` (`laterN_succ_left` is `rfl`), so the
    -- goal is already in the shape `later_contractive` wants.
    refine Contractive.distLater_dist (f := (BIBase.later : IProp GF → IProp GF))
      (n := k) fun j hj => ?_
    exact (laterN_ne m).ne
      (except0_ne.ne (sep_ne.ne (h j hj) (wand_ne.ne (h j hj) .rfl)))

end Guard

end VerusBelt.Guarding
