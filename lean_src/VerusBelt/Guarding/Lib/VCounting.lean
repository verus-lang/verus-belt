/-
Port of `src/guarding/lib/vcounting.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws
public import VerusBelt.Guarding.StorageProtocol.Protocol
public import VerusBelt.Guarding.Lib.Counting

@[expose] public section

/-!
# `guarding.lib.vcounting` — keyed counting permissions with value agreement

A variant of `VerusBelt/Guarding/Lib/Counting.lean` in which each key `k` carries a value `v`
(in agreement between the counter and its references), and in which each key has at most one
counter. For a family `R : K → V → iProp`, the elements of an instance `γ` are

* `vcEmpty γ k`: the counter of `k`, storing nothing;
* `vcCounter γ k v n`: the counter of `k`, storing one copy of `R k v`, with `n` references out;
* `vcRef γ k v`: a reference for `k`, at the value `v`.

## Representation notes / deviations from the Rocq source

* **`VKP` is a finitely-supported function, not a `gmap` with a custom setoid** — exactly as
  for `KP` in `Counting.lean`; see that module's docstring for the full rationale. Lean
  equality on `VKP K V` *is* Rocq's `vkp_equiv` (`VKP.ext`). Rocq's `VKP_of` is only ever
  applied to `∅` and to a singleton `{[k := c]}`, which port to `ε` and `VKP.single k c`.
* **`gmultiset (K * V)` is `Iris.Std.ListPerm (K × V)`**, carrying the base-algebra instances
  (`kb_op`, `kb_unit`, `kb_valid`, `kb_pcore`) defined in `Counting.lean`.
* **`Countable K` / `Countable V` become `DecidableEq K` / `DecidableEq V`.**
* Rocq's `els.*1` (`fmap fst`) is `List.map Prod.fst`; `NoDup` is `List.Nodup`;
  `[∗] replicate n P` is `[∗list] x ∈ List.replicate n P, x`.
* `vcounting_logicΣ` / `subG_vcounting_logicΣ` have no counterpart (iris-lean `#rocq_ignore`s
  `subG`, superseded by `ElemG`).
* Rocq's local notations `own := sp_own (sp_i := vcounting_sp_inG)` and
  `single k c := VKP_of {[k := c]}` are written out as `spOwn (B := ListPerm (K × V))` and
  `VKP.single k c`.

## Correspondence table

| Rocq (`guarding.lib.vcounting`)      | Lean                                               |
| ------------------------------------ | -------------------------------------------------- |
| `vco`, `VUnit`/`VRefs`/`VCnt`/`VBot`  | `Vco`, `Vco.VUnit`/`.VRefs`/`.VCnt`/`.VBot`         |
| `vco_op`, `vco_inv`, `vco_mult`       | `vcoOp`, `vcoInv`, `vcoMult`                        |
| `VKP`, `VKP_of`, `vkp_get`            | `VKP`, `VKP.mk` / `VKP.single`, `vkpGet`            |
| `vkp_interp_map`, `vkp_els`, `vc_mset`| `vkpInterpMap`, `vkpEls`, `vcMset`                  |
| `vcounting_logicG`                    | `VCountingLogicG`                                   |
| `vc_f`/`vc_sto`/`vc_empty`/`vc_counter`/`vc_ref`/`vc_refn` | `vcF`/`vcSto`/`vcEmpty`/`vcCounter`/`vcRef`/`vcRefn` |
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI Iris.ORA OFE Iris.Std
open Iris.BI.BigSepMS Iris.BI.BigSepL
open VerusBelt.Guarding VerusBelt.Guarding.Internal VerusBelt.Guarding.StorageProtocol
open InvedProtocol (Nah Inved)

local stepindex Nat

/-! ## The per-key state `Vco` -/

/-- `vcounting.v`'s `vco`.

`VRefs n v`: `n + 1` references at the value `v`. `VCnt z o`: the counter, storing `o`, with
`z` its count minus the references combined with it. -/
inductive Vco (V : Type) where
  | VUnit : Vco V
  | VRefs (n : Nat) (v : V) : Vco V
  | VCnt (z : Int) (o : Option V) : Vco V
  | VBot : Vco V
  deriving DecidableEq

/-- `vcounting.v`'s `vco_inhabited`. -/
instance vco_inhabited {V : Type} : Inhabited (Vco V) := ⟨.VUnit⟩

section Vco

variable {V : Type} [DecidableEq V]

/-- `vcounting.v`'s `vco_op`. -/
def vcoOp : Vco V → Vco V → Vco V
  | .VUnit, y => y
  | x, .VUnit => x
  | .VRefs n v, .VRefs m w => if v = w then .VRefs (n + m + 1) v else .VBot
  | .VRefs n v, .VCnt z o => if o = some v then .VCnt (z - ((n + 1 : Nat) : Int)) o else .VBot
  | .VCnt z o, .VRefs n v => if o = some v then .VCnt (z - ((n + 1 : Nat) : Int)) o else .VBot
  | _, _ => .VBot

/-- `vcounting.v`'s `vco_inv`. -/
def vcoInv : Vco V → Prop
  | .VUnit => True
  | .VCnt z _ => z = 0
  | _ => False

/-- `vcounting.v`'s `vco_mult`: the multiplicity of `v` in the storage of a key in state `x`. -/
def vcoMult (v : V) : Vco V → Nat
  | .VCnt _ (some w) => if v = w then 1 else 0
  | _ => 0

/-- `vcounting.v`'s `vco_op_assoc`. -/
theorem vco_op_assoc (x y z : Vco V) : vcoOp x (vcoOp y z) = vcoOp (vcoOp x y) z := by
  cases x <;> cases y <;> cases z <;> simp only [vcoOp] <;> grind [vcoOp]

/-- `vcounting.v`'s `vco_op_comm`. -/
theorem vco_op_comm (x y : Vco V) : vcoOp x y = vcoOp y x := by
  cases x <;> cases y <;> simp only [vcoOp] <;> grind [vcoOp]

/-- `vcounting.v`'s `vco_op_unit_r`. -/
theorem vco_op_unit_r (x : Vco V) : vcoOp x .VUnit = x := by cases x <;> rfl

/-- `vcounting.v`'s `vco_op_unit_l`. -/
theorem vco_op_unit_l (x : Vco V) : vcoOp .VUnit x = x := rfl

end Vco

/-! ## Two list helpers -/

/-- `vcounting.v`'s `fst_fmap_pair` (a `Local Lemma`). -/
theorem fst_fmap_pair {A B C : Type} (g : A → B) (f : A → C) (l : List A) :
    (l.map fun a => (g a, f a)).map Prod.fst = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, List.map_cons, ih]

/-- `vcounting.v`'s `fst_fmap_pair_id` (a `Local Lemma`). -/
theorem fst_fmap_pair_id {A C : Type} (f : A → C) (l : List A) :
    (l.map fun a => (a, f a)).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, ih]

/-! ## The protocol monoid `VKP` -/

/-- `vcounting.v`'s `VKP`: a finite map of keys to `Vco V`, up to `VUnit` entries.

Represented as a finitely-supported function so that Lean equality coincides with Rocq's
`vkp_equiv`; see the module docstring. -/
structure VKP (K V : Type) where
  /-- The state at each key (Rocq: `vkp_get`). -/
  get : K → Vco V
  /-- Finiteness of the support, i.e. the `gmap` of the Rocq source. -/
  fin : ∃ l : List K, ∀ k, get k ≠ .VUnit → k ∈ l

namespace VKP

variable {K V : Type}

@[ext] theorem ext {p q : VKP K V} (h : ∀ k, p.get k = q.get k) : p = q := by
  cases p with
  | mk g1 h1 => cases q with
    | mk g2 h2 =>
      have hg : g1 = g2 := funext h
      subst hg
      rfl

end VKP

/-- `vcounting.v`'s `vkp_get`. -/
def vkpGet {K V : Type} (p : VKP K V) (k : K) : Vco V := p.get k

section VKPAlgebra

variable {K V : Type} [DecidableEq V]

/-- `vcounting.v`'s `vkp_op`. -/
instance vkp_op : HasOp (VKP K V) where
  op p q :=
    { get := fun k => vcoOp (p.get k) (q.get k)
      fin := by
        obtain ⟨l1, h1⟩ := p.fin
        obtain ⟨l2, h2⟩ := q.fin
        refine ⟨l1 ++ l2, fun k hk => ?_⟩
        rw [List.mem_append]
        by_cases hp : p.get k = .VUnit
        · refine Or.inr (h2 k fun hq => hk ?_)
          rw [hp, hq]; rfl
        · exact Or.inl (h1 k hp) }
  assoc := VKP.ext fun k => vco_op_assoc _ _ _
  comm := VKP.ext fun k => vco_op_comm _ _

/-- `vcounting.v`'s `vkp_unit`. -/
instance vkp_unit : HasUnit (VKP K V) where
  unit := { get := fun _ => .VUnit, fin := ⟨[], fun _ h => absurd rfl h⟩ }

/-- `vcounting.v`'s `vkp_valid`. -/
instance vkp_valid : HasValid (VKP K V) where
  Valid _ := True

/-- `vcounting.v`'s `vkp_pcore`. -/
instance vkp_pcore : HasPCore (VKP K V) where
  pcore _ := none
  pcore_idem h := by exact absurd h (by simp)

/-- `vcounting.v`'s `vkp_inv`. -/
instance vkp_inv : SPInv (VKP K V) where
  sp_inv p := ∀ k, vcoInv (vkpGet p k)

/-- `vcounting.v`'s `vkp_equiv`, recorded for the name correspondence; with the
finitely-supported function representation it *is* Lean equality. -/
def VKP.Equiv (p q : VKP K V) : Prop := ∀ k, vkpGet p k = vkpGet q k

omit [DecidableEq V] in
theorem VKP.equiv_iff_eq {p q : VKP K V} : VKP.Equiv p q ↔ p = q :=
  ⟨fun h => VKP.ext h, fun h _ => h ▸ rfl⟩

omit [DecidableEq V] in
/-- `vcounting.v`'s `vkp_equivalence`. -/
theorem vkp_equivalence : Equivalence (VKP.Equiv (K := K) (V := V)) where
  refl _ _ := rfl
  symm h k := (h k).symm
  trans h1 h2 k := (h1 k).trans (h2 k)

/-- `vcounting.v`'s `vkp_get_op`. -/
theorem vkp_get_op (p q : VKP K V) (k : K) :
    vkpGet (p • q) k = vcoOp (vkpGet p k) (vkpGet q k) := rfl

omit [DecidableEq V] in
/-- `vcounting.v`'s `vkp_get_unit`. -/
theorem vkp_get_unit (k : K) : vkpGet (HasUnit.unit : VKP K V) k = .VUnit := rfl

variable [DecidableEq K]

/-- Rocq's `VKP_of {[k := c]}`. -/
def VKP.single (k : K) (c : Vco V) : VKP K V where
  get k' := if k = k' then c else .VUnit
  fin := ⟨[k], by
    intro k' hk'
    by_cases h : k = k'
    · subst h; exact List.mem_cons_self
    · exact absurd (by simp [h]) hk'⟩

omit [DecidableEq V] in
/-- `vcounting.v`'s `vkp_get_singleton`. -/
theorem vkp_get_singleton (k : K) (c : Vco V) (k' : K) :
    vkpGet (VKP.single k c) k' = if k = k' then c else .VUnit := rfl

end VKPAlgebra

/-- `vcounting.v`'s `vkp_ra_mixin`.

Rocq's `RAMixin` record has no Lean counterpart; see `kp_ra_mixin` in `Counting.lean`. -/
theorem vkp_ra_mixin {K V : Type} [DecidableEq V] :
    (∀ {x cx : VKP K V}, HasPCore.pcore x = some cx → cx • x = x) ∧
    (∀ {x y cx : VKP K V}, x ≼ y → HasPCore.pcore x = some cx →
      ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy) ∧
    (∀ {x y : VKP K V}, ✓ (x • y) → ✓ x) :=
  ⟨fun h => absurd h (by simp [HasPCore.pcore]), fun _ h => absurd h (by simp [HasPCore.pcore]),
    fun _ => trivial⟩

/-! ## The interpretation -/

section VInterp

variable {K V : Type} [DecidableEq K] [DecidableEq V]

open MultiSet

/-- `vcounting.v`'s `vkp_interp_map`.

Rocq folds over the underlying `gmap`; here the carrier is a finitely-supported function, so
the fold runs over a duplicate-free covering list of the support. The characterisation that
matters is `multiplicity_vkp_interp`. -/
def vkpInterpAt (p : VKP K V) (k : K) : List (K × V) :=
  match p.get k with
  | .VCnt _ (some v) => [(k, v)]
  | _ => []

noncomputable def vkpInterpMap (p : VKP K V) : ListPerm (K × V) :=
  ListPerm.ofList ((Classical.choose p.fin).eraseDups.flatMap (vkpInterpAt p))

/-- `vcounting.v`'s `vkp_interp`. -/
noncomputable instance vkp_interp : SPInterp (VKP K V) (ListPerm (K × V)) where
  sp_interp := vkpInterpMap

/-- `vcounting.v`'s `multiplicity_vkp_interp`. -/
theorem multiplicity_vkp_interp (p : VKP K V) (k : K) (v : V) :
    MultiSet.multiplicity (k, v) (sp_interp p : ListPerm (K × V))
      = vcoMult v (vkpGet p k) := by
  show MultiSet.multiplicity (k, v) (vkpInterpMap p) = _
  rw [vkpInterpMap, ListPerm.multiplicity_ofList]
  obtain ⟨l, hl⟩ : ∃ l : List K, l = (Classical.choose p.fin).eraseDups := ⟨_, rfl⟩
  have hnd : l.Nodup := hl ▸ List.nodup_eraseDups
  have hcov : ∀ k', p.get k' ≠ .VUnit → k' ∈ l := by
    intro k' hk'
    rw [hl, List.mem_eraseDups]
    exact Classical.choose_spec p.fin k' hk'
  rw [← hl]
  have hone : ∀ j : K,
      (vkpInterpAt p j).count (k, v) = if j = k then vcoMult v (p.get j) else 0 := by
    intro j
    rw [vkpInterpAt]
    cases hj : p.get j with
    | VUnit => simp [vcoMult]
    | VRefs n w => simp [vcoMult]
    | VBot => simp [vcoMult]
    | VCnt z o =>
      cases o with
      | none => simp [vcoMult]
      | some w =>
        simp only [List.count_singleton, vcoMult]
        by_cases hjk : j = k
        · subst hjk
          by_cases hvw : v = w <;> simp [hvw, Prod.ext_iff] <;> grind
        · simp [hjk, Prod.ext_iff]
  have hcount : ∀ (m : List K), m.Nodup →
      (m.flatMap (vkpInterpAt p)).count (k, v)
        = if k ∈ m then vcoMult v (p.get k) else 0 := by
    intro m
    induction m with
    | nil => intro _; simp
    | cons a m ih =>
      intro hm
      rw [List.nodup_cons] at hm
      rw [List.flatMap_cons, List.count_append, ih hm.2, hone a]
      by_cases hak : a = k
      · subst hak; simp [hm.1]
      · simp [hak, Ne.symm hak]
  rw [hcount l hnd]
  by_cases hk : k ∈ l
  · simp [hk, vkpGet]
  · by_cases hget : p.get k = .VUnit
    · simp [hk, vkpGet, hget, vcoMult]
    · exact absurd (hcov k hget) hk

set_option linter.unusedSectionVars false in
/-- `vcounting.v`'s `vkp_interp_proper`; vacuous in Lean (Leibniz OFE). -/
theorem vkp_interp_proper {p q : VKP K V} (h : VKP.Equiv p q) :
    (sp_interp p : ListPerm (K × V)) = sp_interp q :=
  congrArg _ (VKP.equiv_iff_eq.mp h)

/-- `vcounting.v`'s `vkp_storage_mixin_ii`. -/
instance vkp_storage_mixin_ii : StorageMixinII (VKP K V) (ListPerm (K × V)) where
  protocol_pcore_op_left_ii h := absurd h (by simp [HasPCore.pcore])
  protocol_pcore_mono_ii _ h := absurd h (by simp [HasPCore.pcore])
  protocol_valid_op_left_ii _ := trivial
  base_pcore_op_left_ii h := absurd h (by simp [HasPCore.pcore])
  base_pcore_mono_ii _ h := absurd h (by simp [HasPCore.pcore])
  base_valid_op_left_ii _ := trivial
  protocol_unit_left_id_ii := VKP.ext fun _ => vco_op_unit_l _
  base_unit_left_id_ii := disjUnion_empty_left
  interp_val_ii _ _ := trivial

/-- `vcounting.v`'s `vc_storage_mixin`. -/
theorem vc_storage_mixin : StorageMixin (VKP K V) (ListPerm (K × V)) := inferInstance

/-! ### Batches of elements -/

/-- `vcounting.v`'s `vkp_els`: a batch of elements (a list of key-state pairs). -/
def vkpEls (els : List (K × Vco V)) : VKP K V :=
  els.foldr (fun (e : K × Vco V) (p : VKP K V) => (VKP.single e.1 e.2 : VKP K V) • p)
    HasUnit.unit

/-- `vcounting.v`'s `vkp_els_cons`. -/
theorem vkp_els_cons (e : K × Vco V) (els : List (K × Vco V)) :
    vkpEls (e :: els) = (VKP.single e.1 e.2 : VKP K V) • vkpEls els := rfl

/-- `vcounting.v`'s `vkp_els_get_notin`. -/
theorem vkp_els_get_notin (els : List (K × Vco V)) (k : K)
    (h : k ∉ els.map Prod.fst) : vkpGet (vkpEls els) k = .VUnit := by
  induction els with
  | nil => exact vkp_get_unit k
  | cons e els ih =>
    rw [List.map_cons, List.mem_cons] at h
    rw [vkp_els_cons, vkp_get_op, vkp_get_singleton,
      ite_eq_right (fun hc => h (Or.inl hc.symm)), ih (fun hc => h (Or.inr hc))]
    rfl

/-- Lean helper: `List.Nodup` is reflected along `List.map` (no core/Batteries lemma). -/
theorem nodup_of_nodup_map {A B : Type} (f : A → B) {l : List A}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩

/-- `vcounting.v`'s `vkp_els_get`. -/
theorem vkp_els_get (els : List (K × Vco V)) (k : K) (c : Vco V)
    (hnd : (els.map Prod.fst).Nodup) (hin : (k, c) ∈ els) :
    vkpGet (vkpEls els) k = c := by
  induction els with
  | nil => exact absurd hin (by simp)
  | cons e els ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hin
    rcases hin with heq | hin
    · subst heq
      rw [vkp_els_cons, vkp_get_op, vkp_get_singleton, ite_eq_left rfl,
        vkp_els_get_notin els k hnd.1, vco_op_unit_r]
    · have hne : e.1 ≠ k := by
        intro hc
        exact hnd.1 (hc ▸ List.mem_map_of_mem (f := Prod.fst) hin)
      rw [vkp_els_cons, vkp_get_op, vkp_get_singleton, ite_eq_right hne, ih hnd.2 hin]
      rfl

/-! ### `vc_mset` -/

/-- `vcounting.v`'s `vc_mset`. -/
def vcMset : List (K × V) → ListPerm (K × V)
  | [] => ∅
  | kv :: kvs => {kv} ⊎ vcMset kvs

/-- `vcounting.v`'s `multiplicity_vc_mset`. -/
theorem multiplicity_vc_mset (kvs : List (K × V)) (kv : K × V) (hnd : kvs.Nodup) :
    MultiSet.multiplicity kv (vcMset kvs) = if kv ∈ kvs then 1 else 0 := by
  induction kvs with
  | nil => rw [vcMset, multiplicity_empty]; simp
  | cons kv' kvs ih =>
    rw [List.nodup_cons] at hnd
    rw [vcMset, multiplicity_disjUnion, ih hnd.2]
    by_cases h : kv = kv'
    · subst h; rw [multiplicity_singleton_eq]; simp [hnd.1]
    · rw [multiplicity_singleton_ne h]; simp [h, List.mem_cons]

end VInterp

/-! ## The vcounting logic -/

/-- `vcounting.v`'s `vcounting_logicG` (and, vacuously, `vcounting_logicΣ` /
`subG_vcounting_logicΣ`). -/
class VCountingLogicG (K V : Type) [DecidableEq K] [DecidableEq V]
    (GF : BundledGFunctors) where
  vcounting_sp_inG : ElemG GF (AuthCF (InvedProtocol (VKP K V)))

attribute [reducible, instance] VCountingLogicG.vcounting_sp_inG

section VCounting

variable {K V : Type} [DecidableEq K] [DecidableEq V]
variable {GF : BundledGFunctors} [VCountingLogicG K V GF]
variable {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- Rocq's local notation `own := sp_own (sp_i := vcounting_sp_inG)`. -/
noncomputable abbrev vcOwn (γ : Pos) (p : VKP K V) : IProp GF :=
  spOwn (B := ListPerm (K × V)) γ p

/-- `vcounting.v`'s `vc_f`. -/
noncomputable def vcF (R : K → V → IProp GF) (b : ListPerm (K × V)) : IProp GF :=
  iprop([∗mset] kv ∈ b, R kv.1 kv.2)

/-- `vcounting.v`'s `vc_sto`. -/
noncomputable def vcSto (γ : Pos) (R : K → V → IProp GF) : IProp GF :=
  spSto (P := VKP K V) γ (vcF R)

/-- `vcounting.v`'s `vc_empty`: the counter of `k`, storing nothing. -/
noncomputable def vcEmpty (γ : Pos) (k : K) : IProp GF :=
  vcOwn γ (VKP.single k (Vco.VCnt (V := V) 0 none))

/-- `vcounting.v`'s `vc_counter`. -/
noncomputable def vcCounter (γ : Pos) (k : K) (v : V) (n : Nat) : IProp GF :=
  vcOwn γ (VKP.single k (.VCnt (n : Int) (some v)))

/-- `vcounting.v`'s `vc_ref`. -/
noncomputable def vcRef (γ : Pos) (k : K) (v : V) : IProp GF :=
  vcOwn γ (VKP.single k (.VRefs 0 v))

/-- `vcounting.v`'s `vc_refn`: `n` references. -/
noncomputable def vcRefn (γ : Pos) (k : K) (v : V) (n : Nat) : IProp GF :=
  iprop([∗list] x ∈ List.replicate n (vcRef γ k v), x)

/-- `vcounting.v`'s `vc_sto_persistent`. -/
instance vc_sto_persistent (γ : Pos) (R : K → V → IProp GF) : Persistent (vcSto γ R) := by
  unfold vcSto
  infer_instance

/-- `vcounting.v`'s `vc_empty_timeless`. -/
instance vc_empty_timeless (γ : Pos) (k : K) : BI.Timeless (vcEmpty (V := V) (GF := GF) γ k) := by
  unfold vcEmpty vcOwn
  infer_instance

/-- `vcounting.v`'s `vc_counter_timeless`. -/
instance vc_counter_timeless (γ : Pos) (k : K) (v : V) (n : Nat) :
    BI.Timeless (vcCounter (GF := GF) γ k v n) := by
  unfold vcCounter vcOwn
  infer_instance

/-- `vcounting.v`'s `vc_ref_timeless`. -/
instance vc_ref_timeless (γ : Pos) (k : K) (v : V) :
    BI.Timeless (vcRef (GF := GF) γ k v) := by
  unfold vcRef vcOwn
  infer_instance

/-- `vcounting.v`'s `vc_refn_timeless`. -/
instance vc_refn_timeless (γ : Pos) (k : K) (v : V) (n : Nat) :
    BI.Timeless (vcRefn (GF := GF) γ k v n) := by
  unfold vcRefn
  induction n with
  | zero => exact ⟨Affine.affine.trans except0_intro⟩
  | succ n ih => exact inferInstanceAs (BI.Timeless iprop(_ ∗ _))

omit [VCountingLogicG K V GF] [InvGS_gen hlc GF] in
/-- `vcounting.v`'s `vc_f_wf`. -/
theorem vc_f_wf (R : K → V → IProp GF) : wfPropMap (vcF R) := by
  refine ⟨(bigSepMS_empty.trans true_emp.symm).to_eq, fun a b _ => ?_⟩
  exact ((bigSepMS_disjUnion (MS := ListPerm (K × V))).trans .rfl).to_eq

omit [VCountingLogicG K V GF] [InvGS_gen hlc GF] in
/-- `vcounting.v`'s `vc_f_mset`. -/
theorem vc_f_mset (R : K → V → IProp GF) (kvs : List (K × V)) :
    vcF R (vcMset kvs) ⊣⊢ iprop([∗list] kv ∈ kvs, R kv.1 kv.2) := by
  unfold vcF
  induction kvs with
  | nil => exact bigSepMS_empty.trans (bigSepL_nil (Φ := fun _ (kv : K × V) => R kv.1 kv.2)).symm
  | cons kv kvs ih =>
    refine .trans (bigSepMS_disjUnion (MS := ListPerm (K × V))) ?_
    exact sep_congr bigSepMS_singleton ih

/-- `vcounting.v`'s `own_els` (a `Local Lemma`). -/
theorem own_els (γ : Pos) (els : List (K × Vco V)) :
    vcOwn (GF := GF) γ (vkpEls els) ⊣⊢
      iprop(vcOwn γ (HasUnit.unit : VKP K V) ∗
        [∗list] e ∈ els, vcOwn γ (VKP.single e.1 e.2)) := by
  induction els with
  | nil => exact sep_emp.symm
  | cons e els ih =>
    refine .trans (sp_own_op (B := ListPerm (K × V)) _ _ γ) ?_
    refine .trans (sep_congr_right ih) ?_
    refine .trans sep_assoc.symm ?_
    refine .trans (sep_congr_left sep_comm) ?_
    exact sep_assoc

/-- `vcounting.v`'s `own_single_op` (a `Local Lemma`). -/
theorem own_single_op (γ : Pos) (k : K) (c1 c2 : Vco V) :
    iprop(vcOwn (GF := GF) γ (VKP.single k c1) ∗ vcOwn γ (VKP.single k c2)) ⊣⊢
      vcOwn γ (VKP.single k (vcoOp c1 c2)) := by
  refine .trans (sp_own_op (B := ListPerm (K × V)) _ _ γ).symm
    (proper_sp_own (B := ListPerm (K × V)) γ ?_)
  refine VKP.ext fun k' => ?_
  show vkpGet ((VKP.single k c1 : VKP K V) • VKP.single k c2) k' = vkpGet _ k'
  rw [vkp_get_op, vkp_get_singleton, vkp_get_singleton, vkp_get_singleton]
  by_cases h : k = k'
  · simp only [h, reduceIte]
  · simp only [h, reduceIte]; rfl

/-- `vcounting.v`'s `own_single_valid` (a `Local Lemma`). -/
theorem own_single_valid (γ : Pos) (k : K) (c : Vco V) :
    vcOwn (GF := GF) γ (VKP.single k c) ⊢ ⌜∃ c' : Vco V, vcoInv (vcoOp c c')⌝ := by
  refine (sp_own_valid (B := ListPerm (K × V)) γ _).trans (pure_mono ?_)
  rintro ⟨q, b, hinv, -⟩
  refine ⟨vkpGet q k, ?_⟩
  have hk := hinv k
  rw [show (sp_inv (VKP.single k c • q) : Prop) = ∀ k', vcoInv (vkpGet (VKP.single k c • q) k')
    from rfl] at hinv
  have := hinv k
  rwa [vkp_get_op, vkp_get_singleton, ite_eq_left rfl] at this

/-- `vcounting.v`'s `vkp_els_const` (a `Local Lemma`). -/
theorem vkp_els_const (ks : List K) (c : Vco V) (k : K) (hnd : ks.Nodup) :
    vkpGet (vkpEls (ks.map fun k => (k, c))) k = if k ∈ ks then c else .VUnit := by
  by_cases hin : k ∈ ks
  · rw [ite_eq_left hin]
    refine vkp_els_get _ k c ?_ ?_
    · rwa [fst_fmap_pair_id (fun _ : K => c)]
    · exact List.mem_map_of_mem (f := fun k => (k, c)) hin
  · rw [ite_eq_right hin]
    refine vkp_els_get_notin _ k ?_
    rwa [fst_fmap_pair_id (fun _ : K => c)]

/-- `vcounting.v`'s `vc_alloc`. -/
theorem vc_alloc (R : K → V → IProp GF) (E : CoPset) (N : Namespace) (ks : List K)
    (hnd : ks.Nodup) :
    ⊢ |={E}=> ∃ γ : Pos, ⌜γ ∈ (↑N : CoPset)⌝ ∗ vcSto γ R ∗
      iprop([∗list] k ∈ ks, vcEmpty (V := V) γ k) := by
  have hpi : sp_rel (vkpEls (ks.map fun k => (k, Vco.VCnt (0 : Int) (none : Option V))))
      (HasUnit.unit : ListPerm (K × V)) := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [show vkpGet (vkpEls (ks.map fun k => (k, Vco.VCnt (0 : Int) (none : Option V)))) k
        = _ from vkp_els_const ks _ k hnd]
      by_cases h : k ∈ ks <;> simp [h, vcoInv]
    · refine LawfulMultiSet.ext fun kv => ?_
      obtain ⟨k, v⟩ := kv
      rw [multiplicity_vkp_interp, vkp_els_const ks _ k hnd]
      by_cases h : k ∈ ks <;> simp [h, vcoMult, kb_unit_eq, multiplicity_empty]
  have h := sp_alloc_ns (B := ListPerm (K × V))
    (vkpEls (ks.map fun k => (k, Vco.VCnt (0 : Int) (none : Option V))))
    (HasUnit.unit : ListPerm (K × V)) (vcF R) E N hpi (vc_f_wf R)
  have hv : (emp : IProp GF) ⊢ vcF R (HasUnit.unit : ListPerm (K × V)) := by
    rw [(vc_f_wf R).1]; exact true_intro
  refine (hv.trans (wand_entails h)).trans
    (fupd_mono (exists_mono fun γ => sep_mono_right (sep_mono_right ?_)))
  refine ((own_els γ _).mp.trans sep_elim_right).trans ?_
  rw [bigSepL_map]
  exact .rfl

/-- `vcounting.v`'s `vc_issue`. -/
theorem vc_issue (γ : Pos) (k : K) (v : V) (n : Nat) :
    vcCounter (GF := GF) γ k v n ⊣⊢ iprop(vcCounter γ k v (n + 1) ∗ vcRef γ k v) := by
  refine .trans ?_ (own_single_op γ k (.VCnt ((n + 1 : Nat) : Int) (some v)) (.VRefs 0 v)).symm
  refine proper_sp_own (B := ListPerm (K × V)) γ ?_
  refine VKP.ext fun k' => ?_
  show vkpGet (VKP.single k _) k' = vkpGet (VKP.single k _) k'
  rw [vkp_get_singleton, vkp_get_singleton]
  by_cases h : k = k'
  · simp only [h, reduceIte, vcoOp, Vco.VCnt.injEq, and_true]
    omega
  · simp only [h, reduceIte]

/-- `vcounting.v`'s `vc_issue_n`. -/
theorem vc_issue_n (γ : Pos) (k : K) (v : V) (n m : Nat) :
    vcCounter (GF := GF) γ k v m ⊣⊢ iprop(vcCounter γ k v (n + m) ∗ vcRefn γ k v n) := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact sep_emp.symm
  | succ n ih =>
    refine .trans ih ?_
    refine .trans (sep_congr_left (vc_issue γ k v (n + m))) ?_
    refine .trans sep_assoc ?_
    refine sep_congr ?_ ?_
    · exact proper_sp_own (B := ListPerm (K × V)) γ (by congr 2; omega)
    · unfold vcRefn
      rw [List.replicate_succ]
      exact .rfl

omit [DecidableEq K] in
/-- `vcounting.v`'s `vkp_frame_cnt` (a `Local Lemma`): the storage of a frame `q` at a key `k`
whose state is valid with a counter. -/
theorem vkp_frame_cnt (q : VKP K V) (k : K) (z : Int) (o : Option V)
    (h : vcoInv (vcoOp (.VCnt z o) (vkpGet q k))) :
    vkpGet q k = .VUnit ∨ ∃ (n : Nat) (w : V), vkpGet q k = .VRefs n w ∧ o = some w := by
  cases hq : vkpGet q k with
  | VUnit => exact Or.inl rfl
  | VRefs n w =>
    refine Or.inr ⟨n, w, rfl, ?_⟩
    rw [hq] at h
    simp only [vcoOp] at h
    by_cases ho : o = some w
    · exact ho
    · rw [ite_eq_right ho] at h; exact absurd h (by simp [vcoInv])
  | VCnt z' o' => rw [hq] at h; exact absurd h (by simp [vcoOp, vcoInv])
  | VBot => rw [hq] at h; exact absurd h (by simp [vcoOp, vcoInv])

/-- `vcounting.v`'s `vc_deposit`. -/
theorem vc_deposit (γ : Pos) (R : K → V → IProp GF) (k : K) (v : V) :
    vcSto γ R ⊢ iprop(vcEmpty (V := V) γ k ∗ R k v) ={({γ} : CoPset)}=∗ vcCounter γ k v 0 := by
  have hs : vcF R ({(k, v)} : ListPerm (K × V)) ⊣⊢ R k v := by
    unfold vcF; exact bigSepMS_singleton
  have hex : storageProtocolDeposit (VKP.single k (Vco.VCnt 0 none))
      (VKP.single k (Vco.VCnt 0 (some v))) ({(k, v)} : ListPerm (K × V)) := by
    refine (eq_storage_protocol_deposit_ii _ _ _).mpr ?_
    intro q hq
    have hk : vcoInv (vcoOp (Vco.VCnt 0 none) (vkpGet q k)) := by
      have h := hq k
      rwa [vkp_get_op, vkp_get_singleton, ite_eq_left rfl] at h
    have hu : vkpGet q k = Vco.VUnit := by
      rcases vkp_frame_cnt q k 0 none hk with h | ⟨n, w, _, hcon⟩
      · exact h
      · exact absurd hcon (by simp)
    refine ⟨fun k' => ?_, trivial, ?_⟩
    · have h := hq k'
      rw [vkp_get_op, vkp_get_singleton] at h
      rw [vkp_get_op, vkp_get_singleton]
      by_cases hkk : k = k'
      · subst hkk
        rw [ite_eq_left rfl, hu]
        exact rfl
      · rw [ite_eq_right hkk] at h
        rw [ite_eq_right hkk]
        exact h
    · refine LawfulMultiSet.ext fun kv => ?_
      obtain ⟨k', v'⟩ := kv
      rw [kb_op_eq, multiplicity_disjUnion, multiplicity_vkp_interp, multiplicity_vkp_interp,
        vkp_get_op, vkp_get_op, vkp_get_singleton, vkp_get_singleton]
      by_cases hkk : k = k'
      · subst hkk
        rw [ite_eq_left rfl, ite_eq_left rfl, hu]
        by_cases hvv : v' = v
        · subst hvv
          rw [multiplicity_singleton_eq]
          simp [vcoOp, vcoMult]
        · rw [multiplicity_singleton_ne (by simp [hvv])]
          simp [vcoOp, vcoMult, hvv]
      · rw [ite_eq_right hkk, ite_eq_right hkk,
          multiplicity_singleton_ne (by simp; grind)]
        simp [vcoOp]
  exact (sp_deposit (B := ListPerm (K × V)) (VKP.single k (Vco.VCnt 0 none))
    (VKP.single k (Vco.VCnt 0 (some v))) ({(k, v)} : ListPerm (K × V)) γ (vcF R) hex).trans
    (wand_mono_left (sep_mono_right (hs.mpr.trans later_intro)))

/-- `vcounting.v`'s `vc_withdraw`. -/
theorem vc_withdraw (γ : Pos) (R : K → V → IProp GF) (k : K) (v : V) :
    vcSto γ R ⊢ vcCounter γ k v 0 ={({γ} : CoPset)}=∗
      iprop(vcEmpty (V := V) γ k ∗ iprop(▷ R k v)) := by
  have hs : vcF R ({(k, v)} : ListPerm (K × V)) ⊣⊢ R k v := by
    unfold vcF; exact bigSepMS_singleton
  have hex : storageProtocolWithdraw (VKP.single k (Vco.VCnt (0 : Int) (some v)))
      (VKP.single k (Vco.VCnt 0 none)) ({(k, v)} : ListPerm (K × V)) := by
    refine (eq_storage_protocol_withdraw_ii _ _ _).mpr ?_
    intro q hq
    have hk : vcoInv (vcoOp (Vco.VCnt (0 : Int) (some v)) (vkpGet q k)) := by
      have h := hq k
      rwa [vkp_get_op, vkp_get_singleton, ite_eq_left rfl] at h
    have hu : vkpGet q k = Vco.VUnit := by
      rcases vkp_frame_cnt q k 0 (some v) hk with h | ⟨n, w, hq', heq⟩
      · exact h
      · exfalso
        rw [hq'] at hk
        obtain rfl : w = v := (Option.some.inj heq).symm
        simp [vcoOp, vcoInv] at hk
        omega
    refine ⟨fun k' => ?_, ?_⟩
    · have h := hq k'
      rw [vkp_get_op, vkp_get_singleton] at h
      rw [vkp_get_op, vkp_get_singleton]
      by_cases hkk : k = k'
      · subst hkk
        rw [ite_eq_left rfl, hu]
        exact rfl
      · rw [ite_eq_right hkk] at h
        rw [ite_eq_right hkk]
        exact h
    · refine LawfulMultiSet.ext fun kv => ?_
      obtain ⟨k', v'⟩ := kv
      rw [kb_op_eq, multiplicity_disjUnion, multiplicity_vkp_interp, multiplicity_vkp_interp,
        vkp_get_op, vkp_get_op, vkp_get_singleton, vkp_get_singleton]
      by_cases hkk : k = k'
      · subst hkk
        rw [ite_eq_left rfl, ite_eq_left rfl, hu]
        by_cases hvv : v' = v
        · subst hvv
          rw [multiplicity_singleton_eq]
          simp [vcoOp, vcoMult]
        · rw [multiplicity_singleton_ne (by simp [hvv])]
          simp [vcoOp, vcoMult, hvv]
      · rw [ite_eq_right hkk, ite_eq_right hkk,
          multiplicity_singleton_ne (by simp; grind)]
        simp [vcoOp]
  exact (sp_withdraw (B := ListPerm (K × V)) (VKP.single k (Vco.VCnt (0 : Int) (some v)))
    (VKP.single k (Vco.VCnt 0 none)) ({(k, v)} : ListPerm (K × V)) γ (vcF R) hex).trans
    (wand_mono_right (fupd_mono (sep_mono_right (later_mono hs.mp))))

/-- `vcounting.v`'s `vc_exchange`: the counter at 1 and its reference give the stored resource
back. -/
theorem vc_exchange (γ : Pos) (R : K → V → IProp GF) (k : K) (v : V) :
    vcSto γ R ⊢ iprop(vcCounter γ k v 1 ∗ vcRef γ k v) ={({γ} : CoPset)}=∗
      iprop(vcEmpty (V := V) γ k ∗ iprop(▷ R k v)) := by
  refine (vc_withdraw γ R k v).trans (wand_mono_left ?_)
  exact (vc_issue γ k v 0).mpr

/-- `vcounting.v`'s `vc_return`: a new resource (at any value) gives the counter at 1 and its
reference. -/
theorem vc_return (γ : Pos) (R : K → V → IProp GF) (k : K) (v : V) :
    vcSto γ R ⊢ iprop(vcEmpty (V := V) γ k ∗ R k v) ={({γ} : CoPset)}=∗
      iprop(vcCounter γ k v 1 ∗ vcRef γ k v) := by
  refine (vc_deposit γ R k v).trans (wand_mono_right (fupd_mono ?_))
  exact (vc_issue γ k v 0).mp

/-- `vcounting.v`'s `vc_fold`: the counter at `n` and `n` references give the stored resource
back. -/
theorem vc_fold (γ : Pos) (R : K → V → IProp GF) (k : K) (v : V) (n : Nat) :
    vcSto γ R ⊢ iprop(vcCounter γ k v n ∗ vcRefn γ k v n) ={({γ} : CoPset)}=∗
      iprop(vcEmpty (V := V) γ k ∗ iprop(▷ R k v)) := by
  refine (vc_withdraw γ R k v).trans (wand_mono_left ?_)
  have h := vc_issue_n (GF := GF) γ k v n 0
  rw [Nat.add_zero] at h
  exact h.mpr

/-! ### Agreement, positivity and exclusivity -/

set_option linter.unusedSimpArgs false in
/-- `vcounting.v`'s `vc_agree`. -/
theorem vc_agree (γ : Pos) (k : K) (v v' : V) (n : Nat) :
    ⊢ iprop(vcCounter (GF := GF) γ k v n -∗ vcRef γ k v' -∗ ⌜v = v'⌝) := by
  refine BI.wand_intro (emp_sep.mp.trans (BI.wand_intro ?_))
  refine ((own_single_op γ k _ _).mp.trans (own_single_valid γ k _)).trans (pure_mono ?_)
  rintro ⟨c', hc⟩
  by_cases h : v = v'
  · exact h
  · exfalso
    simp only [vcoOp, ite_eq_right (show ¬(some v = some v') by simpa using h)] at hc
    cases c' <;> simp_all [vcoOp, vcoInv]

set_option linter.unusedSimpArgs false in
/-- `vcounting.v`'s `vc_ref_agree`. -/
theorem vc_ref_agree (γ : Pos) (k : K) (v v' : V) :
    ⊢ iprop(vcRef (GF := GF) γ k v -∗ vcRef γ k v' -∗ ⌜v = v'⌝) := by
  refine BI.wand_intro (emp_sep.mp.trans (BI.wand_intro ?_))
  refine ((own_single_op γ k _ _).mp.trans (own_single_valid γ k _)).trans (pure_mono ?_)
  rintro ⟨c', hc⟩
  by_cases h : v = v'
  · exact h
  · exfalso
    simp only [vcoOp, ite_eq_right h] at hc
    cases c' <;> simp_all [vcoOp, vcoInv]

/-- `vcounting.v`'s `vc_ref_pos`: a reference is counted. -/
theorem vc_ref_pos (γ : Pos) (k : K) (v : V) (n : Nat) :
    ⊢ iprop(vcCounter (GF := GF) γ k v n -∗ vcRef γ k v -∗ ⌜1 ≤ n⌝) := by
  refine BI.wand_intro (emp_sep.mp.trans (BI.wand_intro ?_))
  refine ((own_single_op γ k _ _).mp.trans (own_single_valid γ k _)).trans (pure_mono ?_)
  rintro ⟨c', hc⟩
  cases c' <;> grind [vcoOp, vcoInv]

/-- `vcounting.v`'s `vc_counter_excl`. -/
theorem vc_counter_excl (γ : Pos) (k : K) (v v' : V) (n n' : Nat) :
    ⊢ iprop(vcCounter (GF := GF) γ k v n -∗ vcCounter γ k v' n' -∗ False) := by
  refine BI.wand_intro (emp_sep.mp.trans (BI.wand_intro ?_))
  refine ((own_single_op γ k _ _).mp.trans (own_single_valid γ k _)).trans (pure_false ?_).mp
  rintro ⟨c', hc⟩
  cases c' <;> simp_all [vcoOp, vcoInv]

/-- `vcounting.v`'s `vc_empty_excl`. -/
theorem vc_empty_excl (γ : Pos) (k : K) :
    ⊢ iprop(vcEmpty (V := V) (GF := GF) γ k -∗ vcEmpty (V := V) γ k -∗ False) := by
  refine BI.wand_intro (emp_sep.mp.trans (BI.wand_intro ?_))
  refine ((own_single_op γ k _ _).mp.trans (own_single_valid γ k _)).trans (pure_false ?_).mp
  rintro ⟨c', hc⟩
  cases c' <;> simp_all [vcoOp, vcoInv]

/-- `vcounting.v`'s `vc_empty_counter`. -/
theorem vc_empty_counter (γ : Pos) (k : K) (v : V) (n : Nat) :
    ⊢ iprop(vcEmpty (V := V) (GF := GF) γ k -∗ vcCounter γ k v n -∗ False) := by
  refine BI.wand_intro (emp_sep.mp.trans (BI.wand_intro ?_))
  refine ((own_single_op γ k _ _).mp.trans (own_single_valid γ k _)).trans (pure_false ?_).mp
  rintro ⟨c', hc⟩
  cases c' <;> simp_all [vcoOp, vcoInv]

/-- `vcounting.v`'s `vc_empty_ref`. -/
theorem vc_empty_ref (γ : Pos) (k : K) (v : V) :
    ⊢ iprop(vcEmpty (V := V) (GF := GF) γ k -∗ vcRef γ k v -∗ False) := by
  refine BI.wand_intro (emp_sep.mp.trans (BI.wand_intro ?_))
  refine ((own_single_op γ k _ _).mp.trans (own_single_valid γ k _)).trans (pure_false ?_).mp
  rintro ⟨c', hc⟩
  cases c' <;> simp_all [vcoOp, vcoInv]

/-! ### The batched guards -/

/-- `vcounting.v`'s `vc_guard_els` (a `Local Lemma`): elements of distinct keys, each one
ensuring that its key stores the resource at its value. -/
theorem vc_guard_els (γ : Pos) (R : K → V → IProp GF) (els : List ((K × V) × Vco V))
    (hnd : ((els.map Prod.fst).map Prod.fst).Nodup)
    (hc : ∀ (k : K) (v : V) (c : Vco V), ((k, v), c) ∈ els →
      ∀ c' : Vco V, vcoInv (vcoOp c c') → ∃ z : Int, vcoOp c c' = .VCnt z (some v)) :
    vcSto γ R ⊢
      (iprop([∗list] e ∈ els, vcOwn γ (VKP.single e.1.1 e.2)) &&{({γ} : CoPset)}&&>
        iprop(▷ [∗list] e ∈ els, R e.1.1 e.1.2)) := by
  have hmapeq : ((els.map fun e : (K × V) × Vco V => (e.1.1, e.2)).map Prod.fst)
      = (els.map Prod.fst).map Prod.fst := by
    rw [List.map_map, List.map_map]
    rfl
  have hndf : ((els.map fun e : (K × V) × Vco V => (e.1.1, e.2)).map Prod.fst).Nodup :=
    hmapeq ▸ hnd
  have hnd1 : (els.map Prod.fst).Nodup := nodup_of_nodup_map Prod.fst hnd
  have hM : vcOwn (GF := GF) γ (vkpEls (els.map fun e : (K × V) × Vco V => (e.1.1, e.2))) ⊣⊢
      iprop(vcOwn γ (HasUnit.unit : VKP K V) ∗
        [∗list] e ∈ els, vcOwn γ (VKP.single e.1.1 e.2)) := by
    refine (own_els γ _).trans ?_
    rw [bigSepL_map]
    exact .rfl
  have hG1 : vcSto γ R ⊢
      iprop(([∗list] e ∈ els, vcOwn γ (VKP.single e.1.1 e.2)) &&{({γ} : CoPset)}&&>
        vcOwn γ (vkpEls (els.map fun e : (K × V) × Vco V => (e.1.1, e.2)))) := by
    refine (intuitionistic_intuitionistically_alias.mpr.trans
      (intuitionistically_mono (BI.wand_intro ?_))).trans (guards_weaken _ _ _)
    rw [hM.to_eq]
    exact ((sep_mono_left (sp_own_unit (B := ListPerm (K × V)) γ (vcF R))).trans
      sep_emp.mpr).trans
      (sep_mono_right (BI.wand_intro (emp_sep.mp.trans sep_elim_right)))
  have hguards : storageProtocolGuards
      (vkpEls (els.map fun e : (K × V) × Vco V => (e.1.1, e.2)))
      (vcMset (els.map Prod.fst)) := by
    refine (eq_storage_protocol_guards_ii _ _).mpr ?_
    intro q hq
    refine ⟨(sp_interp ((vkpEls (els.map fun e : (K × V) × Vco V => (e.1.1, e.2))) • q)
      : ListPerm (K × V)) \ vcMset (els.map Prod.fst), ?_⟩
    refine disjUnion_difference_of_subseteq ?_
    intro kv
    obtain ⟨k, v⟩ := kv
    rw [multiplicity_vc_mset _ _ hnd1, multiplicity_vkp_interp]
    by_cases hin : (k, v) ∈ els.map Prod.fst
    · rw [ite_eq_left hin]
      obtain ⟨e, hmem, heq⟩ := List.mem_map.mp hin
      have hmem' : ((k, v), e.2) ∈ els := by
        have : e = ((k, v), e.2) := by
          obtain ⟨e1, e2⟩ := e
          simp only [Prod.mk.injEq]
          exact ⟨heq, trivial⟩
        rwa [← this]
      have hget : vkpGet (vkpEls (els.map fun e : (K × V) × Vco V => (e.1.1, e.2))) k = e.2 := by
        refine vkp_els_get _ k e.2 hndf ?_
        refine List.mem_map.mpr ⟨((k, v), e.2), hmem', ?_⟩
        rfl
      have hinv : vcoInv (vcoOp e.2 (vkpGet q k)) := by
        have h := hq k
        rwa [vkp_get_op, hget] at h
      obtain ⟨z, hz⟩ := hc k v e.2 hmem' (vkpGet q k) hinv
      rw [vkp_get_op, hget, hz]
      simp [vcoMult]
    · rw [ite_eq_right hin]
      omega
  have hG2 := sp_guard (B := ListPerm (K × V))
    (vkpEls (els.map fun e : (K × V) × Vco V => (e.1.1, e.2)))
    (vcMset (els.map Prod.fst)) γ ({γ} : CoPset) (vcF R) hguards
    (Std.LawfulSet.mem_singleton.mpr rfl)
  have hrhs : vcF R (vcMset (els.map Prod.fst)) = iprop([∗list] e ∈ els, R e.1.1 e.1.2) :=
    (vc_f_mset R (els.map Prod.fst)).to_eq.trans (bigSepL_map Prod.fst)
  rw [← hrhs]
  refine (persistent_sep_dup.mp.trans (sep_mono hG1 hG2)).trans ?_
  exact ((sep_mono_left (emp_sep.mpr.trans (sep_mono_left
    (guards_transitive ({γ} : CoPset) _ _ _)))).trans (sep_mono_left wand_elim_left)).trans
    wand_elim_left

/-- `vcounting.v`'s `vc_refs_guard`: the references of distinct keys guard their stored
resources. -/
theorem vc_refs_guard (γ : Pos) (R : K → V → IProp GF) (kvs : List (K × V))
    (hnd : (kvs.map Prod.fst).Nodup) :
    vcSto γ R ⊢
      (iprop([∗list] kv ∈ kvs, vcRef γ kv.1 kv.2) &&{({γ} : CoPset)}&&>
        iprop(▷ [∗list] kv ∈ kvs, R kv.1 kv.2)) := by
  have he : ((kvs.map fun kv : K × V => (kv, Vco.VRefs 0 kv.2)).map Prod.fst) = kvs :=
    fst_fmap_pair_id (fun kv : K × V => Vco.VRefs 0 kv.2) kvs
  have hnd' : (((kvs.map fun kv : K × V => (kv, Vco.VRefs 0 kv.2)).map Prod.fst).map
      Prod.fst).Nodup := by rw [he]; exact hnd
  have hc' : ∀ (k : K) (v : V) (c : Vco V),
      ((k, v), c) ∈ (kvs.map fun kv : K × V => (kv, Vco.VRefs 0 kv.2)) →
      ∀ c' : Vco V, vcoInv (vcoOp c c') → ∃ z : Int, vcoOp c c' = .VCnt z (some v) := by
    intro k v c hmem c' hinv
    obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hmem
    rw [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases c' with
    | VUnit => exact absurd hinv (by simp [vcoOp, vcoInv])
    | VRefs m w => exact absurd hinv (by simp only [vcoOp]; grind [vcoInv])
    | VBot => exact absurd hinv (by simp [vcoOp, vcoInv])
    | VCnt z o =>
      by_cases ho : o = some ((k, v) : K × V).2
      · exact ⟨z - 1, by simp [vcoOp, ho]⟩
      · exact absurd hinv (by simp only [vcoOp, ite_eq_right ho]; simp [vcoInv])
  have h := vc_guard_els γ R (kvs.map fun kv : K × V => (kv, Vco.VRefs 0 kv.2)) hnd' hc'
  rw [bigSepL_map, bigSepL_map] at h
  exact h

/-- `vcounting.v`'s `vc_counters_guard`: the counters of distinct keys (at any counts) guard
their stored resources. -/
theorem vc_counters_guard (γ : Pos) (R : K → V → IProp GF) (kvns : List ((K × V) × Nat))
    (hnd : ((kvns.map Prod.fst).map Prod.fst).Nodup) :
    vcSto γ R ⊢
      (iprop([∗list] e ∈ kvns, vcCounter γ e.1.1 e.1.2 e.2) &&{({γ} : CoPset)}&&>
        iprop(▷ [∗list] e ∈ kvns, R e.1.1 e.1.2)) := by
  have he : ((kvns.map fun e : (K × V) × Nat =>
      (e.1, Vco.VCnt (e.2 : Int) (some e.1.2))).map Prod.fst) = kvns.map Prod.fst :=
    fst_fmap_pair Prod.fst (fun e : (K × V) × Nat => Vco.VCnt (e.2 : Int) (some e.1.2)) kvns
  have hnd' : (((kvns.map fun e : (K × V) × Nat =>
      (e.1, Vco.VCnt (e.2 : Int) (some e.1.2))).map Prod.fst).map Prod.fst).Nodup := by
    rw [he]; exact hnd
  have hc' : ∀ (k : K) (v : V) (c : Vco V),
      ((k, v), c) ∈ (kvns.map fun e : (K × V) × Nat =>
        (e.1, Vco.VCnt (e.2 : Int) (some e.1.2))) →
      ∀ c' : Vco V, vcoInv (vcoOp c c') → ∃ z : Int, vcoOp c c' = .VCnt z (some v) := by
    intro k v c hmem c' hinv
    obtain ⟨e, hmemE, heq⟩ := List.mem_map.mp hmem
    obtain ⟨⟨k', v'⟩, n'⟩ := e
    rw [Prod.mk.injEq] at heq
    obtain ⟨heq1, rfl⟩ := heq
    rw [Prod.mk.injEq] at heq1
    obtain ⟨rfl, rfl⟩ := heq1
    cases c' with
    | VUnit => exact ⟨(n' : Int), rfl⟩
    | VBot => exact absurd hinv (by simp [vcoOp, vcoInv])
    | VCnt z o => exact absurd hinv (by simp [vcoOp, vcoInv])
    | VRefs m w =>
      by_cases ho : (some v' : Option V) = some w
      · exact ⟨(n' : Int) - ((m + 1 : Nat) : Int), by simp [vcoOp, ho]⟩
      · exact absurd hinv (by simp only [vcoOp, ite_eq_right ho]; simp [vcoInv])
  have h := vc_guard_els γ R (kvns.map fun e : (K × V) × Nat =>
    (e.1, Vco.VCnt (e.2 : Int) (some e.1.2))) hnd' hc'
  rw [bigSepL_map, bigSepL_map] at h
  exact h

/-- `vcounting.v`'s `vc_ref_guard`. -/
theorem vc_ref_guard (γ : Pos) (R : K → V → IProp GF) (k : K) (v : V) :
    vcSto γ R ⊢ (vcRef γ k v &&{({γ} : CoPset)}&&> iprop(▷ R k v)) := by
  have h := vc_refs_guard γ R [(k, v)] (by simp)
  rw [bigSepL_singleton.to_eq, bigSepL_singleton.to_eq] at h
  exact h

/-- `vcounting.v`'s `vc_counter_guard`. -/
theorem vc_counter_guard (γ : Pos) (R : K → V → IProp GF) (k : K) (v : V) (n : Nat) :
    vcSto γ R ⊢ (vcCounter γ k v n &&{({γ} : CoPset)}&&> iprop(▷ R k v)) := by
  have h := vc_counters_guard γ R [((k, v), n)] (by simp)
  rw [bigSepL_singleton.to_eq, bigSepL_singleton.to_eq] at h
  exact h

/-! ### Batched updates over lists of keys -/

/-- Shared plumbing for Rocq's `iApply big_sepL_fupd; iApply (big_sepL_impl with "L")` idiom:
a persistent `X` that updates each element of a list pointwise updates the whole big-op. -/
private theorem fupd_bigSepL_pointwise {A : Type} (X : IProp GF) [Persistent X]
    (Φ Ψ : A → IProp GF) (E : CoPset) (l : List A)
    (h : ∀ a, X ⊢ Φ a ={E}=∗ Ψ a) :
    X ⊢ iprop([∗list] a ∈ l, Φ a) ={E}=∗ iprop([∗list] a ∈ l, Ψ a) := by
  induction l with
  | nil => exact BI.wand_intro (sep_elim_right.trans fupd_intro)
  | cons a l ih =>
    refine BI.wand_intro ?_
    refine ((sep_mono_left persistent_sep_dup.mp).trans sep_sep_sep_comm.mp).trans ?_
    refine (sep_mono ((sep_mono_left (h a)).trans wand_elim_left)
      ((sep_mono_left ih).trans wand_elim_left)).trans ?_
    exact fupd_sep

/-- `vcounting.v`'s `vc_deposit_l`. -/
theorem vc_deposit_l (γ : Pos) (R : K → V → IProp GF) (kvs : List (K × V)) :
    vcSto γ R ⊢ iprop([∗list] kv ∈ kvs, (vcEmpty (V := V) γ kv.1 ∗ R kv.1 kv.2))
      ={({γ} : CoPset)}=∗ iprop([∗list] kv ∈ kvs, vcCounter γ kv.1 kv.2 0) := by
  exact fupd_bigSepL_pointwise _ _ _ _ kvs fun kv => vc_deposit γ R kv.1 kv.2

/-- `vcounting.v`'s `vc_withdraw_l`. -/
theorem vc_withdraw_l (γ : Pos) (R : K → V → IProp GF) (kvs : List (K × V)) :
    vcSto γ R ⊢ iprop([∗list] kv ∈ kvs, vcCounter γ kv.1 kv.2 0)
      ={({γ} : CoPset)}=∗ iprop([∗list] kv ∈ kvs, (vcEmpty (V := V) γ kv.1 ∗ ▷ R kv.1 kv.2)) := by
  exact fupd_bigSepL_pointwise _ _ _ _ kvs fun kv => vc_withdraw γ R kv.1 kv.2

/-- `vcounting.v`'s `vc_exchange_l`. -/
theorem vc_exchange_l (γ : Pos) (R : K → V → IProp GF) (kvs : List (K × V)) :
    vcSto γ R ⊢ iprop([∗list] kv ∈ kvs, (vcCounter γ kv.1 kv.2 1 ∗ vcRef γ kv.1 kv.2))
      ={({γ} : CoPset)}=∗ iprop([∗list] kv ∈ kvs, (vcEmpty (V := V) γ kv.1 ∗ ▷ R kv.1 kv.2)) := by
  exact fupd_bigSepL_pointwise _ _ _ _ kvs fun kv => vc_exchange γ R kv.1 kv.2

/-- `vcounting.v`'s `vc_return_l`. -/
theorem vc_return_l (γ : Pos) (R : K → V → IProp GF) (kvs : List (K × V)) :
    vcSto γ R ⊢ iprop([∗list] kv ∈ kvs, (vcEmpty (V := V) γ kv.1 ∗ R kv.1 kv.2))
      ={({γ} : CoPset)}=∗
      iprop([∗list] kv ∈ kvs, (vcCounter γ kv.1 kv.2 1 ∗ vcRef γ kv.1 kv.2)) := by
  exact fupd_bigSepL_pointwise _ _ _ _ kvs fun kv => vc_return γ R kv.1 kv.2

/-- `vcounting.v`'s `vc_fold_l`. -/
theorem vc_fold_l (γ : Pos) (R : K → V → IProp GF) (kvns : List ((K × V) × Nat)) :
    vcSto γ R ⊢
      iprop([∗list] e ∈ kvns, (vcCounter γ e.1.1 e.1.2 e.2 ∗ vcRefn γ e.1.1 e.1.2 e.2))
      ={({γ} : CoPset)}=∗ iprop([∗list] e ∈ kvns, (vcEmpty (V := V) γ e.1.1 ∗ ▷ R e.1.1 e.1.2)) := by
  exact fupd_bigSepL_pointwise _ _ _ _ kvns fun e => vc_fold γ R e.1.1 e.1.2 e.2

end VCounting

end VerusBelt.Guarding.Lib
