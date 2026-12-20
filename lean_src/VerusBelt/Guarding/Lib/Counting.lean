/-
Port of `src/guarding/lib/counting.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws
public import VerusBelt.Guarding.StorageProtocol.Protocol

@[expose] public section

/-!
# `guarding.lib.counting` — keyed counting permissions

Leaf's counting protocol lifted pointwise to a finite map of keys, so that one global
instance serves every key. For a key `k` and a family `R : K → iProp`, the laws are:

* `cnt_deposit`: `R k` can be deposited, giving the counter `cntCounter γ k 0`;
* `cnt_withdraw`: the counter at `0` gives `R k` back;
* `cnt_issue`: `cntCounter γ k n ⊣⊢ cntCounter γ k (n+1) ∗ cntRef γ k`;
* `cnt_ref_guard`, `cnt_counter_guard`: a reference and a counter guard `R k`.

## Representation notes / deviations from the Rocq source

* **`KP` is a finitely-supported function, not a `gmap` with a custom setoid.** Rocq defines
  `Inductive KP := KP_of (m : gmap K Co)` and then equips it with the *coarse* equivalence
  `kp_equiv p q := ∀ k, kp_get p k = kp_get q k`, which is strictly coarser than equality of
  the underlying maps (`KP_of ∅` and `KP_of {[k := Refs 0]}` are `≡` but not `=`).
  iris-lean's OFEs are **Leibniz** — there is no setoid `≡` — so a `gmap` carrier would give
  the *wrong* (too fine) equality. The port therefore takes

  ```lean
  structure KP (K) where
    get : K → Co
    fin : ∃ l : List K, ∀ k, get k ≠ .Refs 0 → k ∈ l
  ```

  whose Lean equality **is** Rocq's `kp_equiv` (`KP.ext`, by `funext` plus proof
  irrelevance). `kp_get` is the `get` field. Rocq's constructor `KP_of` is only ever applied
  to `∅` and to a singleton `{[k := c]}` in this development, which port to `ε` and
  `KP.single k c`; `KP.Equiv` / `kp_equivalence` are recorded for the name correspondence.
* **`gmultiset K` is `Iris.Std.ListPerm K`**, with the base-algebra operations of Rocq's
  `kb_op` / `kb_unit` / `kb_valid` / `kb_pcore` installed as the `HasOp` / `HasUnit` /
  `HasValid` / `HasPCore` instances (Rocq declares them `Local Instance`; Lean has no
  module-local instances that survive into the importing `VCounting` port, so they are
  global here). Equality of `ListPerm` *is* multiset equality (it is a `Quotient`), so Rocq's
  `gmultiset_eq` / `leibniz_equiv_iff` steps become `Iris.Std.LawfulMultiSet.ext`.
* **Rocq's `RAMixin` has no Lean counterpart.** `assoc`/`comm` live in `Iris.HasOp`,
  `pcore_idem` in `Iris.HasPCore`, and the `Proper` fields are vacuous under a Leibniz OFE;
  `kp_ra_mixin` and `kb_ra_mixin` record the three laws that remain.
* **`counting_logicΣ` / `subG_counting_logicΣ` have no counterpart** — iris-lean
  `#rocq_ignore`s `subG` ("Superseded by `ElemG`"), exactly as for `sp_logicΣ`; a client
  supplies `[CountingLogicG K GF]`, i.e. `[ElemG GF (AuthCF (InvedProtocol (KP K)))]`.
* **`Countable K` becomes `DecidableEq K`.** The `gmap` carrier is gone, so the only thing
  needed of `K` is decidable equality (for `KP.single` and for `ListPerm K`'s
  `multiplicity`).

## Correspondence table

| Rocq (`guarding.lib.counting`)    | Lean                                        |
| --------------------------------- | ------------------------------------------- |
| `Co`, `Refs`, `Counters`           | `Co`, `Co.Refs`, `Co.Counters`               |
| `co_op`, `co_inv`, `co_interp`     | `coOp`, `coInv`, `coInterp`                  |
| `KP`, `KP_of`, `kp_get`            | `KP`, `KP.mk` / `KP.single`, `kpGet`         |
| `kp_op`/`kp_unit`/`kp_valid`/…     | the `HasOp`/`HasUnit`/`HasValid`/… instances |
| `kb_op`/`kb_unit`/`kb_valid`/…     | the same instances at `Iris.Std.ListPerm K`  |
| `nrep`, `kp_interp_map`            | `nrep`, `kpInterpMap`                        |
| `cnt_storage_mixin`                | `cnt_storage_mixin`                          |
| `counting_logicG`                  | `CountingLogicG`                             |
| `cnt_f`, `cnt_sto`, `cnt_counter`, `cnt_ref` | `cntF`, `cntSto`, `cntCounter`, `cntRef` |
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI Iris.ORA OFE Iris.Std
open Iris.BI.BigSepMS
open VerusBelt.Guarding VerusBelt.Guarding.Internal VerusBelt.Guarding.StorageProtocol
open InvedProtocol (Nah Inved)

local stepindex Nat

/-! ## The per-key state `Co` -/

/-- `counting.v`'s `Co`.

`Counters z c`: the sum `z` of the counters minus the outstanding references, and the
number `c` of counters minus one. -/
inductive Co where
  | Refs (n : Nat) : Co
  | Counters (z : Int) (c : Nat) : Co
  deriving DecidableEq

/-- `counting.v`'s `co_inhabited`. -/
instance co_inhabited : Inhabited Co := ⟨.Refs 0⟩

/-- `counting.v`'s `co_op`. -/
def coOp : Co → Co → Co
  | .Refs a, .Refs b => .Refs (a + b)
  | .Refs a, .Counters z c => .Counters (z - (a : Int)) c
  | .Counters z c, .Refs a => .Counters (z - (a : Int)) c
  | .Counters z c, .Counters z' c' => .Counters (z + z') (c + c' + 1)

/-- `counting.v`'s `co_inv`. -/
def coInv : Co → Prop
  | .Refs n => n = 0
  | .Counters z _ => z = 0

/-- `counting.v`'s `co_interp`. -/
def coInterp : Co → Nat
  | .Refs _ => 0
  | .Counters _ c => c + 1

/-- `counting.v`'s `co_op_assoc`. -/
theorem co_op_assoc (x y z : Co) : coOp x (coOp y z) = coOp (coOp x y) z := by
  cases x <;> cases y <;> cases z <;> simp [coOp] <;> omega

/-- `counting.v`'s `co_op_comm`. -/
theorem co_op_comm (x y : Co) : coOp x y = coOp y x := by
  cases x <;> cases y <;> simp [coOp] <;> omega

/-- `counting.v`'s `co_op_unit_r`. -/
theorem co_op_unit_r (x : Co) : coOp x (.Refs 0) = x := by
  cases x <;> simp [coOp]

/-- `counting.v`'s `co_op_unit_l`. -/
theorem co_op_unit_l (x : Co) : coOp (.Refs 0) x = x := by
  rw [co_op_comm]; exact co_op_unit_r x

/-- `counting.v`'s `co_interp_op`. -/
theorem co_interp_op (x y : Co) : coInterp (coOp x y) = coInterp x + coInterp y := by
  cases x <;> cases y <;> simp [coOp, coInterp] <;> omega

/-! ## The protocol monoid `KP` -/

/-- `counting.v`'s `KP`: a finite map of keys to `Co`, up to `Refs 0` entries.

Represented as a finitely-supported function so that Lean equality coincides with Rocq's
`kp_equiv`; see the module docstring. -/
structure KP (K : Type) where
  /-- The state at each key (`Rocq`: `kp_get`). -/
  get : K → Co
  /-- Finiteness of the support, i.e. the `gmap` of the Rocq source. -/
  fin : ∃ l : List K, ∀ k, get k ≠ .Refs 0 → k ∈ l

namespace KP

variable {K : Type}

@[ext] theorem ext {p q : KP K} (h : ∀ k, p.get k = q.get k) : p = q := by
  cases p with
  | mk g1 h1 => cases q with
    | mk g2 h2 =>
      have hg : g1 = g2 := funext h
      subst hg
      rfl

end KP

/-- `counting.v`'s `kp_get`. -/
def kpGet {K : Type} (p : KP K) (k : K) : Co := p.get k

section KPAlgebra

variable {K : Type}

/-- `counting.v`'s `kp_op`. -/
instance kp_op : HasOp (KP K) where
  op p q :=
    { get := fun k => coOp (p.get k) (q.get k)
      fin := by
        obtain ⟨l1, h1⟩ := p.fin
        obtain ⟨l2, h2⟩ := q.fin
        refine ⟨l1 ++ l2, fun k hk => ?_⟩
        rw [List.mem_append]
        by_cases hp : p.get k = .Refs 0
        · refine Or.inr (h2 k fun hq => hk ?_)
          rw [hp, hq]; rfl
        · exact Or.inl (h1 k hp) }
  assoc := KP.ext fun k => co_op_assoc _ _ _
  comm := KP.ext fun k => co_op_comm _ _

/-- `counting.v`'s `kp_unit`. -/
instance kp_unit : HasUnit (KP K) where
  unit := { get := fun _ => .Refs 0, fin := ⟨[], fun _ h => absurd rfl h⟩ }

/-- `counting.v`'s `kp_valid`. -/
instance kp_valid : HasValid (KP K) where
  Valid _ := True

/-- `counting.v`'s `kp_pcore`. -/
instance kp_pcore : HasPCore (KP K) where
  pcore _ := none
  pcore_idem h := by exact absurd h (by simp)

/-- `counting.v`'s `kp_inv`. -/
instance kp_inv : SPInv (KP K) where
  sp_inv p := ∀ k, coInv (kpGet p k)

/-- `counting.v`'s `kp_equiv`, recorded for the name correspondence.

iris-lean's OFEs are Leibniz, so there is no setoid to install; with the finitely-supported
function representation this relation *is* Lean equality (`KP.equiv_iff_eq`). -/
def KP.Equiv (p q : KP K) : Prop := ∀ k, kpGet p k = kpGet q k

theorem KP.equiv_iff_eq {p q : KP K} : KP.Equiv p q ↔ p = q :=
  ⟨fun h => KP.ext h, fun h _ => h ▸ rfl⟩

/-- `counting.v`'s `kp_equivalence`. -/
theorem kp_equivalence : Equivalence (KP.Equiv (K := K)) where
  refl _ _ := rfl
  symm h k := (h k).symm
  trans h1 h2 k := (h1 k).trans (h2 k)

/-- `counting.v`'s `kp_get_op`. -/
theorem kp_get_op (p q : KP K) (k : K) : kpGet (p • q) k = coOp (kpGet p k) (kpGet q k) := rfl

/-- `counting.v`'s `kp_get_unit`. -/
theorem kp_get_unit (k : K) : kpGet (HasUnit.unit : KP K) k = .Refs 0 := rfl

variable [DecidableEq K]

/-- Rocq's `KP_of {[k := c]}`: the protocol element with `c` at `k` and `Refs 0` elsewhere. -/
def KP.single (k : K) (c : Co) : KP K where
  get k' := if k = k' then c else .Refs 0
  fin := ⟨[k], by
    intro k' hk'
    by_cases h : k = k'
    · subst h; exact List.mem_cons_self
    · exact absurd (by simp [h]) hk'⟩

/-- `counting.v`'s `kp_get_singleton`. -/
theorem kp_get_singleton (k : K) (c : Co) (k' : K) :
    kpGet (KP.single k c) k' = if k = k' then c else .Refs 0 := rfl

end KPAlgebra

/-- `counting.v`'s `kp_ra_mixin`.

Rocq's `RAMixin` record has no Lean counterpart (`#rocq_ignore RAMixin`): `assoc`/`comm`
live in `Iris.HasOp`, `pcore_idem` in `Iris.HasPCore`, and the three `Proper` fields are
vacuous because iris-lean's OFE equivalence is Lean equality. The three remaining laws are
recorded here. -/
theorem kp_ra_mixin {K : Type} :
    (∀ {x cx : KP K}, HasPCore.pcore x = some cx → cx • x = x) ∧
    (∀ {x y cx : KP K}, x ≼ y → HasPCore.pcore x = some cx →
      ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy) ∧
    (∀ {x y : KP K}, ✓ (x • y) → ✓ x) :=
  ⟨fun h => absurd h (by simp [HasPCore.pcore]), fun _ h => absurd h (by simp [HasPCore.pcore]),
    fun _ => trivial⟩

/-! ## The storage monoid: multisets of keys -/

section Base

variable {A : Type} [DecidableEq A]

open MultiSet

/-- `counting.v`'s `kb_op` (a `Local Instance`): composition of storage contents is multiset
sum. -/
instance kb_op : HasOp (ListPerm A) where
  op := MultiSet.disjUnion
  assoc := disjUnion_assoc.symm
  comm := disjUnion_comm

/-- `counting.v`'s `kb_pcore` (a `Local Instance`). -/
instance kb_pcore : HasPCore (ListPerm A) where
  pcore _ := none
  pcore_idem h := by exact absurd h (by simp)

/-- `counting.v`'s `kb_valid` (a `Local Instance`). -/
instance kb_valid : HasValid (ListPerm A) where
  Valid _ := True

/-- `counting.v`'s `kb_unit` (a `Local Instance`). -/
instance kb_unit : HasUnit (ListPerm A) where
  unit := ∅

theorem kb_op_eq (X Y : ListPerm A) : (X • Y) = X ⊎ Y := rfl

omit [DecidableEq A] in
theorem kb_unit_eq : (HasUnit.unit : ListPerm A) = ∅ := rfl

/-- `counting.v`'s `kb_ra_mixin`. See `kp_ra_mixin` for why `RAMixin` is not a record. -/
theorem kb_ra_mixin :
    (∀ {x cx : ListPerm A}, HasPCore.pcore x = some cx → cx • x = x) ∧
    (∀ {x y cx : ListPerm A}, x ≼ y → HasPCore.pcore x = some cx →
      ∃ cy, HasPCore.pcore y = some cy ∧ cx ≼ cy) ∧
    (∀ {x y : ListPerm A}, ✓ (x • y) → ✓ x) :=
  ⟨fun h => absurd h (by simp [HasPCore.pcore]), fun _ h => absurd h (by simp [HasPCore.pcore]),
    fun _ => trivial⟩

end Base

/-! ## The interpretation -/

section Interp

variable {K : Type} [DecidableEq K]

open MultiSet

/-- `counting.v`'s `nrep`: `n` copies of `k`. -/
def nrep (k : K) : Nat → ListPerm K
  | 0 => ∅
  | n + 1 => {k} ⊎ nrep k n

/-- `counting.v`'s `multiplicity_nrep`. -/
theorem multiplicity_nrep (k : K) (n : Nat) (k' : K) :
    MultiSet.multiplicity k' (nrep k n) = if k' = k then n else 0 := by
  induction n with
  | zero => rw [nrep, multiplicity_empty]; split <;> rfl
  | succ n ih =>
    rw [nrep, multiplicity_disjUnion, ih]
    by_cases h : k' = k
    · subst h; rw [multiplicity_singleton_eq]; simp; omega
    · rw [multiplicity_singleton_ne h]; simp [h]

/-- `counting.v`'s `kp_interp_map`.

Rocq folds over the underlying `gmap`; here the carrier is a finitely-supported function, so
the fold runs over a (duplicate-free) covering list of the support. The characterisation that
matters is `multiplicity_kp_interp`. -/
noncomputable def kpInterpMap (p : KP K) : ListPerm K :=
  ListPerm.ofList ((Classical.choose p.fin).eraseDups.flatMap
    fun k => List.replicate (coInterp (p.get k)) k)

/-- `counting.v`'s `kp_interp`. -/
noncomputable instance kp_interp : SPInterp (KP K) (ListPerm K) where
  sp_interp := kpInterpMap

/-- `counting.v`'s `multiplicity_kp_interp`. -/
theorem multiplicity_kp_interp (p : KP K) (k : K) :
    MultiSet.multiplicity k (sp_interp p : ListPerm K) = coInterp (kpGet p k) := by
  show MultiSet.multiplicity k (kpInterpMap p) = _
  rw [kpInterpMap, ListPerm.multiplicity_ofList]
  obtain ⟨l, hl⟩ : ∃ l : List K, l = (Classical.choose p.fin).eraseDups := ⟨_, rfl⟩
  have hnd : l.Nodup := hl ▸ List.nodup_eraseDups
  have hcov : ∀ k', p.get k' ≠ .Refs 0 → k' ∈ l := by
    intro k' hk'
    rw [hl, List.mem_eraseDups]
    exact Classical.choose_spec p.fin k' hk'
  rw [← hl]
  have hcount : ∀ (m : List K), m.Nodup →
      (m.flatMap fun j => List.replicate (coInterp (p.get j)) j).count k
        = if k ∈ m then coInterp (p.get k) else 0 := by
    intro m
    induction m with
    | nil => intro _; simp
    | cons a m ih =>
      intro hm
      rw [List.nodup_cons] at hm
      rw [List.flatMap_cons, List.count_append, ih hm.2, List.count_replicate]
      by_cases hak : k = a
      · subst hak
        simp [hm.1]
      · simp [hak, Ne.symm hak]
  rw [hcount l hnd]
  by_cases hk : k ∈ l
  · simp [hk, kpGet]
  · by_cases hget : p.get k = .Refs 0
    · simp [hk, kpGet, hget, coInterp]
    · exact absurd (hcov k hget) hk

/-- `counting.v`'s `kp_interp_proper`.

`Proper ((≡) ==> (≡)) sp_interp` is vacuous in Lean: `≡` on `KP K` and on `ListPerm K` are
both Lean equality, so this is `congrArg`. -/
theorem kp_interp_proper {p q : KP K} (h : KP.Equiv p q) :
    (sp_interp p : ListPerm K) = sp_interp q :=
  congrArg _ (KP.equiv_iff_eq.mp h)

/-- `counting.v`'s `kp_storage_mixin_ii`. -/
instance kp_storage_mixin_ii : StorageMixinII (KP K) (ListPerm K) where
  protocol_pcore_op_left_ii h := absurd h (by simp [HasPCore.pcore])
  protocol_pcore_mono_ii _ h := absurd h (by simp [HasPCore.pcore])
  protocol_valid_op_left_ii _ := trivial
  base_pcore_op_left_ii h := absurd h (by simp [HasPCore.pcore])
  base_pcore_mono_ii _ h := absurd h (by simp [HasPCore.pcore])
  base_valid_op_left_ii _ := trivial
  protocol_unit_left_id_ii := KP.ext fun k => co_op_unit_l _
  base_unit_left_id_ii := disjUnion_empty_left
  interp_val_ii _ _ := trivial

/-- `counting.v`'s `cnt_storage_mixin`. -/
theorem cnt_storage_mixin : StorageMixin (KP K) (ListPerm K) := inferInstance

end Interp

/-! ## The counting logic -/

/-- `counting.v`'s `counting_logicG` (and, vacuously, `counting_logicΣ` /
`subG_counting_logicΣ`).

```coq
Class counting_logicG (K: Type) `{Countable K} Σ := {
  #[local] counting_sp_inG :: sp_logicG (cnt_storage_mixin (K:=K)) Σ
}.
```

iris-lean `#rocq_ignore`s `subG` ("Superseded by `ElemG`"), so `counting_logicΣ` and
`subG_counting_logicΣ` have no counterpart. -/
class CountingLogicG (K : Type) [DecidableEq K] (GF : BundledGFunctors) where
  counting_sp_inG : ElemG GF (AuthCF (InvedProtocol (KP K)))

attribute [reducible, instance] CountingLogicG.counting_sp_inG

section Counting

variable {K : Type} [DecidableEq K]
variable {GF : BundledGFunctors} [CountingLogicG K GF]
variable {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- `counting.v`'s `cnt_f`: the interpretation of stored contents. -/
noncomputable def cntF (R : K → IProp GF) (b : ListPerm K) : IProp GF := iprop([∗mset] k ∈ b, R k)

/-- `counting.v`'s `cnt_sto`. -/
noncomputable def cntSto (γ : Pos) (R : K → IProp GF) : IProp GF := spSto (P := KP K) γ (cntF R)

/-- `counting.v`'s `cnt_counter`: `n` references for `k` are out. -/
noncomputable def cntCounter (γ : Pos) (k : K) (n : Nat) : IProp GF :=
  spOwn (B := ListPerm K) γ (KP.single k (.Counters (n : Int) 0))

/-- `counting.v`'s `cnt_ref`. -/
noncomputable def cntRef (γ : Pos) (k : K) : IProp GF :=
  spOwn (B := ListPerm K) γ (KP.single k (.Refs 1))

/-- `counting.v`'s `cnt_sto_persistent`. -/
instance cnt_sto_persistent (γ : Pos) (R : K → IProp GF) : Persistent (cntSto γ R) := by
  unfold cntSto
  infer_instance

/-- `counting.v`'s `cnt_counter_timeless`. -/
instance cnt_counter_timeless (γ : Pos) (k : K) (n : Nat) :
    BI.Timeless (cntCounter (GF := GF) γ k n) := by
  unfold cntCounter
  infer_instance

/-- `counting.v`'s `cnt_ref_timeless`. -/
instance cnt_ref_timeless (γ : Pos) (k : K) : BI.Timeless (cntRef (GF := GF) γ k) := by
  unfold cntRef
  infer_instance

omit [CountingLogicG K GF] [InvGS_gen hlc GF] in
/-- `counting.v`'s `cnt_f_wf`. -/
theorem cnt_f_wf (R : K → IProp GF) : wfPropMap (cntF R) := by
  refine ⟨(bigSepMS_empty.trans true_emp.symm).to_eq, fun a b _ => ?_⟩
  exact ((bigSepMS_disjUnion (MS := ListPerm K)).trans .rfl).to_eq

/-- `counting.v`'s `cnt_alloc`. -/
theorem cnt_alloc (R : K → IProp GF) (E : CoPset) (N : Namespace) :
    ⊢ |={E}=> ∃ γ : Pos, ⌜γ ∈ (↑N : CoPset)⌝ ∗ cntSto γ R := by
  have hpi : sp_rel (HasUnit.unit : KP K) (HasUnit.unit : ListPerm K) := by
    refine ⟨fun _ => rfl, ?_⟩
    refine LawfulMultiSet.ext fun k => ?_
    rw [multiplicity_kp_interp]
    rfl
  have h := sp_alloc_ns (B := ListPerm K) (HasUnit.unit : KP K) (HasUnit.unit : ListPerm K)
    (cntF R) E N hpi (cnt_f_wf R)
  have hv : (emp : IProp GF) ⊢ cntF R (HasUnit.unit : ListPerm K) := by
    rw [(cnt_f_wf R).1]; exact true_intro
  exact (hv.trans (wand_entails h)).trans
    (fupd_mono (exists_mono fun _ => sep_mono_right sep_elim_left))

/-- `counting.v`'s `cnt_issue`. -/
theorem cnt_issue (γ : Pos) (k : K) (n : Nat) :
    cntCounter (GF := GF) γ k n ⊣⊢ iprop(cntCounter γ k (n + 1) ∗ cntRef γ k) := by
  unfold cntCounter cntRef
  refine .trans (proper_sp_own (B := ListPerm K) γ ?_) (sp_own_op (B := ListPerm K) _ _ γ)
  refine KP.ext fun k' => ?_
  show kpGet _ k' = kpGet (_ • _) k'
  rw [kp_get_op, kp_get_singleton, kp_get_singleton, kp_get_singleton]
  by_cases h : k = k'
  · subst h
    simp only [reduceIte, coOp, Co.Counters.injEq]
    exact ⟨by omega, trivial⟩
  · simp only [h, reduceIte, coOp]

omit [CountingLogicG K GF] [InvGS_gen hlc GF] in
/-- `counting.v`'s `multiplicity_kb_op` (a `Local Lemma`). -/
theorem multiplicity_kb_op (X Y : ListPerm K) (k : K) :
    MultiSet.multiplicity k (X • Y) =
      MultiSet.multiplicity k X + MultiSet.multiplicity k Y :=
  multiplicity_disjUnion

/-- `counting.v`'s `cnt_deposit`. -/
theorem cnt_deposit (γ : Pos) (R : K → IProp GF) (k : K) :
    cntSto γ R ⊢ R k ={({γ} : CoPset)}=∗ cntCounter γ k 0 := by
  have hex : storageProtocolDeposit (HasUnit.unit : KP K) (KP.single k (.Counters 0 0))
      ({k} : ListPerm K) := by
    refine (eq_storage_protocol_deposit_ii _ _ _).mpr ?_
    intro q hq
    refine ⟨fun k' => ?_, trivial, ?_⟩
    · have h := hq k'
      rw [kp_get_op, kp_get_unit, co_op_unit_l] at h
      rw [kp_get_op, kp_get_singleton]
      by_cases hk : k = k'
      · subst hk
        rw [ite_eq_left rfl]
        revert h
        cases hc : kpGet q k <;> simp [coOp, coInv] <;> omega
      · rw [ite_eq_right hk, co_op_unit_l]
        exact h
    · refine LawfulMultiSet.ext fun kv => ?_
      rw [kb_op_eq, multiplicity_disjUnion, multiplicity_kp_interp, multiplicity_kp_interp,
        kp_get_op, kp_get_unit, co_op_unit_l, kp_get_op, kp_get_singleton]
      by_cases hk : k = kv
      · subst hk
        rw [ite_eq_left rfl, multiplicity_singleton_eq]
        cases hc : kpGet q k <;> simp [coOp, coInterp] <;> omega
      · rw [ite_eq_right hk, co_op_unit_l, multiplicity_singleton_ne (Ne.symm hk)]
        omega
  have hD := sp_deposit (B := ListPerm K) (HasUnit.unit : KP K)
    (KP.single k (.Counters 0 0)) ({k} : ListPerm K) γ (cntF R) hex
  refine BI.wand_intro ?_
  refine ((sep_mono_left persistent_sep_dup.mp).trans sep_assoc.mp).trans ?_
  refine (sep_mono hD (sep_mono (sp_own_unit (B := ListPerm K) γ (cntF R))
    (bigSepMS_singleton.mpr.trans later_intro))).trans wand_elim_left

/-- `counting.v`'s `cnt_withdraw`. -/
theorem cnt_withdraw (γ : Pos) (R : K → IProp GF) (k : K) :
    cntSto γ R ⊢ cntCounter γ k 0 ={({γ} : CoPset)}=∗ iprop(▷ R k) := by
  have hex : storageProtocolWithdraw (KP.single k (.Counters 0 0)) (HasUnit.unit : KP K)
      ({k} : ListPerm K) := by
    refine (eq_storage_protocol_withdraw_ii _ _ _).mpr ?_
    intro q hq
    have hk := hq k
    rw [kp_get_op, kp_get_singleton, ite_eq_left rfl] at hk
    refine ⟨fun k' => ?_, ?_⟩
    · have h := hq k'
      rw [kp_get_op, kp_get_singleton] at h
      rw [kp_get_op, kp_get_unit, co_op_unit_l]
      by_cases hkk : k = k'
      · subst hkk
        revert h
        rw [ite_eq_left rfl]
        cases hc : kpGet q k <;> simp [coOp, coInv] <;> omega
      · rw [ite_eq_right hkk, co_op_unit_l] at h
        exact h
    · refine LawfulMultiSet.ext fun kv => ?_
      rw [kb_op_eq, multiplicity_disjUnion, multiplicity_kp_interp, multiplicity_kp_interp,
        kp_get_op, kp_get_op, kp_get_singleton, kp_get_unit, co_op_unit_l]
      by_cases hkk : k = kv
      · subst hkk
        rw [ite_eq_left rfl, multiplicity_singleton_eq]
        revert hk
        generalize kpGet q k = cq
        cases cq <;> simp [coOp, coInv, coInterp] <;> omega
      · rw [ite_eq_right hkk, co_op_unit_l, multiplicity_singleton_ne (Ne.symm hkk)]
        omega
  exact (sp_withdraw (B := ListPerm K) (KP.single k (.Counters 0 0)) (HasUnit.unit : KP K)
    ({k} : ListPerm K) γ (cntF R) hex).trans
    (wand_mono_right (fupd_mono (sep_elim_right.trans (later_mono bigSepMS_singleton.mp))))

/-- `counting.v`'s `cnt_guard_gen` (a `Local Lemma`). -/
theorem cnt_guard_gen (γ : Pos) (R : K → IProp GF) (k : K) (c : Co)
    (Hc : ∀ c' : Co, coInv (coOp c c') → 0 < coInterp (coOp c c')) :
    cntSto γ R ⊢ (spOwn (B := ListPerm K) γ (KP.single k c) &&{({γ} : CoPset)}&&> iprop(▷ R k)) := by
  have hg : storageProtocolGuards (KP.single k c) ({k} : ListPerm K) := by
    refine (eq_storage_protocol_guards_ii _ _).mpr ?_
    intro q hq
    have hk := hq k
    rw [kp_get_op, kp_get_singleton, ite_eq_left rfl] at hk
    refine ⟨(sp_interp (KP.single k c • q) : ListPerm K) \ {k}, ?_⟩
    refine disjUnion_singleton_difference ?_
    rw [mem_iff_multiplicity_pos, multiplicity_kp_interp, kp_get_op,
      kp_get_singleton, ite_eq_left rfl]
    exact Hc _ hk
  have he : (R k : IProp GF) = cntF R ({k} : ListPerm K) := bigSepMS_singleton.symm.to_eq
  rw [he]
  exact sp_guard (B := ListPerm K) (KP.single k c) ({k} : ListPerm K) γ ({γ} : CoPset) (cntF R)
    hg (Std.LawfulSet.mem_singleton.mpr rfl)

/-- `counting.v`'s `cnt_ref_guard`. -/
theorem cnt_ref_guard (γ : Pos) (R : K → IProp GF) (k : K) :
    cntSto γ R ⊢ (cntRef γ k &&{({γ} : CoPset)}&&> iprop(▷ R k)) := by
  refine cnt_guard_gen γ R k (.Refs 1) ?_
  rintro (c' | ⟨z, c⟩) h <;> simp [coOp, coInv, coInterp] at h ⊢ <;> omega

/-- `counting.v`'s `cnt_counter_guard`. -/
theorem cnt_counter_guard (γ : Pos) (R : K → IProp GF) (k : K) (n : Nat) :
    cntSto γ R ⊢ (cntCounter γ k n &&{({γ} : CoPset)}&&> iprop(▷ R k)) := by
  refine cnt_guard_gen γ R k (.Counters (n : Int) 0) ?_
  rintro (c' | ⟨z, c⟩) h <;> simp [coOp, coInv, coInterp] at h ⊢ <;> omega

end Counting

end VerusBelt.Guarding.Lib
