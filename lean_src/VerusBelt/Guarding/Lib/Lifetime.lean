/-
Port of `src/guarding/lib/lifetime.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws
public import VerusBelt.Guarding.OwnAnd
public import VerusBelt.Guarding.FactoringProps

@[expose] public section

/-!
# `guarding.lib.lifetime` — the Leaf Lifetime Logic (standalone construction)

This is the guarding library's *self-contained* lifetime logic, loosely based on
RustBelt's. It is deliberately much smaller than the full development in
`src/lambda_verus/lifetime/` (ported under `VerusBelt/Lifetime/`): there are no
borrows, no inheritances and no `outlives` bookkeeping, only lifetime *tokens*
(`llftAlive`), *death witnesses* (`llftDead`) and the guard-based lifetime
inclusion `llftIncl`.

## Structure

* `LtRa` is the resource algebra: `LtOk o a d` with
  - `o : Option (LtNatSet × LtNatSet)` — the authoritative `(alive, dead)` state,
  - `a : LtNatMS` — alive tokens (**two** per alive atom),
  - `d : LtNatSet` — dead atoms (freely duplicable: composition takes `∪`).
  `LtFail` is the explicit failure element.
* `ltInv` is the global invariant a *complete* resource satisfies; `LtRa.valid'`
  says the resource can be completed to such a one.
* On top of it, `LtState γ sa sd`, `Alive γ k`, `Dead γ k`, and then the sealed
  lifetime tokens `llftAlive` / `llftDead` / `llftCtx`.

## Porting notes

* `gset nat` is `LtNatSet := Std.ExtTreeSet Nat compare`; `gmultiset nat` is
  `LtNatMS := Iris.Std.ListPerm Nat`. See the `Multisets` section of `PORTING.md`
  for the full API correspondence; the one piece of plumbing added here is
  `msOfSet` (`list_to_set_disj (elements a)`), characterised by
  `multiplicity_msOfSet`.
* `RAMixin` / `discrete_cmra_mixin` / `ltR` collapse into `Iris.CMRA.ofDiscrete`;
  `UcmraMixin` / `ltUR` into `Iris.UORA.ofUCMRAData`. `lt_equiv` and `ltO` become
  the discrete `COFE`/`OFE.Discrete` instances (iris-lean's OFE is Leibniz, so
  there is nothing to port for `Equiv`).
* `llft_logicΣ` and `subG_lt_logicΣ` are superseded by `ElemG` typeclass
  synthesis and are not ported (same decision as in `VerusBelt/Lifetime/Internals/Ra.lean`).
* The Rocq source `seal`s `llft_alive` / `llft_dead` / `llft_ctx`. Sealing is a Rocq
  performance device; here they are ordinary `def`s with `_unseal` equations that
  hold by `rfl`, exactly as `VerusBelt.Guarding.guards` does.
* Rocq's notations `@[ κ ]` and `[† κ ]` cannot be reproduced: `@[` is Lean's
  attribute syntax. `llftAlive κ` / `llftDead κ` are written out; only the
  inclusion infix `⊑` is kept (scoped).
* The Rocq proofs use the `leaf_hyp` / `leaf_goal` / `leaf_by_sep` / `leaf_open`
  tactics from `guarding/tactics.v`. Those are sugar for
  `guards_transitive_additive` + `guards_weaken_*` + `guards_open`, and their
  effect is inlined here with the lemmas from `VerusBelt/Guarding/Guard/Laws.lean`.
  `leaf_by_sep` in particular is `guards_weaken : □(P -∗ (Q ∗ (Q -∗ P))) ⊢ P &&{E}&&> Q`.

### Deviations from the Rocq source

* `llftName` takes `GF` **explicitly**: `GF` occurs in the type `GName` only through the
  instance argument, so Lean cannot infer it. Write `llftName GF`.
* `msOfSet a` names Rocq's `list_to_set_disj (elements a)`, which occurs in six
  statements; it is characterised by `mult_list_to_set_disj_in` / `_not_in` and the
  Lean-only helpers `msOfSet_empty` / `msOfSet_insert` (Rocq's `elements_empty` /
  `elements_union_singleton`).
* `llftl_incl_glb` carries an extra `[OrdIncN (IResUR GF)]` instance argument. It is
  inherited from `guards_and_point`, which in turn inherits it from
  `own_separates_out_*_point`; `OrdIncN (IResUR GF)` is *not* derivable in iris-lean
  (see `PORTING.md`), so it has to be a hypothesis.
* `pers_llft_incl` and `timeless_Alive`-style unfoldings are Lean-side plumbing: a Lean
  `def` blocks instance search where Rocq's transparent definitions do not.
* `pers_dead2` is a `theorem`, not an `instance`: `pers_dead` is already a global
  instance in Lean, and a duplicate would only make instance search ambiguous.
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI Iris.BI.BigSepS Iris.Std OFE

local stepindex Nat

/-! ## The lifetime resource algebra -/

/-- `gset nat`. -/
abbrev LtNatSet := Std.ExtTreeSet Nat compare

/-- `gmultiset nat`. -/
abbrev LtNatMS := Iris.Std.ListPerm Nat

/-- `guarding.lib.lifetime.LtRa`.

`LtOk o a d`: authoritative `(alive, dead)` state `o`, alive-token multiset `a`,
dead-atom set `d`. -/
inductive LtRa where
  | LtOk : Option (LtNatSet × LtNatSet) → LtNatMS → LtNatSet → LtRa
  | LtFail : LtRa

export LtRa (LtOk LtFail)

/-- `guarding.lib.lifetime.lt_op`. -/
def LtRa.op' : LtRa → LtRa → LtRa
  | LtOk (some o) a1 d1, LtOk none a2 d2 => LtOk (some o) (a1 ⊎ a2) (d1 ∪ d2)
  | LtOk none a1 d1, LtOk (some o) a2 d2 => LtOk (some o) (a1 ⊎ a2) (d1 ∪ d2)
  | LtOk none a1 d1, LtOk none a2 d2 => LtOk none (a1 ⊎ a2) (d1 ∪ d2)
  | _, _ => LtFail

/-- `guarding.lib.lifetime.lt_inv`.

The global invariant of a *complete* lifetime resource: the authoritative dead set
agrees with the dead component, alive and dead are disjoint, and the alive-token
multiset has multiplicity exactly `2` on alive atoms and `0` elsewhere. -/
def ltInv : LtRa → Prop
  | LtOk (some (sa, sd)) a d =>
      sd = d ∧ sa ∩ sd = ∅
      ∧ ∀ m, (m ∈ sa → MultiSet.multiplicity m a = 2)
           ∧ (m ∉ sa → MultiSet.multiplicity m a = 0)
  | _ => False

/-- `guarding.lib.lifetime.lt_valid`. -/
def LtRa.valid' (a : LtRa) : Prop := ∃ b, ltInv (a.op' b)

/-- `guarding.lib.lifetime.lt_pcore`. -/
def LtRa.pcore' : LtRa → Option LtRa
  | LtOk _ _ d1 => some (LtOk none ∅ d1)
  | LtFail => some LtFail

/-- `guarding.lib.lifetime.lt_assoc`. -/
theorem LtRa.assoc' (x y z : LtRa) : x.op' (y.op' z) = (x.op' y).op' z := by
  cases x with
  | LtFail => cases y <;> cases z <;> rfl
  | LtOk o1 a1 d1 =>
    cases y with
    | LtFail => cases z <;> cases o1 <;> rfl
    | LtOk o2 a2 d2 =>
      cases z with
      | LtFail => cases o1 <;> cases o2 <;> rfl
      | LtOk o3 a3 d3 =>
        cases o1 <;> cases o2 <;> cases o3 <;>
          simp only [LtRa.op', Std.disjUnion_assoc, LawfulSet.union_assoc]

/-- `guarding.lib.lifetime.lt_comm`. -/
theorem LtRa.comm' (x y : LtRa) : x.op' y = y.op' x := by
  cases x with
  | LtFail => cases y with
    | LtFail => rfl
    | LtOk o a d => cases o <;> rfl
  | LtOk o1 a1 d1 =>
    cases y with
    | LtFail => cases o1 <;> rfl
    | LtOk o2 a2 d2 =>
      cases o1 <;> cases o2 <;>
        simp only [LtRa.op', Std.disjUnion_comm (X := a1),
          LawfulSet.union_comm (s₁ := d1)]

instance : COFE LtRa := COFE.ofDiscrete _

/-- `guarding.lib.lifetime.lt_equiv` — iris-lean's OFE is Leibniz, so `≡` *is* `=`
and all that remains of `lt_equiv` is discreteness. -/
instance : OFE.Discrete LtRa := ⟨fun h => h⟩

/-- `guarding.lib.lifetime.lt_ra_mixin` + `guarding.lib.lifetime.ltR`
(`ltO` collapses into the `COFE` instance above). -/
instance ltCMRA : CMRA LtRa :=
  CMRA.ofDiscrete LtRa.pcore' LtRa.op' LtRa.valid'
    LtRa.assoc'
    LtRa.comm'
    (by
      -- `pcore x = some cx → cx • x = x`
      intro x cx h
      match x with
      | LtFail => cases h; rfl
      | LtOk o a d =>
        cases h
        cases o <;> simp only [LtRa.op', Std.disjUnion_empty_left, LawfulSet.union_idem])
    (by
      -- `pcore x = some cx → pcore cx = some cx`
      intro x cx h
      match x with
      | LtFail => cases h; rfl
      | LtOk o a d => cases h; rfl)
    (by
      -- `✓ (x • y) → ✓ x`
      intro x y ⟨b, hb⟩
      exact ⟨y.op' b, (LtRa.assoc' x y b).symm ▸ hb⟩)
    (by
      -- `pcore x = some cx → ∀ y, ∃ cy, pcore (x • y) = some (cx • cy)`
      intro x cx h y
      match x, y with
      | LtFail, _ => exact ⟨LtFail, by cases h; cases y <;> rfl⟩
      | LtOk o1 a1 d1, LtFail =>
        refine ⟨LtFail, ?_⟩
        cases h; cases o1 <;> rfl
      | LtOk o1 a1 d1, LtOk o2 a2 d2 =>
        cases h
        refine ⟨(match (LtOk o1 a1 d1).op' (LtOk o2 a2 d2) with
                 | LtFail => LtFail
                 | LtOk .. => LtOk none ∅ d2 : LtRa), ?_⟩
        cases o1 <;> cases o2 <;>
          simp only [LtRa.op', LtRa.pcore', Std.disjUnion_empty_left])

@[simp] theorem LtRa.op_eq {x y : LtRa} : x • y = x.op' y := rfl

@[simp] theorem LtRa.pcore_eq {x : LtRa} : ORA.pcore x = x.pcore' := rfl

@[simp] theorem LtRa.valid_eq {x : LtRa} : ✓ x ↔ x.valid' := Iff.rfl

/-- `guarding.lib.lifetime.lt_cmra_discrete`. -/
instance : ORA.Discrete LtRa where
  discrete_valid h := h

/-- Every element has a core, so the lifetime camera is total. -/
instance : IsTotal LtRa where
  total x := by cases x <;> exact ⟨_, rfl⟩

/-- `guarding.lib.lifetime.lt_unit`. -/
def ltUnit : LtRa := LtOk none ∅ ∅

/-- `guarding.lib.lifetime.lt_ucmra_mixin` + `guarding.lib.lifetime.ltUR`. -/
instance ltUCMRA : UCMRA LtRa :=
  UORA.ofUCMRAData
    { unit := LtOk none ∅ ∅
      unit_valid :=
        ⟨LtOk (some (∅, ∅)) ∅ ∅,
          LawfulSet.union_empty_left.symm, LawfulSet.inter_empty_left,
          fun _ => ⟨fun hm => absurd hm LawfulSet.mem_empty,
            fun _ => by rw [Std.disjUnion_empty_left, multiplicity_empty]⟩⟩
      unit_left_id := by
        intro x
        match x with
        | LtFail => rfl
        | LtOk o a d =>
          cases o <;>
            simp only [LtRa.op_eq, LtRa.op', Std.disjUnion_empty_left,
              LawfulSet.union_empty_left]
      pcore_unit := rfl }

/-! ### Inclusion lemmas -/

/-- `guarding.lib.lifetime.LtOk_incl_3`. -/
theorem LtOk_incl_3 (a : Option (LtNatSet × LtNatSet)) (b : LtNatMS) (d1 d2 : LtNatSet)
    (d_incl : d1 ⊆ d2) : LtOk a b d1 ≼ LtOk a b d2 := by
  refine ⟨LtOk none ∅ d2, ?_⟩
  cases a <;>
    simp only [LtRa.op_eq, LtRa.op', Std.disjUnion_empty_right,
      LawfulSet.union_subset_absorption d_incl]

/-- `guarding.lib.lifetime.multiset_subseteq_of_LtOk_incl`.

Despite the name, this is about the *dead-set* component: the left factor's dead
set is contained in that of a successful composition. -/
theorem multiset_subseteq_of_LtOk_incl
    (o0 o1 o2 : Option (LtNatSet × LtNatSet)) (a0 a1 a2 : LtNatMS) (d0 d1 d2 : LtNatSet)
    (incl : LtOk o0 a0 d0 = (LtOk o1 a1 d1) • (LtOk o2 a2 d2)) : d1 ⊆ d0 := by
  cases o1 <;> cases o2 <;> simp only [LtRa.op_eq, LtRa.op'] at incl
  · cases incl; exact LawfulSet.union_subset_left
  · cases incl; exact LawfulSet.union_subset_left
  · cases incl; exact LawfulSet.union_subset_left
  · exact absurd incl (by intro h; cases h)

/-! ### `list_to_set_disj (elements a)`

Rocq writes `list_to_set_disj (elements a)` out in six statements; it is named here,
and characterised by `mult_list_to_set_disj_in` / `_not_in` below. -/

/-- `list_to_set_disj (elements a)`: the multiset containing each element of the set
`a` exactly once. -/
def msOfSet (a : LtNatSet) : LtNatMS :=
  Iris.Std.ListPerm.ofList (LawfulFiniteSet.toList a)

/-- `guarding.lib.lifetime.mult_list_to_set_disj_not_in`. -/
theorem mult_list_to_set_disj_not_in (a : LtNatSet) (x : Nat) (not_in : x ∉ a) :
    MultiSet.multiplicity x (msOfSet a) = 0 := by
  rw [msOfSet, Iris.Std.ListPerm.multiplicity_ofList]
  exact List.count_eq_zero_of_not_mem fun h => not_in (LawfulFiniteSet.mem_toList.mp h)

/-- `guarding.lib.lifetime.mult_list_to_set_disj_in`. -/
theorem mult_list_to_set_disj_in (a : LtNatSet) (x : Nat) (is_in : x ∈ a) :
    MultiSet.multiplicity x (msOfSet a) = 1 := by
  rw [msOfSet, Iris.Std.ListPerm.multiplicity_ofList]
  exact List.Nodup.count_of_mem LawfulFiniteSet.toList_nodup
    (LawfulFiniteSet.mem_toList.mpr is_in)

/-- `msOfSet ∅ = ∅`. (Lean-side plumbing for Rocq's `elements_empty`.) -/
theorem msOfSet_empty : msOfSet ∅ = ∅ :=
  LawfulMultiSet.ext fun x => by
    rw [mult_list_to_set_disj_not_in _ _ LawfulSet.mem_empty, multiplicity_empty]

/-- Rocq's `elements_union_singleton`, transported through `list_to_set_disj`. -/
theorem msOfSet_insert {x : Nat} {T : LtNatSet} (h : x ∉ T) :
    msOfSet ({x} ∪ T) = {x} ⊎ msOfSet T :=
  LawfulMultiSet.ext fun y => by
    rw [multiplicity_disjUnion]
    by_cases hy : y = x
    · subst hy
      rw [mult_list_to_set_disj_in _ _ (LawfulSet.mem_union.mpr
            (Or.inl (LawfulSet.mem_singleton.mpr rfl))),
        multiplicity_singleton_eq, mult_list_to_set_disj_not_in _ _ h]
    · rw [multiplicity_singleton_ne hy]
      by_cases hT : y ∈ T
      · rw [mult_list_to_set_disj_in _ _ (LawfulSet.mem_union.mpr (Or.inr hT)),
          mult_list_to_set_disj_in _ _ hT]
      · rw [mult_list_to_set_disj_not_in _ _ (fun hc =>
            (LawfulSet.mem_union.mp hc).elim
              (fun h' => hy (LawfulSet.mem_singleton.mp h')) hT),
          mult_list_to_set_disj_not_in _ _ hT]

/-! ## The ghost-state classes -/

/-- `guarding.lib.lifetime.llft_logicGpreS`. -/
class LlftLogicGpreS (GF : BundledGFunctors) where
  llft_logic_inG : ElemG GF (constOF LtRa)
  exclG : ElemG GF (constOF (Excl Unit))

attribute [reducible, instance] LlftLogicGpreS.llft_logic_inG LlftLogicGpreS.exclG

/-- `guarding.lib.lifetime.llft_logicGS` (Rocq's constructor is `LlftLogicG`). -/
class LlftLogicGS (GF : BundledGFunctors) where
  llft_inG : LlftLogicGpreS GF
  llft_name : GName

attribute [reducible, instance] LlftLogicGS.llft_inG

/-- The distinguished ghost name of the lifetime logic (`llft_name`).

`GF` is explicit: it occurs in `llftName`'s type only through the instance argument,
so Lean cannot infer it. -/
abbrev llftName (GF : BundledGFunctors) [L : LlftLogicGS GF] : GName := L.llft_name

/-! ## `Section LlftHelperResources` -/

section LlftHelperResources

variable {GF : BundledGFunctors} [LlftLogicGpreS GF]
variable {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- `own γlt (a : ltUR)`. -/
abbrev iOwnLt (γ : GName) (a : LtRa) : IProp GF := iOwn (F := constOF LtRa) γ a

/-- `guarding.lib.lifetime.lt_state`. -/
def ltState (sa sd : LtNatSet) : LtRa := LtOk (some (sa, sd)) ∅ sd

/-- `guarding.lib.lifetime.LtState`. -/
def LtState (γlt : GName) (sa sd : LtNatSet) : IProp GF := iOwnLt γlt (ltState sa sd)

/-- `guarding.lib.lifetime.dead`. -/
def dead (k : Nat) : LtRa := LtOk none ∅ {k}

/-- `guarding.lib.lifetime.Dead`. -/
def Dead (γlt : GName) (k : Nat) : IProp GF := iOwnLt γlt (dead k)

/-- `guarding.lib.lifetime.alive`. -/
def alive (k : Nat) : LtRa := LtOk none {k} ∅

/-- `guarding.lib.lifetime.Alive`. -/
def Alive (γlt : GName) (k : Nat) : IProp GF := iOwnLt γlt (alive k)

/-- `guarding.lib.lifetime.lt_alloc`. -/
theorem lt_alloc : ⊢ iprop(|==> ∃ γ, LtState (GF := GF) γ ∅ ∅) := by
  refine iOwn_alloc (F := constOF LtRa) (ltState ∅ ∅) ?_
  refine ⟨LtOk none ∅ ∅, rfl, LawfulSet.inter_empty_left, fun _ => ?_⟩
  exact ⟨fun hm => absurd hm LawfulSet.mem_empty,
    fun _ => by rw [Std.disjUnion_empty_left, multiplicity_empty]⟩

/-- `guarding.lib.lifetime.update_helper`. -/
theorem update_helper (a b : LtRa) (cond : ∀ z : LtRa, ltInv (a • z) → ltInv (b • z)) :
    a ~~> b := by
  refine Update.discrete_total.mpr fun y hv => ?_
  obtain ⟨t, hay⟩ := hv
  refine ⟨t, ?_⟩
  have h1 : ltInv (a • (y • t)) := by
    show ltInv (a.op' (y.op' t))
    rw [LtRa.assoc']
    exact hay
  have h2 := cond _ h1
  show ltInv ((b.op' y).op' t)
  rw [← LtRa.assoc']
  exact h2

/-- `guarding.lib.lifetime.update_helper2`. -/
theorem update_helper2 (x y : LtRa)
    (cond : ∀ o a d, ltInv (x • LtOk o a d) → ltInv (y • LtOk o a d)) : x ~~> y := by
  refine update_helper x y fun z => ?_
  cases z with
  | LtOk o a d => exact cond o a d
  | LtFail =>
    intro lti
    refine absurd lti ?_
    cases x with
    | LtFail => exact id
    | LtOk o a d => cases o <;> exact id

/-- `guarding.lib.lifetime.new_lt`. -/
theorem new_lt (γlt : GName) (k : Nat) (sa sd : LtNatSet) (k_sa : k ∉ sa) (k_sd : k ∉ sd) :
    LtState (GF := GF) γlt sa sd ⊢
      iprop(|==> (LtState γlt (sa ∪ {k}) sd ∗ Alive γlt k ∗ Alive γlt k)) := by
  have hupd : ltState sa sd ~~> (ltState (sa ∪ {k}) sd • (alive k • alive k)) := by
    refine update_helper2 _ _ fun o a d lti => ?_
    cases o with
    | some s => exact (show False from lti).elim
    | none =>
      obtain ⟨sd_d, no_int, fm⟩ := lti
      have hd : d ⊆ sd := by
        intro x hx; rw [sd_d]; exact LawfulSet.mem_union.mpr (Or.inr hx)
      have hk_d : k ∉ d := fun h => k_sd (hd k h)
      have hfm : ∀ m, (m ∈ sa → MultiSet.multiplicity m a = 2)
                    ∧ (m ∉ sa → MultiSet.multiplicity m a = 0) := by
        intro m
        have := fm m
        rwa [Std.disjUnion_empty_left] at this
      refine ⟨?_, ?_, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
      · simpa only [LawfulSet.union_empty_left, LawfulSet.union_empty_right] using sd_d
      · refine LawfulSet.ext fun x => ?_
        have hno := congrArg (fun s : LtNatSet => x ∈ s) no_int
        simp only [LawfulSet.mem_inter, LawfulSet.mem_union, LawfulSet.mem_singleton,
          LawfulSet.mem_empty, eq_iff_iff] at hno ⊢
        grind
      · rcases LawfulSet.mem_union.mp hm with h | h
        · have hmk : m ≠ k := fun he => k_sa (he ▸ h)
          rw [Std.disjUnion_empty_left, multiplicity_disjUnion, multiplicity_disjUnion,
            multiplicity_singleton_ne hmk, (hfm m).1 h]
        · have := LawfulSet.mem_singleton.mp h
          subst this
          rw [Std.disjUnion_empty_left, multiplicity_disjUnion, multiplicity_disjUnion,
            multiplicity_singleton_eq, (hfm m).2 k_sa]
      · have hms : m ∉ sa := fun h => hm (LawfulSet.mem_union.mpr (Or.inl h))
        have hmk : m ≠ k := fun he =>
          hm (LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr he)))
        rw [Std.disjUnion_empty_left, multiplicity_disjUnion, multiplicity_disjUnion,
          multiplicity_singleton_ne hmk, (hfm m).2 hms]
  refine (iOwn_update hupd).trans (BIUpdate.mono ?_)
  exact iOwn_op.mp.trans (sep_mono_right iOwn_op.mp)

/-- `guarding.lib.lifetime.double_incl_lt_inv`. -/
theorem double_incl_lt_inv (a b z' : LtRa) (az : a ≼ z') (bz : b ≼ z') (valz : ✓ z') :
    ∃ z, a ≼ z ∧ b ≼ z ∧ ltInv z := by
  obtain ⟨t, hvalz⟩ := valz
  refine ⟨z' • t, ?_, ?_, hvalz⟩
  · obtain ⟨t1, h1⟩ := az
    exact ⟨t1 • t, by rw [h1]; exact (LtRa.assoc' a t1 t).symm⟩
  · obtain ⟨t1, h1⟩ := bz
    exact ⟨t1 • t, by rw [h1]; exact (LtRa.assoc' b t1 t).symm⟩

/-- `guarding.lib.lifetime.lt_state_incl_lt_ok`. -/
theorem lt_state_incl_lt_ok (sa sd sa1 sd1 : LtNatSet) (a : LtNatMS) (d : LtNatSet)
    (lts : ltState sa sd ≼ LtOk (some (sa1, sd1)) a d) : sa = sa1 ∧ sd = sd1 := by
  obtain ⟨t, ht⟩ := lts
  cases t with
  | LtFail => exact absurd ht (by intro h; cases h)
  | LtOk o a1 d1 =>
    cases o with
    | some o => exact absurd ht (by intro h; cases h)
    | none =>
      simp only [ltState, LtRa.op_eq, LtRa.op'] at ht
      injection ht with h1 _ _
      injection h1 with h1
      exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩

/-- `guarding.lib.lifetime.alive_incl_lt_ok`. -/
theorem alive_incl_lt_ok (k : Nat) (sa1 sd1 : LtNatSet) (a : LtNatMS) (d : LtNatSet)
    (lts : alive k ≼ LtOk (some (sa1, sd1)) a d)
    (lti : ltInv (LtOk (some (sa1, sd1)) a d)) : k ∈ sa1 := by
  obtain ⟨t, ht⟩ := lts
  cases t with
  | LtFail => exact absurd ht (by intro h; cases h)
  | LtOk o a1 d1 =>
    cases o with
    | none => exact absurd ht (by intro h; cases h)
    | some o =>
      simp only [alive, LtRa.op_eq, LtRa.op'] at ht
      injection ht with _ ha _
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨-, -, fm⟩ := lti
      have h0 := (fm k).2 hn
      rw [ha, multiplicity_disjUnion, multiplicity_singleton_eq] at h0
      omega

/-- `guarding.lib.lifetime.dead_incl_lt_ok`. -/
theorem dead_incl_lt_ok (k : Nat) (sa1 sd1 : LtNatSet) (a : LtNatMS) (d : LtNatSet)
    (lts : dead k ≼ LtOk (some (sa1, sd1)) a d)
    (lti : ltInv (LtOk (some (sa1, sd1)) a d)) : k ∈ sd1 := by
  obtain ⟨t, ht⟩ := lts
  cases t with
  | LtFail => exact absurd ht (by intro h; cases h)
  | LtOk o a1 d1 =>
    cases o with
    | none => exact absurd ht (by intro h; cases h)
    | some o =>
      simp only [dead, LtRa.op_eq, LtRa.op'] at ht
      injection ht with _ _ hd
      obtain ⟨hsde, -, -⟩ := lti
      rw [hsde, hd]
      exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_singleton.mpr rfl))

/-- `guarding.lib.lifetime.alive_dead_contradiction`. -/
theorem alive_dead_contradiction (k : Nat) (sa sd : LtNatSet) (a : LtNatMS) (d : LtNatSet)
    (lti : ltInv (LtOk (some (sa, sd)) a d)) (h1 : k ∈ sa) (h2 : k ∈ sd) : False := by
  obtain ⟨-, no_int, -⟩ := lti
  have : k ∈ (∅ : LtNatSet) := no_int ▸ LawfulSet.mem_inter.mpr ⟨h1, h2⟩
  exact LawfulSet.mem_empty this

/-- `guarding.lib.lifetime.lt_state_alive`. -/
theorem lt_state_alive (γlt : GName) (k : Nat) (sa sd : LtNatSet) :
    iprop(LtState (GF := GF) γlt sa sd ∧ Alive γlt k) ⊢ iprop(⌜k ∈ sa⌝) := by
  by_cases hk : k ∈ sa
  · exact BI.pure_intro hk
  · refine Entails.trans ?_ false_elim
    refine and_own_discrete_ucmra_contradiction (F := constOF LtRa) ?_
    intro w hw h1 h2
    obtain ⟨z, inc1, inc2, lti⟩ := double_incl_lt_inv _ _ w h1 h2 hw
    cases z with
    | LtFail => exact (show False from lti).elim
    | LtOk o a d =>
      cases o with
      | none => exact (show False from lti).elim
      | some s =>
        obtain ⟨sa1, sd1⟩ := s
        have hin := alive_incl_lt_ok k sa1 sd1 a d inc2 lti
        obtain ⟨rfl, -⟩ := lt_state_incl_lt_ok sa sd sa1 sd1 a d inc1
        exact hk hin

/-- `guarding.lib.lifetime.lt_state_dead`. -/
theorem lt_state_dead (γlt : GName) (k : Nat) (sa sd : LtNatSet) :
    iprop(LtState (GF := GF) γlt sa sd ∧ Dead γlt k) ⊢ iprop(⌜k ∈ sd⌝) := by
  by_cases hk : k ∈ sd
  · exact BI.pure_intro hk
  · refine Entails.trans ?_ false_elim
    refine and_own_discrete_ucmra_contradiction (F := constOF LtRa) ?_
    intro w hw h1 h2
    obtain ⟨z, inc1, inc2, lti⟩ := double_incl_lt_inv _ _ w h1 h2 hw
    cases z with
    | LtFail => exact (show False from lti).elim
    | LtOk o a d =>
      cases o with
      | none => exact (show False from lti).elim
      | some s =>
        obtain ⟨sa1, sd1⟩ := s
        have hin := dead_incl_lt_ok k sa1 sd1 a d inc2 lti
        obtain ⟨-, rfl⟩ := lt_state_incl_lt_ok sa sd sa1 sd1 a d inc1
        exact hk hin

/-- `guarding.lib.lifetime.lt_alive_dead_false`. -/
theorem lt_alive_dead_false (γlt : GName) (k : Nat) :
    iprop(Alive (GF := GF) γlt k ∧ Dead γlt k) ⊢ (iprop(False) : IProp GF) := by
  refine and_own_discrete_ucmra_contradiction (F := constOF LtRa) ?_
  intro w hw h1 h2
  obtain ⟨z, inc1, inc2, lti⟩ := double_incl_lt_inv _ _ w h1 h2 hw
  cases z with
  | LtFail => exact (show False from lti).elim
  | LtOk o a d =>
    cases o with
    | none => exact (show False from lti).elim
    | some s =>
      obtain ⟨sa1, sd1⟩ := s
      exact alive_dead_contradiction k sa1 sd1 a d lti
        (alive_incl_lt_ok k sa1 sd1 a d inc1 lti) (dead_incl_lt_ok k sa1 sd1 a d inc2 lti)

/-- `guarding.lib.lifetime.kill_lt`. -/
theorem kill_lt (γlt : GName) (k : Nat) (sa sd : LtNatSet) :
    iprop(LtState (GF := GF) γlt sa sd ∗ Alive γlt k ∗ Alive γlt k) ⊢
      iprop(|==> (LtState γlt (sa \ {k}) (sd ∪ {k}) ∗ Dead γlt k)) := by
  have hupd : (ltState sa sd • (alive k • alive k)) ~~>
      (ltState (sa \ {k}) (sd ∪ {k}) • dead k) := by
    refine update_helper2 _ _ fun o a d lti => ?_
    cases o with
    | some s => exact (show False from lti).elim
    | none =>
      obtain ⟨sd_d, no_int, fm⟩ := lti
      have hd : d ⊆ sd := by
        intro x hx; rw [sd_d]; exact LawfulSet.mem_union.mpr (Or.inr hx)
      have hfm : ∀ m, (m ∈ sa → MultiSet.multiplicity m ({k} ⊎ {k} : LtNatMS)
                                  + MultiSet.multiplicity m a = 2)
                    ∧ (m ∉ sa → MultiSet.multiplicity m ({k} ⊎ {k} : LtNatMS)
                                  + MultiSet.multiplicity m a = 0) := by
        intro m
        obtain ⟨f1, f2⟩ := fm m
        rw [Std.disjUnion_empty_left, multiplicity_disjUnion] at f1 f2
        exact ⟨f1, f2⟩
      refine ⟨?_, ?_, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
      · refine LawfulSet.ext fun x => ?_
        have h1 := hd x
        simp only [LawfulSet.mem_union, LawfulSet.mem_singleton] at h1 ⊢
        grind
      · refine LawfulSet.ext fun x => ?_
        have hno := congrArg (fun s : LtNatSet => x ∈ s) no_int
        have h1 := hd x
        simp only [LawfulSet.mem_inter, LawfulSet.mem_union, LawfulSet.mem_diff,
          LawfulSet.mem_singleton, LawfulSet.mem_empty, eq_iff_iff] at hno h1 ⊢
        grind
      · obtain ⟨hmsa, hmk'⟩ := LawfulSet.mem_diff.mp hm
        have hmk : m ≠ k := fun he => hmk' (LawfulSet.mem_singleton.mpr he)
        have hcount := (hfm m).1 hmsa
        rw [multiplicity_disjUnion, multiplicity_singleton_ne hmk] at hcount
        rw [Std.disjUnion_empty_left, Std.disjUnion_empty_left]
        omega
      · rw [Std.disjUnion_empty_left, Std.disjUnion_empty_left]
        by_cases hmsa : m ∈ sa
        · have hmk : m = k := by
            refine Classical.byContradiction fun hc => hm ?_
            exact LawfulSet.mem_diff.mpr ⟨hmsa, fun h => hc (LawfulSet.mem_singleton.mp h)⟩
          subst hmk
          have hcount := (hfm m).1 hmsa
          rw [multiplicity_disjUnion, multiplicity_singleton_eq] at hcount
          omega
        · have hcount := (hfm m).2 hmsa
          omega
  refine Entails.trans ?_ ((iOwn_update hupd).trans (BIUpdate.mono iOwn_op.mp))
  exact sep_mono_right iOwn_op.mpr |>.trans iOwn_op.mpr

/-- `guarding.lib.lifetime.lt_ok_none_left`. -/
theorem lt_ok_none_left (o : Option (LtNatSet × LtNatSet)) (a1 : LtNatMS) (d1 : LtNatSet)
    (a2 : LtNatMS) (d2 : LtNatSet) :
    (LtOk none a1 d1 : LtRa) • LtOk o a2 d2 = LtOk o (a1 ⊎ a2) (d1 ∪ d2) := by
  cases o <;> rfl

/-- `guarding.lib.lifetime.bigSepS_alive_equiv_own`. -/
theorem bigSepS_alive_equiv_own (γlt : GName) (a : LtNatSet) (ne_emp : a ≠ ∅) :
    iprop([∗set] k ∈ a, Alive (GF := GF) γlt k) ⊣⊢ iOwnLt γlt (LtOk none (msOfSet a) ∅) := by
  induction a using Iris.Std.FiniteSet.set_ind with
  | hemp => exact absurd rfl ne_emp
  | hadd x T hx ih =>
    rw [LawfulSet.insert_union] at *
    by_cases hT : T = ∅
    · subst hT
      rw [msOfSet_insert hx, msOfSet_empty, Std.disjUnion_empty_right,
        LawfulSet.union_empty_right]
      exact bigSepS_singleton
    · refine (bigSepS_union (LawfulSet.disjoint_singleton_left.mpr hx)).trans ?_
      refine ((sep_congr bigSepS_singleton (ih hT)).trans ?_)
      have hop : (alive x • LtOk none (msOfSet T) ∅ : LtRa)
          = LtOk none (msOfSet ({x} ∪ T)) ∅ := by
        rw [msOfSet_insert hx]
        simp only [alive, LtRa.op_eq, LtRa.op', LawfulSet.union_empty_left]
      rw [← hop]
      exact (iOwn_op (F := constOF LtRa) (γ := γlt)
        (a1 := alive x) (a2 := LtOk none (msOfSet T) ∅)).symm

/-- `guarding.lib.lifetime.multiplicity_le`. -/
theorem multiplicity_le (o1 : Option (LtNatSet × LtNatSet)) (a1 : LtNatMS) (d1 : LtNatSet)
    (o2 : Option (LtNatSet × LtNatSet)) (a2 : LtNatMS) (d2 : LtNatSet) (x : Nat)
    (incl : LtOk o1 a1 d1 ≼ LtOk o2 a2 d2) :
    MultiSet.multiplicity x a1 ≤ MultiSet.multiplicity x a2 := by
  obtain ⟨t, ht⟩ := incl
  cases t with
  | LtFail => exact absurd ht (by cases o1 <;> (intro h; cases h))
  | LtOk o3 a3 d3 =>
    have ha : a2 = a1 ⊎ a3 := by
      cases o1 <;> cases o3 <;> simp only [LtRa.op_eq, LtRa.op'] at ht
      -- `simp … at ht` already substitutes `a2` in the three successful cases; the
      -- remaining case has `ht : LtOk … = LtFail`.
      all_goals injection ht
    rw [ha, multiplicity_disjUnion]
    omega

/-- `guarding.lib.lifetime.own_and_alive`. -/
theorem own_and_alive (γlt : GName) (a1 a2 : LtNatSet) :
    iprop(iOwnLt (GF := GF) γlt (LtOk none (msOfSet a1) ∅)
      ∧ iOwnLt γlt (LtOk none (msOfSet a2) ∅)) ⊢
      iOwnLt γlt (LtOk none (msOfSet (a1 ∪ a2)) ∅) := by
  refine and_own_discrete_ucmra_specific (F := constOF LtRa) ?_
  intro w valw incl1 incl2
  match w with
  | LtFail =>
    obtain ⟨b, hb⟩ := valw
    exact absurd hb (by cases b <;> exact id)
  | LtOk o a d =>
    refine ⟨LtOk o (a \ msOfSet (a1 ∪ a2)) d, ?_⟩
    rw [lt_ok_none_left, LawfulSet.union_empty_left]
    refine congrArg (fun m => LtOk o m d) (LawfulMultiSet.ext fun x => ?_)
    rw [multiplicity_disjUnion, multiplicity_difference]
    have t1 := multiplicity_le _ _ _ _ _ _ x incl1
    have t2 := multiplicity_le _ _ _ _ _ _ x incl2
    by_cases h1 : x ∈ a1
    · rw [mult_list_to_set_disj_in _ _ h1] at t1
      rw [mult_list_to_set_disj_in _ _ (LawfulSet.mem_union.mpr (Or.inl h1))]
      omega
    · by_cases h2 : x ∈ a2
      · rw [mult_list_to_set_disj_in _ _ h2] at t2
        rw [mult_list_to_set_disj_in _ _ (LawfulSet.mem_union.mpr (Or.inr h2))]
        omega
      · rw [mult_list_to_set_disj_not_in _ _ (fun hc =>
          (LawfulSet.mem_union.mp hc).elim h1 h2)]
        omega

/-- `guarding.lib.lifetime.alive_and_bigSepS`. -/
theorem alive_and_bigSepS (γlt : GName) (a1 a2 : LtNatSet) :
    iprop(([∗set] k ∈ a1, Alive (GF := GF) γlt k) ∧ ([∗set] k ∈ a2, Alive γlt k)) ⊢
      iprop([∗set] k ∈ a1 ∪ a2, Alive γlt k) := by
  by_cases h1 : a1 = ∅
  · subst h1
    refine and_elim_r.trans ?_
    rw [LawfulSet.union_empty_left]
  by_cases h2 : a2 = ∅
  · subst h2
    refine and_elim_l.trans ?_
    rw [LawfulSet.union_empty_right]
  have hne : a1 ∪ a2 ≠ ∅ := by
    intro hc
    refine h1 (LawfulSet.ext fun x => ⟨fun hx => ?_, fun hx => absurd hx LawfulSet.mem_empty⟩)
    exact hc ▸ LawfulSet.mem_union.mpr (Or.inl hx)
  rw [(bigSepS_alive_equiv_own γlt a1 h1).to_eq, (bigSepS_alive_equiv_own γlt a2 h2).to_eq,
    (bigSepS_alive_equiv_own γlt (a1 ∪ a2) hne).to_eq]
  exact own_and_alive γlt a1 a2

/-- `guarding.lib.lifetime.pers_dead`. -/
instance pers_dead (γlt : GName) (k : Nat) : Persistent (Dead (GF := GF) γlt k) := by
  haveI : ORA.CoreId (dead k) := ⟨rfl⟩
  unfold Dead iOwnLt
  infer_instance

/-- `guarding.lib.lifetime.LtState_entails_Dead`. -/
theorem LtState_entails_Dead (γlt : GName) (k : Nat) (sa sd : LtNatSet) (ksd : k ∈ sd) :
    LtState (GF := GF) γlt sa sd ⊢ Dead γlt k := by
  have h : ltState sa sd = ltState sa sd • dead k := by
    simp only [ltState, dead, LtRa.op_eq, LtRa.op', Std.disjUnion_empty_right]
    refine congrArg (fun s => LtOk (some (sa, sd)) ∅ s) ?_
    rw [LawfulSet.union_comm, LawfulSet.union_subset_absorption]
    exact fun x hx => LawfulSet.mem_singleton.mp hx ▸ ksd
  unfold LtState Dead
  rw [h]
  exact iOwn_op.mp.trans sep_elim_right

/-- `guarding.lib.lifetime.LtState_disjoint`. -/
theorem LtState_disjoint (γlt : GName) (sa sd : LtNatSet) :
    LtState (GF := GF) γlt sa sd ⊢ iprop(⌜sa ∩ sd = ∅⌝) := by
  refine iOwn_cmraValid.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_))
  rintro ⟨t, lts⟩
  cases t with
  | LtFail => exact (show False from lts).elim
  | LtOk o a1 d1 =>
    cases o with
    | some o => exact (show False from lts).elim
    | none => exact lts.2.1

/-- `guarding.lib.lifetime.Cancel`. -/
def Cancel (γ : GName) : IProp GF := iOwn (F := constOF (Excl Unit)) γ (Excl.excl ())

/-- `guarding.lib.lifetime.new_cancel`. -/
theorem new_cancel : ⊢ iprop(|==> ∃ γ, Cancel (GF := GF) γ) :=
  iOwn_alloc (F := constOF (Excl Unit)) (Excl.excl ()) trivial

/-- `guarding.lib.lifetime.cancel_cancel_false`. -/
theorem cancel_cancel_false (γc : GName) :
    iprop(Cancel (GF := GF) γc ∗ Cancel γc) ⊢ (iprop(False) : IProp GF) := by
  refine iOwn_cmraValid_op.trans (internalCmraValid_discrete.mp.trans ?_)
  exact (pure_false ORA.not_valid_excl_op_left).mp

/-- `guarding.lib.lifetime.not_subset_eq_get`.

Rocq proves this by induction over `elements a`; classically it is immediate. -/
theorem not_subset_eq_get (a b : LtNatSet) (h : ¬(a ⊆ b)) : ∃ k, k ∈ a ∧ k ∉ b := by
  refine Classical.byContradiction fun hc => h fun x hx => ?_
  exact Classical.byContradiction fun hxb => hc ⟨x, hx, hxb⟩

end LlftHelperResources

/-! ## Plumbing

`Guard/Laws.lean` keeps these `private`; they are re-derived here (same bodies) so the
Rocq `leaf_*` tactic invocations can be inlined. -/

section Plumbing

variable {GF : BundledGFunctors}

local bi (IProp GF)

/-- `⊢ A -∗ B` from `A ⊢ B`. -/
private theorem valid_wand {A B : IProp GF} (h : A ⊢ B) : ⊢ iprop(A -∗ B) :=
  BI.wand_intro (emp_sep.mp.trans h)

/-- `⊢ A` gives `⊢ □ A`. -/
private theorem valid_intuitionistically {A : IProp GF} (h : ⊢ A) : ⊢ iprop(□ A) :=
  intuitionistically_emp.mpr.trans (intuitionistically_mono h)

/-- Turn Rocq's `⊢ A -∗ B -∗ C` spelling into `A ∗ B ⊢ C`. -/
private theorem sep_of_wand₂ {A B C : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C)) :
    iprop(A ∗ B) ⊢ C :=
  (sep_mono_left (wand_entails h)).trans wand_elim_left

/-- Feed an unconditionally valid `A` into the left of `A ∗ B ⊢ C`. -/
private theorem use_valid_left {A B C : IProp GF} (hA : ⊢ A) (h : iprop(A ∗ B) ⊢ C) : B ⊢ C :=
  (emp_sep.mpr.trans (sep_mono_left hA)).trans h

/-- Feed an unconditionally valid `B` into the right of `A ∗ B ⊢ C`. -/
private theorem use_valid_right {A B C : IProp GF} (hB : ⊢ B) (h : iprop(A ∗ B) ⊢ C) : A ⊢ C :=
  (sep_emp.mpr.trans (sep_mono_right hB)).trans h

/-- Turn Rocq's `⊢ A -∗ B -∗ C -∗ D` spelling into `A ∗ B ∗ C ⊢ D`. -/
private theorem sep_of_wand₃ {A B C D : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C -∗ D)) :
    iprop(A ∗ B ∗ C) ⊢ D :=
  ((sep_mono_left (wand_entails h)).trans sep_assoc.mpr).trans
    ((sep_mono_left wand_elim_left).trans wand_elim_left)

end Plumbing

/-! ## `Section LlftLogic` -/

/-- `guarding.lib.lifetime.NLLFT`. -/
def NLLFT : Namespace := nroot .@ "leaf-lifetime"

/-- `guarding.lib.lifetime.Lifetime`.

A lifetime is a `gset nat`. Although this is technically an implementation detail, it
makes the basic properties of `Lifetime` (decidable equality, countability) and of `⊓`
(associativity, commutativity) free. -/
abbrev Lifetime := LtNatSet

/-- `guarding.lib.lifetime.llft_intersect`.

stdpp's `Meet Lifetime` instance. iris-lean has no `Meet`/`⊓` class, so this is a plain
definition with a scoped infix notation. -/
def llftIntersect (κ1 κ2 : Lifetime) : Lifetime := κ1 ∪ κ2

@[inherit_doc] scoped infixl:68 " ⊓ " => llftIntersect

/-- `guarding.lib.lifetime.llft_empty`. -/
def llftEmpty : Lifetime := ∅

section LlftLogic

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [L : LlftLogicGS GF]

local bi (IProp GF)

/-- `guarding.lib.lifetime.llft_alive_def`. -/
def llftAliveDef (κ : Lifetime) : IProp GF :=
  iprop([∗set] k ∈ κ, Alive (GF := GF) (llftName GF) k)

/-- `guarding.lib.lifetime.llft_dead_def`. -/
def llftDeadDef (κ : Lifetime) : IProp GF :=
  iprop(∃ k, ⌜k ∈ κ⌝ ∗ Dead (GF := GF) (llftName GF) k)

/-- `guarding.lib.lifetime.llft_ctx_def`. -/
def llftCtxDef : IProp GF :=
  iprop(True) &&{(↑NLLFT : CoPset)}&&>
    iprop(∃ sa sd : LtNatSet, LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)

/-- `guarding.lib.lifetime.llft_alive` (Rocq notation `@[ κ ]`).

The lifetime token for `κ`. Note these are *not* fractional: Leaf's guarding
concepts take the place of fractions. -/
def llftAlive (κ : Lifetime) : IProp GF := llftAliveDef κ

/-- `guarding.lib.lifetime.llft_dead` (Rocq notation `[† κ ]`). -/
def llftDead (κ : Lifetime) : IProp GF := llftDeadDef κ

/-- `guarding.lib.lifetime.llft_ctx`. -/
def llftCtx : IProp GF := llftCtxDef

/-- `guarding.lib.lifetime.llft_alive_unseal`. -/
theorem llftAlive_unseal {κ : Lifetime} : llftAlive (GF := GF) κ = llftAliveDef κ := rfl

/-- `guarding.lib.lifetime.llft_dead_unseal`. -/
theorem llftDead_unseal {κ : Lifetime} : llftDead (GF := GF) κ = llftDeadDef κ := rfl

/-- `guarding.lib.lifetime.llft_ctx_unseal`. -/
theorem llftCtx_unseal : llftCtx (GF := GF) (hlc := hlc) = llftCtxDef := rfl

/-- `guarding.lib.lifetime.pers_dead2`.

Rocq re-declares the `Local Instance` `pers_dead` inside `Section LlftLogic`; in Lean
`pers_dead` is already a global instance, so this is only a cross-reference. -/
theorem pers_dead2 (γlt : GName) (k : Nat) : Persistent (Dead (GF := GF) γlt k) :=
  pers_dead γlt k

/-- `guarding.lib.lifetime.llft_incl` (Rocq infix `⊑`).

Lifetime inclusion *is*, by definition, a guard proposition. This gives an analogue of
RustBelt's "dynamic lifetime inclusion": new inclusions are derived by deriving new guard
propositions. -/
def llftIncl (κ1 κ2 : Lifetime) : IProp GF :=
  llftAlive κ1 &&{(↑NLLFT : CoPset)}&&> llftAlive κ2

@[inherit_doc] scoped infix:70 " ⊑ " => llftIncl

/-- Lean-side plumbing: Rocq sees `llft_incl` through its (transparent) definition and
picks up `guards_persistent`; in Lean the `def` blocks instance search, so the instance
is registered explicitly. -/
instance pers_llft_incl (κ1 κ2 : Lifetime) : Persistent (llftIncl (GF := GF) κ1 κ2) := by
  unfold llftIncl; infer_instance

/-! ### The lifetime logic -/

/-- `guarding.lib.lifetime.pers_llft_ctx`. -/
instance pers_llft_ctx : Persistent (llftCtx (GF := GF) (hlc := hlc)) := by
  unfold llftCtx llftCtxDef; infer_instance

/-- `guarding.lib.lifetime.pers_llft_dead`. -/
instance pers_llft_dead (κ : Lifetime) : Persistent (llftDead (GF := GF) κ) := by
  unfold llftDead llftDeadDef; infer_instance


/-- `guarding.lib.lifetime.timeless_llft_alive`. -/
instance timeless_llft_alive (κ : Lifetime) : Timeless (llftAlive (GF := GF) κ) := by
  unfold llftAlive llftAliveDef
  exact bigSepS_timeless fun _ => by unfold Alive iOwnLt; infer_instance

/-- `guarding.lib.lifetime.timeless_llft_dead`. -/
instance timeless_llft_dead (κ : Lifetime) : Timeless (llftDead (GF := GF) κ) := by
  unfold llftDead llftDeadDef
  haveI : ∀ k : Nat, Timeless (Dead (GF := GF) (llftName GF) k) :=
    fun _ => by unfold Dead iOwnLt; infer_instance
  infer_instance

/-- `guarding.lib.lifetime.point_prop_llft_alive`. -/
theorem point_prop_llft_alive (κ : Lifetime) : pointProp (llftAlive (GF := GF) κ) := by
  unfold llftAlive llftAliveDef
  exact pointProp_bigSepS κ _ fun _ _ => pointProp_own (F := constOF LtRa) _ _

/-- `guarding.lib.lifetime.llftl_not_own_end`. -/
theorem llftl_not_own_end (κ : Lifetime) :
    ⊢ iprop(llftAlive (GF := GF) κ -∗ llftDead κ -∗ False) := by
  unfold llftAlive llftAliveDef llftDead llftDeadDef
  iintro A D
  icases D with ⟨%k, %kk, D⟩
  icases (bigSepS_delete (PROP := IProp GF) (S := Lifetime)
    (Φ := fun k => Alive (GF := GF) (llftName GF) k) kk).mp $$ A with ⟨A1, -⟩
  iapply lt_alive_dead_false (GF := GF) (llftName GF) k
  isplit
  · iexact A1
  · iexact D

/-- `guarding.lib.lifetime.llftl_not_own_end_and`. -/
theorem llftl_not_own_end_and (κ : Lifetime) :
    iprop(llftAlive (GF := GF) κ ∧ llftDead κ) ⊢ (iprop(False) : IProp GF) :=
  persistent_and_sep_mp.trans (sep_of_wand₂ (llftl_not_own_end κ))

/-- `guarding.lib.lifetime.llftl_tok_inter_l`. -/
theorem llftl_tok_inter_l (κ κ' : Lifetime) :
    llftAlive (GF := GF) (κ ⊓ κ') ⊢ llftAlive κ := by
  unfold llftAlive llftAliveDef llftIntersect
  rw [← LawfulSet.subset_union_diff (s₁ := κ) (s₂ := κ ∪ κ')
    (LawfulSet.union_subset_left (s₁ := κ) (s₂ := κ'))]
  exact (bigSepS_union (LawfulSet.disjoint_diff_right (s₁ := κ) (s₂ := κ ∪ κ'))).mp.trans
    sep_elim_left

/-- `guarding.lib.lifetime.llftl_tok_inter_r`. -/
theorem llftl_tok_inter_r (κ κ' : Lifetime) :
    llftAlive (GF := GF) (κ ⊓ κ') ⊢ llftAlive κ' := by
  have h : (κ ⊓ κ') = (κ' ⊓ κ) := LawfulSet.union_comm
  rw [h]
  exact llftl_tok_inter_l κ' κ

/-- `guarding.lib.lifetime.llftl_tok_inter_and`. -/
theorem llftl_tok_inter_and (κ κ' : Lifetime) :
    llftAlive (GF := GF) (κ ⊓ κ') ⊣⊢ iprop(llftAlive κ ∧ llftAlive κ') := by
  refine ⟨BI.and_intro (llftl_tok_inter_l κ κ') (llftl_tok_inter_r κ κ'), ?_⟩
  unfold llftAlive llftAliveDef llftIntersect
  exact alive_and_bigSepS (GF := GF) (llftName GF) κ κ'

/-- `guarding.lib.lifetime.llftl_incl_intersect`. -/
theorem llftl_incl_intersect (κ κ' : Lifetime) : ⊢ llftIncl (GF := GF) (κ ⊓ κ') κ := by
  unfold llftIncl
  refine Entails.trans ?_
    (guards_weaken (llftAlive (κ ⊓ κ')) (llftAlive κ) (↑NLLFT : CoPset))
  refine valid_intuitionistically (valid_wand ?_)
  unfold llftAlive llftAliveDef llftIntersect
  rw [← LawfulSet.subset_union_diff (s₁ := κ) (s₂ := κ ∪ κ')
    (LawfulSet.union_subset_left (s₁ := κ) (s₂ := κ'))]
  exact (bigSepS_union (LawfulSet.disjoint_diff_right (s₁ := κ) (s₂ := κ ∪ κ'))).mp.trans
    (sep_mono_right (BI.wand_intro (sep_comm.mp.trans
      (bigSepS_union (LawfulSet.disjoint_diff_right (s₁ := κ) (s₂ := κ ∪ κ'))).mpr)))

/-- `guarding.lib.lifetime.llftl_incl_glb`. -/
theorem llftl_incl_glb [OrdIncN (IResUR GF)] (κ κ' κ'' : Lifetime) :
    ⊢ iprop(llftIncl (GF := GF) κ κ' -∗ llftIncl κ κ'' -∗ llftIncl κ (κ' ⊓ κ'')) := by
  unfold llftIncl
  refine guards_and_point (llftAlive κ) (llftAlive κ') (llftAlive κ'')
    (llftAlive (κ' ⊓ κ'')) (↑NLLFT : CoPset) 0 (point_prop_llft_alive _) ?_
  unfold llftAlive llftAliveDef llftIntersect
  exact alive_and_bigSepS (GF := GF) (llftName GF) κ' κ''

/-- `guarding.lib.lifetime.llftl_end_inter`. -/
theorem llftl_end_inter (κ κ' : Lifetime) :
    llftDead (GF := GF) (κ ⊓ κ') ⊣⊢ iprop(llftDead κ ∨ llftDead κ') := by
  unfold llftDead llftDeadDef llftIntersect
  constructor
  · iintro ⟨%k, %kin, t⟩
    rcases LawfulSet.mem_union.mp kin with h | h
    · ileft
      iexists k
      isplitl []
      · ipureintro; exact h
      · iexact t
    · iright
      iexists k
      isplitl []
      · ipureintro; exact h
      · iexact t
  · iintro (⟨%k, %kin, t⟩ | ⟨%k, %kin, t⟩)
    · iexists k
      isplitl []
      · ipureintro; exact LawfulSet.mem_union.mpr (Or.inl kin)
      · iexact t
    · iexists k
      isplitl []
      · ipureintro; exact LawfulSet.mem_union.mpr (Or.inr kin)
      · iexact t

/-- `guarding.lib.lifetime.llftl_tok_unit`. -/
theorem llftl_tok_unit : ⊢ llftAlive (GF := GF) llftEmpty := by
  unfold llftAlive llftAliveDef llftEmpty
  exact (bigSepS_empty (PROP := IProp GF) (S := Lifetime)
    (Φ := fun k => Alive (GF := GF) (llftName GF) k)).mpr

/-- `guarding.lib.lifetime.llftl_end_unit`. -/
theorem llftl_end_unit : llftDead (GF := GF) llftEmpty ⊢ (iprop(False) : IProp GF) := by
  unfold llftDead llftDeadDef llftEmpty
  exact exists_elim fun _ =>
    sep_elim_left.trans
      (BI.pure_elim' fun h => absurd h (LawfulSet.mem_empty (S := Lifetime)))

/-- `guarding.lib.lifetime.llftl_begin`. -/
theorem llftl_begin :
    llftCtx (GF := GF) (hlc := hlc) ⊢
      iprop(|={(↑NLLFT : CoPset)}=> ∃ κ : Lifetime,
        llftAlive κ ∗ (llftAlive κ ={(↑NLLFT : CoPset)}=∗ llftDead κ)) := by
  have hsub : (↑NLLFT : CoPset) ⊆ (↑NLLFT : CoPset) := LawfulSet.subset_refl
  unfold llftCtx llftCtxDef
  iintro #ctx
  -- Rocq: `iDestruct (guards_open True _ (↑NLLFT) (↑NLLFT) with "ctx []") as "J"`.
  imod (sep_true.mpr.trans (sep_of_wand₂
      (guards_open (iprop(True) : IProp GF) _ (↑NLLFT : CoPset) (↑NLLFT : CoPset) hsub)))
    $$ ctx with ⟨J, back⟩
  icases J with ⟨%sa, %sd, State, Alv⟩
  iunfold llftAliveDef at Alv
  obtain ⟨k, hk⟩ : ∃ k : Nat, k ∉ (sa ∪ sd : LtNatSet) := by
    obtain ⟨k, hk⟩ := Iris.Std.List.fresh (LawfulFiniteSet.toList (sa ∪ sd : LtNatSet))
    exact ⟨k, fun h => hk (LawfulFiniteSet.mem_toList.mpr h)⟩
  have hksa : k ∉ sa := fun h => hk (LawfulSet.mem_union.mpr (Or.inl h))
  have hksd : k ∉ sd := fun h => hk (LawfulSet.mem_union.mpr (Or.inr h))
  imod (new_lt (GF := GF) (llftName GF) k sa sd hksa hksd) $$ State with ⟨State, A1, A2⟩
  ihave Qb : iprop(∃ sa sd : LtNatSet,
      LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa) $$ [State Alv A1]
  · iexists (sa ∪ ({k} : LtNatSet))
    iexists sd
    isplitl [State]
    · iexact State
    · iunfold llftAliveDef
      rw [show (sa ∪ ({k} : LtNatSet)) = ({k} : LtNatSet) ∪ sa from LawfulSet.union_comm]
      iapply (bigSepS_union (PROP := IProp GF) (S := LtNatSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j)
        (LawfulSet.disjoint_singleton_left.mpr hksa)).mpr
      isplitl [A1]
      · iapply (bigSepS_singleton (PROP := IProp GF) (S := LtNatSet)
          (Φ := fun j => Alive (GF := GF) (llftName GF) j) (x := k)).mpr
        iexact A1
      · iexact Alv
  · imod back $$ Qb with -
    imodintro
    iexists ({k} : LtNatSet)
    isplitl [A2]
    · iunfold llftAlive
      iunfold llftAliveDef
      iapply (bigSepS_singleton (PROP := IProp GF) (S := LtNatSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j) (x := k)).mpr
      iexact A2
    · iintro token
      iunfold llftAlive at token
      iunfold llftAliveDef at token
      icases (bigSepS_singleton (PROP := IProp GF) (S := LtNatSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j) (x := k)).mp $$ token with token
      imod (sep_true.mpr.trans (sep_of_wand₂
          (guards_open (iprop(True) : IProp GF) _ (↑NLLFT : CoPset) (↑NLLFT : CoPset) hsub)))
        $$ ctx with ⟨J2, back2⟩
      icases J2 with ⟨%sa1, %sd1, State2, Alv2⟩
      ihave #Hk : (iprop(⌜k ∈ sa1⌝) : IProp GF) $$ [State2 token]
      · iapply lt_state_alive (GF := GF) (llftName GF) k sa1 sd1
        isplit
        · iexact State2
        · iexact token
      · icases Hk with %k_sa1
        iunfold llftAliveDef at Alv2
        icases (bigSepS_delete (PROP := IProp GF) (S := LtNatSet)
          (Φ := fun j => Alive (GF := GF) (llftName GF) j) k_sa1).mp $$ Alv2
          with ⟨token2, Alv2⟩
        imod (kill_lt (GF := GF) (llftName GF) k sa1 sd1) $$ [$State2 $token $token2]
          with ⟨State2, #deadk⟩
        ihave Qb2 : iprop(∃ sa sd : LtNatSet,
            LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa) $$ [State2 Alv2]
        · iexists (sa1 \ ({k} : LtNatSet))
          iexists (sd1 ∪ ({k} : LtNatSet))
          isplitl [State2]
          · iexact State2
          · iunfold llftAliveDef
            iexact Alv2
        · imod back2 $$ Qb2 with -
          imodintro
          iunfold llftDead
          iunfold llftDeadDef
          iexists k
          isplitl []
          · ipureintro
            exact LawfulSet.mem_singleton.mpr rfl
          · iexact deadk

/-- `guarding.lib.lifetime.llftl_borrow_shared`. -/
theorem llftl_borrow_shared (κ : Lifetime) (P : IProp GF) :
    ⊢ iprop(▷ P ={(↑NLLFT : CoPset)}=∗
      ((llftAlive κ &&{(↑NLLFT : CoPset)}&&> iprop(▷ P))
        ∗ (llftDead κ ={(↑NLLFT : CoPset)}=∗ ▷ P))) := by
  have hsub : (↑NLLFT : CoPset) ⊆ (↑NLLFT : CoPset) := LawfulSet.subset_refl
  iintro HP
  imod (new_cancel (GF := GF)) with ⟨%γc, c1⟩
  haveI : Timeless (Cancel (GF := GF) γc) := by unfold Cancel; infer_instance
  -- `qrx`: a live lifetime cannot also be dead.
  have qrx : iprop(llftAlive (GF := GF) κ ∧ (llftDead κ ∗ Cancel (GF := GF) γc)) ⊢
      (iprop(False) : IProp GF) :=
    (and_mono_right sep_elim_left).trans (llftl_not_own_end_and κ)
  -- Rocq's three `leaf`/`guards_*` steps, as plain entailments.
  have step1 :
      (iprop((iprop(True) : IProp GF) &&{(↑NLLFT : CoPset)}&&>
        iprop(▷ (P ∨ (llftDead κ ∗ Cancel (GF := GF) γc))))) ⊢
      (llftAlive (GF := GF) κ &&{(↑NLLFT : CoPset)}&&>
        iprop(▷ (P ∨ (llftDead κ ∗ Cancel (GF := GF) γc)))) :=
    use_valid_left (guards_true (↑NLLFT : CoPset) (llftAlive κ) 0)
      (sep_of_wand₂ (guards_transitive (↑NLLFT : CoPset) (llftAlive κ) (iprop(True) : IProp GF)
        iprop(▷ (P ∨ (llftDead κ ∗ Cancel (GF := GF) γc)))))
  have step2 :
      (llftAlive (GF := GF) κ &&{(↑NLLFT : CoPset)}&&>
        iprop(▷ (P ∨ (llftDead κ ∗ Cancel (GF := GF) γc)))) ⊢
      (llftAlive (GF := GF) κ &&{(↑NLLFT : CoPset)}&&>
        iprop((llftDead κ ∗ Cancel (GF := GF) γc) ∨ ▷ P)) := by
    rw [(later_or (PROP := IProp GF) (P := P)
      (Q := iprop(llftDead κ ∗ Cancel (GF := GF) γc))).to_eq,
      (or_comm (PROP := IProp GF) (P := iprop(llftDead κ ∗ Cancel (GF := GF) γc))
        (Q := iprop(▷ P))).to_eq]
    refine use_valid_right (guards_remove_later_or_r
      iprop(llftDead κ ∗ Cancel (GF := GF) γc) iprop(▷ P) (↑NLLFT : CoPset)) ?_
    exact sep_of_wand₂ (guards_transitive (↑NLLFT : CoPset) (llftAlive κ)
      iprop(▷ P ∨ ▷ (llftDead κ ∗ Cancel (GF := GF) γc))
      iprop(▷ P ∨ (llftDead κ ∗ Cancel (GF := GF) γc)))
  have step3 :
      (llftAlive (GF := GF) κ &&{(↑NLLFT : CoPset)}&&>
        iprop((llftDead κ ∗ Cancel (GF := GF) γc) ∨ ▷ P)) ⊢
      (llftAlive (GF := GF) κ &&{(↑NLLFT : CoPset)}&&> iprop(▷ P)) := by
    have h := guards_cancel_or (llftAlive κ) (llftAlive κ)
      iprop(llftDead κ ∗ Cancel (GF := GF) γc) iprop(▷ P)
      (↑NLLFT : CoPset) (↑NLLFT : CoPset) 0 qrx
    rw [show ((↑NLLFT : CoPset) ∪ (↑NLLFT : CoPset)) = (↑NLLFT : CoPset) from
      LawfulSet.union_idem] at h
    exact use_valid_left (guards_refl (↑NLLFT : CoPset) (llftAlive κ) 0) h
  ihave Hinit : iprop(▷ (P ∨ (llftDead κ ∗ Cancel (GF := GF) γc))) $$ [HP]
  · inext
    ileft
    iexact HP
  · imod (guards_alloc_with_inv NLLFT (↑NLLFT : CoPset)
      iprop(P ∨ (llftDead κ ∗ Cancel (GF := GF) γc))) $$ [$Hinit] with ⟨-, #Tguard⟩
    imodintro
    isplitl []
    · iapply (step1.trans (step2.trans step3))
      iexact Tguard
    · iintro deadk
      imod (sep_true.mpr.trans (sep_of_wand₂
          (guards_open (iprop(True) : IProp GF)
            iprop(▷ (P ∨ (llftDead κ ∗ Cancel (GF := GF) γc)))
            (↑NLLFT : CoPset) (↑NLLFT : CoPset) hsub)))
        $$ Tguard with ⟨J, K⟩
      rw [(later_or (PROP := IProp GF) (P := P)
        (Q := iprop(llftDead κ ∗ Cancel (GF := GF) γc))).to_eq]
      icases J with (J | Jc)
      · ihave Kb : iprop(▷ P ∨ ▷ (llftDead κ ∗ Cancel (GF := GF) γc)) $$ [deadk c1]
        · iright
          inext
          isplitl [deadk]
          · iexact deadk
          · iexact c1
        · imod K $$ Kb with -
          imodintro
          iexact J
      · imod Jc with ⟨-, c2⟩
        iexfalso
        iapply cancel_cancel_false (GF := GF) γc
        isplitl [c1]
        · iexact c1
        · iexact c2

/-- `guarding.lib.lifetime.llftl_incl_dead_implies_dead`. -/
theorem llftl_incl_dead_implies_dead (κ κ' : Lifetime) :
    ⊢ iprop(llftCtx (GF := GF) (hlc := hlc) -∗ llftIncl κ κ' -∗
      llftDead κ' ={(↑NLLFT : CoPset)}=∗ llftDead κ) := by
  have hsubm : (↑NLLFT : CoPset) ⊆ (↑NLLFT : CoPset) := LawfulSet.subset_refl
  -- `leaf_hyp "incl" rhs to False`: a dead `κ'` makes `@[κ']` contradictory.
  have hG2 : llftDead (GF := GF) κ' ⊢
      (llftAlive (GF := GF) κ' &&{(↑NLLFT : CoPset)}&&> (iprop(False) : IProp GF)) := by
    refine Entails.trans ?_
      (guards_weaken (llftAlive κ') (iprop(False) : IProp GF) (↑NLLFT : CoPset))
    refine intuitionistic_intuitionistically_alias.mpr.trans (intuitionistically_mono ?_)
    refine BI.wand_intro (Entails.trans ?_ false_elim)
    exact sep_comm.mp.trans (sep_of_wand₂ (llftl_not_own_end κ'))
  have hG2' : iprop(llftIncl (GF := GF) κ κ' ∗ llftDead (GF := GF) κ') ⊢
      (llftAlive (GF := GF) κ &&{(↑NLLFT : CoPset)}&&> (iprop(False) : IProp GF)) :=
    (sep_mono_right hG2).trans
      (sep_of_wand₂ (guards_transitive (↑NLLFT : CoPset) (llftAlive κ) (llftAlive κ')
        (iprop(False) : IProp GF)))
  -- `leaf_hyp "ctx" rhs to (… ∨ …)`: case on whether `κ` is still alive.
  have hAB1 : (iprop(∃ sa sd : LtNatSet, LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) ⊢ iprop((iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) ∨ (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa))) := by
    iintro ⟨%sa, %sd, State, Alv⟩
    by_cases h : κ ⊆ sa
    · ileft
      iexists sa
      iexists sd
      isplitl []
      · ipureintro; exact h
      · isplitl [State]
        · iexact State
        · iexact Alv
    · iright
      iexists sa
      iexists sd
      isplitl []
      · ipureintro; exact h
      · isplitl [State]
        · iexact State
        · iexact Alv
  have hAB2 : iprop((iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) ∨ (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa))) ⊢ (iprop(∃ sa sd : LtNatSet, LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) := by
    iintro (⟨%sa, %sd, -, State, Alv⟩ | ⟨%sa, %sd, -, State, Alv⟩)
    · iexists sa
      iexists sd
      isplitl [State]
      · iexact State
      · iexact Alv
    · iexists sa
      iexists sd
      isplitl [State]
      · iexact State
      · iexact Alv
  have hctx2 : (iprop((iprop(True) : IProp GF) &&{(↑NLLFT : CoPset)}&&> (iprop(∃ sa sd : LtNatSet, LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)))) ⊢
      ((iprop(True) : IProp GF) &&{(↑NLLFT : CoPset)}&&> iprop((iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) ∨ (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)))) :=
    use_valid_right
      ((valid_intuitionistically (valid_wand
          (hAB1.trans (sep_emp.mpr.trans (sep_mono_right (valid_wand hAB2)))))).trans
        (guards_weaken (iprop(∃ sa sd : LtNatSet, LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) iprop((iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) ∨ (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa))) (↑NLLFT : CoPset)))
      (sep_of_wand₂ (guards_transitive (↑NLLFT : CoPset) (iprop(True) : IProp GF) (iprop(∃ sa sd : LtNatSet, LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa))
        iprop((iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) ∨ (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)))))
  -- `leaf_goal rhs to (llft_alive κ)` + `leaf_by_sep`: in the `κ ⊆ sa` branch the
  -- context contains the whole token `@[κ]`.
  have hAalive : (iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) ⊢ iprop(llftAlive (GF := GF) κ ∗ (llftAlive κ -∗ (iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)))) := by
    unfold llftAlive llftAliveDef
    iintro ⟨%sa, %sd, %hks, State, Alv⟩
    have hdisj : κ ## (sa \ κ) := LawfulSet.disjoint_diff_right
    have hsplit : κ ∪ (sa \ κ) = sa := LawfulSet.subset_union_diff hks
    have halv : iprop([∗set] j ∈ sa, Alive (GF := GF) (llftName GF) j) ⊣⊢
        iprop(([∗set] j ∈ κ, Alive (GF := GF) (llftName GF) j)
          ∗ ([∗set] j ∈ sa \ κ, Alive (GF := GF) (llftName GF) j)) := by
      have h := bigSepS_union (PROP := IProp GF) (S := LtNatSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j) hdisj
      rwa [hsplit] at h
    icases halv.mp $$ Alv with ⟨A1, A2⟩
    isplitl [A1]
    · iexact A1
    · iintro Ak
      iexists sa
      iexists sd
      isplitl []
      · ipureintro; exact hks
      · isplitl [State]
        · iexact State
        · iapply halv.mpr
          isplitl [Ak]
          · iexact Ak
          · iexact A2
  have hAguard : ⊢ ((iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) &&{(↑NLLFT : CoPset)}&&> llftAlive (GF := GF) κ) :=
    (valid_intuitionistically (valid_wand hAalive)).trans
      (guards_weaken (iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) (llftAlive κ) (↑NLLFT : CoPset))
  have hAfalse : iprop(llftIncl (GF := GF) κ κ' ∗ llftDead (GF := GF) κ') ⊢
      ((iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) &&{(↑NLLFT : CoPset)}&&> (iprop(False) : IProp GF)) :=
    hG2'.trans (use_valid_left hAguard
      (sep_of_wand₂ (guards_transitive (↑NLLFT : CoPset) (iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) (llftAlive κ)
        (iprop(False) : IProp GF))))
  unfold llftCtx llftCtxDef
  iintro #ctx #incl #dead
  ihave #G3 : iprop((iprop(True) : IProp GF) &&{(↑NLLFT : CoPset)}&&> (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa))) $$ []
  · iapply (sep_of_wand₂ (guards_cancel_or_by_chaining (↑NLLFT : CoPset)
      (iprop(True) : IProp GF) (iprop(∃ sa sd : LtNatSet, ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa))))
    isplitl []
    · iapply hctx2
      iexact ctx
    · iapply hAfalse
      isplitl []
      · iexact incl
      · iexact dead
  · imod (sep_true.mpr.trans (sep_of_wand₂
        (guards_open (iprop(True) : IProp GF) (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) (↑NLLFT : CoPset) (↑NLLFT : CoPset) hsubm)))
      $$ G3 with ⟨J, back⟩
    icases J with ⟨%sa, %sd, %k_sa, State, Alv⟩
    obtain ⟨k, k_in, k_not_in⟩ := not_subset_eq_get κ sa k_sa
    by_cases hksd : k ∈ sd
    · ihave #deadk : Dead (GF := GF) (llftName GF) k $$ [State]
      · iapply LtState_entails_Dead (GF := GF) (llftName GF) k sa sd hksd
        iexact State
      · ihave Qb : (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) $$ [State Alv]
        · iexists sa
          iexists sd
          isplitl []
          · ipureintro; exact k_sa
          · isplitl [State]
            · iexact State
            · iexact Alv
        · imod back $$ Qb with -
          imodintro
          iunfold llftDead
          iunfold llftDeadDef
          iexists k
          isplitl []
          · ipureintro; exact k_in
          · iexact deadk
    · have hsa : ((sa ∪ ({k} : LtNatSet)) \ ({k} : LtNatSet)) = sa := by
        refine LawfulSet.ext fun x => ?_
        simp only [LawfulSet.mem_diff, LawfulSet.mem_union, LawfulSet.mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact absurd h1 h2
        · intro h
          exact ⟨Or.inl h, fun he => k_not_in (he ▸ h)⟩
      imod (new_lt (GF := GF) (llftName GF) k sa sd k_not_in hksd) $$ State
        with ⟨State, al1, al2⟩
      imod (kill_lt (GF := GF) (llftName GF) k (sa ∪ ({k} : LtNatSet)) sd)
        $$ [$State $al1 $al2] with ⟨State, #deadk⟩
      rw [hsa]
      ihave Qb : (iprop(∃ sa sd : LtNatSet, ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef sa)) $$ [State Alv]
      · iexists sa
        iexists (sd ∪ ({k} : LtNatSet))
        isplitl []
        · ipureintro; exact k_sa
        · isplitl [State]
          · iexact State
          · iexact Alv
      · imod back $$ Qb with -
        imodintro
        iunfold llftDead
        iunfold llftDeadDef
        iexists k
        isplitl []
        · ipureintro; exact k_in
        · iexact deadk

end LlftLogic

/-- `guarding.lib.lifetime.llft_alloc`. -/
theorem llft_alloc {GF : BundledGFunctors} [LlftLogicGpreS GF] {hlc : HasLC}
    [InvGS_gen hlc GF] (E : CoPset) :
    ⊢ iprop(|={E}=> ∃ L : LlftLogicGS GF, llftCtx (GF := GF) (hlc := hlc) (L := L)) := by
  haveI : ∀ γ : GName, Timeless (iprop(∃ sa sd : LtNatSet,
      LtState (GF := GF) γ sa sd ∗ [∗set] k ∈ sa, Alive (GF := GF) γ k)) := by
    intro γ
    haveI : ∀ sa : LtNatSet, Timeless (iprop([∗set] k ∈ sa, Alive (GF := GF) γ k)) :=
      fun _ => bigSepS_timeless fun _ => by unfold Alive iOwnLt; infer_instance
    haveI : ∀ sa sd : LtNatSet, Timeless (LtState (GF := GF) γ sa sd) := by
      intro sa sd; unfold LtState iOwnLt; infer_instance
    infer_instance
  imod (lt_alloc (GF := GF)) with ⟨%γ, J⟩
  ihave Hp : iprop(▷ (∃ sa sd : LtNatSet,
      LtState (GF := GF) γ sa sd ∗ [∗set] k ∈ sa, Alive (GF := GF) γ k)) $$ [J]
  · inext
    iexists (∅ : LtNatSet)
    iexists (∅ : LtNatSet)
    isplitl [J]
    · iexact J
    · iapply (bigSepS_empty (PROP := IProp GF) (S := LtNatSet)
        (Φ := fun k => Alive (GF := GF) γ k)).mpr
      itrivial
  · imod (guards_alloc_with_inv NLLFT E iprop(∃ sa sd : LtNatSet,
        LtState (GF := GF) γ sa sd ∗ [∗set] k ∈ sa, Alive (GF := GF) γ k)) $$ [$Hp]
      with ⟨-, #K⟩
    imodintro
    iexists (⟨inferInstance, γ⟩ : LlftLogicGS GF)
    unfold llftCtx llftCtxDef llftAliveDef llftName
    iapply guards_remove_later_rhs
    iexact K

end VerusBelt.Guarding.Lib
