/-
Port of `src/lambda_verus/lifetime/lifetime_internals/ra.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Guarding.OwnAnd

@[expose] public section

/-!
# `lifetime_internals.ra` — the resource algebra of the Leaf Lifetime Logic

This is the resource-algebra foundation of the Leaf Lifetime Logic (loosely based on
RustBelt's lifetime logic). Borrows are represented in two states:

* `Borrow al de` is *active* whenever `al` is alive (every unit of `al` is alive) **and**
  `de` is dead (at least one unit of `de` is dead). This unifies borrows and
  inheritances: starting a borrow for `P` at `κ` creates `Borrow κ {default_dead}`
  (the borrow) and `Borrow ∅ κ` (the inheritance).
* `Unborrow bl al de` is what happens when a lifetime token is exchanged for the
  proposition behind a borrow. `bl` is the *blocked* set — the tokens that were handed
  in, and which therefore must outlive the unborrow. `bl` is separate from `al` in
  order to accommodate lifetime inclusion: a full borrow `&κ P` is encoded as
  `∃ κ', κ ⊑ κ' ∗ OwnBor _ (Borrow κ' {default_dead})`, so `bl = κ` and `al = κ'`.

The resource is essentially an authoritative map of all `BorState`s indexed by slice
names, together with individual fragments. Authority and fragments need not agree
exactly: fake (permanently dead) fragments may be created freely, and the `de`
component may differ as long as the difference is unobservable now and in the future.
See `consistentModulo`.

## Porting notes

* `gset lt_atom` is `LtAtomSet := Std.ExtTreeSet LtAtom compare`; Rocq's `Countable
  lt_atom` instance is replaced by `Ord`/`TransOrd`/`LawfulEqOrd` instances obtained
  from the injection `LtAtom.toNat`.
* `gmultiset A` is `Iris.Std.ListPerm A` (`Iris.Std.LawfulFiniteMultiSet`). The
  multiset API maps as follows:

  | Rocq (`stdpp`)                     | iris-lean (`Iris.Std`)              |
  | ---------------------------------- | ----------------------------------- |
  | `gmultiset A`                      | `ListPerm A` / `[LawfulFiniteMultiSet MS A]` |
  | `multiplicity x X`                 | `MultiSet.multiplicity x X`         |
  | `X ⊎ Y`                            | `X ⊎ Y` (`MultiSet.disjUnion`)      |
  | `{[+ x +]}`                        | `{x}`                               |
  | `x ∈ X`                            | `x ∈ X` (`0 < multiplicity x X`)    |
  | `elem_of_multiplicity`             | `Iris.Std.mem_iff_multiplicity_pos` |
  | `gmultiset_elem_of_singleton`      | `Iris.Std.mem_singleton_iff`        |
  | `gmultiset_elem_of_disj_union`     | `Iris.Std.mem_disjUnion_iff`        |
  | `multiplicity_empty`               | `Iris.Std.multiplicity_empty`       |
  | `multiplicity_singleton`           | `Iris.Std.multiplicity_singleton_eq`|
  | `multiplicity_singleton_ne`        | `Iris.Std.multiplicity_singleton_ne`|
  | `multiplicity_disj_union`          | `Iris.Std.multiplicity_disjUnion`   |
  | `multiplicity_difference`          | `Iris.Std.multiplicity_difference`  |
  | `gmultiset_disj_union_left_id`     | `Iris.Std.disjUnion_empty_left`     |
  | `gmultiset_disj_union_right_id`    | `Iris.Std.disjUnion_empty_right`    |
  | `gmultiset_disj_union_assoc`       | `Iris.Std.disjUnion_assoc`          |
  | `gmultiset_disj_union_comm`        | `Iris.Std.disjUnion_comm`           |
  | `gmultiset_eq`                     | `Iris.Std.LawfulMultiSet.ext`       |
  | `gmultiset_included`               | `Iris.LeibnizMultiSet.included_iff_subset` |
  | `list_to_set_disj`                 | `Iris.Std.ListPerm.ofList`          |
  | `set_ind_L`                        | `Iris.Std.multiset_ind` (multisets) |

  Note `multiplicity_singleton_ne` in iris-lean is `x ≠ y → multiplicity x {y} = 0`,
  i.e. the *element* is the first argument (same orientation as stdpp).
* `slice_name` is `Iris.SliceName` (` = Iris.GName = Nat`).
* `gmap slice_name BorState` is `Std.ExtTreeMap SliceName BorState compare`; lookups
  are `bsGet m sn` (Rocq `m !! sn`), insertion is `bsInsert m sn bs`
  (Rocq `<[sn:=bs]> m`) and deletion `bsDelete m sn`.
* `RAMixin` / `discrete_cmra_mixin` is `Iris.CMRA.ofDiscrete`; `UcmraMixin` is
  `Iris.UCMRAData` + `Iris.UORA.ofUCMRAData`.

### Rocq declarations that have no separate Lean counterpart

| Rocq                                   | Lean                                             |
| -------------------------------------- | ------------------------------------------------ |
| `eq_dec_lt_atom`, `eq_dec_bor_state`   | `deriving DecidableEq` on `LtAtom` / `BorState`   |
| `countable_lt_atom`, `countable_bor_state` | the `Ord`/`TransOrd`/`LawfulEqOrd` instances below |
| `lt_equiv`                             | the discrete `COFE`/`OFE.Discrete LtRa` instances |
| `ltO`                                  | the `COFE LtRa` instance                          |
| `llft_logicΣ`, `subG_lt_logicΣ`        | superseded by `ElemG` synthesis (not ported)      |
| `get_all_deads`                        | commented out in the Rocq source (not ported)     |
-/

namespace VerusBelt.Lifetime.Internals

open Iris Iris.BI Iris.Std OFE

local stepindex Nat

/-! ## Lifetime atoms -/

/-- `lifetime_internals.ra.lt_atom`.

A lifetime atom is a natural number tagged as *swell* or *not swell*. -/
inductive LtAtom where
  | LtAtomSwell : Nat → LtAtom
  | LtAtomNotSwell : Nat → LtAtom
  deriving DecidableEq, Inhabited, Repr

export LtAtom (LtAtomSwell LtAtomNotSwell)

/-- An injection of `LtAtom` into `Nat`; it replaces Rocq's `Countable lt_atom`
instance (`lifetime_internals.ra.countable_lt_atom`) and is what the `Ord` instance,
and hence `Std.ExtTreeSet LtAtom compare`, is built from. -/
def LtAtom.toNat : LtAtom → Nat
  | LtAtomSwell n => 2 * n
  | LtAtomNotSwell n => 2 * n + 1

theorem LtAtom.toNat_inj {a b : LtAtom} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp only [LtAtom.toNat] at h
  · exact congrArg LtAtomSwell (by omega)
  · exact absurd h (by omega)
  · exact absurd h (by omega)
  · exact congrArg LtAtomNotSwell (by omega)

instance : Ord LtAtom := ⟨compareOn LtAtom.toNat⟩

instance : Std.TransOrd LtAtom :=
  inferInstanceAs (Std.TransCmp (compareOn LtAtom.toNat))

instance : Std.LawfulEqOrd LtAtom where
  eq_of_compare h := LtAtom.toNat_inj (Std.LawfulEqOrd.eq_of_compare (α := Nat) h)

/-- `gset lt_atom`. -/
abbrev LtAtomSet := Std.ExtTreeSet LtAtom compare

/-- `gmultiset lt_atom`. -/
abbrev LtAtomMS := Iris.Std.ListPerm LtAtom

/-! `outlives_set` is `gset (gset lt_atom * lt_atom)`, so sets of lifetime atoms must
themselves be ordered. Rocq gets this from `Countable (gset lt_atom)`; here we order a
set by its (sorted, duplicate-free) element list. -/

instance : Ord LtAtomSet := ⟨compareOn (fun s : LtAtomSet => s.toList)⟩

instance : Std.TransOrd LtAtomSet :=
  inferInstanceAs (Std.TransCmp (compareOn (fun s : LtAtomSet => s.toList)))

instance : Std.LawfulEqOrd LtAtomSet where
  eq_of_compare {a b} h := by
    have h' : a.toList = b.toList := Std.LawfulEqOrd.eq_of_compare (α := List LtAtom) h
    exact Std.ExtTreeSet.ext_mem fun x => by
      rw [← Std.ExtTreeSet.mem_toList (t := a), ← Std.ExtTreeSet.mem_toList (t := b), h']

instance : Ord (LtAtomSet × LtAtom) := lexOrd

/-! ## Borrow states -/

/-- `lifetime_internals.ra.BorState`. -/
inductive BorState where
  /-- `Borrow al de`: active while all of `al` is alive and some of `de` is dead. -/
  | Borrow : LtAtomSet → LtAtomSet → BorState
  /-- `Unborrow bl al de`: the borrow `Borrow al de` with the tokens `bl` handed in. -/
  | Unborrow : LtAtomSet → LtAtomSet → LtAtomSet → BorState
  deriving DecidableEq

export BorState (Borrow Unborrow)

instance : Inhabited BorState := ⟨Borrow ∅ ∅⟩

/-- `lifetime_internals.ra.slice_name`. -/
abbrev SliceName := Iris.SliceName

/-- The Lean type *constructor* behind `GmapBorState`, i.e. what `Iris.Std.PartialMap`
is indexed by. Needed because `Iris.Std.get?`/`insert`/`delete` take `M : Type → Type`
and Lean cannot solve that higher-order unification problem on its own. -/
abbrev GmapOf := fun V => Std.ExtTreeMap SliceName V compare

/-- `lifetime_internals.ra.gmap_bor_state`. -/
abbrev GmapBorState := GmapOf BorState

/-- Rocq `mbs !! sn`. -/
abbrev bsGet (m : GmapBorState) (sn : SliceName) : Option BorState :=
  Iris.Std.get? (M := GmapOf) m sn

/-- Rocq `<[sn := bs]> mbs`. -/
abbrev bsInsert (m : GmapBorState) (sn : SliceName) (bs : BorState) : GmapBorState :=
  Iris.Std.insert (M := GmapOf) m sn bs

/-- Rocq `delete sn mbs`. -/
abbrev bsDelete (m : GmapBorState) (sn : SliceName) : GmapBorState :=
  Iris.Std.delete (M := GmapOf) m sn

/-- Rocq `lookup_insert`. -/
theorem bsGet_insert_eq {m : GmapBorState} {sn : SliceName} {bs : BorState} :
    bsGet (bsInsert m sn bs) sn = some bs := Iris.Std.get?_insert_eq (M := GmapOf) rfl

/-- Rocq `lookup_insert_ne`. -/
theorem bsGet_insert_ne {m : GmapBorState} {sn sn' : SliceName} {bs : BorState}
    (h : sn ≠ sn') : bsGet (bsInsert m sn bs) sn' = bsGet m sn' :=
  Iris.Std.get?_insert_ne (M := GmapOf) h

/-- Rocq `lookup_delete_ne`. -/
theorem bsGet_delete_ne {m : GmapBorState} {sn sn' : SliceName} (h : sn ≠ sn') :
    bsGet (bsDelete m sn) sn' = bsGet m sn' := Iris.Std.get?_delete_ne (M := GmapOf) h

/-- `lifetime_internals.ra.gmultiset_bor_state`. -/
abbrev GmultisetBorState := Iris.Std.ListPerm (SliceName × BorState)

/-- `lifetime_internals.ra.gmap_props`. -/
abbrev GmapProps (GF : BundledGFunctors) := Std.ExtTreeMap SliceName (IProp GF) compare

/-! ## The lifetime camera's carrier -/

/-- `lifetime_internals.ra.LtRa`.

The components of `LtOk o a d g gs w wp` are

* `o  : Option (LtAtomSet × LtAtomSet)` — the authoritative (alive, dead) state,
* `a  : LtAtomMS` — alive tokens (two per alive atom),
* `d  : LtAtomSet` — dead atoms,
* `g  : Option GmapBorState` — the authoritative borrow-state map,
* `gs : GmultisetBorState` — borrow-state fragments,
* `w  : Option LtAtomSet` — the authoritative "modulo-dead" set,
* `wp : LtAtomSet` — the persistent "modulo-dead" knowledge. -/
inductive LtRa where
  | LtOk : Option (LtAtomSet × LtAtomSet) → LtAtomMS → LtAtomSet →
            Option GmapBorState → GmultisetBorState →
            Option LtAtomSet → LtAtomSet →
            LtRa
  | LtFail : LtRa

export LtRa (LtOk LtFail)

/-- `lifetime_internals.ra.lt_op`. -/
def LtRa.op' : LtRa → LtRa → LtRa
  | LtOk (some _) _ _ _ _ _ _, LtOk (some _) _ _ _ _ _ _ => LtFail
  | LtOk _ _ _ (some _) _ _ _, LtOk _ _ _ (some _) _ _ _ => LtFail
  | LtOk _ _ _ _ _ (some _) _, LtOk _ _ _ _ _ (some _) _ => LtFail
  | LtOk o1 a1 d1 m1 ms1 w1 wp1, LtOk o2 a2 d2 m2 ms2 w2 wp2 =>
      LtOk
        (match o1, o2 with | some o, _ => some o | _, o => o)
        (a1 ⊎ a2)
        (d1 ∪ d2)
        (match m1, m2 with | some m, _ => some m | _, m => m)
        (ms1 ⊎ ms2)
        (match w1, w2 with | some w, _ => some w | _, w => w)
        (wp1 ∪ wp2)
  | _, _ => LtFail

/-! ## Consistency of the authoritative map with the fragments -/

/-- `lifetime_internals.ra.is_not_permanently_dead`. -/
def isNotPermanentlyDead (sd : LtAtomSet) (bs : BorState) : Prop :=
  match bs with
  | Borrow al _ => al ## sd
  | Unborrow _ _ _ => True

/-- `lifetime_internals.ra.consistent_bs`. -/
def consistentBs (sd : LtAtomSet) (bs bs' : BorState) : Prop :=
  match bs, bs' with
  | Borrow al de, Borrow al' de' =>
      al = al' ∧ (de = de' ∨ (¬(de' ## sd) ∧ ¬(de ## sd)))
  | _, _ => bs = bs'

/-- `lifetime_internals.ra.consistent_modulo`.

The authoritative map `g` and the fragment multiset `gs` agree, up to differences that
can never be observed given the dead set `sd`. -/
def consistentModulo (sd : LtAtomSet) (g : GmapBorState) (gs : GmultisetBorState) : Prop :=
  (∀ sn bs' bs,
      bsGet g sn = some bs' →
      isNotPermanentlyDead sd bs →
      (sn, bs) ∈ gs →
      consistentBs sd bs bs' ∧ MultiSet.multiplicity (sn, bs) gs = 1)
  ∧ (∀ sn bs,
      (sn, bs) ∈ gs →
      isNotPermanentlyDead sd bs →
      ∃ bs', bsGet g sn = some bs' ∧ consistentBs sd bs bs')
  ∧ (∀ sn bs1 bs2,
      isNotPermanentlyDead sd bs1 →
      isNotPermanentlyDead sd bs2 →
      (sn, bs1) ∈ gs →
      (sn, bs2) ∈ gs →
      bs1 = bs2)

/-- `lifetime_internals.ra.consistent_bs_mono`. -/
theorem consistentBs_mono {sd sd' : LtAtomSet} {bs bs' : BorState} (hsub : sd ⊆ sd') :
    consistentBs sd bs bs' → consistentBs sd' bs bs' := by
  cases bs with
  | Unborrow bl al de => exact id
  | Borrow al de =>
    cases bs' with
    | Unborrow bl' al' de' => exact id
    | Borrow al' de' =>
      rintro ⟨rfl, (rfl | ⟨h1, h2⟩)⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr ⟨fun hd => h1 (LawfulSet.disjoint_subset_right hsub hd),
          fun hd => h2 (LawfulSet.disjoint_subset_right hsub hd)⟩⟩

/-- `lifetime_internals.ra.is_not_permanently_dead_mono`. -/
theorem isNotPermanentlyDead_mono {sd sd' : LtAtomSet} {bs' : BorState} (hsub : sd ⊆ sd') :
    isNotPermanentlyDead sd' bs' → isNotPermanentlyDead sd bs' := by
  cases bs' with
  | Borrow al de => exact fun h => LawfulSet.disjoint_subset_right hsub h
  | Unborrow bl al de => exact fun _ => trivial

/-- `lifetime_internals.ra.consistent_modulo_mono`. -/
theorem consistentModulo_mono {sd sd' : LtAtomSet} {g : GmapBorState}
    {gs : GmultisetBorState} (hsub : sd ⊆ sd') :
    consistentModulo sd g gs → consistentModulo sd' g gs := by
  rintro ⟨hfwd, hrev, huniq⟩
  refine ⟨fun sn bs' bs hsome hnp hin => ?_, fun sn bs hin hnp => ?_,
    fun sn bs1 bs2 hn1 hn2 he1 he2 => ?_⟩
  · obtain ⟨hc, hm⟩ := hfwd sn bs' bs hsome (isNotPermanentlyDead_mono hsub hnp) hin
    exact ⟨consistentBs_mono hsub hc, hm⟩
  · obtain ⟨bs', hs, hc⟩ := hrev sn bs hin (isNotPermanentlyDead_mono hsub hnp)
    exact ⟨bs', hs, consistentBs_mono hsub hc⟩
  · exact huniq sn bs1 bs2 (isNotPermanentlyDead_mono hsub hn1)
      (isNotPermanentlyDead_mono hsub hn2) he1 he2

/-- `lifetime_internals.ra.consistent_modulo_for_kill_lt`. -/
theorem consistentModulo_for_kill_lt {sd : LtAtomSet} {g : GmapBorState}
    {gs : GmultisetBorState} {k : LtAtom} :
    consistentModulo sd g gs → consistentModulo (sd ∪ {k}) g gs :=
  consistentModulo_mono LawfulSet.union_subset_left

/-- `lifetime_internals.ra.lemma_is_mult_1`. -/
theorem lemma_is_mult_1 {gs : GmultisetBorState} {p p1 : SliceName × BorState}
    (hin : p ∈ gs) (hmult : MultiSet.multiplicity p ({p1} ⊎ gs) = 1) :
    MultiSet.multiplicity p gs = 1 := by
  rw [multiplicity_disjUnion] at hmult
  have : 0 < MultiSet.multiplicity p gs := hin
  omega

/-- `lifetime_internals.ra.mult_union_1_contra`. -/
theorem mult_union_1_contra {p : SliceName × BorState} {gs : GmultisetBorState}
    (hin : p ∈ gs) (hmult : MultiSet.multiplicity p ({p} ⊎ gs) = 1) : False := by
  rw [multiplicity_disjUnion, multiplicity_singleton_eq] at hmult
  have : 0 < MultiSet.multiplicity p gs := hin
  omega

/-- `lifetime_internals.ra.get_mult_singleton_union_1`. -/
theorem get_mult_singleton_union_1 {p : SliceName × BorState} {gs : GmultisetBorState}
    (hnotin : p ∉ gs) : MultiSet.multiplicity p ({p} ⊎ gs) = 1 := by
  rw [multiplicity_disjUnion, multiplicity_singleton_eq]
  have : ¬ (0 < MultiSet.multiplicity p gs) := hnotin
  omega

/-- `lifetime_internals.ra.consistent_bs_refl`. -/
theorem consistentBs_refl {sd : LtAtomSet} {bs : BorState} : consistentBs sd bs bs := by
  cases bs with
  | Borrow al de => exact ⟨rfl, Or.inl rfl⟩
  | Unborrow bl al de => rfl

/-- `lifetime_internals.ra.consistent_modulo_for_alloc_bs`. -/
theorem consistentModulo_for_alloc_bs {sd : LtAtomSet} {mbs : GmapBorState}
    {gs : GmultisetBorState} {sn : SliceName} {bs bs' : BorState}
    (hnone : bsGet mbs sn = none) (hcon : consistentBs sd bs bs')
    (hcm : consistentModulo sd mbs gs) :
    consistentModulo sd (bsInsert mbs sn bs') ({(sn, bs)} ⊎ gs) := by
  obtain ⟨hfwd, hrev, huniq⟩ := hcm
  have hnotin : ∀ bs0, isNotPermanentlyDead sd bs0 → (sn, bs0) ∉ gs := by
    intro bs0 hnp hin
    obtain ⟨bsx, ha, _⟩ := hrev sn bs0 hin hnp
    rw [hnone] at ha
    cases ha
  refine ⟨fun sn0 bs'0 bs0 hsome hnp helem => ?_, fun sn0 bs0 helem hnp => ?_,
    fun sn0 b1 b2 hn1 hn2 he1 he2 => ?_⟩
  · by_cases heq : sn = sn0
    · subst heq
      rw [bsGet_insert_eq] at hsome
      obtain rfl : bs'0 = bs' := (Option.some.inj hsome).symm
      rcases mem_disjUnion_iff.mp helem with h | h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
        exact ⟨hcon, get_mult_singleton_union_1 (hnotin bs0 hnp)⟩
      · exact absurd h (hnotin bs0 hnp)
    · rw [bsGet_insert_ne heq] at hsome
      have hne : (sn0, bs0) ≠ (sn, bs) := fun heq' => heq (Prod.mk.inj heq').1.symm
      have hin : (sn0, bs0) ∈ gs := by
        rcases mem_disjUnion_iff.mp helem with h | h
        · exact absurd (mem_singleton_iff.mp h) hne
        · exact h
      obtain ⟨hc, hm⟩ := hfwd sn0 bs'0 bs0 hsome hnp hin
      refine ⟨hc, ?_⟩
      rw [multiplicity_disjUnion, multiplicity_singleton_ne hne, hm]
  · rcases mem_disjUnion_iff.mp helem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
      exact ⟨bs', bsGet_insert_eq, hcon⟩
    · have hne : sn ≠ sn0 := by rintro rfl; exact hnotin bs0 hnp h
      obtain ⟨bs0', ha, hc⟩ := hrev sn0 bs0 h hnp
      refine ⟨bs0', ?_, hc⟩
      rw [bsGet_insert_ne hne]
      exact ha
  · rcases mem_disjUnion_iff.mp he1 with h1 | h1 <;>
      rcases mem_disjUnion_iff.mp he2 with h2 | h2
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h1)
      obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h2)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h1)
      exact absurd h2 (hnotin b2 hn2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h2)
      exact absurd h1 (hnotin b1 hn1)
    · exact huniq sn0 b1 b2 hn1 hn2 h1 h2

/-- `lifetime_internals.ra.consistent_modulo_for_alloc_fake`. -/
theorem consistentModulo_for_alloc_fake {sd : LtAtomSet} {g : GmapBorState}
    {gs : GmultisetBorState} {sn : SliceName} {bs : BorState}
    (hperm : ¬ isNotPermanentlyDead sd bs) (hcm : consistentModulo sd g gs) :
    consistentModulo sd g ({(sn, bs)} ⊎ gs) := by
  obtain ⟨hfwd, hrev, huniq⟩ := hcm
  have hne : ∀ sn0 bs0, isNotPermanentlyDead sd bs0 → (sn0, bs0) ≠ (sn, bs) := by
    intro sn0 bs0 hnp heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hperm hnp
  have hin : ∀ sn0 bs0, isNotPermanentlyDead sd bs0 →
      (sn0, bs0) ∈ ({(sn, bs)} ⊎ gs) → (sn0, bs0) ∈ gs := by
    intro sn0 bs0 hnp helem
    rcases mem_disjUnion_iff.mp helem with h | h
    · exact absurd (mem_singleton_iff.mp h) (hne sn0 bs0 hnp)
    · exact h
  refine ⟨fun sn0 bs'0 bs0 hsome hnp helem => ?_, fun sn0 bs0 helem hnp => ?_,
    fun sn0 b1 b2 hn1 hn2 he1 he2 => ?_⟩
  · obtain ⟨hc, hm⟩ := hfwd sn0 bs'0 bs0 hsome hnp (hin sn0 bs0 hnp helem)
    refine ⟨hc, ?_⟩
    rw [multiplicity_disjUnion, multiplicity_singleton_ne (hne sn0 bs0 hnp), hm]
  · exact hrev sn0 bs0 (hin sn0 bs0 hnp helem) hnp
  · exact huniq sn0 b1 b2 hn1 hn2 (hin sn0 b1 hn1 he1) (hin sn0 b2 hn2 he2)

/-- `lifetime_internals.ra.decide_is_not_permanently_dead` (Rocq `Local Instance`). -/
instance decideIsNotPermanentlyDead (sd : LtAtomSet) (bs : BorState) :
    Decidable (isNotPermanentlyDead sd bs) := by
  unfold isNotPermanentlyDead
  cases bs with
  | Borrow al de => exact inferInstanceAs (Decidable (al ## sd))
  | Unborrow bl al de => exact inferInstanceAs (Decidable True)

/-- `lifetime_internals.ra.consistent_modulo_for_alloc_mono`. -/
theorem consistentModulo_for_alloc_mono {sd : LtAtomSet} {g : GmapBorState}
    {gs : GmultisetBorState} {sn : SliceName} {bs : BorState}
    (h : consistentModulo sd g ({(sn, bs)} ⊎ gs)) : consistentModulo sd g gs := by
  obtain ⟨hfwd, hrev, huniq⟩ := h
  refine ⟨fun sn0 bs'0 bs0 hsome hnp helem => ?_, fun sn0 bs0 helem hnp => ?_,
    fun sn0 bs1 bs2 h1 h2 he1 he2 => ?_⟩
  · have hx : (sn0, bs0) ∈ ({(sn, bs)} ⊎ gs) := mem_disjUnion_iff.mpr (Or.inr helem)
    obtain ⟨hf1, hf2⟩ := hfwd sn0 bs'0 bs0 hsome hnp hx
    exact ⟨hf1, lemma_is_mult_1 helem hf2⟩
  · exact hrev sn0 bs0 (mem_disjUnion_iff.mpr (Or.inr helem)) hnp
  · exact huniq sn0 bs1 bs2 h1 h2 (mem_disjUnion_iff.mpr (Or.inr he1))
      (mem_disjUnion_iff.mpr (Or.inr he2))

/-- `lifetime_internals.ra.consistent_perserves_notperm`. -/
theorem consistent_perserves_notperm {sd : LtAtomSet} {bs1 bs2 : BorState}
    (hcon : consistentBs sd bs2 bs1) (h : isNotPermanentlyDead sd bs1) :
    isNotPermanentlyDead sd bs2 := by
  cases bs2 with
  | Unborrow bl2 al2 de2 => exact trivial
  | Borrow al2 de2 =>
    cases bs1 with
    | Borrow al1 de1 => exact hcon.1 ▸ h
    | Unborrow bl1 al1 de1 =>
      exact absurd (hcon : Borrow al2 de2 = Unborrow bl1 al1 de1) (by intro hh; cases hh)

/-- `lifetime_internals.ra.consistent_perserves_notperm_rev`. -/
theorem consistent_perserves_notperm_rev {sd : LtAtomSet} {bs1 bs2 : BorState}
    (hcon : consistentBs sd bs2 bs1) (h : ¬ isNotPermanentlyDead sd bs1) :
    ¬ isNotPermanentlyDead sd bs2 := by
  cases bs1 with
  | Unborrow bl1 al1 de1 => exact absurd trivial h
  | Borrow al1 de1 =>
    cases bs2 with
    | Unborrow bl2 al2 de2 =>
      exact absurd (hcon : Unborrow bl2 al2 de2 = Borrow al1 de1) (by intro hh; cases hh)
    | Borrow al2 de2 => exact hcon.1 ▸ h

/-- `lifetime_internals.ra.consistent_bs_trans`. -/
theorem consistentBs_trans {sd : LtAtomSet} {bs1 bs2 bs3 : BorState}
    (h1 : consistentBs sd bs1 bs2) (h2 : consistentBs sd bs2 bs3) :
    consistentBs sd bs1 bs3 := by
  cases bs1 with
  | Unborrow bl1 al1 de1 =>
    have h1' : Unborrow bl1 al1 de1 = bs2 := h1
    subst h1'
    exact h2
  | Borrow al1 de1 =>
    cases bs2 with
    | Unborrow bl2 al2 de2 =>
      exact absurd (h1 : Borrow al1 de1 = Unborrow bl2 al2 de2) (by intro hh; cases hh)
    | Borrow al2 de2 =>
      cases bs3 with
      | Unborrow bl3 al3 de3 =>
        exact absurd (h2 : Borrow al2 de2 = Unborrow bl3 al3 de3) (by intro hh; cases hh)
      | Borrow al3 de3 =>
        obtain ⟨rfl, hd1⟩ := h1
        obtain ⟨rfl, hd2⟩ := h2
        refine ⟨rfl, ?_⟩
        rcases hd1 with rfl | ⟨n2, n1⟩
        · exact hd2
        · rcases hd2 with rfl | ⟨n3, _⟩
          · exact Or.inr ⟨n2, n1⟩
          · exact Or.inr ⟨n3, n1⟩

/-- `lifetime_internals.ra.get_not_in`. -/
theorem get_not_in {sd : LtAtomSet} {mbs : GmapBorState} {gs : GmultisetBorState}
    {sn : SliceName} {bs1 bs2 : BorState}
    (h1 : isNotPermanentlyDead sd bs1) (h2 : isNotPermanentlyDead sd bs2)
    (hcm : consistentModulo sd mbs ({(sn, bs1)} ⊎ gs)) : (sn, bs2) ∉ gs := by
  obtain ⟨hfwd, hrev, huniq⟩ := hcm
  intro helem
  have hx : (sn, bs2) ∈ ({(sn, bs1)} ⊎ gs) := mem_disjUnion_iff.mpr (Or.inr helem)
  obtain ⟨bs0', hsome', hcons⟩ := hrev sn bs2 hx h2
  obtain ⟨hf1, hf2⟩ := hfwd sn bs0' bs2 hsome' h2 hx
  have hne : bs2 ≠ bs1 := by
    rintro rfl
    exact mult_union_1_contra helem hf2
  exact hne (huniq sn bs2 bs1 h2 h1 hx
    (mem_disjUnion_iff.mpr (Or.inl (mem_singleton_iff.mpr rfl))))

/-- `lifetime_internals.ra.consistent_modulo_for_fix`. -/
theorem consistentModulo_for_fix {sd : LtAtomSet} {g : GmapBorState}
    {gs : GmultisetBorState} {sn : SliceName} {bs1 bs2 : BorState}
    (hcon : consistentBs sd bs2 bs1)
    (hcm : consistentModulo sd g ({(sn, bs1)} ⊎ gs)) :
    consistentModulo sd g ({(sn, bs2)} ⊎ gs) := by
  by_cases hp1 : isNotPermanentlyDead sd bs1
  · have hp2 : isNotPermanentlyDead sd bs2 := consistent_perserves_notperm hcon hp1
    have hgn : ∀ bs0, isNotPermanentlyDead sd bs0 → (sn, bs0) ∉ gs :=
      fun bs0 hnp => get_not_in hp1 hnp hcm
    have hmem1 : (sn, bs1) ∈ ({(sn, bs1)} ⊎ gs) :=
      mem_disjUnion_iff.mpr (Or.inl (mem_singleton_iff.mpr rfl))
    obtain ⟨hfwd, hrev, huniq⟩ := hcm
    refine ⟨fun sn0 bs'0 bs0 hsome hnp helem => ?_, fun sn0 bs0 helem hnp => ?_,
      fun sn0 b1 b2' hn1 hn2 he1 he2 => ?_⟩
    · by_cases heq : sn = sn0
      · subst heq
        rcases mem_disjUnion_iff.mp helem with h | h
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
          obtain ⟨hc2, _⟩ := hfwd _ bs'0 bs1 hsome hp1 hmem1
          exact ⟨consistentBs_trans hcon hc2, get_mult_singleton_union_1 (hgn bs0 hnp)⟩
        · exact absurd h (hgn bs0 hnp)
      · have hne1 : (sn0, bs0) ≠ (sn, bs1) := fun heq' => heq (Prod.mk.inj heq').1.symm
        have hne2 : (sn0, bs0) ≠ (sn, bs2) := fun heq' => heq (Prod.mk.inj heq').1.symm
        have hin : (sn0, bs0) ∈ gs := by
          rcases mem_disjUnion_iff.mp helem with h | h
          · exact absurd (mem_singleton_iff.mp h) hne2
          · exact h
        obtain ⟨hc, hm⟩ :=
          hfwd sn0 bs'0 bs0 hsome hnp (mem_disjUnion_iff.mpr (Or.inr hin))
        refine ⟨hc, ?_⟩
        rw [multiplicity_disjUnion, multiplicity_singleton_ne hne1] at hm
        rw [multiplicity_disjUnion, multiplicity_singleton_ne hne2]
        omega
    · rcases mem_disjUnion_iff.mp helem with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
        obtain ⟨bs', hgsn, hc⟩ := hrev _ bs1 hmem1 hp1
        exact ⟨bs', hgsn, consistentBs_trans hcon hc⟩
      · exact hrev sn0 bs0 (mem_disjUnion_iff.mpr (Or.inr h)) hnp
    · rcases mem_disjUnion_iff.mp he1 with h1 | h1 <;>
        rcases mem_disjUnion_iff.mp he2 with h2 | h2
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h1)
        obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h2)
        rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h1)
        exact absurd h2 (hgn b2' hn2)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h2)
        exact absurd h1 (hgn b1 hn1)
      · exact huniq sn0 b1 b2' hn1 hn2 (mem_disjUnion_iff.mpr (Or.inr h1))
          (mem_disjUnion_iff.mpr (Or.inr h2))
  · exact consistentModulo_for_alloc_fake
      (consistent_perserves_notperm_rev hcon hp1)
      (consistentModulo_for_alloc_mono hcm)

/-- `lifetime_internals.ra.consistent_modulo_for_update`. -/
theorem consistentModulo_for_update {sd : LtAtomSet} {mbs : GmapBorState}
    {gs : GmultisetBorState} {sn : SliceName} {bs1 bs2 : BorState}
    (h1 : isNotPermanentlyDead sd bs1)
    (hcm : consistentModulo sd mbs ({(sn, bs1)} ⊎ gs)) :
    consistentModulo sd (bsInsert mbs sn bs2) ({(sn, bs2)} ⊎ gs) := by
  have hgn : ∀ bs0, isNotPermanentlyDead sd bs0 → (sn, bs0) ∉ gs :=
    fun bs0 hnp => get_not_in h1 hnp hcm
  obtain ⟨hfwd, hrev, huniq⟩ := hcm
  refine ⟨fun sn0 bs'0 bs0 hsome hnp helem => ?_, fun sn0 bs0 helem hnp => ?_,
    fun sn0 b1 b2' hn1 hn2 he1 he2 => ?_⟩
  · by_cases heq : sn = sn0
    · subst heq
      rw [bsGet_insert_eq] at hsome
      obtain rfl : bs'0 = bs2 := (Option.some.inj hsome).symm
      rcases mem_disjUnion_iff.mp helem with h | h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
        exact ⟨consistentBs_refl, get_mult_singleton_union_1 (hgn bs0 hnp)⟩
      · exact absurd h (hgn bs0 hnp)
    · rw [bsGet_insert_ne heq] at hsome
      have hne1 : (sn0, bs0) ≠ (sn, bs1) := fun heq' => heq (Prod.mk.inj heq').1.symm
      have hne2 : (sn0, bs0) ≠ (sn, bs2) := fun heq' => heq (Prod.mk.inj heq').1.symm
      have hin : (sn0, bs0) ∈ gs := by
        rcases mem_disjUnion_iff.mp helem with h | h
        · exact absurd (mem_singleton_iff.mp h) hne2
        · exact h
      obtain ⟨hc, hm⟩ :=
        hfwd sn0 bs'0 bs0 hsome hnp (mem_disjUnion_iff.mpr (Or.inr hin))
      refine ⟨hc, ?_⟩
      rw [multiplicity_disjUnion, multiplicity_singleton_ne hne1] at hm
      rw [multiplicity_disjUnion, multiplicity_singleton_ne hne2]
      omega
  · rcases mem_disjUnion_iff.mp helem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
      exact ⟨bs0, bsGet_insert_eq, consistentBs_refl⟩
    · have hne : sn ≠ sn0 := by rintro rfl; exact hgn bs0 hnp h
      obtain ⟨bs0', ha, hc⟩ := hrev sn0 bs0 (mem_disjUnion_iff.mpr (Or.inr h)) hnp
      refine ⟨bs0', ?_, hc⟩
      rw [bsGet_insert_ne hne]
      exact ha
  · rcases mem_disjUnion_iff.mp he1 with h1 | h1 <;>
      rcases mem_disjUnion_iff.mp he2 with h2 | h2
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h1)
      obtain ⟨_, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h2)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h1)
      exact absurd h2 (hgn b2' hn2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h2)
      exact absurd h1 (hgn b1 hn1)
    · exact huniq sn0 b1 b2' hn1 hn2 (mem_disjUnion_iff.mpr (Or.inr h1))
        (mem_disjUnion_iff.mpr (Or.inr h2))

/-- `lifetime_internals.ra.consistent_modulo_for_delete`. -/
theorem consistentModulo_for_delete {sd : LtAtomSet} {mbs : GmapBorState}
    {gs : GmultisetBorState} {sn : SliceName} {bs : BorState}
    (h1 : isNotPermanentlyDead sd bs)
    (hcm : consistentModulo sd mbs ({(sn, bs)} ⊎ gs)) :
    consistentModulo sd (bsDelete mbs sn) gs := by
  have hgn : ∀ bs0, isNotPermanentlyDead sd bs0 → (sn, bs0) ∉ gs :=
    fun bs0 hnp => get_not_in h1 hnp hcm
  obtain ⟨hfwd, hrev, huniq⟩ := hcm
  refine ⟨fun sn0 bs'0 bs0 hsome hnp helem => ?_, fun sn0 bs0 helem hnp => ?_,
    fun sn0 b1 b2 hn1 hn2 he1 he2 => ?_⟩
  · have hne : sn ≠ sn0 := by rintro rfl; exact hgn bs0 hnp helem
    rw [bsGet_delete_ne hne] at hsome
    obtain ⟨hc, hm⟩ := hfwd sn0 bs'0 bs0 hsome hnp (mem_disjUnion_iff.mpr (Or.inr helem))
    refine ⟨hc, ?_⟩
    rw [multiplicity_disjUnion,
      multiplicity_singleton_ne (show (sn0, bs0) ≠ (sn, bs) from
        fun heq' => hne (Prod.mk.inj heq').1.symm)] at hm
    omega
  · have hne : sn ≠ sn0 := by rintro rfl; exact hgn bs0 hnp helem
    rw [bsGet_delete_ne hne]
    exact hrev sn0 bs0 (mem_disjUnion_iff.mpr (Or.inr helem)) hnp
  · exact huniq sn0 b1 b2 hn1 hn2 (mem_disjUnion_iff.mpr (Or.inr he1))
      (mem_disjUnion_iff.mpr (Or.inr he2))

/-- `lifetime_internals.ra.consistent_modulo_for_agree`. -/
theorem consistentModulo_for_agree {sd : LtAtomSet} {mbs : GmapBorState}
    {gs : GmultisetBorState} {sn : SliceName} {bs : BorState}
    (h1 : isNotPermanentlyDead sd bs)
    (hcm : consistentModulo sd mbs ({(sn, bs)} ⊎ gs)) :
    ∃ bs' : BorState, bsGet mbs sn = some bs' ∧ consistentBs sd bs bs' :=
  hcm.2.1 sn bs (mem_disjUnion_iff.mpr (Or.inl (mem_singleton_iff.mpr rfl))) h1

/-- `lifetime_internals.ra.consistent_modulo_for_distinct`. -/
theorem consistentModulo_for_distinct {sd : LtAtomSet} {mbs : GmapBorState}
    {gs : GmultisetBorState} {sn1 sn2 : SliceName} {bs1 bs2 : BorState}
    (h1 : isNotPermanentlyDead sd bs1) (h2 : isNotPermanentlyDead sd bs2)
    (hcm : consistentModulo sd mbs (({(sn1, bs1)} ⊎ {(sn2, bs2)}) ⊎ gs)) :
    sn1 ≠ sn2 := by
  obtain ⟨hfwd, hrev, huniq⟩ := hcm
  rintro rfl
  have e1 : (sn1, bs1) ∈ (({(sn1, bs1)} ⊎ {(sn1, bs2)}) ⊎ gs) :=
    mem_disjUnion_iff.mpr (Or.inl (mem_disjUnion_iff.mpr
      (Or.inl (mem_singleton_iff.mpr rfl))))
  have e2 : (sn1, bs2) ∈ (({(sn1, bs1)} ⊎ {(sn1, bs2)}) ⊎ gs) :=
    mem_disjUnion_iff.mpr (Or.inl (mem_disjUnion_iff.mpr
      (Or.inr (mem_singleton_iff.mpr rfl))))
  have hbs : bs1 = bs2 := huniq sn1 bs1 bs2 h1 h2 e1 e2
  subst hbs
  obtain ⟨bs', hsome, _⟩ := hrev sn1 bs1 e1 h1
  obtain ⟨_, hmult⟩ := hfwd sn1 bs' bs1 hsome h1 e1
  rw [multiplicity_disjUnion, multiplicity_disjUnion, multiplicity_singleton_eq] at hmult
  omega

/-! ## The camera -/

/-- `lifetime_internals.ra.lt_inv`.

The "global invariant" that a *complete* lifetime resource satisfies. `lt_valid a` says
that `a` can be completed to such a resource. -/
def ltInv : LtRa → Prop
  | LtOk (some (sa, sd)) a d (some g) gs (some w) wp =>
      sd = d
      ∧ sa ∩ sd = ∅
      ∧ w = wp
      ∧ w ⊆ d
      ∧ (∀ m, (m ∈ sa → MultiSet.multiplicity m a = 2)
            ∧ (m ∉ sa → MultiSet.multiplicity m a = 0))
      ∧ consistentModulo w g gs
  | _ => False

/-- `lifetime_internals.ra.lt_valid`. -/
def LtRa.valid' (a : LtRa) : Prop := ∃ b, ltInv (a.op' b)

/-- `lifetime_internals.ra.lt_pcore`. -/
def LtRa.pcore' : LtRa → Option LtRa
  | LtOk _ _ d1 _ _ _ wp1 => some (LtOk none ∅ d1 none ∅ none wp1)
  | LtFail => some LtFail

/-- `lifetime_internals.ra.lt_assoc`. -/
theorem LtRa.assoc' (x y z : LtRa) : x.op' (y.op' z) = (x.op' y).op' z := by
  cases x with
  | LtFail => cases y <;> cases z <;> rfl
  | LtOk o1 a1 d1 m1 ms1 w1 wp1 =>
    cases y with
    | LtFail => cases z <;> cases o1 <;> cases m1 <;> cases w1 <;> rfl
    | LtOk o2 a2 d2 m2 ms2 w2 wp2 =>
      cases z with
      | LtFail =>
        cases o1 <;> cases o2 <;> cases m1 <;> cases m2 <;> cases w1 <;> cases w2 <;> rfl
      | LtOk o3 a3 d3 m3 ms3 w3 wp3 =>
        cases o1 <;> cases o2 <;> cases o3 <;> cases m1 <;> cases m2 <;> cases m3 <;>
          cases w1 <;> cases w2 <;> cases w3 <;>
          simp only [LtRa.op', Std.disjUnion_assoc, LawfulSet.union_assoc]

/-- `lifetime_internals.ra.lt_comm`. -/
theorem LtRa.comm' (x y : LtRa) : x.op' y = y.op' x := by
  cases x with
  | LtFail =>
    cases y with
    | LtFail => rfl
    | LtOk o a d m ms w wp => cases o <;> cases m <;> cases w <;> rfl
  | LtOk o1 a1 d1 m1 ms1 w1 wp1 =>
    cases y with
    | LtFail => cases o1 <;> cases m1 <;> cases w1 <;> rfl
    | LtOk o2 a2 d2 m2 ms2 w2 wp2 =>
      cases o1 <;> cases o2 <;> cases m1 <;> cases m2 <;> cases w1 <;> cases w2 <;>
        simp only [LtRa.op', Std.disjUnion_comm (X := a1), Std.disjUnion_comm (X := ms1),
          LawfulSet.union_comm (s₁ := d1), LawfulSet.union_comm (s₁ := wp1)]

instance : COFE LtRa := COFE.ofDiscrete _

instance : OFE.Discrete LtRa := ⟨fun h => h⟩

/-- `lifetime_internals.ra.lt_ra_mixin` + `lifetime_internals.ra.ltR`
(`ltO` collapses into the `OFE`/`COFE` instance above). -/
instance ltCMRA : CMRA LtRa :=
  CMRA.ofDiscrete LtRa.pcore' LtRa.op' LtRa.valid'
    LtRa.assoc'
    LtRa.comm'
    (by
      -- `pcore x = some cx → cx • x = x`
      intro x cx h
      match x with
      | LtFail => cases h; rfl
      | LtOk o a d m ms w wp =>
        cases h
        cases o <;> cases m <;> cases w <;>
          simp only [LtRa.op', LtAtomSet, Std.disjUnion_empty_left,
            LawfulSet.union_idem])
    (by
      -- `pcore x = some cx → pcore cx = some cx`
      intro x cx h
      match x with
      | LtFail => cases h; rfl
      | LtOk o a d m ms w wp => cases h; rfl)
    (by
      -- `✓ (x • y) → ✓ x`
      intro x y ⟨b, hb⟩
      exact ⟨y.op' b, (LtRa.assoc' x y b).symm ▸ hb⟩)
    (by
      -- `pcore x = some cx → ∀ y, ∃ cy, pcore (x • y) = some (cx • cy)`
      intro x cx h y
      match x, y with
      | LtFail, _ => exact ⟨LtFail, by cases h; cases y <;> rfl⟩
      | LtOk .., LtFail =>
        refine ⟨LtFail, ?_⟩
        rename_i o1 _ _ m1 _ w1 _
        cases h; cases o1 <;> cases m1 <;> cases w1 <;> rfl
      | LtOk o1 a1 d1 m1 ms1 w1 wp1, LtOk o2 a2 d2 m2 ms2 w2 wp2 =>
        cases h
        refine ⟨(match (LtOk o1 a1 d1 m1 ms1 w1 wp1).op' (LtOk o2 a2 d2 m2 ms2 w2 wp2) with
                 | LtFail => LtFail
                 | LtOk .. => LtOk none ∅ d2 none ∅ none wp2 : LtRa), ?_⟩
        cases o1 <;> cases o2 <;> cases m1 <;> cases m2 <;> cases w1 <;> cases w2 <;>
          simp only [LtRa.op', LtRa.pcore', Std.disjUnion_empty_left])

@[simp] theorem LtRa.op_eq {x y : LtRa} : x • y = x.op' y := rfl

@[simp] theorem LtRa.pcore_eq {x : LtRa} : ORA.pcore x = x.pcore' := rfl

@[simp] theorem LtRa.valid_eq {x : LtRa} : ✓ x ↔ x.valid' := Iff.rfl

/-- `lifetime_internals.ra.lt_cmra_discrete`. -/
instance : ORA.Discrete LtRa where
  discrete_valid h := h

/-- Every element has a core, so the lifetime camera is total. -/
instance : IsTotal LtRa where
  total x := by cases x <;> exact ⟨_, rfl⟩

/-- `lifetime_internals.ra.lt_unit`. -/
def ltUnit : LtRa := LtOk none ∅ ∅ none ∅ none ∅

/-- `lifetime_internals.ra.lt_ucmra_mixin` + `lifetime_internals.ra.ltUR`. -/
instance ltUCMRA : UCMRA LtRa :=
  UORA.ofUCMRAData
    { unit := LtOk none ∅ ∅ none ∅ none ∅
      unit_valid := by
        refine ⟨LtOk (some (∅, ∅)) ∅ ∅ (some ∅) ∅ (some ∅) ∅, ?_⟩
        have hemp : ∀ p : SliceName × BorState, p ∉ ((∅ : GmultisetBorState) ⊎ ∅) := by
          intro p hp
          rcases mem_disjUnion_iff.mp hp with h | h <;> exact Iris.Std.not_mem_empty h
        exact ⟨LawfulSet.union_empty_left.symm, LawfulSet.inter_empty_left,
          LawfulSet.union_empty_left.symm, LawfulSet.empty_subset,
          fun m => ⟨fun hm => absurd hm LawfulSet.mem_empty,
            fun _ => by rw [multiplicity_disjUnion, multiplicity_empty]⟩,
          fun _ _ _ _ _ hin => absurd hin (hemp _),
          fun _ _ hin _ => absurd hin (hemp _),
          fun _ _ _ _ _ he1 _ => absurd he1 (hemp _)⟩
      unit_left_id := by
        intro x
        match x with
        | LtFail => rfl
        | LtOk o a d m ms w wp =>
          cases o <;> cases m <;> cases w <;>
            simp only [LtRa.op_eq, LtRa.op', Std.disjUnion_empty_left,
              LawfulSet.union_empty_left]
      pcore_unit := rfl }

/-! ## Inclusion lemmas for `LtOk` -/

/-- Decomposition of a *successful* composition. A Lean-side helper: the Rocq proofs
inline this case analysis with `destruct ... ; inversion`. -/
theorem op'_eq_LtOk {x y : LtRa} {o : Option (LtAtomSet × LtAtomSet)} {a : LtAtomMS}
    {d : LtAtomSet} {m : Option GmapBorState} {ms : GmultisetBorState}
    {w : Option LtAtomSet} {wp : LtAtomSet} (h : x.op' y = LtOk o a d m ms w wp) :
    ∃ o1 a1 d1 m1 ms1 w1 wp1 o2 a2 d2 m2 ms2 w2 wp2,
      x = LtOk o1 a1 d1 m1 ms1 w1 wp1 ∧ y = LtOk o2 a2 d2 m2 ms2 w2 wp2
        ∧ o = (match o1, o2 with | some oo, _ => some oo | _, oo => oo)
        ∧ a = a1 ⊎ a2 ∧ d = d1 ∪ d2
        ∧ m = (match m1, m2 with | some mm, _ => some mm | _, mm => mm)
        ∧ ms = ms1 ⊎ ms2
        ∧ w = (match w1, w2 with | some ww, _ => some ww | _, ww => ww)
        ∧ wp = wp1 ∪ wp2 := by
  cases x with
  | LtFail => exact absurd h (by cases y <;> simp [LtRa.op'])
  | LtOk o1 a1 d1 m1 ms1 w1 wp1 =>
    cases y with
    | LtFail => exact absurd h (by cases o1 <;> cases m1 <;> cases w1 <;> simp [LtRa.op'])
    | LtOk o2 a2 d2 m2 ms2 w2 wp2 =>
      refine ⟨o1, a1, d1, m1, ms1, w1, wp1, o2, a2, d2, m2, ms2, w2, wp2, rfl, rfl, ?_⟩
      revert h
      cases o1 <;> cases o2 <;> cases m1 <;> cases m2 <;> cases w1 <;> cases w2 <;>
        simp only [LtRa.op'] <;> intro h <;> cases h <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Destructs `ltInv`: a resource satisfying the global invariant has all three
authoritative components present, and satisfies the six conjuncts. A Lean-side helper
(Rocq destructs the `match` inline). -/
theorem ltInv_dest {o : Option (LtAtomSet × LtAtomSet)} {a : LtAtomMS} {d : LtAtomSet}
    {g : Option GmapBorState} {gs : GmultisetBorState} {w : Option LtAtomSet}
    {wp : LtAtomSet} (h : ltInv (LtOk o a d g gs w wp)) :
    ∃ sa sd g' w', o = some (sa, sd) ∧ g = some g' ∧ w = some w'
      ∧ sd = d ∧ sa ∩ sd = ∅ ∧ w' = wp ∧ w' ⊆ d
      ∧ (∀ m, (m ∈ sa → MultiSet.multiplicity m a = 2)
            ∧ (m ∉ sa → MultiSet.multiplicity m a = 0))
      ∧ consistentModulo w' g' gs := by
  cases o with
  | none => exact h.elim
  | some p =>
    obtain ⟨sa, sd⟩ := p
    cases g with
    | none => exact h.elim
    | some g' =>
      cases w with
      | none => exact h.elim
      | some w' =>
        exact ⟨sa, sd, g', w', rfl, rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `lifetime_internals.ra.LtOk_incl_3`. -/
theorem LtOk_incl_3 {a : Option (LtAtomSet × LtAtomSet)} {b : LtAtomMS}
    {d1 d2 : LtAtomSet} {m : Option GmapBorState} {ms : GmultisetBorState}
    {w : Option LtAtomSet} {wp1 wp2 : LtAtomSet}
    (d_incl : d1 ⊆ d2) (wp_incl : wp1 ⊆ wp2) :
    LtOk a b d1 m ms w wp1 ≼ LtOk a b d2 m ms w wp2 := by
  refine ⟨LtOk none ∅ d2 none ∅ none wp2, ?_⟩
  show LtOk a b d2 m ms w wp2
      = (LtOk a b d1 m ms w wp1).op' (LtOk none ∅ d2 none ∅ none wp2)
  cases a <;> cases m <;> cases w <;>
    simp only [LtRa.op', Std.disjUnion_empty_right,
      LawfulSet.union_subset_absorption d_incl, LawfulSet.union_subset_absorption wp_incl]

/-- `lifetime_internals.ra.dead_subseteq_of_LtOk_incl`. -/
theorem dead_subseteq_of_LtOk_incl {o0 o1 : Option (LtAtomSet × LtAtomSet)}
    {a0 a1 : LtAtomMS} {d0 d1 : LtAtomSet} {m0 m1 : Option GmapBorState}
    {ms0 ms1 : GmultisetBorState} {w0 w1 : Option LtAtomSet} {wp0 wp1 : LtAtomSet}
    {r : LtRa}
    (incl : LtOk o0 a0 d0 m0 ms0 w0 wp0 = (LtOk o1 a1 d1 m1 ms1 w1 wp1) • r) :
    d1 ⊆ d0 := by
  have incl' : (LtOk o1 a1 d1 m1 ms1 w1 wp1).op' r = LtOk o0 a0 d0 m0 ms0 w0 wp0 := incl.symm
  obtain ⟨o1', a1', d1', m1', ms1', w1', wp1', o2, a2, d2, m2, ms2, w2, wp2,
    hx, _, _, _, hd, _, _, _, _⟩ := op'_eq_LtOk incl'
  cases hx
  rw [hd]
  exact LawfulSet.union_subset_left

/-- `lifetime_internals.ra.wp_subseteq_of_LtOk_incl`. -/
theorem wp_subseteq_of_LtOk_incl {o0 o1 : Option (LtAtomSet × LtAtomSet)}
    {a0 a1 : LtAtomMS} {d0 d1 : LtAtomSet} {m0 m1 : Option GmapBorState}
    {ms0 ms1 : GmultisetBorState} {w0 w1 : Option LtAtomSet} {wp0 wp1 : LtAtomSet}
    {r : LtRa}
    (incl : LtOk o0 a0 d0 m0 ms0 w0 wp0 = (LtOk o1 a1 d1 m1 ms1 w1 wp1) • r) :
    wp1 ⊆ wp0 := by
  have incl' : (LtOk o1 a1 d1 m1 ms1 w1 wp1).op' r = LtOk o0 a0 d0 m0 ms0 w0 wp0 := incl.symm
  obtain ⟨o1', a1', d1', m1', ms1', w1', wp1', o2, a2, d2, m2, ms2, w2, wp2,
    hx, _, _, _, _, _, _, _, hwp⟩ := op'_eq_LtOk incl'
  cases hx
  rw [hwp]
  exact LawfulSet.union_subset_left

/-- `lifetime_internals.ra.lemma_Some_g1_eq_g2_of_LtOk_incl`. -/
theorem lemma_Some_g1_eq_g2_of_LtOk_incl {r : LtRa}
    {o1 o2 : Option (LtAtomSet × LtAtomSet)} {a1 a2 : LtAtomMS} {d1 d2 : LtAtomSet}
    {g1 : GmapBorState} {g2 : Option GmapBorState} {gs1 gs2 : GmultisetBorState}
    {w1 w2 : Option LtAtomSet} {wp1 wp2 : LtAtomSet}
    (incl : (LtOk o1 a1 d1 (some g1) gs1 w1 wp1) • r = LtOk o2 a2 d2 g2 gs2 w2 wp2) :
    some g1 = g2 := by
  have incl' : (LtOk o1 a1 d1 (some g1) gs1 w1 wp1).op' r
      = LtOk o2 a2 d2 g2 gs2 w2 wp2 := incl
  obtain ⟨oA, aA, dA, mA, msA, wA, wpA, oB, aB, dB, mB, msB, wB, wpB,
    hx, _, _, _, _, hm, _, _, _⟩ := op'_eq_LtOk incl'
  cases hx
  exact hm.symm

/-- `lifetime_internals.ra.lemma_Some_g1_eq_g2_of_LtOk_incl2`. -/
theorem lemma_Some_g1_eq_g2_of_LtOk_incl2 {r : LtRa}
    {o1 o2 : Option (LtAtomSet × LtAtomSet)} {a1 a2 : LtAtomMS} {d1 d2 : LtAtomSet}
    {g1 : GmapBorState} {g2 : Option GmapBorState} {gs1 gs2 : GmultisetBorState}
    {w1 w2 : Option LtAtomSet} {wp1 wp2 : LtAtomSet}
    (incl : r • (LtOk o1 a1 d1 (some g1) gs1 w1 wp1) ≼ LtOk o2 a2 d2 g2 gs2 w2 wp2) :
    some g1 = g2 := by
  obtain ⟨t, ht⟩ := incl
  have ht' : LtOk o2 a2 d2 g2 gs2 w2 wp2
      = (LtOk o1 a1 d1 (some g1) gs1 w1 wp1).op' (r.op' t) := by
    rw [LtRa.assoc', ← LtRa.comm' r]; exact ht
  exact lemma_Some_g1_eq_g2_of_LtOk_incl ht'.symm

/-- `lifetime_internals.ra.lemma_Some_w1_eq_w2_of_LtOk_incl`. -/
theorem lemma_Some_w1_eq_w2_of_LtOk_incl {r : LtRa}
    {o1 o2 : Option (LtAtomSet × LtAtomSet)} {a1 a2 : LtAtomMS} {d1 d2 : LtAtomSet}
    {g1 g2 : Option GmapBorState} {gs1 gs2 : GmultisetBorState}
    {w1 : LtAtomSet} {w2 : Option LtAtomSet} {wp1 wp2 : LtAtomSet}
    (incl : (LtOk o1 a1 d1 g1 gs1 (some w1) wp1) • r = LtOk o2 a2 d2 g2 gs2 w2 wp2) :
    some w1 = w2 := by
  have incl' : (LtOk o1 a1 d1 g1 gs1 (some w1) wp1).op' r
      = LtOk o2 a2 d2 g2 gs2 w2 wp2 := incl
  obtain ⟨oA, aA, dA, mA, msA, wA, wpA, oB, aB, dB, mB, msB, wB, wpB,
    hx, _, _, _, _, _, _, hw, _⟩ := op'_eq_LtOk incl'
  cases hx
  exact hw.symm

/-- `lifetime_internals.ra.lemma_Some_w1_eq_w2_of_LtOk_incl2`. -/
theorem lemma_Some_w1_eq_w2_of_LtOk_incl2 {r : LtRa}
    {o1 o2 : Option (LtAtomSet × LtAtomSet)} {a1 a2 : LtAtomMS} {d1 d2 : LtAtomSet}
    {g1 g2 : Option GmapBorState} {gs1 gs2 : GmultisetBorState}
    {w1 : LtAtomSet} {w2 : Option LtAtomSet} {wp1 wp2 : LtAtomSet}
    (incl : (LtOk o1 a1 d1 g1 gs1 (some w1) wp1) • r ≼ LtOk o2 a2 d2 g2 gs2 w2 wp2) :
    some w1 = w2 := by
  obtain ⟨t, ht⟩ := incl
  have ht' : LtOk o2 a2 d2 g2 gs2 w2 wp2
      = (LtOk o1 a1 d1 g1 gs1 (some w1) wp1).op' (r.op' t) := by
    rw [LtRa.assoc']; exact ht
  exact lemma_Some_w1_eq_w2_of_LtOk_incl ht'.symm

/-- `lifetime_internals.ra.lt_ok_none_left`. -/
theorem lt_ok_none_left {o : Option (LtAtomSet × LtAtomSet)} {a1 a2 : LtAtomMS}
    {d1 d2 : LtAtomSet} {g : Option GmapBorState} {gs1 gs2 : GmultisetBorState}
    {w : Option LtAtomSet} {wp1 wp2 : LtAtomSet} :
    (LtOk none a1 d1 none gs1 none wp1) • (LtOk o a2 d2 g gs2 w wp2)
      = LtOk o (a1 ⊎ a2) (d1 ∪ d2) g (gs1 ⊎ gs2) w (wp1 ∪ wp2) := by
  cases o <;> cases g <;> cases w <;> rfl

/-- `lifetime_internals.ra.outlives_set`. -/
abbrev OutlivesSet := Std.ExtTreeSet (LtAtomSet × LtAtom) compare

/-- The camera `dfrac_agreeR (leibnizO outlives_set)`. -/
abbrev OutlivesRa := DFracAgree.DFracAgreeR (DiscreteO OutlivesSet)

/-- The camera `dfrac_agreeR (leibnizO (option (lt_atom * gset lt_atom)))`. -/
abbrev DelayedRa := DFracAgree.DFracAgreeR (DiscreteO (Option (LtAtom × LtAtomSet)))

/-- `lifetime_internals.ra.llft_logicGS`.

Rocq's `llft_logicΣ` / `subG_lt_logicΣ` are superseded by Lean's direct `ElemG`
typeclass synthesis, so they are not ported. -/
class LlftLogicGS (GF : BundledGFunctors) where
  llft_logic_inG : ElemG GF (constOF LtRa)
  exclG : ElemG GF (constOF (Excl Unit))
  outlivesG : ElemG GF (constOF OutlivesRa)
  delayedG : ElemG GF (constOF DelayedRa)

attribute [reducible, instance] LlftLogicGS.llft_logic_inG LlftLogicGS.exclG
  LlftLogicGS.outlivesG LlftLogicGS.delayedG

/-! ## The ghost-state definitions (`Section LlftHelperResources`) -/

section LlftHelperResources

variable {GF : BundledGFunctors} [LlftLogicGS GF]

local bi (IProp GF)

/-- `own γlt (a : ltUR)`. -/
abbrev iOwnLt (γ : GName) (a : LtRa) : IProp GF := iOwn (F := constOF LtRa) γ a

/-- `lifetime_internals.ra.lt_state`. -/
def ltState (sa sd : LtAtomSet) : LtRa := LtOk (some (sa, sd)) ∅ sd none ∅ none ∅

/-- `lifetime_internals.ra.LtState`. -/
def LtState (γlt : GName) (sa sd : LtAtomSet) : IProp GF := iOwnLt γlt (ltState sa sd)

/-- `lifetime_internals.ra.dead`. -/
def dead (k : LtAtom) : LtRa := LtOk none ∅ {k} none ∅ none ∅

/-- `lifetime_internals.ra.Dead`. -/
def Dead (γlt : GName) (k : LtAtom) : IProp GF := iOwnLt γlt (dead k)

/-- `lifetime_internals.ra.alive`. -/
def alive (k : LtAtom) : LtRa := LtOk none {k} ∅ none ∅ none ∅

/-- `lifetime_internals.ra.Alive`. -/
def Alive (γlt : GName) (k : LtAtom) : IProp GF := iOwnLt γlt (alive k)

/-- `lifetime_internals.ra.auth_bor_state`. -/
def authBorState (mbs : GmapBorState) : LtRa := LtOk none ∅ ∅ (some mbs) ∅ none ∅

/-- `lifetime_internals.ra.own_bor_state`. -/
def ownBorState (sn : SliceName) (bs : BorState) : LtRa :=
  LtOk none ∅ ∅ none {(sn, bs)} none ∅

/-- `lifetime_internals.ra.modulo_dead`. -/
def moduloDead (w : LtAtomSet) : LtRa := LtOk none ∅ w none ∅ (some w) w

/-- `lifetime_internals.ra.modulo_dead_pers`. -/
def moduloDeadPers (wp : LtAtom) : LtRa := LtOk none ∅ {wp} none ∅ none {wp}

/-- `lifetime_internals.ra.AuthBorState`. -/
def AuthBorState (γlt : GName) (mbs : GmapBorState) : IProp GF :=
  iOwnLt γlt (authBorState mbs)

/-- `lifetime_internals.ra.OwnBorState`. -/
def OwnBorState (γlt : GName) (sn : SliceName) (bs : BorState) : IProp GF :=
  iOwnLt γlt (ownBorState sn bs)

/-- `lifetime_internals.ra.ModuloDead`. -/
def ModuloDead (γlt : GName) (g : LtAtomSet) : IProp GF := iOwnLt γlt (moduloDead g)

/-- `lifetime_internals.ra.ModuloDeadPers`. -/
def ModuloDeadPers (γlt : GName) (g : LtAtom) : IProp GF := iOwnLt γlt (moduloDeadPers g)

/-- `lifetime_internals.ra.default_dead`. -/
def defaultDead : LtAtom := LtAtomSwell 0

/-- `lifetime_internals.ra.lt_alloc`. -/
theorem lt_alloc :
    ⊢ |==> ∃ γ, LtState (GF := GF) γ ∅ ∅ ∗ AuthBorState γ ∅ ∗ ModuloDead γ ∅ := by
  refine (iOwn_alloc (F := constOF LtRa)
      (ltState ∅ ∅ • (authBorState ∅ • moduloDead ∅)) ?_).trans
    (bupd_mono (exists_mono fun _ => iOwn_op.mp.trans (sep_mono_right iOwn_op.mp)))
  refine ⟨LtOk none ∅ ∅ none ∅ none ∅, ?_⟩
  simp only [ltState, authBorState, moduloDead, LtRa.op_eq, LtRa.op', ltInv,
    LawfulSet.union_empty_right,
    Std.disjUnion_empty_right]
  exact ⟨trivial, LawfulSet.inter_empty_left, trivial, LawfulSet.empty_subset,
    fun _ => ⟨fun hm => absurd hm LawfulSet.mem_empty, fun _ => multiplicity_empty⟩,
    fun _ _ _ _ _ hin => absurd hin Iris.Std.not_mem_empty,
    fun _ _ hin _ => absurd hin Iris.Std.not_mem_empty,
    fun _ _ _ _ _ he1 _ => absurd he1 Iris.Std.not_mem_empty⟩

/-- `lifetime_internals.ra.update_helper`. -/
theorem update_helper {a b : LtRa} (cond : ∀ z : LtRa, ltInv (a.op' z) → ltInv (b.op' z)) :
    a ~~> b := by
  rw [Update.discrete_total]
  intro y hy
  obtain ⟨t, hay⟩ : LtRa.valid' (a.op' y) := hy
  refine ⟨t, ?_⟩
  show ltInv ((b.op' y).op' t)
  rw [← LtRa.assoc']
  exact cond _ (by rw [LtRa.assoc']; exact hay)

/-- `lifetime_internals.ra.update_helper2`. -/
theorem update_helper2 {x y : LtRa}
    (cond : ∀ o a d m ms w wp, ltInv (x.op' (LtOk o a d m ms w wp)) →
      ltInv (y.op' (LtOk o a d m ms w wp))) :
    x ~~> y := by
  refine update_helper fun z => ?_
  cases z with
  | LtOk o a d m ms w wp => exact cond o a d m ms w wp
  | LtFail =>
    intro hinv
    exfalso
    have : x.op' LtFail = LtFail := by
      cases x with
      | LtFail => rfl
      | LtOk o a d m ms w wp => cases o <;> cases m <;> cases w <;> rfl
    rw [this] at hinv
    exact hinv

/-- `lifetime_internals.ra.alloc_bor_state`. -/
theorem alloc_bor_state (γlt : GName) (sn : SliceName) (mbs : GmapBorState) (bs : BorState)
    (hnone : bsGet mbs sn = none) :
    AuthBorState (GF := GF) γlt mbs ⊢
      |==> (AuthBorState γlt (bsInsert mbs sn bs) ∗ OwnBorState γlt sn bs) := by
  refine (iOwn_update (F := constOF LtRa)
      (a' := authBorState (bsInsert mbs sn bs) • ownBorState sn bs) ?_).trans
    (bupd_mono iOwn_op.mp)
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_left, LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  exact ⟨h1, h2, h3, h4, h5, consistentModulo_for_alloc_bs hnone consistentBs_refl hcm⟩

/-- `lifetime_internals.ra.alloc_bor_state2`. -/
theorem alloc_bor_state2 (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (sd al de de' : LtAtomSet) (hnone : bsGet mbs sn = none)
    (hcons : de = de' ∨ (¬(de' ## sd) ∧ ¬(de ## sd))) :
    ModuloDead (GF := GF) γlt sd ∗ AuthBorState γlt mbs ⊢
      |==> (ModuloDead γlt sd ∗ AuthBorState γlt (bsInsert mbs sn (Borrow al de'))
             ∗ OwnBorState γlt sn (Borrow al de)) := by
  refine (iOwn_update_op (F := constOF LtRa)
      (a' := moduloDead sd • (authBorState (bsInsert mbs sn (Borrow al de'))
                              • ownBorState sn (Borrow al de))) ?_).trans
    (bupd_mono (iOwn_op.mp.trans (sep_mono_right iOwn_op.mp)))
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [moduloDead, authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  exact ⟨h1, h2, h3, h4, h5, consistentModulo_for_alloc_bs hnone ⟨rfl, hcons⟩ hcm⟩

set_option linter.unusedVariables false in
/-- `lifetime_internals.ra.alloc_fake_bor_state_lts`. -/
theorem alloc_fake_bor_state_lts (γlt : GName) (sn : SliceName) (sa sd : LtAtomSet)
    (al de : LtAtomSet) (hnotdisj : ¬(al ## sd)) :
    ModuloDead (GF := GF) γlt sd ⊢
      |==> (ModuloDead γlt sd ∗ OwnBorState γlt sn (Borrow al de)) := by
  refine (iOwn_update (F := constOF LtRa)
      (a' := moduloDead sd • ownBorState sn (Borrow al de)) ?_).trans
    (bupd_mono iOwn_op.mp)
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [moduloDead, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  exact ⟨h1, h2, h3, h4, h5, consistentModulo_for_alloc_fake hnotdisj hcm⟩

/-- `lifetime_internals.ra.update_bor_state_borrow_fix_dead_helper`. -/
theorem update_bor_state_borrow_fix_dead_helper (γlt : GName) (sn : SliceName)
    (al de de' : LtAtomSet) (k k' : LtAtom) (hk : k ∈ de) (hk' : k' ∈ de') :
    ModuloDeadPers (GF := GF) γlt k ∗ ModuloDeadPers γlt k'
        ∗ OwnBorState γlt sn (Borrow al de) ==∗
      ModuloDeadPers γlt k ∗ ModuloDeadPers γlt k'
        ∗ OwnBorState γlt sn (Borrow al de') := by
  refine entails_wand ((iOwn_update_op_op (F := constOF LtRa)
      (a' := (moduloDeadPers k • moduloDeadPers k')
              • ownBorState sn (Borrow al de')) ?_).trans
    (bupd_mono ((iOwn_op.mp.trans (sep_mono_left iOwn_op.mp)).trans sep_assoc.mp)))
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [moduloDeadPers, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  have hkw : k ∈ w0 := by
    rw [h3]
    exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_union.mpr
      (Or.inl (LawfulSet.mem_singleton.mpr rfl))))
  have hk'w : k' ∈ w0 := by
    rw [h3]
    exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_union.mpr
      (Or.inr (LawfulSet.mem_singleton.mpr rfl))))
  refine ⟨h1, h2, h3, h4, h5, consistentModulo_for_fix ?_ hcm⟩
  exact ⟨rfl, Or.inr ⟨fun hd => hd k ⟨hk, hkw⟩, fun hd => hd k' ⟨hk', hk'w⟩⟩⟩

/-- `lifetime_internals.ra.update_bor_state_borrow_fix_dead`. -/
theorem update_bor_state_borrow_fix_dead (γlt : GName) (sn : SliceName)
    (al de de' : LtAtomSet) (k k' : LtAtom) (hk : k ∈ de) (hk' : k' ∈ de') :
    ModuloDeadPers (GF := GF) γlt k ∗ ModuloDeadPers γlt k'
        ∗ OwnBorState γlt sn (Borrow al de) ==∗
      OwnBorState γlt sn (Borrow al de') :=
  entails_wand
    ((wand_entails
        (update_bor_state_borrow_fix_dead_helper γlt sn al de de' k k' hk hk')).trans
      (bupd_mono (sep_elim_right.trans sep_elim_right)))

/-- `lifetime_internals.ra.update_bor_state_borrow_fix_dead_lts`. -/
theorem update_bor_state_borrow_fix_dead_lts (γlt : GName) (sd : LtAtomSet)
    (sn : SliceName) (al de de' : LtAtomSet)
    (hde : ¬(de ## sd)) (hde' : ¬(de' ## sd)) :
    ModuloDead (GF := GF) γlt sd ∗ OwnBorState γlt sn (Borrow al de) ==∗
      ModuloDead γlt sd ∗ OwnBorState γlt sn (Borrow al de') := by
  refine entails_wand ((iOwn_update_op (F := constOF LtRa)
      (a' := moduloDead sd • ownBorState sn (Borrow al de')) ?_).trans
    (bupd_mono iOwn_op.mp))
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [moduloDead, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  refine ⟨h1, h2, h3, h4, h5, consistentModulo_for_fix ?_ hcm⟩
  exact ⟨rfl, Or.inr ⟨hde, hde'⟩⟩

/-- `lifetime_internals.ra.update_bor_state_borrow_lts`. -/
theorem update_bor_state_borrow_lts (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (sd al de : LtAtomSet) (bs' : BorState) (hdisj : al ## sd) :
    ModuloDead (GF := GF) γlt sd ∗ AuthBorState γlt mbs
        ∗ OwnBorState γlt sn (Borrow al de) ⊢
      |==> (ModuloDead γlt sd ∗ AuthBorState γlt (bsInsert mbs sn bs')
             ∗ OwnBorState γlt sn bs') := by
  refine (iOwn_update_op_op (F := constOF LtRa)
      (a' := moduloDead sd • (authBorState (bsInsert mbs sn bs')
                              • ownBorState sn bs')) ?_).trans
    (bupd_mono (iOwn_op.mp.trans (sep_mono_right iOwn_op.mp)))
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [moduloDead, authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  refine ⟨h1, h2, h3, h4, h5, consistentModulo_for_update ?_ hcm⟩
  exact hdisj

/-- `lifetime_internals.ra.update_bor_state_unborrow_lts`. -/
theorem update_bor_state_unborrow_lts (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (sd bl al de : LtAtomSet) (bs' : BorState) :
    ModuloDead (GF := GF) γlt sd ∗ AuthBorState γlt mbs
        ∗ OwnBorState γlt sn (Unborrow bl al de) ⊢
      |==> (ModuloDead γlt sd ∗ AuthBorState γlt (bsInsert mbs sn bs')
             ∗ OwnBorState γlt sn bs') := by
  refine (iOwn_update_op_op (F := constOF LtRa)
      (a' := moduloDead sd • (authBorState (bsInsert mbs sn bs')
                              • ownBorState sn bs')) ?_).trans
    (bupd_mono (iOwn_op.mp.trans (sep_mono_right iOwn_op.mp)))
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [moduloDead, authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  refine ⟨h1, h2, h3, h4, h5, consistentModulo_for_update ?_ hcm⟩
  trivial

/-- `lifetime_internals.ra.delete_bor_state_borrow_lts`. -/
theorem delete_bor_state_borrow_lts (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (sd al de : LtAtomSet) (hdisj : al ## sd) :
    ModuloDead (GF := GF) γlt sd ∗ AuthBorState γlt mbs
        ∗ OwnBorState γlt sn (Borrow al de) ⊢
      |==> (ModuloDead γlt sd ∗ AuthBorState γlt (bsDelete mbs sn)) := by
  refine (iOwn_update_op_op (F := constOF LtRa)
      (a' := moduloDead sd • authBorState (bsDelete mbs sn)) ?_).trans
    (bupd_mono iOwn_op.mp)
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [moduloDead, authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  refine ⟨h1, h2, h3, h4, h5, consistentModulo_for_delete ?_ hcm⟩
  exact hdisj

/-- `lifetime_internals.ra.delete_bor_state_unborrow`. -/
theorem delete_bor_state_unborrow (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (bl al de : LtAtomSet) :
    AuthBorState (GF := GF) γlt mbs ∗ OwnBorState γlt sn (Unborrow bl al de) ⊢
      |==> AuthBorState γlt (bsDelete mbs sn) := by
  refine iOwn_update_op (F := constOF LtRa) (a' := authBorState (bsDelete mbs sn)) ?_
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_left, LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  refine ⟨h1, h2, h3, h4, h5, consistentModulo_for_delete ?_ hcm⟩
  trivial

/-- `lifetime_internals.ra.own_bor_state_borrow_modulo_dead_and`. -/
theorem own_bor_state_borrow_modulo_dead_and (γlt : GName) (sn : SliceName)
    (al de sd : LtAtomSet) (mbs : GmapBorState) :
    (OwnBorState (GF := GF) γlt sn (Borrow al de)
        ∧ (ModuloDead γlt sd ∗ AuthBorState γlt mbs)) ⊢
      OwnBorState γlt sn (Borrow al de) ∗ (ModuloDead γlt sd ∗ AuthBorState γlt mbs) := by
  refine (and_mono_right (iOwn_op (F := constOF LtRa)).mpr).trans
    ((iOwn_and_discrete_total
        (c := ownBorState sn (Borrow al de) • (moduloDead sd • authBorState mbs)) ?_).trans
      (iOwn_op.mp.trans (sep_mono_right iOwn_op.mp)))
  intro z hvalz hincl1 hincl2
  cases z with
  | LtFail =>
    exfalso
    obtain ⟨bb, hb⟩ := hvalz
    have hf : (LtFail : LtRa).op' bb = LtFail := by cases bb <;> rfl
    rw [hf] at hb
    exact hb
  | LtOk o a d g gs w wp =>
    obtain ⟨t, ht⟩ := hincl1
    cases t with
    | LtFail =>
      exfalso
      simp only [ownBorState, LtRa.op_eq, LtRa.op'] at ht
      cases ht
    | LtOk o1 a1 d1 g1 gs1 w1 wp1 =>
      simp only [ownBorState, LtRa.op_eq, LtRa.op', Std.disjUnion_empty_left,
        LawfulSet.union_empty_left] at ht
      injection ht with e1 e2 e3 e4 e5 e6 e7
      have hmd : (moduloDead sd : LtRa) • authBorState mbs
          = LtOk none ∅ sd (some mbs) ∅ (some sd) sd := by
        simp only [moduloDead, authBorState, LtRa.op_eq, LtRa.op',
          Std.disjUnion_empty_left, LawfulSet.union_empty_right]
      rw [hmd] at hincl2
      obtain ⟨t2, ht2⟩ := hincl2
      have hsubd : sd ⊆ d := dead_subseteq_of_LtOk_incl ht2
      have hsubwp : sd ⊆ wp := wp_subseteq_of_LtOk_incl ht2
      have hg : some mbs = g := lemma_Some_g1_eq_g2_of_LtOk_incl ht2.symm
      have hw : some sd = w := lemma_Some_w1_eq_w2_of_LtOk_incl ht2.symm
      refine ⟨LtOk o a d none gs1 none wp, ?_⟩
      simp only [ownBorState, moduloDead, authBorState, LtRa.op_eq, LtRa.op',
        Std.disjUnion_empty_left, Std.disjUnion_empty_right,
        LawfulSet.union_empty_left, LawfulSet.union_empty_right,
        LawfulSet.union_subset_absorption hsubd, LawfulSet.union_subset_absorption hsubwp,
        ← hg, ← hw, e5]

/-- `lifetime_internals.ra.agree_bor_state_borrow_lts`. -/
theorem agree_bor_state_borrow_lts (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (sd al de : LtAtomSet) (hal : al ## sd) :
    ModuloDead (GF := GF) γlt sd ∗ AuthBorState γlt mbs
        ∗ OwnBorState γlt sn (Borrow al de) ⊢
      ∃ de' : LtAtomSet,
        ⌜bsGet mbs sn = some (Borrow al de')
          ∧ (de = de' ∨ (¬(de' ## sd) ∧ ¬(de ## sd)))⌝ := by
  refine iOwn_cmraValid_op_op.trans (internalCmraValid_discrete.mp.trans
    ((pure_mono ?_).trans pure_exists.mpr))
  rintro ⟨b, lti⟩
  cases b with
  | LtFail => exact lti.elim
  | LtOk o a d g gs w wp =>
    rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
      simp only [moduloDead, authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
        LawfulSet.union_empty_right,
        Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti <;>
      try exact lti.elim
    obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
    obtain ⟨bs', hget, hcons⟩ :=
      consistentModulo_for_agree (bs := Borrow al de) hal hcm
    cases bs' with
    | Unborrow bl' al' de' =>
      exact absurd (hcons : Borrow al de = Unborrow bl' al' de') (by intro hh; cases hh)
    | Borrow al' de' =>
      obtain ⟨rfl, hde⟩ := hcons
      exact ⟨de', hget, hde⟩

/-- `lifetime_internals.ra.agree_bor_state_borrow_lts_and`. -/
theorem agree_bor_state_borrow_lts_and (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (sd al de : LtAtomSet) (hal : al ## sd) :
    (OwnBorState (GF := GF) γlt sn (Borrow al de)
        ∧ (ModuloDead γlt sd ∗ AuthBorState γlt mbs)) ⊢
      ∃ de' : LtAtomSet,
        ⌜bsGet mbs sn = some (Borrow al de')
          ∧ (de = de' ∨ (¬(de' ## sd) ∧ ¬(de ## sd)))⌝ := by
  refine (own_bor_state_borrow_modulo_dead_and γlt sn al de sd mbs).trans ?_
  refine .trans ?_ (agree_bor_state_borrow_lts γlt sn mbs sd al de hal)
  exact sep_assoc.symm.1.trans ((sep_mono_left sep_comm.mp).trans
    (sep_assoc.1.trans (sep_mono_right sep_comm.mp)))

/-- `lifetime_internals.ra.agree_bor_state_unborrow`. -/
theorem agree_bor_state_unborrow (γlt : GName) (sn : SliceName) (mbs : GmapBorState)
    (bl al de : LtAtomSet) :
    AuthBorState (GF := GF) γlt mbs ∗ OwnBorState γlt sn (Unborrow bl al de) ⊢
      ⌜bsGet mbs sn = some (Unborrow bl al de)⌝ := by
  refine iOwn_cmraValid_op.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_))
  rintro ⟨b, lti⟩
  cases b with
  | LtFail => exact lti.elim
  | LtOk o a d g gs w wp =>
    rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
      simp only [authBorState, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
        LawfulSet.union_empty_left, LawfulSet.union_empty_right,
        Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti <;>
      try exact lti.elim
    obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
    obtain ⟨bs', hget, hcons⟩ :=
      consistentModulo_for_agree (bs := Unborrow bl al de) trivial hcm
    exact (hcons : Unborrow bl al de = bs') ▸ hget

/-- `lifetime_internals.ra.distinct_bor_state_borrow_borrow_lts`. -/
theorem distinct_bor_state_borrow_borrow_lts (γlt : GName) (sn1 sn2 : SliceName)
    (al1 de1 al2 de2 sd : LtAtomSet) (hal1 : al1 ## sd) (hal2 : al2 ## sd) :
    ModuloDead (GF := GF) γlt sd
        ∗ OwnBorState γlt sn1 (Borrow al1 de1)
        ∗ OwnBorState γlt sn2 (Borrow al2 de2) ⊢
      ⌜sn1 ≠ sn2⌝ := by
  refine iOwn_cmraValid_op_op.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_))
  rintro ⟨b, lti⟩
  cases b with
  | LtFail => exact lti.elim
  | LtOk o a d g gs w wp =>
    rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
      simp only [moduloDead, ownBorState, LtRa.op_eq, LtRa.op', ltInv,
        LawfulSet.union_empty_right,
        Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti <;>
      try exact lti.elim
    obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
    exact consistentModulo_for_distinct (bs1 := Borrow al1 de1) (bs2 := Borrow al2 de2)
      hal1 hal2 hcm

instance coreId_dead (k : LtAtom) : ORA.CoreId (dead k) := ⟨rfl⟩

instance coreId_moduloDeadPers (k : LtAtom) : ORA.CoreId (moduloDeadPers k) := ⟨rfl⟩

/-- `lifetime_internals.ra.pers_dead2` (Rocq `Local Instance`). -/
instance pers_dead2 (γlt : GName) (k : LtAtom) : Persistent (Dead (GF := GF) γlt k) := by
  unfold Dead iOwnLt; infer_instance

/-- `lifetime_internals.ra.pers_modulo_dead2` (Rocq `Local Instance`). -/
instance pers_modulo_dead2 (γlt : GName) (k : LtAtom) :
    Persistent (ModuloDeadPers (GF := GF) γlt k) := by
  unfold ModuloDeadPers iOwnLt; infer_instance

/-- `lifetime_internals.ra.get_all_modulo_dead_pers`. -/
theorem get_all_modulo_dead_pers (γlt : GName) (sd : LtAtomSet) :
    ModuloDead (GF := GF) γlt sd ⊢
      ModuloDead γlt sd ∗ (∀ d, ⌜d ∈ sd⌝ -∗ ModuloDeadPers γlt d) := by
  haveI : ORA.CoreId (LtOk none ∅ sd none ∅ none sd : LtRa) := ⟨rfl⟩
  haveI : Persistent (iOwnLt (GF := GF) γlt (LtOk none ∅ sd none ∅ none sd)) := by
    unfold iOwnLt; infer_instance
  refine (BI.persistent_entails_left
    (Q := iOwnLt γlt (LtOk none ∅ sd none ∅ none sd)) ?_).trans (sep_mono_right ?_)
  · refine iOwn_mono ⟨moduloDead sd, ?_⟩
    show moduloDead sd = (LtOk none ∅ sd none ∅ none sd).op' (moduloDead sd)
    simp only [moduloDead, LtRa.op', Std.disjUnion_empty_left, LawfulSet.union_idem]
  · refine BI.forall_intro fun d => BI.wand_intro ?_
    refine sep_comm.mp.trans (sep_and.trans (BI.pure_elim_left fun hd => ?_))
    have hsub : ({d} : LtAtomSet) ⊆ sd := fun x hx => (LawfulSet.mem_singleton.mp hx) ▸ hd
    refine iOwn_mono ⟨LtOk none ∅ sd none ∅ none sd, ?_⟩
    show (LtOk none ∅ sd none ∅ none sd : LtRa)
        = (moduloDeadPers d).op' (LtOk none ∅ sd none ∅ none sd)
    simp only [moduloDeadPers, LtRa.op', Std.disjUnion_empty_left,
      LawfulSet.union_subset_absorption hsub]

/-- `lifetime_internals.ra.modulo_dead_pers_implies_dead`. -/
theorem modulo_dead_pers_implies_dead (γlt : GName) (d : LtAtom) :
    ModuloDeadPers (GF := GF) γlt d -∗ Dead γlt d := by
  refine entails_wand (iOwn_mono ⟨LtOk none ∅ {d} none ∅ none {d}, ?_⟩)
  show moduloDeadPers d = (dead d).op' (LtOk none ∅ {d} none ∅ none {d})
  simp only [moduloDeadPers, dead, LtRa.op', Std.disjUnion_empty_left,
    LawfulSet.union_idem, LawfulSet.union_empty_left]

/-- `lifetime_internals.ra.modulo_dead_new`. -/
theorem modulo_dead_new (γlt : GName) (k : LtAtom) (sd' : LtAtomSet) :
    Dead (GF := GF) γlt k ∗ ModuloDead γlt sd' ==∗ ModuloDead γlt (sd' ∪ {k}) := by
  refine entails_wand (iOwn_update_op (F := constOF LtRa)
    (a' := moduloDead (sd' ∪ {k})) ?_)
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [dead, moduloDead, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_left,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  refine ⟨?_, h2, ?_, ?_, h5, consistentModulo_for_kill_lt hcm⟩
  · rw [h1]; ext x; simp only [LawfulSet.mem_union]; grind only
  · ext x
    simp only [LawfulSet.mem_union] at h3 ⊢
    grind only [= LawfulSet.mem_union]
  · exact LawfulSet.union_subset_left

/-! ### Basics -/

/-- `lifetime_internals.ra.new_lt`. -/
theorem new_lt (γlt : GName) (k : LtAtom) (sa sd : LtAtomSet)
    (hsa : k ∉ sa) (hsd : k ∉ sd) :
    LtState (GF := GF) γlt sa sd ==∗
      LtState γlt (sa ∪ {k}) sd ∗ Alive γlt k ∗ Alive γlt k := by
  refine entails_wand ((iOwn_update (F := constOF LtRa)
      (a' := ltState (sa ∪ {k}) sd • (alive k • alive k)) ?_).trans
    (bupd_mono (iOwn_op.mp.trans (sep_mono_right iOwn_op.mp))))
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [ltState, alive, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_left, LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  refine ⟨h1, ?_, h3, h4, fun m => ?_, hcm⟩
  · refine LawfulSet.eq_empty_iff.mpr fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := LawfulSet.mem_inter.mp hx
    rcases LawfulSet.mem_union.mp hx1 with h | h
    · exact LawfulSet.eq_empty_iff.mp h2 x (LawfulSet.mem_inter.mpr ⟨h, hx2⟩)
    · exact hsd ((LawfulSet.mem_singleton.mp h) ▸ hx2)
  · refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases LawfulSet.mem_union.mp hm with h | h
      · have hne : m ≠ k := fun he => hsa (he ▸ h)
        rw [multiplicity_disjUnion, multiplicity_disjUnion,
          multiplicity_singleton_ne hne, (h5 m).1 h]
      · obtain rfl := LawfulSet.mem_singleton.mp h
        rw [multiplicity_disjUnion, multiplicity_disjUnion,
          multiplicity_singleton_eq, (h5 m).2 hsa]
    · have hm1 : m ∉ sa := fun hx => hm (LawfulSet.mem_union.mpr (Or.inl hx))
      have hne : m ≠ k :=
        fun he => hm (LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr he)))
      rw [multiplicity_disjUnion, multiplicity_disjUnion,
        multiplicity_singleton_ne hne, (h5 m).2 hm1]

/-- `lifetime_internals.ra.double_incl_lt_inv`. -/
theorem double_incl_lt_inv (a b z' : LtRa) (az : a ≼ z') (bz : b ≼ z') (valz : ✓ z') :
    ∃ z, a ≼ z ∧ b ≼ z ∧ ltInv z := by
  obtain ⟨t, valz⟩ : LtRa.valid' z' := valz
  refine ⟨z'.op' t, ?_, ?_, valz⟩
  · obtain ⟨t1, haz⟩ := az
    refine ⟨t1.op' t, ?_⟩
    show z'.op' t = a.op' (t1.op' t)
    rw [LtRa.assoc']
    exact congrArg (fun u => u.op' t) haz
  · obtain ⟨t1, hbz⟩ := bz
    refine ⟨t1.op' t, ?_⟩
    show z'.op' t = b.op' (t1.op' t)
    rw [LtRa.assoc']
    exact congrArg (fun u => u.op' t) hbz

/-- `lifetime_internals.ra.lt_state_incl_lt_ok`. -/
theorem lt_state_incl_lt_ok {sa sd sa1 sd1 : LtAtomSet} {a : LtAtomMS} {d : LtAtomSet}
    {g : Option GmapBorState} {gs : GmultisetBorState} {w : Option LtAtomSet}
    {wp : LtAtomSet}
    (lts : ltState sa sd ≼ LtOk (some (sa1, sd1)) a d g gs w wp) : sa = sa1 ∧ sd = sd1 := by
  obtain ⟨t, ht⟩ := lts
  have ht' : (LtOk (some (sa, sd)) ∅ sd none ∅ none ∅).op' t
      = LtOk (some (sa1, sd1)) a d g gs w wp := ht.symm
  obtain ⟨oA, aA, dA, mA, msA, wA, wpA, oB, aB, dB, mB, msB, wB, wpB,
    hx, _, ho, _, _, _, _, _, _⟩ := op'_eq_LtOk ht'
  cases hx
  have : (sa1, sd1) = (sa, sd) := Option.some.inj ho
  exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩

/-- `lifetime_internals.ra.alive_incl_lt_ok`. -/
theorem alive_incl_lt_ok {k : LtAtom} {sa1 sd1 : LtAtomSet} {a : LtAtomMS} {d : LtAtomSet}
    {g : Option GmapBorState} {gs : GmultisetBorState} {w : Option LtAtomSet}
    {wp : LtAtomSet}
    (lts : alive k ≼ LtOk (some (sa1, sd1)) a d g gs w wp)
    (lti : ltInv (LtOk (some (sa1, sd1)) a d g gs w wp)) : k ∈ sa1 := by
  obtain ⟨t, ht⟩ := lts
  have ht' : (LtOk none {k} ∅ none ∅ none ∅).op' t
      = LtOk (some (sa1, sd1)) a d g gs w wp := ht.symm
  obtain ⟨oA, aA, dA, mA, msA, wA, wpA, oB, aB, dB, mB, msB, wB, wpB,
    hx, _, _, ha, _⟩ := op'_eq_LtOk ht'
  cases hx
  obtain ⟨sa', sd', g', w', ho, _, _, _, _, _, _, hfm, _⟩ := ltInv_dest lti
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho).symm
  refine Classical.byContradiction fun hk => ?_
  have h0 := (hfm k).2 hk
  rw [ha, multiplicity_disjUnion, multiplicity_singleton_eq] at h0
  omega

/-- `lifetime_internals.ra.dead_incl_lt_ok`. -/
theorem dead_incl_lt_ok {k : LtAtom} {sa1 sd1 : LtAtomSet} {a : LtAtomMS} {d : LtAtomSet}
    {g : Option GmapBorState} {gs : GmultisetBorState} {w : Option LtAtomSet}
    {wp : LtAtomSet}
    (lts : dead k ≼ LtOk (some (sa1, sd1)) a d g gs w wp)
    (lti : ltInv (LtOk (some (sa1, sd1)) a d g gs w wp)) : k ∈ sd1 := by
  obtain ⟨t, ht⟩ := lts
  have ht' : (LtOk none ∅ {k} none ∅ none ∅).op' t
      = LtOk (some (sa1, sd1)) a d g gs w wp := ht.symm
  obtain ⟨oA, aA, dA, mA, msA, wA, wpA, oB, aB, dB, mB, msB, wB, wpB,
    hx, _, _, _, hd, _, _, _, _⟩ := op'_eq_LtOk ht'
  cases hx
  obtain ⟨sa', sd', g', w', ho, _, _, hsd, _⟩ := ltInv_dest lti
  have hsd1 : sd1 = d := by
    have := Option.some.inj ho
    have h2 := (Prod.mk.inj this).2
    exact h2 ▸ hsd
  rw [hsd1, hd]
  exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_singleton.mpr rfl))

/-- `lifetime_internals.ra.alive_dead_contradiction`. -/
theorem alive_dead_contradiction {k : LtAtom} {sa sd : LtAtomSet} {a : LtAtomMS}
    {d : LtAtomSet} {g : Option GmapBorState} {gs : GmultisetBorState}
    {w : Option LtAtomSet} {wp : LtAtomSet}
    (lti : ltInv (LtOk (some (sa, sd)) a d g gs w wp)) (hka : k ∈ sa) (hkd : k ∈ sd) :
    False := by
  obtain ⟨sa', sd', g', w', ho, _, _, _, hint, _⟩ := ltInv_dest lti
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho).symm
  exact LawfulSet.mem_empty (hint ▸ LawfulSet.mem_inter.mpr ⟨hka, hkd⟩)

/-- `lifetime_internals.ra.lt_state_alive`. -/
theorem lt_state_alive (γlt : GName) (k : LtAtom) (sa sd : LtAtomSet) :
    (LtState (GF := GF) γlt sa sd ∧ Alive γlt k) ⊢ ⌜k ∈ sa⌝ := by
  by_cases hk : k ∈ sa
  · exact BI.pure_intro hk
  · refine (iOwn_and_discrete_total_false (F := constOF LtRa)
      (a1 := ltState sa sd) (a2 := alive k) ?_).trans false_elim
    intro c' hv h1 h2
    obtain ⟨z, i1, i2, lti⟩ := double_incl_lt_inv _ _ _ h1 h2 hv
    cases z with
    | LtFail => exact lti.elim
    | LtOk o a d g gs w wp =>
      cases o with
      | none => exact lti.elim
      | some p =>
        obtain ⟨sa1, sd1⟩ := p
        obtain ⟨rfl, rfl⟩ := lt_state_incl_lt_ok i1
        exact hk (alive_incl_lt_ok i2 lti)

/-- `lifetime_internals.ra.lt_state_alive_set`. -/
theorem lt_state_alive_set (γlt : GName) (lt sa sd : LtAtomSet) :
    LtState (GF := GF) γlt sa sd ∗ ([∗set] k ∈ lt, Alive γlt k) ⊢ ⌜lt ⊆ sa⌝ := by
  have hgoal : (iprop(∀ x : LtAtom, ⌜x ∈ lt → x ∈ sa⌝) : IProp GF) ⊢ ⌜lt ⊆ sa⌝ :=
    pure_forall.mpr
  refine .trans ?_ hgoal
  refine forall_intro fun x => ?_
  by_cases hx : x ∈ lt
  · refine (sep_mono_right (Iris.BI.BigSepS.bigSepS_delete
      (Φ := fun k => Alive (GF := GF) γlt k) hx).mp).trans ?_
    refine (sep_mono_right sep_elim_left).trans ?_
    exact sep_and.trans ((lt_state_alive γlt x sa sd).trans (pure_mono fun h _ => h))
  · exact BI.pure_intro fun h => absurd h hx

/-- `lifetime_internals.ra.lt_state_dead`. -/
theorem lt_state_dead (γlt : GName) (k : LtAtom) (sa sd : LtAtomSet) :
    (LtState (GF := GF) γlt sa sd ∧ Dead γlt k) ⊢ ⌜k ∈ sd⌝ := by
  by_cases hk : k ∈ sd
  · exact BI.pure_intro hk
  · refine (iOwn_and_discrete_total_false (F := constOF LtRa)
      (a1 := ltState sa sd) (a2 := dead k) ?_).trans false_elim
    intro c' hv h1 h2
    obtain ⟨z, i1, i2, lti⟩ := double_incl_lt_inv _ _ _ h1 h2 hv
    cases z with
    | LtFail => exact lti.elim
    | LtOk o a d g gs w wp =>
      cases o with
      | none => exact lti.elim
      | some p =>
        obtain ⟨sa1, sd1⟩ := p
        obtain ⟨rfl, rfl⟩ := lt_state_incl_lt_ok i1
        exact hk (dead_incl_lt_ok i2 lti)

/-- `lifetime_internals.ra.lt_alive_dead_false`. -/
theorem lt_alive_dead_false (γlt : GName) (k : LtAtom) :
    (Alive (GF := GF) γlt k ∧ Dead γlt k) ⊢ False := by
  refine iOwn_and_discrete_total_false (F := constOF LtRa)
    (a1 := alive k) (a2 := dead k) ?_
  intro c' hv h1 h2
  obtain ⟨z, i1, i2, lti⟩ := double_incl_lt_inv _ _ _ h1 h2 hv
  cases z with
  | LtFail => exact lti.elim
  | LtOk o a d g gs w wp =>
    cases o with
    | none => exact lti.elim
    | some p =>
      obtain ⟨sa1, sd1⟩ := p
      exact alive_dead_contradiction lti (alive_incl_lt_ok i1 lti) (dead_incl_lt_ok i2 lti)

/-- `lifetime_internals.ra.alive_alive_alive_false`. -/
theorem alive_alive_alive_false (γlt : GName) (k : LtAtom) :
    Alive (GF := GF) γlt k ∗ Alive γlt k ∗ Alive γlt k ⊢ False := by
  refine iOwn_cmraValid_op_op.trans (internalCmraValid_discrete.mp.trans
    (pure_false ?_).mp)
  rintro ⟨b, lti⟩
  cases b with
  | LtFail => exact lti.elim
  | LtOk o a d g gs w wp =>
    rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
      simp only [alive, LtRa.op_eq, LtRa.op', ltInv,
        LawfulSet.union_empty_left, LawfulSet.union_empty_right,
        Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti <;>
      try exact lti.elim
    obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
    have hk := h5 k
    simp only [multiplicity_disjUnion, multiplicity_singleton_eq] at hk
    by_cases hks : k ∈ sa0
    · have hx := hk.1 hks; omega
    · have hx := hk.2 hks; omega

/-- `lifetime_internals.ra.kill_lt`. -/
theorem kill_lt (γlt : GName) (k : LtAtom) (sa sd : LtAtomSet) :
    LtState (GF := GF) γlt sa sd ∗ Alive γlt k ∗ Alive γlt k ==∗
      LtState γlt (sa \ {k}) (sd ∪ {k}) ∗ Dead γlt k := by
  refine entails_wand ((iOwn_update_op_op (F := constOF LtRa)
      (a' := ltState (sa \ {k}) (sd ∪ {k}) • dead k) ?_).trans
    (bupd_mono iOwn_op.mp))
  refine update_helper2 fun o a d g gs w wp lti => ?_
  rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
    simp only [ltState, alive, dead, LtRa.op_eq, LtRa.op', ltInv,
      LawfulSet.union_empty_left, LawfulSet.union_empty_right,
      Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
    try exact lti.elim
  obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
  have hd : ∀ x, x ∈ d → x ∈ sd := fun x hx => by
    rw [h1]; exact LawfulSet.mem_union.mpr (Or.inr hx)
  refine ⟨?_, ?_, h3, ?_, fun m => ?_, hcm⟩
  · refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
    · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_union.mpr (Or.inl hx)))
    · rcases LawfulSet.mem_union.mp hx with h | h
      · rcases LawfulSet.mem_union.mp h with h' | h'
        · exact h'
        · exact LawfulSet.mem_union.mpr (Or.inr h')
      · exact LawfulSet.mem_union.mpr (Or.inl (hd x h))
  · refine LawfulSet.eq_empty_iff.mpr fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := LawfulSet.mem_inter.mp hx
    obtain ⟨hxsa, hxk⟩ := LawfulSet.mem_diff.mp hx1
    rcases LawfulSet.mem_union.mp hx2 with h | h
    · exact LawfulSet.eq_empty_iff.mp h2 x (LawfulSet.mem_inter.mpr ⟨hxsa, h⟩)
    · exact hxk h
  · intro x hx
    rcases LawfulSet.mem_union.mp (h4 x hx) with h | h
    · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_union.mpr
        (Or.inl (LawfulSet.mem_union.mpr (Or.inl h)))))
    · exact LawfulSet.mem_union.mpr (Or.inr h)
  · have hk := h5 m
    rw [multiplicity_disjUnion, multiplicity_disjUnion] at hk
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨hms, hmk⟩ := LawfulSet.mem_diff.mp hm
      have hne : m ≠ k := fun he => hmk (LawfulSet.mem_singleton.mpr he)
      have hx := hk.1 hms
      rw [multiplicity_singleton_ne hne] at hx
      omega
    · by_cases hms : m ∈ sa
      · have hmk : m = k := Classical.byContradiction fun hne =>
          hm (LawfulSet.mem_diff.mpr ⟨hms, fun hx => hne (LawfulSet.mem_singleton.mp hx)⟩)
        subst hmk
        have hx := hk.1 hms
        rw [multiplicity_singleton_eq] at hx
        omega
      · have hx := hk.2 hms
        omega

/-- The multiset `list_to_set_disj (elements a)`: a `gset` viewed as a `gmultiset`
with every element at multiplicity one. -/
def setToMS (a : LtAtomSet) : LtAtomMS := Iris.Std.ListPerm.ofList a.toList

/-- `lifetime_internals.ra.bigSepS_alive_equiv_own`. -/
theorem bigSepS_alive_equiv_own (γlt : GName) (a : LtAtomSet) (ne_emp : a ≠ ∅) :
    ([∗set] k ∈ a, Alive (GF := GF) γlt k) ⊣⊢
      iOwnLt γlt (LtOk none (setToMS a) ∅ none ∅ none ∅) := by
  have hmin : ∀ (X : LtAtomSet) (y : LtAtom), y ∈ X →
      MultiSet.multiplicity y (setToMS X) = 1 := by
    intro X y h
    rw [setToMS, Iris.Std.ListPerm.multiplicity_ofList]
    exact List.Nodup.count_of_mem
      (Iris.Std.LawfulFiniteSet.toList_nodup (S := LtAtomSet) (A := LtAtom) (m := X))
      (Std.ExtTreeSet.mem_toList.mpr h)
  have hmout : ∀ (X : LtAtomSet) (y : LtAtom), y ∉ X →
      MultiSet.multiplicity y (setToMS X) = 0 := by
    intro X y h
    rw [setToMS, Iris.Std.ListPerm.multiplicity_ofList]
    exact List.count_eq_zero.mpr fun hh => h (Std.ExtTreeSet.mem_toList.mp hh)
  have hms : ∀ (x : LtAtom) (X : LtAtomSet), x ∉ X →
      setToMS ({x} ∪ X) = {x} ⊎ setToMS X := by
    intro x X hx
    refine LawfulMultiSet.ext fun y => ?_
    rw [multiplicity_disjUnion]
    by_cases hy : y ∈ ({x} : LtAtomSet) ∪ X
    · rcases LawfulSet.mem_union.mp hy with h | hyX
      · obtain rfl := LawfulSet.mem_singleton.mp h
        rw [hmin _ _ hy, multiplicity_singleton_eq,
          hmout _ _ hx]
      · have hne : y ≠ x := fun he => hx (he ▸ hyX)
        rw [hmin _ _ hy, multiplicity_singleton_ne hne,
          hmin _ _ hyX]
    · have hyX : y ∉ X := fun h => hy (LawfulSet.mem_union.mpr (Or.inr h))
      have hne : y ≠ x := fun he => hy (LawfulSet.mem_union.mpr
        (Or.inl (LawfulSet.mem_singleton.mpr he)))
      rw [hmout _ _ hy, multiplicity_singleton_ne hne,
        hmout _ _ hyX]
  have hsing : ∀ x : LtAtom, setToMS ({x} : LtAtomSet) = ({x} : LtAtomMS) := fun x =>
    LawfulMultiSet.ext fun y => by
      by_cases hy : y = x
      · subst hy
        rw [hmin _ _ (LawfulSet.mem_singleton.mpr rfl),
          multiplicity_singleton_eq]
      · rw [hmout _ _ (show y ∉ ({x} : LtAtomSet) from
          fun hh => hy (LawfulSet.mem_singleton.mp hh)), multiplicity_singleton_ne hy]
  refine Iris.Std.FiniteSet.set_ind
    (P := fun X => X ≠ ∅ → (([∗set] k ∈ X, Alive (GF := GF) γlt k) ⊣⊢
      iOwnLt γlt (LtOk none (setToMS X) ∅ none ∅ none ∅)))
    (fun h => absurd rfl h) ?_ a ne_emp
  intro x X hxX IH _
  rw [LawfulSet.insert_union]
  by_cases hX : X = ∅
  · subst hX
    rw [LawfulSet.union_empty_right, hsing x]
    exact Iris.BI.BigSepS.bigSepS_singleton
  · have hop : (alive x : LtRa) • LtOk none (setToMS X) ∅ none ∅ none ∅
        = LtOk none ({x} ⊎ setToMS X) ∅ none ∅ none ∅ := by
      simp only [alive, LtRa.op_eq, LtRa.op', LawfulSet.union_empty_left,
        Std.disjUnion_empty_left]
    rw [hms x X hxX, ← hop]
    refine (Iris.BI.BigSepS.bigSepS_union (Φ := fun k => Alive (GF := GF) γlt k)
      (LawfulSet.disjoint_singleton_left.mpr hxX)).trans ?_
    refine (sep_congr Iris.BI.BigSepS.bigSepS_singleton (IH hX)).trans ?_
    exact (iOwn_op (F := constOF LtRa)).symm

/-- `lifetime_internals.ra.mult_list_to_set_disj_not_in`. -/
theorem mult_list_to_set_disj_not_in (a : LtAtomSet) (x : LtAtom) (not_in : x ∉ a) :
    MultiSet.multiplicity x (setToMS a) = 0 := by
  rw [setToMS, Iris.Std.ListPerm.multiplicity_ofList]
  exact List.count_eq_zero.mpr fun h => not_in (Std.ExtTreeSet.mem_toList.mp h)

/-- `lifetime_internals.ra.mult_list_to_set_disj_in`. -/
theorem mult_list_to_set_disj_in (a : LtAtomSet) (x : LtAtom) (is_in : x ∈ a) :
    MultiSet.multiplicity x (setToMS a) = 1 := by
  rw [setToMS, Iris.Std.ListPerm.multiplicity_ofList]
  exact List.Nodup.count_of_mem
    (Iris.Std.LawfulFiniteSet.toList_nodup (S := LtAtomSet) (A := LtAtom) (m := a))
    (Std.ExtTreeSet.mem_toList.mpr is_in)

/-- `lifetime_internals.ra.multiplicity_le`. -/
theorem multiplicity_le {o1 o2 : Option (LtAtomSet × LtAtomSet)} {a1 a2 : LtAtomMS}
    {d1 d2 : LtAtomSet} {g1 g2 : Option GmapBorState} {gs1 gs2 : GmultisetBorState}
    {w1 w2 : Option LtAtomSet} {wp1 wp2 : LtAtomSet} {x : LtAtom}
    (incl : LtOk o1 a1 d1 g1 gs1 w1 wp1 ≼ LtOk o2 a2 d2 g2 gs2 w2 wp2) :
    MultiSet.multiplicity x a1 ≤ MultiSet.multiplicity x a2 := by
  obtain ⟨t, ht⟩ := incl
  have ht' : (LtOk o1 a1 d1 g1 gs1 w1 wp1).op' t = LtOk o2 a2 d2 g2 gs2 w2 wp2 := ht.symm
  obtain ⟨oA, aA, dA, mA, msA, wA, wpA, oB, aB, dB, mB, msB, wB, wpB,
    hx, _, _, ha, _, _, _, _, _⟩ := op'_eq_LtOk ht'
  cases hx
  rw [ha, multiplicity_disjUnion]
  omega

/-- `lifetime_internals.ra.own_and_alive`. -/
theorem own_and_alive (γlt : GName) (a1 a2 : LtAtomSet) :
    (iOwnLt (GF := GF) γlt (LtOk none (setToMS a1) ∅ none ∅ none ∅)
        ∧ iOwnLt γlt (LtOk none (setToMS a2) ∅ none ∅ none ∅)) ⊢
      iOwnLt γlt (LtOk none (setToMS (a1 ∪ a2)) ∅ none ∅ none ∅) := by
  refine iOwn_and_discrete_total (F := constOF LtRa) ?_
  intro z hvalz hincl1 hincl2
  cases z with
  | LtFail =>
    exfalso
    obtain ⟨bb, hb⟩ := hvalz
    have hf : (LtFail : LtRa).op' bb = LtFail := by cases bb <;> rfl
    rw [hf] at hb
    exact hb
  | LtOk o a d g gs w wp =>
    have hmul : ∀ x, MultiSet.multiplicity x (setToMS (a1 ∪ a2))
        ≤ MultiSet.multiplicity x a := by
      intro x
      have t1 := multiplicity_le (x := x) hincl1
      have t2 := multiplicity_le (x := x) hincl2
      by_cases h1 : x ∈ a1
      · rw [mult_list_to_set_disj_in _ _ h1] at t1
        rw [mult_list_to_set_disj_in _ _ (LawfulSet.mem_union.mpr (Or.inl h1))]
        omega
      · by_cases h2 : x ∈ a2
        · rw [mult_list_to_set_disj_in _ _ h2] at t2
          rw [mult_list_to_set_disj_in _ _ (LawfulSet.mem_union.mpr (Or.inr h2))]
          omega
        · rw [mult_list_to_set_disj_not_in _ _ (show x ∉ a1 ∪ a2 from fun hh =>
            (LawfulSet.mem_union.mp hh).elim h1 h2)]
          omega
    have ha : setToMS (a1 ∪ a2) ⊎ (a \ setToMS (a1 ∪ a2)) = a :=
      LawfulMultiSet.ext fun x => by
        rw [multiplicity_disjUnion, multiplicity_difference]
        have hx := hmul x
        omega
    refine ⟨LtOk o (a \ setToMS (a1 ∪ a2)) d g gs w wp, ?_⟩
    rw [lt_ok_none_left, ha]
    simp only [LawfulSet.union_empty_left, Std.disjUnion_empty_left]

/-- `lifetime_internals.ra.alive_and_bigSepS`. -/
theorem alive_and_bigSepS (γlt : GName) (a1 a2 : LtAtomSet) :
    (([∗set] k ∈ a1, Alive (GF := GF) γlt k) ∧ ([∗set] k ∈ a2, Alive γlt k)) ⊢
      [∗set] k ∈ a1 ∪ a2, Alive γlt k := by
  by_cases h1 : a1 = ∅
  · subst h1
    rw [LawfulSet.union_empty_left]
    exact and_elim_r
  · by_cases h2 : a2 = ∅
    · subst h2
      rw [LawfulSet.union_empty_right]
      exact and_elim_l
    · have hne : a1 ∪ a2 ≠ ∅ := fun h =>
        h1 (LawfulSet.eq_empty_iff.mpr fun x hx =>
          LawfulSet.eq_empty_iff.mp h x (LawfulSet.mem_union.mpr (Or.inl hx)))
      refine (and_mono (bigSepS_alive_equiv_own γlt a1 h1).mp
        (bigSepS_alive_equiv_own γlt a2 h2).mp).trans ?_
      exact (own_and_alive γlt a1 a2).trans
        (bigSepS_alive_equiv_own γlt (a1 ∪ a2) hne).mpr

/-- `lifetime_internals.ra.LtState_entails_Dead`. -/
theorem LtState_entails_Dead (γlt : GName) (k : LtAtom) (sa sd : LtAtomSet)
    (ksd : k ∈ sd) : LtState (GF := GF) γlt sa sd ⊢ Dead γlt k := by
  have hsub : ({k} : LtAtomSet) ⊆ sd := fun x hx => (LawfulSet.mem_singleton.mp hx) ▸ ksd
  refine iOwn_mono ⟨ltState sa sd, ?_⟩
  show ltState sa sd = (dead k).op' (ltState sa sd)
  simp only [ltState, dead, LtRa.op', Std.disjUnion_empty_left,
    LawfulSet.union_empty_left, LawfulSet.union_subset_absorption hsub]

/-- `lifetime_internals.ra.LtState_disjoint`. -/
theorem LtState_disjoint (γlt : GName) (sa sd : LtAtomSet) :
    LtState (GF := GF) γlt sa sd ⊢ ⌜sa ∩ sd = ∅⌝ := by
  refine iOwn_cmraValid.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_))
  rintro ⟨t, lti⟩
  cases hres : (ltState sa sd).op' t with
  | LtFail => rw [hres] at lti; exact lti.elim
  | LtOk o a d g gs w wp =>
    rw [hres] at lti
    obtain ⟨oA, aA, dA, mA, msA, wA, wpA, oB, aB, dB, mB, msB, wB, wpB,
      hx, _, ho, _⟩ := op'_eq_LtOk hres
    simp only [ltState] at hx
    cases hx
    obtain ⟨sa', sd', g', w', ho', _, _, _, hint, _⟩ := ltInv_dest lti
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ho.symm.trans ho'))
    exact hint

/-! ### Cancellation tokens -/

/-- `lifetime_internals.ra.CCancel`. -/
def CCancel (γ : GName) : IProp GF := iOwn (F := constOF (Excl Unit)) γ (Excl.excl ())

/-- `lifetime_internals.ra.new_cancel`. -/
theorem new_cancel : ⊢ |==> ∃ γ, CCancel (GF := GF) γ :=
  iOwn_alloc _ trivial

/-- `lifetime_internals.ra.cancel_cancel_false`. -/
theorem cancel_cancel_false (γc : GName) : CCancel (GF := GF) γc ∗ CCancel γc ⊢ False :=
  iOwn_cmraValid_op.trans
    (internalCmraValid_discrete.mp.trans (pure_false ORA.not_valid_excl_op_left).mp)

/-- `lifetime_internals.ra.not_subset_eq_get`. -/
theorem not_subset_eq_get (a b : LtAtomSet) (h : ¬ (a ⊆ b)) : ∃ k, k ∈ a ∧ k ∉ b := by
  refine Classical.byContradiction fun hc => h fun x hx => ?_
  exact Classical.byContradiction fun hnb => hc ⟨x, hx, hnb⟩

/-! ### Outlives and delayed-kill ghost state -/

/-- `lifetime_internals.ra.Outlives`. -/
def Outlives (γo : GName) (outlives : OutlivesSet) : IProp GF :=
  iOwn (F := constOF OutlivesRa) γo
    (DFracAgree.Frac.mk (Qp.half 1) (DiscreteO.mk outlives))

/-- `lifetime_internals.ra.outlives_alloc`. -/
theorem outlives_alloc (o : OutlivesSet) :
    ⊢ |==> ∃ γo, Outlives (GF := GF) γo o ∗ Outlives γo o := by
  refine (iOwn_alloc (F := constOF OutlivesRa)
      (DFracAgree.Frac.mk (Qp.half 1) (DiscreteO.mk o)
        • DFracAgree.Frac.mk (Qp.half 1) (DiscreteO.mk o)) ?_).trans
    (bupd_mono (exists_mono fun _ => iOwn_op.mp))
  exact DFracAgree.Frac.op_valid.mpr ⟨by simp [Qp.half_add_half], rfl⟩

/-- `lifetime_internals.ra.outlives_agree`. -/
theorem outlives_agree (γo : GName) (o1 o2 : OutlivesSet) :
    Outlives (GF := GF) γo o1 ∗ Outlives γo o2 ⊢ ⌜o1 = o2⌝ := by
  refine iOwn_cmraValid_op.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_))
  exact fun hv => DiscreteO.eqv_inj (DFracAgree.Frac.op_valid.mp hv).2

/-- `lifetime_internals.ra.outlives_update`. -/
theorem outlives_update (γo : GName) (o1 o2 o : OutlivesSet) :
    Outlives (GF := GF) γo o1 ∗ Outlives γo o2 ==∗ Outlives γo o ∗ Outlives γo o :=
  entails_wand (iOwn_op.mpr.trans
    ((iOwn_update (DFracAgree.Frac.update₂ (Qp.half_add_half 1))).trans
      (bupd_mono iOwn_op.mp)))

/-- `lifetime_internals.ra.Delayed`. -/
def Delayed (γd : GName) (opt_k : Option (LtAtom × LtAtomSet)) : IProp GF :=
  iOwn (F := constOF DelayedRa) γd
    (DFracAgree.Frac.mk (Qp.half 1) (DiscreteO.mk opt_k))

/-- `lifetime_internals.ra.delayed_alloc`. -/
theorem delayed_alloc (d : Option (LtAtom × LtAtomSet)) :
    ⊢ |==> ∃ γd, Delayed (GF := GF) γd d ∗ Delayed γd d := by
  refine (iOwn_alloc (F := constOF DelayedRa)
      (DFracAgree.Frac.mk (Qp.half 1) (DiscreteO.mk d)
        • DFracAgree.Frac.mk (Qp.half 1) (DiscreteO.mk d)) ?_).trans
    (bupd_mono (exists_mono fun _ => iOwn_op.mp))
  exact DFracAgree.Frac.op_valid.mpr ⟨by simp [Qp.half_add_half], rfl⟩

/-- `lifetime_internals.ra.delayed_agree`. -/
theorem delayed_agree (γd : GName) (d1 d2 : Option (LtAtom × LtAtomSet)) :
    Delayed (GF := GF) γd d1 ∗ Delayed γd d2 ⊢ ⌜d1 = d2⌝ := by
  refine iOwn_cmraValid_op.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_))
  exact fun hv => DiscreteO.eqv_inj (DFracAgree.Frac.op_valid.mp hv).2

/-- `lifetime_internals.ra.delayed_update`. -/
theorem delayed_update (γd : GName) (d1 d2 d : Option (LtAtom × LtAtomSet)) :
    Delayed (GF := GF) γd d1 ∗ Delayed γd d2 ==∗ Delayed γd d ∗ Delayed γd d :=
  entails_wand (iOwn_op.mpr.trans
    ((iOwn_update (DFracAgree.Frac.update₂ (Qp.half_add_half 1))).trans
      (bupd_mono iOwn_op.mp)))

end LlftHelperResources

end VerusBelt.Lifetime.Internals
