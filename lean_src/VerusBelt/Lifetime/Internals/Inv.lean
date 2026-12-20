/-
Port of `src/lambda_verus/lifetime/lifetime_internals/inv.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.inv` — the full-borrow invariant

This is the invariant part of the lifetime logic that is relevant for *full borrows*
(and indexed borrows).

## Namespaces

`Nllft` and `NllftG` are the masks that are part of the "public" interface.

`NllftG` has two important sub-namespaces: `Nmain`, where the main invariant goes, and
`Nbox`, where the box state goes.  `Nbox` has to be part of `NllftG` so that one can
guard on borrowed propositions.

`NllftO` is for the part of the invariant that has to live *outside* `NllftG` (see the
explanation on `outerInv`).

## Porting notes

* `gmap slice_name bool` and `gmap_props Σ` are `GmapOf Bool` and `GmapOf (IProp GF)`
  respectively, where `GmapOf` is `Ra.lean`'s type *constructor* abbreviation.  Writing
  `GmapOf V` rather than the expanded `Std.ExtTreeMap SliceName V compare` is what lets
  `[∗map]`, `Iris.Std.get?`, `Iris.Std.insert`, … resolve their `M : Type → Type`
  parameter; with the expanded form Lean cannot solve the higher-order unification
  problem.  `GmapOf (IProp GF)` is definitionally `Ra.lean`'s `GmapProps GF`.
* Rocq's `m !! sn` / `<[sn := v]> m` / `delete sn m` are `Iris.Std.get?`/`insert`/
  `delete` with `(M := GmapOf)`.  For `GmapBorState` the wrappers `bsGet`/`bsInsert`/
  `bsDelete` from `Ra.lean` are reused; for the other two value types this file adds
  `bmGet`/`bmInsert`/`bmDelete` (bool maps) and `mpGet`/`mpInsert`/`mpDelete`
  (proposition maps).
* Rocq's `dom m1 = dom m2` is `Iris.Std.PartialMap.dom m1 = Iris.Std.PartialMap.dom m2`,
  where `dom : M V → (K → Prop)`.  (This is also how iris-lean's own `bigSepM2` states
  it.)  `size X` is `Iris.Std.FiniteSet.size X`.
* `bool_decide φ` is `decide φ`.  `⊆` on `LtAtomSet` has no `Decidable` instance
  upstream, so this file adds one (`decidableSubsetLtAtomSet`).
* `slice` / `box` are the *guarding-based* fork,
  `VerusBelt.Guarding.Lib.slice` / `.box`, not `Iris.slice` / `Iris.box`.
-/

namespace VerusBelt.Lifetime.Internals

-- `Iris.box` / `Iris.slice` are the *upstream* boxes; this file needs the
-- guarding-based fork from `VerusBelt.Guarding.Lib`, so the upstream names are hidden.
open Iris hiding box slice
open Iris.BI Iris.Std OFE
open Iris.BI.BigSepM Iris.BI.BigSepS
open VerusBelt.Guarding.Lib (slice box)

/-! ## Namespaces -/

/-- `lifetime_internals.inv.Nllft`. -/
def Nllft : Namespace := nroot .@ "leaf_lifetime_logic"

/-- `lifetime_internals.inv.NllftG`. -/
def NllftG : Namespace := (nroot .@ "leaf_lifetime_logic") .@ "guarding"

/-- `lifetime_internals.inv.NllftO`. -/
def NllftO : Namespace := (nroot .@ "leaf_lifetime_logic") .@ "other"

/-- `lifetime_internals.inv.Nmain`. -/
def Nmain : Namespace := NllftG .@ "main"

/-- `lifetime_internals.inv.Nbox`. -/
def Nbox : Namespace := NllftG .@ "box"

/-- `lifetime_internals.inv.NllftUsr`. -/
def NllftUsr : Namespace := (nroot .@ "leaf_lifetime_logic") .@ "user"

/-- `lifetime_internals.inv.NllftUsr2`. -/
def NllftUsr2 : Namespace := NllftG .@ "user"

/-! ## Swell atoms -/

/-- `lifetime_internals.inv.swell`. -/
def swell (k : LtAtom) : Bool :=
  match k with
  | LtAtomSwell _ => true
  | LtAtomNotSwell _ => false

/-- `lifetime_internals.inv.swell_set`. -/
def swellSet (ks : LtAtomSet) : Prop := ∀ k, k ∈ ks → swell k

/-- `lifetime_internals.inv.swell_set_union`. -/
theorem swell_set_union (a b : LtAtomSet) (ha : swellSet a) (hb : swellSet b) :
    swellSet (a ∪ b) := by
  intro x hin
  rcases LawfulSet.mem_union.mp hin with h | h
  · exact ha x h
  · exact hb x h

/-- `lifetime_internals.inv.swell_set_default_dead`. -/
theorem swell_set_default_dead : swellSet {defaultDead} := by
  intro x hin
  rw [LawfulSet.mem_singleton.mp hin]
  rfl

/-- `⊆` on `LtAtomSet` (`gset lt_atom`) is decidable; Rocq gets this from stdpp's
`set_unfold`/`Decision` instances, iris-lean does not provide it. -/
instance decidableSubsetLtAtomSet (a b : LtAtomSet) : Decidable (a ⊆ b) :=
  decidable_of_iff (∀ x ∈ Iris.Std.FiniteSet.toList a, x ∈ b)
    ⟨fun h x hx => h x (Iris.Std.LawfulFiniteSet.mem_toList.mpr hx),
     fun h x hx => h x (Iris.Std.LawfulFiniteSet.mem_toList.mp hx)⟩

/-! ## Map plumbing

Thin wrappers pinning `M := GmapOf`, in the style of `Ra.lean`'s `bsGet`/`bsInsert`/
`bsDelete`. -/

/-- Rocq `f !! sn`, for `f : gmap slice_name bool`. -/
abbrev bmGet (m : GmapOf Bool) (sn : SliceName) : Option Bool :=
  Iris.Std.get? (M := GmapOf) m sn

/-- Rocq `<[sn := b]> f`, for `f : gmap slice_name bool`. -/
abbrev bmInsert (m : GmapOf Bool) (sn : SliceName) (b : Bool) : GmapOf Bool :=
  Iris.Std.insert (M := GmapOf) m sn b

/-- Rocq `delete sn f`, for `f : gmap slice_name bool`. -/
abbrev bmDelete (m : GmapOf Bool) (sn : SliceName) : GmapOf Bool :=
  Iris.Std.delete (M := GmapOf) m sn

/-- Rocq `lookup_delete` for `GmapBorState`; companion to `Ra.lean`'s
`bsGet_delete_ne`, which only covers the `≠` case. -/
theorem bsGet_delete_eq {m : GmapBorState} {sn sn' : SliceName} (h : sn = sn') :
    bsGet (bsDelete m sn) sn' = none := Iris.Std.get?_delete_eq (M := GmapOf) h

section Props

variable {GF : BundledGFunctors}

/-- Rocq `mprops !! sn`. -/
abbrev mpGet (m : GmapOf (IProp GF)) (sn : SliceName) : Option (IProp GF) :=
  Iris.Std.get? (M := GmapOf) m sn

/-- Rocq `<[sn := P]> mprops`. -/
abbrev mpInsert (m : GmapOf (IProp GF)) (sn : SliceName) (P : IProp GF) :
    GmapOf (IProp GF) :=
  Iris.Std.insert (M := GmapOf) m sn P

/-- Rocq `delete sn mprops`. -/
abbrev mpDelete (m : GmapOf (IProp GF)) (sn : SliceName) : GmapOf (IProp GF) :=
  Iris.Std.delete (M := GmapOf) m sn

end Props

section FullBorrows

local stepindex Nat

variable {GF : BundledGFunctors} [LlftLogicGS GF] {hlc : HasLC} [InvGS_gen hlc GF]
  [Iris.BoxG GF]
variable (γ γo γd : GName)

local bi (IProp GF)

/-! ## `boxmap`, well-formedness of the borrow-state map -/

/-- `lifetime_internals.inv.boxmap`.

The `gmap slice_name bool` that the box is indexed by: a `Borrow al de` slice is *full*
exactly when all of `al` is alive and some of `de` is dead; an `Unborrow` slice is
always empty. -/
def boxmap (alive dead : LtAtomSet) (m : GmapBorState) : GmapOf Bool :=
  Iris.Std.PartialMap.map (M := GmapOf)
    (fun bs => match bs with
      | Borrow al de => decide (al ⊆ alive ∧ ¬(de ## dead))
      | Unborrow _ _ _ => false) m

/-- `lifetime_internals.inv.outlives_consistent`.

`(A, B) ∈ outlives` means "`A` must end before `B`": `A` alive implies `B` alive, and
`B` dead implies `A` dead. -/
def outlivesConsistent (dead : LtAtomSet) (outlives : OutlivesSet) : Prop :=
  ∀ o : LtAtomSet × LtAtom, o ∈ outlives → o.2 ∈ dead → ¬(o.1 ## dead)

/-- `lifetime_internals.inv.map_wf`. -/
def mapWf (alive dead blocked : LtAtomSet) (outlives : OutlivesSet) (m : GmapBorState) :
    Prop :=
  alive ## dead
  ∧ blocked ⊆ alive
  ∧ defaultDead ∈ dead
  ∧ (∀ sn bs, bsGet m sn = some bs → match bs with
      | Borrow al de => (al ∪ de) ⊆ (alive ∪ dead) ∧ swellSet al ∧ swellSet de
      | Unborrow bl al de => bl ⊆ blocked ∧ ¬(de ## dead)
          ∧ (∀ a, a ∈ al → (bl, a) ∈ outlives)
          ∧ (al ∪ de) ⊆ (alive ∪ dead))
  ∧ (∀ sn1 bs1 sn2 bs2, sn1 ≠ sn2 → bsGet m sn1 = some bs1 → bsGet m sn2 = some bs2 →
      match bs1, bs2 with
      | Unborrow bl1 _ _, Unborrow bl2 _ _ => bl1 ## bl2
      | _, _ => True)
  ∧ (∀ o : LtAtomSet × LtAtom, o ∈ outlives → o.1 ⊆ alive ∪ dead ∧ o.2 ∈ alive ∪ dead)

/-- `lifetime_internals.inv.map_wf_insert_unborrow`. -/
theorem map_wf_insert_unborrow (alive dead blocked bl al de : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (sn : SliceName)
    (hal : al ⊆ alive) (hblalive : bl ⊆ alive) (hde : ¬(de ## dead))
    (hdewf : de ⊆ (alive ∪ dead)) (hbl : bl ## blocked)
    (ho : ∀ a : LtAtom, a ∈ al → (bl, a) ∈ outlives)
    (hwf : mapWf alive dead blocked outlives mbs) :
    mapWf alive dead (blocked ∪ bl) outlives (bsInsert mbs sn (Unborrow bl al de)) := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3⟩ := hwf
  refine ⟨h1, ?_, h3, ?_, ?_, hf3⟩
  · intro x hx
    rcases LawfulSet.mem_union.mp hx with h | h
    · exact h2 x h
    · exact hblalive x h
  · intro sn' bs' hsn
    rcases Decidable.em (sn = sn') with hq | hq
    · subst hq
      rw [bsGet_insert_eq] at hsn
      obtain rfl : bs' = Unborrow bl al de := (Option.some.inj hsn).symm
      refine ⟨LawfulSet.union_subset_right, hde, ho, ?_⟩
      intro x hx
      rcases LawfulSet.mem_union.mp hx with h | h
      · exact LawfulSet.mem_union.mpr (Or.inl (hal x h))
      · exact hdewf x h
    · rw [bsGet_insert_ne hq] at hsn
      have hf := hf1 sn' bs' hsn
      cases bs' with
      | Borrow al' de' => exact hf
      | Unborrow bl' al' de' =>
        exact ⟨LawfulSet.subset_trans hf.1 LawfulSet.union_subset_left,
          hf.2.1, hf.2.2.1, hf.2.2.2⟩
  · intro sn1 bs1 sn2 bs2 hne hs1 hs2
    rcases Decidable.em (sn = sn1) with hq1 | hq1
    · subst hq1
      rw [bsGet_insert_eq] at hs1
      obtain rfl : bs1 = Unborrow bl al de := (Option.some.inj hs1).symm
      rw [bsGet_insert_ne hne] at hs2
      cases bs2 with
      | Borrow al2 de2 => trivial
      | Unborrow bl2 al2 de2 =>
        exact LawfulSet.disjoint_subset_right (hf1 sn2 _ hs2).1 hbl
    rcases Decidable.em (sn = sn2) with hq2 | hq2
    · subst hq2
      rw [bsGet_insert_eq] at hs2
      obtain rfl : bs2 = Unborrow bl al de := (Option.some.inj hs2).symm
      rw [bsGet_insert_ne (fun hh => hne hh.symm)] at hs1
      cases bs1 with
      | Borrow al1 de1 => trivial
      | Unborrow bl1 al1 de1 =>
        exact LawfulSet.disjoint_symm
          (LawfulSet.disjoint_subset_right (hf1 sn1 _ hs1).1 hbl)
    rw [bsGet_insert_ne hq1] at hs1
    rw [bsGet_insert_ne hq2] at hs2
    exact hf2 sn1 bs1 sn2 bs2 hne hs1 hs2

-- `hal` and `hbl` are part of the Rocq statement but are not needed by the Lean proof.
set_option linter.unusedVariables false in
/-- `lifetime_internals.inv.map_wf_delete_unborrow`. -/
theorem map_wf_delete_unborrow (alive dead blocked bl al de : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (sn : SliceName)
    (hal : al ⊆ alive) (hbl : bl ⊆ blocked)
    (hmbssn : bsGet mbs sn = some (Unborrow bl al de))
    (hwf : mapWf alive dead blocked outlives mbs) :
    mapWf alive dead (blocked \ bl) outlives (bsDelete mbs sn) := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3⟩ := hwf
  refine ⟨h1, LawfulSet.subset_trans LawfulSet.diff_subset_left h2, h3, ?_, ?_, hf3⟩
  · intro sn' bs' hsn
    rcases Decidable.em (sn = sn') with hq | hq
    · rw [bsGet_delete_eq hq] at hsn; cases hsn
    rw [bsGet_delete_ne hq] at hsn
    have hf := hf1 sn' bs' hsn
    cases bs' with
    | Borrow al' de' => exact hf
    | Unborrow bl' al' de' =>
      refine ⟨?_, hf.2.1, hf.2.2.1, hf.2.2.2⟩
      have hdisj : bl ## bl' :=
        hf2 sn (Unborrow bl al de) sn' (Unborrow bl' al' de') hq hmbssn hsn
      intro x hx
      exact LawfulSet.mem_diff.mpr ⟨hf.1 x hx, fun hxbl => hdisj x ⟨hxbl, hx⟩⟩
  · intro sn1 bs1 sn2 bs2 hne hs1 hs2
    rcases Decidable.em (sn = sn1) with hq1 | hq1
    · rw [bsGet_delete_eq hq1] at hs1; cases hs1
    rcases Decidable.em (sn = sn2) with hq2 | hq2
    · rw [bsGet_delete_eq hq2] at hs2; cases hs2
    rw [bsGet_delete_ne hq1] at hs1
    rw [bsGet_delete_ne hq2] at hs2
    exact hf2 sn1 bs1 sn2 bs2 hne hs1 hs2

/-- `lifetime_internals.inv.map_wf_insert`. -/
theorem map_wf_insert (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (m : GmapBorState) (sn : SliceName) (al de : LtAtomSet)
    (hswell_al : swellSet al) (hswell_de : swellSet de)
    (hwf : mapWf alive dead blocked outlives m)
    (halde : (al ∪ de) ⊆ (alive ∪ dead)) :
    mapWf alive dead blocked outlives (bsInsert m sn (Borrow al de)) := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3⟩ := hwf
  refine ⟨h1, h2, h3, ?_, ?_, hf3⟩
  · intro sn' bs' hsn
    rcases Decidable.em (sn = sn') with hq | hq
    · subst hq
      rw [bsGet_insert_eq] at hsn
      obtain rfl : bs' = Borrow al de := (Option.some.inj hsn).symm
      exact ⟨halde, hswell_al, hswell_de⟩
    · rw [bsGet_insert_ne hq] at hsn
      exact hf1 sn' bs' hsn
  · intro sn1 bs1 sn2 bs2 hne hs1 hs2
    rcases Decidable.em (sn = sn1) with hq1 | hq1
    · subst hq1
      rw [bsGet_insert_eq] at hs1
      obtain rfl : bs1 = Borrow al de := (Option.some.inj hs1).symm
      trivial
    rcases Decidable.em (sn = sn2) with hq2 | hq2
    · subst hq2
      rw [bsGet_insert_eq] at hs2
      obtain rfl : bs2 = Borrow al de := (Option.some.inj hs2).symm
      cases bs1 <;> trivial
    rw [bsGet_insert_ne hq1] at hs1
    rw [bsGet_insert_ne hq2] at hs2
    exact hf2 sn1 bs1 sn2 bs2 hne hs1 hs2

/-- `lifetime_internals.inv.map_wf_delete`. -/
theorem map_wf_delete (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (m : GmapBorState) (sn : SliceName) (hwf : mapWf alive dead blocked outlives m) :
    mapWf alive dead blocked outlives (bsDelete m sn) := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3⟩ := hwf
  refine ⟨h1, h2, h3, ?_, ?_, hf3⟩
  · intro sn' bs' hsn
    rcases Decidable.em (sn = sn') with hq | hq
    · rw [bsGet_delete_eq hq] at hsn; cases hsn
    · rw [bsGet_delete_ne hq] at hsn
      exact hf1 sn' bs' hsn
  · intro sn1 bs1 sn2 bs2 hne hs1 hs2
    rcases Decidable.em (sn = sn1) with hq1 | hq1
    · rw [bsGet_delete_eq hq1] at hs1; cases hs1
    rcases Decidable.em (sn = sn2) with hq2 | hq2
    · rw [bsGet_delete_eq hq2] at hs2; cases hs2
    rw [bsGet_delete_ne hq1] at hs1
    rw [bsGet_delete_ne hq2] at hs2
    exact hf2 sn1 bs1 sn2 bs2 hne hs1 hs2

/-- `lifetime_internals.inv.map_wf_new_lt`. -/
theorem map_wf_new_lt (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (k : LtAtom) (hk : k ∉ alive ∪ dead)
    (hwf : mapWf alive dead blocked outlives mbs) :
    mapWf (alive ∪ {k}) dead blocked outlives mbs := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3⟩ := hwf
  have hmono : ∀ x : LtAtom, x ∈ alive ∪ dead → x ∈ (alive ∪ {k}) ∪ dead := by
    intro x hx
    rcases LawfulSet.mem_union.mp hx with h | h
    · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_union.mpr (Or.inl h)))
    · exact LawfulSet.mem_union.mpr (Or.inr h)
  refine ⟨?_, ?_, h3, ?_, hf2, ?_⟩
  · refine LawfulSet.disjoint_union_left.mpr ⟨h1, LawfulSet.disjoint_singleton_left.mpr ?_⟩
    exact fun hkd => hk (LawfulSet.mem_union.mpr (Or.inr hkd))
  · exact LawfulSet.subset_trans h2 LawfulSet.union_subset_left
  · intro sn bs hsn
    have hf := hf1 sn bs hsn
    cases bs with
    | Borrow al de => exact ⟨fun x hx => hmono x (hf.1 x hx), hf.2.1, hf.2.2⟩
    | Unborrow bl al de =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, fun x hx => hmono x (hf.2.2.2 x hx)⟩
  · intro o ho
    exact ⟨fun x hx => hmono x ((hf3 o ho).1 x hx), hmono o.2 (hf3 o ho).2⟩

/-- `lifetime_internals.inv.map_wf_new_lt_dead`. -/
theorem map_wf_new_lt_dead (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (k : LtAtom) (hk : k ∉ alive ∪ dead)
    (hwf : mapWf alive dead blocked outlives mbs) :
    mapWf alive (dead ∪ {k}) blocked outlives mbs := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3⟩ := hwf
  have hmono : ∀ x : LtAtom, x ∈ alive ∪ dead → x ∈ alive ∪ (dead ∪ {k}) := by
    intro x hx
    rcases LawfulSet.mem_union.mp hx with h | h
    · exact LawfulSet.mem_union.mpr (Or.inl h)
    · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr (Or.inl h)))
  have hdd : ∀ s : LtAtomSet, ¬(s ## dead) → ¬(s ## (dead ∪ {k})) :=
    fun s hs hd => hs (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left hd)
  refine ⟨?_, h2, LawfulSet.mem_union.mpr (Or.inl h3), ?_, hf2, ?_⟩
  · refine LawfulSet.disjoint_union_right.mpr ⟨h1, LawfulSet.disjoint_singleton_right.mpr ?_⟩
    exact fun hka => hk (LawfulSet.mem_union.mpr (Or.inl hka))
  · intro sn bs hsn
    have hf := hf1 sn bs hsn
    cases bs with
    | Borrow al de => exact ⟨fun x hx => hmono x (hf.1 x hx), hf.2.1, hf.2.2⟩
    | Unborrow bl al de =>
      exact ⟨hf.1, hdd de hf.2.1, hf.2.2.1, fun x hx => hmono x (hf.2.2.2 x hx)⟩
  · intro o ho
    exact ⟨fun x hx => hmono x ((hf3 o ho).1 x hx), hmono o.2 (hf3 o ho).2⟩

/-- `lifetime_internals.inv.map_wf_preserved_on_kill`. -/
theorem map_wf_preserved_on_kill (alive dead blocked : LtAtomSet)
    (outlives : OutlivesSet) (k : LtAtom) (mbs : GmapBorState) (hk : k ∉ blocked)
    (hwf : mapWf alive dead blocked outlives mbs) :
    mapWf (alive \ {k}) (dead ∪ {k}) blocked outlives mbs := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3⟩ := hwf
  have hmono : ∀ x : LtAtom, x ∈ alive ∪ dead → x ∈ (alive \ {k}) ∪ (dead ∪ {k}) := by
    intro x hx
    rcases Decidable.em (x = k) with hxk | hxk
    · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr
        (Or.inr (LawfulSet.mem_singleton.mpr hxk))))
    · rcases LawfulSet.mem_union.mp hx with h | h
      · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr
          ⟨h, fun hm => hxk (LawfulSet.mem_singleton.mp hm)⟩))
      · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr (Or.inl h)))
  have hdd : ∀ s : LtAtomSet, ¬(s ## dead) → ¬(s ## (dead ∪ {k})) :=
    fun s hs hd => hs (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left hd)
  refine ⟨?_, ?_, LawfulSet.mem_union.mpr (Or.inl h3), ?_, hf2, ?_⟩
  · intro x ⟨hxa, hxd⟩
    have hxa' := LawfulSet.mem_diff.mp hxa
    rcases LawfulSet.mem_union.mp hxd with h | h
    · exact h1 x ⟨hxa'.1, h⟩
    · exact hxa'.2 h
  · intro x hx
    refine LawfulSet.mem_diff.mpr ⟨h2 x hx, fun hm => ?_⟩
    exact hk ((LawfulSet.mem_singleton.mp hm) ▸ hx)
  · intro sn bs hsn
    have hf := hf1 sn bs hsn
    cases bs with
    | Borrow al de => exact ⟨fun x hx => hmono x (hf.1 x hx), hf.2.1, hf.2.2⟩
    | Unborrow bl al de =>
      exact ⟨hf.1, hdd de hf.2.1, hf.2.2.1, fun x hx => hmono x (hf.2.2.2 x hx)⟩
  · intro o ho
    exact ⟨fun x hx => hmono x ((hf3 o ho).1 x hx), hmono o.2 (hf3 o ho).2⟩

/-- `lifetime_internals.inv.swell_set_of_map_wf`. -/
theorem swell_set_of_map_wf (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (sn : SliceName) (al de : LtAtomSet)
    (hwf : mapWf alive dead blocked outlives mbs)
    (hmbssn : bsGet mbs sn = some (Borrow al de)) : swellSet al :=
  (hwf.2.2.2.1 sn (Borrow al de) hmbssn).2.1

/-- `lifetime_internals.inv.swell_set_of_map_wf_de`. -/
theorem swell_set_of_map_wf_de (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (sn : SliceName) (al de : LtAtomSet)
    (hwf : mapWf alive dead blocked outlives mbs)
    (hmbssn : bsGet mbs sn = some (Borrow al de)) : swellSet de :=
  (hwf.2.2.2.1 sn (Borrow al de) hmbssn).2.2

/-! ## Borrow sums -/

/-- `lifetime_internals.inv.borrow_sum`. -/
def borrowSum (f : BorState → Bool) (m : GmapBorState) (mprops : GmapOf (IProp GF)) :
    IProp GF :=
  [∗map] sn ↦ bs ∈ m,
    (match f bs, mpGet mprops sn with
      | true, some P => P
      | _, _ => (iprop(True) : IProp GF))

/-- `lifetime_internals.inv.invalidated`. -/
def invalidated (alive dead : LtAtomSet) (k : LtAtom) (bs : BorState) : Bool :=
  match bs with
  | Borrow al de => decide (al ⊆ alive ∧ ¬(de ## dead) ∧ k ∈ al)
  | Unborrow _ al de => decide (al ⊆ alive ∧ ¬(de ## dead) ∧ k ∈ al)

/-- `lifetime_internals.inv.revalidated`. -/
def revalidated (alive dead : LtAtomSet) (k : LtAtom) (bs : BorState) : Bool :=
  match bs with
  | Borrow al de => decide (al ⊆ (alive \ {k}) ∧ (de ## dead) ∧ k ∈ de)
  | Unborrow _ _ _ => false

/-- `lifetime_internals.inv.full_borrows_invalidated_via`. -/
def fullBorrowsInvalidatedVia (alive dead : LtAtomSet) (k : LtAtom) (m : GmapBorState)
    (mprops : GmapOf (IProp GF)) : IProp GF :=
  borrowSum (invalidated alive dead k) m mprops

/-- `lifetime_internals.inv.full_borrows_revalidated_via`. -/
def fullBorrowsRevalidatedVia (alive dead : LtAtomSet) (k : LtAtom) (m : GmapBorState)
    (mprops : GmapOf (IProp GF)) : IProp GF :=
  borrowSum (revalidated alive dead k) m mprops

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.borrow_sum_empty`. -/
theorem borrow_sum_empty (f : BorState → Bool) (m : GmapBorState)
    (mprops : GmapOf (IProp GF))
    (hf : ∀ i x, bsGet m i = some x → f x = false) :
    ⊢ borrowSum f m mprops := by
  simp only [borrowSum]
  refine bigSepM_intro (M := GmapOf) ?_
  intro sn bs hsn
  rw [hf sn bs hsn]
  exact true_intro

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.borrow_sum_equiv`. -/
theorem borrow_sum_equiv (f f' : BorState → Bool) (m : GmapBorState)
    (mprops : GmapOf (IProp GF))
    (hf : ∀ i x, bsGet m i = some x → f x = true → f' x = true) :
    borrowSum f' m mprops ⊢ borrowSum f m mprops := by
  simp only [borrowSum]
  refine bigSepM_mono ?_
  intro sn bs hsn
  cases hfb : f bs
  · exact true_intro
  · rw [hf sn bs hsn hfb]

/-! ## The chain of future view shifts

This is similar in spirit to RustBelt's `LftVs`
(<https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf>, Section 4.3).

The idea: when an `Unborrow` ends, instead of returning `P` you are allowed to return
some `Q` that view-shifts back to `P`.  All those view shifts therefore have to be
maintained somewhere in the invariant, which is done by quantifying over *every*
possible future ordering of lifetime expirations.

`Dead γ k` (here: `ModuloDeadPers γ k`) appears on the left of the view shift, which is
needed both because `[†κ]` appears in `llftl_bor_acc` and because `unnest` needs it. -/

/-- `lifetime_internals.inv.future_vs'`. -/
def futureVs' (γ : GName) : (fuel : Nat) → (alive dead : LtAtomSet) →
    (outlives : OutlivesSet) → (m : GmapBorState) → (mprops : GmapOf (IProp GF)) →
    IProp GF
  | 0, _, _, _, _, _ => iprop(True)
  | fuel + 1, alive, dead, outlives, m, mprops =>
    iprop(∀ k : LtAtom,
      ⌜k ∈ alive ∧ outlivesConsistent (dead ∪ {k}) outlives⌝ -∗
      ModuloDeadPers γ k -∗
      ((⌜¬ swell k⌝ -∗ futureVs' γ fuel (alive \ {k}) (dead ∪ {k}) outlives m mprops)
        ∧ (▷ fullBorrowsInvalidatedVia alive dead k m mprops -∗
            |={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
              (▷ fullBorrowsRevalidatedVia alive dead k m mprops)
                ∗ futureVs' γ fuel (alive \ {k}) (dead ∪ {k}) outlives m mprops)))

/-- `lifetime_internals.inv.future_vs`. -/
def futureVs (γ : GName) (alive dead : LtAtomSet) (outlives : OutlivesSet)
    (m : GmapBorState) (mprops : GmapOf (IProp GF)) : IProp GF :=
  futureVs' γ (Iris.Std.FiniteSet.size alive) alive dead outlives m mprops

omit [Iris.BoxG GF] in
/-- `lifetime_internals.inv.future_vs_def`. -/
theorem future_vs_def (alive dead : LtAtomSet) (outlives : OutlivesSet)
    (m : GmapBorState) (mprops : GmapOf (IProp GF)) :
    futureVs γ alive dead outlives m mprops ⊣⊢
      iprop(∀ k : LtAtom,
        ⌜k ∈ alive ∧ outlivesConsistent (dead ∪ {k}) outlives⌝ -∗
        ModuloDeadPers γ k -∗
        ((⌜¬ swell k⌝ -∗ futureVs γ (alive \ {k}) (dead ∪ {k}) outlives m mprops)
          ∧ (▷ fullBorrowsInvalidatedVia alive dead k m mprops -∗
              |={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=>
                (▷ fullBorrowsRevalidatedVia alive dead k m mprops)
                  ∗ futureVs γ (alive \ {k}) (dead ∪ {k}) outlives m mprops))) := by
  simp only [futureVs]
  cases hsz : Iris.Std.FiniteSet.size alive with
  | zero =>
    have halive : alive = ∅ := Iris.Std.FiniteSet.size_empty.mp hsz
    subst halive
    constructor
    · iintro H %k %hpure
      exact absurd hpure.1 LawfulSet.mem_empty
    · iintro H
      simp only [futureVs']
      itrivial
  | succ n =>
    have hsize : ∀ k : LtAtom, k ∈ alive →
        Iris.Std.FiniteSet.size (alive \ {k}) = n := by
      intro k hk
      have hsub : ({k} : LtAtomSet) ⊆ alive :=
        fun y hy => (LawfulSet.mem_singleton.mp hy) ▸ hk
      have h := Iris.Std.FiniteSet.size_union (X := ({k} : LtAtomSet)) (Y := alive \ {k})
        LawfulSet.disjoint_diff_right
      rw [Iris.Std.FiniteSet.size_singleton, LawfulSet.subset_union_diff hsub, hsz] at h
      omega
    simp only [futureVs']
    constructor
    · iintro H %k %hpure
      ihave H' := H $$ %k %hpure
      rw [hsize k hpure.1]
      iexact H'
    · iintro H %k %hpure
      ihave H' := H $$ %k %hpure
      rw [hsize k hpure.1]
      iexact H'

/-- `lifetime_internals.inv.set_ind_strong`.

Strong induction on finite sets: to prove `P X` it suffices to prove it assuming `P`
for every one-element-smaller subset `X ∖ {x}`, `x ∈ X`. -/
theorem set_ind_strong {S A : Type _} [Iris.Std.LawfulFiniteSet S A] (P : S → Prop)
    (hind : ∀ X : S, (∀ x, x ∈ X → P (X \ {x})) → P X) : ∀ X, P X := by
  have key : ∀ n (Y : S), Iris.Std.FiniteSet.size Y = n → P Y := by
    intro n
    induction n with
    | zero =>
      intro Y hY
      refine hind Y fun x hx => ?_
      exact absurd ((Iris.Std.FiniteSet.size_empty.mp hY) ▸ hx) LawfulSet.mem_empty
    | succ n ih =>
      intro Y hY
      refine hind Y fun x hx => ih _ ?_
      have hsub : ({x} : S) ⊆ Y := fun y hy => (LawfulSet.mem_singleton.mp hy) ▸ hx
      have h := Iris.Std.FiniteSet.size_union (X := ({x} : S)) (Y := Y \ {x})
        LawfulSet.disjoint_diff_right
      rw [Iris.Std.FiniteSet.size_singleton, LawfulSet.subset_union_diff hsub, hY] at h
      omega
  exact fun X => key _ X rfl

/-! ## Inserting into / deleting from a borrow sum -/

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.borrow_sum_insert`. -/
theorem borrow_sum_insert (f : BorState → Bool) (sn : SliceName) (bs : BorState)
    (P : IProp GF) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (hmbs : bsGet mbs sn = none) :
    ▷ borrowSum f (bsInsert mbs sn bs) (mpInsert mprops sn P) ⊢
      ▷ ((if f bs then P else iprop(True)) ∗ borrowSum f mbs mprops) := by
  simp only [borrowSum, bsGet, bsInsert, mpGet, mpInsert] at hmbs ⊢
  refine later_mono ?_
  rw [(bigSepM_insert (M := GmapOf) hmbs).to_eq]
  refine sep_mono ?_ (bigSepM_mono ?_)
  · rw [Iris.Std.get?_insert_eq (M := GmapOf) (k := sn) rfl]
    cases f bs <;> exact .rfl
  · intro sn' bs' hsn'
    have hne : sn ≠ sn' := by rintro rfl; rw [hmbs] at hsn'; cases hsn'
    rw [Iris.Std.get?_insert_ne (M := GmapOf) hne]

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.borrow_sum_delete`. -/
theorem borrow_sum_delete (f : BorState → Bool) (sn : SliceName) (bs : BorState)
    (P : IProp GF) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (hmbs : bsGet mbs sn = some bs) :
    ▷ (if f bs then (mpGet mprops sn ≡ some P) else iprop(True))
        ∗ ▷ borrowSum f (bsDelete mbs sn) (mpDelete mprops sn)
        ∗ ▷ (if f bs then P else iprop(True)) ⊢
      ▷ borrowSum f mbs mprops := by
  simp only [borrowSum, bsGet, bsDelete, mpGet, mpDelete] at hmbs ⊢
  haveI : NonExpansive (fun x : IProp GF => x) := ⟨fun {_ _ _} h => h⟩
  refine ((sep_mono_right later_sep.2).trans later_sep.2).trans (later_mono ?_)
  refine Entails.trans ?_ (bigSepM_delete (M := GmapOf) hmbs).2
  refine sep_assoc.2.trans (sep_right_comm.1.trans (sep_mono ?_ (bigSepM_mono ?_)))
  · cases hfb : f bs
    · exact true_intro
    · cases hm : Iris.Std.get? (M := GmapOf) mprops sn with
      | none => exact true_intro
      | some Q =>
        exact internalEq.rewrite' (fun x : IProp GF => x)
          (sep_elim_left.trans ((option_some_equivI Q P).1.trans internalEq.symm))
          sep_elim_right
  · intro sn' bs' hsn'
    have hne : sn ≠ sn' := by
      rintro rfl
      rw [Iris.Std.get?_delete_eq (M := GmapOf) (k := sn) rfl] at hsn'
      cases hsn'
    rw [Iris.Std.get?_delete_ne (M := GmapOf) hne]

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.borrow_sum_insert_2`. -/
theorem borrow_sum_insert_2 (f : BorState → Bool) (sn : SliceName) (bs : BorState)
    (P : IProp GF) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (hmbs : bsGet mbs sn = none) :
    ▷ ((if f bs then P else iprop(True)) ∗ borrowSum f mbs mprops) ⊢
      ▷ borrowSum f (bsInsert mbs sn bs) (mpInsert mprops sn P) := by
  simp only [borrowSum, bsGet, bsInsert, mpGet, mpInsert] at hmbs ⊢
  refine later_mono ?_
  rw [(bigSepM_insert (M := GmapOf) hmbs).to_eq]
  refine sep_mono ?_ (bigSepM_mono ?_)
  · rw [Iris.Std.get?_insert_eq (M := GmapOf) (k := sn) rfl]
    cases f bs <;> exact .rfl
  · intro sn' bs' hsn'
    have hne : sn ≠ sn' := by rintro rfl; rw [hmbs] at hsn'; cases hsn'
    rw [Iris.Std.get?_insert_ne (M := GmapOf) hne]

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.borrow_sum_delete_2`. -/
theorem borrow_sum_delete_2 (f : BorState → Bool) (sn : SliceName) (bs : BorState)
    (P : IProp GF) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (hmbs : bsGet mbs sn = some bs) :
    ▷ (if f bs then (mpGet mprops sn ≡ some P) else iprop(True))
        ∗ ▷ borrowSum f mbs mprops ⊢
      ▷ borrowSum f (bsDelete mbs sn) (mpDelete mprops sn)
        ∗ ▷ (if f bs then P else iprop(True)) := by
  simp only [borrowSum, bsGet, bsDelete, mpGet, mpDelete] at hmbs ⊢
  haveI : NonExpansive (fun x : IProp GF => x) := ⟨fun {_ _ _} h => h⟩
  refine later_sep.2.trans ((later_mono ?_).trans later_sep.1)
  rw [(bigSepM_delete (M := GmapOf) hmbs).to_eq]
  refine sep_assoc.2.trans (sep_comm.1.trans (sep_mono (bigSepM_mono ?_) ?_))
  · intro sn' bs' hsn'
    have hne : sn ≠ sn' := by
      rintro rfl
      rw [Iris.Std.get?_delete_eq (M := GmapOf) (k := sn) rfl] at hsn'
      cases hsn'
    rw [Iris.Std.get?_delete_ne (M := GmapOf) hne]
  · cases hfb : f bs
    · exact true_intro
    · cases hm : Iris.Std.get? (M := GmapOf) mprops sn with
      | none =>
        exact sep_elim_left.trans ((option_none_some_equivI P).1.trans false_elim)
      | some Q =>
        exact internalEq.rewrite' (fun x : IProp GF => x)
          (sep_elim_left.trans (option_some_equivI Q P).1) sep_elim_right

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.borrow_sum_delete_3`. -/
theorem borrow_sum_delete_3 (f : BorState → Bool) (sn : SliceName) (bs : BorState)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (hmbs : bsGet mbs sn = some bs) :
    ▷ borrowSum f mbs mprops ⊢ ▷ borrowSum f (bsDelete mbs sn) (mpDelete mprops sn) := by
  simp only [borrowSum, bsGet, bsDelete, mpGet, mpDelete] at hmbs ⊢
  refine later_mono ?_
  rw [(bigSepM_delete (M := GmapOf) hmbs).to_eq]
  refine sep_elim_right.trans (bigSepM_mono ?_)
  intro sn' bs' hsn'
  have hne : sn ≠ sn' := by
    rintro rfl
    rw [Iris.Std.get?_delete_eq (M := GmapOf) (k := sn) rfl] at hsn'
    cases hsn'
  rw [Iris.Std.get?_delete_ne (M := GmapOf) hne]

/-! ## `full_borrows_{in,re}validated_via` interface -/

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_invalidated_via_insert`. -/
theorem full_borrows_invalidated_via_insert (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (P : IProp GF) (hsn : bsGet mbs sn = none)
    (hinv : invalidated alive dead k bs = true) :
    ▷ fullBorrowsInvalidatedVia alive dead k (bsInsert mbs sn bs) (mpInsert mprops sn P) ⊢
      ▷ (P ∗ fullBorrowsInvalidatedVia alive dead k mbs mprops) := by
  have h := borrow_sum_insert (invalidated alive dead k) sn bs P mbs mprops hsn
  rw [hinv] at h
  exact h

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_invalidated_via_insert_false`. -/
theorem full_borrows_invalidated_via_insert_false (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (P : IProp GF) (hsn : bsGet mbs sn = none) :
    ▷ fullBorrowsInvalidatedVia alive dead k (bsInsert mbs sn bs) (mpInsert mprops sn P) ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops := by
  exact (borrow_sum_insert (invalidated alive dead k) sn bs P mbs mprops hsn).trans
    (later_mono sep_elim_right)

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_invalidated_via_delete`. -/
theorem full_borrows_invalidated_via_delete (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (P : IProp GF) (hsn : bsGet mbs sn = some bs) :
    ▷ (mpGet mprops sn ≡ some P)
        ∗ ▷ fullBorrowsInvalidatedVia alive dead k (bsDelete mbs sn) (mpDelete mprops sn)
        ∗ ▷ P ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops := by
  refine Entails.trans ?_
    (borrow_sum_delete (invalidated alive dead k) sn bs P mbs mprops hsn)
  refine sep_mono (later_mono ?_) (sep_mono_right (later_mono ?_))
  · cases hb : invalidated alive dead k bs
    · exact true_intro
    · exact .rfl
  · cases hb : invalidated alive dead k bs
    · exact true_intro
    · exact .rfl

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_invalidated_via_delete_false`. -/
theorem full_borrows_invalidated_via_delete_false (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (hsn : bsGet mbs sn = some bs) (hinv : invalidated alive dead k bs = false) :
    ▷ fullBorrowsInvalidatedVia alive dead k (bsDelete mbs sn) (mpDelete mprops sn) ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops := by
  refine Entails.trans ?_ (borrow_sum_delete (invalidated alive dead k) sn bs
    (iprop(True) : IProp GF) mbs mprops hsn)
  rw [hinv]
  refine emp_sep.2.trans (sep_mono (true_intro.trans later_true.2) ?_)
  exact sep_emp.2.trans (sep_mono_right (true_intro.trans later_true.2))

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_revalidated_via_insert`. -/
theorem full_borrows_revalidated_via_insert (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (P : IProp GF) (hsn : bsGet mbs sn = none) :
    ▷ fullBorrowsRevalidatedVia alive dead k mbs mprops ∗ ▷ P ⊢
      ▷ fullBorrowsRevalidatedVia alive dead k (bsInsert mbs sn bs)
          (mpInsert mprops sn P) := by
  refine Entails.trans ?_
    (borrow_sum_insert_2 (revalidated alive dead k) sn bs P mbs mprops hsn)
  refine sep_comm.1.trans (later_sep.2.trans (later_mono (sep_mono_left ?_)))
  cases hb : revalidated alive dead k bs
  · exact true_intro
  · exact .rfl

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_revalidated_via_insert_false`. -/
theorem full_borrows_revalidated_via_insert_false (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (P : IProp GF) (hsn : bsGet mbs sn = none)
    (hfalse : revalidated alive dead k bs = false) :
    ▷ fullBorrowsRevalidatedVia alive dead k mbs mprops ⊢
      ▷ fullBorrowsRevalidatedVia alive dead k (bsInsert mbs sn bs)
          (mpInsert mprops sn P) := by
  refine Entails.trans ?_
    (borrow_sum_insert_2 (revalidated alive dead k) sn bs P mbs mprops hsn)
  rw [hfalse]
  exact later_mono true_sep.2

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_revalidated_via_delete`. -/
theorem full_borrows_revalidated_via_delete (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (P : IProp GF) (hsn : bsGet mbs sn = some bs)
    (hinv : revalidated alive dead k bs = true) :
    ▷ (mpGet mprops sn ≡ some P) ∗ ▷ fullBorrowsRevalidatedVia alive dead k mbs mprops ⊢
      ▷ fullBorrowsRevalidatedVia alive dead k (bsDelete mbs sn) (mpDelete mprops sn)
        ∗ ▷ P := by
  have h := borrow_sum_delete_2 (revalidated alive dead k) sn bs P mbs mprops hsn
  rw [hinv] at h
  exact h

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_revalidated_via_delete_false`. -/
theorem full_borrows_revalidated_via_delete_false (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bs : BorState)
    (hsn : bsGet mbs sn = some bs) :
    ▷ fullBorrowsRevalidatedVia alive dead k mbs mprops ⊢
      ▷ fullBorrowsRevalidatedVia alive dead k (bsDelete mbs sn) (mpDelete mprops sn) := by
  exact borrow_sum_delete_3 (revalidated alive dead k) sn bs mbs mprops hsn

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.full_borrows_delete_insert_same`. -/
theorem full_borrows_delete_insert_same (alive dead : LtAtomSet) (k : LtAtom)
    (sn : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (bs bs' : BorState) (P : IProp GF)
    (himpl : invalidated alive dead k bs = true → invalidated alive dead k bs' = true)
    (hmbssn : bsGet mbs sn = some bs) :
    ▷ fullBorrowsInvalidatedVia alive dead k
          (bsInsert (bsDelete mbs sn) sn bs') (mpInsert (mpDelete mprops sn) sn P)
        ∗ ▷ (mpGet mprops sn ≡ some P) ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops := by
  have hdelnone : bsGet (bsDelete mbs sn) sn = none :=
    Iris.Std.get?_delete_eq (M := GmapOf) rfl
  cases hb : invalidated alive dead k bs
  · refine sep_elim_left.trans ?_
    refine (full_borrows_invalidated_via_insert_false alive dead k sn (bsDelete mbs sn)
      (mpDelete mprops sn) bs' P hdelnone).trans ?_
    exact full_borrows_invalidated_via_delete_false alive dead k sn mbs mprops bs hmbssn hb
  · refine Entails.trans ?_
      (full_borrows_invalidated_via_delete alive dead k sn mbs mprops bs P hmbssn)
    refine sep_comm.1.trans (sep_mono_right ?_)
    refine (full_borrows_invalidated_via_insert alive dead k sn (bsDelete mbs sn)
      (mpDelete mprops sn) bs' P hdelnone (himpl hb)).trans ?_
    exact later_sep.1.trans sep_comm.1

/-! ## The inner invariant -/

/-- `lifetime_internals.inv.inner_inv`.

The main full-borrow invariant: an authoritative borrow-state map `mbs`, the
`ModuloDead` authority for `dead`, a box over `boxmap alive dead mbs` holding the
borrowed propositions `mprops`, the chain of future view shifts, well-formedness, the
per-slice `slice` witnesses, and the `outlives` authority. -/
def innerInv (alive dead blocked : LtAtomSet) : IProp GF :=
  iprop(∃ mbs : GmapBorState, ∃ mprops : GmapOf (IProp GF), ∃ Ptotal : IProp GF,
      ∃ outlives : OutlivesSet,
    AuthBorState γ mbs
      ∗ ModuloDead γ dead
      ∗ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal
      ∗ futureVs γ alive dead outlives mbs mprops
      ∗ ⌜Iris.Std.PartialMap.dom (M := GmapOf) mbs
            = Iris.Std.PartialMap.dom (M := GmapOf) mprops
          ∧ mapWf alive dead blocked outlives mbs
          ∧ outlivesConsistent dead outlives⌝
      ∗ ([∗map] sn ↦ Q ∈ mprops, slice Nbox sn Q)
      ∗ Outlives γo outlives)

set_option linter.unusedVariables false in
/-- `lifetime_internals.inv.inner_fake`. -/
theorem inner_fake (alive dead blocked al de : LtAtomSet) (Q : IProp GF)
    (hnotdisj : ¬(al ## dead)) :
    ModuloDead γ dead ⊢ |={(↑Nbox : CoPset)}=> ∃ sn : SliceName,
      ModuloDead γ dead ∗ OwnBorState γ sn (Borrow al de) ∗ slice Nbox sn Q := by
  -- Both former blockers are now resolved: `Guarding.Lib.slice_insert_empty` is proved,
  -- and `Ra.alloc_fake_bor_state_lts`'s `|==>` body is correctly parenthesised.
  refine (sep_emp.2.trans (sep_mono_right
    (Guarding.Lib.box_alloc (M := GmapOf) (GF := GF) Nbox))).trans ?_
  iintro ⟨Modulo, Hbox⟩
  imod (Guarding.Lib.slice_insert_empty (M := GmapOf) (↑Nbox : CoPset)
      (q := false) (f := (∅ : GmapOf Bool)) Q (P := iprop(emp)) (N := Nbox))
    $$ Hbox with ⟨%sn, %Hfresh, Hslice, Hbox2⟩
  imod (alloc_fake_bor_state_lts γ sn alive dead al de hnotdisj) $$ Modulo
    with ⟨Modulo, OwnBor⟩
  imodintro; iexists sn; iframe

/-! ## `boxmap` plumbing lemmas -/

/-- `lifetime_internals.inv.delete_boxmap_implies_delete_original_is_none`. -/
theorem delete_boxmap_implies_delete_original_is_none (alive dead : LtAtomSet)
    (mbs : GmapBorState) (sn1 sn2 : SliceName)
    (hdel : bmGet (bmDelete (boxmap alive dead mbs) sn1) sn2 = none) :
    bsGet (bsDelete mbs sn1) sn2 = none := by
  simp only [bmGet, bmDelete, bsGet, bsDelete, boxmap,
    Iris.Std.LawfulPartialMap.get?_delete,
    Iris.Std.LawfulPartialMap.get?_map] at hdel ⊢
  split at hdel <;> rename_i hq <;> simp_all

/-- `lifetime_internals.inv.lookup_insert_delete_boxmap_helper`. -/
theorem lookup_insert_delete_boxmap_helper (sn sn' sn2 : SliceName)
    (alive dead : LtAtomSet) (mbs : GmapBorState) (bs : BorState)
    (h : bmGet (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) sn2 = none) :
    bsGet (bsInsert (bsDelete mbs sn') sn bs) sn2 = none := by
  simp only [bmGet, bmInsert, bmDelete, bsGet, bsInsert, bsDelete, boxmap,
    Iris.Std.LawfulPartialMap.get?_delete, Iris.Std.LawfulPartialMap.get?_insert,
    Iris.Std.LawfulPartialMap.get?_map] at h ⊢
  split at h <;> rename_i hq <;> simp_all

/-- `lifetime_internals.inv.lookup_insert_delete_boxmap_helper2`. -/
theorem lookup_insert_delete_boxmap_helper2 (sn sn' sn2 : SliceName)
    (alive dead : LtAtomSet) (mbs : GmapBorState)
    (h : bmGet (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) sn2 = none) :
    bsGet (bsDelete mbs sn') sn2 = none := by
  simp only [bmGet, bmInsert, bmDelete, bsGet, bsDelete, boxmap,
    Iris.Std.LawfulPartialMap.get?_delete, Iris.Std.LawfulPartialMap.get?_insert,
    Iris.Std.LawfulPartialMap.get?_map] at h ⊢
  split at h <;> rename_i hq <;> simp_all

/-- `lifetime_internals.inv.lookup_insert_boxmap_helper3`. -/
theorem lookup_insert_boxmap_helper3 (sn : SliceName) (b : Bool)
    (alive dead : LtAtomSet) (mbs : GmapBorState) (sn2 : SliceName)
    (h : bmGet (bmInsert (boxmap alive dead mbs) sn b) sn2 = none) :
    bsGet mbs sn2 = none ∧ sn ≠ sn2 := by
  simp only [bmGet, bmInsert, bsGet, boxmap,
    Iris.Std.LawfulPartialMap.get?_insert,
    Iris.Std.LawfulPartialMap.get?_map] at h ⊢
  split at h <;> rename_i hq <;> simp_all

/-- `lifetime_internals.inv.delete_delete_boxmap_helper4`. -/
theorem delete_delete_boxmap_helper4 (sn sn1 sn2 : SliceName) (alive dead : LtAtomSet)
    (mbs : GmapBorState)
    (h : bmGet (bmDelete (bmDelete (boxmap alive dead mbs) sn1) sn2) sn = none) :
    bsGet (bsDelete (bsDelete mbs sn1) sn2) sn = none := by
  simp only [bmGet, bmDelete, bsGet, bsDelete, boxmap,
    Iris.Std.LawfulPartialMap.get?_delete,
    Iris.Std.LawfulPartialMap.get?_map] at h ⊢
  split at h <;> rename_i hq <;> simp_all

/-- `lifetime_internals.inv.boxmap_insert_Borrow`. -/
theorem boxmap_insert_Borrow (alive dead : LtAtomSet) (sn : SliceName)
    (al de : LtAtomSet) (mbs : GmapBorState) :
    boxmap alive dead (bsInsert mbs sn (Borrow al de))
      = bmInsert (boxmap alive dead mbs) sn (decide (al ⊆ alive ∧ ¬(de ## dead))) :=
  Iris.Std.LawfulPartialMap.map_insert (M := GmapOf)

/-- `lifetime_internals.inv.boxmap_insert_Unborrow`. -/
theorem boxmap_insert_Unborrow (alive dead : LtAtomSet) (sn : SliceName)
    (bl al de : LtAtomSet) (mbs : GmapBorState) :
    boxmap alive dead (bsInsert mbs sn (Unborrow bl al de))
      = bmInsert (boxmap alive dead mbs) sn false :=
  Iris.Std.LawfulPartialMap.map_insert (M := GmapOf)

/-- `lifetime_internals.inv.boxmap_delete`. -/
theorem boxmap_delete (alive dead : LtAtomSet) (sn : SliceName) (mbs : GmapBorState) :
    boxmap alive dead (bsDelete mbs sn) = bmDelete (boxmap alive dead mbs) sn :=
  Iris.Std.LawfulPartialMap.map_delete (M := GmapOf)

/-! ## Slice agreement -/

omit [LlftLogicGS GF] in
/-- `lifetime_internals.inv.agree_slice`. -/
theorem agree_slice (sn : SliceName) (P Q : IProp GF) :
    slice Nbox sn P -∗ slice Nbox sn Q -∗ ▷ (some Q ≡ some P) := by
  refine entails_wand (BI.wand_intro ?_)
  simp only [Guarding.Lib.slice]
  refine (sep_mono sep_elim_left sep_elim_left).trans ?_
  exact (Iris.box_own_agree sn P Q).trans
    (later_mono (internalEq.symm.trans (option_some_equivI Q P).2))

omit [LlftLogicGS GF] in
/-- `lifetime_internals.inv.agree_slice_with_map`. -/
theorem agree_slice_with_map (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (sn : SliceName) (bs : BorState) (P : IProp GF)
    (hdom : Iris.Std.PartialMap.dom (M := GmapOf) mbs
      = Iris.Std.PartialMap.dom (M := GmapOf) mprops)
    (hmbssn : bsGet mbs sn = some bs) :
    slice Nbox sn P ∗ ([∗map] sn0 ↦ Q0 ∈ mprops, slice Nbox sn0 Q0) ⊢
      ▷ (mpGet mprops sn ≡ some P) := by
  cases hm : mpGet mprops sn with
  | some Q =>
    rw [(bigSepM_delete (M := GmapOf) (Φ := fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
      hm).to_eq]
    refine (sep_mono_right sep_elim_left).trans ?_
    exact wand_elim (wand_entails (agree_slice sn P Q))
  | none =>
    exfalso
    have h1 : Iris.Std.PartialMap.dom (M := GmapOf) mbs sn := by
      simp only [Iris.Std.PartialMap.dom]
      rw [show Iris.Std.get? (M := GmapOf) mbs sn = some bs from hmbssn]
      rfl
    rw [hdom] at h1
    simp only [Iris.Std.PartialMap.dom] at h1
    rw [show Iris.Std.get? (M := GmapOf) mprops sn = none from hm] at h1
    exact Bool.noConfusion h1

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.inv.big_sepM_insert_1`. -/
theorem bigSepM_insert_1 {K V : Type _} {M : Type _ → Type _}
    [Iris.Std.LawfulFiniteMap M K] [DecidableEq K] (Φ : K → V → IProp GF) (m : M V)
    (i : K) (x : V) :
    Φ i x ∗ ([∗map] k ↦ y ∈ m, Φ k y) ⊢ [∗map] k ↦ y ∈ Iris.Std.insert m i x, Φ k y :=
  (sep_mono_right
      (bigSepM_subseteq (Φ := Φ) Iris.Std.LawfulPartialMap.delete_subset_self)).trans
    bigSepM_insert_delete.2

/-- `lifetime_internals.inv.inv_get_dead`. -/
theorem inv_get_dead (alive dead blocked : LtAtomSet) :
    innerInv γ γo alive dead blocked ⊢ ⌜defaultDead ∈ dead⌝ := by
  simp only [innerInv]
  refine exists_elim fun mbs => exists_elim fun mprops => exists_elim fun Ptotal =>
    exists_elim fun outlives => ?_
  refine (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans
    (sep_elim_right.trans sep_elim_left)))).trans ?_
  exact pure_mono fun h => h.2.1.2.2.1

/-- `lifetime_internals.inv.bool_decide_equiv`. -/
theorem bool_decide_equiv (P Q : Prop) [Decidable P] [Decidable Q] (hiff : P ↔ Q) :
    decide P = decide Q := by
  simp only [hiff]

/-! ## The outer invariant

Killing a lifetime has to proceed in multiple phases; this is why there is an "outer"
invariant on top of `innerInv`.  To kill a lifetime `κ = {k}` one has to

1. exchange the `Alive k` tokens for a `Dead k` token,
2. deduce that anything depending on `k` via `outlives` is dead as well,
3. invoke `kill_lt` on the full-borrows invariant.

Step 2 needs the rule `κ' ⊑ κ -∗ [†κ] ={↑NllftG}=∗ [†κ']`, so step 1 has to happen
first (to obtain `[†κ]`), and the `NllftG` mask has to be closed in order to run it.
Hence the two phases.

The `Delayed` token tracks which phase we are in: `Delayed (Some k)` means "we are in
the middle of killing `k`", i.e. the `Dead k` token exists but the full-borrows part of
the invariant has not been updated yet.  The larger mask `Nllft` exists so that the
other, `Delayed None` token has somewhere to live outside `NllftG`. -/

/-- `lifetime_internals.inv.outer_inv`. -/
def outerInv (alive dead blocked : LtAtomSet) : IProp GF :=
  iprop(∃ opt_k : Option (LtAtom × LtAtomSet), Delayed γd opt_k ∗
    (match opt_k with
      | none => innerInv γ γo alive dead blocked
      | some (k, alive') =>
          iprop(innerInv γ γo (alive ∪ {k}) (dead \ {k}) blocked
            ∗ ⌜k ∉ alive ∧ k ∈ dead ∧ alive' = alive⌝)))

/-- `lifetime_internals.inv.outer_fake`. -/
theorem outer_fake (alive dead blocked al de : LtAtomSet) (Q : IProp GF)
    (hal : ¬(al ## dead)) :
    Delayed γd none ∗ (▷ outerInv γ γo γd alive dead blocked)
      ={(↑Nbox : CoPset)}=∗ ∃ sn : SliceName,
        Delayed γd none ∗ (▷ outerInv γ γo γd alive dead blocked)
          ∗ OwnBorState γ sn (Borrow al de) ∗ slice Nbox sn Q := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  -- iris-lean has no `into_exist_later` instance, so `▷ innerInv` is opened and
  -- re-closed through two local entailments, as in `Reborrow.inner_reborrow`.
  have hopen : ▷ innerInv γ γo alive dead blocked ⊢
      ∃ m : GmapBorState, ∃ mp : GmapOf (IProp GF), ∃ Pt : IProp GF, ∃ ol : OutlivesSet,
        (▷ AuthBorState γ m) ∗ (▷ ModuloDead γ dead)
          ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
          ∗ (▷ futureVs γ alive dead ol m mp)
          ∗ (▷ ⌜Iris.Std.PartialMap.dom (M := GmapOf) m
                = Iris.Std.PartialMap.dom (M := GmapOf) mp
              ∧ mapWf alive dead blocked ol m ∧ outlivesConsistent dead ol⌝)
          ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
          ∗ (▷ Outlives γo ol) := by
    simp only [innerInv]
    exact later_exists.2.trans (exists_mono fun _ => later_exists.2.trans
      (exists_mono fun _ => later_exists.2.trans (exists_mono fun _ =>
        later_exists.2.trans (exists_mono fun _ =>
          later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
            (later_sep.1.trans (sep_mono_right (later_sep.1.trans (sep_mono_right
              (later_sep.1.trans (sep_mono_right later_sep.1)))))))))))))
  have hclose : ∀ (m : GmapBorState) (mp : GmapOf (IProp GF)) (Pt : IProp GF)
      (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf alive dead blocked ol m → outlivesConsistent dead ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ dead
        ∗ box (M := GmapOf) Nbox (boxmap alive dead m) Pt
        ∗ futureVs γ alive dead ol m mp
        ∗ ([∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ Outlives γo ol) ⊢ innerInv γ γo alive dead blocked) := by
    intro m mp Pt ol hd hw ho
    simp only [innerInv]
    iintro ⟨a, mo, b, v, sl, o⟩
    iexists m, mp, Pt, ol
    isplitl [a]
    · iexact a
    · isplitl [mo]
      · iexact mo
      · isplitl [b]
        · iexact b
        · isplitl [v]
          · iexact v
          · isplitl []
            · ipureintro
              exact ⟨hd, hw, ho⟩
            · isplitl [sl]
              · iexact sl
              · iexact o
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right later_exists.2).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right later_sep.1).trans ?_
  iintro ⟨Delay, D, Inv⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delay]
    with ⟨%heq, D3, Delay2⟩
  subst heq
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  imod (inner_fake γ alive dead blocked al de Q hal) $$ Mod
    with ⟨%sn, Mod2, OwnBor, Slice⟩
  imodintro
  iexists sn
  isplitl [Delay2]
  · iexact Delay2
  · isplitl [D3 auth Mod2 bx vs slices outl]
    · inext
      iexists (none : Option (LtAtom × LtAtomSet))
      isplitl [D3]
      · iexact D3
      · iapply (hclose mbs mprops Ptotal outlives hdom hwf hoc)
        iframe
    · iframe

end FullBorrows

end VerusBelt.Lifetime.Internals
