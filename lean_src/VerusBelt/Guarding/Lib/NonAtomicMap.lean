/-
Port of `src/guarding/lib/non_atomic_map.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws

@[expose] public section

/-!
# `guarding.lib.non_atomic_map` — a non-atomic (read/write-state) map

A `non_atomic_map γ σ` is an authoritative map `σ : gmap L (V × ReadWriteState)` where
every location carries, besides its value, a *read/write state*: either `Reading n` (there
are `n` readers in flight) or `Writing` (there is a writer in flight). The client-side
resources are

* `points_to γ l v` (Rocq notation `l ↦[γ] v`) — the location is readable at value `v`;
* `points_to_w_intermediate γ l v` — a write is in flight;
* `points_to_r_intermediate γ l v G` — a read is in flight, *guarded* by `G`.

The interesting part is the read protocol: `na_read_begin` consumes a guard
`G &&{⊤}&&> l ↦[γ] v` together with `G` and stores `G` itself inside the authoritative
state (via the second ghost map `γi`, which maps `(l, i)` to `▷ G`); `na_read_end` gives
`G` back. That is what makes reads non-atomic while still being re-entrant.

## Port notes — `gmap_view` → `HeapView`

iris-lean has no `gmap_view`; the corresponding construction is
`Iris.HeapView = View (HeapR K V H)` (`Iris/Algebra/HeapView.lean`), with
`HeapView.Auth`/`HeapView.Frag` for `gmap_view_auth`/`gmap_view_frag` and
`HeapView.HeapViewURF` for `gmap_viewRF`. The precedent followed here is
`Iris/Instances/Lib/WSat.lean`, whose `InvMapF := HeapViewURF (H := InvMap) (AgreeRF
(LaterOF IdOF))` is exactly the second of the two functors this file needs.

| Rocq | this file |
| --- | --- |
| `gmap L X` | `GmapOf L X = Std.ExtTreeMap L X compare` |
| `gmap_viewR L (agreeR (leibnizO (V * ReadWriteState')))` | `(Na1F L V).ap (IProp GF)` |
| `gmap_viewRF (L * nat) (agreeRF (laterOF idOF))` | `Na2F L` |
| `gmap_view_auth (DfracOwn 1) m` | `HeapView.Auth (DFrac.own 1) m` |
| `gmap_view_frag k (DfracOwn 1) v` | `HeapView.Frag k (DFrac.own 1) v` |
| `to_agree <$> m` | `PartialMap.map toAgree m` |
| `Next G` | `Later.next G` |
| `σ !! l` | `Iris.Std.get? (M := GmapOf L) σ l` |
| `<[l := x]> σ` | `Iris.Std.insert (M := GmapOf L) σ l x` — **map first** |
| `delete l σ` | `Iris.Std.delete (M := GmapOf L) σ l` |
| `map_to_list m` | `Iris.Std.FiniteMap.toList m` |

Because `Iris.Std.get?`/`insert`/`delete` are indexed by `M : Type _ → Type _`, Lean cannot
solve the higher-order unification `?M X =?= Std.ExtTreeMap L X compare`; the `M` argument
is therefore passed explicitly everywhere, through the thin wrappers `naGet` / `naIns` /
`naDel` / `niGet` / `niIns` / `niDel` below (same pattern as
`VerusBelt/Lifetime/Internals/Ra.lean`).

Two further deviations, both forced:

* Rocq's `EqDecision L` + `Countable L` become `DecidableEq L`, `Ord L`, `Std.TransOrd L`,
  `Std.LawfulEqOrd L` (what `Std.ExtTreeMap` needs). `Countable (L * nat)` — used so that
  `gmap (L * nat) _` exists — becomes a `local instance : Ord (L × Nat) := lexOrd`; Std's
  product `TransOrd`/`LawfulEqOrd` instances then apply.
* Rocq's `leibnizO (V * ReadWriteState')` has the *same carrier* as `V * ReadWriteState'`,
  so Rocq can apply `to_agree` to a bare pair. `DiscreteO X` is a genuine structure in
  Lean, so `DiscreteO.mk` is inserted; it is folded into `eraseCountMap`.
* `gname = positive` with stdpp's `prod_encode`/`prod_decode_fst`/`prod_decode_snd`.
  `GName = Nat` here and iris-lean has no pairing function, so `gpair`/`gunpair` are
  defined below and `γh`/`γi` are their projections.
* `na_logicΣ` and `subG_na_logicΣ` have no counterpart: iris-lean replaces functor lists
  with `ElemG` instance synthesis (cf. `#rocq_ignore «na_invΣ»`).
* Rocq's `leaf_open "gu" with "g"` is sugar for `guards_open`; it is inlined.
* Rocq's section-local `Notation "l ↦[ γ ] v" := (points_to γ l v)` is **not** reproduced:
  it is a `Notation` inside a `Section`, not a declaration, and `↦` already carries heap
  notations in iris-lean. Write `pointsTo γ l v`.
* Rocq's `Local Lemma m_count_insert_ne_helper` is merged into `m_count_insert_ne` (Lean's
  `toList_insert_delete` does the "overwrite" case in one step).
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI Iris.Std OFE COFE
open VerusBelt.Guarding

/-! ## Read/write states -/

/-- `non_atomic_map.ReadWriteState`.

```coq
Inductive ReadWriteState := | Reading : nat → ReadWriteState | Writing : ReadWriteState.
```
-/
inductive ReadWriteState where
  | Reading : Nat → ReadWriteState
  | Writing : ReadWriteState
deriving DecidableEq, Inhabited

/-- `non_atomic_map.ReadWriteState'` — the read-count-erased version, which is what the
authoritative *value* map actually stores.

```coq
Inductive ReadWriteState' := | Reading' : ReadWriteState' | Writing' : ReadWriteState'.
```
-/
inductive ReadWriteState' where
  | Reading' : ReadWriteState'
  | Writing' : ReadWriteState'
deriving DecidableEq, Inhabited

/-- `non_atomic_map.erase_count`. -/
def eraseCount : ReadWriteState → ReadWriteState'
  | .Reading _ => .Reading'
  | .Writing => .Writing'

/-! ## `gmap` at an ordered key type -/

/-- Rocq's `gmap K X`. -/
abbrev GmapOf (K : Type) [Ord K] (X : Type _) := Std.ExtTreeMap K X compare

/-! ## A pairing function on `GName`

Rocq's `gname` is `positive`, so stdpp's `prod_encode` / `prod_decode_fst` /
`prod_decode_snd` package two ghost names into one. iris-lean's `GName` is `Nat` and has
no such function, so one is defined here.

`gpair a b` writes `a` in unary as a block of low `1`-bits followed by `b` shifted up. -/
def gpair : Nat → Nat → Nat
  | 0, b => b * 2
  | a + 1, b => gpair a b * 2 + 1

/-- The inverse of `gpair`; see `gunpair_gpair`. -/
def gunpair (n : Nat) : Nat × Nat :=
  if n = 0 then (0, 0)
  else if n % 2 = 0 then (0, n / 2)
  else ((gunpair (n / 2)).1 + 1, (gunpair (n / 2)).2)
decreasing_by omega

theorem gunpair_gpair (a : Nat) : ∀ b, gunpair (gpair a b) = (a, b) := by
  induction a with
  | zero =>
    intro b
    show gunpair (b * 2) = (0, b)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [gunpair]
      simp
    · rw [gunpair]
      split
      · omega
      · split
        · exact Prod.ext rfl (by omega)
        · omega
  | succ a ih =>
    intro b
    show gunpair (gpair a b * 2 + 1) = (a + 1, b)
    rw [gunpair]
    split
    · omega
    · split
      · omega
      · have h : (gpair a b * 2 + 1) / 2 = gpair a b := by omega
        rw [h, ih b]

/-- `non_atomic_map.γh`: the first of the two ghost names packed into `γ`. -/
def γh (γ : GName) : GName := (gunpair γ).1

/-- `non_atomic_map.γi`: the second of the two ghost names packed into `γ`. -/
def γi (γ : GName) : GName := (gunpair γ).2

theorem γh_gpair (a b : Nat) : γh (gpair a b) = a := by
  simp only [γh, gunpair_gpair]

theorem γi_gpair (a b : Nat) : γi (gpair a b) = b := by
  simp only [γi, gunpair_gpair]

/-- Every member of a list of naturals is below its `max`-fold; used in place of stdpp's
`infinite_is_fresh` for `m_get_fresh_index`. -/
theorem le_foldr_max : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr max 0
  | [], _, h => absurd h (by simp)
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (le_foldr_max l x h) (Nat.le_max_right ..)

/-- `non_atomic_map.length_filter_ex` (a `Local Lemma`). -/
theorem length_filter_ex {A : Type _} (P : A → Bool) :
    ∀ l : List A, (l.filter P).length ≠ 0 → ∃ a, P a = true ∧ a ∈ l
  | [], h => absurd rfl h
  | a :: l, h => by
    cases hp : P a with
    | true => exact ⟨a, hp, List.mem_cons_self ..⟩
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false] at h
      obtain ⟨a2, h1, h2⟩ := length_filter_ex P l h
      exact ⟨a2, h1, List.mem_cons_of_mem _ h2⟩

/-- `non_atomic_map.length_filter_ex_rev` (a `Local Lemma`). -/
theorem length_filter_ex_rev {A : Type _} (P : A → Bool) (l : List A) (a : A)
    (hp : P a = true) (hm : a ∈ l) : (l.filter P).length ≠ 0 := by
  intro h
  have hmem : a ∈ l.filter P := List.mem_filter.mpr ⟨hm, hp⟩
  rw [List.length_eq_zero_iff] at h
  rw [h] at hmem
  exact List.not_mem_nil hmem

section NonAtomicMap

local stepindex Nat

variable {L : Type} [DecidableEq L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L]
variable {V : Type}

/-- Rocq gets `Countable (L * nat)` from `prod_countable`; here the product order has to
be installed by hand (`Ord (α × β)` is not a global instance in Lean). -/
local instance instOrdProdLNat : Ord (L × Nat) := lexOrd

/-! ### The two `gmap_view` cameras -/

/-- The functor behind `non_atomic_map.na1_inG`:
`gmap_viewR L (agreeR (leibnizO (V * ReadWriteState')))`. -/
abbrev Na1F (L : Type) [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L] (V : Type) :
    COFE.OFunctorPre :=
  HeapView.HeapViewURF (H := GmapOf L) (constOF (Agree (DiscreteO (V × ReadWriteState'))))

/-- The functor behind `non_atomic_map.na2_inG`:
`gmap_viewRF (L * nat) (agreeRF (laterOF idOF))`. -/
abbrev Na2F (L : Type) [DecidableEq L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L] :
    COFE.OFunctorPre :=
  HeapView.HeapViewURF (H := GmapOf (L × Nat)) (AgreeRF (LaterOF IdOF))

/-- `non_atomic_map.na_logicG`.

```coq
Class na_logicG L V `{!EqDecision L, !Countable L} Σ := {
  #[local] na1_inG :: inG Σ (gmap_viewR L (agreeR (leibnizO (V * ReadWriteState')))) ;
  #[local] na2_inG :: inG Σ (gmap_viewR (L * nat) (agreeR (laterO (iPropO Σ))))
}.
```
-/
class NaLogicG (L : Type) [DecidableEq L] [Ord L] [Std.TransOrd L] [Std.LawfulEqOrd L]
    (V : Type) (GF : BundledGFunctors) where
  na1_inG : ElemG GF (Na1F L V)
  na2_inG : ElemG GF (Na2F L)

attribute [reducible, instance] NaLogicG.na1_inG
attribute [reducible, instance] NaLogicG.na2_inG

variable {GF : BundledGFunctors} [NA : NaLogicG L V GF]

local bi (IProp GF)

/-! ### Map wrappers

`Iris.Std.get?`/`insert`/`delete`/`toList` are indexed by `M : Type _ → Type _`, which Lean
cannot infer here; these wrappers pin it. -/

/-- `σ !! l` on the value map. -/
abbrev naGet (σ : GmapOf L (V × ReadWriteState)) (l : L) : Option (V × ReadWriteState) :=
  Iris.Std.get? (M := GmapOf L) σ l

/-- `<[l := x]> σ` on the value map (note: Lean's argument order is map-first). -/
abbrev naIns (σ : GmapOf L (V × ReadWriteState)) (l : L) (x : V × ReadWriteState) :
    GmapOf L (V × ReadWriteState) :=
  Iris.Std.insert (M := GmapOf L) σ l x

/-- `delete l σ` on the value map. -/
abbrev naDel (σ : GmapOf L (V × ReadWriteState)) (l : L) : GmapOf L (V × ReadWriteState) :=
  Iris.Std.delete (M := GmapOf L) σ l

/-- `m !! (l, i)` on the guard map. -/
abbrev niGet (m : GmapOf (L × Nat) (IProp GF)) (k : L × Nat) : Option (IProp GF) :=
  Iris.Std.get? (M := GmapOf (L × Nat)) m k

/-- `<[(l, i) := G]> m` on the guard map. -/
abbrev niIns (m : GmapOf (L × Nat) (IProp GF)) (k : L × Nat) (G : IProp GF) :
    GmapOf (L × Nat) (IProp GF) :=
  Iris.Std.insert (M := GmapOf (L × Nat)) m k G

/-- `delete (l, i) m` on the guard map. -/
abbrev niDel (m : GmapOf (L × Nat) (IProp GF)) (k : L × Nat) :
    GmapOf (L × Nat) (IProp GF) :=
  Iris.Std.delete (M := GmapOf (L × Nat)) m k

omit [DecidableEq L] in
/-- `lookup_insert` on the value map. -/
theorem naGet_naIns_eq (σ : GmapOf L (V × ReadWriteState)) (l : L)
    (x : V × ReadWriteState) : naGet (naIns σ l x) l = some x :=
  Iris.Std.LawfulPartialMap.get?_insert_eq (M := GmapOf L) rfl

omit [DecidableEq L] in
/-- `lookup_insert_ne` on the value map. -/
theorem naGet_naIns_ne (σ : GmapOf L (V × ReadWriteState)) {l l' : L} (h : l ≠ l')
    (x : V × ReadWriteState) : naGet (naIns σ l x) l' = naGet σ l' :=
  Iris.Std.LawfulPartialMap.get?_insert_ne (M := GmapOf L) h

omit [DecidableEq L] in
/-- `lookup_delete` on the value map. -/
theorem naGet_naDel_eq (σ : GmapOf L (V × ReadWriteState)) (l : L) :
    naGet (naDel σ l) l = none :=
  Iris.Std.LawfulPartialMap.get?_delete_eq (M := GmapOf L) rfl

omit [DecidableEq L] in
/-- `lookup_delete_ne` on the value map. -/
theorem naGet_naDel_ne (σ : GmapOf L (V × ReadWriteState)) {l l' : L} (h : l ≠ l') :
    naGet (naDel σ l) l' = naGet σ l' :=
  Iris.Std.LawfulPartialMap.get?_delete_ne (M := GmapOf L) h

/-! ### The counting invariant (Rocq's `NonAtomicInternals` section)

These are `Local Definition`s in Rocq, but `non_atomic_map` mentions `erase_count_map` and
`counts_agree`, so they have to exist here too. -/

/-- `non_atomic_map.erase_count_map`, with `DiscreteO.mk` folded in (see the port notes).

```coq
Local Definition erase_count_map σ : gmap L (V * ReadWriteState') :=
  (λ x, (x.1, erase_count x.2)) <$> σ.
```
-/
def eraseCountMap (σ : GmapOf L (V × ReadWriteState)) :
    GmapOf L (DiscreteO (V × ReadWriteState')) :=
  Iris.Std.PartialMap.map (M := GmapOf L) (fun x => DiscreteO.mk (x.1, eraseCount x.2)) σ

/-- `non_atomic_map.heap_count`: the number of readers `σ` records at `l`.

```coq
Local Definition heap_count σ l : nat :=
  match σ !! l with None => 0 | Some (v, Writing) => 0 | Some (v, Reading n) => n end.
```
-/
def heapCount (σ : GmapOf L (V × ReadWriteState)) (l : L) : Nat :=
  match naGet σ l with
  | none => 0
  | some (_, .Writing) => 0
  | some (_, .Reading n) => n

/-- `non_atomic_map.m_count`: the number of guards `m` stores for `l`.

```coq
Local Definition m_count m l : nat := length (filter (λ p, p.1.1 = l) (map_to_list m)).
```
-/
def mCount (m : GmapOf (L × Nat) (IProp GF)) (l : L) : Nat :=
  (List.filter (fun p => decide (p.1.1 = l))
    (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) m)).length

/-- `non_atomic_map.counts_agree`.

```coq
Local Definition counts_agree σ m : Prop := ∀ l, heap_count σ l = m_count m l.
```
-/
def countsAgree (σ : GmapOf L (V × ReadWriteState)) (m : GmapOf (L × Nat) (IProp GF)) :
    Prop := ∀ l, heapCount σ l = mCount m l

/-! #### Counting lemmas that leave the guard map alone

These four only touch `heap_count`, so they follow from `lookup_insert`/`lookup_delete`. -/

omit NA in
/-- `non_atomic_map.counts_agree_insert_writing` (a `Local Lemma`). -/
theorem counts_agree_insert_writing (σ : GmapOf L (V × ReadWriteState))
    (m : GmapOf (L × Nat) (IProp GF)) (l : L) (v : V)
    (is_in : naGet σ l = some (v, .Reading 0)) (hc : countsAgree σ m) :
    countsAgree (naIns σ l (v, .Writing)) m := by
  intro l1
  have hcl := hc l1
  by_cases h : l = l1
  · subst h
    simp only [heapCount, naGet_naIns_eq]
    simpa only [heapCount, is_in] using hcl
  · simp only [heapCount, naGet_naIns_ne σ h]
    simpa only [heapCount] using hcl

omit NA in
/-- `non_atomic_map.counts_agree_insert_reading0` (a `Local Lemma`). -/
theorem counts_agree_insert_reading0 (σ : GmapOf L (V × ReadWriteState))
    (m : GmapOf (L × Nat) (IProp GF)) (l : L) (v v' : V)
    (is_in : naGet σ l = some (v, .Writing)) (hc : countsAgree σ m) :
    countsAgree (naIns σ l (v', .Reading 0)) m := by
  intro l1
  have hcl := hc l1
  by_cases h : l = l1
  · subst h
    simp only [heapCount, naGet_naIns_eq]
    simpa only [heapCount, is_in] using hcl
  · simp only [heapCount, naGet_naIns_ne σ h]
    simpa only [heapCount] using hcl

omit NA in
/-- `non_atomic_map.counts_agree_alloc` (a `Local Lemma`). -/
theorem counts_agree_alloc (σ : GmapOf L (V × ReadWriteState))
    (m : GmapOf (L × Nat) (IProp GF)) (l : L) (v : V)
    (is_none : naGet σ l = none) (hc : countsAgree σ m) :
    countsAgree (naIns σ l (v, .Reading 0)) m := by
  intro l1
  have hcl := hc l1
  by_cases h : l = l1
  · subst h
    simp only [heapCount, naGet_naIns_eq]
    simpa only [heapCount, is_none] using hcl
  · simp only [heapCount, naGet_naIns_ne σ h]
    simpa only [heapCount] using hcl

omit NA in
/-- `non_atomic_map.counts_agree_delete` (a `Local Lemma`). -/
theorem counts_agree_delete (σ : GmapOf L (V × ReadWriteState))
    (m : GmapOf (L × Nat) (IProp GF)) (l : L) (v : V)
    (is_in : naGet σ l = some (v, .Reading 0)) (hc : countsAgree σ m) :
    countsAgree (naDel σ l) m := by
  intro l1
  have hcl := hc l1
  by_cases h : l = l1
  · subst h
    simp only [heapCount, naGet_naDel_eq]
    simpa only [heapCount, is_in] using hcl
  · simp only [heapCount, naGet_naDel_ne σ h]
    simpa only [heapCount] using hcl

omit [DecidableEq L] in
/-- `non_atomic_map.erase_count_map_same_update_read_count` (a `Local Lemma`): changing only
the *read count* at an already-reading location does not change the erased map. -/
theorem erase_count_map_same_update_read_count (σ : GmapOf L (V × ReadWriteState))
    (l : L) (v : V) (n k : Nat) (is_in : naGet σ l = some (v, .Reading n)) :
    eraseCountMap (naIns σ l (v, .Reading k)) = eraseCountMap σ := by
  refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf L)).mp fun l1 => ?_
  unfold eraseCountMap
  rw [Iris.Std.LawfulPartialMap.get?_map (M := GmapOf L),
    Iris.Std.LawfulPartialMap.get?_map (M := GmapOf L)]
  by_cases h : l = l1
  · subst h
    rw [show Iris.Std.get? (M := GmapOf L) (naIns σ l (v, ReadWriteState.Reading k)) l
          = some (v, ReadWriteState.Reading k) from naGet_naIns_eq σ l _,
      show Iris.Std.get? (M := GmapOf L) σ l = some (v, ReadWriteState.Reading n) from is_in]
    rfl
  · exact congrArg _ (naGet_naIns_ne σ h _)

omit NA in
/-- `non_atomic_map.m_count_get1` (a `Local Lemma`). -/
theorem m_count_get1 (m : GmapOf (L × Nat) (IProp GF)) (l : L) (hne : mCount m l ≠ 0) :
    ∃ i G, niGet m (l, i) = some G := by
  unfold mCount at hne
  obtain ⟨a, hp, hmem⟩ := length_filter_ex _ _ hne
  have hl : a.1.1 = l := of_decide_eq_true hp
  refine ⟨a.1.2, a.2, ?_⟩
  unfold niGet
  rw [show ((l, a.1.2) : L × Nat) = a.1 by rw [← hl]]
  exact (Iris.Std.LawfulFiniteMap.toList_get (M := GmapOf (L × Nat))).mp hmem

omit NA in
/-- `non_atomic_map.m_count_ge_1_from` (a `Local Lemma`). -/
theorem m_count_ge_1_from (m : GmapOf (L × Nat) (IProp GF)) (l : L) (i : Nat) (G : IProp GF)
    (m_has : niGet m (l, i) = some G) : mCount m l ≥ 1 := by
  have hmem : ((l, i), G) ∈ Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) m :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := GmapOf (L × Nat))).mpr m_has
  have hlen := length_filter_ex_rev (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l)) _ _
    (decide_eq_true rfl) hmem
  unfold mCount
  omega

omit NA [DecidableEq L] in
/-- `non_atomic_map.m_get_fresh_index` (a `Local Lemma`).

Rocq picks the index with stdpp's `infinite_is_fresh`; here it is `max + 1` over the
indices actually present in `m`. -/
theorem m_get_fresh_index (m : GmapOf (L × Nat) (IProp GF)) (l : L) :
    ∃ i, niGet m (l, i) = none := by
  obtain ⟨ks, hks⟩ : ∃ ks, ks = (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) m).map
      (fun p => p.1.2) := ⟨_, rfl⟩
  refine ⟨ks.foldr max 0 + 1, ?_⟩
  cases hG : niGet m (l, ks.foldr max 0 + 1) with
  | none => rfl
  | some G =>
    exfalso
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := GmapOf (L × Nat))).mpr hG
    have hin : ks.foldr max 0 + 1 ∈ (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) m).map
        (fun p => p.1.2) :=
      List.mem_map.mpr ⟨((l, ks.foldr max 0 + 1), G), hmem, rfl⟩
    rw [← hks] at hin
    have := le_foldr_max ks _ hin
    omega

omit NA in
/-- `non_atomic_map.m_count_insert_plus1` (a `Local Lemma`). -/
theorem m_count_insert_plus1 (m : GmapOf (L × Nat) (IProp GF)) (l : L) (i : Nat)
    (G : IProp GF) (is_fresh : niGet m (l, i) = none) :
    mCount m l + 1 = mCount (niIns m (l, i) G) l := by
  have hperm : (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l))
        (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) (niIns m (l, i) G))).length
      = (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l))
        (((l, i), G) :: Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) m)).length :=
    ((Iris.Std.LawfulFiniteMap.toList_insert (M := GmapOf (L × Nat)) is_fresh).filter _).length_eq
  unfold mCount
  rw [hperm]
  simp

omit NA in
/-- `delete` is the identity on a key that is not present (stdpp's `delete_notin`). -/
theorem niDel_notin (m : GmapOf (L × Nat) (IProp GF)) (k : L × Nat)
    (h : niGet m k = none) : niDel m k = m := by
  unfold niDel
  refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf (L × Nat))).mp fun k' => ?_
  by_cases hk : k = k'
  · rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := GmapOf (L × Nat)) hk, ← hk]
    exact h.symm
  · rw [Iris.Std.LawfulPartialMap.get?_delete_ne (M := GmapOf (L × Nat)) hk]

omit NA in
/-- `non_atomic_map.m_count_delete_ne` (a `Local Lemma`). -/
theorem m_count_delete_ne (m : GmapOf (L × Nat) (IProp GF)) (l l1 : L) (i : Nat)
    (ne : l ≠ l1) : mCount m l1 = mCount (niDel m (l, i)) l1 := by
  cases hG : niGet m (l, i) with
  | none => rw [niDel_notin m (l, i) hG]
  | some G =>
    have hperm : (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l1))
          (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) m)).length
        = (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l1))
          (((l, i), G) :: Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat))
            (niDel m (l, i)))).length :=
      ((Iris.Std.LawfulFiniteMap.toList_delete (M := GmapOf (L × Nat)) hG).filter _).length_eq
    unfold mCount
    rw [hperm]
    simp [ne]

omit NA in
/-- `non_atomic_map.m_count_insert_ne` (a `Local Lemma`). -/
theorem m_count_insert_ne (m : GmapOf (L × Nat) (IProp GF)) (l l1 : L) (i : Nat)
    (G : IProp GF) (ne : l ≠ l1) : mCount m l1 = mCount (niIns m (l, i) G) l1 := by
  have hdel : niGet (niDel m (l, i)) (l, i) = none :=
    Iris.Std.LawfulPartialMap.get?_delete_eq (M := GmapOf (L × Nat)) rfl
  have hperm1 : (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l1))
        (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) (niIns m (l, i) G))).length
      = (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l1))
        (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat))
          (niIns (niDel m (l, i)) (l, i) G))).length :=
    ((Iris.Std.LawfulFiniteMap.toList_insert_delete (M := GmapOf (L × Nat))
      (k := (l, i)) (v := G)).filter _).length_eq
  have hperm2 : (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l1))
        (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat))
          (niIns (niDel m (l, i)) (l, i) G))).length
      = (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l1))
        (((l, i), G) :: Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat))
          (niDel m (l, i)))).length :=
    ((Iris.Std.LawfulFiniteMap.toList_insert (M := GmapOf (L × Nat)) hdel).filter _).length_eq
  have step : mCount (niIns m (l, i) G) l1 = mCount (niDel m (l, i)) l1 := by
    unfold mCount
    rw [hperm1, hperm2]
    simp [ne]
  rw [step, ← m_count_delete_ne m l l1 i ne]

omit NA in
/-- `non_atomic_map.m_count_delete_minus1` (a `Local Lemma`). -/
theorem m_count_delete_minus1 (m : GmapOf (L × Nat) (IProp GF)) (l : L) (i : Nat)
    (G : IProp GF) (is_in : niGet m (l, i) = some G) :
    mCount m l - 1 = mCount (niDel m (l, i)) l := by
  have hperm : (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l))
        (Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat)) m)).length
      = (List.filter (fun p : (L × Nat) × IProp GF => decide (p.1.1 = l))
        (((l, i), G) :: Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat))
          (niDel m (l, i)))).length :=
    ((Iris.Std.LawfulFiniteMap.toList_delete (M := GmapOf (L × Nat)) is_in).filter _).length_eq
  have h : mCount m l = mCount (niDel m (l, i)) l + 1 := by
    unfold mCount
    rw [hperm]
    simp
  omega

omit NA in
/-- `non_atomic_map.counts_agree_insert_read` (a `Local Lemma`). -/
theorem counts_agree_insert_read (σ : GmapOf L (V × ReadWriteState))
    (m : GmapOf (L × Nat) (IProp GF)) (l : L) (v : V) (n i : Nat) (G : IProp GF)
    (is_read : naGet σ l = some (v, .Reading n)) (is_fresh : niGet m (l, i) = none)
    (ca : countsAgree σ m) :
    countsAgree (naIns σ l (v, .Reading (n + 1))) (niIns m (l, i) G) := by
  intro l1
  have cal := ca l1
  by_cases h : l = l1
  · subst h
    simp only [heapCount, naGet_naIns_eq]
    simp only [heapCount, is_read] at cal
    rw [← m_count_insert_plus1 m l i G is_fresh, ← cal]
  · simp only [heapCount, naGet_naIns_ne σ h]
    rw [← m_count_insert_ne m l l1 i G h]
    simpa only [heapCount] using cal

omit NA in
/-- `non_atomic_map.counts_agree_delete_read` (a `Local Lemma`). -/
theorem counts_agree_delete_read (σ : GmapOf L (V × ReadWriteState))
    (m : GmapOf (L × Nat) (IProp GF)) (l : L) (v : V) (n i : Nat) (G : IProp GF)
    (is_read : naGet σ l = some (v, .Reading n)) (is_in_m : niGet m (l, i) = some G)
    (_n_ge_1 : n ≥ 1) (ca : countsAgree σ m) :
    countsAgree (naIns σ l (v, .Reading (n - 1))) (niDel m (l, i)) := by
  intro l1
  have cal := ca l1
  by_cases h : l = l1
  · subst h
    simp only [heapCount, naGet_naIns_eq]
    simp only [heapCount, is_read] at cal
    rw [← m_count_delete_minus1 m l i G is_in_m, ← cal]
  · simp only [heapCount, naGet_naIns_ne σ h]
    rw [← m_count_delete_ne m l l1 i h]
    simpa only [heapCount] using cal

omit NA in
/-- `non_atomic_map.counts_agree_ge1_is_reading` (a `Local Lemma`). -/
theorem counts_agree_ge1_is_reading (σ : GmapOf L (V × ReadWriteState))
    (m : GmapOf (L × Nat) (IProp GF)) (l : L) (i : Nat) (G : IProp GF)
    (m_has : niGet m (l, i) = some G) (ca : countsAgree σ m) :
    ∃ n v0, naGet σ l = some (v0, .Reading n) ∧ n ≥ 1 := by
  have hge := m_count_ge_1_from m l i G m_has
  have cal := ca l
  unfold heapCount at cal
  cases hp : naGet σ l with
  | none =>
    simp only [hp] at cal
    omega
  | some p =>
    obtain ⟨v0, st⟩ := p
    cases st with
    | Writing =>
      simp only [hp] at cal
      omega
    | Reading n =>
      exact ⟨n, v0, rfl, by simp only [hp] at cal; omega⟩

/-! ### The resources -/

/-- `non_atomic_map.points_to`, Rocq notation `l ↦[γ] v`.

```coq
Local Definition points_to_def γ l v : iProp Σ :=
  own (γh γ) (gmap_view_frag l (DfracOwn 1) (to_agree (v, Reading'))).
```

The Rocq source `seal`s this; sealing is a Rocq performance device with no Lean
counterpart, so `pointsTo` is an ordinary `def`. -/
def pointsTo (γ : GName) (l : L) (v : V) : IProp GF :=
  iOwn (E := NA.na1_inG) (γh γ)
    (HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
      (toAgree (DiscreteO.mk (v, ReadWriteState'.Reading'))))

/-- `non_atomic_map.points_to_w_intermediate`.

```coq
Local Definition points_to_w_intermediate_def γ l v : iProp Σ :=
  own (γh γ) (gmap_view_frag l (DfracOwn 1) (to_agree (v, Writing'))).
```
-/
def pointsToWIntermediate (γ : GName) (l : L) (v : V) : IProp GF :=
  iOwn (E := NA.na1_inG) (γh γ)
    (HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
      (toAgree (DiscreteO.mk (v, ReadWriteState'.Writing'))))

/-- `non_atomic_map.points_to_timeless`. -/
instance points_to_timeless (γ : GName) (l : L) (v : V) :
    BI.Timeless (pointsTo (GF := GF) γ l v) := by
  unfold pointsTo; infer_instance

variable {hlc : HasLC} [InvGS_gen hlc GF]

/-- `non_atomic_map.points_to_r_intermediate`.

```coq
Local Definition points_to_r_intermediate_def γ l v G : iProp Σ :=
  (∃ i, own (γi γ) (gmap_view_frag (l, i) (DfracOwn 1) (to_agree (Next G))))
    ∗ (G &&{⊤}&&> (l ↦[γ] v)).
```
-/
def pointsToRIntermediate (γ : GName) (l : L) (v : V) (G : IProp GF) : IProp GF :=
  iprop((∃ i : Nat, iOwn (E := NA.na2_inG) (γi γ)
      (HeapView.Frag (H := GmapOf (L × Nat)) (l, i) (DFrac.own 1) (toAgree (Later.next G))))
    ∗ (G &&{(⊤ : CoPset)}&&> pointsTo γ l v))

/-- `non_atomic_map.non_atomic_map`.

```coq
Local Definition non_atomic_map_def γ σ : iProp Σ := ∃ (m : gmap (L * nat) (iProp Σ)),
  own (γh γ) (gmap_view_auth (DfracOwn 1) (to_agree <$> (erase_count_map σ)))
    ∗ own (γi γ) (gmap_view_auth (DfracOwn 1) (to_agree <$> (Next <$> m)))
    ∗ ⌜ counts_agree σ m ⌝
    ∗ [∗ map] k ↦ G ∈ m , G ∗ ∃ v, (G &&{⊤}&&> (k.1) ↦[γ] v).
```
-/
def nonAtomicMap (γ : GName) (σ : GmapOf L (V × ReadWriteState)) : IProp GF :=
  iprop(∃ m : GmapOf (L × Nat) (IProp GF),
    iOwn (E := NA.na1_inG) (γh γ)
        (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
          (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)))
      ∗ iOwn (E := NA.na2_inG) (γi γ)
        (HeapView.Auth (H := GmapOf (L × Nat)) (DFrac.own 1)
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
            (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next m)))
      ∗ ⌜countsAgree σ m⌝
      ∗ [∗map] k ↦ G ∈ m, (G ∗ ∃ v : V, (G &&{(⊤ : CoPset)}&&> pointsTo γ k.1 v)))

/-! ### The public API -/

/-- `non_atomic_map.non_atomic_map_alloc_empty`.

```coq
Lemma non_atomic_map_alloc_empty : ⊢ |==> ∃ γ, non_atomic_map γ ∅.
```
-/
theorem non_atomic_map_alloc_empty :
    ⊢ |==> ∃ γ : GName, nonAtomicMap (GF := GF) (L := L) (V := V) γ ∅ := by
  have he1 : Iris.Std.PartialMap.map (M := GmapOf L) toAgree
      (eraseCountMap (L := L) (V := V) ∅) =
      (∅ : GmapOf L (Agree (DiscreteO (V × ReadWriteState')))) := by
    unfold eraseCountMap
    rw [Iris.Std.LawfulPartialMap.map_empty (M := GmapOf L),
      Iris.Std.LawfulPartialMap.map_empty (M := GmapOf L)]
  have he2 : Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
      (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next
        (∅ : GmapOf (L × Nat) (IProp GF))) = ∅ := by
    rw [Iris.Std.LawfulPartialMap.map_empty (M := GmapOf (L × Nat)),
      Iris.Std.LawfulPartialMap.map_empty (M := GmapOf (L × Nat))]
  have hca : countsAgree (L := L) (V := V) (GF := GF) ∅ ∅ := by
    intro l
    have ht : Iris.Std.FiniteMap.toList (M := GmapOf (L × Nat))
        (∅ : GmapOf (L × Nat) (IProp GF)) = [] :=
      Iris.Std.LawfulFiniteMap.toList_empty (M := GmapOf (L × Nat))
    simp only [heapCount, mCount, naGet, Iris.Std.LawfulPartialMap.get?_empty, ht,
      List.filter_nil, List.length_nil]
  unfold nonAtomicMap
  imod (Iris.iOwn_alloc (F := Na1F L V)
      (HeapView.Auth (H := GmapOf L) (DFrac.own 1) ∅) HeapView.auth_one_valid)
    with ⟨%γ1, H1⟩
  imod (Iris.iOwn_alloc (F := Na2F L)
      (HeapView.Auth (H := GmapOf (L × Nat)) (DFrac.own 1) ∅) HeapView.auth_one_valid)
    with ⟨%γ2, H2⟩
  imodintro
  iexists (gpair γ1 γ2)
  iexists (∅ : GmapOf (L × Nat) (IProp GF))
  rw [γh_gpair, γi_gpair, he1, he2]
  isplitl [H1]
  · iexact H1
  · isplitl [H2]
    · iexact H2
    · isplitl []
      · ipureintro
        exact hca
      · iapply (Iris.BI.BigSepM.bigSepM_empty (M := GmapOf (L × Nat))).mpr
        itrivial

omit [DecidableEq L] in
/-- The pure inversion behind `points_to_heap_agree'` / `points_to_heap_agree_w`: reading
a `to_agree`-fragment out of the authoritative value map determines `σ !! l` up to the
erased read count.

This replaces Rocq's `lookup_fmap_Some` + `to_agree_included_L` + `destruct` chain. -/
private theorem get_of_toAgree_inc (σ : GmapOf L (V × ReadWriteState)) (l : L)
    (x : V × ReadWriteState') (av' : Agree (DiscreteO (V × ReadWriteState')))
    (Hav' : Iris.Std.get? (M := GmapOf L)
      (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)) l = some av')
    (Hincl : toAgree (DiscreteO.mk x) ≼ av') :
    ∃ p, naGet σ l = some p ∧ p.1 = x.1 ∧ eraseCount p.2 = x.2 := by
  unfold eraseCountMap at Hav'
  unfold naGet
  rw [Iris.Std.LawfulPartialMap.get?_map (M := GmapOf L),
    Iris.Std.LawfulPartialMap.get?_map (M := GmapOf L)] at Hav'
  cases hp : Iris.Std.get? (M := GmapOf L) σ l with
  | none =>
    rw [hp] at Hav'
    simp at Hav'
  | some p =>
    rw [hp] at Hav'
    simp only [Option.map_some] at Hav'
    obtain rfl : av' = toAgree (DiscreteO.mk (p.1, eraseCount p.2)) :=
      (Option.some.inj Hav').symm
    have h2 : x = (p.1, eraseCount p.2) :=
      DiscreteO.eqv_inj (Iris.Agree.toAgree_included.mp Hincl)
    exact ⟨p, rfl, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩

/-- `non_atomic_map.points_to_heap_agree'` (a `Local Lemma`): the `γh`-half of
`points_to_heap_agree`, which `na_read_end` also needs. -/
theorem points_to_heap_agree' (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    iprop(pointsTo (GF := GF) γ l v ∗ iOwn (E := NA.na1_inG) (γh γ)
        (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
          (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)))) ⊢
      iprop(⌜∃ n, naGet σ l = some (v, .Reading n)⌝) := by
  unfold pointsTo
  refine BI.sep_comm.mp.trans ?_
  refine Iris.iOwn_cmraValid_op.trans
    (internalCmraValid_discrete.mp.trans (BI.pure_mono fun Hv => ?_))
  obtain ⟨av', _, _, Hav', _, Hincl⟩ := HeapView.auth_op_frag_valid_total_discrete_iff Hv
  obtain ⟨p, hp, h1, h2⟩ := get_of_toAgree_inc σ l _ av' Hav' Hincl
  match p, h1, h2 with
  | (_, .Reading n), rfl, _ => exact ⟨n, hp⟩

/-- `non_atomic_map.points_to_heap_agree`.

```coq
Lemma points_to_heap_agree γ l v σ :
  (l ↦[γ] v) ∗ non_atomic_map γ σ ⊢ ⌜ ∃ n, σ !! l = Some (v, Reading n) ⌝.
```
-/
theorem points_to_heap_agree (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    iprop(pointsTo (GF := GF) γ l v ∗ nonAtomicMap γ σ) ⊢
      iprop(⌜∃ n, naGet σ l = some (v, .Reading n)⌝) := by
  unfold nonAtomicMap
  iintro ⟨pt, ⟨%m, oh, oi, %ca, big⟩⟩
  iapply points_to_heap_agree' γ l v σ
  isplitl [pt]
  · iexact pt
  · iexact oh

/-- `non_atomic_map.points_to_heap_agree_w`.

```coq
Lemma points_to_heap_agree_w γ l v σ :
  points_to_w_intermediate γ l v ∗ non_atomic_map γ σ ⊢ ⌜ σ !! l = Some (v, Writing) ⌝.
```
-/
theorem points_to_heap_agree_w (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    iprop(pointsToWIntermediate (GF := GF) γ l v ∗ nonAtomicMap γ σ) ⊢
      iprop(⌜naGet σ l = some (v, .Writing)⌝) := by
  have key : iprop(pointsToWIntermediate (GF := GF) γ l v ∗ iOwn (E := NA.na1_inG) (γh γ)
        (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
          (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)))) ⊢
      iprop(⌜naGet σ l = some (v, .Writing)⌝) := by
    unfold pointsToWIntermediate
    refine BI.sep_comm.mp.trans ?_
    refine Iris.iOwn_cmraValid_op.trans
      (internalCmraValid_discrete.mp.trans (BI.pure_mono fun Hv => ?_))
    obtain ⟨av', _, _, Hav', _, Hincl⟩ := HeapView.auth_op_frag_valid_total_discrete_iff Hv
    obtain ⟨p, hp, h1, h2⟩ := get_of_toAgree_inc σ l _ av' Hav' Hincl
    match p, h1, h2 with
    | (_, .Writing), rfl, _ => exact hp
  unfold nonAtomicMap
  iintro ⟨pt, ⟨%m, oh, oi, %ca, big⟩⟩
  iapply key
  isplitl [pt]
  · iexact pt
  · iexact oh

/-- `non_atomic_map.points_to_heap_reading0`.

```coq
Lemma points_to_heap_reading0 γ l v σ :
  ⊢ (l ↦[γ] v) ∗ non_atomic_map γ σ ={⊤}=∗
    (l ↦[γ] v) ∗ non_atomic_map γ σ ∗ ⌜ σ !! l = Some (v, Reading 0) ⌝.
```
-/
theorem points_to_heap_reading0 (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    ⊢ iprop(pointsTo (GF := GF) γ l v ∗ nonAtomicMap γ σ ={(⊤ : CoPset)}=∗
      pointsTo γ l v ∗ nonAtomicMap γ σ ∗ ⌜naGet σ l = some (v, .Reading 0)⌝) := by
  have hfrag : ∀ v1 v2 : V,
      iprop(pointsTo (GF := GF) γ l v1 ∗ pointsTo γ l v2) ⊢ (iprop(False) : IProp GF) := by
    intro v1 v2
    unfold pointsTo
    refine Iris.iOwn_cmraValid_op.trans
      (internalCmraValid_discrete.mp.trans (BI.pure_false ?_).mp)
    intro hv
    exact ORA.not_valid_excl_op_left (HeapView.frag_op_valid_iff.mp hv).1
  iintro ⟨pt, na⟩
  ihave #is_read : (iprop(⌜∃ n, naGet σ l = some (v, .Reading n)⌝) : IProp GF) $$ [pt na]
  · iapply points_to_heap_agree γ l v σ
    isplitl [pt]
    · iexact pt
    · iexact na
  icases is_read with %is_read
  obtain ⟨n, is_read⟩ := is_read
  by_cases hn : n = 0
  · subst hn
    imodintro
    isplitl [pt]
    · iexact pt
    · isplitl [na]
      · iexact na
      · ipureintro
        exact is_read
  · unfold nonAtomicMap
    icases na with ⟨%m, oh, oi, %ca, big⟩
    have hca := ca l
    simp only [heapCount, is_read] at hca
    obtain ⟨i, G, mli⟩ := m_count_get1 m l (by omega)
    icases (Iris.BI.BigSepM.bigSepM_delete (M := GmapOf (L × Nat))
      (Φ := fun k G => iprop(G ∗ ∃ v : V, (G &&{(⊤ : CoPset)}&&> pointsTo γ k.1 v)))
      mli).mp $$ [big] with ⟨⟨g, gu⟩, -⟩
    · iexact big
    icases gu with ⟨%v0, gu⟩
    imod guards_open G (pointsTo γ l v0) (⊤ : CoPset) (⊤ : CoPset)
      Iris.Std.LawfulSet.subset_refl $$ gu g with ⟨pt2, -⟩
    iexfalso
    iapply hfrag v v0
    isplitl [pt]
    · iexact pt
    · iexact pt2

/-- `non_atomic_map.na_write_begin`.

```coq
Lemma na_write_begin γ l v σ :
  ⊢ (l ↦[γ] v) ∗ non_atomic_map γ σ ={⊤}=∗
      ⌜ σ !! l = Some (v, Reading 0) ⌝ ∗ points_to_w_intermediate γ l v
      ∗ non_atomic_map γ (<[ l := (v, Writing) ]> σ).
```
-/
theorem na_write_begin (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    ⊢ iprop(pointsTo (GF := GF) γ l v ∗ nonAtomicMap γ σ ={(⊤ : CoPset)}=∗
      ⌜naGet σ l = some (v, .Reading 0)⌝ ∗ pointsToWIntermediate γ l v
        ∗ nonAtomicMap γ (naIns σ l (v, .Writing))) := by
  have hmap : Iris.Std.PartialMap.map (M := GmapOf L) toAgree
      (eraseCountMap (naIns σ l (v, ReadWriteState.Writing))) =
      Iris.Std.insert (M := GmapOf L)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)) l
        (toAgree (DiscreteO.mk (v, ReadWriteState'.Writing'))) := by
    unfold eraseCountMap naIns
    rw [Iris.Std.LawfulPartialMap.map_insert (M := GmapOf L),
      Iris.Std.LawfulPartialMap.map_insert (M := GmapOf L)]
    rfl
  have hupd : (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ))
      • HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
        (toAgree (DiscreteO.mk (v, ReadWriteState'.Reading')))) ~~>
      (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree
          (eraseCountMap (naIns σ l (v, ReadWriteState.Writing))))
      • HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
        (toAgree (DiscreteO.mk (v, ReadWriteState'.Writing')))) := by
    rw [hmap]
    exact HeapView.update_replace Iris.Agree.toAgree_valid
  iintro ⟨pt0, na0⟩
  imod points_to_heap_reading0 γ l v σ $$ [pt0 na0] with ⟨pt, na, %is_read⟩
  · isplitl [pt0]
    · iexact pt0
    · iexact na0
  unfold nonAtomicMap pointsTo pointsToWIntermediate
  icases na with ⟨%m, oh, oi, %ca, big⟩
  imod ((Iris.iOwn_op (F := Na1F L V)).mpr.trans
      ((Iris.iOwn_update (F := Na1F L V) hupd).trans
        (Iris.bupd_mono (Iris.iOwn_op (F := Na1F L V)).mp))) $$ [oh pt]
    with ⟨oh2, pt2⟩
  · isplitl [oh]
    · iexact oh
    · iexact pt
  imodintro
  isplitl []
  · ipureintro
    exact is_read
  · isplitl [pt2]
    · iexact pt2
    · iexists m
      isplitl [oh2]
      · iexact oh2
      · isplitl [oi]
        · iexact oi
        · isplitl []
          · ipureintro
            exact counts_agree_insert_writing σ m l v is_read ca
          · iexact big

/-- `non_atomic_map.na_write_finish`.

```coq
Lemma na_write_finish γ l v v' σ :
  ⊢ points_to_w_intermediate γ l v ∗ non_atomic_map γ σ ={⊤}=∗
      ⌜ σ !! l = Some (v, Writing) ⌝ ∗ l ↦[γ] v'
      ∗ non_atomic_map γ (<[ l := (v', Reading 0) ]> σ).
```
-/
theorem na_write_finish (γ : GName) (l : L) (v v' : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    ⊢ iprop(pointsToWIntermediate (GF := GF) γ l v ∗ nonAtomicMap γ σ ={(⊤ : CoPset)}=∗
      ⌜naGet σ l = some (v, .Writing)⌝ ∗ pointsTo γ l v'
        ∗ nonAtomicMap γ (naIns σ l (v', .Reading 0))) := by
  have hmap : Iris.Std.PartialMap.map (M := GmapOf L) toAgree
      (eraseCountMap (naIns σ l (v', ReadWriteState.Reading 0))) =
      Iris.Std.insert (M := GmapOf L)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)) l
        (toAgree (DiscreteO.mk (v', ReadWriteState'.Reading'))) := by
    unfold eraseCountMap naIns
    rw [Iris.Std.LawfulPartialMap.map_insert (M := GmapOf L),
      Iris.Std.LawfulPartialMap.map_insert (M := GmapOf L)]
    rfl
  have hupd : (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ))
      • HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
        (toAgree (DiscreteO.mk (v, ReadWriteState'.Writing')))) ~~>
      (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree
          (eraseCountMap (naIns σ l (v', ReadWriteState.Reading 0))))
      • HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
        (toAgree (DiscreteO.mk (v', ReadWriteState'.Reading')))) := by
    rw [hmap]
    exact HeapView.update_replace Iris.Agree.toAgree_valid
  iintro ⟨pt, na⟩
  ihave #is_write : (iprop(⌜naGet σ l = some (v, .Writing)⌝) : IProp GF) $$ [pt na]
  · iapply points_to_heap_agree_w γ l v σ
    isplitl [pt]
    · iexact pt
    · iexact na
  icases is_write with %is_write
  unfold nonAtomicMap pointsTo pointsToWIntermediate
  icases na with ⟨%m, oh, oi, %ca, big⟩
  imod ((Iris.iOwn_op (F := Na1F L V)).mpr.trans
      ((Iris.iOwn_update (F := Na1F L V) hupd).trans
        (Iris.bupd_mono (Iris.iOwn_op (F := Na1F L V)).mp))) $$ [oh pt]
    with ⟨oh2, pt2⟩
  · isplitl [oh]
    · iexact oh
    · iexact pt
  imodintro
  isplitl []
  · ipureintro
    exact is_write
  · isplitl [pt2]
    · iexact pt2
    · iexists m
      isplitl [oh2]
      · iexact oh2
      · isplitl [oi]
        · iexact oi
        · isplitl []
          · ipureintro
            exact counts_agree_insert_reading0 σ m l v v' is_write ca
          · iexact big

/-- `non_atomic_map.na_read_begin`.

```coq
Lemma na_read_begin γ l v σ G :
  ⊢ (G &&{⊤}&&> (l ↦[γ] v)) ∗ G ∗ non_atomic_map γ σ ={⊤}=∗
      ∃ n , ⌜ σ !! l = Some (v, Reading n) ⌝ ∗ points_to_r_intermediate γ l v G
      ∗ non_atomic_map γ (<[ l := (v, Reading (n + 1)) ]> σ).
```
-/
theorem na_read_begin (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) (G : IProp GF) :
    ⊢ iprop((G &&{(⊤ : CoPset)}&&> pointsTo γ l v) ∗ G ∗ nonAtomicMap γ σ
        ={(⊤ : CoPset)}=∗
      ∃ n : Nat, ⌜naGet σ l = some (v, .Reading n)⌝ ∗ pointsToRIntermediate γ l v G
        ∗ nonAtomicMap γ (naIns σ l (v, .Reading (n + 1)))) := by
  iintro ⟨gu0, g, na⟩
  icases gu0 with #gd
  imod guards_open G (pointsTo γ l v) (⊤ : CoPset) (⊤ : CoPset)
    Iris.Std.LawfulSet.subset_refl $$ gd g with ⟨pt, back⟩
  ihave #is_read : (iprop(⌜∃ n, naGet σ l = some (v, .Reading n)⌝) : IProp GF) $$ [pt na]
  · iapply points_to_heap_agree γ l v σ
    isplitl [pt]
    · iexact pt
    · iexact na
  icases is_read with %is_read
  obtain ⟨n, is_read⟩ := is_read
  imod back $$ pt with g2
  unfold nonAtomicMap
  icases na with ⟨%m, oh, oi, %ca, big⟩
  obtain ⟨i, is_fresh⟩ := m_get_fresh_index m l
  have hmapi : Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
      (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next (niIns m (l, i) G)) =
      Iris.Std.insert (M := GmapOf (L × Nat))
        (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next m)) (l, i)
        (toAgree (Later.next G)) := by
    unfold niIns
    rw [Iris.Std.LawfulPartialMap.map_insert (M := GmapOf (L × Nat)),
      Iris.Std.LawfulPartialMap.map_insert (M := GmapOf (L × Nat))]
  have hfreshi : Iris.Std.get? (M := GmapOf (L × Nat))
      (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
        (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next m)) (l, i) = none := by
    rw [Iris.Std.LawfulPartialMap.get?_map (M := GmapOf (L × Nat)),
      Iris.Std.LawfulPartialMap.get?_map (M := GmapOf (L × Nat)),
      show Iris.Std.get? (M := GmapOf (L × Nat)) m (l, i) = none from is_fresh]
    rfl
  have hupdi : HeapView.Auth (H := GmapOf (L × Nat)) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next m)) ~~>
      HeapView.Auth (H := GmapOf (L × Nat)) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next (niIns m (l, i) G)))
      • HeapView.Frag (H := GmapOf (L × Nat)) (l, i) (DFrac.own 1)
        (toAgree (Later.next G)) := by
    rw [hmapi]
    exact HeapView.update_one_alloc hfreshi Iris.DFrac.valid_own_one Iris.Agree.toAgree_valid
  imod ((Iris.iOwn_update (F := Na2F L) hupdi).trans
    (Iris.bupd_mono (Iris.iOwn_op (F := Na2F L)).mp)) $$ [oi] with ⟨oi2, ptr⟩
  · iexact oi
  imodintro
  iexists n
  isplitl []
  · ipureintro
    exact is_read
  · unfold pointsToRIntermediate
    isplitl [ptr]
    · isplitl [ptr]
      · iexists i
        iexact ptr
      · iexact gd
    · iexists (niIns m (l, i) G)
      rw [erase_count_map_same_update_read_count σ l v n (n + 1) is_read]
      isplitl [oh]
      · iexact oh
      · isplitl [oi2]
        · iexact oi2
        · isplitl []
          · ipureintro
            exact counts_agree_insert_read σ m l v n i G is_read is_fresh ca
          · iapply (Iris.BI.BigSepM.bigSepM_insert (M := GmapOf (L × Nat))
              (Φ := fun k G' => iprop(G' ∗ ∃ v' : V,
                (G' &&{(⊤ : CoPset)}&&> pointsTo γ k.1 v'))) is_fresh).mpr
            isplitl [g2]
            · isplitl [g2]
              · iexact g2
              · iexists v
                iexact gd
            · iexact big

/-- `non_atomic_map.na_read_end`.

```coq
Lemma na_read_end γ l v σ G :
  points_to_r_intermediate γ l v G ∗ non_atomic_map γ σ ⊢ ▷ |={⊤}=>
      ∃ n , ⌜ σ !! l = Some (v, Reading n) ∧ n ≥ 1 ⌝ ∗ G
      ∗ non_atomic_map γ (<[ l := (v, Reading (n - 1)) ]> σ).
```
-/
theorem na_read_end (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) (G : IProp GF) :
    iprop(pointsToRIntermediate (GF := GF) γ l v G ∗ nonAtomicMap γ σ) ⊢
      iprop(▷ |={(⊤ : CoPset)}=>
        ∃ n : Nat, ⌜naGet σ l = some (v, .Reading n) ∧ n ≥ 1⌝ ∗ G
          ∗ nonAtomicMap γ (naIns σ l (v, .Reading (n - 1)))) := by
  letI : OFE.NonExpansive (fun x : IProp GF => x) := OFE.id_ne
  -- Rocq's `iRewrite -"equ" in "g"`.
  have hrw : ∀ A B : IProp GF, iprop((A ≡ B) ∗ B) ⊢ A := fun A B =>
    BI.internalEq.rewrite' (P := iprop((A ≡ B) ∗ B)) (Ψ := fun x => x)
      (BI.sep_elim_left.trans BI.internalEq.symm) BI.sep_elim_right
  unfold pointsToRIntermediate nonAtomicMap
  iintro ⟨⟨ptr0, gd0⟩, ⟨%m, oh, oi, %ca, big⟩⟩
  icases gd0 with #gd
  icases ptr0 with ⟨%i, ptr⟩
  -- Read the stored `▷ G'` out of the `γi` authoritative map.
  have keyA : iprop(iOwn (E := NA.na2_inG) (γi γ)
        (HeapView.Auth (H := GmapOf (L × Nat)) (DFrac.own 1)
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
            (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next m)))
      ∗ iOwn (E := NA.na2_inG) (γi γ)
        (HeapView.Frag (H := GmapOf (L × Nat)) (l, i) (DFrac.own 1)
          (toAgree (Later.next G)))) ⊢
      iprop(∃ n : Nat, ∃ G' : IProp GF, ∃ v0 : V,
        ⌜naGet σ l = some (v0, .Reading n) ∧ n ≥ 1 ∧ niGet m (l, i) = some G'⌝
        ∗ (Later.next G ≡ Later.next G')) := by
    refine Iris.iOwn_cmraValid_op.trans ?_
    refine (Iris.auth_op_frag_validI_total (PROP := IProp GF) (H := GmapOf (L × Nat))
      _ _ _ _ _).trans ?_
    iintro ⟨%av', -, -, %hget, -, hinc⟩
    rw [Iris.Std.LawfulPartialMap.get?_map (M := GmapOf (L × Nat)),
      Iris.Std.LawfulPartialMap.get?_map (M := GmapOf (L × Nat))] at hget
    cases hG : Iris.Std.get? (M := GmapOf (L × Nat)) m (l, i) with
    | none =>
      rw [hG] at hget
      simp at hget
    | some G' =>
      rw [hG] at hget
      simp only [Option.map_some] at hget
      obtain rfl : av' = toAgree (Later.next G') := (Option.some.inj hget).symm
      obtain ⟨n, v0, hread, hn1⟩ := counts_agree_ge1_is_reading σ m l i G' hG ca
      iexists n
      iexists G'
      iexists v0
      isplitl []
      · ipureintro
        exact ⟨hread, hn1, hG⟩
      · iapply (Iris.toAgree_includedI (PROP := IProp GF) (Later.next G) (Later.next G')).mp
        iexact hinc
  ihave #keyA' : (iprop(∃ n : Nat, ∃ G' : IProp GF, ∃ v0 : V,
      ⌜naGet σ l = some (v0, .Reading n) ∧ n ≥ 1 ∧ niGet m (l, i) = some G'⌝
      ∗ (Later.next G ≡ Later.next G')) : IProp GF) $$ [oi ptr]
  · iapply keyA
    isplitl [oi]
    · iexact oi
    · iexact ptr
  icases keyA' with ⟨%n, %G', %v0, %p, equ⟩
  obtain ⟨in_sig, n_ge1, in_m⟩ := p
  icases (Iris.BI.BigSepM.bigSepM_delete (M := GmapOf (L × Nat))
    (Φ := fun k G'' => iprop(G'' ∗ ∃ v' : V,
      (G'' &&{(⊤ : CoPset)}&&> pointsTo γ k.1 v'))) in_m).mp $$ [big] with ⟨⟨g, -⟩, big2⟩
  · iexact big
  ihave equ2 : (iprop(▷ (G ≡ G')) : IProp GF) $$ [equ]
  · iapply (BI.later_equivI G G').mp
    iexact equ
  iclear equ
  inext
  ihave g2 : G $$ [equ2 g]
  · iapply hrw G G'
    isplitl [equ2]
    · iexact equ2
    · iexact g
  imod guards_open G (pointsTo γ l v) (⊤ : CoPset) (⊤ : CoPset)
    Iris.Std.LawfulSet.subset_refl $$ gd g2 with ⟨pt, back⟩
  ihave #in_sig2 : (iprop(⌜∃ n, naGet σ l = some (v, .Reading n)⌝) : IProp GF) $$ [pt oh]
  · iapply points_to_heap_agree' γ l v σ
    isplitl [pt]
    · iexact pt
    · iexact oh
  icases in_sig2 with %in_sig2
  imod back $$ pt with g3
  obtain ⟨n0, in_sig2'⟩ := in_sig2
  have hv0 : v0 = v := by
    rw [in_sig] at in_sig2'
    exact (Prod.mk.inj (Option.some.inj in_sig2')).1
  rw [hv0] at in_sig
  have hmapd : Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
      (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next (niDel m (l, i))) =
      Iris.Std.delete (M := GmapOf (L × Nat))
        (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next m)) (l, i) := by
    unfold niDel
    rw [Iris.Std.LawfulPartialMap.map_delete (M := GmapOf (L × Nat)),
      Iris.Std.LawfulPartialMap.map_delete (M := GmapOf (L × Nat))]
  have hupdd : (HeapView.Auth (H := GmapOf (L × Nat)) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next m))
      • HeapView.Frag (H := GmapOf (L × Nat)) (l, i) (DFrac.own 1)
        (toAgree (Later.next G))) ~~>
      HeapView.Auth (H := GmapOf (L × Nat)) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) toAgree
          (Iris.Std.PartialMap.map (M := GmapOf (L × Nat)) Later.next
            (niDel m (l, i)))) := by
    rw [hmapd]
    exact HeapView.update_one_delete
  imod ((Iris.iOwn_op (F := Na2F L)).mpr.trans (Iris.iOwn_update (F := Na2F L) hupdd))
    $$ [oi ptr] with oi2
  · isplitl [oi]
    · iexact oi
    · iexact ptr
  imodintro
  iexists n
  isplitl []
  · ipureintro
    exact ⟨in_sig, n_ge1⟩
  · isplitl [g3]
    · iexact g3
    · iexists (niDel m (l, i))
      rw [erase_count_map_same_update_read_count σ l v n (n - 1) in_sig]
      isplitl [oh]
      · iexact oh
      · isplitl [oi2]
        · iexact oi2
        · isplitl []
          · ipureintro
            exact counts_agree_delete_read σ m l v n i G' in_sig in_m n_ge1 ca
          · iexact big2

/-- `non_atomic_map.atomic_write`.

```coq
Lemma atomic_write γ l v v' σ :
  ⊢ (l ↦[γ] v) ∗ non_atomic_map γ σ ={⊤}=∗
      ⌜ σ !! l = Some (v, Reading 0) ⌝ ∗ (l ↦[γ] v')
      ∗ non_atomic_map γ (<[ l := (v', Reading 0) ]> σ).
```
-/
theorem atomic_write (γ : GName) (l : L) (v v' : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    ⊢ iprop(pointsTo (GF := GF) γ l v ∗ nonAtomicMap γ σ ={(⊤ : CoPset)}=∗
      ⌜naGet σ l = some (v, .Reading 0)⌝ ∗ pointsTo γ l v'
        ∗ nonAtomicMap γ (naIns σ l (v', .Reading 0))) := by
  have hins : naIns (naIns σ l (v, ReadWriteState.Writing)) l (v', ReadWriteState.Reading 0)
      = naIns σ l (v', ReadWriteState.Reading 0) := by
    unfold naIns
    refine (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := GmapOf L)).mp fun l1 => ?_
    by_cases h : l = l1
    · rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := GmapOf L) h,
        Iris.Std.LawfulPartialMap.get?_insert_eq (M := GmapOf L) h]
    · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := GmapOf L) h,
        Iris.Std.LawfulPartialMap.get?_insert_ne (M := GmapOf L) h,
        Iris.Std.LawfulPartialMap.get?_insert_ne (M := GmapOf L) h]
  iintro ⟨pt, na⟩
  imod na_write_begin γ l v σ $$ [pt na] with ⟨%sig, ptw, na1⟩
  · isplitl [pt]
    · iexact pt
    · iexact na
  imod na_write_finish γ l v v' (naIns σ l (v, .Writing)) $$ [ptw na1]
    with ⟨%sig2, pt2, na2⟩
  · isplitl [ptw]
    · iexact ptw
    · iexact na1
  rw [hins]
  imodintro
  isplitl []
  · ipureintro
    exact sig
  · isplitl [pt2]
    · iexact pt2
    · iexact na2

/-- `non_atomic_map.atomic_read`.

```coq
Lemma atomic_read γ l v σ G :
  (G &&{⊤}&&> (l ↦[γ] v)) ∗ G ∗ non_atomic_map γ σ ={⊤}=∗
      ∃ n , ⌜ σ !! l = Some (v, Reading n) ⌝ ∗ G ∗ non_atomic_map γ σ.
```
-/
theorem atomic_read (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) (G : IProp GF) :
    ⊢ iprop((G &&{(⊤ : CoPset)}&&> pointsTo γ l v) ∗ G ∗ nonAtomicMap γ σ
        ={(⊤ : CoPset)}=∗
      ∃ n : Nat, ⌜naGet σ l = some (v, .Reading n)⌝ ∗ G ∗ nonAtomicMap γ σ) := by
  iintro ⟨guard, g, na⟩
  imod guards_open G (pointsTo γ l v) (⊤ : CoPset) (⊤ : CoPset)
    Iris.Std.LawfulSet.subset_refl $$ guard g with ⟨pt, back⟩
  ihave #sig : (iprop(⌜∃ n, naGet σ l = some (v, .Reading n)⌝) : IProp GF) $$ [pt na]
  · iapply points_to_heap_agree γ l v σ
    isplitl [pt]
    · iexact pt
    · iexact na
  icases sig with %sig
  imod back $$ pt with g2
  imodintro
  obtain ⟨n, hn⟩ := sig
  iexists n
  isplitl []
  · ipureintro
    exact hn
  · isplitl [g2]
    · iexact g2
    · iexact na

/-- `non_atomic_map.non_atomic_map_insert`.

```coq
Lemma non_atomic_map_insert γ l v σ :
  (σ !! l = None) →
  non_atomic_map γ σ ={⊤}=∗ (l ↦[γ] v) ∗ non_atomic_map γ (<[ l := (v, Reading 0) ]> σ).
```
-/
theorem non_atomic_map_insert (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) (not_in : naGet σ l = none) :
    ⊢ iprop(nonAtomicMap (GF := GF) γ σ ={(⊤ : CoPset)}=∗
      pointsTo γ l v ∗ nonAtomicMap γ (naIns σ l (v, .Reading 0))) := by
  have hmap : Iris.Std.PartialMap.map (M := GmapOf L) toAgree
      (eraseCountMap (naIns σ l (v, ReadWriteState.Reading 0))) =
      Iris.Std.insert (M := GmapOf L)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)) l
        (toAgree (DiscreteO.mk (v, ReadWriteState'.Reading'))) := by
    unfold eraseCountMap naIns
    rw [Iris.Std.LawfulPartialMap.map_insert (M := GmapOf L),
      Iris.Std.LawfulPartialMap.map_insert (M := GmapOf L)]
    rfl
  have hfresh : Iris.Std.get? (M := GmapOf L)
      (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)) l = none := by
    unfold eraseCountMap
    rw [Iris.Std.LawfulPartialMap.get?_map (M := GmapOf L),
      Iris.Std.LawfulPartialMap.get?_map (M := GmapOf L),
      show Iris.Std.get? (M := GmapOf L) σ l = none from not_in]
    rfl
  have hupd : HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)) ~~>
      HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree
          (eraseCountMap (naIns σ l (v, ReadWriteState.Reading 0))))
      • HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
        (toAgree (DiscreteO.mk (v, ReadWriteState'.Reading'))) := by
    rw [hmap]
    exact HeapView.update_one_alloc hfresh Iris.DFrac.valid_own_one Iris.Agree.toAgree_valid
  iintro na
  unfold nonAtomicMap pointsTo
  icases na with ⟨%m, oh, oi, %ca, big⟩
  imod ((Iris.iOwn_update (F := Na1F L V) hupd).trans
      (Iris.bupd_mono (Iris.iOwn_op (F := Na1F L V)).mp)) $$ [oh] with ⟨oh2, pt⟩
  · iexact oh
  imodintro
  isplitl [pt]
  · iexact pt
  · iexists m
    isplitl [oh2]
    · iexact oh2
    · isplitl [oi]
      · iexact oi
      · isplitl []
        · ipureintro
          exact counts_agree_alloc σ m l v not_in ca
        · iexact big

/-- `non_atomic_map.non_atomic_map_delete`.

```coq
Lemma non_atomic_map_delete γ l v σ :
  (l ↦[γ] v) ∗ non_atomic_map γ σ ={⊤}=∗
    ⌜ σ !! l = Some (v, Reading 0) ⌝ ∗ non_atomic_map γ (delete l σ).
```
-/
theorem non_atomic_map_delete (γ : GName) (l : L) (v : V)
    (σ : GmapOf L (V × ReadWriteState)) :
    ⊢ iprop(pointsTo (GF := GF) γ l v ∗ nonAtomicMap γ σ ={(⊤ : CoPset)}=∗
      ⌜naGet σ l = some (v, .Reading 0)⌝ ∗ nonAtomicMap γ (naDel σ l)) := by
  have hmap : Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap (naDel σ l)) =
      Iris.Std.delete (M := GmapOf L)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ)) l := by
    unfold eraseCountMap naDel
    rw [Iris.Std.LawfulPartialMap.map_delete (M := GmapOf L),
      Iris.Std.LawfulPartialMap.map_delete (M := GmapOf L)]
  have hupd : (HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap σ))
      • HeapView.Frag (H := GmapOf L) l (DFrac.own 1)
        (toAgree (DiscreteO.mk (v, ReadWriteState'.Reading')))) ~~>
      HeapView.Auth (H := GmapOf L) (DFrac.own 1)
        (Iris.Std.PartialMap.map (M := GmapOf L) toAgree (eraseCountMap (naDel σ l))) := by
    rw [hmap]
    exact HeapView.update_one_delete
  iintro ⟨pt0, na0⟩
  imod points_to_heap_reading0 γ l v σ $$ [pt0 na0] with ⟨pt, na, %is_in⟩
  · isplitl [pt0]
    · iexact pt0
    · iexact na0
  unfold nonAtomicMap pointsTo
  icases na with ⟨%m, oh, oi, %ca, big⟩
  imod ((Iris.iOwn_op (F := Na1F L V)).mpr.trans (Iris.iOwn_update (F := Na1F L V) hupd))
    $$ [oh pt] with oh2
  · isplitl [oh]
    · iexact oh
    · iexact pt
  imodintro
  isplitl []
  · ipureintro
    exact is_in
  · iexists m
    isplitl [oh2]
    · iexact oh2
    · isplitl [oi]
      · iexact oi
      · isplitl []
        · ipureintro
          exact counts_agree_delete σ m l v is_in ca
        · iexact big

end NonAtomicMap

end VerusBelt.Guarding.Lib
