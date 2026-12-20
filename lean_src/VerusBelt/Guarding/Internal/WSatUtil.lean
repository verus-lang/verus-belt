/-
Port of `src/guarding/internal/wsat_util.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.internal.wsat_util`

Extra allocation lemmas for Iris's world satisfaction (`wsat`) and for `own`.

The headline result is
`ownI_alloc_and_simultaneous_own_alloc_ns`: it allocates a fresh invariant *and*, at the
very same ghost name, a fresh piece of unrelated ghost state. Everything above it in the
file is the camera-level plumbing needed to justify the simultaneous allocation
(`own_updateP_extra` is the `own`-level statement, `alloc_ok1`/`alloc_ok2` are the validity
side conditions, `updates_inf_1`/`updates_inf_2` repackage the "infinitely many fresh
names" hypothesis as a frame-preserving update).

## Representation notes

* Rocq's `gname` and the invariant index are both `positive`, so `own i a` and `ownI i P`
  can literally share the name `i`. iris-lean splits these: `GName = Nat` while invariant
  indices are `Pos`. The port therefore writes `iOwn i.toNat a` where the Rocq source
  writes `own i a` (`Pos.toNat` is injective — `Pos_toNat_inj`).
* `own.iRes_singleton` is `Iris.iSingleton` (which takes the functor `F` explicitly).
* `cmra_transport inG_prf` is `ElemG.bundle` (transport along `ElemG.transp`).
* `mz (inG_id j) !! γ'` is `(mz EG.τ).car γ'`, where `IResUR GF` is a dependent function
  into `GenMap`.
* stdpp's `pred_finite` has no iris-lean counterpart; it is defined here as `PredFinite`.
  (iris-lean has the dual `PredInfinite` in `Iris/Std/Infinite.lean`.)

## Correspondence table

| Rocq (`guarding.internal.wsat_util`)            | this module / iris-lean                          |
| ----------------------------------------------- | ------------------------------------------------ |
| `own_updateP2`                                   | `own_updateP2` (= `Iris.singleton_updateP`)       |
| `valN_transport`                                 | `valN_transport` (= `Iris.ElemG.bundle_validN`)   |
| `alloc_ok1`                                      | `alloc_ok1`                                       |
| `alloc_ok2`                                      | `alloc_ok2`                                       |
| `updates_inf_1`                                  | `updates_inf_1`                                   |
| `updates_inf_2`                                  | `updates_inf_2`                                   |
| `own_updateP_extra`                              | `own_updateP_extra`                               |
| `ownI_alloc` (commented out in the Rocq source)  | `Iris.ownI_alloc`                                 |
| `ownI_alloc_and_simultaneous_own_alloc_ns`       | `ownI_alloc_and_simultaneous_own_alloc_ns`        |
-/

namespace VerusBelt.Guarding.Internal

open Iris Iris.BI OFE COFE ORA Iris.Std LawfulSet

/-- stdpp's `pred_finite`: a predicate is *finite* when some list covers all its witnesses.

iris-lean carries the dual notion `PredInfinite P := ∀ xs, ∃ x, P x ∧ x ∉ xs`
(`Iris/Std/Infinite.lean`) but not this one. -/
def PredFinite {α : Type _} (N : α → Prop) : Prop := ∃ xs : List α, ∀ x, N x → x ∈ xs

section WSatUtil

local stepindex Nat

variable {GF : BundledGFunctors}
variable {F G : COFE.OFunctorPre} [RFunctorContractive F] [RFunctorContractive G]
variable [EF : ElemG GF F] [EG : ElemG GF G]

local bi (IProp GF)

/-- `wsat_util.own_updateP2`.

```coq
Lemma own_updateP2 `{i : !inG Σ A} (P : A -> Prop) γ (a: A) :
    a ~~>: P →
    own.iRes_singleton γ a ~~>: (λ y : iResUR Σ, ∃ a' : A, y = own.iRes_singleton γ a' ∧ P a').
```

This has since been upstreamed; it is iris-lean's `Iris.singleton_updateP`. -/
theorem own_updateP2 (P : F.ap (IProp GF) → Prop) (γ : GName) (a : F.ap (IProp GF))
    (HaP : a ~~>: P) :
    iSingleton F γ a ~~>: fun y : IResUR GF => ∃ a' : F.ap (IProp GF),
      y = iSingleton F γ a' ∧ P a' :=
  Iris.singleton_updateP HaP

/-- `wsat_util.valN_transport`.

```coq
Lemma valN_transport `{i : !inG Σ A} n (a: A) : ✓{n} a → ✓{n} cmra_transport inG_prf a.
```

iris-lean transports along `ElemG.transp` with `ElemG.bundle`, and already proves this as
`Iris.ElemG.bundle_validN`. -/
theorem valN_transport (n : Nat) (a : F.ap (IProp GF)) (h : ✓{n} a) : ✓{n} (EF.bundle a) :=
  ElemG.bundle_validN h

/-- A singleton resource is empty away from its own `(functor slot, ghost name)` pair.

Generalises `Iris.iSingleton_free_at_ne` (same slot, different name) and
`Iris.iSingleton_ne_eq_unit` (different slot). -/
private theorem iSingleton_none_of {H : COFE.OFunctorPre} [RFunctorContractive H]
    [EH : ElemG GF H] {γ : GName} {v : H.ap (IProp GF)} {τ : GType} {k : GName}
    (h : ¬(τ = EH.τ ∧ k = γ)) : (iSingleton H γ v τ).car k = none := by
  by_cases hτ : τ = EH.τ
  · subst hτ
    exact iSingleton_free_at_ne (fun hk => h ⟨rfl, hk⟩)
  · simp only [iSingleton, hτ, ↓reduceDIte]
    exact GenMap.empty_map_lookup k

/-- `wsat_util.alloc_ok1`.

```coq
Lemma alloc_ok1 `{i : !inG Σ A} `{j : !inG Σ B} n (mz : iResUR Σ) γ γ' (a': A) (b: B) :
  (γ' ≠ γ) → (mz (inG_id j) !! γ' = None) → ✓{n} b →
  ✓{n} (own.iRes_singleton γ a' ⋅? Some mz) →
  ✓{n} (own.iRes_singleton γ a' ⋅ own.iRes_singleton γ' b ⋅? Some mz).
```

Allocating a *second* singleton, at a different ghost name and possibly a different
functor, preserves validity against a frame in which that name is free. -/
theorem alloc_ok1 (n : Nat) (mz : IResUR GF) (γ γ' : GName)
    (a' : F.ap (IProp GF)) (b : G.ap (IProp GF))
    (Hne : γ' ≠ γ) (Hfree : (mz EG.τ).car γ' = none) (Hb : ✓{n} b)
    (Hv : ✓{n} (iSingleton F γ a' •? some mz)) :
    ✓{n} ((iSingleton F γ a' • iSingleton G γ' b) •? some mz) := by
  simp only [op?] at Hv ⊢
  intro τ γ2
  rw [iResUR_op_eval, iResUR_op_eval]
  have h := Hv τ γ2
  rw [iResUR_op_eval] at h
  by_cases hc : τ = ElemG.τ GF G ∧ γ2 = γ'
  · obtain ⟨rfl, rfl⟩ := hc
    rw [iSingleton_none_of (H := F) (v := a') (fun hh => Hne hh.2), Hfree]
    simp only [iSingleton, ↓reduceDIte, GenMap.singleton_map_in, op, optionOp,
      ValidN, optionValidN]
    exact IProp.unfoldi_bundle_validN Hb
  · rw [iSingleton_none_of (H := G) (v := b) hc]
    cases hx : (iSingleton F γ a' τ).car γ2 <;> cases hy : (mz τ).car γ2 <;>
      simp only [op, optionOp, ValidN, optionValidN] <;>
      simpa only [hx, hy, op, optionOp, ValidN, optionValidN] using h

/-- `wsat_util.alloc_ok2`.

```coq
Lemma alloc_ok2 `{i : !inG Σ A} `{j : !inG Σ B} n γ γ' (a': A) (b: B) :
  (γ' ≠ γ) → ✓{n} b →
  ✓{n} (own.iRes_singleton γ a' ⋅? None) →
  ✓{n} (own.iRes_singleton γ a' ⋅ own.iRes_singleton γ' b ⋅? None).
```

The frameless version of `alloc_ok1`. -/
theorem alloc_ok2 (n : Nat) (γ γ' : GName)
    (a' : F.ap (IProp GF)) (b : G.ap (IProp GF))
    (Hne : γ' ≠ γ) (Hb : ✓{n} b)
    (Hv : ✓{n} (iSingleton F γ a' •? (none : Option (IResUR GF)))) :
    ✓{n} ((iSingleton F γ a' • iSingleton G γ' b) •? (none : Option (IResUR GF))) := by
  simp only [op?] at Hv ⊢
  intro τ γ2
  rw [iResUR_op_eval]
  by_cases hc : τ = ElemG.τ GF G ∧ γ2 = γ'
  · obtain ⟨rfl, rfl⟩ := hc
    rw [iSingleton_none_of (H := F) (v := a') (fun h => Hne h.2)]
    simp only [iSingleton, ↓reduceDIte, GenMap.singleton_map_in, op, optionOp,
      ValidN, optionValidN]
    exact IProp.unfoldi_bundle_validN Hb
  · rw [iSingleton_none_of (H := G) (v := b) hc]
    have h := Hv τ γ2
    cases hx : (iSingleton F γ a' τ).car γ2 <;>
      simp only [op, optionOp, ValidN, optionValidN] <;>
      simpa only [hx, ValidN, optionValidN] using h

omit EF in
/-- `wsat_util.updates_inf_1`.

```coq
Lemma updates_inf_1 `{i : !inG Σ A} `{j : !inG Σ B} (mz : iResUR Σ)
    (P : A → gname → Prop) γ (a: A) :
  (∀ (n : nat) (mz : option A) (N : gname → Prop),
     ✓{n} (a ⋅? mz) → pred_finite N →
     ∃ (y : A) (γ' : gname), P y γ' ∧ ✓{n} (y ⋅? mz) ∧ ¬ N γ') →
  a ~~>: (λ a0 : A, ∃ γ' : gname, P a0 γ' ∧ mz (inG_id j) !! γ' = None ∧ γ' ≠ γ).
```

Specialises the "fresh name avoiding any finite set" hypothesis to the two concrete finite
obstructions that matter: the domain of the frame `mz` at `G`'s slot, and `γ` itself. -/
theorem updates_inf_1 (mz : IResUR GF) (P : F.ap (IProp GF) → GName → Prop)
    (γ : GName) (a : F.ap (IProp GF))
    (Hx : ∀ (n : Nat) (mz : Option (F.ap (IProp GF))) (N : GName → Prop),
      ✓{n} (a •? mz) → PredFinite N →
      ∃ (y : F.ap (IProp GF)) (γ' : GName), P y γ' ∧ ✓{n} (y •? mz) ∧ ¬ N γ') :
    a ~~>: fun a0 : F.ap (IProp GF) =>
      ∃ γ' : GName, P a0 γ' ∧ (mz EG.τ).car γ' = none ∧ γ' ≠ γ := by
  intro n mz0 valn
  have X : PredFinite (fun γ' : GName => (mz EG.τ).car γ' ≠ none ∨ γ' = γ) := by
    obtain ⟨N₀, hN₀⟩ := (mz EG.τ).bound
    refine ⟨γ :: List.range N₀, ?_⟩
    rintro x (hx | rfl)
    · exact List.mem_cons_of_mem _
        (List.mem_range.mpr (Nat.lt_of_not_le fun hle => hx (hN₀ x hle)))
    · exact List.mem_cons.mpr (Or.inl rfl)
  obtain ⟨y, γ', hP, hv, hN⟩ := Hx n mz0 _ valn X
  exact ⟨y, ⟨γ', hP, Classical.byContradiction fun h => hN (Or.inl h),
    fun h => hN (Or.inr h)⟩, hv⟩

omit EF in
/-- `wsat_util.updates_inf_2`.

```coq
Lemma updates_inf_2 `{i : !inG Σ A} (P : A → gname → Prop) γ (a: A) :
  (∀ (n : nat) (mz : option A) (N : gname → Prop),
     ✓{n} (a ⋅? mz) → pred_finite N →
     ∃ (y : A) (γ' : gname), P y γ' ∧ ✓{n} (y ⋅? mz) ∧ ¬ N γ') →
  a ~~>: (λ a0 : A, ∃ γ' : gname, P a0 γ' ∧ γ' ≠ γ).
```

The frameless counterpart of `updates_inf_1`: only `γ` has to be avoided. -/
theorem updates_inf_2 (P : F.ap (IProp GF) → GName → Prop)
    (γ : GName) (a : F.ap (IProp GF))
    (Hx : ∀ (n : Nat) (mz : Option (F.ap (IProp GF))) (N : GName → Prop),
      ✓{n} (a •? mz) → PredFinite N →
      ∃ (y : F.ap (IProp GF)) (γ' : GName), P y γ' ∧ ✓{n} (y •? mz) ∧ ¬ N γ') :
    a ~~>: fun a0 : F.ap (IProp GF) => ∃ γ' : GName, P a0 γ' ∧ γ' ≠ γ := by
  intro n mz valn
  have X : PredFinite (fun γ' : GName => γ' = γ) := ⟨[γ], by rintro x rfl; simp⟩
  obtain ⟨y, γ', hP, hv, hN⟩ := Hx n mz _ valn X
  exact ⟨y, ⟨γ', hP, hN⟩, hv⟩

/-- `wsat_util.own_updateP_extra`.

```coq
Lemma own_updateP_extra `{i : !inG Σ A} `{j : !inG Σ B}
    (P : A → gname → Prop) γ (a : A) (b : B) :
    (∀ (n : nat) (mz : option A) (N : gname → Prop),
       ✓{n} (a ⋅? mz) → pred_finite N →
       ∃ (y: A) (γ': gname), P y γ' ∧ ✓{n} (y ⋅? mz) ∧ ¬ N γ') →
    (✓ b) →
    own γ a ⊢ |==> ∃ a' γ', ⌜P a' γ'⌝ ∗ own γ a' ∗ own γ' b.
```

An `own`-update that *simultaneously* allocates a fresh ghost name `γ'` holding `b` — the
update predicate `P` may constrain `γ'`, provided it can always dodge any finite set of
names. -/
theorem own_updateP_extra (P : F.ap (IProp GF) → GName → Prop) (γ : GName)
    (a : F.ap (IProp GF)) (b : G.ap (IProp GF))
    (Hupd : ∀ (n : Nat) (mz : Option (F.ap (IProp GF))) (N : GName → Prop),
      ✓{n} (a •? mz) → PredFinite N →
      ∃ (y : F.ap (IProp GF)) (γ' : GName), P y γ' ∧ ✓{n} (y •? mz) ∧ ¬ N γ')
    (Hb : ✓ b) :
    iOwn γ a ⊢ |==> ∃ (a' : F.ap (IProp GF)) (γ' : GName),
      ⌜P a' γ'⌝ ∗ iOwn γ a' ∗ iOwn γ' b := by
  unfold iOwn
  refine .trans (Q := iprop(|==> ∃ m : IResUR GF,
    ⌜∃ (a' : F.ap (IProp GF)) (γ' : GName),
      m = iSingleton F γ a' • iSingleton G γ' b ∧ P a' γ'⌝ ∧ UPred.ownM m)) ?_ ?_
  · apply UPred.bupd_ownM_updateP
    intro n mz Hvaln
    match mz with
    | some mz =>
      obtain ⟨y, ⟨a', hoa, γ', hP, hmzn, hne⟩, q⟩ :=
        own_updateP2 _ γ a (updates_inf_1 (G := G) mz P γ a Hupd) n (some mz) Hvaln
      subst hoa
      exact ⟨_, ⟨a', γ', rfl, hP⟩, alloc_ok1 n mz γ γ' a' b hne hmzn Hb.validN q⟩
    | none =>
      obtain ⟨y, ⟨a', hoa, γ', hP, hne⟩, q⟩ :=
        own_updateP2 _ γ a (updates_inf_2 P γ a Hupd) n none Hvaln
      subst hoa
      exact ⟨_, ⟨a', γ', rfl, hP⟩, alloc_ok2 n γ γ' a' b hne Hb.validN q⟩
  · refine BIUpdate.mono ?_
    iintro ⟨%m, %hm, Hown⟩
    obtain ⟨a', γ', rfl, hP⟩ := hm
    icases (UPred.ownM_op _ _).mp $$ Hown with ⟨H1, H2⟩
    iexists a'
    iexists γ'
    isplit
    · ipureintro; exact hP
    · isplitl [H1] <;> iassumption

end WSatUtil

section WSatAlloc

local stepindex Nat

open Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.FiniteMap
  Iris.Std.LawfulFiniteMap Iris.BI.BigSepM Iris.HeapView Iris.DFrac

variable {GF : BundledGFunctors}
variable {F : COFE.OFunctorPre} [RFunctorContractive F] [EF : ElemG GF F]

local bi (IProp GF)

/-!
`wsat_util.v` also carries a commented-out copy of Iris's own

```coq
Lemma ownI_alloc φ P :
  (∀ E : gset positive, ∃ i, i ∉ E ∧ φ i) →
  wsat ∗ ▷ P ==∗ ∃ i, ⌜φ i⌝ ∗ wsat ∗ ownI i P.
```

which iris-lean provides as `Iris.ownI_alloc`; it is not re-proved here.
-/

/-- `wsat_util.ownI_alloc_and_simultaneous_own_alloc_ns`.

```coq
Lemma ownI_alloc_and_simultaneous_own_alloc_ns
    (P : positive -> iProp Σ) `{ing : !inG Σ A} (a:A)
    (from: coPset) (inf: set_infinite from) :
  (✓ a) ->
  wsat ==∗ ∃ i, ⌜ i ∈ from ⌝ ∗ (▷ P i -∗ wsat) ∗ ownI i (P i) ∗ own i a.
```

Allocate a fresh invariant whose index `i` is drawn from the infinite set `S`, *and* at the
same time allocate `a` at the ghost name `i`. The invariant is handed back *open* (the
caller gets `▷ P i -∗ wsat` rather than `wsat`), so `P i` may mention the freshly allocated
`iOwn i a`.

Rocq's `gname` is `positive`, so `own i a` reuses the invariant index directly; iris-lean
has `GName = Nat` and invariant indices in `Pos`, hence `iOwn i.toNat a` here. -/
theorem ownI_alloc_and_simultaneous_own_alloc_ns [W : WsatGS GF]
    (P : Pos → IProp GF) (a : F.ap (IProp GF)) (S : CoPset)
    (inf : LawfulSet.setInfinite S) (Hvalid : ✓ a) :
    wsat ⊢ |==> ∃ i : Pos, ⌜i ∈ S⌝ ∗ (▷ P i -∗ wsat) ∗ ownI i (P i) ∗ iOwn i.toNat a := by
  unfold wsat
  iintro ⟨%I, Hown, Hmap⟩
  have pick : ∀ (N : GName → Prop), PredFinite N → ∀ extra : List Pos,
      ∃ i : Pos, i ∈ S ∧ get? I i = none ∧ ¬ N i.toNat ∧ i ∉ extra := by
    rintro N ⟨xs, hxs⟩ extra
    obtain ⟨i, hiS, hni⟩ :=
      inf (xs.map (fun k => Pos.ofNat (k - 1)) ++
        (Iris.Std.FiniteSet.toList (dom_set I : PosSet) ++ extra))
    simp only [List.mem_append, not_or] at hni
    obtain ⟨hn1, hn2, hn3⟩ := hni
    refine ⟨i, hiS, ?_, ?_, hn3⟩
    · have hd : i ∉ (dom_set I : PosSet) := fun hm => hn2 (mem_toList.mpr hm)
      rw [mem_dom_set] at hd
      exact Option.not_isSome_iff_eq_none.mp hd
    · intro hN
      refine hn1 (List.mem_map.mpr ⟨i.toNat, hxs _ hN, ?_⟩)
      refine Pos.Pos_toNat_inj ?_
      rw [Pos.toNat_ofNat]
      have := Pos.Pos_toNat_pos i
      omega
  have Hfresh : ∀ (n : Nat) (mz : Option (DisjointLeibnizSet PosSet)) (N : GName → Prop),
      ✓{n} (DisjointLeibnizSet.valid (∅ : PosSet) •? mz) → PredFinite N →
      ∃ (y : DisjointLeibnizSet PosSet) (γ' : GName),
        (∃ i : Pos, γ' = i.toNat ∧ y = DisjointLeibnizSet.valid {i} ∧
          get? I i = none ∧ i ∈ S) ∧ ✓{n} (y •? mz) ∧ ¬ N γ' := by
    intro n mz N Hv HN
    match mz with
    | none =>
      obtain ⟨i, hiS, hget, hN, -⟩ := pick N HN []
      exact ⟨.valid {i}, i.toNat, ⟨i, rfl, rfl, hget, hiS⟩,
        DisjointLeibnizSet.validN_set, hN⟩
    | some (.valid m) =>
      obtain ⟨i, hiS, hget, hN, hm⟩ := pick N HN (Iris.Std.FiniteSet.toList m)
      refine ⟨.valid {i}, i.toNat, ⟨i, rfl, rfl, hget, hiS⟩, ?_, hN⟩
      simp only [op?]
      refine Valid.validN (DisjointLeibnizSet.valid_op_iff_disj.mpr ?_)
      exact Iris.Std.LawfulSet.disjoint_singleton_left.mpr
        (fun h => hm (Iris.Std.FiniteSet.mem_toList.mpr h))
    | some .error =>
      exact (DisjointLeibnizSet.not_validN_invalid (validN_op_right Hv)).elim
  imod ownD_empty with HD
  unfold ownD
  imod own_updateP_extra (EF := W.disabled)
      (fun y γ' => ∃ i : Pos, γ' = i.toNat ∧ y = DisjointLeibnizSet.valid {i} ∧
        get? I i = none ∧ i ∈ S)
      W.disabled_name (DisjointLeibnizSet.valid ∅) a Hfresh Hvalid $$ HD
    with ⟨%y, %γ', %Hy, HD, Ha⟩
  obtain ⟨i, rfl, rfl, Hget, HiS⟩ := Hy
  imod iOwn_update (E := W.inv) (update_one_alloc (v1 := toAgree (invariant_unfold (P i))) _
      DFrac.valid_discard (fun _ => ⟨⟩)) $$ Hown with Hown
  · simpa [LawfulPartialMap.get?_map]
  icases iOwn_op $$ Hown with ⟨Hown, Hpt⟩
  imodintro
  iexists i
  isplit
  · ipureintro; exact HiS
  isplitr [Hpt Ha]
  · iintro HP
    iexists Std.insert I i (P i)
    isplitl [Hown]
    · suffices Hi : Std.insert (liftInv I) i (toAgree (invariant_unfold (P i)))
          = liftInv (Std.insert I i (P i)) by
        rw [Hi]
        iexact Hown
      simp only [liftInv, map_insert]
    · iapply bigSepM_insert (x := P i) Hget $$ [Hmap HP HD]
      isplitl [HP HD]
      · ileft; isplitl [HP] <;> iassumption
      · iexact Hmap
  · isplitl [Hpt]
    · unfold ownI; iexact Hpt
    · iexact Ha

end WSatAlloc

end VerusBelt.Guarding.Internal
