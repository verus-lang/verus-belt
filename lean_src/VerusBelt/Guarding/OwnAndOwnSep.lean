/-
Port of `src/guarding/own_and_own_sep.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.own_and_own_sep`

The Rocq file `src/guarding/own_and_own_sep.v` proves the "and-sep to sep-and" rules

```coq
Lemma andsep_to_sepand γ (x y: A) (P : iProp Σ) (cond : ...) :
  (own γ x ∧ (own γ y ∗ P)) ⊢ (own γ y ∗ (own γ x ∧ P)).
```

together with their model-level version (`uPred_ownM_andsep_to_sepand`) and a long tail of
small arithmetic/inclusion facts about `option A`, `iRes_singleton` and `discrete_fun_insert`.

A large part of that tail is already available in iris-lean; this module re-exports it under
the VerusBelt spellings rather than re-proving it.

| Rocq (`guarding.own_and_own_sep`)        | iris-lean                                    |
| ---------------------------------------- | -------------------------------------------- |
| `project`                                 | `Iris.iResProject`                           |
| `project_op`                              | `Iris.iResProject_op`                        |
| `project_iRes_singleton`                  | `Iris.iResProject_iSingleton`                |
| `proper_project_equiv_n`                  | `Iris.iResProject_ne`                        |
| `proper_iRes_singleton_equiv_equiv_n`     | the `NonExpansive (iSingleton F γ)` instance  |
| `iRes_singleton_op`                       | `Iris.iSingleton_op`                         |
| `iRes_incl_from_proj`                     | `Iris.iResProject_below`                     |
| `discrete_fun_insert_incl_iRes_singleton` | `Iris.iSingleton_op_alter`                   |
| `discrete_equiv`, `discrete_equiv_opt`    | `OFE.Discrete.discrete`                      |
| `none_dot`, `dot_none`, `some_dot_some`   | definitional / `simp`                        |
| `le_stuff`, `incl_l`, `incl_r`, ...       | `Iris.ORA.incN_*` / `op_monoN_*`             |

## Two adaptations forced by iris-lean's model

1. iris-lean's `UPred` bundles validity: `holds : (n : SI) → ValidAt M n → Prop`.  Raw
   model-level proofs therefore manipulate `ValidAt` packages rather than a resource plus a
   side condition.
2. iris-lean is ORA-based and defines

   ```lean
   UPred.sep P Q |>.holds n x := ∃ x1 x2, ∃ _ : x1 • x2 ≼ₒ{n} x.val, P n x1 ∧ Q n x2
   ```

   i.e. the two conjuncts split a resource *below* `x` in the ORA order, where Rocq's
   `uPred_sep_def` demands `x ≡{n}≡ x1 ⋅ x2` on the nose.  For a camera whose ORA order *is*
   the extension inclusion the two agree, and Rocq's `iResUR Σ` is such a camera.  The port of
   `uPred_ownM_andsep_to_sepand` therefore carries `[OrdIncN M]`, which is exactly the
   statement "the ORA order is contained in the extension inclusion"; see the docstring there.
-/

namespace VerusBelt.Guarding

open Iris Iris.BI Iris.ORA OFE

/-! ## The model-level rule -/

section UPredAndSep

local stepindex Nat

variable {M : Type _} [UORA M]

/-- `guarding.own_and_own_sep.uPred_ownM_andsep_to_sepand`.

```coq
Lemma uPred_ownM_andsep_to_sepand (x y: iResUR Σ) (P : iProp Σ)
  (cond: ∀ n (p1 p2 : iResUR Σ) , (✓{n} (p1 ⋅ p2)) -> (x ≼{n} p1 ⋅ p2) -> (y ≼{n} p1) ->
      ∃ m , y ⋅ m ≡{n}≡ p1 /\ x ≼{n} m ⋅ p2)
  : (uPred_ownM x ∧ (uPred_ownM y ∗ P)) ⊢ (uPred_ownM y ∗ (uPred_ownM x ∧ P)).
```

`[OrdIncN M]` is needed because iris-lean's `UPred.sep` splits a resource *below* the ambient
one in the ORA order (`x1 • x2 ≼ₒ{n} x`) where Rocq's splits it exactly (`x ≡{n}≡ x1 ⋅ x2`).
`OrdIncN M` says the ORA order is the extension inclusion, which recovers Rocq's reading —
and it holds for every camera-as-ORA, in particular for Rocq's `iResUR Σ`. -/
theorem uPred_ownM_andsep_to_sepand [IncOrd M] [OrdIncN M] (x y : M) (P : UPred M)
    (cond : ∀ (n : Nat) (p1 p2 : M), ✓{n} (p1 • p2) → x ≼{n} p1 • p2 → y ≼{n} p1 →
      ∃ m, y • m ≡{n}≡ p1 ∧ x ≼{n} m • p2) :
    (UPred.ownM x ∧ (UPred.ownM y ∗ P) : UPred M) ⊢ UPred.ownM y ∗ (UPred.ownM x ∧ P) := by
  rintro n w ⟨hx, p1, p2, hpp, hy, hP⟩
  -- `hx : x ≼ₒ{n} w.val`, `hpp : p1 • p2 ≼ₒ{n} w.val`, `hy : y ≼ₒ{n} p1`
  obtain ⟨s, hs⟩ := OrdIncN.ordN_incN hpp
  -- Absorb the frame `s` into the right-hand conjunct, recovering Rocq's exact splitting.
  have hw : w.val ≡{n}≡ p1 • (p2 • s) := hs.trans (Eq.dist ORA.assoc'.symm)
  have hv' : ✓{n} (p1 • (p2 • s)) := validN_ne hw w.property
  have hx' : x ≼{n} p1 • (p2 • s) := OrdIncN.ordN_incN (Ordered.ordN_ne .rfl hw hx)
  have hy' : y ≼{n} p1 := OrdIncN.ordN_incN hy
  obtain ⟨m, hm, hxm⟩ := cond n p1 (p2 • s) hv' hx' hy'
  have hsplit : y • (m • (p2 • s)) ≼ₒ{n} w.val := by
    refine OFE.Dist.to_ordN (.trans (Eq.dist ORA.assoc') ?_)
    exact (ORA.op_left_dist _ hm).trans hw.symm
  refine ⟨y, m • (p2 • s), hsplit, ordN_refl y, IncOrd.incN_ordN hxm, ?_⟩
  -- `P` is monotone, so it survives being enlarged by `m` and `s`.
  refine P.mono hP ?_ (Nat.le_refl n)
  exact IncOrd.incN_ordN (ORA.incN_trans (ORA.incN_op_left n p2 s)
    (ORA.incN_op_right n m (p2 • s)))

end UPredAndSep

/-! ## The `own`-level rules -/

section ConjunctOwnRule

local stepindex Nat

variable {GF : BundledGFunctors} {F : COFE.OFunctorPre} [RFunctorContractive F]
variable [E : ElemG GF F]
variable {γ : GName}

local bi (IProp GF)

/-- `guarding.own_and_own_sep.project`: the `γ`-component of a global resource, read back at
the element camera. iris-lean calls this `Iris.iResProject`. -/
abbrev project (F : COFE.OFunctorPre) [RFunctorContractive F] [ElemG GF F] (γ : GName)
    (x : IResUR GF) : Option (F.ap (IProp GF)) := iResProject F γ x

/-- `guarding.own_and_own_sep.valid_project`. -/
theorem valid_project (x : IResUR GF) (γ : GName) (n : Nat) (h : ✓{n} x) :
    ✓{n} (iResProject F γ x) := by
  have hg : ✓{n} ((x E.τ).car γ) := h E.τ γ
  show ✓{n} (((x E.τ).car γ).map _)
  rcases hv : (x E.τ).car γ with _ | v
  · trivial
  · rw [hv] at hg
    exact ElemG.unbundle_validN (IProp.foldi_validN v hg)

omit E in
/-- `guarding.own_and_own_sep.some_op_equiv`. -/
theorem some_op_equiv {a b c : F.ap (IProp GF)} (h : a = b • c) :
    (some a : Option (F.ap (IProp GF))) = some b • some c := congrArg some h

/-- `guarding.own_and_own_sep.project_op` = `Iris.iResProject_op`. -/
theorem project_op (x y : IResUR GF) :
    iResProject F γ (x • y) = iResProject F γ x • iResProject F γ y :=
  iResProject_op x y

/-- `guarding.own_and_own_sep.project_iRes_singleton` = `Iris.iResProject_iSingleton`. -/
theorem project_iRes_singleton (a : F.ap (IProp GF)) :
    iResProject F γ (iSingleton F γ a) = some a :=
  iResProject_iSingleton a

omit E in
/-- `guarding.own_and_own_sep.discrete_equiv`.

In iris-lean every OFE is Leibniz (`x = y ↔ ∀ n, x ≡{n}≡ y`), so Rocq's `≡` is `=`. -/
theorem discrete_equiv [OFE.Discrete (F.ap (IProp GF))] (a b : F.ap (IProp GF)) (n : Nat)
    (h : a ≡{n}≡ b) : a = b :=
  OFE.Discrete.discrete h

omit E in
/-- `guarding.own_and_own_sep.discrete_equiv_opt`. -/
theorem discrete_equiv_opt [OFE.Discrete (F.ap (IProp GF))]
    (a b : Option (F.ap (IProp GF))) (n : Nat) (h : a ≡{n}≡ b) : a = b :=
  OFE.Discrete.discrete h

/-- `guarding.own_and_own_sep.proper_project_equiv_n` = `Iris.iResProject_ne`. -/
theorem proper_project_equiv_n {n : Nat} {x y : IResUR GF} (h : x ≡{n}≡ y) :
    iResProject F γ x ≡{n}≡ iResProject F γ y :=
  iResProject_ne.ne h

/-- `guarding.own_and_own_sep.proper_iRes_singleton_equiv_equiv_n`: `iSingleton` is
non-expansive (and in fact `Iris.iSingleton` is a plain function of its argument, so Rocq's
`(≡) ==> (≡{n}≡)` instance degenerates to `congrArg`). -/
theorem proper_iRes_singleton_equiv_equiv_n {n : Nat} {x y : F.ap (IProp GF)} (h : x ≡{n}≡ y) :
    iSingleton F γ x ≡{n}≡ iSingleton F γ y :=
  OFE.NonExpansive.ne h

/-- `guarding.own_and_own_sep.iRes_singleton_op` = `Iris.iSingleton_op` (reversed). -/
theorem iRes_singleton_op (a1 a2 : F.ap (IProp GF)) :
    iSingleton F γ (a1 • a2) = iSingleton F γ a1 • iSingleton F γ a2 :=
  (iSingleton_op a1 a2).symm

/-- `guarding.own_and_own_sep.iRes_incl_from_proj`.

iris-lean's `Iris.iResProject_below` is the sharper, index-free version. -/
theorem iRes_incl_from_proj (γ : GName) (x : F.ap (IProp GF)) (w : IResUR GF) (n : Nat)
    (h : iResProject F γ w = some x) : iSingleton F γ x ≼{n} w :=
  let ⟨z, hz⟩ := iResProject_below h
  ⟨z, Eq.dist hz⟩

/-! ### `option` arithmetic -/

omit E in
/-- `guarding.own_and_own_sep.none_dot`. -/
theorem none_dot (a : Option (F.ap (IProp GF))) : none • a = a := by
  cases a <;> rfl

omit E in
/-- `guarding.own_and_own_sep.dot_none`. -/
theorem dot_none (a : Option (F.ap (IProp GF))) : a • none = a := by
  cases a <;> rfl

omit E in
/-- `guarding.own_and_own_sep.some_dot_some`. -/
theorem some_dot_some (a b : F.ap (IProp GF)) :
    (some a : Option (F.ap (IProp GF))) • some b = some (a • b) := rfl

omit E in
/-- `Some a ⋅ b = Some (a ⋅? b)`; the `⋅?`-normalisation Rocq does by `unfold "⋅?"`. -/
theorem some_op_opM (a : F.ap (IProp GF)) (b : Option (F.ap (IProp GF))) :
    (some a : Option (F.ap (IProp GF))) • b = some (a •? b) := by
  cases b <;> rfl

omit E in
/-- `(a ⋅? mb) ⋅? mc = a ⋅? (mb ⋅ mc)`. -/
theorem opM_opM_op (a : F.ap (IProp GF)) (mb mc : Option (F.ap (IProp GF))) :
    (a •? mb) •? mc = a •? (mb • mc) := by
  cases mb <;> cases mc <;> simp [op?, op, optionOp, ORA.assoc']

omit E in
/-- `none_dot` at an arbitrary option camera (used on the *raw* slot type). -/
theorem none_op' {β : Type _} [ORA β] (a : Option β) : (none : Option β) • a = a := by
  cases a <;> rfl

omit E in
/-- `none` is the least element of the ORA order on `Option β` for an affine `β`. -/
theorem none_ordN' {β : Type _} [ORA β] [IncOrd β] {n : Nat} (a : Option β) :
    (none : Option β) ≼ₒ{n} a := by
  cases a with
  | none => trivial
  | some b => exact IncOrd.increasing b

/-! ### The raw slot representation

`iSingleton F γ v` stores `IProp.unfoldi (E.bundle v)` at `(E.τ, γ)`; `iResProject F γ` reads it
back with `E.unbundle ∘ IProp.foldi`.  `toSlot` names the forward direction, which is what the
`γ`-slot surgery in `andsep_to_sepand` manipulates. -/

/-- The raw representation of a local resource in the `(E.τ, γ)` slot of a global resource. -/
def toSlot (v : F.ap (IProp GF)) : GF.api E.τ (IPre GF) := IProp.unfoldi (E.bundle v)

instance toSlot_ne : OFE.NonExpansive (toSlot (GF := GF) (F := F)) where
  ne {_ _ _} H := IProp.unfoldi.ne.ne (ElemG.bundle.ne.ne H)

theorem toSlot_op (a b : F.ap (IProp GF)) :
    toSlot (a • b) = (toSlot a • toSlot b : GF.api E.τ (IPre GF)) := by
  show IProp.unfoldi (E.bundle (a • b)) = _
  rw [bundle_op]
  exact (RFunctor.map (IProp.fold GF) (IProp.unfold GF)).op _ _

theorem toSlot_unbundle_foldi (v : GF.api E.τ (IPre GF)) :
    toSlot (E.unbundle (IProp.foldi v)) = v := by
  show IProp.unfoldi (E.bundle (E.unbundle (IProp.foldi v))) = v
  rw [ElemG.bundle_unbundle]
  exact IProp.unfoldi_foldi v

/-- `toSlot` lifted to options, as an operation-preserving map. -/
theorem mapSlot_op (a b : Option (F.ap (IProp GF))) :
    (a • b).map toSlot = a.map toSlot • b.map toSlot := by
  cases a <;> cases b <;> simp [op, optionOp, toSlot_op]

theorem mapSlot_dist {n : Nat} {a b : Option (F.ap (IProp GF))} (h : a ≡{n}≡ b) :
    a.map toSlot ≡{n}≡ b.map toSlot :=
  Option.map_ne (fun _ _ h => toSlot_ne.ne h) h

theorem mapSlot_incN {n : Nat} {a b : Option (F.ap (IProp GF))} (h : a ≼{n} b) :
    a.map toSlot ≼{n} b.map toSlot :=
  let ⟨c, hc⟩ := h
  ⟨c.map toSlot, (mapSlot_dist hc).trans (Eq.dist (mapSlot_op _ _))⟩

/-- Projecting and re-encoding the `(E.τ, γ)` slot is the identity. -/
theorem mapSlot_project (r : IResUR GF) (γ : GName) :
    (iResProject F γ r).map toSlot = (r E.τ).car γ := by
  show (((r E.τ).car γ).map _).map _ = _
  cases h : (r E.τ).car γ <;> simp [Option.map, toSlot_unbundle_foldi]

theorem unbundle_foldi_toSlot (v : F.ap (IProp GF)) :
    E.unbundle (IProp.foldi (toSlot v)) = v := by
  show E.unbundle (IProp.foldi (IProp.unfoldi (E.bundle v))) = v
  rw [IProp.foldi_unfoldi, ElemG.unbundle_bundle]

/-- The `(E.τ, γ)` slot of `iSingleton F γ v`. -/
theorem iSingleton_slot (v : F.ap (IProp GF)) (γ : GName) :
    (iSingleton F γ v E.τ).car γ = some (toSlot v) := by
  simp [iSingleton, GenMap.singleton_map_in, toSlot]

/-- `guarding.own_and_own_sep.discrete_fun_insert_incl_iRes_singleton`.

Rocq's `<[γ := inG_unfold (cmra_transport inG_prf m)]> (p1 (inG_id i))` is
`(p1 E.τ).alter γ (some (toSlot m))` here. -/
theorem discrete_fun_insert_incl_iRes_singleton (n : Nat) (m : F.ap (IProp GF))
    (p1 : IResUR GF) (γ : GName) :
    iSingleton F γ m ≼{n} discreteFunInsert E.τ ((p1 E.τ).alter γ (some (toSlot m))) p1 := by
  have hslot : ((discreteFunInsert E.τ ((p1 E.τ).alter γ (some (toSlot m))) p1) E.τ).car γ
      = some (toSlot m) := by
    simp [discreteFunInsert, GenMap.alter, Iris.alter]
  have h := iSingleton_op_alter (F := F) (γ := γ) hslot
  rw [unbundle_foldi_toSlot] at h
  exact ⟨_, Eq.dist h.symm⟩

/-! ### Inclusion arithmetic on the global resource -/

/-- `guarding.own_and_own_sep.le_stuff`. -/
theorem le_stuff (a b c d : IResUR GF) (n : Nat) (t : a • b ≼{n} c) : a ≼{n} d • c :=
  ORA.incN_trans (ORA.incN_op_left n a b) (ORA.incN_trans t (ORA.incN_op_right n d c))

/-- `guarding.own_and_own_sep.le_stuff2`. -/
theorem le_stuff2 (a c d : IResUR GF) (n : Nat) (t : a ≼{n} c) : a ≼{n} d • c :=
  ORA.incN_trans t (ORA.incN_op_right n d c)

/-- `guarding.own_and_own_sep.incl_l`. -/
theorem incl_l (b b' c : IResUR GF) (n : Nat) (t : b ≼{n} b') : b • c ≼{n} b' • c :=
  ORA.op_monoN_left c t

/-- `guarding.own_and_own_sep.incl_r`. -/
theorem incl_r (b b' c : IResUR GF) (n : Nat) (t : b ≼{n} b') : c • b ≼{n} c • b' :=
  ORA.op_monoN_right c t

/-- `guarding.own_and_own_sep.incl_stuff3`. -/
theorem incl_stuff3 (a b c b' c' : IResUR GF) (n : Nat)
    (i1 : a ≼{n} b • c) (i2 : b ≼{n} b') (i3 : c ≼{n} c') : a ≼{n} b' • c' :=
  ORA.incN_trans i1 (ORA.incN_trans (incl_r c c' b n i3) (incl_l b b' c' n i2))

/-- `guarding.own_and_own_sep.incl_stuff4`. -/
theorem incl_stuff4 (a b b' c' : IResUR GF) (n : Nat)
    (i1 : a ≼{n} b) (i2 : b ≼{n} b') : a ≼{n} b' • c' :=
  ORA.incN_trans i1 (ORA.incN_trans i2 (ORA.incN_op_left n b' c'))

/-! ### `iRes_singleton` versus `discrete_fun_insert` -/

/-- `guarding.own_and_own_sep.Some_incl_Some_Some_to_iRes_singleton_incl`. -/
theorem Some_incl_Some_Some_to_iRes_singleton_incl (a b c : F.ap (IProp GF)) (n : Nat)
    (γ : GName) (sincl : (some a : Option (F.ap (IProp GF))) ≼{n} some b • some c) :
    iSingleton F γ a ≼{n} iSingleton F γ b • iSingleton F γ c := by
  rw [iSingleton_op]
  obtain ⟨z, hz⟩ := sincl
  rcases z with _ | c0
  · refine ⟨unit, ?_⟩
    refine .trans (OFE.NonExpansive.ne (α := F.ap (IProp GF)) ?_) (Eq.dist unit_right_id.symm)
    exact OFE.some_dist_some.mp hz
  · refine ⟨iSingleton F γ c0, ?_⟩
    rw [iSingleton_op]
    exact OFE.NonExpansive.ne (α := F.ap (IProp GF)) (OFE.some_dist_some.mp hz)

/-- `guarding.own_and_own_sep.Some_incl_Some_None_to_iRes_singleton_incl`. -/
theorem Some_incl_Some_None_to_iRes_singleton_incl (a b : F.ap (IProp GF)) (n : Nat)
    (γ : GName) (sincl : (some a : Option (F.ap (IProp GF))) ≼{n} some b • none) :
    iSingleton F γ a ≼{n} iSingleton F γ b := by
  rw [dot_none] at sincl
  obtain ⟨z, hz⟩ := sincl
  rcases z with _ | c
  · refine ⟨unit, ?_⟩
    refine .trans (OFE.NonExpansive.ne (α := F.ap (IProp GF)) ?_) (Eq.dist unit_right_id.symm)
    exact OFE.some_dist_some.mp hz
  · refine ⟨iSingleton F γ c, ?_⟩
    rw [iSingleton_op]
    exact OFE.NonExpansive.ne (α := F.ap (IProp GF)) (OFE.some_dist_some.mp hz)

/-! ### The headline rule -/

/-- `guarding.own_and_own_sep.andsep_to_sepand`.

```coq
Lemma andsep_to_sepand γ (x y: A) (P : iProp Σ)
  (cond: ∀ n (p1 : A) (p2 r1 r2 : option A) , (✓ (p1 ⋅? p2))
      -> (x ⋅? r1 ≡ p1 ⋅? p2) -> (y ⋅? r2 ≡ p1)
      -> ∃ (m: option A) , y ⋅? m ≡ p1 /\ Some x ≼{n} m ⋅ p2)
  : (own γ x ∧ (own γ y ∗ P)) ⊢ (own γ y ∗ (own γ x ∧ P)).
```
**Deviation from Rocq:** carries `[ORA.Discrete (F.ap (IProp GF))]` and
`[OrdIncN (F.ap (IProp GF))]`, which the Rocq statement does not. These are the faithful
rendering of Rocq's `Context {A : cmra}`: for a camera the ORA order *is* the extension
inclusion. The proof consumes `OrdIncN` via `OrdIncN.ordN_incN` on the γ-projected facts,
and both are satisfiable, so nothing here is vacuous. See the module docstring for why
iris-lean's ordered `sep` forces it. -/
theorem andsep_to_sepand [ORA.Discrete (F.ap (IProp GF))] [OrdIncN (F.ap (IProp GF))]
    (γ : GName) (x y : F.ap (IProp GF)) (P : IProp GF)
    (cond : ∀ (n : Nat) (p1 : F.ap (IProp GF)) (p2 r1 r2 : Option (F.ap (IProp GF))),
      ✓ (p1 •? p2) → x •? r1 = p1 •? p2 → y •? r2 = p1 →
      ∃ m : Option (F.ap (IProp GF)), y •? m = p1 ∧ (some x : Option (F.ap (IProp GF))) ≼{n} m • p2) :
    (iOwn γ x ∧ (iOwn γ y ∗ P)) ⊢ iOwn γ y ∗ (iOwn γ x ∧ P) := by
  -- Rocq goes through `uPred_ownM_andsep_to_sepand` at `M := iResUR Σ`.  That is not available
  -- here: iris-lean's `UPred.sep` splits in the ORA order, so the model lemma needs
  -- `OrdIncN (IResUR GF)`, which the bundle's `RFunctorAffine` functors do not provide.  We
  -- therefore redo the argument directly, converting `≼ₒ{n}` to `≼{n}` only *after* projecting
  -- at `γ` (where `OrdIncN` on the element camera is available), exactly as `Iris.iOwn_forall`
  -- does, and building the right-hand witness by `γ`-slot surgery on the ambient resource.
  simp only [iOwn.eq_def]
  rintro n w ⟨hx, p1, p2, hpp, hy, hP⟩
  replace hx : iSingleton F γ x ≼ₒ{n} w.val := hx
  replace hy : iSingleton F γ y ≼ₒ{n} p1 := hy
  -- Project the three order facts down to the element camera at `γ`.
  have hxW : (some x : Option (F.ap (IProp GF))) ≼ₒ{n} iResProject F γ w.val := by
    have h := iResProject_ord_monoN (F := F) (γ := γ) hx
    rwa [iResProject_iSingleton] at h
  have hppW : iResProject F γ p1 • iResProject F γ p2 ≼ₒ{n} iResProject F γ w.val := by
    have h := iResProject_ord_monoN (F := F) (γ := γ) hpp
    rwa [iResProject_op] at h
  have hyW : (some y : Option (F.ap (IProp GF))) ≼ₒ{n} iResProject F γ p1 := by
    have h := iResProject_ord_monoN (F := F) (γ := γ) hy
    rwa [iResProject_iSingleton] at h
  obtain ⟨r1, hr1⟩ := OrdIncN.ordN_incN hxW
  obtain ⟨sf, hsf⟩ := OrdIncN.ordN_incN hppW
  obtain ⟨r2, hr2⟩ := OrdIncN.ordN_incN hyW
  replace hr1 : iResProject F γ w.val = some x • r1 := OFE.Discrete.discrete hr1
  replace hsf : iResProject F γ w.val = (iResProject F γ p1 • iResProject F γ p2) • sf :=
    OFE.Discrete.discrete hsf
  replace hr2 : iResProject F γ p1 = some y • r2 := OFE.Discrete.discrete hr2
  -- Rewrite the two readings of the `γ`-slot of `w` in `⋅?`-normal form.
  have hP1 : iResProject F γ p1 = some (y •? r2) := hr2.trans (some_op_opM _ _)
  have hW : iResProject F γ w.val
      = some ((y •? r2) •? (iResProject F γ p2 • sf)) := by
    rw [hsf, hP1, ← ORA.assoc', some_op_opM]
  have hWx : iResProject F γ w.val = some (x •? r1) := hr1.trans (some_op_opM _ _)
  have keyel : x •? r1 = (y •? r2) •? (iResProject F γ p2 • sf) :=
    Option.some.inj (hWx.symm.trans hW)
  -- Validity of the slot, transported to the (discrete) element camera.
  have hWv : ✓{n} (iResProject F γ w.val) := valid_project w.val γ n w.property
  rw [hW] at hWv
  have hvalel : ✓ ((y •? r2) •? (iResProject F γ p2 • sf)) :=
    (ORA.valid_iff_validN' n).mpr hWv
  obtain ⟨m, hm, hxm⟩ :=
    cond n (y •? r2) (iResProject F γ p2 • sf) r1 r2 hvalel keyel rfl
  obtain ⟨D, hD⟩ : ∃ D : Option (F.ap (IProp GF)), D = m • (iResProject F γ p2 • sf) :=
    ⟨_, rfl⟩
  rw [← hD] at hxm
  have hyD : (some y : Option (F.ap (IProp GF))) • D = iResProject F γ w.val := by
    rw [hD, ORA.assoc', some_op_opM, hm, some_op_opM, hW]
  -- `w` with its `(E.τ, γ)` slot replaced by `D`.
  obtain ⟨q2, hq2⟩ : ∃ q2 : IResUR GF,
      q2 = discreteFunInsert E.τ ((w.val E.τ).alter γ (D.map toSlot)) w.val := ⟨_, rfl⟩
  have hq2_at : (q2 E.τ).car γ = D.map toSlot := by
    simp [hq2, discreteFunInsert, GenMap.alter, Iris.alter]
  have hq2_ne : ∀ {γ' : GName}, γ' ≠ γ → (q2 E.τ).car γ' = (w.val E.τ).car γ' := by
    intro γ' h
    simp [hq2, discreteFunInsert, GenMap.alter, Iris.alter, Ne.symm h]
  have hq2_tau : ∀ {τ : GType}, τ ≠ E.τ → q2 τ = w.val τ := by
    intro τ h; simp [hq2, discreteFunInsert, Ne.symm h]
  have hsing_ne : ∀ (v : F.ap (IProp GF)) {τ : GType}, τ ≠ E.τ → ∀ γ' : GName,
      (iSingleton F γ v τ).car γ' = none := by
    intro v τ h γ'; rw [congrFun (iSingleton_ne_eq_unit h) γ']; rfl
  -- `iSingleton F γ y ⋅ q2` is exactly `w`.
  have hsplit : iSingleton F γ y • q2 ≼ₒ{n} w.val := by
    intro τ γ'
    refine OFE.Dist.to_ordN (Eq.dist ?_)
    rw [iResUR_op_eval]
    by_cases hτ : τ = E.τ
    · subst hτ
      by_cases hγ : γ' = γ
      · subst hγ
        rw [iSingleton_slot, hq2_at]
        show (some y).map toSlot • D.map toSlot = _
        rw [← mapSlot_op, hyD, mapSlot_project]
      · rw [iSingleton_free_at_ne hγ, hq2_ne hγ, none_op']
    · rw [hsing_ne y hτ, hq2_tau hτ, none_op']
  -- `iSingleton F γ x` sits below the altered slot.
  have hownx : iSingleton F γ x ≼ₒ{n} q2 := by
    intro τ γ'
    by_cases hτ : τ = E.τ
    · subst hτ
      by_cases hγ : γ' = γ
      · subst hγ
        rw [iSingleton_slot, hq2_at]
        exact IncOrd.incN_ordN (mapSlot_incN hxm)
      · rw [iSingleton_free_at_ne hγ]; exact none_ordN' _
    · rw [hsing_ne x hτ]; exact none_ordN' _
  -- `p2` also sits below it, so `P` survives.
  have hp2q2 : p2 ≼ₒ{n} q2 := by
    intro τ γ'
    by_cases hτ : τ = E.τ
    · subst hτ
      by_cases hγ : γ' = γ
      · subst hγ
        rw [hq2_at, ← mapSlot_project p2 _]
        refine IncOrd.incN_ordN (mapSlot_incN ?_)
        rw [hD]
        exact ORA.incN_trans (ORA.incN_op_left n _ sf) (ORA.incN_op_right n m _)
      · rw [hq2_ne hγ]
        refine Ordered.ordN_trans ?_ (hpp E.τ γ')
        rw [iResUR_op_eval]
        exact IncOrd.incN_ordN (ORA.incN_op_right n _ _)
    · rw [hq2_tau hτ]
      refine Ordered.ordN_trans ?_ (hpp τ γ')
      rw [iResUR_op_eval]
      exact IncOrd.incN_ordN (ORA.incN_op_right n _ _)
  exact ⟨iSingleton F γ y, q2, hsplit, ordN_refl _, hownx,
    P.mono hP hp2q2 (Nat.le_refl n)⟩

end ConjunctOwnRule

/-! ## The unital version -/

section ConjunctOwnRuleU

local stepindex Nat

variable {GF : BundledGFunctors} {F : COFE.OFunctorPre} [RFunctorContractive F]
variable [E : ElemG GF F]

local bi (IProp GF)

variable [HasUnit (F.ap (IProp GF))] [Unital (F.ap (IProp GF))]

omit E in
/-- `guarding.own_and_own_sep.incl_opq`. -/
theorem incl_opq (x : F.ap (IProp GF)) (a : Option (F.ap (IProp GF))) : x ≼ x •? a := by
  cases a with
  | none => exact ⟨unit, unit_right_id.symm⟩
  | some u => exact ⟨u, rfl⟩

/-- `guarding.own_and_own_sep.opt_to_unital`. -/
def optToUnital (x : Option (F.ap (IProp GF))) : F.ap (IProp GF) :=
  match x with | some x' => x' | none => unit

omit E in
/-- `guarding.own_and_own_sep.q_dot_equiv`. -/
theorem q_dot_equiv (x : F.ap (IProp GF)) (w : Option (F.ap (IProp GF))) :
    x •? w = x • optToUnital w := by
  cases w with
  | none => exact unit_right_id.symm
  | some _ => rfl

/-- `guarding.own_and_own_sep.andsep_to_sepand_ucmra`.

```coq
Lemma andsep_to_sepand_ucmra γ (x y: A) (P : iProp Σ)
  (cond: ∀ (p1 p2 r1 r2 : A) , (✓ (p1 ⋅ p2))
      -> (x ⋅ r1 ≡ p1 ⋅ p2) -> (y ⋅ r2 ≡ p1)
      -> ∃ (m: A) , y ⋅ m ≡ p1 /\ x ≼ m ⋅ p2)
  : (own γ x ∧ (own γ y ∗ P)) ⊢ (own γ y ∗ (own γ x ∧ P)).
```
**Deviation from Rocq:** carries `[ORA.Discrete (F.ap (IProp GF))]` and
`[OrdIncN (F.ap (IProp GF))]`, which the Rocq statement does not. These are the faithful
rendering of Rocq's `Context {A : cmra}`: for a camera the ORA order *is* the extension
inclusion. The proof consumes `OrdIncN` via `OrdIncN.ordN_incN` on the γ-projected facts,
and both are satisfiable, so nothing here is vacuous. See the module docstring for why
iris-lean's ordered `sep` forces it. -/
theorem andsep_to_sepand_ucmra [ORA.Discrete (F.ap (IProp GF))] [OrdIncN (F.ap (IProp GF))]
    (γ : GName) (x y : F.ap (IProp GF)) (P : IProp GF)
    (cond : ∀ p1 p2 r1 r2 : F.ap (IProp GF), ✓ (p1 • p2) → x • r1 = p1 • p2 → y • r2 = p1 →
      ∃ m : F.ap (IProp GF), y • m = p1 ∧ x ≼ m • p2) :
    (iOwn γ x ∧ (iOwn γ y ∗ P)) ⊢ iOwn γ y ∗ (iOwn γ x ∧ P) := by
  refine andsep_to_sepand γ x y P ?_
  intro n p1 p2 r1 r2 val eq1 eq2
  simp only [q_dot_equiv] at val eq1 eq2
  obtain ⟨m, cond1, z, cond2⟩ :=
    cond p1 (optToUnital p2) (optToUnital r1) (optToUnital r2) val eq1 eq2
  refine ⟨some m, cond1, some z, ?_⟩
  cases p2 with
  | some c => exact Eq.dist (congrArg some cond2)
  | none =>
    refine Eq.dist (congrArg some ?_)
    simpa only [optToUnital, unit_right_id] using cond2

end ConjunctOwnRuleU

end VerusBelt.Guarding
