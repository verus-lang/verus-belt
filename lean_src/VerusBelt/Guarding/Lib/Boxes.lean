/-
Port of `src/guarding/lib/boxes.v` from the VerusBelt Rocq development.

The Rocq file carries the following header, which is reproduced here because the file
is a fork of an Iris source file:

> This is a modified version of `iris/iris/base_logic/lib/boxes.v` and is distributed
> under the Iris license:
>
> All files in this development, excluding those in `docs/` and `tex/`, are distributed
> under the terms of the 3-clause BSD license
> (https://opensource.org/licenses/BSD-3-Clause).
>
> Copyright: Iris developers and contributors
-/
module

public import Iris
public import VerusBelt.Guarding.Guard
public import VerusBelt.Guarding.Guard.Laws
public import VerusBelt.Guarding.OwnAnd
public import VerusBelt.Guarding.Internal.AuthFragUtil

@[expose] public section

/-!
# `guarding.lib.boxes` — boxes with guards

This is a port of VerusBelt's fork of the Iris "boxes" library.  Quoting the Rocq
file's own header:

> This is an extension of the Iris "boxes" library.  See the Iris appendix for an
> introduction to what boxes are:
> <https://plv.mpi-sws.org/iris/appendix-4.3.pdf>
>
> All the standard Box logical rules are unmodified.  The only difference is that this
> version of the boxes library now provides additional guard properties.
>
> The model of boxes is almost exactly the same, except we need to use the Leaf-style
> invariants (`True &&{↑N}&&> ▷ Q`) instead of normal Iris invariants (`inv N Q`).
> However, all the public-facing rules are the same.

## What the fork actually changes (diff against `iris/base_logic/lib/boxes.v`)

Only five things differ from upstream Iris:

1. `slice` is `box_own_prop γ P ∗ (True &&{↑N}&&> ▷ slice_inv γ P)` instead of
   `box_own_prop γ P ∗ inv N (slice_inv γ P)`.
2. `box` likewise replaces `inv N (slice_inv γ (Φ γ))` by
   `True &&{↑N}&&> ▷ slice_inv γ (Φ γ)` inside its big-op.
3. Consequently every proof that *allocates* an invariant uses
   `guarding.guard.guards_alloc` instead of `inv_alloc`, and every proof that *opens*
   one first converts with `guarding.guard.inv_from_guards`
   (`(True &&{↑N}&&> ▷ P) ⊢ inv N P`).  The proof scripts are otherwise verbatim
   upstream; no *statement* of an upstream rule changes.
4. Three new public results: `box_guard`, `slice_empty_many`, `slice_fill_many`
   (plus two `Local` helpers, `incl_pair_L` and `box_own_auth_agree_and`).
5. The fork `Require`s `guarding.guard`, `guarding.tactics`, `guarding.own_and`,
   `guarding.internal.auth_frag_util`.

**Because (1) and (2) change the *definitions*, the upstream iris-lean results about
`Iris.slice` / `Iris.box` are not directly reusable**: guarding implies `inv`
(`inv_from_guards`) but not conversely, so the forked `slice`/`box` are strictly
stronger than the upstream ones.  The box rules therefore have to be restated over
the forked definitions.  Everything *below* the `slice`/`box` layer
(`box_own_auth`, `box_own_prop`, `slice_inv`, and the three `box_own_*` lemmas) is
textually identical to upstream and is re-exported from `Iris`.

## Rocq ↔ Lean correspondence

Re-exported unchanged from iris-lean (`Iris/Instances/Lib/Boxes.lean`):

| Rocq (`guarding.lib.boxes`)   | iris-lean                      |
| ----------------------------- | ------------------------------ |
| `boxG Σ`                      | `Iris.BoxG GF`                 |
| `boxΣ`, `subG_boxΣ`           | superseded by `ElemG` synthesis (`#rocq_ignore`d upstream) |
| `slice_name`                  | `Iris.SliceName` (`= GName`)   |
| `box_own_auth`                | `Iris.box_own_auth`            |
| `box_own_prop`                | `Iris.box_own_prop`            |
| `slice_inv`                   | `Iris.slice_inv`               |
| `box_own_prop_ne`             | `Iris.box_own_prop_ne`         |
| `box_own_prop_contractive`    | `Iris.box_own_prop_contractive`|
| `box_inv_ne`                  | `Iris.slice_inv_ne`            |
| `box_own_auth_agree`          | `Iris.box_own_auth_agree`      |
| `box_own_auth_update`         | `Iris.box_own_auth_update`     |
| `box_own_agree`               | `Iris.box_own_agree`           |
| `Params` instances            | no counterpart (OFE is Leibniz)|
| `slice_proper`, `box_proper`  | vacuous (`≡` on `iProp` is `=`); subsumed by `slice_ne` / `box_ne` |

Restated here over the *forked* definitions: `slice`, `box`, `slice_ne`,
`slice_contractive`, `slice_persistent`, `box_ne`, `box_contractive`, `box_alloc`,
`slice_insert_empty`, `slice_delete_empty`, `slice_fill`, `slice_empty`,
`slice_insert_full`, `slice_delete_full`, `box_fill`, `box_empty`, `slice_iff`,
`slice_split`, `slice_combine`, plus the fork's own `box_guard`,
`slice_empty_many`, `slice_fill_many`.  The Rocq `Local` helper `incl_pair_L` is
subsumed by `Iris.prod_includedI`; the other `Local` helper,
`box_own_auth_agree_and`, is ported (and proved) below because it is the
mathematical core of `box_guard`.

## Status

No open proofs: every declaration in this file is closed, with no `sorry`.

How the fork's five differences play out in the Lean proofs, now that
`VerusBelt/Guarding/Guard/Laws.lean` is available:

* `slice_insert_empty` uses `guards_alloc` where upstream iris-lean uses `inv_alloc`.
  Because `guards_alloc` is stated in Rocq's `⊢ ▷ P ={E}=∗ …` shape rather than as an
  entailment, the `▷ slice_inv γ Q` premise is built with a preceding `ihave` instead of
  `imod …` with a bracketed hypothesis list.
* `slice_fill`, `slice_empty`, `box_fill` and `box_empty` insert exactly one line,
  `ihave #Hinv := inv_from_guards (slice_inv …) N $$ Hguards`, before the `imod
  Iris.inv_acc`, mirroring Rocq's `iDestruct (inv_from_guards with "Hguards") as "Hinv"`.
* `slice_delete_empty` needs *no* extra line: iris-lean's upstream script, unlike the
  Rocq one, never opens the slice invariant — it reads `Q ≡ Φ γ` off the two
  `box_own_prop`s with `box_own_agree`. The guard is simply carried through.
* `box_guard` is proved from `guards_true`, `guards_transitive`,
  `guards_strengthen_exists_with_lhs` and `lguards_weaken_except0`. The Rocq script uses
  the `leaf_hyp` / `leaf_by_sep_except0` tactics from `guarding.tactics`; since the
  tactic layer is not (yet) available in Lean, the two `leaf_hyp` steps are inlined as
  the `private` lemmas `guard_weaken_helper_left` / `guard_weaken_helper_right` — which
  are literally the `Local` lemmas `tactics.v` builds those tactic notations out of.
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI OFE Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open Iris.BI.BigSepM Iris.ExclAuth

section Boxes

local stepindex Nat

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [Iris.BoxG GF]

local bi (IProp GF)

/-! ## Re-exported, unchanged from upstream Iris

These sit *below* the `slice`/`box` layer and are textually identical in the fork, so
they are re-exported rather than re-proved.  The instances
(`box_own_prop_ne`, `box_own_prop_contractive`, `box_inv_ne = Iris.slice_inv_ne`) are
global instances in `Iris` and are therefore already in scope. -/

/-- `guarding.lib.boxes.slice_name` = `Iris.SliceName`. -/
abbrev SliceName := Iris.SliceName

/-- `guarding.lib.boxes.box_own_auth` = `Iris.box_own_auth`. -/
abbrev box_own_auth (γ : SliceName) (a : Auth (Option (Excl BoolO))) : IProp GF :=
  Iris.box_own_auth γ a

/-- `guarding.lib.boxes.box_own_prop` = `Iris.box_own_prop`. -/
abbrev box_own_prop (γ : SliceName) (P : IProp GF) : IProp GF :=
  Iris.box_own_prop γ P

/-- `guarding.lib.boxes.slice_inv` = `Iris.slice_inv`. -/
abbrev slice_inv (γ : SliceName) (P : IProp GF) : IProp GF :=
  Iris.slice_inv γ P

/-- `guarding.lib.boxes.box_own_prop_ne` = `Iris.box_own_prop_ne` (already a global
instance in `Iris`; this is only a name alias). -/
theorem box_own_prop_ne (γ : SliceName) : NonExpansive (box_own_prop (GF := GF) γ) :=
  Iris.box_own_prop_ne γ

/-- `guarding.lib.boxes.box_own_prop_contractive` = `Iris.box_own_prop_contractive`. -/
theorem box_own_prop_contractive (γ : SliceName) :
    Contractive (box_own_prop (GF := GF) γ) :=
  Iris.box_own_prop_contractive γ

/-- `guarding.lib.boxes.box_inv_ne` = `Iris.slice_inv_ne`. -/
theorem box_inv_ne (γ : SliceName) : NonExpansive (slice_inv (GF := GF) γ) :=
  Iris.slice_inv_ne γ

/-- `guarding.lib.boxes.box_own_auth_agree` = `Iris.box_own_auth_agree`. -/
theorem box_own_auth_agree {γ : SliceName} {b1 b2 : Bool} :
    box_own_auth (GF := GF) γ (●E (⟨b1⟩ : BoolO)) ∗ box_own_auth γ (◯E ⟨b2⟩) ⊢ ⌜b1 = b2⌝ :=
  Iris.box_own_auth_agree

/-- `guarding.lib.boxes.box_own_auth_update` = `Iris.box_own_auth_update`. -/
theorem box_own_auth_update {γ : SliceName} {b1 b2 : Bool} (b3 : Bool) :
    box_own_auth (GF := GF) γ (●E (⟨b1⟩ : BoolO)) ∗ box_own_auth γ (◯E ⟨b2⟩) ==∗
    box_own_auth γ (●E ⟨b3⟩) ∗ box_own_auth γ (◯E ⟨b3⟩) :=
  Iris.box_own_auth_update b3

/-- `guarding.lib.boxes.box_own_agree` = `Iris.box_own_agree`. -/
theorem box_own_agree (γ : SliceName) (Q1 Q2 : IProp GF) :
    box_own_prop γ Q1 ∗ box_own_prop γ Q2 ⊢ ▷ (Q1 ≡ Q2) :=
  Iris.box_own_agree γ Q1 Q2

/-! ## The forked definitions

`inv N X` is replaced by `True &&{↑N}&&> ▷ X` throughout. -/

/-- `guarding.lib.boxes.slice`.

The fork replaces upstream's `inv N (slice_inv γ P)` by the Leaf-style
`True &&{↑N}&&> ▷ slice_inv γ P`. -/
def slice (N : Namespace) (γ : SliceName) (P : IProp GF) : IProp GF :=
  iprop% box_own_prop γ P ∗ (iprop(True) &&{(↑N : CoPset)}&&> iprop(▷ slice_inv γ P))

/-- `guarding.lib.boxes.box`.

As upstream, except that the per-slice invariant is a guard rather than an `inv`. -/
def box {M : Type _ → Type _} [LawfulFiniteMap M SliceName] (N : Namespace) (f : M Bool)
    (P : IProp GF) : IProp GF :=
  iprop% ∃ Φ : SliceName → IProp GF,
    ▷ (P ≡ ([∗map] γ ↦ _x ∈ f, Φ γ)) ∗
    [∗map] γ ↦ b ∈ f, box_own_auth γ (◯E (⟨b⟩ : BoolO)) ∗ box_own_prop γ (Φ γ) ∗
      (iprop(True) &&{(↑N : CoPset)}&&> iprop(▷ slice_inv γ (Φ γ)))

/-! ## Structural instances for the forked definitions -/

/-- `guarding.lib.boxes.slice_ne`. -/
instance slice_ne (N : Namespace) (γ : SliceName) : NonExpansive (slice (GF := GF) N γ) :=
  ⟨fun {_ _ _} h => sep_ne.ne ((Iris.box_own_prop_ne γ).ne h)
    (guards_ne.ne .rfl (later_ne.ne ((Iris.slice_inv_ne γ).ne h)))⟩

/-- `guarding.lib.boxes.slice_proper` is vacuous in Lean (OFE equivalence on `IProp` is
Leibniz equality); it is subsumed by `slice_ne`. -/
theorem slice_proper (N : Namespace) (γ : SliceName) {P Q : IProp GF} (h : P = Q) :
    slice N γ P = slice N γ Q := congrArg _ h

/-- `guarding.lib.boxes.slice_contractive`. -/
instance slice_contractive (N : Namespace) (γ : SliceName) :
    Contractive (slice (GF := GF) N γ) :=
  ⟨fun {_ _ _} h => sep_ne.ne ((Iris.box_own_prop_contractive γ).distLater_dist h)
    (guards_ne.ne .rfl
      (Contractive.distLater_dist (fun m hm => (Iris.slice_inv_ne γ).ne (h m hm))))⟩

/-- `guarding.lib.boxes.slice_persistent`. -/
instance slice_persistent (N : Namespace) (γ : SliceName) (P : IProp GF) :
    Persistent (slice N γ P) := by
  unfold slice; infer_instance

/-- `guarding.lib.boxes.box_contractive`. -/
instance box_contractive {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (N : Namespace) (f : M Bool) : Contractive (box (GF := GF) N f) :=
  ⟨fun {_ _ _} h => exists_ne fun _ => sep_ne.ne
    (Contractive.distLater_dist fun _ hm => (internalEq.ne_l _).ne (h _ hm)) Dist.rfl⟩

/-- `guarding.lib.boxes.box_ne`. -/
instance box_ne {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (N : Namespace) (f : M Bool) : NonExpansive (box (GF := GF) N f) := ne_of_contractive _

/-- `guarding.lib.boxes.box_proper` is vacuous in Lean; subsumed by `box_ne`. -/
theorem box_proper {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (N : Namespace) (f : M Bool) {P Q : IProp GF} (h : P = Q) : box N f P = box N f Q :=
  congrArg _ h

/-! ## The standard box interface, restated over the forked definitions

Every statement here is verbatim the upstream Iris statement; only the underlying
`slice` / `box` definitions differ (guards instead of `inv`).  The proofs that need to
*allocate* or *open* the per-slice invariant go through
`guarding.guard.guards_alloc` and `guarding.guard.inv_from_guards` from
`VerusBelt/Guarding/Guard/Laws.lean`; otherwise they are the upstream scripts. -/

/-- `guarding.lib.boxes.box_alloc`.

Rocq states this with `True`; `emp` is the iris-lean spelling (the two agree at
`BIAffine (IProp GF)`), matching upstream `Iris.box_alloc`. -/
theorem box_alloc {M : Type _ → Type _} [LawfulFiniteMap M SliceName] (N : Namespace) :
    ⊢ box (GF := GF) N (∅ : M Bool) iprop(emp) := by
  unfold box
  iexists (fun _ => iprop(True))
  simp only [bigSepM_empty.to_eq]; itrivial

/-- `guarding.lib.boxes.slice_insert_empty`. -/
theorem slice_insert_empty {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (E : CoPset) {q : Bool} {f : M Bool} (Q : IProp GF) {P : IProp GF} {N : Namespace} :
    (▷?q box N f P) ⊢
    |={E}=> ∃ γ, ⌜get? f γ = none⌝ ∗
      slice N γ Q ∗ ▷?q box N (insert f γ false) iprop(Q ∗ P) := by
  -- The fork replaces `inv_alloc` by
  -- `guarding.guard.guards_alloc : ▷ P ={E}=∗ (True &&{↑N}&&> ▷ P)`.  The rest of the
  -- script is upstream `Iris.slice_insert_empty` verbatim.
  unfold box
  iintro ⟨%Φ, #Heq, H⟩
  imod (Iris.iOwn_alloc_cofinite (F := Iris.BoxF)
      ((((●E (⟨false⟩ : BoolO)), none) • ((◯E (⟨false⟩ : BoolO)), none)) •
        (Iris.HasUnit.unit, some (Iris.toAgree (Later.next Q))))
      ((Iris.Std.FiniteMap.toList f).map Prod.fst)) with ⟨%γ, %Hγ, Hown⟩
  · exact ⟨Iris.ExclAuth.valid, Iris.Agree.toAgree_valid⟩
  have hfresh : get? f γ = none := by
    rw [Option.eq_none_iff_forall_not_mem]
    exact fun v h => Hγ (List.mem_map_of_mem (Iris.Std.LawfulFiniteMap.toList_get.mpr h))
  icases Iris.iOwn_op $$ Hown with ⟨⟨Hauth, Hfrag⟩, #Hprop⟩
  ihave Hsinv : iprop(▷ slice_inv γ Q) $$ [Hauth]
  · inext
    unfold slice_inv Iris.slice_inv Iris.box_own_auth
    iexists false
    simp only [Bool.false_eq_true, ite_false]; iframe
  imod guards_alloc E N (slice_inv γ Q) $$ Hsinv with #Hinv
  imodintro
  iexists γ
  unfold slice; iframe %hfresh Hinv
  isplit
  · unfold box_own_prop Iris.box_own_prop; iframe Hprop
  iexists (fun γ'' => if γ'' = γ then Q else Φ γ'')
  inext
  isplit
  · inext
    irewrite [Heq]
    · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_left internalEq _).ne ((sep_ne.ne_right _ _).ne H)⟩
    rw [bigSepM_fn_insert_key hfresh]; exact internalEq.refl
  · rw [(bigSepM_fn_insert (g := fun k b P' =>
        iprop% box_own_auth k (◯E (⟨b⟩ : BoolO)) ∗ box_own_prop k P' ∗
          (iprop(True) &&{(↑N : CoPset)}&&> iprop(▷ slice_inv k P'))) hfresh)]
    unfold box_own_prop Iris.box_own_prop box_own_auth Iris.box_own_auth
    iframe H Hfrag Hprop Hinv

/-- `guarding.lib.boxes.slice_delete_empty`.

**Deviation from Rocq (strictly stronger):** the Rocq fork's statement carries `↑N ⊆ E`;
this one does not. The hypothesis is genuinely unnecessary — iris-lean's upstream script,
inherited verbatim here, never opens the slice invariant (no `inv_acc`), deriving
`Q ≡ Φ γ` from the two `box_own_prop`s via `box_own_agree` instead. So there is no mask to
close and the side condition has nothing to do. Anyone diffing hypothesis lists against
`boxes.v:175` should expect this one to be absent. -/
theorem slice_delete_empty {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {P Q : IProp GF}
    {γ : SliceName} {N : Namespace}
    (Hf : get? f γ = some false) :
    slice N γ Q ∗ ▷?q box N f P ⊢
    |={E}=> ∃ P', ▷?q (▷ (P ≡ iprop(Q ∗ P'))) ∗ ▷?q (box N (delete f γ) P') := by
  -- Upstream `Iris.slice_delete_empty` verbatim.  Note that iris-lean's script, unlike
  -- the Rocq one, never *opens* the slice invariant: it reads `Q ≡ Φ γ` off the two
  -- `box_own_prop`s via `box_own_agree`.  So the fork's `inv_from_guards` step is not
  -- needed here, and the guard travels through untouched.
  unfold slice box
  iintro ⟨⟨#Hprop, #Hguards⟩, %Φ, #Heq, Hbig⟩
  iexists iprop([∗map] γ' ↦ _x ∈ delete f γ, Φ γ')
  icases bigSepM_laterN $$ Hbig with Hbig
  icases bigSepM_delete Hf $$ Hbig with ⟨⟨Hfrag, #Hprop', #Hsliceguard⟩, Hbig⟩
  imodintro
  rw [← (laterN_sep _).to_eq]
  icases bigSepM_laterN $$ Hbig with Hbig
  inext
  ihave #Heq' := (box_own_agree γ Q (Φ γ)) $$ [$Hprop $Hprop']
  isplit
  · inext
    irewrite [Heq']
    · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_right _ _).ne ((sep_ne.ne_left _ _).ne H)⟩
    irewrite [Heq]
    · exact internalEq.ne_l _
    iapply prop_ext
    iclear Hprop Hguards Hprop' Hsliceguard
    imodintro
    iapply bigSepM_delete Hf
  · iexists Φ; iframe; itrivial

/-- `guarding.lib.boxes.slice_fill`. -/
theorem slice_fill {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {γ : SliceName}
    {P Q : IProp GF} {N : Namespace}
    (HE : ↑N ⊆ E) (Hf : get? f γ = some false) :
    slice N γ Q ∗ ▷ Q ∗ ▷?q box N f P ⊢
    |={E}=> ▷?q box N (insert f γ true) P := by
  -- Upstream `Iris.slice_fill` plus the fork's one extra line,
  -- `iDestruct (inv_from_guards with "Hguards") as "Hinv"`.
  unfold slice box
  iintro ⟨⟨#Hprop, #Hguards⟩, HQ, %Φ, #Heq, Hbig⟩
  ihave #Hinv := inv_from_guards (slice_inv γ Q) N $$ Hguards
  icases bigSepM_laterN $$ Hbig with Hbig
  icases bigSepM_delete Hf $$ Hbig with ⟨⟨Hfrag, Hprop', Hsliceguard⟩, Hbig⟩
  imod Iris.inv_acc HE $$ Hinv with ⟨Hsinv, Hclose⟩
  unfold slice_inv Iris.slice_inv; icases Hsinv with ⟨%b, >Hauth, Hb⟩
  icases Hfrag with >Hfrag
  imod box_own_auth_update true $$ [$Hauth $Hfrag] with ⟨Hauth, Hfrag⟩
  imod Hclose $$ [Hauth HQ] with ⟨-⟩
  · inext; iexists true; simp only [ite_true]; iframe
  imodintro
  icases bigSepM_laterN $$ Hbig with Hbig
  inext
  iexists Φ
  rw [(bigSepM_insert_delete.trans (bigSepM_delete (Φ := fun k _ => Φ k) Hf).symm).to_eq]
  iframe Heq
  rw [bigSepM_insert_delete.to_eq]
  iframe

/-- `guarding.lib.boxes.slice_empty`. -/
theorem slice_empty {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {P Q : IProp GF}
    {γ : SliceName} {N : Namespace}
    (HE : ↑N ⊆ E) (Hf : get? f γ = some true) :
    slice N γ Q ∗ ▷?q box N f P ⊢
    |={E}=> ▷ Q ∗ (▷?q box N (insert f γ false) P) := by
  -- Upstream `Iris.slice_empty` plus the fork's one extra line,
  -- `iDestruct (inv_from_guards with "Hguards") as "Hinv"`.
  unfold slice box
  iintro ⟨⟨#Hprop, #Hguards⟩, %Φ, #Heq, Hbig⟩
  ihave #Hinv := inv_from_guards (slice_inv γ Q) N $$ Hguards
  simp only [bigSepM_laterN.to_eq]
  icases bigSepM_delete Hf $$ Hbig with ⟨⟨Hfrag, Hprop', Hsliceguard⟩, Hbig⟩
  imod Iris.inv_acc HE $$ Hinv with ⟨Hsinv, Hclose⟩
  unfold slice_inv Iris.slice_inv
  icases Hsinv with ⟨%b, >Hauth, Hb⟩
  icases Hfrag with >Hfrag
  ihave %hb := box_own_auth_agree $$ [$Hauth $Hfrag]; subst hb
  imod box_own_auth_update false $$ [$Hauth $Hfrag] with ⟨Hauth, Hfrag⟩
  imod Hclose $$ [Hauth]
  · inext; iexists false; simp only [Bool.false_eq_true, ite_false]; iframe
  imodintro
  simp only [ite_true]; iframe Hb
  iexists Φ
  icases bigSepM_laterN $$ Hbig with Hbig
  inext
  rw [(bigSepM_insert_delete.trans (bigSepM_delete (Φ := fun k _ => Φ k) Hf).symm).to_eq]
  iframe Heq
  rw [bigSepM_insert_delete.to_eq]
  iframe

/-- `guarding.lib.boxes.slice_insert_full`. -/
theorem slice_insert_full {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {P Q : IProp GF} {N : Namespace}
    (HE : ↑N ⊆ E) :
    ▷ Q ∗ (▷?q box N f P) ⊢
    |={E}=> ∃ γ, ⌜get? f γ = none⌝ ∗
      slice N γ Q ∗ (▷?q box N (insert f γ true) iprop(Q ∗ P)) := by
  iintro ⟨HQ, Hbox⟩
  imod slice_insert_empty E Q $$ Hbox with ⟨%γ, %Hfresh, #Hslice, Hbox⟩
  iexists γ
  iframe %Hfresh Hslice
  imod slice_fill HE (get?_insert_eq rfl) $$ [$Hslice $HQ $Hbox] with Hbox
  imodintro
  simp only [box, LawfulPartialMap.insert_insert_same]
  itrivial

/-- `guarding.lib.boxes.slice_delete_full`. -/
theorem slice_delete_full {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {P Q : IProp GF}
    {γ : SliceName} {N : Namespace}
    (HE : ↑N ⊆ E) (Hf : get? f γ = some true) :
    slice N γ Q ∗ (▷?q box N f P) ⊢
    |={E}=> ∃ P', ▷ Q ∗
      (▷?q ▷ (P ≡ iprop(Q ∗ P'))) ∗ (▷?q box N (delete f γ) P') := by
  iintro ⟨#Hslice, Hbox⟩
  imod slice_empty HE Hf $$ [$Hslice $Hbox] with ⟨HQ, Hbox⟩
  imod slice_delete_empty (get?_insert_eq rfl) $$ [$Hslice $Hbox] with ⟨%P', #Heq, Hbox⟩
  iexists P'
  iframe HQ Heq
  have hdel : delete (insert f γ false) γ ≡ₘ delete f γ := fun j => by
    by_cases h : γ = j
    · simp only [get?_delete_eq h]
    · simp only [get?_delete_ne h, get?_insert_ne h]
  simp only [box, (bigSepM_eqv_of_perm hdel).to_eq]
  itrivial

/-- `guarding.lib.boxes.box_fill`. -/
theorem box_fill {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (E : CoPset) {f : M Bool} {P : IProp GF} {N : Namespace}
    (HE : ↑N ⊆ E) :
    box N f P ∗ ▷ P ⊢ |={E}=> box N (Std.PartialMap.map (fun _ => true) f) P := by
  -- Upstream `Iris.box_fill` plus the fork's one extra line,
  -- `iDestruct (inv_from_guards with "Hguards") as "Hinv"`.
  unfold box
  iintro ⟨⟨%Φ, #Heq, Hbig⟩, HP⟩
  iexists Φ
  isplitr
  · rw [bigSepM_map (f := fun _ => true)]
    iframe Heq
  · ihave Hiff : (▷ (P ↔ ([∗map] γ ↦ _x ∈ f, Φ γ))) $$ []
    · inext; iapply internalEq_iff $$ Heq
    icases later_iff $$ Hiff with ⟨Hif, -⟩
    icases Hif $$ HP with HP
    icases bigSepM_later $$ HP with HP
    icombine Hbig HP as Hbig
    icases bigSepM_sep_eq $$ Hbig with Hbig
    rw [bigSepM_map (f := fun _ => true)]
    iapply Iris.BigSepM.bigSepM_fupd
    iapply bigSepM_impl $$ Hbig
    imodintro
    iintro %k %v %Hkv ⟨⟨Hγ', #HγΦ, #Hguards⟩, H⟩
    ihave #Hinv := inv_from_guards (slice_inv k (Φ k)) N $$ Hguards
    imod Iris.inv_acc HE $$ Hinv with ⟨Hsinv, Hclose⟩
    unfold slice_inv Iris.slice_inv; icases Hsinv with ⟨%b, >Hauth, Hb⟩
    imod box_own_auth_update true $$ [$Hauth $Hγ'] with ⟨Hauth, Hfrag⟩
    imod Hclose $$ [Hauth H]
    · inext; iexists true; simp only [↓reduceIte]; iframe Hauth H
    imodintro
    iframe Hfrag HγΦ Hguards

/-- `guarding.lib.boxes.box_empty`. -/
theorem box_empty {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (E : CoPset) {f : M Bool} {P : IProp GF} {N : Namespace}
    (HE : ↑N ⊆ E) (Hall : all (fun _ b => b = true) f) :
    box N f P ⊢ |={E}=> ▷ P ∗ box N (Std.PartialMap.map (fun _ => false) f) P := by
  -- Upstream `Iris.box_empty` plus the fork's one extra line,
  -- `iDestruct (inv_from_guards with "Hguards") as "Hinv"`.
  unfold box
  iintro ⟨%Φ, #Heq, Hbig⟩
  ihave >⟨HΦ, H⟩ : iprop(|={E}=> (([∗map] γ ↦ _b ∈ f, ▷ Φ γ) ∗
    [∗map] γ ↦ _b ∈ f, box_own_auth γ (◯E ⟨false⟩) ∗ box_own_prop γ (Φ γ) ∗
      (iprop(True) &&{(↑N : CoPset)}&&> iprop(▷ slice_inv γ (Φ γ))))) $$ [Hbig]
  · rw [←bigSepM_sep_eq]
    iapply Iris.BigSepM.bigSepM_fupd
    iapply bigSepM_impl $$ Hbig
    imodintro
    iintro %k %v %Hkv ⟨Hγ', #HγΦ, #Hguards⟩
    have Heq' : v = true := Hall k v Hkv; subst v
    ihave #Hinv := inv_from_guards (slice_inv k (Φ k)) N $$ Hguards
    imod Iris.inv_acc HE $$ Hinv with ⟨Hsinv, Hclose⟩
    unfold slice_inv Iris.slice_inv; icases Hsinv with ⟨%b, >Hauth, Hb⟩
    ihave %hb := box_own_auth_agree $$ [$Hauth $Hγ']; subst hb
    imod box_own_auth_update false $$ [$Hauth $Hγ'] with ⟨Hauth, Hfrag⟩
    imod Hclose $$ [Hauth]
    · inext; iexists false; simp only [Bool.false_eq_true, ite_false]; iframe
    imodintro
    simp only [ite_true]; iframe Hb HγΦ Hfrag Hguards
  · imodintro
    isplitl [HΦ]
    · icases bigSepM_later $$ HΦ with HΦ
      inext
      icases internalEq_iff $$ Heq with ⟨-, Himpl⟩
      iapply Himpl $$ HΦ
    · iexists Φ
      rw [bigSepM_map (Φ := fun k _ => Φ k)]
      isplit
      · inext; itrivial
      · rw [bigSepM_map]; itrivial

/-- `guarding.lib.boxes.slice_iff`. -/
theorem slice_iff {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (E : CoPset) (q : Bool) (f : M Bool) (P Q Q' : IProp GF)
    (γ : SliceName) (b : Bool) (N : Namespace)
    (HE : ↑N ⊆ E) (Hf : get? f γ = some b) :
    □ (▷ (Q ↔ Q')) ∗ slice N γ Q ∗ (▷?q box N f P) ⊢
    |={E}=> ∃ γ' P', ⌜get? (delete f γ) γ' = none⌝ ∗
      (▷?q ▷ □ (P ↔ P')) ∗
      slice N γ' Q' ∗
      (▷?q box N (insert (delete f γ) γ' b) P') := by
  iintro ⟨#Hiff, Hslice, Hbox⟩
  cases b
  · imod slice_delete_empty Hf $$ [$Hslice $Hbox] with ⟨%Pold, #HeqP, Hbox⟩
    imod slice_insert_empty E Q' $$ Hbox with ⟨%γ', %Hfresh, Hslice', Hbox⟩
    imodintro
    iexists γ', iprop(Q' ∗ Pold)
    iframe %Hfresh Hslice' Hbox
    inext; inext
    imodintro
    irewrite [HeqP]
    · refine ⟨fun _ _ _ H => (iff_ne.ne_left _ _).ne H⟩
    icases Hiff with ⟨#Hiff1, #Hiff2⟩
    isplit
    · iintro ⟨HQ, $⟩
      iapply Hiff1 $$ HQ
    · iintro ⟨HQ, $⟩
      iapply Hiff2 $$ HQ
  · imod slice_delete_full HE Hf $$ [$Hslice $Hbox] with ⟨%Pold, HQ, #HeqP, Hbox⟩
    icases later_iff $$ Hiff with ⟨Hif, -⟩
    icases Hif $$ HQ with HQ'
    imod slice_insert_full HE $$ [$HQ' $Hbox] with ⟨%γ', %Hfresh, Hslice', Hbox⟩
    imodintro
    iexists γ', iprop(Q' ∗ Pold)
    iframe %Hfresh Hslice' Hbox
    inext; inext
    imodintro
    irewrite [HeqP]
    · refine ⟨fun _ _ _ H => (iff_ne.ne_left _ _).ne H⟩
    icases Hiff with ⟨#Hiff1, #Hiff2⟩
    isplit
    · iintro ⟨HQ, $⟩
      iapply Hiff1 $$ HQ
    · iintro ⟨HQ, $⟩
      iapply Hiff2 $$ HQ

/-- `guarding.lib.boxes.slice_split`. -/
theorem slice_split {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    [DecidableEq SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {P Q1 Q2 : IProp GF} {γ : SliceName} {b : Bool}
    {N : Namespace} (HE : ↑N ⊆ E) (Hf : get? f γ = some b) :
    slice N γ iprop(Q1 ∗ Q2) ∗ (▷?q box N f P) ⊢
    |={E}=> ∃ γ1 γ2, ⌜get? (delete f γ) γ1 = none⌝ ∗
      ⌜get? (delete f γ) γ2 = none⌝ ∗ ⌜γ1 ≠ γ2⌝ ∗
      slice N γ1 Q1 ∗ slice N γ2 Q2 ∗
      (▷?q box N (insert (insert (delete f γ) γ1 b) γ2 b) P) := by
  cases b
  · iintro ⟨Hslice, Hbox⟩
    imod slice_delete_empty Hf $$ [$Hslice $Hbox] with ⟨%Pold, #HeqP, Hbox⟩
    imod slice_insert_empty E Q1 $$ Hbox with ⟨%γ1, %Hfresh1, Hslice1, Hbox⟩
    imod slice_insert_empty E Q2 $$ Hbox with ⟨%γ2, %Hfresh2, Hslice2, Hbox⟩
    rw [LawfulPartialMap.get?_insert_none_iff] at Hfresh2
    obtain ⟨Hfresh2, Hne⟩ := Hfresh2
    imodintro
    iexists γ1, γ2
    iframe %Hfresh1 %Hfresh2 %Hne Hslice1 Hslice2
    inext
    iapply (internalEq_rewrite_contractive iprop(Q2 ∗ Q1 ∗ Pold) P (box N _))
    · inext
      iapply internalEq.symm
      irewrite [HeqP]
      · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_left internalEq _).ne H⟩
      rw [←sep_assoc.to_eq, (sep_comm (P := Q1)).to_eq]; itrivial
    · itrivial
  · iintro ⟨Hslice, Hbox⟩
    imod slice_delete_full HE Hf $$ [$Hslice $Hbox] with ⟨%Pold, ⟨HQ1, HQ2⟩, #HeqP, Hbox⟩
    imod slice_insert_full HE $$ [$HQ1 $Hbox] with ⟨%γ1, %Hfresh1, Hslice1, Hbox⟩
    imod slice_insert_full HE $$ [$HQ2 $Hbox] with ⟨%γ2, %Hfresh2, Hslice2, Hbox⟩
    rw [LawfulPartialMap.get?_insert_none_iff] at Hfresh2
    obtain ⟨Hfresh2, Hne⟩ := Hfresh2
    imodintro
    iexists γ1, γ2
    iframe %Hfresh1 %Hfresh2 %Hne Hslice1 Hslice2
    inext
    iapply (internalEq_rewrite_contractive iprop(Q2 ∗ Q1 ∗ Pold) P (box N _))
    · inext
      iapply internalEq.symm
      irewrite [HeqP]
      · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_left internalEq _).ne H⟩
      rw [←sep_assoc.to_eq, (sep_comm (P := Q1)).to_eq]
      itrivial
    · itrivial

/-- `guarding.lib.boxes.slice_combine`. -/
theorem slice_combine {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    (E : CoPset) {q : Bool} {f : M Bool} {P Q1 Q2 : IProp GF}
    {γ1 γ2 : SliceName} {b : Bool} {N : Namespace}
    (HE : ↑N ⊆ E) (Hne : γ1 ≠ γ2) (Hf1 : get? f γ1 = some b) (Hf2 : get? f γ2 = some b) :
    slice N γ1 Q1 ∗ slice N γ2 Q2 ∗ (▷?q box N f P) ⊢
    |={E}=> ∃ γ, ⌜get? (delete (delete f γ1) γ2) γ = none⌝ ∗
      slice N γ iprop(Q1 ∗ Q2) ∗
      (▷?q box N (insert (delete (delete f γ1) γ2) γ b) P) := by
  have Hf2' : get? (delete f γ1) γ2 = some b := by rw [get?_delete_ne Hne]; exact Hf2
  cases b
  · iintro ⟨Hslice1, Hslice2, Hbox⟩
    imod slice_delete_empty Hf1 $$ [$Hslice1 $Hbox] with ⟨%Pold1, #HeqP1, Hbox⟩
    imod slice_delete_empty Hf2' $$ [$Hslice2 $Hbox] with ⟨%Pold2, #HeqP2, Hbox⟩
    imod slice_insert_empty E iprop(Q1 ∗ Q2) $$ Hbox with ⟨%γ, %Hfresh, Hslice, Hbox⟩
    imodintro
    iexists γ
    iframe %Hfresh Hslice
    inext
    iapply (internalEq_rewrite_contractive iprop((Q1 ∗ Q2) ∗ Pold2) P (box N _))
    · inext
      iapply internalEq.symm
      irewrite [HeqP1]
      · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_left internalEq _).ne H⟩
      irewrite [HeqP2]
      · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_left internalEq _).ne ((sep_ne.ne_right _ _).ne H)⟩
      rw [sep_assoc.to_eq]
      itrivial
    · itrivial
  · iintro ⟨Hslice1, Hslice2, Hbox⟩
    imod slice_delete_full HE Hf1 $$ [$Hslice1 $Hbox] with ⟨%Pold1, HQ1, #HeqP1, Hbox⟩
    imod slice_delete_full HE Hf2' $$ [$Hslice2 $Hbox] with ⟨%Pold2, HQ2, #HeqP2, Hbox⟩
    icombine HQ1 HQ2 as HQ12
    imod slice_insert_full HE $$ [$HQ12 $Hbox] with ⟨%γ, %Hfresh, Hslice, Hbox⟩
    imodintro
    iexists γ
    iframe %Hfresh Hslice
    inext
    iapply (internalEq_rewrite_contractive iprop((Q1 ∗ Q2) ∗ Pold2) P (box N _))
    · inext
      iapply internalEq.symm
      irewrite [HeqP1]
      · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_left internalEq _).ne H⟩
      irewrite [HeqP2]
      · exact ⟨fun _ _ _ H => (NonExpansive₂.ne_left internalEq _).ne ((sep_ne.ne_right _ _).ne H)⟩
      rw [sep_assoc.to_eq]
      itrivial
    · itrivial

/-! ## New Leaf-specific rules -/

/-- `guarding.lib.boxes.box_own_auth_agree_and` (a `Local` helper in the Rocq source).

The conjunction (not separating conjunction!) of a fragment and an authoritative
element of the box camera forces the two booleans to agree. -/
theorem box_own_auth_agree_and (γ : SliceName) (b1 b2 : Bool)
    (o1 o2 : Option (Agree (Later (IProp GF)))) :
    (iOwn (F := Iris.BoxF) γ ((◯E (⟨b1⟩ : BoolO)), o1) ∧
      iOwn (F := Iris.BoxF) γ ((●E (⟨b2⟩ : BoolO)), o2)) ⊢ ⌜b1 = b2⌝ := by
  -- The Rocq `Local` helper `incl_pair_L` is `Iris.prod_includedI` in iris-lean.
  iintro X
  icases (and_own_discrete_ucmra (F := Iris.BoxF) (γ := γ) _ _) $$ X
    with ⟨%z, H, Hincl1, Hincl2⟩
  icases iOwn_cmraValid $$ H with #Hval
  icases (prod_validI _).mp $$ Hval with ⟨%Hv, -⟩
  icases (prod_includedI _ _).mp $$ Hincl1 with ⟨%Hi1, -⟩
  icases (prod_includedI _ _).mp $$ Hincl2 with ⟨%Hi2, -⟩
  ipureintro
  exact DiscreteO.eqv_inj
    (Iris.Excl.excl_included.mp
      (Internal.auth_frag_incl (C := Option (Excl BoolO)) _ _ z.1 Hi2 Hi1 Hv))

omit [Iris.BoxG GF] in
/-- `guarding.tactics.guard_weaken_helper_left`, the lemma behind the Rocq tactic
`leaf_hyp g lhs to A as g'`.

`tactics.v` is being ported separately; this is the one instance of the tactic's effect
that `box_guard` needs, inlined as a lemma so that `Lib/Boxes.lean` does not depend on
the tactic layer. -/
private theorem guard_weaken_helper_left {E : CoPset} {A B C : IProp GF}
    (h : ⊢ A &&{E}&&> B) : (B &&{E}&&> C) ⊢ A &&{E}&&> C := by
  iintro #G
  iapply guards_transitive E A B C
  · iapply h
  · iexact G

omit [Iris.BoxG GF] in
/-- `guarding.tactics.guard_weaken_helper_right`, the lemma behind the Rocq tactic
`leaf_hyp g rhs to C as g'`.  See `guard_weaken_helper_left`. -/
private theorem guard_weaken_helper_right {E : CoPset} {A B C : IProp GF}
    (h : ⊢ B &&{E}&&> C) : (A &&{E}&&> B) ⊢ A &&{E}&&> C := by
  iintro #G
  iapply guards_transitive E A B C
  · iexact G
  · iapply h

/-- `guarding.lib.boxes.box_guard`.

The fork's headline new rule: a full slice of a box *guards* its contents.

The Rocq proof is written with the `leaf_hyp` tactic from `guarding.tactics`; here its
two uses are the `guard_weaken_helper_left` / `_right` lemmas above (i.e.
`guards_transitive`), and `leaf_by_sep_except0` is `lguards_weaken_except0`.  The
`Local` helper `incl_pair_L` is subsumed by `Iris.prod_includedI`, which
`box_own_auth_agree_and` already uses. -/
theorem box_guard {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    {f : M Bool} {P Q : IProp GF} {γ : SliceName} {N : Namespace}
    (Hfull : get? f γ = some true) :
    slice N γ Q ⊢ (box N f P) &&{(↑N : CoPset)}&&> iprop(▷ Q) := by
  -- Rocq's `rewrite bi.later_exist`: push `▷` into `slice_inv`'s existential, so that
  -- `guards_strengthen_exists_with_lhs` applies.
  have hex : iprop(▷ slice_inv γ Q) =
      iprop(∃ b : Bool, ▷ (box_own_auth γ (●E (⟨b⟩ : BoolO)) ∗ if b then Q else True)) :=
    (later_exists (α := Bool)).symm.to_eq
  -- A full slice of the box holds the `◯E true` fragment.
  have hbox : box (GF := GF) N f P ⊢ iprop(▷ box_own_auth γ (◯E (⟨true⟩ : BoolO))) := by
    unfold box
    iintro ⟨%Φ, -, Hbig⟩
    icases bigSepM_delete Hfull $$ Hbig with ⟨⟨Hfrag, -⟩, -⟩
    inext
    iexact Hfrag
  -- The side condition of `guards_strengthen_exists_with_lhs`: the box pins the
  -- authoritative boolean to `true`.
  have hpr : ∀ b : Bool,
      iprop(box N f P ∧ ▷ (box_own_auth γ (●E (⟨b⟩ : BoolO)) ∗ if b then Q else True)) ⊢
        iprop(▷ ⌜b = true⌝) := by
    intro b
    refine (BI.and_intro (and_elim_l.trans hbox)
      (and_elim_r.trans (later_mono sep_elim_left))).trans ?_
    refine later_and.mpr.trans (later_mono ?_)
    exact (box_own_auth_agree_and γ true b none none).trans (pure_mono Eq.symm)
  -- Now the guard chain.
  unfold slice
  refine sep_elim_right.trans ?_
  rw [hex]
  refine (guard_weaken_helper_left (guards_true (↑N) (box N f P) 0)).trans ?_
  refine (guards_strengthen_exists_with_lhs (box N f P)
    (fun b : Bool => iprop(▷ ⌜b = true⌝)) _ (↑N) 0 hpr).trans ?_
  refine guard_weaken_helper_right ?_
  -- `leaf_by_sep_except0`
  refine Entails.trans ?_ (lguards_weaken_except0 _ iprop(▷ Q) 0 (↑N))
  refine intuitionistically_emp.mpr.trans (intuitionistically_mono ?_)
  iintro - H
  simp only [BIBase.laterN, Nat.repeat]
  icases H with ⟨%b, Hinner, >%hb⟩
  subst hb
  simp only [ite_true]
  icases Hinner with ⟨Hauth, HQ⟩
  imodintro
  isplitl [HQ]
  · iexact HQ
  · iintro HQ'
    iexists true
    simp only [ite_true]
    isplitl [Hauth HQ']
    · inext; iframe
    · inext; ipureintro; trivial

/-- `guarding.lib.boxes.slice_empty_many`.

Empty a whole family of slices at once. -/
theorem slice_empty_many {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    [DecidableEq SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {P : IProp GF} {N : Namespace}
    (Qs : M (IProp GF)) (HE : ↑N ⊆ E)
    (Hf : ∀ γ Q, get? Qs γ = some Q → get? f γ = some true) :
    iprop(∀ γ, ∀ Q, ⌜get? Qs γ = some Q⌝ -∗ slice N γ Q) ∗ (▷?q box N f P) ⊢
    |={E}=> ▷ ([∗map] _γ ↦ Q ∈ Qs, Q) ∗
      (▷?q box N ((Std.PartialMap.map (fun _ => false) Qs) ∪ f) P) := by
  revert Hf
  induction Qs using Iris.Std.LawfulFiniteMap.induction_on with
  | hemp =>
    intro _
    simp only [LawfulPartialMap.map_empty, LawfulPartialMap.union_empty_left,
      bigSepM_empty.to_eq, later_emp.to_eq]
    iintro ⟨-, Hbox⟩
    imodintro
    isplitl []
    · itrivial
    · itrivial
  | hins i T m hnone ih =>
    intro Htrue
    have Hne : ∀ (γ : SliceName) (Q : IProp GF), get? m γ = some Q → i ≠ γ := by
      intro γ Q hγ h
      rw [h, hγ] at hnone
      exact Option.some_ne_none Q hnone
    have Hm : ∀ (γ : SliceName) (Q : IProp GF), get? m γ = some Q → get? f γ = some true := by
      intro γ Q hγ
      exact Htrue γ Q (by rw [LawfulPartialMap.get?_insert_ne (Hne γ Q hγ)]; exact hγ)
    have Hfi : get? f i = some true := Htrue i T (LawfulPartialMap.get?_insert_eq rfl)
    have Hi : get? ((Std.PartialMap.map (fun _ => false) m) ∪ f) i = some true := by
      rw [LawfulPartialMap.get?_union, LawfulPartialMap.get?_map, hnone]
      simpa using Hfi
    simp only [LawfulPartialMap.map_insert, ← LawfulPartialMap.union_insert_left,
      (bigSepM_insert (Φ := fun _ (Q : IProp GF) => Q) hnone).to_eq, later_sep.to_eq]
    iintro ⟨#Hslices, Hbox⟩
    ihave #Hslices' : iprop(∀ γ, ∀ Q, ⌜get? m γ = some Q⌝ -∗ slice N γ Q) $$ [Hslices]
    · iintro %γ %Q %hγ
      ihave #S := Hslices $$ %γ %Q
        %(show get? (Std.PartialMap.insert m i T) γ = some Q by
            rw [LawfulPartialMap.get?_insert_ne (Hne γ Q hγ)]; exact hγ)
      iexact S
    imod (ih Hm) $$ [$Hslices' $Hbox] with ⟨Hmap, Hbox⟩
    ihave #Si := Hslices $$ %i %T %(LawfulPartialMap.get?_insert_eq (M := M) (k := i) rfl)
    imod slice_empty HE Hi $$ [$Si $Hbox] with ⟨HT, Hbox⟩
    imodintro
    iframe

/-- `guarding.lib.boxes.slice_fill_many`.

Fill a whole family of slices at once. -/
theorem slice_fill_many {M : Type _ → Type _} [LawfulFiniteMap M SliceName]
    [DecidableEq SliceName]
    {E : CoPset} {q : Bool} {f : M Bool} {P : IProp GF} {N : Namespace}
    (Qs : M (IProp GF)) (HE : ↑N ⊆ E)
    (Hf : ∀ γ Q, get? Qs γ = some Q → get? f γ = some false) :
    iprop(∀ γ, ∀ Q, ⌜get? Qs γ = some Q⌝ -∗ slice N γ Q) ∗
      ▷ ([∗map] _γ ↦ Q ∈ Qs, Q) ∗ (▷?q box N f P) ⊢
    |={E}=> (▷?q box N ((Std.PartialMap.map (fun _ => true) Qs) ∪ f) P) := by
  revert Hf
  induction Qs using Iris.Std.LawfulFiniteMap.induction_on with
  | hemp =>
    intro _
    simp only [LawfulPartialMap.map_empty, LawfulPartialMap.union_empty_left,
      bigSepM_empty.to_eq, later_emp.to_eq]
    iintro ⟨-, -, Hbox⟩
    imodintro
    itrivial
  | hins i T m hnone ih =>
    intro Htrue
    have Hne : ∀ (γ : SliceName) (Q : IProp GF), get? m γ = some Q → i ≠ γ := by
      intro γ Q hγ h
      rw [h, hγ] at hnone
      exact Option.some_ne_none Q hnone
    have Hm : ∀ (γ : SliceName) (Q : IProp GF), get? m γ = some Q → get? f γ = some false := by
      intro γ Q hγ
      exact Htrue γ Q (by rw [LawfulPartialMap.get?_insert_ne (Hne γ Q hγ)]; exact hγ)
    have Hfi : get? f i = some false := Htrue i T (LawfulPartialMap.get?_insert_eq rfl)
    have Hi : get? ((Std.PartialMap.map (fun _ => true) m) ∪ f) i = some false := by
      rw [LawfulPartialMap.get?_union, LawfulPartialMap.get?_map, hnone]
      simpa using Hfi
    simp only [LawfulPartialMap.map_insert, ← LawfulPartialMap.union_insert_left,
      (bigSepM_insert (Φ := fun _ (Q : IProp GF) => Q) hnone).to_eq, later_sep.to_eq]
    iintro ⟨#Hslices, ⟨HT, Hmap⟩, Hbox⟩
    ihave #Hslices' : iprop(∀ γ, ∀ Q, ⌜get? m γ = some Q⌝ -∗ slice N γ Q) $$ [Hslices]
    · iintro %γ %Q %hγ
      ihave #S := Hslices $$ %γ %Q
        %(show get? (Std.PartialMap.insert m i T) γ = some Q by
            rw [LawfulPartialMap.get?_insert_ne (Hne γ Q hγ)]; exact hγ)
      iexact S
    imod (ih Hm) $$ [$Hslices' $Hmap $Hbox] with Hbox
    ihave #Si := Hslices $$ %i %T %(LawfulPartialMap.get?_insert_eq (M := M) (k := i) rfl)
    imod slice_fill HE Hi $$ [$Si $HT $Hbox] with Hbox
    imodintro
    itrivial

end Boxes

end VerusBelt.Guarding.Lib
