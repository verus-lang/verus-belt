/-
Port of `src/guarding/lib/cancellable.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Laws
public import VerusBelt.Guarding.Internal.NaInvariantsFork

@[expose] public section

/-!
# `guarding.lib.cancellable` — externally cancellable invariants

An *externally cancellable* invariant `external_inv γ N P` is an ordinary Iris invariant
whose contents are `P ∨ Active γ`, where `Active γ = own γ (Excl ())` is an exclusive
token. Holding `Active γ` lets you *cancel* the invariant: open it, observe that the
`Active γ` disjunct is impossible (two copies of an exclusive token), and walk away with
`▷ P`.

The key non-trivial feature is `external_inv_acc_strong` / `external_na_inv_acc_strong`:
the cancellation token need not be held directly — it suffices to hold a *guard*
`G &&{F}&&> Active γ`, which is what makes these invariants compose with Leaf's guarding
modality.

## Port notes

* Rocq's `inG Σ (exclR unitO)` becomes `ElemG GF EcInvF` with
  `EcInvF := constOF (Excl Unit)`; `ecInv_logicΣ` / `subG_ecInv_logicΣ` have no
  counterpart (iris-lean replaces functor lists with `ElemG` instance synthesis).
* `external_inv_proper` / `external_na_inv_proper` are stated in Rocq as
  `Proper ((≡) ==> (≡)) …`. iris-lean's OFEs are Leibniz, so that statement is vacuous
  (`≡` *is* `=`). They are restated here as the genuinely informative `NonExpansive`
  instances, which is what `solve_proper` actually establishes.
* The non-atomic half of the file uses the *forked* non-atomic invariants from
  `VerusBelt.Guarding.Internal.NaInvariantsFork`, where the mask side condition on
  `naInv_acc` is `↑nainvN ⊆ E` rather than `↑N ⊆ E`.
* Rocq's `leaf_open "gu" with "g" as "[pt back]"` is sugar for `guards_open` /
  `guards_open_later`; it is inlined here as a direct appeal to those lemmas.
* Rocq's `Local Lemma copset_diff_union (su : E ⊆ E') : E' = E ∪ (E' ∖ E)` is
  `Iris.Std.LawfulSet.subset_union_diff`, with the equation oriented the other way.
-/

namespace VerusBelt.Guarding.Lib

open Iris Iris.BI OFE
open VerusBelt.Guarding
open VerusBelt.Guarding.Internal

section CancellableInvariants

local stepindex Nat

/-- The functor behind `cancellable.ecInv_exclG`: Rocq's `exclR unitO`. -/
abbrev EcInvF : COFE.OFunctorPre := constOF (Excl Unit)

/-- `cancellable.ecInv_logicG`.

```coq
Class ecInv_logicG Σ := { ecInv_exclG : inG Σ (exclR unitO) }.
```
-/
class EcInvLogicG (GF : BundledGFunctors) where
  ecInv_exclG : ElemG GF EcInvF

attribute [reducible, instance] EcInvLogicG.ecInv_exclG

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [EcInvLogicG GF]

local bi (IProp GF)

/-- `cancellable.Active`: the exclusive "this invariant is still live" token.

```coq
Definition Active (γ: gname) : iProp Σ := own γ (Excl ()).
```
-/
def Active (γ : GName) : IProp GF := iOwn (F := EcInvF) γ (Excl.excl ())

/-- `cancellable.external_inv`.

```coq
Definition external_inv γ N P : iProp Σ := inv N (P ∨ Active γ).
```
-/
def external_inv (γ : GName) (N : Namespace) (P : IProp GF) : IProp GF :=
  Iris.inv N iprop(P ∨ Active γ)

/-- `cancellable.external_inv_proper`, as non-expansiveness.

The Rocq statement `Proper ((≡) ==> (≡)) (external_inv γ N)` is vacuous in Lean (OFE
equivalence on `IProp GF` *is* `Eq`); this is the informative restatement. -/
instance external_inv_ne (γ : GName) (N : Namespace) :
    NonExpansive (external_inv (GF := GF) γ N) where
  ne _ _ _ h := (Iris.inv_ne N).ne (or_ne.ne h .rfl)

/-- `Active γ` is timeless: it is `own` of a discrete resource. Needed for the
`▷ (P ∨ Active γ)` case splits in the accessors (Rocq gets it from `apply _`). -/
instance active_timeless (γ : GName) : BI.Timeless (Active (GF := GF) γ) := by
  unfold Active; infer_instance

/-- `cancellable.new_active` (a `Local Lemma`): allocate a fresh cancellation token. -/
theorem new_active : ⊢ |==> ∃ γ : GName, Active (GF := GF) γ := by
  unfold Active
  exact Iris.iOwn_alloc (F := EcInvF) (Excl.excl ()) trivial

/-- `cancellable.active_active_false` (a `Local Lemma`): the token is exclusive. -/
theorem active_active_false (γ : GName) :
    iprop(Active (GF := GF) γ ∗ Active γ) ⊢ (iprop(False) : IProp GF) := by
  unfold Active
  exact Iris.iOwn_cmraValid_op.trans
    (internalCmraValid_discrete.mp.trans (pure_false ORA.not_valid_excl_op_left).mp)

/-- `cancellable.external_inv_alloc`.

```coq
Lemma external_inv_alloc N E P : ▷ P ={E}=∗ ∃ γ, external_inv γ N P ∗ Active γ.
```
-/
theorem external_inv_alloc (N : Namespace) (E : CoPset) (P : IProp GF) :
    ⊢ iprop(▷ P ={E}=∗ ∃ γ : GName, external_inv γ N P ∗ Active γ) := by
  unfold external_inv
  iintro HP
  imod new_active with ⟨%γ, Ha⟩
  imod Iris.inv_alloc N E iprop(P ∨ Active γ) $$ [HP] with Hx
  · inext; ileft; iexact HP
  imodintro
  iexists γ
  isplitl [Hx]
  · iexact Hx
  · iexact Ha

/-- `cancellable.pers_external_inv`. -/
instance pers_external_inv (γ : GName) (N : Namespace) (P : IProp GF) :
    Persistent (external_inv γ N P) := by
  unfold external_inv; infer_instance

/-- `cancellable.external_inv_acc_strong`.

```coq
Lemma external_inv_acc_strong γ N P G F E :
  (↑N ## F) → (↑N ∪ F ⊆ E) →
  external_inv γ N P ∗ (G &&{F}&&> Active γ) ∗ G ={E, E ∖ ↑N}=∗
    G ∗ (▷ P) ∗ (∀ E', (▷ (P ∨ Active γ)) ={E', ↑N ∪ E'}=∗ True).
```
-/
theorem external_inv_acc_strong (γ : GName) (N : Namespace) (P G : IProp GF) (F E : CoPset)
    (hdisj : (↑N : CoPset) ## F) (hsub : (↑N : CoPset) ∪ F ⊆ E) :
    ⊢ iprop(external_inv γ N P ∗ (G &&{F}&&> Active γ) ∗ G ={E, E \ ↑N}=∗
      G ∗ ▷ P ∗ (∀ E' : CoPset, ▷ (P ∨ Active γ) ={E', ↑N ∪ E'}=∗ True)) := by
  have hNE : (↑N : CoPset) ⊆ E := fun x hx =>
    hsub x (Iris.Std.LawfulSet.mem_union.mpr (Or.inl hx))
  have hFE : F ⊆ (E \ ↑N : CoPset) := fun x hx =>
    Iris.Std.LawfulSet.mem_diff.mpr
      ⟨hsub x (Iris.Std.LawfulSet.mem_union.mpr (Or.inr hx)), fun h => hdisj x ⟨h, hx⟩⟩
  unfold external_inv
  iintro ⟨#ei, #gu, g⟩
  imod Iris.inv_acc_strong hNE $$ ei with ⟨Hcontent, back⟩
  icases Hcontent with (HP | >Ha)
  · imodintro
    isplitl [g]
    · iexact g
    · isplitl [HP]
      · iexact HP
      · iexact back
  · iapply fupd_mask_mono hFE
    imod guards_open G (Active γ) F F Iris.Std.LawfulSet.subset_refl $$ gu g with ⟨Ha2, -⟩
    iexfalso
    iapply active_active_false γ
    isplitl [Ha]
    · iexact Ha
    · iexact Ha2

/-- `cancellable.external_inv_cancel`.

```coq
Lemma external_inv_cancel γ N P E :
  (↑N ⊆ E) → external_inv γ N P ∗ Active γ ={E}=∗ ▷ P.
```
-/
theorem external_inv_cancel (γ : GName) (N : Namespace) (P : IProp GF) (E : CoPset)
    (hsub : (↑N : CoPset) ⊆ E) :
    ⊢ iprop(external_inv γ N P ∗ Active γ ={E}=∗ ▷ P) := by
  have hdisj : (↑N : CoPset) ## (∅ : CoPset) := Iris.Std.LawfulSet.disjoint_empty_right
  have hsub' : (↑N : CoPset) ∪ ∅ ⊆ E := by
    intro x hx
    exact (Iris.Std.LawfulSet.mem_union.mp hx).elim (hsub x)
      (fun h => absurd h Iris.Std.LawfulSet.mem_empty)
  iintro ⟨#ei, Ha⟩
  imod external_inv_acc_strong γ N P (Active γ) ∅ E hdisj hsub' $$ [ei Ha] with
    ⟨Ha2, HP, back⟩
  · isplitl []
    · iexact ei
    · isplitl []
      · iapply guards_refl ∅ (Active γ) 0
      · iexact Ha
  ispecialize back $$ %(E \ (↑N : CoPset))
  rw [Iris.Std.LawfulSet.subset_union_diff hsub]
  ihave Hret : iprop(▷ (P ∨ Active γ)) $$ [Ha2]
  · inext; iright; iexact Ha2
  imod back $$ Hret with -
  imodintro
  iexact HP

/-! ## The non-atomic variant

From here on the *forked* non-atomic invariants of
`VerusBelt.Guarding.Internal.NaInvariantsFork` are in play, so the mask side conditions
mention `nainvN` rather than `N`. -/

section Na

variable [Iris.NaInvG GF]

/-- `cancellable.external_na_inv`.

```coq
Definition external_na_inv γ p N P : iProp Σ := na_inv p N (P ∨ Active γ).
```

Uses the *forked* `naInv` (see `VerusBelt.Guarding.Internal.NaInvariantsFork`). -/
def external_na_inv (γ : GName) (p : Iris.NaInvPoolName) (N : Namespace) (P : IProp GF) :
    IProp GF :=
  Internal.naInv p N iprop(P ∨ Active γ)

/-- `cancellable.external_na_inv_proper`, as non-expansiveness. See `external_inv_ne`. -/
instance external_na_inv_ne (γ : GName) (p : Iris.NaInvPoolName) (N : Namespace) :
    NonExpansive (external_na_inv (GF := GF) γ p N) where
  ne _ _ _ h := (Internal.instNonExpansive_naInv p N).ne (or_ne.ne h .rfl)

/-- `cancellable.external_inv_na_alloc`.

```coq
Lemma external_inv_na_alloc p N E P : ▷ P ={E}=∗ ∃ γ, external_na_inv γ p N P ∗ Active γ.
```
-/
theorem external_inv_na_alloc (p : Iris.NaInvPoolName) (N : Namespace) (E : CoPset)
    (P : IProp GF) :
    ⊢ iprop(▷ P ={E}=∗ ∃ γ : GName, external_na_inv γ p N P ∗ Active γ) := by
  unfold external_na_inv
  iintro HP
  imod new_active with ⟨%γ, Ha⟩
  imod Internal.naInv_alloc (p := p) (E := E) (N := N) (P := iprop(P ∨ Active γ))
    $$ [HP] with Hx
  · inext; ileft; iexact HP
  imodintro
  iexists γ
  isplitl [Hx]
  · iexact Hx
  · iexact Ha

/-- `cancellable.pers_external_na_inv`. -/
instance pers_external_na_inv (γ : GName) (p : Iris.NaInvPoolName) (N : Namespace)
    (P : IProp GF) : Persistent (external_na_inv γ p N P) := by
  unfold external_na_inv; infer_instance

/-- `cancellable.external_na_inv_acc_strong`.

```coq
Lemma external_na_inv_acc_strong γ p N P G F E1 E2 :
  (↑nainvN ∪ F ⊆ E1) → (↑N ⊆ E2) →
  external_na_inv γ p N P -∗ (G &&{F}&&> Active γ) -∗ G -∗ na_own p E2 ={E1}=∗
    na_own p (E2 ∖ ↑N) ∗
    G ∗ (▷ P) ∗ (∀ E', (▷ (P ∨ Active γ)) ∗ na_own p E' ={E1}=∗ na_own p (E' ∪ ↑N)).
```
-/
theorem external_na_inv_acc_strong (γ : GName) (p : Iris.NaInvPoolName) (N : Namespace)
    (P G : IProp GF) (F E1 E2 : CoPset)
    (hsub : (↑nainvN : CoPset) ∪ F ⊆ E1) (hsub2 : (↑N : CoPset) ⊆ E2) :
    ⊢ iprop(external_na_inv γ p N P -∗ (G &&{F}&&> Active γ) -∗ G -∗ naOwn p E2 ={E1}=∗
      naOwn p (E2 \ ↑N) ∗ G ∗ ▷ P ∗
      (∀ E' : CoPset, ▷ (P ∨ Active γ) ∗ naOwn p E' ={E1}=∗ naOwn p (E' ∪ ↑N))) := by
  have hNE : (↑nainvN : CoPset) ⊆ E1 := fun x hx =>
    hsub x (Iris.Std.LawfulSet.mem_union.mpr (Or.inl hx))
  have hFE : F ⊆ E1 := fun x hx =>
    hsub x (Iris.Std.LawfulSet.mem_union.mpr (Or.inr hx))
  unfold external_na_inv
  iintro #ei #gu g HNa
  icases (na_own_union (p := p) (E1 := (↑N : CoPset)) (E2 := (E2 \ ↑N : CoPset))
    Iris.Std.LawfulSet.disjoint_diff_right).mp $$ [HNa] with ⟨HNa1, HNa2⟩
  · rw [Iris.Std.LawfulSet.subset_union_diff hsub2]
    iexact HNa
  imod Internal.naInv_acc hNE (Iris.Std.LawfulSet.subset_refl (s := (↑N : CoPset)))
    $$ ei HNa1 with ⟨Hcontent, HNaEmp, back⟩
  icases Hcontent with (HP | >Ha)
  · imodintro
    isplitl [HNa2]
    · iexact HNa2
    · isplitl [g]
      · iexact g
      · isplitl [HP]
        · iexact HP
        · iintro %E' ⟨HPor, HNa'⟩
          imod back $$ [HPor HNaEmp] with HB
          · isplitl [HPor]
            · iexact HPor
            · iexact HNaEmp
          imodintro
          ihave #hdisj2 : (iprop(⌜(E' : CoPset) ## (↑N : CoPset)⌝) : IProp GF) $$ [HNa' HB]
          · iapply na_own_disjoint $$ HNa' HB
          icases hdisj2 with %hdisj2
          iapply (na_own_union hdisj2).mpr
          isplitl [HNa']
          · iexact HNa'
          · iexact HB
  · iapply fupd_mask_mono hFE
    imod guards_open G (Active γ) F F Iris.Std.LawfulSet.subset_refl $$ gu g with ⟨Ha2, -⟩
    iexfalso
    iapply active_active_false γ
    isplitl [Ha]
    · iexact Ha
    · iexact Ha2

/-- `cancellable.external_na_inv_cancel`.

```coq
Lemma external_na_inv_cancel γ p N P E1 E2 :
  (↑nainvN ⊆ E1) → (↑N ⊆ E2) →
  external_na_inv γ p N P -∗ Active γ -∗ na_own p E2 ={E1}=∗ (▷ P) ∗ na_own p E2.
```
-/
theorem external_na_inv_cancel (γ : GName) (p : Iris.NaInvPoolName) (N : Namespace)
    (P : IProp GF) (E1 E2 : CoPset)
    (hsub : (↑nainvN : CoPset) ⊆ E1) (hsub2 : (↑N : CoPset) ⊆ E2) :
    ⊢ iprop(external_na_inv γ p N P -∗ Active γ -∗ naOwn p E2 ={E1}=∗ ▷ P ∗ naOwn p E2) := by
  have hsub' : (↑nainvN : CoPset) ∪ ∅ ⊆ E1 := by
    intro x hx
    exact (Iris.Std.LawfulSet.mem_union.mp hx).elim (hsub x)
      (fun h => absurd h Iris.Std.LawfulSet.mem_empty)
  have hNE : ((E2 \ ↑N : CoPset) ∪ (↑N : CoPset)) = E2 := by
    refine Eq.trans ?_ (Iris.Std.LawfulSet.subset_union_diff hsub2)
    exact Iris.Std.LawfulSet.union_comm
  iintro #ei Ha HNa
  imod external_na_inv_acc_strong γ p N P (Active γ) ∅ E1 E2 hsub' hsub2
    $$ ei [] Ha HNa with ⟨HNa2, Ha2, HP, back⟩
  · iapply guards_refl ∅ (Active γ) 0
  ispecialize back $$ %(E2 \ (↑N : CoPset))
  rw [hNE]
  ihave Hret : iprop(▷ (P ∨ Active γ) ∗ naOwn p (E2 \ ↑N)) $$ [Ha2 HNa2]
  · isplitl [Ha2]
    · inext; iright; iexact Ha2
    · iexact HNa2
  imod back $$ Hret with HNa3
  imodintro
  isplitl [HP]
  · iexact HP
  · iexact HNa3

end Na

end CancellableInvariants

section CancellableInvariantsLc

local stepindex Nat

variable {GF : BundledGFunctors} [InvGS GF] [EcInvLogicG GF] [Iris.NaInvG GF]

local bi (IProp GF)

omit [EcInvLogicG GF] [Iris.NaInvG GF] in
/-- `cancellable.lc_fupd_elim_laterN` (a `Local Lemma`):
`£ n -∗ (▷^n P) -∗ |={E}=> P`. -/
theorem lc_fupd_elim_laterN (E : CoPset) (P : IProp GF) :
    ∀ n : Nat, ⊢ iprop(£ n -∗ ▷^[n] P ={E}=∗ P) := by
  intro n
  induction n with
  | zero =>
    simp only [BIBase.laterN, Nat.repeat]
    iintro Hc HP
    iapply fupd_intro
    iexact HP
  | succ n ih =>
    iintro Hc HP
    icases (lc_split (PROP := IProp GF) (n := n) (m := 1)).mp $$ [Hc] with ⟨Hc1, Hc2⟩
    · iexact Hc
    imod lc_fupd_elim_later $$ Hc2 HP with HP'
    imod ih $$ Hc1 HP' with HP''
    iapply fupd_intro
    iexact HP''

/-- `cancellable.external_na_inv_acc_strong_later`.

```coq
Lemma external_na_inv_acc_strong_later γ p N P G F E1 E2 n :
  (↑nainvN ∪ F ⊆ E1) → (↑N ⊆ E2) →
  £n -∗ external_na_inv γ p N P -∗ (G &&{F;n}&&> Active γ) -∗ G -∗ na_own p E2 ={E1}=∗
    na_own p (E2 ∖ ↑N) ∗
    G ∗ (▷ P) ∗ (∀ E', (▷ (P ∨ Active γ)) ∗ na_own p E' ={E1}=∗ na_own p (E' ∪ ↑N)).
```
-/
theorem external_na_inv_acc_strong_later (γ : GName) (p : Iris.NaInvPoolName) (N : Namespace)
    (P G : IProp GF) (F E1 E2 : CoPset) (n : Nat)
    (hsub : (↑nainvN : CoPset) ∪ F ⊆ E1) (hsub2 : (↑N : CoPset) ⊆ E2) :
    ⊢ iprop(£ n -∗ external_na_inv γ p N P -∗ (G &&{F; n}&&> Active γ) -∗ G -∗
      naOwn p E2 ={E1}=∗
      naOwn p (E2 \ ↑N) ∗ G ∗ ▷ P ∗
      (∀ E' : CoPset, ▷ (P ∨ Active γ) ∗ naOwn p E' ={E1}=∗ naOwn p (E' ∪ ↑N))) := by
  have hNE : (↑nainvN : CoPset) ⊆ E1 := fun x hx =>
    hsub x (Iris.Std.LawfulSet.mem_union.mpr (Or.inl hx))
  have hFE : F ⊆ E1 := fun x hx =>
    hsub x (Iris.Std.LawfulSet.mem_union.mpr (Or.inr hx))
  unfold external_na_inv
  iintro Hcr #ei #gu g HNa
  icases (na_own_union (p := p) (E1 := (↑N : CoPset)) (E2 := (E2 \ ↑N : CoPset))
    Iris.Std.LawfulSet.disjoint_diff_right).mp $$ [HNa] with ⟨HNa1, HNa2⟩
  · rw [Iris.Std.LawfulSet.subset_union_diff hsub2]
    iexact HNa
  imod Internal.naInv_acc hNE (Iris.Std.LawfulSet.subset_refl (s := (↑N : CoPset)))
    $$ ei HNa1 with ⟨Hcontent, HNaEmp, back⟩
  icases Hcontent with (HP | >Ha)
  · imodintro
    isplitl [HNa2]
    · iexact HNa2
    · isplitl [g]
      · iexact g
      · isplitl [HP]
        · iexact HP
        · iintro %E' ⟨HPor, HNa'⟩
          imod back $$ [HPor HNaEmp] with HB
          · isplitl [HPor]
            · iexact HPor
            · iexact HNaEmp
          imodintro
          ihave #hdisj2 : (iprop(⌜(E' : CoPset) ## (↑N : CoPset)⌝) : IProp GF) $$ [HNa' HB]
          · iapply na_own_disjoint $$ HNa' HB
          icases hdisj2 with %hdisj2
          iapply (na_own_union hdisj2).mpr
          isplitl [HNa']
          · iexact HNa'
          · iexact HB
  · iapply fupd_mask_mono hFE
    imod guards_open_later G (Active γ) F F n Iris.Std.LawfulSet.subset_refl
      $$ gu g with Hlat
    imod lc_fupd_elim_laterN (F \ F)
      iprop(|={F \ F}=> (Active γ ∗ (Active γ ={F \ F, F}=∗ G))) n
      $$ Hcr Hlat with Hopen
    imod Hopen with ⟨Ha2, -⟩
    iexfalso
    iapply active_active_false γ
    isplitl [Ha]
    · iexact Ha
    · iexact Ha2

end CancellableInvariantsLc

end VerusBelt.Guarding.Lib
