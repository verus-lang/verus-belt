/-
Port of `src/lambda_verus/lifetime/lifetime_internals/augment_outlives.v` from the
VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.augment_outlives` — weakening the `outlives` relation

Adding new pairs to the `outlives` set (i.e. *strengthening* the constraints that the
invariant has to maintain) is sound as long as the new set is still consistent with the
set of dead lifetimes and mentions only known lifetimes.  This file pushes that
observation through `outlivesConsistent`, `mapWf`, `futureVs`, `innerInv` and
`outerInv`.
-/

namespace VerusBelt.Lifetime.Internals

-- As in `Inv.lean`: `slice`/`box` are the guarding-based fork, not the upstream ones.
open Iris hiding box slice
open Iris.BI Iris.Std OFE
open Iris.BI.BigSepM Iris.BI.BigSepS
open VerusBelt.Guarding.Lib (slice box)

/-- `lifetime_internals.augment_outlives.outlives_consistent_mono`. -/
theorem outlives_consistent_mono (dead : LtAtomSet) (outlives outlives' : OutlivesSet)
    (hsub : outlives ⊆ outlives') (hoc : outlivesConsistent dead outlives') :
    outlivesConsistent dead outlives :=
  fun o ho => hoc o (hsub o ho)

/-- `lifetime_internals.augment_outlives.map_wf_augment_outlives`. -/
theorem map_wf_augment_outlives (alive dead blocked : LtAtomSet)
    (outlives outlives' : OutlivesSet) (mbs : GmapBorState)
    (ho : ∀ o : LtAtomSet × LtAtom, o ∈ outlives' →
      o.1 ⊆ alive ∪ dead ∧ o.2 ∈ alive ∪ dead)
    (hsub : outlives ⊆ outlives')
    (hwf : mapWf alive dead blocked outlives mbs) :
    mapWf alive dead blocked outlives' mbs := by
  obtain ⟨h1, h2, h3, hf1, hf2, _⟩ := hwf
  refine ⟨h1, h2, h3, ?_, hf2, ho⟩
  intro sn bs hsn
  have hf := hf1 sn bs hsn
  cases bs with
  | Borrow al de => exact hf
  | Unborrow bl al de =>
    exact ⟨hf.1, hf.2.1, fun a ha => hsub _ (hf.2.2.1 a ha), hf.2.2.2⟩

section FullBorrows

local stepindex Nat

variable {GF : BundledGFunctors} [LlftLogicGS GF] {hlc : HasLC} [InvGS_gen hlc GF]
  [Iris.BoxG GF]
variable (γ γo γd : GName)

local bi (IProp GF)

omit [Iris.BoxG GF] in
/-- `lifetime_internals.augment_outlives.future_vs_augment_outlives`. -/
theorem future_vs_augment_outlives (alive dead : LtAtomSet)
    (outlives outlives' : OutlivesSet) (mbs : GmapBorState)
    (mprops : GmapOf (IProp GF)) (hc : outlives ⊆ outlives') :
    futureVs γ alive dead outlives mbs mprops ⊢
      futureVs γ alive dead outlives' mbs mprops := by
  revert dead
  refine set_ind_strong
    (fun alive => ∀ dead, futureVs γ alive dead outlives mbs mprops ⊢
      futureVs γ alive dead outlives' mbs mprops) ?_ alive
  intro X IH dead
  rw [(future_vs_def γ X dead outlives mbs mprops).to_eq,
    (future_vs_def γ X dead outlives' mbs mprops).to_eq]
  iintro Hvs %k %hpure #Dead
  have hpure' : k ∈ X ∧ outlivesConsistent (dead ∪ {k}) outlives :=
    ⟨hpure.1, outlives_consistent_mono _ _ _ hc hpure.2⟩
  ihave Hvs2 := Hvs $$ %k %hpure' Dead
  isplit
  · iintro %hns
    icases Hvs2 with ⟨HvsL, -⟩
    iapply (IH k hpure.1 (dead ∪ {k}))
    ihave R := HvsL $$ %hns
    iexact R
  · iintro inval
    icases Hvs2 with ⟨-, HvsR⟩
    imod HvsR $$ inval with ⟨reval, Hvs3⟩
    imodintro
    iframe reval
    iapply (IH k hpure.1 (dead ∪ {k}))
    iexact Hvs3

/-- `lifetime_internals.augment_outlives.inner_augment_outlives`. -/
theorem inner_augment_outlives (alive dead blocked : LtAtomSet)
    (outlives outlives' : OutlivesSet)
    (ho : ∀ o : LtAtomSet × LtAtom, o ∈ outlives' →
      o.1 ⊆ alive ∪ dead ∧ o.2 ∈ alive ∪ dead)
    (hsub : outlives ⊆ outlives')
    (hc : outlivesConsistent dead outlives') :
    (▷ innerInv γ γo alive dead blocked) ∗ Outlives γo outlives
      ={(∅ : CoPset)}=∗ ((▷ innerInv γ γo alive dead blocked)
        ∗ Outlives γo outlives') := by
  haveI : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) := fun m => by
    unfold AuthBorState iOwnLt; infer_instance
  haveI : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) := fun d => by
    unfold ModuloDead iOwnLt; infer_instance
  haveI : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) := fun o => by
    unfold Outlives; infer_instance
  iintro ⟨Inv, Ol⟩
  iunfold innerInv at Inv
  icases Inv with ⟨%mbs, %mprops, %Ptotal, %olv, >auth, >Modulo, box, vs, >%pures,
    slices, >ol2⟩
  icases (BI.persistent_entails_right (outlives_agree γo olv outlives)) $$ [$ol2 $Ol]
    with ⟨%heq, ol3, Ol2⟩
  have hsub' : olv ⊆ outlives' := by rw [heq]; exact hsub
  imod (wand_entails (outlives_update γo olv outlives outlives')) $$ [$ol3 $Ol2]
    with ⟨ol4, Ol3⟩
  ihave vs2 := (later_mono (future_vs_augment_outlives γ alive dead olv outlives' mbs
    mprops hsub')) $$ vs
  imodintro
  iframe Ol3
  unfold innerInv
  iexists mbs, mprops, Ptotal, outlives'
  inext
  iframe auth Modulo box vs2 slices ol4
  ipureintro
  exact ⟨pures.1, map_wf_augment_outlives alive dead blocked olv outlives' mbs ho hsub'
    pures.2.1, hc⟩

/-- `lifetime_internals.augment_outlives.outer_augment_outlives`. -/
theorem outer_augment_outlives (alive dead blocked : LtAtomSet)
    (outlives outlives' : OutlivesSet)
    (howf : ∀ o : LtAtomSet × LtAtom, o ∈ outlives' →
      o.1 ⊆ alive ∪ dead ∧ o.2 ∈ alive ∪ dead)
    (hosub : outlives ⊆ outlives')
    (hc : outlivesConsistent dead outlives') :
    Delayed γd none ∗ (▷ outerInv γ γo γd alive dead blocked) ∗ Outlives γo outlives ⊢
      |={(↑Nbox : CoPset)}=> (Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked) ∗ Outlives γo outlives') := by
  haveI : ∀ o, BI.Timeless (Delayed (GF := GF) γd o) := fun o => by
    unfold Delayed; infer_instance
  iintro ⟨Dl, Inv, H⟩
  iunfold outerInv at Inv
  icases Inv with ⟨%opt_k, >D, Inv2⟩
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D $Dl]
    with ⟨%heq, D2, Dl2⟩
  subst heq
  have hinner : (▷ innerInv γ γo alive dead blocked) ∗ Outlives γo outlives ⊢
      |={(↑Nbox : CoPset)}=> ((▷ innerInv γ γo alive dead blocked)
        ∗ Outlives γo outlives') :=
    (wand_entails (inner_augment_outlives γ γo alive dead blocked outlives outlives'
      howf hosub hc)).trans (fupd_mask_mono Iris.Std.LawfulSet.empty_subset)
  imod hinner $$ [$Inv2 $H] with ⟨Inv3, H2⟩
  imodintro
  iframe Dl2 H2
  unfold outerInv
  iexists (none : Option (LtAtom × LtAtomSet))
  iframe D2 Inv3

end FullBorrows

end VerusBelt.Lifetime.Internals
