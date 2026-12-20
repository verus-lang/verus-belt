/-
Port of `src/lambda_verus/lifetime/lifetime_internals/unnest.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Lifetime.Internals.Reborrow
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.unnest` — collapsing a borrow of a borrow

`inner_unnest` turns a borrow `&al' (&al P)` into a single borrow `&(al ∪ al') P`: the
outer slice `sn'`, whose content is the inner borrow's `OwnBorState`, is deleted and the
inner borrow is reborrowed at the union of the two lifetimes.

The future-view-shift obligations split into two steps:

* `llfb_fb_vs_for_delete_already_dead` — deleting a borrow-state entry that is already
  permanently dead (`al` intersects `dead`) from the chain of view shifts;
* `llfb_fb_vs_for_unnest` — deleting the outer entry `sn'`, using the inner
  `OwnBorState` to satisfy the invalidation obligation once `al'` dies.

## Porting notes

* `modulo_dead_pers` is a Rocq `Local Instance`; it is already available as
  `Ra.pers_modulo_dead2` and is therefore not re-declared.
* `llfb_fb_vs_for_reborrow`'s Rocq invocation passes `γ γo γd` explicitly because they
  are Rocq `Context` variables; in Lean only `γ` is an argument of `futureVs`.
* As in `Reborrow.lean`, `▷ innerInv` is opened and re-closed through the local
  entailments `hopen` / `hclose` (iris-lean has no `into_exist_later` instance), and the
  `▷?true` forms of the boxes interface are pinned by type-ascribed `have`s.
* Rocq's two `Unshelve`d side goals of the `llfb_fb_vs_for_reborrow` application
  (`al' ⊆ alive ∪ dead` and `delete sn' mbs !! sn = Some (Borrow al dd)`) are supplied
  directly at the call site.

## Status

All five declarations are closed, with no `sorry`.  `set_lemma1` and
`llfb_fb_vs_for_delete_already_dead` are free of `sorryAx`; `llfb_fb_vs_for_unnest`,
`inner_unnest` and `outer_unnest` transitively depend on the `sorry`ed `Ra.lean`
borrow-state lemmas and on `Inv.inner_fake`.
-/

namespace VerusBelt.Lifetime.Internals

-- `Iris.box` / `Iris.slice` are the *upstream* boxes; this file needs the
-- guarding-based fork from `VerusBelt.Guarding.Lib`, so the upstream names are hidden.
open Iris hiding box slice
open Iris.BI Iris.Std OFE
open Iris.BI.BigSepM Iris.BI.BigSepS
open VerusBelt.Guarding.Lib (slice box)

section FullBorrows

local stepindex Nat

variable {GF : BundledGFunctors} [LlftLogicGS GF] {hlc : HasLC} [InvGS_gen hlc GF]
  [Iris.BoxG GF]
variable (γ γo γd : GName)

local bi (IProp GF)

/-! ## Pure set-theoretic helper -/

/-- `lifetime_internals.unnest.set_lemma1`. -/
theorem set_lemma1 (x y z w : LtAtomSet) (hsub : x ∪ y ⊆ z ∪ w) (hdisj : x ## w) :
    x ⊆ z := by
  intro a ha
  rcases LawfulSet.mem_union.mp (hsub a (LawfulSet.mem_union.mpr (Or.inl ha)))
    with h | h
  · exact h
  · exact absurd (hdisj a ⟨ha, h⟩) not_false

/-! ## Deleting entries from the chain of future view shifts -/

omit [Iris.BoxG GF] in
/-- `lifetime_internals.unnest.llfb_fb_vs_for_delete_already_dead`.

A borrow state that is already permanently dead contributes nothing to the chain of
future view shifts, so it may be deleted. -/
theorem llfb_fb_vs_for_delete_already_dead (alive dead : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (sn : SliceName) (al dd : LtAtomSet)
    (hdisj : alive ## dead) (hdead : ¬(al ## dead))
    (hmbssn : bsGet mbs sn = some (Borrow al dd)) :
    futureVs γ alive dead outlives mbs mprops ⊢
      futureVs γ alive dead outlives (bsDelete mbs sn) (mpDelete mprops sn) := by
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, X ## d → ¬(al ## d) →
      (futureVs γ X d outlives mbs mprops ⊢
        futureVs γ X d outlives (bsDelete mbs sn) (mpDelete mprops sn)))
    ?_ alive dead hdisj hdead
  intro my_alive IH my_dead hdisj hdead
  have hdd2 : ∀ k : LtAtom, ¬(al ## (my_dead ∪ {k})) :=
    fun _ hd => hdead (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left hd)
  have hdisj2 : ∀ k : LtAtom, (my_alive \ {k}) ## (my_dead ∪ {k}) := by
    intro k x ⟨hx1, hx2⟩
    obtain ⟨hxa, hxk⟩ := LawfulSet.mem_diff.mp hx1
    rcases LawfulSet.mem_union.mp hx2 with h | h
    · exact hdisj x ⟨hxa, h⟩
    · exact hxk h
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives (bsDelete mbs sn) (mpDelete mprops sn)).to_eq]
  iintro Hvs %k %hpure #Dead
  isplit
  · iintro %hns
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨Hv, -⟩
    ihave Hv2 := Hv $$ %hns
    iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hdd2 k)) $$ Hv2
  · iintro inval
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨-, Hv⟩
    ihave inval2 := (full_borrows_invalidated_via_delete_false my_alive my_dead k sn
      mbs mprops (Borrow al dd) hmbssn (by
        simp only [invalidated]
        exact decide_eq_false fun h =>
          hdead (LawfulSet.disjoint_subset_left h.1 hdisj))) $$ inval
    imod Hv $$ inval2 with ⟨reval, vs⟩
    imodintro
    isplitl [reval]
    · iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
        (Borrow al dd) hmbssn) $$ reval
    · iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hdd2 k)) $$ vs

omit [Iris.BoxG GF] in
/-- `lifetime_internals.unnest.llfb_fb_vs_for_unnest`. -/
theorem llfb_fb_vs_for_unnest (alive dead : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (sn sn' : SliceName)
    (al al' dd dd' : LtAtomSet)
    (hmbssn' : bsGet mbs sn' = some (Borrow al' dd'))
    (hdisj : alive ## dead) (hdd : ¬(dd ## dead)) (hal' : al' ⊆ alive)
    (hswell : swellSet al') :
    futureVs γ alive dead outlives mbs mprops
        ∗ (∀ d : LtAtom, ⌜d ∈ dead⌝ -∗ ModuloDeadPers γ d)
        ∗ OwnBorState γ sn (Borrow al al')
        ∗ ▷ (mpGet mprops sn' ≡ some (OwnBorState γ sn (Borrow al dd))) ⊢
      futureVs γ alive dead outlives (bsDelete mbs sn') (mpDelete mprops sn') := by
  -- Note: the Rocq script runs `iMod (update_bor_state_borrow_fix_dead …)` *before*
  -- introducing `inval`; here the two steps are swapped so that the goal is already a
  -- fancy update when the bupd is eliminated.
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, X ## d → ¬(dd ## d) → al' ⊆ X → swellSet al' →
      (futureVs γ X d outlives mbs mprops
          ∗ (∀ e : LtAtom, ⌜e ∈ d⌝ -∗ ModuloDeadPers γ e)
          ∗ OwnBorState γ sn (Borrow al al')
          ∗ ▷ (mpGet mprops sn' ≡ some (OwnBorState γ sn (Borrow al dd))) ⊢
        futureVs γ X d outlives (bsDelete mbs sn') (mpDelete mprops sn')))
    ?_ alive dead hdisj hdd hal' hswell
  intro my_alive IH my_dead hdisj hdd hal' hswell
  have hdd2 : ∀ e : LtAtom, ¬(dd ## (my_dead ∪ {e})) :=
    fun _ h => hdd (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  have hdisj2 : ∀ e : LtAtom, (my_alive \ {e}) ## (my_dead ∪ {e}) := by
    intro e x ⟨hx1, hx2⟩
    obtain ⟨hxa, hxk⟩ := LawfulSet.mem_diff.mp hx1
    rcases LawfulSet.mem_union.mp hx2 with h | h
    · exact hdisj x ⟨hxa, h⟩
    · exact hxk h
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives (bsDelete mbs sn')
      (mpDelete mprops sn')).to_eq]
  iintro ⟨Hvs, Halldead, OwnBor, Heq⟩ %k %hpure #Dead
  icases Heq with #HeqP
  ihave Halldead2 : iprop(∀ e : LtAtom, ⌜e ∈ my_dead ∪ {k}⌝ -∗ ModuloDeadPers γ e)
    $$ [Halldead]
  · iintro %e %he
    rcases LawfulSet.mem_union.mp he with h | h
    · ihave R := Halldead $$ %e %h
      iexact R
    · have hek : e = k := LawfulSet.mem_singleton.mp h
      subst hek
      iexact Dead
  by_cases Hin : k ∈ al'
  · isplit
    · iintro %hns
      exact (hns (hswell k Hin)).elim
    · have hdead2 : ¬(al' ## (my_dead ∪ {k})) := fun hd =>
        hd k ⟨Hin, LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr rfl))⟩
      iintro inval
      obtain ⟨x, hx⟩ : ∃ x, x ∈ dd ∩ my_dead :=
        LawfulSet.nonempty_iff.mp fun he =>
          hdd (LawfulSet.disjoint_intersection.mpr he)
      obtain ⟨hxdd, hxmd⟩ := LawfulSet.mem_inter.mp hx
      ihave Dx := Halldead2 $$ %x %(LawfulSet.mem_union.mpr (Or.inl hxmd))
      imod (update_bor_state_borrow_fix_dead γ sn al al' dd k x Hin hxdd)
        $$ [$Dead $Dx $OwnBor] with OwnBor2
      ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨-, Hv⟩
      ihave inval2 := (full_borrows_invalidated_via_delete my_alive my_dead k sn' mbs
        mprops (Borrow al' dd') (OwnBorState γ sn (Borrow al dd)) hmbssn')
        $$ [$HeqP $inval $OwnBor2]
      imod Hv $$ inval2 with ⟨reval, vs⟩
      imodintro
      isplitl [reval]
      · iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn' mbs
          mprops (Borrow al' dd') hmbssn')
        iexact reval
      · iapply (llfb_fb_vs_for_delete_already_dead γ (my_alive \ {k}) (my_dead ∪ {k})
          outlives mbs mprops sn' al' dd' (hdisj2 k) hdead2 hmbssn')
        iexact vs
  · have hal'2 : al' ⊆ my_alive \ {k} := fun y hy =>
      LawfulSet.mem_diff.mpr
        ⟨hal' y hy, fun hm => Hin ((LawfulSet.mem_singleton.mp hm) ▸ hy)⟩
    have hfalse : invalidated my_alive my_dead k (Borrow al' dd') = false := by
      simp only [invalidated]
      exact decide_eq_false fun h => Hin h.2.2
    isplit
    · iintro %hns
      ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨Hv, -⟩
      ihave Hv2 := Hv $$ %hns
      iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hdd2 k) hal'2 hswell)
      isplitl [Hv2]
      · iexact Hv2
      · isplitl [Halldead2]
        · iexact Halldead2
        · isplitl [OwnBor]
          · iexact OwnBor
          · iexact HeqP
    · iintro inval
      ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨-, Hv⟩
      ihave inval2 := (full_borrows_invalidated_via_delete_false my_alive my_dead k sn'
        mbs mprops (Borrow al' dd') hmbssn' hfalse) $$ inval
      imod Hv $$ inval2 with ⟨reval, vs⟩
      imodintro
      isplitl [reval]
      · iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn' mbs
          mprops (Borrow al' dd') hmbssn')
        iexact reval
      · iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hdd2 k) hal'2 hswell)
        isplitl [vs]
        · iexact vs
        · isplitl [Halldead2]
          · iexact Halldead2
          · isplitl [OwnBor]
            · iexact OwnBor
            · iexact HeqP

/-! ## The invariant-level rules -/

/-- `lifetime_internals.unnest.inner_unnest`. -/
theorem inner_unnest (alive dead blocked : LtAtomSet) (sn sn' : SliceName)
    (al al' : LtAtomSet) (P : IProp GF) :
    (▷ innerInv γ γo alive dead blocked)
        ∗ slice Nbox sn P
        ∗ OwnBorState γ sn' (Borrow al' {defaultDead})
        ∗ slice Nbox sn' (OwnBorState γ sn (Borrow al {defaultDead}))
      ={(↑Nbox : CoPset)}=∗ ∃ sn2 : SliceName,
        (▷ innerInv γ γo alive dead blocked)
          ∗ OwnBorState γ sn2 (Borrow (al ∪ al') {defaultDead})
          ∗ slice Nbox sn2 P := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ s b, BI.Timeless (OwnBorState (GF := GF) γ s b) :=
    fun _ _ => by unfold OwnBorState iOwnLt; infer_instance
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
        ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
        ∗ (▷ futureVs γ alive dead ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ (▷ Outlives γo ol)) ⊢ ▷ innerInv γ γo alive dead blocked) := by
    intro m mp Pt ol hd hw ho
    simp only [innerInv]
    iintro ⟨a, mo, b, v, sl, o⟩
    inext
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
  iintro ⟨Inv, SliceP, OwnBor', SliceBorrow⟩
  icases SliceP with #SliceP
  icases SliceBorrow with #SliceBorrow
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  have Halive : alive ## dead := hwf.1
  have Hdd : defaultDead ∈ dead := hwf.2.2.1
  have Hdefaultdead : ¬(({defaultDead} : LtAtomSet) ## dead) := fun hd =>
    hd defaultDead ⟨LawfulSet.mem_singleton.mpr rfl, Hdd⟩
  by_cases Hdisj : (al ∪ al') ## dead
  · -- The real unnest.
    have Hdisj_al : al ## dead :=
      LawfulSet.disjoint_subset_left LawfulSet.union_subset_left Hdisj
    have Hdisj_al' : al' ## dead :=
      LawfulSet.disjoint_subset_left LawfulSet.union_subset_right Hdisj
    icases (BI.persistent_entails_right (agree_bor_state_borrow_lts γ sn' mbs dead al'
        {defaultDead} Hdisj_al')) $$ [$Mod $auth $OwnBor']
      with ⟨⟨%dd', %hagree'⟩, Mod1, auth1, OwnBor'1⟩
    obtain ⟨Hmbssn', Hrel_dd'⟩ := hagree'
    have hfsn' := hwf.2.2.2.1 sn' (Borrow al' dd') Hmbssn'
    have Hal'alive : al' ⊆ alive := set_lemma1 al' dd' alive dead hfsn'.1 Hdisj_al'
    have Hboxmap_true' : bmGet (boxmap alive dead mbs) sn' = some true := by
      simp only [bmGet, boxmap, Iris.Std.LawfulPartialMap.get?_map]
      rw [show Iris.Std.get? (M := GmapOf) mbs sn' = some (Borrow al' dd') from Hmbssn',
        Option.map_some]
      refine congrArg some (decide_eq_true ⟨Hal'alive, ?_⟩)
      rcases Hrel_dd' with h | h
      · exact h ▸ Hdefaultdead
      · exact h.1
    have hsdf : iprop(slice Nbox sn' (OwnBorState γ sn (Borrow al {defaultDead}))
          ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
        |={(↑Nbox : CoPset)}=> ∃ Pt' : IProp GF,
          (▷ OwnBorState γ sn (Borrow al {defaultDead}))
            ∗ (▷ ▷ (Ptotal ≡ iprop(OwnBorState γ sn (Borrow al {defaultDead}) ∗ Pt')))
            ∗ ▷ box (M := GmapOf) Nbox (bmDelete (boxmap alive dead mbs) sn') Pt' :=
      Guarding.Lib.slice_delete_full (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
        (f := boxmap alive dead mbs) (P := Ptotal)
        (Q := OwnBorState γ sn (Borrow al {defaultDead})) (γ := sn') (N := Nbox)
        (fun _ h => h) Hboxmap_true'
    imod hsdf $$ [$SliceBorrow $bx] with ⟨%Ptotal', OwnBorL, Ptotaleq, bx2⟩
    imod OwnBorL with OwnBor
    iclear Ptotaleq
    icases (BI.persistent_entails_right (agree_bor_state_borrow_lts γ sn mbs dead al
        {defaultDead} Hdisj_al)) $$ [$Mod1 $auth1 $OwnBor]
      with ⟨⟨%dd, %hagree⟩, Mod2, auth2, OwnBorC⟩
    obtain ⟨Hmbssn, Hrel_dd⟩ := hagree
    have hfsn := hwf.2.2.2.1 sn (Borrow al dd) Hmbssn
    have Halalive : al ⊆ alive := set_lemma1 al dd alive dead hfsn.1 Hdisj_al
    have Hddwf : dd ⊆ alive ∪ dead := fun y hy =>
      hfsn.1 y (LawfulSet.mem_union.mpr (Or.inr hy))
    have Hdddead : ¬(dd ## dead) := by
      rcases Hrel_dd with h | h
      · exact h ▸ Hdefaultdead
      · exact h.1
    have halal' : (al ∪ al') ⊆ alive := fun y hy => by
      rcases LawfulSet.mem_union.mp hy with h | h
      · exact Halalive y h
      · exact Hal'alive y h
    have Hboxmap_true : bmGet (boxmap alive dead mbs) sn = some true := by
      simp only [bmGet, boxmap, Iris.Std.LawfulPartialMap.get?_map]
      rw [show Iris.Std.get? (M := GmapOf) mbs sn = some (Borrow al dd) from Hmbssn,
        Option.map_some]
      exact congrArg some (decide_eq_true ⟨Halalive, Hdddead⟩)
    icases (BI.persistent_entails_right (distinct_bor_state_borrow_borrow_lts γ sn' sn al'
        {defaultDead} al {defaultDead} dead Hdisj_al' Hdisj_al))
      $$ [$Mod2 $OwnBor'1 $OwnBorC] with ⟨%Hne, Mod3, OwnBor'2, OwnBorD⟩
    imod (delete_bor_state_borrow_lts γ sn' mbs dead al' {defaultDead} Hdisj_al')
      $$ [$Mod3 $auth2 $OwnBor'2] with ⟨Mod4, auth3⟩
    imod (update_bor_state_borrow_lts γ sn (bsDelete mbs sn') dead al {defaultDead}
      (Borrow al al') Hdisj_al) $$ [$Mod4 $auth3 $OwnBorD] with ⟨Mod5, auth4, OwnBorE⟩
    have Hboxdel : bmGet (bmDelete (boxmap alive dead mbs) sn') sn = some true := by
      rw [show bmGet (bmDelete (boxmap alive dead mbs) sn') sn
            = bmGet (boxmap alive dead mbs) sn from
          Iris.Std.get?_delete_ne (M := GmapOf) Hne]
      exact Hboxmap_true
    have hse : iprop(slice Nbox sn P
          ∗ ▷ box (M := GmapOf) Nbox (bmDelete (boxmap alive dead mbs) sn') Ptotal') ⊢
        |={(↑Nbox : CoPset)}=> (▷ P) ∗ ▷ box (M := GmapOf) Nbox
          (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) Ptotal' :=
      Guarding.Lib.slice_empty (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
        (f := bmDelete (boxmap alive dead mbs) sn') (P := Ptotal') (Q := P) (γ := sn)
        (N := Nbox) (fun _ h => h) Hboxdel
    imod hse $$ [$SliceP $bx2] with ⟨HP, bx3⟩
    have hsif : iprop(▷ P ∗ ▷ box (M := GmapOf) Nbox
          (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) Ptotal') ⊢
        |={(↑Nbox : CoPset)}=> ∃ sn2 : SliceName,
          ⌜bmGet (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) sn2 = none⌝
            ∗ slice Nbox sn2 P
            ∗ ▷ box (M := GmapOf) Nbox
                (bmInsert (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) sn2
                  true) iprop(P ∗ Ptotal') :=
      Guarding.Lib.slice_insert_full (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
        (f := bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) (P := Ptotal')
        (Q := P) (N := Nbox) (fun _ h => h)
    imod hsif $$ [$HP $bx3] with ⟨%sn2, %Hsn2None, Slice2, bx4⟩
    icases Slice2 with #Slice2
    have Hdelsn' : bsGet (bsDelete mbs sn') sn2 = none :=
      lookup_insert_delete_boxmap_helper2 sn sn' sn2 alive dead mbs Hsn2None
    have Hne2 : sn ≠ sn2 := by
      intro h
      rw [show bmGet (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) sn2
            = some false from Iris.Std.get?_insert_eq (M := GmapOf) h] at Hsn2None
      exact Option.some_ne_none false Hsn2None
    imod (alloc_bor_state2 γ sn2 (bsInsert (bsDelete mbs sn') sn (Borrow al al')) dead
      (al ∪ al') {defaultDead} dd
      (lookup_insert_delete_boxmap_helper sn sn' sn2 alive dead mbs (Borrow al al')
        Hsn2None) Hrel_dd) $$ [$Mod5 $auth4] with ⟨Mod6, auth5, OwnBor2⟩
    icases (get_all_modulo_dead_pers γ dead) $$ Mod6 with ⟨Mod7, Deads⟩
    ihave #eqSlice' : iprop(▷ ▷ (mpGet mprops sn'
        ≡ some (OwnBorState γ sn (Borrow al {defaultDead})))) $$ [slices]
    · iapply (((sep_mono_left (later_intro
        (P := Guarding.Lib.slice Nbox sn'
          iprop(OwnBorState γ sn (Borrow al {defaultDead}))))).trans later_sep.2).trans
        (later_mono (agree_slice_with_map mbs mprops sn' (Borrow al' dd')
          iprop(OwnBorState γ sn (Borrow al {defaultDead})) hdom Hmbssn')))
      isplitl []
      · iexact SliceBorrow
      · iexact slices
    have hmpdel : mpGet (mpDelete mprops sn') sn = mpGet mprops sn :=
      Iris.Std.get?_delete_ne (M := GmapOf) Hne
    ihave #eqSlice : iprop(▷ ▷ (mpGet (mpDelete mprops sn') sn ≡ some P)) $$ [slices]
    · rw [hmpdel]
      iapply (((sep_mono_left (later_intro (P := Guarding.Lib.slice Nbox sn P))).trans
        later_sep.2).trans
        (later_mono (agree_slice_with_map mbs mprops sn (Borrow al dd) P hdom Hmbssn)))
      isplitl []
      · iexact SliceP
      · iexact slices
    ihave vs2 := (later_sep.2.trans (later_mono (llfb_fb_vs_for_unnest γ alive dead
      outlives mbs mprops sn sn' al al' {defaultDead} dd' Hmbssn' Halive Hdefaultdead
      Hal'alive hfsn'.2.1))) $$ [$vs $Deads $OwnBorE $eqSlice']
    ihave vs3 := (later_sep.2.trans (later_mono (llfb_fb_vs_for_reborrow γ alive dead
      outlives (bsDelete mbs sn') (mpDelete mprops sn') sn sn2 al al' dd P Hne2 Halive
      Hdddead (fun y hy => LawfulSet.mem_union.mpr (Or.inl (Hal'alive y hy)))
      (by rw [bsGet_delete_ne Hne]; exact Hmbssn) Hdelsn'))) $$ [$vs2 $eqSlice]
    have hboxeq : boxmap alive dead (bsInsert (bsInsert (bsDelete mbs sn') sn
          (Borrow al al')) sn2 (Borrow (al ∪ al') dd))
        = bmInsert (bmInsert (bmDelete (boxmap alive dead mbs) sn') sn false) sn2 true := by
      rw [boxmap_insert_Borrow, boxmap_insert_Borrow, boxmap_delete,
        show decide (al ⊆ alive ∧ ¬(al' ## dead)) = false from
          decide_eq_false (fun h => h.2 Hdisj_al'),
        show decide ((al ∪ al') ⊆ alive ∧ ¬(dd ## dead)) = true from
          decide_eq_true ⟨halal', Hdddead⟩]
    have hdom2 : Iris.Std.PartialMap.dom (M := GmapOf)
          (bsInsert (bsInsert (bsDelete mbs sn') sn (Borrow al al')) sn2
            (Borrow (al ∪ al') dd))
        = Iris.Std.PartialMap.dom (M := GmapOf)
          (mpInsert (mpInsert (mpDelete (mpDelete mprops sn') sn) sn P) sn2 P) := by
      funext j
      by_cases hj2 : sn2 = j
      · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_eq (M := GmapOf) hj2,
          Option.isSome_some]
      · by_cases hj1 : sn = j
        · simp only [Iris.Std.PartialMap.dom,
            Iris.Std.get?_insert_ne (M := GmapOf) hj2,
            Iris.Std.get?_insert_eq (M := GmapOf) hj1, Option.isSome_some]
        · by_cases hj0 : sn' = j
          · simp only [Iris.Std.PartialMap.dom,
              Iris.Std.get?_insert_ne (M := GmapOf) hj2,
              Iris.Std.get?_insert_ne (M := GmapOf) hj1,
              Iris.Std.get?_delete_ne (M := GmapOf) hj1,
              Iris.Std.get?_delete_eq (M := GmapOf) hj0, Option.isSome_none]
          · simp only [Iris.Std.PartialMap.dom,
              Iris.Std.get?_insert_ne (M := GmapOf) hj2,
              Iris.Std.get?_insert_ne (M := GmapOf) hj1,
              Iris.Std.get?_delete_ne (M := GmapOf) hj1,
              Iris.Std.get?_delete_ne (M := GmapOf) hj0]
            exact congrFun hdom j
    have hwf2 : mapWf alive dead blocked outlives
        (bsInsert (bsInsert (bsDelete mbs sn') sn (Borrow al al')) sn2
          (Borrow (al ∪ al') dd)) := by
      refine map_wf_insert alive dead blocked outlives
        (bsInsert (bsDelete mbs sn') sn (Borrow al al')) sn2 (al ∪ al') dd
        (swell_set_union al al' hfsn.2.1 hfsn'.2.1) hfsn.2.2
        (map_wf_insert alive dead blocked outlives (bsDelete mbs sn') sn al al'
          hfsn.2.1 hfsn'.2.1
          (map_wf_delete alive dead blocked outlives mbs sn' hwf) (fun y hy => ?_))
        (fun y hy => ?_)
      · rcases LawfulSet.mem_union.mp hy with h | h
        · exact LawfulSet.mem_union.mpr (Or.inl (Halalive y h))
        · exact LawfulSet.mem_union.mpr (Or.inl (Hal'alive y h))
      · rcases LawfulSet.mem_union.mp hy with h | h
        · exact LawfulSet.mem_union.mpr (Or.inl (halal' y h))
        · exact Hddwf y h
    ihave slices2 : iprop(▷ [∗map] sn0 ↦ Q0 ∈
        mpInsert (mpInsert (mpDelete (mpDelete mprops sn') sn) sn P) sn2 P,
          slice Nbox sn0 Q0) $$ [slices]
    · inext
      iapply (bigSepM_insert_1 (M := GmapOf)
        (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
        (mpInsert (mpDelete (mpDelete mprops sn') sn) sn P) sn2 P)
      isplitl []
      · iexact Slice2
      · iapply (bigSepM_insert_1 (M := GmapOf)
          (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
          (mpDelete (mpDelete mprops sn') sn) sn P)
        isplitl []
        · iexact SliceP
        · iapply (bigSepM_subseteq (Φ := fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
            (Iris.Std.PartialMap.subset_trans
              (Iris.Std.LawfulPartialMap.delete_subset_self (M := GmapOf))
              (Iris.Std.LawfulPartialMap.delete_subset_self (M := GmapOf))))
          iexact slices
    imodintro
    iexists sn2
    isplitl [auth5 Mod7 bx4 vs3 slices2 outl]
    · iapply (hclose (bsInsert (bsInsert (bsDelete mbs sn') sn (Borrow al al')) sn2
          (Borrow (al ∪ al') dd))
        (mpInsert (mpInsert (mpDelete (mpDelete mprops sn') sn) sn P) sn2 P)
        iprop(P ∗ Ptotal') outlives hdom2 hwf2 hoc)
      rw [hboxeq]
      iframe
    · isplitl [OwnBor2]
      · iexact OwnBor2
      · iexact Slice2
  · -- `al ∪ al'` is already dead: the result is a fake borrow.
    imod (inner_fake γ alive dead blocked (al ∪ al') {defaultDead} P Hdisj) $$ Mod
      with ⟨%sn2, Mod, A, Aslice⟩
    iclear OwnBor'
    imodintro
    iexists sn2
    isplitl [auth Mod bx vs slices outl]
    · iapply (hclose mbs mprops Ptotal outlives hdom hwf hoc)
      iframe
    · isplitl [A]
      · iexact A
      · iexact Aslice

/-- `lifetime_internals.unnest.outer_unnest`. -/
theorem outer_unnest (alive dead blocked : LtAtomSet) (sn sn' : SliceName)
    (al al' : LtAtomSet) (P : IProp GF) :
    Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ slice Nbox sn P
        ∗ OwnBorState γ sn' (Borrow al' {defaultDead})
        ∗ slice Nbox sn' (OwnBorState γ sn (Borrow al {defaultDead}))
      ={(↑Nbox : CoPset)}=∗ ∃ sn2 : SliceName,
        Delayed γd none
          ∗ (▷ outerInv γ γo γd alive dead blocked)
          ∗ OwnBorState γ sn2 (Borrow (al ∪ al') {defaultDead})
          ∗ slice Nbox sn2 P := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right (sep_mono_left later_exists.2)).trans ?_
  refine (sep_mono_right sep_exists_right.1).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right (sep_mono_left later_sep.1)).trans ?_
  iintro ⟨Delayed, ⟨D, Inv⟩, Sl, OwnBor', SlB⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delayed]
    with ⟨%heq, D3, Delayed2⟩
  subst heq
  imod (inner_unnest γ γo alive dead blocked sn sn' al al' P)
    $$ [$Inv $Sl $OwnBor' $SlB] with ⟨%sn2, Inv2, A, S⟩
  imodintro
  iexists sn2
  isplitl [Delayed2]
  · iexact Delayed2
  · isplitl [D3 Inv2]
    · inext
      iexists (none : Option (LtAtom × LtAtomSet))
      isplitl [D3]
      · iexact D3
      · iexact Inv2
    · iframe

end FullBorrows

end VerusBelt.Lifetime.Internals
