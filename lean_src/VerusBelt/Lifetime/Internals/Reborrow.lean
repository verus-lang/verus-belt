/-
Port of `src/lambda_verus/lifetime/lifetime_internals/reborrow.v` from the VerusBelt
Rocq development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.reborrow` — creating and reborrowing full borrows

Three operations live here:

* *creating an empty borrow* (`inner_borrow_create_empty`): allocate a fresh slice in
  the box, a fresh `Borrow ∅ {default_dead}` borrow state, and extend the chain of
  future view shifts;
* *reborrowing* (`inner_reborrow`): split `Borrow al {default_dead}` into
  `Borrow (al ∪ al') {default_dead}` and the inheritance `Borrow al al'`;
* *creating a borrow* (`inner_borrow_create`), which is the composition of the two.

Each of these has an `outer_*` wrapper that threads the `Delayed γd none` token through
`outerInv`.

## Porting notes

* Rocq's `<[sn2:=b2]> (<[sn:=b1]> (delete sn m))` is
  `bsInsert (bsInsert (bsDelete m sn) sn b1) sn2 b2` — the map comes *first* in
  `Iris.Std.insert`/`delete`, so the nesting reads in the opposite order.
* `modulo_dead_pers` is a Rocq `Local Instance`; it is already available as
  `Ra.pers_modulo_dead2` and is therefore not re-declared.
* iris-lean has no `into_exist_later` instance, so `▷ innerInv` cannot be destructed
  directly.  The `inner_*` proofs therefore open and re-close it through two local
  entailments, `hopen` / `hclose`, built from `later_exists` and `later_sep`.
* `▷?q X` is `▷^[Bool.toNat q] X`, which at `q := true` is only *definitionally* equal
  to `▷ X`.  The proof mode frames syntactically, so every use of the boxes interface
  (`slice_empty`, `slice_insert_full`, `slice_delete_full`) is first pinned to its
  `▷`-normalised form by a type-ascribed `have`.
* Rocq's `iDestruct (lem with "…") as "%pure"` keeps its hypotheses; the Lean analogue
  is `icases (BI.persistent_entails_right lem) $$ […]`.
* `Persistent (∀ d, ⌜d ∈ dead⌝ -∗ ModuloDeadPers γ d)` is *not* available in iris-lean
  (`wand_persistent` needs `BIPlainly`), so where Rocq introduces
  `get_all_modulo_dead_pers`'s output as `#Deads` and uses it twice, the Lean proof
  applies `get_all_modulo_dead_pers` twice instead.

## Status

All eleven declarations are closed, with no `sorry`.  `lemma_set5`, `lemma_set6`,
`future_vs_create_empty`, `llfb_fb_vs_for_reborrow1`, `llfb_fb_vs_for_reborrow2` and
`llfb_fb_vs_for_reborrow` are free of `sorryAx`; `inner_borrow_create_empty`,
`inner_reborrow`, `inner_borrow_create`, `outer_borrow_create` and `outer_reborrow`
transitively depend on the `sorry`ed `Ra.lean` borrow-state lemmas
(`alloc_bor_state`, `alloc_bor_state2`, `agree_bor_state_borrow_lts`,
`update_bor_state_borrow_lts`, `update_bor_state_borrow_fix_dead(_lts)`,
`get_all_modulo_dead_pers`, `distinct_bor_state_borrow_borrow_lts`) and on
`Inv.inner_fake`.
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

/-! ## Pure set-theoretic helpers -/

set_option linter.unusedVariables false in
/-- `lifetime_internals.reborrow.lemma_set5`. -/
theorem lemma_set5 (al dd' alive dead : LtAtomSet)
    (hsub : al ∪ dd' ⊆ alive ∪ dead) (hdisj : al ## dead) : al ⊆ alive := by
  intro x hx
  rcases LawfulSet.mem_union.mp (hsub x (LawfulSet.mem_union.mpr (Or.inl hx)))
    with h | h
  · exact h
  · exact absurd (hdisj x ⟨hx, h⟩) not_false

set_option linter.unusedVariables false in
/-- `lifetime_internals.reborrow.lemma_set6`. -/
theorem lemma_set6 (al' dd' alive dead : LtAtomSet)
    (hsub : al' ⊆ alive ∪ dead) (hdisj : al' ## dead) : al' ⊆ alive := by
  intro x hx
  rcases LawfulSet.mem_union.mp (hsub x hx) with h | h
  · exact h
  · exact absurd (hdisj x ⟨hx, h⟩) not_false

/-! ## Creating an empty borrow -/

omit [Iris.BoxG GF] in
/-- `lifetime_internals.reborrow.future_vs_create_empty`.

Inserting a *permanently dead* borrow (`dd` intersects `dead`) into the borrow-state
map leaves the chain of future view shifts intact. -/
theorem future_vs_create_empty (alive dead : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (sn : SliceName) (P : IProp GF)
    (dd : LtAtomSet) (hdd : ¬(dd ## dead)) (hmbssn : bsGet mbs sn = none) :
    futureVs γ alive dead outlives mbs mprops ⊢
      futureVs γ alive dead outlives (bsInsert mbs sn (Borrow ∅ dd))
        (mpInsert mprops sn P) := by
  -- The Rocq script instantiates `full_borrows_invalidated_via_insert_false`'s `bs`
  -- argument as `Borrow ∅ {[default_dead]}`; the state actually inserted here is
  -- `Borrow ∅ dd`, which is what the Lean proof passes.
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, ¬(dd ## d) →
      (futureVs γ X d outlives mbs mprops ⊢
        futureVs γ X d outlives (bsInsert mbs sn (Borrow ∅ dd)) (mpInsert mprops sn P)))
    ?_ alive dead hdd
  intro my_alive IH my_dead hdd
  have hdd2 : ∀ k : LtAtom, ¬(dd ## (my_dead ∪ {k})) :=
    fun _ h => hdd (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives (bsInsert mbs sn (Borrow ∅ dd))
      (mpInsert mprops sn P)).to_eq]
  iintro Hvs %k %hpure #Dead
  isplit
  · iintro %hns
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨Hv, -⟩
    ihave Hv2 := Hv $$ %hns
    iapply (IH k hpure.1 (my_dead ∪ {k}) (hdd2 k)) $$ Hv2
  · iintro inval
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨-, Hv⟩
    ihave inval2 := (full_borrows_invalidated_via_insert_false my_alive my_dead k sn
      mbs mprops (Borrow ∅ dd) P hmbssn) $$ inval
    imod Hv $$ inval2 with ⟨reval, vs⟩
    imodintro
    isplitl [reval]
    · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn mbs mprops
        (Borrow ∅ dd) P hmbssn (by
          simp only [revalidated]
          exact decide_eq_false fun h => hdd h.2.1)) $$ reval
    · iapply (IH k hpure.1 (my_dead ∪ {k}) (hdd2 k)) $$ vs

/-- `lifetime_internals.reborrow.inner_borrow_create_empty`. -/
theorem inner_borrow_create_empty (alive dead blocked : LtAtomSet) (P : IProp GF) :
    (▷ innerInv γ γo alive dead blocked) ∗ (▷ P) ={(↑Nbox : CoPset)}=∗
      ∃ sn : SliceName, (▷ innerInv γ γo alive dead blocked)
        ∗ OwnBorState γ sn (Borrow ∅ {defaultDead})
        ∗ slice Nbox sn P := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  refine entails_wand ?_
  simp only [innerInv]
  refine (sep_mono_left (later_exists.2.trans (exists_mono fun _ =>
    later_exists.2.trans (exists_mono fun _ =>
      later_exists.2.trans (exists_mono fun _ => later_exists.2))))).trans ?_
  refine sep_exists_right.1.trans (exists_elim fun mbs => ?_)
  refine sep_exists_right.1.trans (exists_elim fun mprops => ?_)
  refine sep_exists_right.1.trans (exists_elim fun Ptotal => ?_)
  refine sep_exists_right.1.trans (exists_elim fun outlives => ?_)
  refine (sep_mono_left (later_sep.1.trans (sep_mono_right (later_sep.1.trans
    (sep_mono_right (later_sep.1.trans (sep_mono_right (later_sep.1.trans
      (sep_mono_right (later_sep.1.trans (sep_mono_right later_sep.1))))))))))).trans ?_
  iintro ⟨⟨auth, Modulo, bx, vs, pures, slices, outl⟩, HP⟩
  imod auth with auth
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  -- `▷?true X` is `▷^[Bool.toNat true] X`, which is only *defeq* to `▷ X`; the proof
  -- mode frames syntactically, so the `▷`-normalised form is pinned by ascription.
  have hsif : iprop(▷ P ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
      |={(↑Nbox : CoPset)}=> ∃ sn : SliceName,
        ⌜bmGet (boxmap alive dead mbs) sn = none⌝
          ∗ slice Nbox sn P
          ∗ ▷ box (M := GmapOf) Nbox (bmInsert (boxmap alive dead mbs) sn true)
              iprop(P ∗ Ptotal) :=
    Guarding.Lib.slice_insert_full (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
      (f := boxmap alive dead mbs) (P := Ptotal) (Q := P) (N := Nbox) (fun _ h => h)
  imod hsif $$ [$HP $bx] with ⟨%sn, %Hisnone, Slice, bx2⟩
  icases Slice with #Slice
  have Hmbssn : bsGet mbs sn = none := by
    simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map,
      Option.map_eq_none_iff] at Hisnone
    exact Hisnone
  have Hdd : defaultDead ∈ dead := hwf.2.2.1
  have Hdd2 : ¬(({defaultDead} : LtAtomSet) ## dead) := fun hd =>
    hd defaultDead ⟨LawfulSet.mem_singleton.mpr rfl, Hdd⟩
  imod (alloc_bor_state γ sn mbs (Borrow ∅ {defaultDead}) Hmbssn) $$ auth
    with ⟨auth2, OwnBor⟩
  ihave vs2 := (later_mono (future_vs_create_empty γ alive dead outlives mbs mprops sn P
    {defaultDead} Hdd2 Hmbssn)) $$ vs
  have hboxeq : boxmap alive dead (bsInsert mbs sn (Borrow ∅ {defaultDead}))
      = bmInsert (boxmap alive dead mbs) sn true := by
    rw [boxmap_insert_Borrow,
      show decide ((∅ : LtAtomSet) ⊆ alive ∧ ¬(({defaultDead} : LtAtomSet) ## dead)) = true
        from decide_eq_true ⟨LawfulSet.empty_subset, Hdd2⟩]
  have hdom2 :
      Iris.Std.PartialMap.dom (M := GmapOf) (bsInsert mbs sn (Borrow ∅ {defaultDead}))
        = Iris.Std.PartialMap.dom (M := GmapOf) (mpInsert mprops sn P) := by
    funext j
    by_cases hj : sn = j
    · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_eq (M := GmapOf) hj,
        Option.isSome_some]
    · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_ne (M := GmapOf) hj]
      exact congrFun hdom j
  imodintro
  iexists sn
  isplitl [Modulo bx2 vs2 slices outl auth2]
  · inext
    iexists (bsInsert mbs sn (Borrow ∅ {defaultDead})), (mpInsert mprops sn P),
      iprop(P ∗ Ptotal), outlives
    rw [hboxeq]
    isplitl [auth2]
    · iexact auth2
    · isplitl [Modulo]
      · iexact Modulo
      · isplitl [bx2]
        · iexact bx2
        · isplitl [vs2]
          · iexact vs2
          · isplitl []
            · ipureintro
              exact ⟨hdom2, map_wf_insert alive dead blocked outlives mbs sn ∅
                {defaultDead} (fun _ hx => absurd hx LawfulSet.mem_empty)
                swell_set_default_dead hwf
                (fun x hx => by
                  rcases LawfulSet.mem_union.mp hx with h | h
                  · exact absurd h LawfulSet.mem_empty
                  · exact LawfulSet.mem_union.mpr (Or.inr
                      ((LawfulSet.mem_singleton.mp h) ▸ Hdd))), hoc⟩
            · isplitl [slices]
              · iapply (bigSepM_insert_1 (M := GmapOf)
                  (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0) mprops sn P)
                isplitl []
                · iexact Slice
                · iexact slices
              · iexact outl
  · isplitl [OwnBor]
    · iexact OwnBor
    · iexact Slice

/-! ## Reborrowing: the future-view-shift obligations -/

set_option linter.unusedVariables false in
omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.reborrow.llfb_fb_vs_for_reborrow1`.

Transporting `fullBorrowsInvalidatedVia` from the *reborrowed* map back to the original
one, handing back `▷ P` exactly in the case where the inheritance `Borrow al al'` is the
one being invalidated. -/
theorem llfb_fb_vs_for_reborrow1 (alive dead al al' : LtAtomSet)
    (sn sn2 : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (P : IProp GF) (k : LtAtom) (dd : LtAtomSet)
    (hne : sn ≠ sn2) (hdisj : alive ## dead) (hdd : ¬(dd ## dead))
    (hal' : al' ⊆ alive ∪ dead)
    (hmbssn : bsGet mbs sn = some (Borrow al dd))
    (hmbssn2 : bsGet mbs sn2 = none) :
    ▷ fullBorrowsInvalidatedVia alive dead k
          (bsInsert (bsInsert (bsDelete mbs sn) sn (Borrow al al')) sn2
            (Borrow (al ∪ al') dd))
          (mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P)
        ∗ ▷ (mpGet mprops sn ≡ some P) ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops
        ∗ (⌜al ⊆ alive ∧ k ∉ al ∧ al' ⊆ alive ∧ k ∈ al'⌝ -∗ ▷ P) := by
  have hM1sn2 : bsGet (bsInsert (bsDelete mbs sn) sn (Borrow al al')) sn2 = none := by
    rw [bsGet_insert_ne hne, bsGet_delete_ne hne]; exact hmbssn2
  have hdelsn : bsGet (bsDelete mbs sn) sn = none := bsGet_delete_eq rfl
  by_cases Hin : k ∈ al ∧ al ⊆ alive
  · -- `k` invalidates the original borrow, so the pure side condition is vacuous.
    by_cases Hsub : al' ⊆ alive
    · have htrue : invalidated alive dead k (Borrow (al ∪ al') dd) = true := by
        simp only [invalidated]
        refine decide_eq_true ⟨fun x hx => ?_, hdd,
          LawfulSet.mem_union.mpr (Or.inl Hin.1)⟩
        rcases LawfulSet.mem_union.mp hx with h | h
        · exact Hin.2 x h
        · exact Hsub x h
      iintro ⟨inval, Heq⟩
      icases ((full_borrows_invalidated_via_insert alive dead k sn2
          (bsInsert (bsDelete mbs sn) sn (Borrow al al'))
          (mpInsert (mpDelete mprops sn) sn P) (Borrow (al ∪ al') dd) P
          hM1sn2 htrue).trans later_sep.1) $$ inval with ⟨HP, inval2⟩
      ihave inval3 := (full_borrows_invalidated_via_insert_false alive dead k sn
        (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al al') P hdelsn) $$ inval2
      isplitl [Heq inval3 HP]
      · iapply (full_borrows_invalidated_via_delete alive dead k sn mbs mprops
          (Borrow al dd) P hmbssn)
        iframe
      · iintro %ht
        exact (ht.2.1 Hin.1).elim
    · have hnd : ¬(al' ## dead) := by
        obtain ⟨x, hx1, hx2⟩ := not_subset_eq_get al' alive Hsub
        intro hd
        rcases LawfulSet.mem_union.mp (hal' x hx1) with h | h
        · exact hx2 h
        · exact hd x ⟨hx1, h⟩
      have htrue : invalidated alive dead k (Borrow al al') = true := by
        simp only [invalidated]
        exact decide_eq_true ⟨Hin.2, hnd, Hin.1⟩
      iintro ⟨inval, Heq⟩
      ihave inval2 := (full_borrows_invalidated_via_insert_false alive dead k sn2
        (bsInsert (bsDelete mbs sn) sn (Borrow al al'))
        (mpInsert (mpDelete mprops sn) sn P) (Borrow (al ∪ al') dd) P
        hM1sn2) $$ inval
      icases ((full_borrows_invalidated_via_insert alive dead k sn (bsDelete mbs sn)
          (mpDelete mprops sn) (Borrow al al') P hdelsn htrue).trans later_sep.1)
        $$ inval2 with ⟨HP, inval3⟩
      isplitl [Heq inval3 HP]
      · iapply (full_borrows_invalidated_via_delete alive dead k sn mbs mprops
          (Borrow al dd) P hmbssn)
        iframe
      · iintro %ht
        exact (ht.2.1 Hin.1).elim
  · have hfalse : invalidated alive dead k (Borrow al dd) = false := by
      simp only [invalidated]
      exact decide_eq_false fun h => Hin ⟨h.2.2, h.1⟩
    by_cases Hx : al ⊆ alive ∧ k ∉ al ∧ al' ⊆ alive ∧ k ∈ al'
    · have htrue : invalidated alive dead k (Borrow (al ∪ al') dd) = true := by
        simp only [invalidated]
        refine decide_eq_true ⟨fun x hx => ?_, hdd,
          LawfulSet.mem_union.mpr (Or.inr Hx.2.2.2)⟩
        rcases LawfulSet.mem_union.mp hx with h | h
        · exact Hx.1 x h
        · exact Hx.2.2.1 x h
      iintro ⟨inval, Heq⟩
      icases ((full_borrows_invalidated_via_insert alive dead k sn2
          (bsInsert (bsDelete mbs sn) sn (Borrow al al'))
          (mpInsert (mpDelete mprops sn) sn P) (Borrow (al ∪ al') dd) P
          hM1sn2 htrue).trans later_sep.1) $$ inval with ⟨HP, inval2⟩
      ihave inval3 := (full_borrows_invalidated_via_insert_false alive dead k sn
        (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al al') P hdelsn) $$ inval2
      isplitl [Heq inval3]
      · iapply (full_borrows_invalidated_via_delete_false alive dead k sn mbs mprops
          (Borrow al dd) hmbssn hfalse)
        iframe
      · iintro %ht
        iexact HP
    · iintro ⟨inval, Heq⟩
      ihave inval2 := (full_borrows_invalidated_via_insert_false alive dead k sn2
        (bsInsert (bsDelete mbs sn) sn (Borrow al al'))
        (mpInsert (mpDelete mprops sn) sn P) (Borrow (al ∪ al') dd) P
        hM1sn2) $$ inval
      ihave inval3 := (full_borrows_invalidated_via_insert_false alive dead k sn
        (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al al') P hdelsn) $$ inval2
      isplitl [Heq inval3]
      · iapply (full_borrows_invalidated_via_delete_false alive dead k sn mbs mprops
          (Borrow al dd) hmbssn hfalse)
        iframe
      · iintro %ht
        exact (Hx ht).elim

set_option linter.unusedVariables false in
omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.reborrow.llfb_fb_vs_for_reborrow2`.

The converse direction, for `fullBorrowsRevalidatedVia`. -/
theorem llfb_fb_vs_for_reborrow2 (alive dead al al' : LtAtomSet)
    (sn sn2 : SliceName) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (P : IProp GF) (k : LtAtom) (dd : LtAtomSet)
    (hne : sn ≠ sn2) (hdisj : alive ## dead) (hdd : ¬(dd ## dead))
    (hal' : al' ⊆ alive ∪ dead)
    (hmbssn : bsGet mbs sn = some (Borrow al dd))
    (hmbssn2 : bsGet mbs sn2 = none) :
    ▷ fullBorrowsRevalidatedVia alive dead k mbs mprops
        ∗ ▷ (mpGet mprops sn ≡ some P)
        ∗ (⌜al ⊆ alive ∧ k ∉ al ∧ al' ⊆ alive ∧ k ∈ al'⌝ -∗ ▷ P) ⊢
      ▷ fullBorrowsRevalidatedVia alive dead k
          (bsInsert (bsInsert (bsDelete mbs sn) sn (Borrow al al')) sn2
            (Borrow (al ∪ al') dd))
          (mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P) := by
  have hM1sn2 : bsGet (bsInsert (bsDelete mbs sn) sn (Borrow al al')) sn2 = none := by
    rw [bsGet_insert_ne hne, bsGet_delete_ne hne]; exact hmbssn2
  have hdelsn : bsGet (bsDelete mbs sn) sn = none := bsGet_delete_eq rfl
  have hsn2false : revalidated alive dead k (Borrow (al ∪ al') dd) = false := by
    simp only [revalidated]
    exact decide_eq_false fun h => hdd h.2.1
  iintro ⟨reval, -, HPw⟩
  iapply (full_borrows_revalidated_via_insert_false alive dead k sn2
    (bsInsert (bsDelete mbs sn) sn (Borrow al al'))
    (mpInsert (mpDelete mprops sn) sn P) (Borrow (al ∪ al') dd) P hM1sn2 hsn2false)
  by_cases Ha : al ⊆ alive ∧ k ∉ al ∧ al' ⊆ alive ∧ k ∈ al'
  · ihave HP := HPw $$ %Ha
    iapply (full_borrows_revalidated_via_insert alive dead k sn (bsDelete mbs sn)
      (mpDelete mprops sn) (Borrow al al') P hdelsn)
    isplitl [reval]
    · iapply (full_borrows_revalidated_via_delete_false alive dead k sn mbs mprops
        (Borrow al dd) hmbssn)
      iexact reval
    · iexact HP
  · have hsnfalse : revalidated alive dead k (Borrow al al') = false := by
      simp only [revalidated]
      refine decide_eq_false fun h => Ha ⟨fun x hx => (LawfulSet.mem_diff.mp (h.1 x hx)).1,
        fun hk => (LawfulSet.mem_diff.mp (h.1 k hk)).2 (LawfulSet.mem_singleton.mpr rfl),
        fun x hx => ?_, h.2.2⟩
      rcases LawfulSet.mem_union.mp (hal' x hx) with hh | hh
      · exact hh
      · exact absurd (h.2.1 x ⟨hx, hh⟩) not_false
    iclear HPw
    iapply (full_borrows_revalidated_via_insert_false alive dead k sn (bsDelete mbs sn)
      (mpDelete mprops sn) (Borrow al al') P hdelsn hsnfalse)
    iapply (full_borrows_revalidated_via_delete_false alive dead k sn mbs mprops
      (Borrow al dd) hmbssn)
    iexact reval

omit [Iris.BoxG GF] in
/-- `lifetime_internals.reborrow.llfb_fb_vs_for_reborrow`. -/
theorem llfb_fb_vs_for_reborrow (alive dead : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (sn sn2 : SliceName)
    (al al' dd : LtAtomSet) (P : IProp GF)
    (hne : sn ≠ sn2) (hdisj : alive ## dead) (hdd : ¬(dd ## dead))
    (hal' : al' ⊆ alive ∪ dead)
    (hmbssn : bsGet mbs sn = some (Borrow al dd))
    (hmbssn2 : bsGet mbs sn2 = none) :
    futureVs γ alive dead outlives mbs mprops ∗ ▷ (mpGet mprops sn ≡ some P) ⊢
      futureVs γ alive dead outlives
        (bsInsert (bsInsert mbs sn (Borrow al al')) sn2 (Borrow (al ∪ al') dd))
        (mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P) := by
  -- Rocq's `replace (<[sn:=Borrow al al']> mbs) with (<[sn:=...]> (delete sn mbs))`.
  rw [show bsInsert mbs sn (Borrow al al')
        = bsInsert (bsDelete mbs sn) sn (Borrow al al') from
      (Iris.Std.LawfulPartialMap.insert_delete (M := GmapOf)).symm]
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, X ## d → ¬(dd ## d) → al' ⊆ X ∪ d →
      (futureVs γ X d outlives mbs mprops ∗ ▷ (mpGet mprops sn ≡ some P) ⊢
        futureVs γ X d outlives
          (bsInsert (bsInsert (bsDelete mbs sn) sn (Borrow al al')) sn2
            (Borrow (al ∪ al') dd))
          (mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P)))
    ?_ alive dead hdisj hdd hal'
  intro my_alive IH my_dead hdisj hdd hal'
  have hdd2 : ∀ k : LtAtom, ¬(dd ## (my_dead ∪ {k})) :=
    fun _ h => hdd (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  have hdisj2 : ∀ k : LtAtom, (my_alive \ {k}) ## (my_dead ∪ {k}) := by
    intro k x ⟨hx1, hx2⟩
    obtain ⟨hxa, hxk⟩ := LawfulSet.mem_diff.mp hx1
    rcases LawfulSet.mem_union.mp hx2 with h | h
    · exact hdisj x ⟨hxa, h⟩
    · exact hxk h
  have hal'2 : ∀ k : LtAtom, al' ⊆ (my_alive \ {k}) ∪ (my_dead ∪ {k}) := by
    intro k x hx
    rcases Decidable.em (x = k) with hxk | hxk
    · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr
        (Or.inr (LawfulSet.mem_singleton.mpr hxk))))
    · rcases LawfulSet.mem_union.mp (hal' x hx) with h | h
      · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr
          ⟨h, fun hm => hxk (LawfulSet.mem_singleton.mp hm)⟩))
      · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr (Or.inl h)))
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives
      (bsInsert (bsInsert (bsDelete mbs sn) sn (Borrow al al')) sn2 (Borrow (al ∪ al') dd))
      (mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P)).to_eq]
  iintro ⟨Hvs, Heq⟩ %k %hpure #Dead
  icases Heq with #HeqP
  isplit
  · iintro %hns
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨Hv, -⟩
    ihave Hv2 := Hv $$ %hns
    iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hdd2 k) (hal'2 k))
    isplitl [Hv2]
    · iexact Hv2
    · iexact HeqP
  · iintro inval
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨-, Hv⟩
    icases (llfb_fb_vs_for_reborrow1 my_alive my_dead al al' sn sn2 mbs mprops P k dd
        hne hdisj hdd hal' hmbssn hmbssn2) $$ [$inval $HeqP] with ⟨inval2, HPw⟩
    imod Hv $$ inval2 with ⟨reval, vs⟩
    imodintro
    isplitl [reval HPw]
    · iapply (llfb_fb_vs_for_reborrow2 my_alive my_dead al al' sn sn2 mbs mprops P k dd
        hne hdisj hdd hal' hmbssn hmbssn2)
      isplitl [reval]
      · iexact reval
      · isplitl []
        · iexact HeqP
        · iexact HPw
    · iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hdd2 k) (hal'2 k))
      isplitl [vs]
      · iexact vs
      · iexact HeqP

/-! ## The invariant-level rules -/

/-- `lifetime_internals.reborrow.inner_reborrow`. -/
theorem inner_reborrow (alive dead blocked : LtAtomSet) (P : IProp GF)
    (sn : SliceName) (al al' : LtAtomSet)
    (hswell : swellSet al') (hal' : al' ⊆ alive ∪ dead) :
    (▷ innerInv γ γo alive dead blocked)
        ∗ OwnBorState γ sn (Borrow al {defaultDead})
        ∗ slice Nbox sn P
      ={(↑Nbox : CoPset)}=∗ ∃ sn1 sn2 : SliceName,
        (▷ innerInv γ γo alive dead blocked)
          ∗ OwnBorState γ sn1 (Borrow (al ∪ al') {defaultDead})
          ∗ OwnBorState γ sn2 (Borrow al al')
          ∗ slice Nbox sn1 P
          ∗ slice Nbox sn2 P := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  -- Opening and re-closing `▷ innerInv`; iris-lean has no `into_exist_later`
  -- instance, so the four existentials are pulled out with `later_exists`.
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
  iintro ⟨Inv, OwnBor, SliceP⟩
  icases SliceP with #SliceP
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  by_cases Hdisj : al ## dead
  · by_cases Hdisj' : al' ## dead
    · -- The real reborrow.
      icases (BI.persistent_entails_right (agree_bor_state_borrow_lts γ sn mbs dead al
          {defaultDead} Hdisj)) $$ [$Mod $auth $OwnBor]
        with ⟨⟨%dd', %hagree⟩, Mod1, auth1, OwnBor1⟩
      obtain ⟨Hmbssn, Hrel_dd⟩ := hagree
      have Halive : alive ## dead := hwf.1
      have Hdd : defaultDead ∈ dead := hwf.2.2.1
      have Hdefaultdead : ¬(({defaultDead} : LtAtomSet) ## dead) := fun hd =>
        hd defaultDead ⟨LawfulSet.mem_singleton.mpr rfl, Hdd⟩
      have Hdd'dead : ¬(dd' ## dead) := by
        rcases Hrel_dd with h | h
        · exact h ▸ Hdefaultdead
        · exact h.1
      have hfsn := hwf.2.2.2.1 sn (Borrow al dd') Hmbssn
      have Halalive : al ⊆ alive := lemma_set5 al dd' alive dead hfsn.1 Hdisj
      have Hal'alive : al' ⊆ alive := lemma_set6 al' dd' alive dead hal' Hdisj'
      have Hdd'wf : dd' ⊆ alive ∪ dead := fun y hy =>
        hfsn.1 y (LawfulSet.mem_union.mpr (Or.inr hy))
      have halal' : (al ∪ al') ⊆ alive := fun y hy => by
        rcases LawfulSet.mem_union.mp hy with h | h
        · exact Halalive y h
        · exact Hal'alive y h
      have Hboxtrue : bmGet (boxmap alive dead mbs) sn = some true := by
        simp only [bmGet, boxmap, Iris.Std.LawfulPartialMap.get?_map]
        rw [show Iris.Std.get? (M := GmapOf) mbs sn = some (Borrow al dd') from Hmbssn,
          Option.map_some]
        exact congrArg some (decide_eq_true ⟨Halalive, Hdd'dead⟩)
      have hse : iprop(slice Nbox sn P
            ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
          |={(↑Nbox : CoPset)}=> (▷ P) ∗ ▷ box (M := GmapOf) Nbox
            (bmInsert (boxmap alive dead mbs) sn false) Ptotal :=
        Guarding.Lib.slice_empty (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
          (f := boxmap alive dead mbs) (P := Ptotal) (Q := P) (γ := sn) (N := Nbox)
          (fun _ h => h) Hboxtrue
      imod hse $$ [$SliceP $bx] with ⟨HP, bx2⟩
      have hsif : iprop(▷ P ∗ ▷ box (M := GmapOf) Nbox
            (bmInsert (boxmap alive dead mbs) sn false) Ptotal) ⊢
          |={(↑Nbox : CoPset)}=> ∃ sn2 : SliceName,
            ⌜bmGet (bmInsert (boxmap alive dead mbs) sn false) sn2 = none⌝
              ∗ slice Nbox sn2 P
              ∗ ▷ box (M := GmapOf) Nbox
                  (bmInsert (bmInsert (boxmap alive dead mbs) sn false) sn2 true)
                  iprop(P ∗ Ptotal) :=
        Guarding.Lib.slice_insert_full (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
          (f := bmInsert (boxmap alive dead mbs) sn false) (P := Ptotal) (Q := P)
          (N := Nbox) (fun _ h => h)
      imod hsif $$ [$HP $bx2] with ⟨%sn2, %Hlookup_sn2, Slice2, bx3⟩
      icases Slice2 with #Slice2
      obtain ⟨Hmbssn2, Hne⟩ :=
        lookup_insert_boxmap_helper3 sn false alive dead mbs sn2 Hlookup_sn2
      imod (update_bor_state_borrow_lts γ sn mbs dead al {defaultDead} (Borrow al al')
        Hdisj) $$ [$Mod1 $auth1 $OwnBor1] with ⟨Mod2, auth2, OwnBorA⟩
      imod (alloc_bor_state γ sn2 (bsInsert mbs sn (Borrow al al'))
        (Borrow (al ∪ al') dd') (by rw [bsGet_insert_ne Hne]; exact Hmbssn2)) $$ auth2
        with ⟨auth3, OwnBorB⟩
      imod (update_bor_state_borrow_fix_dead_lts γ dead sn2 (al ∪ al') dd' {defaultDead}
        Hdd'dead Hdefaultdead) $$ [$Mod2 $OwnBorB] with ⟨Mod3, OwnBorB2⟩
      ihave #eqSlice : iprop(▷ ▷ (mpGet mprops sn ≡ some P)) $$ [slices]
      · iapply (((sep_mono_left (later_intro (P := Guarding.Lib.slice Nbox sn P))).trans
          later_sep.2).trans
          (later_mono (agree_slice_with_map mbs mprops sn (Borrow al dd') P hdom Hmbssn)))
        isplitl []
        · iexact SliceP
        · iexact slices
      ihave vs2 := (later_sep.2.trans (later_mono (llfb_fb_vs_for_reborrow γ alive dead
        outlives mbs mprops sn sn2 al al' dd' P Hne Halive Hdd'dead hal' Hmbssn
        Hmbssn2))) $$ [$vs $eqSlice]
      ihave slices2 : iprop(▷ [∗map] sn0 ↦ Q0 ∈
          mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P, slice Nbox sn0 Q0)
        $$ [slices]
      · inext
        iapply (bigSepM_insert_1 (M := GmapOf)
          (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
          (mpInsert (mpDelete mprops sn) sn P) sn2 P)
        isplitl []
        · iexact Slice2
        · iapply (bigSepM_insert_1 (M := GmapOf)
            (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0) (mpDelete mprops sn) sn P)
          isplitl []
          · iexact SliceP
          · iapply (bigSepM_subseteq (Φ := fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
              (Iris.Std.LawfulPartialMap.delete_subset_self (M := GmapOf)))
            iexact slices
      have hboxeq : boxmap alive dead
            (bsInsert (bsInsert mbs sn (Borrow al al')) sn2 (Borrow (al ∪ al') dd'))
          = bmInsert (bmInsert (boxmap alive dead mbs) sn false) sn2 true := by
        rw [boxmap_insert_Borrow, boxmap_insert_Borrow,
          show decide (al ⊆ alive ∧ ¬(al' ## dead)) = false from
            decide_eq_false (fun h => h.2 Hdisj'),
          show decide ((al ∪ al') ⊆ alive ∧ ¬(dd' ## dead)) = true from
            decide_eq_true ⟨halal', Hdd'dead⟩]
      have hdom2 : Iris.Std.PartialMap.dom (M := GmapOf)
            (bsInsert (bsInsert mbs sn (Borrow al al')) sn2 (Borrow (al ∪ al') dd'))
          = Iris.Std.PartialMap.dom (M := GmapOf)
            (mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P) := by
        funext j
        by_cases hj2 : sn2 = j
        · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_eq (M := GmapOf) hj2,
            Option.isSome_some]
        · by_cases hj1 : sn = j
          · simp only [Iris.Std.PartialMap.dom,
              Iris.Std.get?_insert_ne (M := GmapOf) hj2,
              Iris.Std.get?_insert_eq (M := GmapOf) hj1, Option.isSome_some]
          · simp only [Iris.Std.PartialMap.dom,
              Iris.Std.get?_insert_ne (M := GmapOf) hj2,
              Iris.Std.get?_insert_ne (M := GmapOf) hj1,
              Iris.Std.get?_delete_ne (M := GmapOf) hj1]
            exact congrFun hdom j
      have hwf2 : mapWf alive dead blocked outlives
          (bsInsert (bsInsert mbs sn (Borrow al al')) sn2 (Borrow (al ∪ al') dd')) := by
        refine map_wf_insert alive dead blocked outlives (bsInsert mbs sn (Borrow al al'))
          sn2 (al ∪ al') dd' (swell_set_union al al' hfsn.2.1 hswell) hfsn.2.2
          (map_wf_insert alive dead blocked outlives mbs sn al al' hfsn.2.1 hswell hwf
            (fun y hy => ?_)) (fun y hy => ?_)
        · rcases LawfulSet.mem_union.mp hy with h | h
          · exact LawfulSet.mem_union.mpr (Or.inl (Halalive y h))
          · exact hal' y h
        · rcases LawfulSet.mem_union.mp hy with h | h
          · exact LawfulSet.mem_union.mpr (Or.inl (halal' y h))
          · exact Hdd'wf y h
      imodintro
      iexists sn2, sn
      isplitl [auth3 Mod3 bx3 vs2 slices2 outl]
      · iapply (hclose (bsInsert (bsInsert mbs sn (Borrow al al')) sn2
            (Borrow (al ∪ al') dd'))
          (mpInsert (mpInsert (mpDelete mprops sn) sn P) sn2 P) iprop(P ∗ Ptotal)
          outlives hdom2 hwf2 hoc)
        rw [hboxeq]
        iframe
      · isplitl [OwnBorB2]
        · iexact OwnBorB2
        · isplitl [OwnBorA]
          · iexact OwnBorA
          · isplitl []
            · iexact Slice2
            · iexact SliceP
    · -- `al'` is already dead: the first borrow is fake, the second is `sn` refitted.
      have h1 : ¬((al ∪ al') ## dead) := fun hd =>
        Hdisj' (LawfulSet.disjoint_subset_left LawfulSet.union_subset_right hd)
      obtain ⟨x, hx⟩ : ∃ x, x ∈ al' ∩ dead :=
        LawfulSet.nonempty_iff.mp fun he =>
          Hdisj' (LawfulSet.disjoint_intersection.mpr he)
      obtain ⟨hxal, hxdead⟩ := LawfulSet.mem_inter.mp hx
      have Hdd : defaultDead ∈ dead := hwf.2.2.1
      imod (inner_fake γ alive dead blocked (al ∪ al') {defaultDead} P h1) $$ Mod
        with ⟨%sn1, Mod, A, Aslice⟩
      icases (get_all_modulo_dead_pers γ dead) $$ Mod with ⟨Mod, Deads⟩
      icases (get_all_modulo_dead_pers γ dead) $$ Mod with ⟨Mod, Deads2⟩
      ihave D1 := Deads $$ %defaultDead %Hdd
      ihave D2 := Deads2 $$ %x %hxdead
      imod (update_bor_state_borrow_fix_dead γ sn al {defaultDead} al' defaultDead x
        (LawfulSet.mem_singleton.mpr rfl) hxal) $$ [$D1 $D2 $OwnBor] with OwnBor2
      imodintro
      iexists sn1, sn
      isplitl [auth Mod bx vs slices outl]
      · iapply (hclose mbs mprops Ptotal outlives hdom hwf hoc)
        iframe
      · isplitl [A]
        · iexact A
        · isplitl [OwnBor2]
          · iexact OwnBor2
          · isplitl [Aslice]
            · iexact Aslice
            · iexact SliceP
  · -- `al` is already dead: both borrows are fake.
    have h1 : ¬((al ∪ al') ## dead) := fun hd =>
      Hdisj (LawfulSet.disjoint_subset_left LawfulSet.union_subset_left hd)
    iclear OwnBor
    imod (inner_fake γ alive dead blocked (al ∪ al') {defaultDead} P h1) $$ Mod
      with ⟨%sn1, Mod, A, Aslice⟩
    imod (inner_fake γ alive dead blocked al al' P Hdisj) $$ Mod
      with ⟨%sn2, Mod, B, Bslice⟩
    imodintro
    iexists sn1, sn2
    isplitl [auth Mod bx vs slices outl]
    · iapply (hclose mbs mprops Ptotal outlives hdom hwf hoc)
      iframe
    · iframe

/-- `lifetime_internals.reborrow.inner_borrow_create`. -/
theorem inner_borrow_create (alive dead blocked : LtAtomSet) (lt : LtAtomSet)
    (P : IProp GF) (hswell : swellSet lt) (hlt : lt ⊆ alive ∪ dead) :
    (▷ innerInv γ γo alive dead blocked)
        ∗ LtState γ alive dead
        ∗ (▷ P)
      ={(↑Nbox : CoPset)}=∗ ∃ sn sn2 : SliceName,
        (▷ innerInv γ γo alive dead blocked)
          ∗ LtState γ alive dead
          ∗ OwnBorState γ sn (Borrow lt {defaultDead})
          ∗ OwnBorState γ sn2 (Borrow ∅ lt)
          ∗ slice Nbox sn P
          ∗ slice Nbox sn2 P := by
  refine entails_wand ?_
  iintro ⟨Inv, Lt, HP⟩
  imod (inner_borrow_create_empty γ γo alive dead blocked P) $$ [$Inv $HP]
    with ⟨%sn, Inv2, OwnBor, Sl⟩
  imod (inner_reborrow γ γo alive dead blocked P sn ∅ lt hswell hlt)
    $$ [$Inv2 $OwnBor $Sl] with ⟨%sn1, %sn2, Inv3, A, B, S1, S2⟩
  imodintro
  iexists sn1, sn2
  rw [LawfulSet.union_empty_left (s := lt)]
  iframe

/-- `lifetime_internals.reborrow.outer_borrow_create`. -/
theorem outer_borrow_create (alive dead blocked : LtAtomSet) (lt : LtAtomSet)
    (P : IProp GF) (hswell : swellSet lt) (hlt : lt ⊆ alive ∪ dead) :
    Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ LtState γ alive dead
        ∗ (▷ P)
      ={(↑Nbox : CoPset)}=∗
        Delayed γd none ∗ ∃ sn sn2 : SliceName,
          (▷ outerInv γ γo γd alive dead blocked)
            ∗ LtState γ alive dead
            ∗ OwnBorState γ sn (Borrow lt {defaultDead})
            ∗ OwnBorState γ sn2 (Borrow ∅ lt)
            ∗ slice Nbox sn P
            ∗ slice Nbox sn2 P := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right (sep_mono_left later_exists.2)).trans ?_
  refine (sep_mono_right sep_exists_right.1).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right (sep_mono_left later_sep.1)).trans ?_
  iintro ⟨Delayed, ⟨D, Inv⟩, Lt, HP⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delayed]
    with ⟨%heq, D3, Delayed2⟩
  subst heq
  imod (inner_borrow_create γ γo alive dead blocked lt P hswell hlt)
    $$ [$Inv $Lt $HP] with ⟨%sn, %sn2, Inv2, Lt2, A, B, S1, S2⟩
  imodintro
  isplitl [Delayed2]
  · iexact Delayed2
  · iexists sn, sn2
    isplitl [D3 Inv2]
    · inext
      iexists (none : Option (LtAtom × LtAtomSet))
      isplitl [D3]
      · iexact D3
      · iexact Inv2
    · iframe

/-- `lifetime_internals.reborrow.outer_reborrow`. -/
theorem outer_reborrow (alive dead blocked : LtAtomSet) (P : IProp GF)
    (sn : SliceName) (al al' : LtAtomSet)
    (hswell : swellSet al') (hal' : al' ⊆ alive ∪ dead) :
    Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ OwnBorState γ sn (Borrow al {defaultDead})
        ∗ slice Nbox sn P
      ={(↑Nbox : CoPset)}=∗ ∃ sn1 sn2 : SliceName,
        Delayed γd none
          ∗ (▷ outerInv γ γo γd alive dead blocked)
          ∗ OwnBorState γ sn1 (Borrow (al ∪ al') {defaultDead})
          ∗ OwnBorState γ sn2 (Borrow al al')
          ∗ slice Nbox sn1 P
          ∗ slice Nbox sn2 P := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right (sep_mono_left later_exists.2)).trans ?_
  refine (sep_mono_right sep_exists_right.1).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right (sep_mono_left later_sep.1)).trans ?_
  iintro ⟨Delayed, ⟨D, Inv⟩, OwnBor, Sl⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delayed]
    with ⟨%heq, D3, Delayed2⟩
  subst heq
  imod (inner_reborrow γ γo alive dead blocked P sn al al' hswell hal')
    $$ [$Inv $OwnBor $Sl] with ⟨%sn1, %sn2, Inv2, A, B, S1, S2⟩
  imodintro
  iexists sn1, sn2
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
