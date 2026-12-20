/-
Port of `src/lambda_verus/lifetime/lifetime_internals/unborrow.v` from the VerusBelt
Rocq development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.unborrow` — temporarily "unborrowing" a full borrow

An `Unborrow bl al de` borrow state records that the slice `sn` is *checked out*: the
borrowed proposition has been handed to the client, which blocks the lifetimes `bl`
until it is given back.  Three things can happen to such a slice:

* `inner_unborrow_start` turns a `Borrow al de` into an `Unborrow bl al de`, handing out
  `▷ P` and extending `blocked` by `bl`;
* `inner_unborrow_end` hands back some `Q` together with a view shift `Q ⇛ P` and gets a
  *fresh* slice `sn2` holding `Q`;
* `inner_unborrow_end_at_same_idx` hands back `P` itself and keeps the slice index;
* `inner_unborrow_atomic` is the atomic variant, which never installs an `Unborrow`
  state at all: it opens the box, drops to the empty mask, and lets the client swap `P`
  for a `Q` in one step.

Each `inner_*` rule has an `outer_*` wrapper threading `Delayed γd none` through
`outerInv`, and each is supported by a chain-of-future-view-shifts lemma
(`future_vs_for_unborrow_start`, `llft_vs_for_unborrow_end(')`,
`llft_vs_for_unborrow_end_at_same_idx`, `llft_vs_for_unborrow_end_atomic(')`).

## Porting notes

* Rocq's `<[sn2 := bs]> (delete sn mbs)` is `bsInsert (bsDelete mbs sn) sn2 bs` — the
  map comes *first* in `Iris.Std.insert`/`delete`, so the nesting reads in the opposite
  order.
* Rocq's `generalize dead; clear dead; induction alive using set_ind_strong` becomes
  `Inv.set_ind_strong` in **term** form, with the motive quantifying over `dead` and the
  side conditions that mention `alive`/`dead`.
* iris-lean has no `into_exist_later` instance, so `▷ innerInv` is opened and re-closed
  through the local `hopen` / `hclose` entailments (the `Reborrow.inner_reborrow`
  pattern).
* `▷?q X` is `▷^[Bool.toNat q] X`, only *definitionally* `▷ X` at `q := true`; every use
  of the boxes interface is therefore pinned to its `▷`-normalised form by a
  type-ascribed `have`.
* `modulo_dead_pers` is a Rocq `Local Instance`; it is already available as
  `Ra.pers_modulo_dead2` and is therefore not re-declared here.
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

/-! ## Starting an unborrow -/

omit [Iris.BoxG GF] in
/-- `lifetime_internals.unborrow.future_vs_for_unborrow_start`. -/
theorem future_vs_for_unborrow_start (alive dead : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (sn : SliceName)
    (bl al de de' : LtAtomSet) (P : IProp GF)
    (hdisj : alive ## dead)
    (hmbssn : bsGet mbs sn = some (Borrow al de'))
    (hde' : ¬(de' ## dead)) (hde : ¬(de ## dead)) :
    futureVs γ alive dead outlives mbs mprops ∗ (▷ (mpGet mprops sn ≡ some P)) ⊢
      futureVs γ alive dead outlives (bsInsert mbs sn (Unborrow bl al de))
        (mpInsert (mpDelete mprops sn) sn P) := by
  -- Rocq's `replace (<[sn:=Unborrow bl al de]> mbs) with
  -- (<[sn:=Unborrow bl al de]> (delete sn mbs))`.
  rw [show bsInsert mbs sn (Unborrow bl al de)
        = bsInsert (bsDelete mbs sn) sn (Unborrow bl al de) from
      (Iris.Std.LawfulPartialMap.insert_delete (M := GmapOf)).symm]
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, X ## d → ¬(de' ## d) → ¬(de ## d) →
      (futureVs γ X d outlives mbs mprops ∗ (▷ (mpGet mprops sn ≡ some P)) ⊢
        futureVs γ X d outlives (bsInsert (bsDelete mbs sn) sn (Unborrow bl al de))
          (mpInsert (mpDelete mprops sn) sn P)))
    ?_ alive dead hdisj hde' hde
  intro my_alive IH my_dead hdisj hde' hde
  have hdisj2 : ∀ k : LtAtom, (my_alive \ {k}) ## (my_dead ∪ {k}) := by
    intro k x ⟨hx1, hx2⟩
    obtain ⟨hxa, hxk⟩ := LawfulSet.mem_diff.mp hx1
    rcases LawfulSet.mem_union.mp hx2 with h | h
    · exact hdisj x ⟨hxa, h⟩
    · exact hxk h
  have hde2 : ∀ k : LtAtom, ¬(de ## (my_dead ∪ {k})) :=
    fun _ h => hde (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  have hde'2 : ∀ k : LtAtom, ¬(de' ## (my_dead ∪ {k})) :=
    fun _ h => hde' (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives
      (bsInsert (bsDelete mbs sn) sn (Unborrow bl al de))
      (mpInsert (mpDelete mprops sn) sn P)).to_eq]
  iintro ⟨Hvs, Heq⟩ %k %hpure #Dead
  icases Heq with #HeqP
  isplit
  · iintro %hns
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨Hv, -⟩
    ihave Hv2 := Hv $$ %hns
    iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hde'2 k) (hde2 k))
    isplitl [Hv2]
    · iexact Hv2
    · iexact HeqP
  · iintro inval
    have himpl : invalidated my_alive my_dead k (Borrow al de') = true →
        invalidated my_alive my_dead k (Unborrow bl al de) = true := by
      simp only [invalidated]
      intro h
      obtain ⟨h1, _, h3⟩ := of_decide_eq_true h
      exact decide_eq_true ⟨h1, hde, h3⟩
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨-, Hv⟩
    ihave inval2 := (full_borrows_delete_insert_same my_alive my_dead k sn mbs mprops
      (Borrow al de') (Unborrow bl al de) P himpl hmbssn) $$ [$inval $HeqP]
    imod Hv $$ inval2 with ⟨reval, vs⟩
    imodintro
    isplitl [reval]
    · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn
        (bsDelete mbs sn) (mpDelete mprops sn) (Unborrow bl al de) P
        (bsGet_delete_eq rfl) rfl)
      iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
        (Borrow al de') hmbssn)
      iexact reval
    · iapply (IH k hpure.1 (my_dead ∪ {k}) (hdisj2 k) (hde'2 k) (hde2 k))
      isplitl [vs]
      · iexact vs
      · iexact HeqP

/-- `lifetime_internals.unborrow.inner_unborrow_start`. -/
theorem inner_unborrow_start (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (sn : SliceName) (bl al de : LtAtomSet) (P : IProp GF)
    (hal : al ⊆ alive) (hdewf : de ⊆ alive ∪ dead) (hde : ¬(de ## dead))
    (hbl : bl ## blocked) (hblalive : bl ⊆ alive)
    (hol : ∀ k : LtAtom, k ∈ al → (bl, k) ∈ outlives) :
    (▷ innerInv γ γo alive dead blocked)
        ∗ Outlives γo outlives
        ∗ OwnBorState γ sn (Borrow al de)
        ∗ slice Nbox sn P
      ={(↑Nbox : CoPset)}=∗
        (▷ innerInv γ γo alive dead (blocked ∪ bl))
          ∗ Outlives γo outlives
          ∗ OwnBorState γ sn (Unborrow bl al de)
          ∗ (▷ P) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) :=
    fun _ => by unfold Outlives; infer_instance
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
  have hclose : ∀ (bk : LtAtomSet) (m : GmapBorState) (mp : GmapOf (IProp GF))
      (Pt : IProp GF) (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf alive dead bk ol m → outlivesConsistent dead ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ dead
        ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
        ∗ (▷ futureVs γ alive dead ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ Outlives γo ol) ⊢ ▷ innerInv γ γo alive dead bk) := by
    intro bk m mp Pt ol hd hw ho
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
  iintro ⟨Inv, Outl, OwnBor, SliceP⟩
  icases SliceP with #SliceP
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives', auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  imod outl with outl
  icases (BI.persistent_entails_right (outlives_agree γo outlives outlives'))
    $$ [$Outl $outl] with ⟨%hoeq, Outl1, outl1⟩
  subst hoeq
  have Hdisj : alive ## dead := hwf.1
  have Hdisj_al_dead : al ## dead := LawfulSet.disjoint_subset_left hal Hdisj
  icases (BI.persistent_entails_right
      (agree_bor_state_borrow_lts γ sn mbs dead al de Hdisj_al_dead))
    $$ [$Mod $auth $OwnBor] with ⟨⟨%de', %hagree⟩, Mod1, auth1, OwnBor1⟩
  obtain ⟨Hmbssn, Hrel_de⟩ := hagree
  have Hde' : ¬(de' ## dead) := by
    rcases Hrel_de with h | h
    · exact h ▸ hde
    · exact h.1
  have Hboxtrue : bmGet (boxmap alive dead mbs) sn = some true := by
    simp only [bmGet, boxmap, Iris.Std.LawfulPartialMap.get?_map]
    rw [show Iris.Std.get? (M := GmapOf) mbs sn = some (Borrow al de') from Hmbssn,
      Option.map_some]
    exact congrArg some (decide_eq_true ⟨hal, Hde'⟩)
  have hse : iprop(slice Nbox sn P
        ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
      |={(↑Nbox : CoPset)}=> (▷ P) ∗ ▷ box (M := GmapOf) Nbox
        (bmInsert (boxmap alive dead mbs) sn false) Ptotal :=
    Guarding.Lib.slice_empty (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
      (f := boxmap alive dead mbs) (P := Ptotal) (Q := P) (γ := sn) (N := Nbox)
      (fun _ h => h) Hboxtrue
  imod hse $$ [$SliceP $bx] with ⟨HP, bx2⟩
  imod (update_bor_state_borrow_lts γ sn mbs dead al de (Unborrow bl al de)
    Hdisj_al_dead) $$ [$Mod1 $auth1 $OwnBor1] with ⟨Mod2, auth2, OwnBor2⟩
  ihave #eqSlice : iprop(▷ ▷ (mpGet mprops sn ≡ some P)) $$ [slices]
  · iapply (((sep_mono_left (later_intro (P := Guarding.Lib.slice Nbox sn P))).trans
      later_sep.2).trans
      (later_mono (agree_slice_with_map mbs mprops sn (Borrow al de') P hdom Hmbssn)))
    isplitl []
    · iexact SliceP
    · iexact slices
  ihave vs2 := (later_sep.2.trans (later_mono (future_vs_for_unborrow_start γ alive dead
    outlives mbs mprops sn bl al de de' P Hdisj Hmbssn Hde' hde))) $$ [$vs $eqSlice]
  ihave slices2 : iprop(▷ [∗map] sn0 ↦ Q0 ∈ mpInsert (mpDelete mprops sn) sn P,
      slice Nbox sn0 Q0) $$ [slices]
  · inext
    iapply (bigSepM_insert_1 (M := GmapOf) (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
      (mpDelete mprops sn) sn P)
    isplitl []
    · iexact SliceP
    · iapply (bigSepM_subseteq (Φ := fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
        (Iris.Std.LawfulPartialMap.delete_subset_self (M := GmapOf)))
      iexact slices
  have hboxeq : boxmap alive dead (bsInsert mbs sn (Unborrow bl al de))
      = bmInsert (boxmap alive dead mbs) sn false :=
    boxmap_insert_Unborrow alive dead sn bl al de mbs
  have hdom2 :
      Iris.Std.PartialMap.dom (M := GmapOf) (bsInsert mbs sn (Unborrow bl al de))
        = Iris.Std.PartialMap.dom (M := GmapOf) (mpInsert (mpDelete mprops sn) sn P) := by
    funext j
    by_cases hj : sn = j
    · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_eq (M := GmapOf) hj,
        Option.isSome_some]
    · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_ne (M := GmapOf) hj,
        Iris.Std.get?_delete_ne (M := GmapOf) hj]
      exact congrFun hdom j
  have hwf2 : mapWf alive dead (blocked ∪ bl) outlives
      (bsInsert mbs sn (Unborrow bl al de)) :=
    map_wf_insert_unborrow alive dead blocked bl al de outlives mbs sn hal hblalive hde
      hdewf hbl hol hwf
  imodintro
  isplitl [auth2 Mod2 bx2 vs2 slices2 outl1]
  · iapply (hclose (blocked ∪ bl) (bsInsert mbs sn (Unborrow bl al de))
      (mpInsert (mpDelete mprops sn) sn P) Ptotal outlives hdom2 hwf2 hoc)
    rw [hboxeq]
    iframe
  · iframe

/-! ## Ending an unborrow -/

set_option linter.unusedVariables false in
omit [Iris.BoxG GF] in
/-- `lifetime_internals.unborrow.llft_vs_for_unborrow_end'`. -/
theorem llft_vs_for_unborrow_end' (k1 : LtAtom) (alive dead : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (bl al de : LtAtomSet) (sn sn2 : SliceName) (Q : IProp GF)
    (hsn : bsGet mbs sn = some (Unborrow bl al de))
    (hsn2 : bsGet (bsDelete mbs sn) sn2 = none)
    (hol : ∀ a : LtAtom, a ∈ al → (bl, a) ∈ outlives)
    (hk1al : k1 ∈ al) (hk1alive : k1 ∉ alive) (hde : ¬(de ## dead)) :
    futureVs γ alive dead outlives mbs mprops ⊢
      futureVs γ alive dead outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
        (mpInsert (mpDelete mprops sn) sn2 Q) := by
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, k1 ∉ X → ¬(de ## d) →
      (futureVs γ X d outlives mbs mprops ⊢
        futureVs γ X d outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
          (mpInsert (mpDelete mprops sn) sn2 Q)))
    ?_ alive dead hk1alive hde
  intro my_alive IH my_dead hk1alive hde
  have hk1alive2 : ∀ k : LtAtom, k1 ∉ my_alive \ {k} :=
    fun _ h => hk1alive (LawfulSet.mem_diff.mp h).1
  have hde2 : ∀ k : LtAtom, ¬(de ## (my_dead ∪ {k})) :=
    fun _ h => hde (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  have hinvfalse : ∀ k : LtAtom,
      invalidated my_alive my_dead k (Unborrow bl al de) = false := by
    intro k
    simp only [invalidated]
    exact decide_eq_false fun h => hk1alive (h.1 k1 hk1al)
  have hrevfalse : ∀ k : LtAtom,
      revalidated my_alive my_dead k (Borrow al de) = false := by
    intro k
    simp only [revalidated]
    exact decide_eq_false fun h => hde h.2.1
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives
      (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn2 Q)).to_eq]
  iintro Hvs %k %hpure #Dead
  isplit
  · iintro %hns
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨Hv, -⟩
    ihave Hv2 := Hv $$ %hns
    iapply (IH k hpure.1 (my_dead ∪ {k}) (hk1alive2 k) (hde2 k)) $$ Hv2
  · iintro inval
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨-, Hv⟩
    ihave inval2 := (full_borrows_invalidated_via_insert_false my_alive my_dead k sn2
      (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2) $$ inval
    ihave inval3 := (full_borrows_invalidated_via_delete_false my_alive my_dead k sn
      mbs mprops (Unborrow bl al de) hsn (hinvfalse k)) $$ inval2
    imod Hv $$ inval3 with ⟨reval, vs⟩
    imodintro
    isplitl [reval]
    · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn2
        (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 (hrevfalse k))
      iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
        (Unborrow bl al de) hsn)
      iexact reval
    · iapply (IH k hpure.1 (my_dead ∪ {k}) (hk1alive2 k) (hde2 k)) $$ vs

omit [Iris.BoxG GF] in
/-- `lifetime_internals.unborrow.llft_vs_for_unborrow_end`. -/
theorem llft_vs_for_unborrow_end (alive dead : LtAtomSet) (outlives : OutlivesSet)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (bl al de : LtAtomSet)
    (sn sn2 : SliceName) (P Q : IProp GF)
    (hsn : bsGet mbs sn = some (Unborrow bl al de))
    (hsn2 : bsGet (bsDelete mbs sn) sn2 = none)
    (hol : ∀ a : LtAtom, a ∈ al → (bl, a) ∈ outlives)
    (hal : al ⊆ alive) (hde : ¬(de ## dead)) (hswell : swellSet al) :
    futureVs γ alive dead outlives mbs mprops
        ∗ (∀ d : LtAtom, ⌜d ∈ dead⌝ -∗ ModuloDeadPers γ d)
        ∗ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
              ∗ (∃ k : LtAtom, ⌜k ∈ al⌝ ∗ Dead γ k)
            ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)
        ∗ (▷ (mpGet mprops sn ≡ some P)) ⊢
      futureVs γ alive dead outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
        (mpInsert (mpDelete mprops sn) sn2 Q) := by
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, al ⊆ X → ¬(de ## d) →
      (futureVs γ X d outlives mbs mprops
          ∗ (∀ dd : LtAtom, ⌜dd ∈ d⌝ -∗ ModuloDeadPers γ dd)
          ∗ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
                ∗ (∃ k : LtAtom, ⌜k ∈ al⌝ ∗ Dead γ k)
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)
          ∗ (▷ (mpGet mprops sn ≡ some P)) ⊢
        futureVs γ X d outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
          (mpInsert (mpDelete mprops sn) sn2 Q)))
    ?_ alive dead hal hde
  intro my_alive IH my_dead hal hde
  have hde2 : ∀ k : LtAtom, ¬(de ## (my_dead ∪ {k})) :=
    fun _ h => hde (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  have hrevfalse : ∀ k : LtAtom,
      revalidated my_alive my_dead k (Borrow al de) = false := by
    intro k
    simp only [revalidated]
    exact decide_eq_false fun h => hde h.2.1
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives
      (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn2 Q)).to_eq]
  iintro ⟨Hvs, Halldead, qvs, Heq⟩ %k %hpure #Dead
  icases Heq with #HeqP
  ihave Halldead2 : iprop(∀ d : LtAtom, ⌜d ∈ (my_dead ∪ {k})⌝ -∗ ModuloDeadPers γ d)
      $$ [Halldead]
  · iintro %d %hdin
    rcases LawfulSet.mem_union.mp hdin with h | h
    · ihave M := Halldead $$ %d %h
      iexact M
    · obtain rfl : d = k := LawfulSet.mem_singleton.mp h
      iexact Dead
  by_cases Hin : k ∈ al
  · isplit
    · iintro %hns
      exact (hns (hswell k Hin)).elim
    · have Hinvtrue : invalidated my_alive my_dead k (Borrow al de) = true := by
        simp only [invalidated]
        exact decide_eq_true ⟨hal, hde, Hin⟩
      have Hbldisj : ¬(bl ## (my_dead ∪ {k})) :=
        hpure.2 (bl, k) (hol k Hin)
          (LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr rfl)))
      obtain ⟨x, hx⟩ : ∃ x, x ∈ bl ∩ (my_dead ∪ {k}) :=
        LawfulSet.nonempty_iff.mp fun he =>
          Hbldisj (LawfulSet.disjoint_intersection.mpr he)
      obtain ⟨hexbl, hexd⟩ := LawfulSet.mem_inter.mp hx
      ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨-, Hv⟩
      iintro inval
      icases ((full_borrows_invalidated_via_insert my_alive my_dead k sn2
          (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 Hinvtrue).trans
          later_sep.1) $$ inval with ⟨HQ, inval2⟩
      ihave Dx : iprop(Dead γ x) $$ [Halldead2]
      · ihave M := Halldead2 $$ %x %hexd
        ihave R := (modulo_dead_pers_implies_dead γ x) $$ M
        iexact R
      ihave Dk : iprop(Dead γ k) $$ []
      · ihave R := (modulo_dead_pers_implies_dead γ k) $$ Dead
        iexact R
      ihave Pre : iprop((▷ Q) ∗ (∃ j : LtAtom, ⌜j ∈ bl⌝ ∗ Dead γ j)
          ∗ (∃ j : LtAtom, ⌜j ∈ al⌝ ∗ Dead γ j)) $$ [HQ Dx Dk]
      · isplitl [HQ]
        · iexact HQ
        · isplitl [Dx]
          · iexists x
            isplitl []
            · ipureintro; exact hexbl
            · iexact Dx
          · iexists k
            isplitl []
            · ipureintro; exact Hin
            · iexact Dk
      imod qvs $$ Pre with HP
      ihave inval3 := (full_borrows_invalidated_via_delete my_alive my_dead k sn mbs
        mprops (Unborrow bl al de) P hsn) $$ [$HeqP $inval2 $HP]
      imod Hv $$ inval3 with ⟨reval, vs⟩
      imodintro
      isplitl [reval]
      · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn2
          (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 (hrevfalse k))
        iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
          (Unborrow bl al de) hsn)
        iexact reval
      · iapply (llft_vs_for_unborrow_end' γ k (my_alive \ {k}) (my_dead ∪ {k}) outlives
          mbs mprops bl al de sn sn2 Q hsn hsn2 hol Hin
          (fun h => (LawfulSet.mem_diff.mp h).2 (LawfulSet.mem_singleton.mpr rfl))
          (hde2 k)) $$ vs
  · have hinvfalse : invalidated my_alive my_dead k (Borrow al de) = false := by
      simp only [invalidated]
      exact decide_eq_false fun h => Hin h.2.2
    have hal2 : al ⊆ my_alive \ {k} := fun x hx =>
      LawfulSet.mem_diff.mpr ⟨hal x hx,
        fun hm => Hin ((LawfulSet.mem_singleton.mp hm) ▸ hx)⟩
    isplit
    · iintro %hns
      ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨Hv, -⟩
      ihave Hv2 := Hv $$ %hns
      iapply (IH k hpure.1 (my_dead ∪ {k}) hal2 (hde2 k))
      isplitl [Hv2]
      · iexact Hv2
      · isplitl [Halldead2]
        · iexact Halldead2
        · isplitl [qvs]
          · iexact qvs
          · iexact HeqP
    · ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨-, Hv⟩
      iintro inval
      ihave inval2 := (full_borrows_invalidated_via_insert_false my_alive my_dead k sn2
        (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2) $$ inval
      ihave inval3 := (full_borrows_invalidated_via_delete_false my_alive my_dead k sn
        mbs mprops (Unborrow bl al de) hsn (by
          simp only [invalidated]
          exact decide_eq_false fun h => Hin h.2.2)) $$ inval2
      imod Hv $$ inval3 with ⟨reval, vs⟩
      imodintro
      isplitl [reval]
      · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn2
          (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 (hrevfalse k))
        iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
          (Unborrow bl al de) hsn)
        iexact reval
      · iapply (IH k hpure.1 (my_dead ∪ {k}) hal2 (hde2 k))
        isplitl [vs]
        · iexact vs
        · isplitl [Halldead2]
          · iexact Halldead2
          · isplitl [qvs]
            · iexact qvs
            · iexact HeqP

omit [Iris.BoxG GF] in
/-- `lifetime_internals.unborrow.llft_vs_for_unborrow_end_at_same_idx`. -/
theorem llft_vs_for_unborrow_end_at_same_idx (alive dead : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (bl al de : LtAtomSet) (sn : SliceName) (P : IProp GF)
    (hsn : bsGet mbs sn = some (Unborrow bl al de))
    (hol : ∀ a : LtAtom, a ∈ al → (bl, a) ∈ outlives)
    (hal : al ⊆ alive) (hde : ¬(de ## dead)) (hswell : swellSet al) :
    futureVs γ alive dead outlives mbs mprops
        ∗ (∀ d : LtAtom, ⌜d ∈ dead⌝ -∗ ModuloDeadPers γ d)
        ∗ (▷ (mpGet mprops sn ≡ some P)) ⊢
      futureVs γ alive dead outlives (bsInsert mbs sn (Borrow al de))
        (mpInsert (mpDelete mprops sn) sn P) := by
  -- Rocq's `replace (<[sn:=Borrow al de]> (delete sn mbs)) with (<[sn:=Borrow al de]> mbs)`
  -- via `insert_delete_insert`.
  rw [show bsInsert mbs sn (Borrow al de)
        = bsInsert (bsDelete mbs sn) sn (Borrow al de) from
      (Iris.Std.LawfulPartialMap.insert_delete (M := GmapOf)).symm]
  iintro ⟨vs, deads, Heq⟩
  icases Heq with #HeqP
  iapply (llft_vs_for_unborrow_end γ alive dead outlives mbs mprops bl al de sn sn P P
    hsn (bsGet_delete_eq rfl) hol hal hde hswell)
  isplitl [vs]
  · iexact vs
  · isplitl [deads]
    · iexact deads
    · isplitl []
      · iintro ⟨HP, -, -⟩
        imodintro
        iexact HP
      · iexact HeqP

/-! ## Ending an unborrow, atomic variant -/

set_option linter.unusedVariables false in
omit [Iris.BoxG GF] in
/-- `lifetime_internals.unborrow.llft_vs_for_unborrow_end_atomic'`. -/
theorem llft_vs_for_unborrow_end_atomic' (k1 : LtAtom) (alive dead : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (bl al de : LtAtomSet) (sn sn2 : SliceName) (Q : IProp GF)
    (hsn : bsGet mbs sn = some (Borrow al de))
    (hsn2 : bsGet (bsDelete mbs sn) sn2 = none)
    (hol : ∀ a : LtAtom, a ∈ al → (bl, a) ∈ outlives)
    (hk1al : k1 ∈ al) (hk1alive : k1 ∉ alive) (hde : ¬(de ## dead)) :
    futureVs γ alive dead outlives mbs mprops ⊢
      futureVs γ alive dead outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
        (mpInsert (mpDelete mprops sn) sn2 Q) := by
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, k1 ∉ X → ¬(de ## d) →
      (futureVs γ X d outlives mbs mprops ⊢
        futureVs γ X d outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
          (mpInsert (mpDelete mprops sn) sn2 Q)))
    ?_ alive dead hk1alive hde
  intro my_alive IH my_dead hk1alive hde
  have hk1alive2 : ∀ k : LtAtom, k1 ∉ my_alive \ {k} :=
    fun _ h => hk1alive (LawfulSet.mem_diff.mp h).1
  have hde2 : ∀ k : LtAtom, ¬(de ## (my_dead ∪ {k})) :=
    fun _ h => hde (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  have hinvfalse : ∀ k : LtAtom,
      invalidated my_alive my_dead k (Borrow al de) = false := by
    intro k
    simp only [invalidated]
    exact decide_eq_false fun h => hk1alive (h.1 k1 hk1al)
  have hrevfalse : ∀ k : LtAtom,
      revalidated my_alive my_dead k (Borrow al de) = false := by
    intro k
    simp only [revalidated]
    exact decide_eq_false fun h => hde h.2.1
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives
      (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn2 Q)).to_eq]
  iintro Hvs %k %hpure #Dead
  isplit
  · iintro %hns
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨Hv, -⟩
    ihave Hv2 := Hv $$ %hns
    iapply (IH k hpure.1 (my_dead ∪ {k}) (hk1alive2 k) (hde2 k)) $$ Hv2
  · iintro inval
    ihave Hv := Hvs $$ %k %hpure Dead
    icases Hv with ⟨-, Hv⟩
    ihave inval2 := (full_borrows_invalidated_via_insert_false my_alive my_dead k sn2
      (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2) $$ inval
    ihave inval3 := (full_borrows_invalidated_via_delete_false my_alive my_dead k sn
      mbs mprops (Borrow al de) hsn (hinvfalse k)) $$ inval2
    imod Hv $$ inval3 with ⟨reval, vs⟩
    imodintro
    isplitl [reval]
    · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn2
        (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 (hrevfalse k))
      iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
        (Borrow al de) hsn)
      iexact reval
    · iapply (IH k hpure.1 (my_dead ∪ {k}) (hk1alive2 k) (hde2 k)) $$ vs

omit [Iris.BoxG GF] in
/-- `lifetime_internals.unborrow.llft_vs_for_unborrow_end_atomic`. -/
theorem llft_vs_for_unborrow_end_atomic (alive dead : LtAtomSet)
    (outlives : OutlivesSet) (mbs : GmapBorState) (mprops : GmapOf (IProp GF))
    (bl al de : LtAtomSet) (sn sn2 : SliceName) (P Q : IProp GF)
    (hsn : bsGet mbs sn = some (Borrow al de))
    (hsn2 : bsGet (bsDelete mbs sn) sn2 = none)
    (hol : ∀ a : LtAtom, a ∈ al → (bl, a) ∈ outlives)
    (hal : al ⊆ alive) (hde : ¬(de ## dead)) (hswell : swellSet al) :
    futureVs γ alive dead outlives mbs mprops
        ∗ (∀ d : LtAtom, ⌜d ∈ dead⌝ -∗ ModuloDeadPers γ d)
        ∗ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
            ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)
        ∗ (▷ (mpGet mprops sn ≡ some P)) ⊢
      futureVs γ alive dead outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
        (mpInsert (mpDelete mprops sn) sn2 Q) := by
  refine set_ind_strong
    (fun X : LtAtomSet => ∀ d : LtAtomSet, al ⊆ X → ¬(de ## d) →
      (futureVs γ X d outlives mbs mprops
          ∗ (∀ dd : LtAtom, ⌜dd ∈ d⌝ -∗ ModuloDeadPers γ dd)
          ∗ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)
          ∗ (▷ (mpGet mprops sn ≡ some P)) ⊢
        futureVs γ X d outlives (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
          (mpInsert (mpDelete mprops sn) sn2 Q)))
    ?_ alive dead hal hde
  intro my_alive IH my_dead hal hde
  have hde2 : ∀ k : LtAtom, ¬(de ## (my_dead ∪ {k})) :=
    fun _ h => hde (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left h)
  have hrevfalse : ∀ k : LtAtom,
      revalidated my_alive my_dead k (Borrow al de) = false := by
    intro k
    simp only [revalidated]
    exact decide_eq_false fun h => hde h.2.1
  rw [(future_vs_def γ my_alive my_dead outlives mbs mprops).to_eq,
    (future_vs_def γ my_alive my_dead outlives
      (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn2 Q)).to_eq]
  iintro ⟨Hvs, Halldead, qvs, Heq⟩ %k %hpure #Dead
  icases Heq with #HeqP
  ihave Halldead2 : iprop(∀ d : LtAtom, ⌜d ∈ (my_dead ∪ {k})⌝ -∗ ModuloDeadPers γ d)
      $$ [Halldead]
  · iintro %d %hdin
    rcases LawfulSet.mem_union.mp hdin with h | h
    · ihave M := Halldead $$ %d %h
      iexact M
    · obtain rfl : d = k := LawfulSet.mem_singleton.mp h
      iexact Dead
  by_cases Hin : k ∈ al
  · isplit
    · iintro %hns
      exact (hns (hswell k Hin)).elim
    · have Hinvtrue : invalidated my_alive my_dead k (Borrow al de) = true := by
        simp only [invalidated]
        exact decide_eq_true ⟨hal, hde, Hin⟩
      have Hbldisj : ¬(bl ## (my_dead ∪ {k})) :=
        hpure.2 (bl, k) (hol k Hin)
          (LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr rfl)))
      obtain ⟨x, hx⟩ : ∃ x, x ∈ bl ∩ (my_dead ∪ {k}) :=
        LawfulSet.nonempty_iff.mp fun he =>
          Hbldisj (LawfulSet.disjoint_intersection.mpr he)
      obtain ⟨hexbl, hexd⟩ := LawfulSet.mem_inter.mp hx
      ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨-, Hv⟩
      iintro inval
      icases ((full_borrows_invalidated_via_insert my_alive my_dead k sn2
          (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 Hinvtrue).trans
          later_sep.1) $$ inval with ⟨HQ, inval2⟩
      ihave Dx : iprop(Dead γ x) $$ [Halldead2]
      · ihave M := Halldead2 $$ %x %hexd
        ihave R := (modulo_dead_pers_implies_dead γ x) $$ M
        iexact R
      ihave Pre : iprop((▷ Q) ∗ (∃ j : LtAtom, ⌜j ∈ bl⌝ ∗ Dead γ j)) $$ [HQ Dx]
      · isplitl [HQ]
        · iexact HQ
        · iexists x
          isplitl []
          · ipureintro; exact hexbl
          · iexact Dx
      imod qvs $$ Pre with HP
      ihave inval3 := (full_borrows_invalidated_via_delete my_alive my_dead k sn mbs
        mprops (Borrow al de) P hsn) $$ [$HeqP $inval2 $HP]
      imod Hv $$ inval3 with ⟨reval, vs⟩
      imodintro
      isplitl [reval]
      · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn2
          (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 (hrevfalse k))
        iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
          (Borrow al de) hsn)
        iexact reval
      · iapply (llft_vs_for_unborrow_end_atomic' γ k (my_alive \ {k}) (my_dead ∪ {k})
          outlives mbs mprops bl al de sn sn2 Q hsn hsn2 hol Hin
          (fun h => (LawfulSet.mem_diff.mp h).2 (LawfulSet.mem_singleton.mpr rfl))
          (hde2 k)) $$ vs
  · have hal2 : al ⊆ my_alive \ {k} := fun x hx =>
      LawfulSet.mem_diff.mpr ⟨hal x hx,
        fun hm => Hin ((LawfulSet.mem_singleton.mp hm) ▸ hx)⟩
    isplit
    · iintro %hns
      ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨Hv, -⟩
      ihave Hv2 := Hv $$ %hns
      iapply (IH k hpure.1 (my_dead ∪ {k}) hal2 (hde2 k))
      isplitl [Hv2]
      · iexact Hv2
      · isplitl [Halldead2]
        · iexact Halldead2
        · isplitl [qvs]
          · iexact qvs
          · iexact HeqP
    · ihave Hv := Hvs $$ %k %hpure Dead
      icases Hv with ⟨-, Hv⟩
      iintro inval
      ihave inval2 := (full_borrows_invalidated_via_insert_false my_alive my_dead k sn2
        (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2) $$ inval
      ihave inval3 := (full_borrows_invalidated_via_delete_false my_alive my_dead k sn
        mbs mprops (Borrow al de) hsn (by
          simp only [invalidated]
          exact decide_eq_false fun h => Hin h.2.2)) $$ inval2
      imod Hv $$ inval3 with ⟨reval, vs⟩
      imodintro
      isplitl [reval]
      · iapply (full_borrows_revalidated_via_insert_false my_alive my_dead k sn2
          (bsDelete mbs sn) (mpDelete mprops sn) (Borrow al de) Q hsn2 (hrevfalse k))
        iapply (full_borrows_revalidated_via_delete_false my_alive my_dead k sn mbs mprops
          (Borrow al de) hsn)
        iexact reval
      · iapply (IH k hpure.1 (my_dead ∪ {k}) hal2 (hde2 k))
        isplitl [vs]
        · iexact vs
        · isplitl [Halldead2]
          · iexact Halldead2
          · isplitl [qvs]
            · iexact qvs
            · iexact HeqP

/-! ## The invariant-level unborrow rules -/

/-- `lifetime_internals.unborrow.inner_unborrow_end`. -/
theorem inner_unborrow_end (alive dead blocked : LtAtomSet) (sn : SliceName)
    (bl al de : LtAtomSet) (P Q : IProp GF)
    (hswell_al : swellSet al) (hswell_de : swellSet de) :
    (▷ innerInv γ γo alive dead blocked)
        ∗ OwnBorState γ sn (Unborrow bl al de)
        ∗ slice Nbox sn P
        ∗ (▷ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
                ∗ (∃ k : LtAtom, ⌜k ∈ al⌝ ∗ Dead γ k)
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P))
        ∗ (▷ Q)
      ={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset)}=∗ ∃ sn2 : SliceName,
        (▷ innerInv γ γo alive dead (blocked \ bl))
          ∗ OwnBorState γ sn2 (Borrow al de)
          ∗ slice Nbox sn2 Q
          ∗ ⌜bl ⊆ blocked⌝ := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) :=
    fun _ => by unfold Outlives; infer_instance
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
  have hclose : ∀ (bk : LtAtomSet) (m : GmapBorState) (mp : GmapOf (IProp GF))
      (Pt : IProp GF) (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf alive dead bk ol m → outlivesConsistent dead ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ dead
        ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
        ∗ (▷ futureVs γ alive dead ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ (▷ Outlives γo ol)) ⊢ ▷ innerInv γ γo alive dead bk) := by
    intro bk m mp Pt ol hd hw ho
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
  iintro ⟨Inv, OwnBor, SliceP, qvs, HQ⟩
  icases SliceP with #SliceP
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  icases (BI.persistent_entails_right (agree_bor_state_unborrow γ sn mbs bl al de))
    $$ [$auth $OwnBor] with ⟨%Hmbssn, auth1, OwnBor1⟩
  have hf := hwf.2.2.2.1 sn (Unborrow bl al de) Hmbssn
  have Hbl : bl ⊆ blocked := hf.1
  have Hde : ¬(de ## dead) := hf.2.1
  have Hblalive : bl ⊆ alive := fun x hx => hwf.2.1 x (hf.1 x hx)
  have Hbldead : bl ## dead := fun x ⟨hx1, hx2⟩ => hwf.1 x ⟨Hblalive x hx1, hx2⟩
  have Hal : al ⊆ alive := by
    intro a ha
    by_cases hin : a ∈ alive
    · exact hin
    · refine absurd (hoc (bl, a) (hf.2.2.1 a ha) ?_) (fun hcon => hcon Hbldead)
      rcases LawfulSet.mem_union.mp
        (hf.2.2.2 a (LawfulSet.mem_union.mpr (Or.inl ha))) with h | h
      · exact absurd h hin
      · exact h
  have Hboxmapsn : bmGet (boxmap alive dead mbs) sn = some false := by
    simp only [bmGet, boxmap, Iris.Std.LawfulPartialMap.get?_map]
    rw [show Iris.Std.get? (M := GmapOf) mbs sn = some (Unborrow bl al de) from Hmbssn]
    rfl
  imod (delete_bor_state_unborrow γ sn mbs bl al de) $$ [$auth1 $OwnBor1] with auth2
  have hsde : iprop(slice Nbox sn P
        ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
      |={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset)}=> ∃ Pt' : IProp GF,
        (▷ ▷ (Ptotal ≡ iprop(P ∗ Pt')))
          ∗ (▷ box (M := GmapOf) Nbox (bmDelete (boxmap alive dead mbs) sn) Pt') :=
    Guarding.Lib.slice_delete_empty (M := GmapOf)
      (E := (↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset)) (q := true)
      (f := boxmap alive dead mbs) (P := Ptotal) (Q := P) (γ := sn) (N := Nbox)
      Hboxmapsn
  imod hsde $$ [$SliceP $bx] with ⟨%Ptotal', -, bx2⟩
  have hsif : iprop((▷ Q) ∗ ▷ box (M := GmapOf) Nbox
        (bmDelete (boxmap alive dead mbs) sn) Ptotal') ⊢
      |={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset)}=> ∃ s2 : SliceName,
        ⌜bmGet (bmDelete (boxmap alive dead mbs) sn) s2 = none⌝
          ∗ slice Nbox s2 Q
          ∗ ▷ box (M := GmapOf) Nbox
              (bmInsert (bmDelete (boxmap alive dead mbs) sn) s2 true)
              iprop(Q ∗ Ptotal') :=
    Guarding.Lib.slice_insert_full (M := GmapOf)
      (E := (↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset)) (q := true)
      (f := bmDelete (boxmap alive dead mbs) sn) (P := Ptotal') (Q := Q) (N := Nbox)
      (fun _ h => LawfulSet.mem_union.mpr (Or.inl h))
  imod hsif $$ [$HQ $bx2] with ⟨%sn2, %Hlookup_sn2, Slice2, bx3⟩
  icases Slice2 with #Slice2
  have Hsn2 : bsGet (bsDelete mbs sn) sn2 = none :=
    delete_boxmap_implies_delete_original_is_none alive dead mbs sn sn2 Hlookup_sn2
  imod (alloc_bor_state γ sn2 (bsDelete mbs sn) (Borrow al de) Hsn2) $$ auth2
    with ⟨auth3, OwnBor2⟩
  icases (get_all_modulo_dead_pers γ dead) $$ Mod with ⟨Mod2, Deads⟩
  ihave #eqSlice : iprop(▷ ▷ (mpGet mprops sn ≡ some P)) $$ [slices]
  · iapply (((sep_mono_left (later_intro (P := Guarding.Lib.slice Nbox sn P))).trans
      later_sep.2).trans
      (later_mono (agree_slice_with_map mbs mprops sn (Unborrow bl al de) P hdom Hmbssn)))
    isplitl []
    · iexact SliceP
    · iexact slices
  ihave vs2 : iprop(▷ futureVs γ alive dead outlives
      (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn2 Q)) $$ [vs Deads qvs eqSlice]
  · iapply (later_mono (llft_vs_for_unborrow_end γ alive dead outlives mbs mprops bl al
      de sn sn2 P Q Hmbssn Hsn2 hf.2.2.1 Hal Hde hswell_al))
    inext
    isplitl [vs]
    · iexact vs
    · isplitl [Deads]
      · iexact Deads
      · isplitl [qvs]
        · iexact qvs
        · iexact eqSlice
  ihave slices2 : iprop(▷ [∗map] sn0 ↦ Q0 ∈ mpInsert (mpDelete mprops sn) sn2 Q,
      slice Nbox sn0 Q0) $$ [slices]
  · inext
    iapply (bigSepM_insert_1 (M := GmapOf) (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
      (mpDelete mprops sn) sn2 Q)
    isplitl []
    · iexact Slice2
    · iapply (bigSepM_subseteq (Φ := fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
        (Iris.Std.LawfulPartialMap.delete_subset_self (M := GmapOf)))
      iexact slices
  have hboxeq : boxmap alive dead (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      = bmInsert (bmDelete (boxmap alive dead mbs) sn) sn2 true := by
    rw [boxmap_insert_Borrow, boxmap_delete,
      show decide (al ⊆ alive ∧ ¬(de ## dead)) = true from decide_eq_true ⟨Hal, Hde⟩]
  have hdom2 : Iris.Std.PartialMap.dom (M := GmapOf)
        (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      = Iris.Std.PartialMap.dom (M := GmapOf) (mpInsert (mpDelete mprops sn) sn2 Q) := by
    funext j
    by_cases hj2 : sn2 = j
    · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_eq (M := GmapOf) hj2,
        Option.isSome_some]
    · by_cases hj1 : sn = j
      · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_ne (M := GmapOf) hj2,
          Iris.Std.get?_delete_eq (M := GmapOf) hj1]
        rfl
      · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_ne (M := GmapOf) hj2,
          Iris.Std.get?_delete_ne (M := GmapOf) hj1]
        exact congrFun hdom j
  have hwf2 : mapWf alive dead (blocked \ bl) outlives
      (bsInsert (bsDelete mbs sn) sn2 (Borrow al de)) :=
    map_wf_insert alive dead (blocked \ bl) outlives (bsDelete mbs sn) sn2 al de
      hswell_al hswell_de
      (map_wf_delete_unborrow alive dead blocked bl al de outlives mbs sn Hal Hbl
        Hmbssn hwf)
      hf.2.2.2
  imodintro
  iexists sn2
  isplitl [auth3 Mod2 bx3 vs2 slices2 outl]
  · iapply (hclose (blocked \ bl) (bsInsert (bsDelete mbs sn) sn2 (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn2 Q) iprop(Q ∗ Ptotal') outlives hdom2 hwf2 hoc)
    rw [hboxeq]
    iframe
  · isplitl [OwnBor2]
    · iexact OwnBor2
    · isplitl []
      · iexact Slice2
      · ipureintro
        exact Hbl

/-- `lifetime_internals.unborrow.inner_unborrow_end_at_same_idx`. -/
theorem inner_unborrow_end_at_same_idx (alive dead blocked : LtAtomSet)
    (sn : SliceName) (bl al de : LtAtomSet) (P : IProp GF)
    (hswell_al : swellSet al) (hswell_de : swellSet de) :
    (▷ innerInv γ γo alive dead blocked)
        ∗ OwnBorState γ sn (Unborrow bl al de)
        ∗ slice Nbox sn P
        ∗ (▷ P)
      ={(↑Nbox : CoPset)}=∗
        (▷ innerInv γ γo alive dead (blocked \ bl))
          ∗ OwnBorState γ sn (Borrow al de)
          ∗ ⌜bl ⊆ blocked⌝ := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) :=
    fun _ => by unfold Outlives; infer_instance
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
  have hclose : ∀ (bk : LtAtomSet) (m : GmapBorState) (mp : GmapOf (IProp GF))
      (Pt : IProp GF) (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf alive dead bk ol m → outlivesConsistent dead ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ dead
        ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
        ∗ (▷ futureVs γ alive dead ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ (▷ Outlives γo ol)) ⊢ ▷ innerInv γ γo alive dead bk) := by
    intro bk m mp Pt ol hd hw ho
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
  iintro ⟨Inv, OwnBor, SliceP, HP⟩
  icases SliceP with #SliceP
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives, auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  icases (BI.persistent_entails_right (agree_bor_state_unborrow γ sn mbs bl al de))
    $$ [$auth $OwnBor] with ⟨%Hmbssn, auth1, OwnBor1⟩
  have hf := hwf.2.2.2.1 sn (Unborrow bl al de) Hmbssn
  have Hbl : bl ⊆ blocked := hf.1
  have Hde : ¬(de ## dead) := hf.2.1
  have Hblalive : bl ⊆ alive := fun x hx => hwf.2.1 x (hf.1 x hx)
  have Hbldead : bl ## dead := fun x ⟨hx1, hx2⟩ => hwf.1 x ⟨Hblalive x hx1, hx2⟩
  have Hal : al ⊆ alive := by
    intro a ha
    by_cases hin : a ∈ alive
    · exact hin
    · refine absurd (hoc (bl, a) (hf.2.2.1 a ha) ?_) (fun hcon => hcon Hbldead)
      rcases LawfulSet.mem_union.mp
        (hf.2.2.2 a (LawfulSet.mem_union.mpr (Or.inl ha))) with h | h
      · exact absurd h hin
      · exact h
  have Hboxmapsn : bmGet (boxmap alive dead mbs) sn = some false := by
    simp only [bmGet, boxmap, Iris.Std.LawfulPartialMap.get?_map]
    rw [show Iris.Std.get? (M := GmapOf) mbs sn = some (Unborrow bl al de) from Hmbssn]
    rfl
  have hsf : iprop(slice Nbox sn P ∗ (▷ P)
        ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
      |={(↑Nbox : CoPset)}=> ▷ box (M := GmapOf) Nbox
        (bmInsert (boxmap alive dead mbs) sn true) Ptotal :=
    Guarding.Lib.slice_fill (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
      (f := boxmap alive dead mbs) (γ := sn) (P := Ptotal) (Q := P) (N := Nbox)
      (fun _ h => h) Hboxmapsn
  imod hsf $$ [$SliceP $HP $bx] with bx2
  imod (update_bor_state_unborrow_lts γ sn mbs dead bl al de (Borrow al de))
    $$ [$Mod $auth1 $OwnBor1] with ⟨Mod1, auth2, OwnBor2⟩
  icases (get_all_modulo_dead_pers γ dead) $$ Mod1 with ⟨Mod2, Deads⟩
  ihave #eqSlice : iprop(▷ ▷ (mpGet mprops sn ≡ some P)) $$ [slices]
  · iapply (((sep_mono_left (later_intro (P := Guarding.Lib.slice Nbox sn P))).trans
      later_sep.2).trans
      (later_mono (agree_slice_with_map mbs mprops sn (Unborrow bl al de) P hdom Hmbssn)))
    isplitl []
    · iexact SliceP
    · iexact slices
  ihave vs2 : iprop(▷ futureVs γ alive dead outlives (bsInsert mbs sn (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn P)) $$ [vs Deads eqSlice]
  · iapply (later_mono (llft_vs_for_unborrow_end_at_same_idx γ alive dead outlives mbs
      mprops bl al de sn P Hmbssn hf.2.2.1 Hal Hde hswell_al))
    inext
    isplitl [vs]
    · iexact vs
    · isplitl [Deads]
      · iexact Deads
      · iexact eqSlice
  ihave slices2 : iprop(▷ [∗map] sn0 ↦ Q0 ∈ mpInsert (mpDelete mprops sn) sn P,
      slice Nbox sn0 Q0) $$ [slices]
  · inext
    iapply (bigSepM_insert_1 (M := GmapOf) (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
      (mpDelete mprops sn) sn P)
    isplitl []
    · iexact SliceP
    · iapply (bigSepM_subseteq (Φ := fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
        (Iris.Std.LawfulPartialMap.delete_subset_self (M := GmapOf)))
      iexact slices
  have hboxeq : boxmap alive dead (bsInsert mbs sn (Borrow al de))
      = bmInsert (boxmap alive dead mbs) sn true := by
    rw [boxmap_insert_Borrow,
      show decide (al ⊆ alive ∧ ¬(de ## dead)) = true from decide_eq_true ⟨Hal, Hde⟩]
  have hdom2 :
      Iris.Std.PartialMap.dom (M := GmapOf) (bsInsert mbs sn (Borrow al de))
        = Iris.Std.PartialMap.dom (M := GmapOf) (mpInsert (mpDelete mprops sn) sn P) := by
    funext j
    by_cases hj : sn = j
    · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_eq (M := GmapOf) hj,
        Option.isSome_some]
    · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_ne (M := GmapOf) hj,
        Iris.Std.get?_delete_ne (M := GmapOf) hj]
      exact congrFun hdom j
  have hwf2 : mapWf alive dead (blocked \ bl) outlives
      (bsInsert mbs sn (Borrow al de)) := by
    rw [show bsInsert mbs sn (Borrow al de)
          = bsInsert (bsDelete mbs sn) sn (Borrow al de) from
        (Iris.Std.LawfulPartialMap.insert_delete (M := GmapOf)).symm]
    exact map_wf_insert alive dead (blocked \ bl) outlives (bsDelete mbs sn) sn al de
      hswell_al hswell_de
      (map_wf_delete_unborrow alive dead blocked bl al de outlives mbs sn Hal Hbl
        Hmbssn hwf)
      hf.2.2.2
  imodintro
  isplitl [auth2 Mod2 bx2 vs2 slices2 outl]
  · iapply (hclose (blocked \ bl) (bsInsert mbs sn (Borrow al de))
      (mpInsert (mpDelete mprops sn) sn P) Ptotal outlives hdom2 hwf2 hoc)
    rw [hboxeq]
    iframe
  · isplitl [OwnBor2]
    · iexact OwnBor2
    · ipureintro
      exact Hbl

/-- `lifetime_internals.unborrow.inner_unborrow_atomic`. -/
theorem inner_unborrow_atomic (alive dead blocked : LtAtomSet)
    (outlives : OutlivesSet) (sn : SliceName) (bl al de : LtAtomSet) (P : IProp GF)
    (hal : al ⊆ alive) (hde : ¬(de ## dead))
    (hol : ∀ k : LtAtom, k ∈ al → (bl, k) ∈ outlives) :
    (▷ innerInv γ γo alive dead blocked)
        ∗ Outlives γo outlives
        ∗ OwnBorState γ sn (Borrow al de)
        ∗ slice Nbox sn P
      ={(↑Nbox : CoPset),(∅ : CoPset)}=∗ (▷ P)
        ∗ (∀ Q : IProp GF,
            (▷ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
                ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P))
              ∗ (▷ Q)
            ={(∅ : CoPset),(↑Nbox : CoPset)}=∗ ∃ sn2 : SliceName,
              (▷ innerInv γ γo alive dead blocked)
                ∗ Outlives γo outlives
                ∗ OwnBorState γ sn2 (Borrow al de)
                ∗ slice Nbox sn2 Q) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited GmapBorState := ⟨∅⟩
  haveI : Inhabited (GmapOf (IProp GF)) := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI hta : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) :=
    fun _ => by unfold AuthBorState iOwnLt; infer_instance
  haveI htm : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) :=
    fun _ => by unfold ModuloDead iOwnLt; infer_instance
  haveI hto : ∀ o, BI.Timeless (Outlives (GF := GF) γo o) :=
    fun _ => by unfold Outlives; infer_instance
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
  have hclose : ∀ (m : GmapBorState) (mp : GmapOf (IProp GF))
      (Pt : IProp GF) (ol : OutlivesSet),
      Iris.Std.PartialMap.dom (M := GmapOf) m = Iris.Std.PartialMap.dom (M := GmapOf) mp →
      mapWf alive dead blocked ol m → outlivesConsistent dead ol →
      (iprop(AuthBorState γ m ∗ ModuloDead γ dead
        ∗ (▷ box (M := GmapOf) Nbox (boxmap alive dead m) Pt)
        ∗ (▷ futureVs γ alive dead ol m mp)
        ∗ (▷ [∗map] sn0 ↦ Q0 ∈ mp, slice Nbox sn0 Q0)
        ∗ Outlives γo ol) ⊢ ▷ innerInv γ γo alive dead blocked) := by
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
  iintro ⟨Inv, Outl, OwnBor, SliceP⟩
  icases SliceP with #SliceP
  icases hopen $$ Inv
    with ⟨%mbs, %mprops, %Ptotal, %outlives', auth, Mod, bx, vs, pures, slices, outl⟩
  imod pures with %pures
  obtain ⟨hdom, hwf, hoc⟩ := pures
  imod auth with auth
  imod Mod with Mod
  imod outl with outl
  icases (BI.persistent_entails_right (outlives_agree γo outlives outlives'))
    $$ [$Outl $outl] with ⟨%hoeq, Outl1, outl1⟩
  subst hoeq
  have Hdisj : alive ## dead := hwf.1
  have Hdisj_al_dead : al ## dead := LawfulSet.disjoint_subset_left hal Hdisj
  icases (BI.persistent_entails_right
      (agree_bor_state_borrow_lts γ sn mbs dead al de Hdisj_al_dead))
    $$ [$Mod $auth $OwnBor] with ⟨⟨%de', %hagree⟩, Mod1, auth1, OwnBor1⟩
  obtain ⟨Hmbssn, Hrel_de⟩ := hagree
  have Hde' : ¬(de' ## dead) := by
    rcases Hrel_de with h | h
    · exact h ▸ hde
    · exact h.1
  have hswell_al : swellSet al :=
    swell_set_of_map_wf alive dead blocked outlives mbs sn al de' hwf Hmbssn
  have hswell_de' : swellSet de' :=
    swell_set_of_map_wf_de alive dead blocked outlives mbs sn al de' hwf Hmbssn
  have halde' : (al ∪ de') ⊆ (alive ∪ dead) :=
    (hwf.2.2.2.1 sn (Borrow al de') Hmbssn).1
  have Hboxtrue : bmGet (boxmap alive dead mbs) sn = some true := by
    simp only [bmGet, boxmap, Iris.Std.LawfulPartialMap.get?_map]
    rw [show Iris.Std.get? (M := GmapOf) mbs sn = some (Borrow al de') from Hmbssn,
      Option.map_some]
    exact congrArg some (decide_eq_true ⟨hal, Hde'⟩)
  have hsdf : iprop(slice Nbox sn P
        ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal) ⊢
      |={(↑Nbox : CoPset)}=> ∃ Pt' : IProp GF, (▷ P)
        ∗ (▷ ▷ (Ptotal ≡ iprop(P ∗ Pt')))
        ∗ (▷ box (M := GmapOf) Nbox (bmDelete (boxmap alive dead mbs) sn) Pt') :=
    Guarding.Lib.slice_delete_full (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
      (f := boxmap alive dead mbs) (P := Ptotal) (Q := P) (γ := sn) (N := Nbox)
      (fun _ h => h) Hboxtrue
  imod hsdf $$ [$SliceP $bx] with ⟨%Ptotal', HP, -, bx2⟩
  imod (fupd_mask_subseteq (E1 := (↑Nbox : CoPset)) (E2 := (∅ : CoPset))
    LawfulSet.empty_subset) with Upd
  imodintro
  isplitl [HP]
  · iexact HP
  · iintro %Q ⟨qvs, HQ⟩
    imod Upd with -
    have hsif : iprop((▷ Q) ∗ ▷ box (M := GmapOf) Nbox
          (bmDelete (boxmap alive dead mbs) sn) Ptotal') ⊢
        |={(↑Nbox : CoPset)}=> ∃ s2 : SliceName,
          ⌜bmGet (bmDelete (boxmap alive dead mbs) sn) s2 = none⌝
            ∗ slice Nbox s2 Q
            ∗ ▷ box (M := GmapOf) Nbox
                (bmInsert (bmDelete (boxmap alive dead mbs) sn) s2 true)
                iprop(Q ∗ Ptotal') :=
      Guarding.Lib.slice_insert_full (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
        (f := bmDelete (boxmap alive dead mbs) sn) (P := Ptotal') (Q := Q) (N := Nbox)
        (fun _ h => h)
    imod hsif $$ [$HQ $bx2] with ⟨%sn2, %Hlookup_sn2, Slice2, bx3⟩
    icases Slice2 with #Slice2
    have Hsn2 : bsGet (bsDelete mbs sn) sn2 = none :=
      delete_boxmap_implies_delete_original_is_none alive dead mbs sn sn2 Hlookup_sn2
    imod (delete_bor_state_borrow_lts γ sn mbs dead al de Hdisj_al_dead)
      $$ [$Mod1 $auth1 $OwnBor1] with ⟨Mod2, auth2⟩
    imod (alloc_bor_state2 γ sn2 (bsDelete mbs sn) dead al de de' Hsn2 Hrel_de)
      $$ [$Mod2 $auth2] with ⟨Mod3, auth3, OwnBor2⟩
    icases (get_all_modulo_dead_pers γ dead) $$ Mod3 with ⟨Mod4, Deads⟩
    ihave #eqSlice : iprop(▷ ▷ (mpGet mprops sn ≡ some P)) $$ [slices]
    · iapply (((sep_mono_left (later_intro (P := Guarding.Lib.slice Nbox sn P))).trans
        later_sep.2).trans
        (later_mono (agree_slice_with_map mbs mprops sn (Borrow al de') P hdom Hmbssn)))
      isplitl []
      · iexact SliceP
      · iexact slices
    ihave vs2 : iprop(▷ futureVs γ alive dead outlives
        (bsInsert (bsDelete mbs sn) sn2 (Borrow al de'))
        (mpInsert (mpDelete mprops sn) sn2 Q)) $$ [vs Deads qvs eqSlice]
    · iapply (later_mono (llft_vs_for_unborrow_end_atomic γ alive dead outlives mbs mprops
        bl al de' sn sn2 P Q Hmbssn Hsn2 hol hal Hde' hswell_al))
      inext
      isplitl [vs]
      · iexact vs
      · isplitl [Deads]
        · iexact Deads
        · isplitl [qvs]
          · iexact qvs
          · iexact eqSlice
    ihave slices2 : iprop(▷ [∗map] sn0 ↦ Q0 ∈ mpInsert (mpDelete mprops sn) sn2 Q,
        slice Nbox sn0 Q0) $$ [slices]
    · inext
      iapply (bigSepM_insert_1 (M := GmapOf)
        (fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0) (mpDelete mprops sn) sn2 Q)
      isplitl []
      · iexact Slice2
      · iapply (bigSepM_subseteq (Φ := fun sn0 Q0 => Guarding.Lib.slice Nbox sn0 Q0)
          (Iris.Std.LawfulPartialMap.delete_subset_self (M := GmapOf)))
        iexact slices
    have hboxeq : boxmap alive dead (bsInsert (bsDelete mbs sn) sn2 (Borrow al de'))
        = bmInsert (bmDelete (boxmap alive dead mbs) sn) sn2 true := by
      rw [boxmap_insert_Borrow, boxmap_delete,
        show decide (al ⊆ alive ∧ ¬(de' ## dead)) = true from decide_eq_true ⟨hal, Hde'⟩]
    have hdom2 : Iris.Std.PartialMap.dom (M := GmapOf)
          (bsInsert (bsDelete mbs sn) sn2 (Borrow al de'))
        = Iris.Std.PartialMap.dom (M := GmapOf)
          (mpInsert (mpDelete mprops sn) sn2 Q) := by
      funext j
      by_cases hj2 : sn2 = j
      · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_eq (M := GmapOf) hj2,
          Option.isSome_some]
      · by_cases hj1 : sn = j
        · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_ne (M := GmapOf) hj2,
            Iris.Std.get?_delete_eq (M := GmapOf) hj1]
          rfl
        · simp only [Iris.Std.PartialMap.dom, Iris.Std.get?_insert_ne (M := GmapOf) hj2,
            Iris.Std.get?_delete_ne (M := GmapOf) hj1]
          exact congrFun hdom j
    have hwf2 : mapWf alive dead blocked outlives
        (bsInsert (bsDelete mbs sn) sn2 (Borrow al de')) :=
      map_wf_insert alive dead blocked outlives (bsDelete mbs sn) sn2 al de'
        hswell_al hswell_de'
        (map_wf_delete alive dead blocked outlives mbs sn hwf) halde'
    imodintro
    iexists sn2
    isplitl [auth3 Mod4 bx3 vs2 slices2 outl1]
    · iapply (hclose (bsInsert (bsDelete mbs sn) sn2 (Borrow al de'))
        (mpInsert (mpDelete mprops sn) sn2 Q) iprop(Q ∗ Ptotal') outlives hdom2 hwf2 hoc)
      rw [hboxeq]
      iframe
    · isplitl [Outl1]
      · iexact Outl1
      · isplitl [OwnBor2]
        · iexact OwnBor2
        · iexact Slice2

/-! ## The outer wrappers -/

/-- `lifetime_internals.unborrow.outer_unborrow_start`. -/
theorem outer_unborrow_start (alive dead blocked : LtAtomSet) (outlives : OutlivesSet)
    (sn : SliceName) (bl al de : LtAtomSet) (P : IProp GF)
    (hal : al ⊆ alive) (hdewf : de ⊆ alive ∪ dead) (hde : ¬(de ## dead))
    (hbl : bl ## blocked) (hblalive : bl ⊆ alive)
    (hol : ∀ k : LtAtom, k ∈ al → (bl, k) ∈ outlives) :
    Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ Outlives γo outlives
        ∗ OwnBorState γ sn (Borrow al de)
        ∗ slice Nbox sn P
      ={(↑Nbox : CoPset)}=∗
        Delayed γd none
          ∗ (▷ outerInv γ γo γd alive dead (blocked ∪ bl))
          ∗ Outlives γo outlives
          ∗ OwnBorState γ sn (Unborrow bl al de)
          ∗ (▷ P) := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right (sep_mono_left later_exists.2)).trans ?_
  refine (sep_mono_right sep_exists_right.1).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right (sep_mono_left later_sep.1)).trans ?_
  iintro ⟨Delay, ⟨D, Inv⟩, Outl, OwnBor, Sl⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delay]
    with ⟨%heq, D3, Delay2⟩
  subst heq
  imod (inner_unborrow_start γ γo alive dead blocked outlives sn bl al de P hal hdewf
    hde hbl hblalive hol) $$ [$Inv $Outl $OwnBor $Sl] with ⟨Inv2, Outl2, OwnBor2, HP⟩
  imodintro
  isplitl [Delay2]
  · iexact Delay2
  · isplitl [D3 Inv2]
    · inext
      iexists (none : Option (LtAtom × LtAtomSet))
      isplitl [D3]
      · iexact D3
      · iexact Inv2
    · iframe

/-- `lifetime_internals.unborrow.outer_unborrow_end`. -/
theorem outer_unborrow_end (alive dead blocked : LtAtomSet) (sn : SliceName)
    (bl al de : LtAtomSet) (P Q : IProp GF)
    (hswell_al : swellSet al) (hswell_de : swellSet de) :
    Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ OwnBorState γ sn (Unborrow bl al de)
        ∗ slice Nbox sn P
        ∗ (▷ ((▷ Q) ∗ (∃ k : LtAtom, ⌜k ∈ bl⌝ ∗ Dead γ k)
                ∗ (∃ k : LtAtom, ⌜k ∈ al⌝ ∗ Dead γ k)
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P))
        ∗ (▷ Q)
      ={(↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset)}=∗ ∃ sn2 : SliceName,
        Delayed γd none
          ∗ (▷ outerInv γ γo γd alive dead (blocked \ bl))
          ∗ OwnBorState γ sn2 (Borrow al de)
          ∗ slice Nbox sn2 Q
          ∗ ⌜bl ⊆ blocked⌝ := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right (sep_mono_left later_exists.2)).trans ?_
  refine (sep_mono_right sep_exists_right.1).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right (sep_mono_left later_sep.1)).trans ?_
  iintro ⟨Delay, ⟨D, Inv⟩, OwnBor, Sl, qvs, HQ⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delay]
    with ⟨%heq, D3, Delay2⟩
  subst heq
  imod (inner_unborrow_end γ γo alive dead blocked sn bl al de P Q hswell_al hswell_de)
    $$ [$Inv $OwnBor $Sl $qvs $HQ] with ⟨%sn2, Inv2, OwnBor2, Sl2, %hblsub⟩
  imodintro
  iexists sn2
  isplitl [Delay2]
  · iexact Delay2
  · isplitl [D3 Inv2]
    · inext
      iexists (none : Option (LtAtom × LtAtomSet))
      isplitl [D3]
      · iexact D3
      · iexact Inv2
    · isplitl [OwnBor2]
      · iexact OwnBor2
      · isplitl [Sl2]
        · iexact Sl2
        · ipureintro
          exact hblsub

/-- `lifetime_internals.unborrow.outer_unborrow_end_at_same_idx`. -/
theorem outer_unborrow_end_at_same_idx (alive dead blocked : LtAtomSet)
    (sn : SliceName) (bl al de : LtAtomSet) (P : IProp GF)
    (hswell_al : swellSet al) (hswell_de : swellSet de) :
    Delayed γd none
        ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ OwnBorState γ sn (Unborrow bl al de)
        ∗ slice Nbox sn P
        ∗ (▷ P)
      ={(↑Nbox : CoPset)}=∗
        Delayed γd none
          ∗ (▷ outerInv γ γo γd alive dead (blocked \ bl))
          ∗ OwnBorState γ sn (Borrow al de)
          ∗ ⌜bl ⊆ blocked⌝ := by
  haveI hts : ∀ d : Option (LtAtom × LtAtomSet), BI.Timeless (Delayed (GF := GF) γd d) :=
    fun _ => by unfold Delayed; infer_instance
  refine entails_wand ?_
  simp only [outerInv]
  refine (sep_mono_right (sep_mono_left later_exists.2)).trans ?_
  refine (sep_mono_right sep_exists_right.1).trans ?_
  refine sep_exists_left.1.trans (exists_elim fun opt_k => ?_)
  refine (sep_mono_right (sep_mono_left later_sep.1)).trans ?_
  iintro ⟨Delay, ⟨D, Inv⟩, OwnBor, Sl, HP⟩
  imod D with D2
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D2 $Delay]
    with ⟨%heq, D3, Delay2⟩
  subst heq
  imod (inner_unborrow_end_at_same_idx γ γo alive dead blocked sn bl al de P hswell_al
    hswell_de) $$ [$Inv $OwnBor $Sl $HP] with ⟨Inv2, OwnBor2, %hblsub⟩
  imodintro
  isplitl [Delay2]
  · iexact Delay2
  · isplitl [D3 Inv2]
    · inext
      iexists (none : Option (LtAtom × LtAtomSet))
      isplitl [D3]
      · iexact D3
      · iexact Inv2
    · isplitl [OwnBor2]
      · iexact OwnBor2
      · ipureintro
        exact hblsub

end FullBorrows

end VerusBelt.Lifetime.Internals

