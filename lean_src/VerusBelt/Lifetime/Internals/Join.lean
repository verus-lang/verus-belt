/-
Port of `src/lambda_verus/lifetime/lifetime_internals/join.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.join` — joining two full borrows

Two full borrows of `P` and `Q` over the *same* lifetime set `al` combine into a single
full borrow of `P ∗ Q`.  The two old slices are deleted and a fresh one is allocated,
hence the existential over `sn` in `inner_join` / `outer_join`.

Because the two borrows may record different "dead" sets `de1'` / `de2'` internally, the
hypotheses of the `*_preserved_in_join` lemmas carry the two `de = deᵢ' ∨ …`
compatibility disjunctions produced by `Ra.agree_bor_state_borrow_lts`.
-/

namespace VerusBelt.Lifetime.Internals

-- As in `Inv.lean`: `slice`/`box` are the guarding-based fork, not the upstream ones.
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

/-- Transfer of `invalidated … = false` along the `de`/`de₀` compatibility disjunction
produced by `Ra.agree_bor_state_borrow_lts`; Rocq discharges this inline with
`bool_decide_eq_false` + `set_solver`. -/
theorem invalidated_false_of_rel (alive dead al de de₀ : LtAtomSet) (k : LtAtom)
    (hrel : de = de₀ ∨ (¬(de₀ ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead))
    (hfalse : invalidated alive dead k (Borrow al de) = false) :
    invalidated alive dead k (Borrow al de₀) = false := by
  simp only [invalidated, decide_eq_false_iff_not] at hfalse ⊢
  rcases hrel with rfl | ⟨_, h2, _⟩
  · exact hfalse
  · exact fun h => hfalse ⟨h.1, h2, h.2.2⟩

/-- Transfer of `revalidated … = true` along the `de`/`de₀` compatibility disjunction;
the second disjunct is contradictory here, since `revalidated` requires `de ## dead`. -/
theorem revalidated_true_of_rel (alive dead al de de₀ : LtAtomSet) (k : LtAtom)
    (hrel : de = de₀ ∨ (¬(de₀ ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead))
    (htrue : revalidated alive dead k (Borrow al de) = true) :
    revalidated alive dead k (Borrow al de₀) = true := by
  simp only [revalidated, decide_eq_true_eq] at htrue ⊢
  rcases hrel with rfl | ⟨_, h2, _⟩
  · exact htrue
  · exact absurd htrue.2.1 h2

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.join.full_borrows_invalidated_preserved_in_join`. -/
theorem full_borrows_invalidated_preserved_in_join (sn1 sn2 sn : SliceName)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (P Q : IProp GF)
    (alive dead : LtAtomSet) (k : LtAtom) (al de de1' de2' : LtAtomSet)
    (hdel : bsGet (bsDelete (bsDelete mbs sn1) sn2) sn = none) (hne : sn1 ≠ sn2)
    (hmbssn1 : bsGet mbs sn1 = some (Borrow al de1'))
    (hmbssn2 : bsGet mbs sn2 = some (Borrow al de2'))
    (hrel_de1 : de = de1' ∨ (¬(de1' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead))
    (hrel_de2 : de = de2' ∨ (¬(de2' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead)) :
    ▷ (mpGet mprops sn1 ≡ some P) ∗ ▷ (mpGet mprops sn2 ≡ some Q)
        ∗ ▷ fullBorrowsInvalidatedVia alive dead k
            (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
            (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q)) ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops := by
  have hd1sn2 : bsGet (bsDelete mbs sn1) sn2 = some (Borrow al de2') := by
    rw [bsGet_delete_ne hne]; exact hmbssn2
  have hmpd : mpGet (mpDelete mprops sn1) sn2 = mpGet mprops sn2 :=
    Iris.Std.get?_delete_ne (M := GmapOf) hne
  cases hinvbool : invalidated alive dead k (Borrow al de)
  · refine sep_elim_right.trans (sep_elim_right.trans ?_)
    refine (full_borrows_invalidated_via_insert_false alive dead k sn
      (bsDelete (bsDelete mbs sn1) sn2) (mpDelete (mpDelete mprops sn1) sn2)
      (Borrow al de) iprop(P ∗ Q) hdel).trans ?_
    refine (full_borrows_invalidated_via_delete_false alive dead k sn2 (bsDelete mbs sn1)
      (mpDelete mprops sn1) (Borrow al de2') hd1sn2
      (invalidated_false_of_rel alive dead al de de2' k hrel_de2 hinvbool)).trans ?_
    exact full_borrows_invalidated_via_delete_false alive dead k sn1 mbs mprops
      (Borrow al de1') hmbssn1
      (invalidated_false_of_rel alive dead al de de1' k hrel_de1 hinvbool)
  · refine Entails.trans ?_ (full_borrows_invalidated_via_delete alive dead k sn1 mbs
      mprops (Borrow al de1') P hmbssn1)
    refine sep_mono_right ?_
    refine (sep_mono_right ((full_borrows_invalidated_via_insert alive dead k sn
      (bsDelete (bsDelete mbs sn1) sn2) (mpDelete (mpDelete mprops sn1) sn2)
      (Borrow al de) iprop(P ∗ Q) hdel hinvbool).trans
      (later_sep.1.trans (sep_mono_left later_sep.1)))).trans ?_
    refine Entails.trans ?_ (sep_mono_left (full_borrows_invalidated_via_delete alive dead
      k sn2 (bsDelete mbs sn1) (mpDelete mprops sn1) (Borrow al de2') Q hd1sn2))
    rw [hmpd]
    iintro ⟨heq, ⟨p, q⟩, d⟩
    iframe heq d q p

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.join.full_borrows_revalidated_preserved_in_join`. -/
theorem full_borrows_revalidated_preserved_in_join (sn sn1 sn2 : SliceName)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (P Q : IProp GF)
    (alive dead : LtAtomSet) (k : LtAtom) (al de de1' de2' : LtAtomSet)
    (hdel : bsGet (bsDelete (bsDelete mbs sn1) sn2) sn = none) (hne : sn1 ≠ sn2)
    (hmbssn1 : bsGet mbs sn1 = some (Borrow al de1'))
    (hmbssn2 : bsGet mbs sn2 = some (Borrow al de2'))
    (hrel_de1 : de = de1' ∨ (¬(de1' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead))
    (hrel_de2 : de = de2' ∨ (¬(de2' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead)) :
    ▷ (mpGet mprops sn1 ≡ some P) ∗ ▷ (mpGet mprops sn2 ≡ some Q)
        ∗ ▷ fullBorrowsRevalidatedVia alive dead k mbs mprops ⊢
      ▷ fullBorrowsRevalidatedVia alive dead k
        (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
        (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q)) := by
  have hd1sn2 : bsGet (bsDelete mbs sn1) sn2 = some (Borrow al de2') := by
    rw [bsGet_delete_ne hne]; exact hmbssn2
  have hmpd : mpGet (mpDelete mprops sn1) sn2 = mpGet mprops sn2 :=
    Iris.Std.get?_delete_ne (M := GmapOf) hne
  cases hinvbool : revalidated alive dead k (Borrow al de)
  · refine sep_elim_right.trans (sep_elim_right.trans ?_)
    refine (full_borrows_revalidated_via_delete_false alive dead k sn1 mbs mprops
      (Borrow al de1') hmbssn1).trans ?_
    refine (full_borrows_revalidated_via_delete_false alive dead k sn2 (bsDelete mbs sn1)
      (mpDelete mprops sn1) (Borrow al de2') hd1sn2).trans ?_
    exact full_borrows_revalidated_via_insert_false alive dead k sn
      (bsDelete (bsDelete mbs sn1) sn2) (mpDelete (mpDelete mprops sn1) sn2)
      (Borrow al de) iprop(P ∗ Q) hdel hinvbool
  · refine Entails.trans ?_ (full_borrows_revalidated_via_insert alive dead k sn
      (bsDelete (bsDelete mbs sn1) sn2) (mpDelete (mpDelete mprops sn1) sn2)
      (Borrow al de) iprop(P ∗ Q) hdel)
    refine Entails.trans ?_ (sep_mono_right later_sep.2)
    iintro ⟨heq1, heq2, fbr⟩
    ihave H1 : iprop(▷ fullBorrowsRevalidatedVia alive dead k (bsDelete mbs sn1)
        (mpDelete mprops sn1) ∗ ▷ P) $$ [heq1 fbr]
    · iapply (full_borrows_revalidated_via_delete alive dead k sn1 mbs mprops
        (Borrow al de1') P hmbssn1
        (revalidated_true_of_rel alive dead al de de1' k hrel_de1 hinvbool))
      iframe heq1 fbr
    icases H1 with ⟨fbr1, p⟩
    ihave H2 : iprop(▷ fullBorrowsRevalidatedVia alive dead k
        (bsDelete (bsDelete mbs sn1) sn2) (mpDelete (mpDelete mprops sn1) sn2) ∗ ▷ Q)
        $$ [heq2 fbr1]
    · iapply (full_borrows_revalidated_via_delete alive dead k sn2 (bsDelete mbs sn1)
        (mpDelete mprops sn1) (Borrow al de2') Q hd1sn2
        (revalidated_true_of_rel alive dead al de de2' k hrel_de2 hinvbool))
      rw [hmpd]
      iframe heq2 fbr1
    icases H2 with ⟨fbr2, q⟩
    iframe fbr2 p q

omit [Iris.BoxG GF] in
/-- `lifetime_internals.join.llfb_fb_vs_join`. -/
theorem llfb_fb_vs_join (sn sn1 sn2 : SliceName) (mbs : GmapBorState)
    (alive dead al de de1' de2' : LtAtomSet) (outlives : OutlivesSet)
    (mprops : GmapOf (IProp GF)) (P Q : IProp GF)
    (hdel : bsGet (bsDelete (bsDelete mbs sn1) sn2) sn = none) (hne : sn1 ≠ sn2)
    (hmbssn1 : bsGet mbs sn1 = some (Borrow al de1'))
    (hmbssn2 : bsGet mbs sn2 = some (Borrow al de2'))
    (hrel_de1 : de = de1' ∨ (¬(de1' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead))
    (hrel_de2 : de = de2' ∨ (¬(de2' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead)) :
    futureVs γ alive dead outlives mbs mprops
        ∗ ▷ (mpGet mprops sn1 ≡ some P) ∗ ▷ (mpGet mprops sn2 ≡ some Q) ⊢
      futureVs γ alive dead outlives
        (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
        (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q)) := by
  revert hrel_de1 hrel_de2 dead
  refine set_ind_strong
    (fun alive => ∀ dead,
      (de = de1' ∨ (¬(de1' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead)) →
      (de = de2' ∨ (¬(de2' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead)) →
      (futureVs γ alive dead outlives mbs mprops ∗ ▷ (mpGet mprops sn1 ≡ some P)
          ∗ ▷ (mpGet mprops sn2 ≡ some Q) ⊢
        futureVs γ alive dead outlives
          (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
          (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q)))) ?_ alive
  intro X IH dead hrel1 hrel2
  -- The `de`/`deᵢ'` relations have to be re-established at `(X \ {k}, dead ∪ {k})`;
  -- Rocq does this with `replace … with (my_alive ∪ my_dead)` + `set_solver`.
  have hstep : ∀ (de₀ : LtAtomSet) (x : LtAtom),
      (de = de₀ ∨ (¬(de₀ ## dead) ∧ ¬(de ## dead) ∧ de ⊆ X ∪ dead)) →
      (de = de₀ ∨ (¬(de₀ ## (dead ∪ {x})) ∧ ¬(de ## (dead ∪ {x}))
        ∧ de ⊆ (X \ {x}) ∪ (dead ∪ {x}))) := by
    intro de₀ x hrel
    rcases hrel with rfl | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hd => h1 (LawfulSet.disjoint_subset_right
        LawfulSet.union_subset_left hd),
        fun hd => h2 (LawfulSet.disjoint_subset_right LawfulSet.union_subset_left hd), ?_⟩
      intro y hy
      rcases Decidable.em (y = x) with hyx | hyx
      · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr
          (Or.inr (LawfulSet.mem_singleton.mpr hyx))))
      · rcases LawfulSet.mem_union.mp (h3 y hy) with h | h
        · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr
            ⟨h, fun hm => hyx (LawfulSet.mem_singleton.mp hm)⟩))
        · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_union.mpr (Or.inl h)))
  rw [(future_vs_def γ X dead outlives mbs mprops).to_eq,
    (future_vs_def γ X dead outlives
      (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
      (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q))).to_eq]
  iintro ⟨Hvs, #Heq1, #Heq2⟩ %k %hpure #Dead
  ihave Hvs2 := Hvs $$ %k %hpure Dead
  isplit
  · iintro %hns
    icases Hvs2 with ⟨HvsL, -⟩
    ihave R := HvsL $$ %hns
    iapply (IH k hpure.1 (dead ∪ {k}) (hstep de1' k hrel1) (hstep de2' k hrel2))
    iframe R Heq1 Heq2
  · iintro inval
    icases Hvs2 with ⟨-, HvsR⟩
    ihave inval2 : iprop(▷ fullBorrowsInvalidatedVia X dead k mbs mprops) $$ [inval]
    · iapply (full_borrows_invalidated_preserved_in_join sn1 sn2 sn mbs mprops P Q X dead
        k al de de1' de2' hdel hne hmbssn1 hmbssn2 hrel1 hrel2)
      iframe Heq1 Heq2 inval
    imod HvsR $$ inval2 with ⟨reval, Hvs3⟩
    imodintro
    isplitl [reval]
    · iapply (full_borrows_revalidated_preserved_in_join sn sn1 sn2 mbs mprops P Q X dead
        k al de de1' de2' hdel hne hmbssn1 hmbssn2 hrel1 hrel2)
      iframe Heq1 Heq2 reval
    · iapply (IH k hpure.1 (dead ∪ {k}) (hstep de1' k hrel1) (hstep de2' k hrel2))
      iframe Hvs3 Heq1 Heq2

/-- `lifetime_internals.join.inner_join`. -/
theorem inner_join (alive dead blocked : LtAtomSet) (sn1 sn2 : SliceName)
    (al de : LtAtomSet) (P Q : IProp GF) (hswellde : swellSet de)
    (hwfde : de ⊆ alive ∪ dead) :
    (▷ innerInv γ γo alive dead blocked) ∗ OwnBorState γ sn1 (Borrow al de)
        ∗ OwnBorState γ sn2 (Borrow al de)
        ∗ slice Nbox sn1 P ∗ slice Nbox sn2 Q ⊢
      |={(↑Nbox : CoPset)}=> ∃ sn : SliceName,
        (▷ innerInv γ γo alive dead blocked) ∗ OwnBorState γ sn (Borrow al de)
          ∗ slice Nbox sn iprop(P ∗ Q) := by
  haveI : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) := fun m => by
    unfold AuthBorState iOwnLt; infer_instance
  haveI : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) := fun d => by
    unfold ModuloDead iOwnLt; infer_instance
  iintro ⟨Inv, OwnBor1, OwnBor2, #Sl1, #Sl2⟩
  rcases Decidable.em (al ## dead) with hdisj | hnotdisj
  · iunfold innerInv at Inv
    icases Inv with ⟨%mbs, %mprops, %Ptotal, %olv, >auth, >Modulo, box, vs, >%pures,
      #slices, outlives⟩
    icases (BI.persistent_entails_right (agree_bor_state_borrow_lts γ sn1 mbs dead al de
        hdisj)) $$ [$Modulo $auth $OwnBor1]
      with ⟨⟨%de1', %⟨hmbssn1, hrel1⟩⟩, M1, a1, O1⟩
    icases (BI.persistent_entails_right (agree_bor_state_borrow_lts γ sn2 mbs dead al de
        hdisj)) $$ [$M1 $a1 $OwnBor2]
      with ⟨⟨%de2', %⟨hmbssn2, hrel2⟩⟩, M2, a2, O2⟩
    icases (BI.persistent_entails_right (distinct_bor_state_borrow_borrow_lts γ sn1 sn2
        al de al de dead hdisj hdisj)) $$ [$M2 $O1 $O2] with ⟨%hne, M3, O3, O4⟩
    -- `b` is computed from `de`, but the box map records `deᵢ'`; the two agree because
    -- of the `de`/`deᵢ'` compatibility disjunctions (Rocq: `bool_decide_equiv`).
    have hiff : ∀ de₀ : LtAtomSet, (de = de₀ ∨ (¬(de₀ ## dead) ∧ ¬(de ## dead))) →
        ((al ⊆ alive ∧ ¬(de₀ ## dead)) ↔ (al ⊆ alive ∧ ¬(de ## dead))) := by
      intro de₀ hrel
      rcases hrel with rfl | ⟨h1, h2⟩
      · exact Iff.rfl
      · exact ⟨fun h => ⟨h.1, h2⟩, fun h => ⟨h.1, h1⟩⟩
    have hbf1 : Iris.Std.get? (M := GmapOf) (boxmap alive dead mbs) sn1
        = some (decide (al ⊆ alive ∧ ¬(de ## dead))) := by
      simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
      rw [show Iris.Std.get? (M := GmapOf) mbs sn1 = some (Borrow al de1') from hmbssn1]
      exact congrArg some (bool_decide_equiv _ _ (hiff de1' hrel1))
    have hbf2 : Iris.Std.get? (M := GmapOf) (boxmap alive dead mbs) sn2
        = some (decide (al ⊆ alive ∧ ¬(de ## dead))) := by
      simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
      rw [show Iris.Std.get? (M := GmapOf) mbs sn2 = some (Borrow al de2') from hmbssn2]
      exact congrArg some (bool_decide_equiv _ _ (hiff de2' hrel2))
    have hsc : slice Nbox sn1 P ∗ slice Nbox sn2 Q
          ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal ⊢
        |={(↑Nbox : CoPset)}=> ∃ sn : SliceName,
          ⌜bmGet (bmDelete (bmDelete (boxmap alive dead mbs) sn1) sn2) sn = none⌝
            ∗ slice Nbox sn iprop(P ∗ Q)
            ∗ ▷ box (M := GmapOf) Nbox
                (bmInsert (bmDelete (bmDelete (boxmap alive dead mbs) sn1) sn2) sn
                  (decide (al ⊆ alive ∧ ¬(de ## dead)))) Ptotal :=
      Guarding.Lib.slice_combine (M := GmapOf) (↑Nbox : CoPset) (q := true)
        (f := boxmap alive dead mbs) (P := Ptotal) (Q1 := P) (Q2 := Q)
        (γ1 := sn1) (γ2 := sn2) (b := decide (al ⊆ alive ∧ ¬(de ## dead))) (N := Nbox)
        (fun _ hx => hx) hne hbf1 hbf2
    imod hsc $$ [$Sl1 $Sl2 $box] with ⟨%sn, %hmd, #Sl3, box2⟩
    have hdel : bsGet (bsDelete (bsDelete mbs sn1) sn2) sn = none :=
      delete_delete_boxmap_helper4 sn sn1 sn2 alive dead mbs hmd
    imod (delete_bor_state_borrow_lts γ sn1 mbs dead al de hdisj) $$ [$M3 $a2 $O3]
      with ⟨M4, a3⟩
    imod (delete_bor_state_borrow_lts γ sn2 (bsDelete mbs sn1) dead al de hdisj)
      $$ [$M4 $a3 $O4] with ⟨M5, a4⟩
    imod (alloc_bor_state2 γ sn (bsDelete (bsDelete mbs sn1) sn2) dead al de de hdel
        (Or.inl rfl)) $$ [$M5 $a4] with ⟨M6, a5, own⟩
    have hrel1' : de = de1' ∨ (¬(de1' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead) :=
      hrel1.imp id (fun h => ⟨h.1, h.2, hwfde⟩)
    have hrel2' : de = de2' ∨ (¬(de2' ## dead) ∧ ¬(de ## dead) ∧ de ⊆ alive ∪ dead) :=
      hrel2.imp id (fun h => ⟨h.1, h.2, hwfde⟩)
    ihave vs2 : iprop(▷ futureVs γ alive dead olv
        (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
        (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q))) $$ [vs]
    · iapply (later_mono (llfb_fb_vs_join γ sn sn1 sn2 mbs alive dead al de de1' de2' olv
        mprops P Q hdel hne hmbssn1 hmbssn2 hrel1' hrel2'))
      iframe vs
      inext
      isplit
      · iapply (agree_slice_with_map mbs mprops sn1 (Borrow al de1') P pures.1 hmbssn1)
        iframe Sl1 slices
      · iapply (agree_slice_with_map mbs mprops sn2 (Borrow al de2') Q pures.1 hmbssn2)
        iframe Sl2 slices
    have hbm : boxmap alive dead
          (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
        = bmInsert (bmDelete (bmDelete (boxmap alive dead mbs) sn1) sn2) sn
            (decide (al ⊆ alive ∧ ¬(de ## dead))) := by
      rw [boxmap_insert_Borrow, boxmap_delete, boxmap_delete]
    have hdom : Iris.Std.PartialMap.dom (M := GmapOf)
          (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de))
        = Iris.Std.PartialMap.dom (M := GmapOf)
          (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q)) := by
      funext x
      have h := congrFun pures.1 x
      simp only [Iris.Std.PartialMap.dom, bsInsert, bsDelete, mpInsert, mpDelete,
        Iris.Std.LawfulPartialMap.get?_insert,
        Iris.Std.LawfulPartialMap.get?_delete] at h ⊢
      rcases Decidable.em (sn = x) with h1 | h1 <;>
        rcases Decidable.em (sn2 = x) with h2 | h2 <;>
        rcases Decidable.em (sn1 = x) with h3 | h3 <;> simp_all
    have hswal : swellSet al :=
      swell_set_of_map_wf alive dead blocked olv mbs sn1 al de1' pures.2.1 hmbssn1
    have halde : (al ∪ de) ⊆ (alive ∪ dead) := by
      intro x hx
      rcases LawfulSet.mem_union.mp hx with h | h
      · exact (pures.2.1.2.2.2.1 sn1 (Borrow al de1') hmbssn1).1 x
          (LawfulSet.mem_union.mpr (Or.inl h))
      · exact hwfde x h
    have hwf : mapWf alive dead blocked olv
        (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de)) :=
      map_wf_insert alive dead blocked olv (bsDelete (bsDelete mbs sn1) sn2) sn al de
        hswal hswellde
        (map_wf_delete alive dead blocked olv (bsDelete mbs sn1) sn2
          (map_wf_delete alive dead blocked olv mbs sn1 pures.2.1)) halde
    ihave #slices2 : iprop(▷ [∗map] sn0 ↦ R ∈ mpInsert
        (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q), slice Nbox sn0 R) $$ []
    · inext
      iapply (bigSepM_insert_1 (M := GmapOf) (fun k R => slice Nbox k R)
        (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q))
      iframe Sl3
      iapply (bigSepM_subseteq (Φ := fun k R => slice Nbox k R)
        Iris.Std.LawfulPartialMap.delete_subset_self)
      iapply (bigSepM_subseteq (Φ := fun k R => slice Nbox k R)
        Iris.Std.LawfulPartialMap.delete_subset_self)
      iexact slices
    imodintro
    iexists sn
    iframe own Sl3
    unfold innerInv
    iexists (bsInsert (bsDelete (bsDelete mbs sn1) sn2) sn (Borrow al de)),
      (mpInsert (mpDelete (mpDelete mprops sn1) sn2) sn iprop(P ∗ Q)), Ptotal, olv
    rw [hbm]
    inext
    iframe a5 M6 box2 vs2 slices2 outlives
    ipureintro
    exact ⟨hdom, hwf, pures.2.2⟩
  · iunfold innerInv at Inv
    icases Inv with ⟨%mbs, %mprops, %Ptotal, %olv, >auth, >Modulo, box, vs, #pures,
      #slices, outlives⟩
    imod (inner_fake γ alive dead blocked al de iprop(P ∗ Q) hnotdisj) $$ Modulo
      with ⟨%sn, Modulo2, Ob, Slice⟩
    imodintro
    iexists sn
    iframe Ob Slice
    unfold innerInv
    iexists mbs, mprops, Ptotal, olv
    iframe auth Modulo2 box vs pures slices outlives

/-- `lifetime_internals.join.outer_join`. -/
theorem outer_join (alive dead blocked : LtAtomSet) (sn1 sn2 : SliceName)
    (al de : LtAtomSet) (P Q : IProp GF) (hswellde : swellSet de)
    (hwfde : de ⊆ alive ∪ dead) :
    Delayed γd none ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ OwnBorState γ sn1 (Borrow al de) ∗ OwnBorState γ sn2 (Borrow al de)
        ∗ slice Nbox sn1 P ∗ slice Nbox sn2 Q ⊢
      |={(↑Nbox : CoPset)}=> ∃ sn : SliceName,
        Delayed γd none ∗ (▷ outerInv γ γo γd alive dead blocked)
          ∗ OwnBorState γ sn (Borrow al de) ∗ slice Nbox sn iprop(P ∗ Q) := by
  haveI : ∀ o, BI.Timeless (Delayed (GF := GF) γd o) := fun o => by
    unfold Delayed; infer_instance
  iintro ⟨Dl, Inv, Own1, Own2, Sl1, Sl2⟩
  iunfold outerInv at Inv
  icases Inv with ⟨%opt_k, >D, Inv2⟩
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D $Dl]
    with ⟨%heq, D2, Dl2⟩
  subst heq
  imod (inner_join γ γo alive dead blocked sn1 sn2 al de P Q hswellde hwfde)
    $$ [$Inv2 $Own1 $Own2 $Sl1 $Sl2] with ⟨%sn, Inv3, Own, Sl⟩
  imodintro
  iexists sn
  iframe Dl2 Own Sl
  unfold outerInv
  iexists (none : Option (LtAtom × LtAtomSet))
  iframe D2 Inv3

end FullBorrows

end VerusBelt.Lifetime.Internals
