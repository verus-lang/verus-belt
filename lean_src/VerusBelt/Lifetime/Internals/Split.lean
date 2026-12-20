/-
Port of `src/lambda_verus/lifetime/lifetime_internals/split.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals.Ra
public import VerusBelt.Lifetime.Internals.Inv
public import VerusBelt.Guarding.Lib.Boxes

@[expose] public section

/-!
# `lifetime_internals.split` — splitting a full borrow of `P ∗ Q`

A full borrow of `P ∗ Q` splits into a full borrow of `P` and one of `Q`.  Both get
fresh slice names (the old slice is deleted and two new ones are allocated), hence the
two existentials in `inner_split` / `outer_split`.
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

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.split.full_borrows_invalidated_preserved_in_split`. -/
theorem full_borrows_invalidated_preserved_in_split (sn sn1 sn2 : SliceName)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (P Q : IProp GF)
    (alive dead : LtAtomSet) (k : LtAtom) (bs : BorState)
    (hsn1 : bsGet (bsDelete mbs sn) sn1 = none)
    (hsn2 : bsGet (bsDelete mbs sn) sn2 = none) (hne : sn1 ≠ sn2)
    (hmbssn : bsGet mbs sn = some bs) :
    ▷ (mpGet mprops sn ≡ some iprop(P ∗ Q))
        ∗ ▷ fullBorrowsInvalidatedVia alive dead k
            (bsInsert (bsInsert (bsDelete mbs sn) sn1 bs) sn2 bs)
            (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q) ⊢
      ▷ fullBorrowsInvalidatedVia alive dead k mbs mprops := by
  have hsn2' : bsGet (bsInsert (bsDelete mbs sn) sn1 bs) sn2 = none := by
    rw [bsGet_insert_ne hne]; exact hsn2
  cases hinvbool : invalidated alive dead k bs
  · refine sep_elim_right.trans ?_
    refine (full_borrows_invalidated_via_insert_false alive dead k sn2
      (bsInsert (bsDelete mbs sn) sn1 bs) (mpInsert (mpDelete mprops sn) sn1 P) bs Q
      hsn2').trans ?_
    refine (full_borrows_invalidated_via_insert_false alive dead k sn1 (bsDelete mbs sn)
      (mpDelete mprops sn) bs P hsn1).trans ?_
    exact full_borrows_invalidated_via_delete_false alive dead k sn mbs mprops bs hmbssn
      hinvbool
  · refine Entails.trans ?_ (full_borrows_invalidated_via_delete alive dead k sn mbs mprops
      bs iprop(P ∗ Q) hmbssn)
    refine sep_mono_right ?_
    refine (full_borrows_invalidated_via_insert alive dead k sn2
      (bsInsert (bsDelete mbs sn) sn1 bs) (mpInsert (mpDelete mprops sn) sn1 P) bs Q
      hsn2' hinvbool).trans ?_
    refine later_sep.1.trans ?_
    refine (sep_mono_right (full_borrows_invalidated_via_insert alive dead k sn1
      (bsDelete mbs sn) (mpDelete mprops sn) bs P hsn1 hinvbool)).trans ?_
    refine (sep_mono_right later_sep.1).trans ?_
    refine Entails.trans ?_ (sep_mono_right later_sep.2)
    iintro ⟨q, p, d⟩
    iframe d p q

omit [LlftLogicGS GF] [Iris.BoxG GF] in
/-- `lifetime_internals.split.full_borrows_revalidated_preserved_in_split`. -/
theorem full_borrows_revalidated_preserved_in_split (sn sn1 sn2 : SliceName)
    (mbs : GmapBorState) (mprops : GmapOf (IProp GF)) (P Q : IProp GF)
    (alive dead : LtAtomSet) (k : LtAtom) (bs : BorState)
    (hsn1 : bsGet (bsDelete mbs sn) sn1 = none)
    (hsn2 : bsGet (bsDelete mbs sn) sn2 = none) (hne : sn1 ≠ sn2)
    (hmbssn : bsGet mbs sn = some bs) :
    ▷ (mpGet mprops sn ≡ some iprop(P ∗ Q))
        ∗ ▷ fullBorrowsRevalidatedVia alive dead k mbs mprops ⊢
      ▷ fullBorrowsRevalidatedVia alive dead k
        (bsInsert (bsInsert (bsDelete mbs sn) sn1 bs) sn2 bs)
        (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q) := by
  have hsn2' : bsGet (bsInsert (bsDelete mbs sn) sn1 bs) sn2 = none := by
    rw [bsGet_insert_ne hne]; exact hsn2
  cases hinvbool : revalidated alive dead k bs
  · refine sep_elim_right.trans ?_
    refine (full_borrows_revalidated_via_delete_false alive dead k sn mbs mprops bs
      hmbssn).trans ?_
    refine (full_borrows_revalidated_via_insert_false alive dead k sn1 (bsDelete mbs sn)
      (mpDelete mprops sn) bs P hsn1 hinvbool).trans ?_
    exact full_borrows_revalidated_via_insert_false alive dead k sn2
      (bsInsert (bsDelete mbs sn) sn1 bs) (mpInsert (mpDelete mprops sn) sn1 P) bs Q
      hsn2' hinvbool
  · refine (full_borrows_revalidated_via_delete alive dead k sn mbs mprops bs
      iprop(P ∗ Q) hmbssn hinvbool).trans ?_
    refine (sep_mono_right later_sep.1).trans ?_
    refine sep_assoc.2.trans ?_
    refine (sep_mono_left (full_borrows_revalidated_via_insert alive dead k sn1
      (bsDelete mbs sn) (mpDelete mprops sn) bs P hsn1)).trans ?_
    exact full_borrows_revalidated_via_insert alive dead k sn2
      (bsInsert (bsDelete mbs sn) sn1 bs) (mpInsert (mpDelete mprops sn) sn1 P) bs Q
      hsn2'

omit [Iris.BoxG GF] in
/-- `lifetime_internals.split.llfb_fb_vs_split`. -/
theorem llfb_fb_vs_split (sn sn1 sn2 : SliceName) (mbs : GmapBorState)
    (alive dead al de : LtAtomSet) (outlives : OutlivesSet)
    (mprops : GmapOf (IProp GF)) (P Q : IProp GF)
    (hdel1 : bsGet (bsDelete mbs sn) sn1 = none)
    (hdel2 : bsGet (bsDelete mbs sn) sn2 = none) (hne : sn1 ≠ sn2)
    (hmbssn : bsGet mbs sn = some (Borrow al de)) :
    futureVs γ alive dead outlives mbs mprops
        ∗ ▷ (mpGet mprops sn ≡ some iprop(P ∗ Q)) ⊢
      futureVs γ alive dead outlives
        (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de)) sn2 (Borrow al de))
        (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q) := by
  revert dead
  refine set_ind_strong
    (fun alive => ∀ dead,
      futureVs γ alive dead outlives mbs mprops
          ∗ ▷ (mpGet mprops sn ≡ some iprop(P ∗ Q)) ⊢
        futureVs γ alive dead outlives
          (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de)) sn2 (Borrow al de))
          (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q)) ?_ alive
  intro X IH dead
  rw [(future_vs_def γ X dead outlives mbs mprops).to_eq,
    (future_vs_def γ X dead outlives
      (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de)) sn2 (Borrow al de))
      (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q)).to_eq]
  iintro ⟨Hvs, #Heq⟩ %k %hpure #Dead
  ihave Hvs2 := Hvs $$ %k %hpure Dead
  isplit
  · iintro %hns
    icases Hvs2 with ⟨HvsL, -⟩
    ihave R := HvsL $$ %hns
    iapply (IH k hpure.1 (dead ∪ {k}))
    iframe R Heq
  · iintro inval
    icases Hvs2 with ⟨-, HvsR⟩
    ihave inval2 : iprop(▷ fullBorrowsInvalidatedVia X dead k mbs mprops) $$ [inval]
    · iapply (full_borrows_invalidated_preserved_in_split sn sn1 sn2 mbs mprops P Q X dead
        k (Borrow al de) hdel1 hdel2 hne hmbssn)
      iframe Heq inval
    imod HvsR $$ inval2 with ⟨reval, Hvs3⟩
    imodintro
    isplitl [reval]
    · iapply (full_borrows_revalidated_preserved_in_split sn sn1 sn2 mbs mprops P Q X dead
        k (Borrow al de) hdel1 hdel2 hne hmbssn)
      iframe Heq reval
    · iapply (IH k hpure.1 (dead ∪ {k}))
      iframe Hvs3 Heq

/-- `lifetime_internals.split.inner_split`. -/
theorem inner_split (alive dead blocked : LtAtomSet) (sn : SliceName)
    (al de : LtAtomSet) (P Q : IProp GF) :
    (▷ innerInv γ γo alive dead blocked) ∗ OwnBorState γ sn (Borrow al de)
        ∗ slice Nbox sn iprop(P ∗ Q) ⊢
      |={(↑Nbox : CoPset)}=> ∃ sn1 sn2 : SliceName,
        (▷ innerInv γ γo alive dead blocked) ∗ OwnBorState γ sn1 (Borrow al de)
          ∗ OwnBorState γ sn2 (Borrow al de)
          ∗ slice Nbox sn1 P ∗ slice Nbox sn2 Q := by
  haveI : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) := fun m => by
    unfold AuthBorState iOwnLt; infer_instance
  haveI : ∀ d, BI.Timeless (ModuloDead (GF := GF) γ d) := fun d => by
    unfold ModuloDead iOwnLt; infer_instance
  iintro ⟨Inv, OwnBor, #Sl⟩
  rcases Decidable.em (al ## dead) with hdisj | hnotdisj
  · iunfold innerInv at Inv
    icases Inv with ⟨%mbs, %mprops, %Ptotal, %olv, >auth, >Modulo, box, vs, >%pures,
      #slices, outlives⟩
    icases (BI.persistent_entails_right (agree_bor_state_borrow_lts γ sn mbs dead al de
        hdisj)) $$ [$Modulo $auth $OwnBor] with ⟨⟨%de', %⟨hmbssn, hrel⟩⟩, M1, a1, O1⟩
    have hbf : Iris.Std.get? (M := GmapOf) (boxmap alive dead mbs) sn
        = some (decide (al ⊆ alive ∧ ¬(de' ## dead))) := by
      simp only [boxmap, Iris.Std.LawfulPartialMap.get?_map]
      rw [show Iris.Std.get? (M := GmapOf) mbs sn = some (Borrow al de') from hmbssn]
      rfl
    have hss : slice Nbox sn iprop(P ∗ Q)
          ∗ ▷ box (M := GmapOf) Nbox (boxmap alive dead mbs) Ptotal ⊢
        |={(↑Nbox : CoPset)}=> ∃ sn1 sn2 : SliceName,
          ⌜bmGet (bmDelete (boxmap alive dead mbs) sn) sn1 = none⌝
            ∗ ⌜bmGet (bmDelete (boxmap alive dead mbs) sn) sn2 = none⌝
            ∗ ⌜sn1 ≠ sn2⌝
            ∗ slice Nbox sn1 P ∗ slice Nbox sn2 Q
            ∗ ▷ box (M := GmapOf) Nbox
                (bmInsert (bmInsert (bmDelete (boxmap alive dead mbs) sn) sn1
                    (decide (al ⊆ alive ∧ ¬(de' ## dead)))) sn2
                  (decide (al ⊆ alive ∧ ¬(de' ## dead)))) Ptotal :=
      Guarding.Lib.slice_split (M := GmapOf) (E := (↑Nbox : CoPset)) (q := true)
        (f := boxmap alive dead mbs) (P := Ptotal) (Q1 := P) (Q2 := Q) (γ := sn)
        (b := decide (al ⊆ alive ∧ ¬(de' ## dead))) (N := Nbox) (fun _ hx => hx) hbf
    imod hss $$ [$Sl $box] with ⟨%sn1, %sn2, %hmd1, %hmd2, %hne, #Sl1, #Sl2, box2⟩
    have hdel1 : bsGet (bsDelete mbs sn) sn1 = none :=
      delete_boxmap_implies_delete_original_is_none alive dead mbs sn sn1 hmd1
    have hdel2 : bsGet (bsDelete mbs sn) sn2 = none :=
      delete_boxmap_implies_delete_original_is_none alive dead mbs sn sn2 hmd2
    have hdel2' : bsGet (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) sn2 = none := by
      rw [bsGet_insert_ne hne]; exact hdel2
    imod (delete_bor_state_borrow_lts γ sn mbs dead al de hdisj) $$ [$M1 $a1 $O1]
      with ⟨M2, a2⟩
    imod (alloc_bor_state2 γ sn1 (bsDelete mbs sn) dead al de de' hdel1 hrel)
      $$ [$M2 $a2] with ⟨M3, a3, own1⟩
    imod (alloc_bor_state2 γ sn2 (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) dead
        al de de' hdel2' hrel) $$ [$M3 $a3] with ⟨M4, a4, own2⟩
    ihave vs2 : iprop(▷ futureVs γ alive dead olv
        (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) sn2 (Borrow al de'))
        (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q)) $$ [vs]
    · iapply (later_mono (llfb_fb_vs_split γ sn sn1 sn2 mbs alive dead al de' olv mprops
        P Q hdel1 hdel2 hne hmbssn))
      iframe vs
      inext
      iapply (agree_slice_with_map mbs mprops sn (Borrow al de') iprop(P ∗ Q) pures.1
        hmbssn)
      iframe Sl slices
    have hbm : boxmap alive dead
          (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) sn2 (Borrow al de'))
        = bmInsert (bmInsert (bmDelete (boxmap alive dead mbs) sn) sn1
            (decide (al ⊆ alive ∧ ¬(de' ## dead)))) sn2
            (decide (al ⊆ alive ∧ ¬(de' ## dead))) := by
      rw [boxmap_insert_Borrow, boxmap_insert_Borrow, boxmap_delete]
    have hdom : Iris.Std.PartialMap.dom (M := GmapOf)
          (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) sn2 (Borrow al de'))
        = Iris.Std.PartialMap.dom (M := GmapOf)
          (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q) := by
      funext x
      have h := congrFun pures.1 x
      simp only [Iris.Std.PartialMap.dom, bsInsert, bsDelete, mpInsert, mpDelete,
        Iris.Std.LawfulPartialMap.get?_insert,
        Iris.Std.LawfulPartialMap.get?_delete] at h ⊢
      rcases Decidable.em (sn2 = x) with h1 | h1 <;>
        rcases Decidable.em (sn1 = x) with h2 | h2 <;>
        rcases Decidable.em (sn = x) with h3 | h3 <;> simp_all
    have hswal : swellSet al :=
      swell_set_of_map_wf alive dead blocked olv mbs sn al de' pures.2.1 hmbssn
    have hswde : swellSet de' :=
      swell_set_of_map_wf_de alive dead blocked olv mbs sn al de' pures.2.1 hmbssn
    have halde : (al ∪ de') ⊆ (alive ∪ dead) :=
      (pures.2.1.2.2.2.1 sn (Borrow al de') hmbssn).1
    have hwf : mapWf alive dead blocked olv
        (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) sn2
          (Borrow al de')) :=
      map_wf_insert alive dead blocked olv
        (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) sn2 al de' hswal hswde
        (map_wf_insert alive dead blocked olv (bsDelete mbs sn) sn1 al de' hswal hswde
          (map_wf_delete alive dead blocked olv mbs sn pures.2.1) halde) halde
    ihave #slices2 : iprop(▷ [∗map] sn0 ↦ R ∈ mpInsert
        (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q, slice Nbox sn0 R) $$ []
    · inext
      iapply (bigSepM_insert_1 (M := GmapOf) (fun k R => slice Nbox k R)
        (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q)
      iframe Sl2
      iapply (bigSepM_insert_1 (M := GmapOf) (fun k R => slice Nbox k R)
        (mpDelete mprops sn) sn1 P)
      iframe Sl1
      iapply (bigSepM_subseteq (Φ := fun k R => slice Nbox k R)
        Iris.Std.LawfulPartialMap.delete_subset_self)
      iexact slices
    imodintro
    iexists sn1, sn2
    iframe own1 own2 Sl1 Sl2
    unfold innerInv
    iexists
      (bsInsert (bsInsert (bsDelete mbs sn) sn1 (Borrow al de')) sn2 (Borrow al de')),
      (mpInsert (mpInsert (mpDelete mprops sn) sn1 P) sn2 Q), Ptotal, olv
    rw [hbm]
    inext
    iframe a4 M4 box2 vs2 slices2 outlives
    ipureintro
    exact ⟨hdom, hwf, pures.2.2⟩
  · iunfold innerInv at Inv
    icases Inv with ⟨%mbs, %mprops, %Ptotal, %olv, >auth, >Modulo, box, vs, #pures,
      #slices, outlives⟩
    imod (inner_fake γ alive dead blocked al de P hnotdisj) $$ Modulo
      with ⟨%sn1, Modulo2, Ob2, Slice2⟩
    imod (inner_fake γ alive dead blocked al de Q hnotdisj) $$ Modulo2
      with ⟨%sn2, Modulo3, Ob3, Slice3⟩
    imodintro
    iexists sn1, sn2
    iframe Ob2 Ob3 Slice2 Slice3
    unfold innerInv
    iexists mbs, mprops, Ptotal, olv
    iframe auth Modulo3 box vs pures slices outlives

/-- `lifetime_internals.split.outer_split`. -/
theorem outer_split (alive dead blocked : LtAtomSet) (sn : SliceName)
    (al de : LtAtomSet) (P Q : IProp GF) :
    Delayed γd none ∗ (▷ outerInv γ γo γd alive dead blocked)
        ∗ OwnBorState γ sn (Borrow al de) ∗ slice Nbox sn iprop(P ∗ Q) ⊢
      |={(↑Nbox : CoPset)}=> ∃ sn1 sn2 : SliceName,
        Delayed γd none ∗ (▷ outerInv γ γo γd alive dead blocked)
          ∗ OwnBorState γ sn1 (Borrow al de) ∗ OwnBorState γ sn2 (Borrow al de)
          ∗ slice Nbox sn1 P ∗ slice Nbox sn2 Q := by
  haveI : ∀ o, BI.Timeless (Delayed (GF := GF) γd o) := fun o => by
    unfold Delayed; infer_instance
  iintro ⟨Dl, Inv, Own, Sl⟩
  iunfold outerInv at Inv
  icases Inv with ⟨%opt_k, >D, Inv2⟩
  icases (BI.persistent_entails_right (delayed_agree γd opt_k none)) $$ [$D $Dl]
    with ⟨%heq, D2, Dl2⟩
  subst heq
  imod (inner_split γ γo alive dead blocked sn al de P Q)
    $$ [$Inv2 $Own $Sl] with ⟨%sn1, %sn2, Inv3, Own1, Own2, Sl1, Sl2⟩
  imodintro
  iexists sn1, sn2
  iframe Dl2 Own1 Own2 Sl1 Sl2
  unfold outerInv
  iexists (none : Option (LtAtom × LtAtomSet))
  iframe D2 Inv3

end FullBorrows

end VerusBelt.Lifetime.Internals
