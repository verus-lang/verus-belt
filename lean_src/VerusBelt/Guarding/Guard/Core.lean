/-
Port of `src/guarding/guard.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard

@[expose] public section

/-!
# `guarding.guard` — the structural `lfguards` layer

This file ports the *structural* laws of `lfguards` (reflexivity, transitivity,
weakening, opening, mask weakening, …) together with the `wsat` mask-splitting
lemmas they rest on.

The definitional interface (`storageInv`, `knowInv`, `storageBulkInv`,
`knowBulkInv`, `lguardsWith`, `lfguards`, `guards`) lives in
`VerusBelt.Guarding.Guard`; the laws that need `guarding.factoring_props`
(`lfguards_and`, `lfguards_and_or_false`, `lfguards_and3_or_false`,
`lfguards_exists_strengthen`) live in a separate module.

## Deviations from the Rocq source

* Rocq's `twoway_assoc` is `Iris.BI.sep_assoc`, so it is not re-proved here.
* `gset_to_coPset` does not exist in iris-lean; the `PosSet → CoPset` coercion
  used by `wsat_split_superset` is spelled out here as `posSetToCoPset`.
* Rocq rewrites with `fancy_updates.uPred_fupd_unseal`; iris-lean defines
  `Iris.uPred_fupd` directly (no `seal`), so the corresponding step is
  `simp only [fupd, uPred_fupd]`. Note that iris-lean's `uPred_fupd` is
  `wsat ∗ ownE E1 -∗ |==£> (wsat ∗ ownE E2 ∗ P)` — the `◇` that the Rocq
  definition carries is absorbed into `le_upd`, so Rocq's double `iModIntro`
  becomes a single `imodintro`.
-/

namespace VerusBelt.Guarding

open Iris Iris.BI Iris.BI.BigSepS OFE

/-! ### Set-theory helpers (`guard.v:439-461`) -/

section SetHelpers

open Iris.Std.LawfulSet

/-- `guarding.guard.gset_diff_union`.

In iris-lean this is `Std.LawfulSet.subset_union_diff` read right-to-left. -/
private theorem gset_diff_union {E E' : PosSet} (su : E ⊆ E') : E' = E ∪ (E' \ E) :=
  (subset_union_diff su).symm

/-- `guarding.guard.copset_diff_union`.

Same as `gset_diff_union`, at `CoPset`. -/
private theorem copset_diff_union {E E' : CoPset} (su : E ⊆ E') : E' = E ∪ (E' \ E) :=
  (subset_union_diff su).symm

/-- `guarding.guard.union_diff_eq_union`. -/
private theorem union_diff_eq_union (E1 E2 : PosSet) : E1 ∪ (E2 \ E1) = E1 ∪ E2 := by
  refine Iris.Std.LawfulSet.ext fun x => ?_
  simp only [mem_union, mem_diff]
  by_cases h : x ∈ E1 <;> simp [h]

/-- `guarding.guard.intersect_union_diff_eq`. -/
private theorem intersect_union_diff_eq (E1 E2 : PosSet) : (E2 ∩ E1) ∪ (E2 \ E1) = E2 := by
  refine Iris.Std.LawfulSet.ext fun x => ?_
  simp only [mem_union, mem_diff, mem_inter]
  by_cases h : x ∈ E1 <;> simp [h]

/-- The `PosSet → CoPset` injection; stands in for Rocq's `gset_to_coPset`. -/
def posSetToCoPset (F : PosSet) : CoPset :=
  Iris.Std.LawfulSet.ofList (Iris.Std.FiniteSet.toList F)

/-- `stdpp.elem_of_gset_to_coPset`. -/
theorem mem_posSetToCoPset {x : Pos} {F : PosSet} : x ∈ posSetToCoPset F ↔ x ∈ F := by
  rw [posSetToCoPset, ← Iris.Std.LawfulSet.mem_ofList, Iris.Std.FiniteSet.mem_toList]

end SetHelpers

/-! ### Agreement for `ownI`

`ownIagree` is stated in a section of its own, over `[W : WsatGS GF]` rather
than `[InvGS_gen hlc GF]`. That is forced by iris-lean's class layout: an
`InvGS_gen` carries *two* unrelated `WsatGpreS` instances (one via
`InvGpreS.toWsatGpreS`, one via `WsatGS.toWsatGpreS`), so unfolding `ownI` —
which uses the `WsatGS` one — and then letting instance synthesis pick the
`InvGpreS` one for `iOwn_cmraValid_op` produces a non-defeq mismatch. In a
`WsatGS` section there is only one candidate. This is strictly more general
than the Rocq statement; `InvGS_gen.toWsatGS` is a reducible instance, so
callers with `[InvGS_gen hlc GF]` get exactly the `ownI` they already have. -/

section OwnIAgree

variable {GF : BundledGFunctors} [W : WsatGS GF]

local stepindex Nat
local bi (IProp GF)

/-- `guarding.guard.ownIagree` (`guard.v:737`): `ownI γ X ∗ ownI γ Y ⊢ ▷ X ≡ ▷ Y`.

The `iprop(…)` wrappers are needed because iris-lean's `≡` notation does *not*
descend into its arguments. -/
theorem ownIagree (γ : Pos) (X Y : IProp GF) :
    ownI γ X ∗ ownI γ Y ⊢ iprop(▷ X) ≡ iprop(▷ Y) := by
  unfold ownI
  iintro H
  ihave Hv := iOwn_cmraValid_op $$ H
  icases (frag_op_frag_validI ..).mp $$ Hv with ⟨%_, Hag⟩
  ihave Heq := (toAgree_op_validI ..).mp $$ Hag
  iapply f_equivI_contractive BIBase.later X Y
  iapply later_equivI_mp X Y $$ Heq

end OwnIAgree

section GuardCore

open Iris.Std.LawfulSet

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]

local stepindex Nat
local bi (IProp GF)

/-! ### Structural weakening laws -/

/-- `▷^[m] ◇ P` absorbs `◇`.

The Rocq proofs of `lfguards_transitive` / `lfguards_or_guards_false` do this by
hand (`destruct m; unfold "◇" at 1; iExFalso`). Registered as a `local instance`
so that `imod` can strip a `◇` against such a goal. -/
private theorem isExcept0_laterN_except0 (m : Nat) (P : IProp GF) :
    Iris.ProofMode.IsExcept0 iprop(▷^[m] ◇ P) :=
  ⟨(except0_laterN m).trans (laterN_mono m except0_idem.mp)⟩

attribute [local instance] isExcept0_laterN_except0

/-- `knowBulkInv` is monotone (downwards) in its mask: Rocq gets this from
`know_bulk_inv_union` plus `intersect_union_diff_eq`; iris-lean has
`bigSepS_subseteq` directly. -/
private theorem knowBulkInv_subseteq {E F : PosSet} (h : F ⊆ E) :
    knowBulkInv (GF := GF) E ⊢ knowBulkInv F := by
  unfold knowBulkInv
  exact bigSepS_subseteq h

/-- `guarding.guard.lfguards_weaken_except0` (`guard.v:347`). -/
theorem lfguards_weaken_except0 (P Q : IProp GF) (n : Nat) :
    □ (P -∗ ▷^[n] ◇ (Q ∗ (Q -∗ P))) ⊢ P &&{∅; n}&&$> Q := by
  unfold lfguards lguardsWith
  iintro #pq
  isplit
  · iintro %T ⟨p, g⟩
    ihave H := pq $$ p
    inext
    imod H with ⟨q, back⟩
    imodintro
    isplitl [q]
    · iexact q
    · iintro q
      iapply g
      iapply back $$ q
  · rw [(knowBulkInv_empty (GF := GF)).to_eq]
    itrivial

/-- `guarding.guard.lfguards_refl` (`guard.v:361`). -/
theorem lfguards_refl (P : IProp GF) (n : Nat) : ⊢ P &&{∅; n}&&$> P := by
  unfold lfguards lguardsWith
  isplit
  · iintro %T H
    inext
    imodintro
    iexact H
  · exact knowBulkInv_empty.mpr

/-- `guarding.guard.lfguards_transitive` (`guard.v:368`). -/
theorem lfguards_transitive (E : PosSet) (P Q R : IProp GF) (n m : Nat) :
    (P &&{E; n}&&$> Q) ∗ (Q &&{E; m}&&$> R) ⊢ P &&{E; n + m}&&$> R := by
  unfold lfguards lguardsWith
  iintro ⟨⟨a, ke⟩, b, -⟩
  isplitl [a b]
  · iintro %T p
    rw [(laterN_add n m).to_eq]
    ihave q := a $$ %T p
    inext
    imod q with q
    iapply b $$ %T q
  · iexact ke

/-- `guarding.guard.lfguards_or_guards_false` (`guard.v:383`). -/
theorem lfguards_or_guards_false (E : PosSet) (P Q S : IProp GF) (n m : Nat) :
    (P &&{E; n}&&$> iprop(Q ∨ S)) ∗ (Q &&{E; m}&&$> iprop(False))
      ⊢ P &&{E; n + m}&&$> S := by
  unfold lfguards lguardsWith
  iintro ⟨⟨a, ke⟩, b, -⟩
  isplitl [a b]
  · iintro %T p
    rw [(laterN_add n m).to_eq]
    ihave q := a $$ %T p
    inext
    imod q with ⟨qs, back⟩
    icases qs with (q | s)
    · ihave j : Q ∗ (Q -∗ storageBulkInv E ∗ T) $$ [q back]
      · isplitl [q]
        · iexact q
        · iintro q
          iapply back
          ileft
          iexact q
      ihave j := b $$ %T j
      inext
      imod j with ⟨f, -⟩
      iexfalso
      iexact f
    · inext
      imodintro
      isplitl [s]
      · iexact s
      · iintro s
        iapply back
        iright
        iexact s
  · iexact ke

/-- `guarding.guard.lfguards_weaken_sep` (`guard.v:417`). -/
theorem lfguards_weaken_sep (P Q : IProp GF) (n : Nat) :
    ⊢ iprop(P ∗ Q) &&{∅; n}&&$> P := by
  unfold lfguards lguardsWith
  isplit
  · iintro %T ⟨⟨p, q⟩, x⟩
    inext
    imodintro
    isplitl [p]
    · iexact p
    · iintro p
      iapply x
      isplitl [p] <;> iassumption
  · exact knowBulkInv_empty.mpr

/-- `guarding.guard.lfguards_weaken_later` (`guard.v:429`). -/
theorem lfguards_weaken_later (P Q : IProp GF) (E : PosSet) (n m : Nat) (hnm : n ≤ m) :
    (P &&{E; n}&&$> Q) ⊢ P &&{E; m}&&$> Q := by
  unfold lfguards lguardsWith
  iintro ⟨g, kbi⟩
  isplitl [g]
  · iintro %T H
    iapply laterN_le hnm
    iapply g $$ %T H
  · iexact kbi

/-! ### `wsat` splitting (`guard.v:463-573`) -/

/-- `guarding.guard.wsat_split_one_union` (`guard.v:463`). -/
theorem wsat_split_one_union (x : Pos) (E : CoPset) (not_in : x ∉ E) :
    knowInv (GF := GF) x ⊢
      |={E ∪ {x}, E}=> storageInv x ∗ (storageInv x ={E, E ∪ {x}}=∗ True) := by
  have disj : E ## ({x} : CoPset) := Iris.Std.LawfulSet.disjoint_singleton_right.mpr not_in
  simp only [fupd, uPred_fupd]
  unfold knowInv storageInv
  iintro ⟨%P, #i⟩ ⟨w, e⟩
  icases ownE_op disj $$ e with ⟨ee, e⟩
  icases ownI_open $$ [$w $i $e] with ⟨w, p, d⟩
  imodintro
  isplitl [w]
  · iexact w
  isplitl [ee]
  · iexact ee
  isplitl [p]
  · iexists P
    isplitl []
    · iexact i
    · iexact p
  · iintro ⟨%P0, opi, opp⟩ ⟨w, e⟩
    icases ownI_close $$ [$w $opi $opp $d] with ⟨w, l⟩
    imodintro
    isplitl [w]
    · iexact w
    isplitl [e l]
    · iapply (ownE_op disj).mpr
      isplitl [e]
      · iexact e
      · iexact l
    · itrivial

/-- `guarding.guard.elem_diff_union_singleton` (`guard.v:485`). -/
theorem elem_diff_union_singleton (x : Pos) (E : CoPset) (eo : x ∈ E) :
    (E \ {x}) ∪ {x} = E := by
  refine Iris.Std.LawfulSet.ext fun y => ?_
  simp only [Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff,
    Iris.Std.LawfulSet.mem_singleton]
  by_cases h : y = x <;> simp [h, eo]

/-- `guarding.guard.wsat_split_one_diff` (`guard.v:493`). -/
theorem wsat_split_one_diff (E : CoPset) (x : Pos) (eo : x ∈ E) :
    knowInv (GF := GF) x ⊢
      |={E, E \ {x}}=> storageInv x ∗ (storageInv x ={E \ {x}, E}=∗ True) := by
  have hx : x ∉ (E \ {x} : CoPset) := fun h => (mem_diff.mp h).2 (mem_singleton.mpr rfl)
  have ue : (E \ {x}) ∪ ({x} : CoPset) = E := elem_diff_union_singleton x E eo
  have H := wsat_split_one_union (GF := GF) x (E \ {x}) hx
  rw [ue] at H
  exact H

/-- `guarding.guard.wsat_split_main` (`guard.v:506`). -/
theorem wsat_split_main (E : CoPset) (F : PosSet) (E' : CoPset)
    (ss : ∀ x, (x ∈ F ∨ x ∈ E') ↔ x ∈ E)
    (di : ∀ x, x ∈ F ∧ x ∈ E' → False) :
    knowBulkInv (GF := GF) F ⊢
      |={E, E'}=> storageBulkInv F ∗ (storageBulkInv F ={E', E}=∗ True) := by
  revert E ss di
  induction F using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    intro E ss di
    have hEE' : E = E' := Iris.Std.LawfulSet.ext fun y =>
      ⟨fun h => ((ss y).mpr h).elim (fun h' => absurd h' mem_empty) id,
       fun h => (ss y).mp (Or.inr h)⟩
    subst hEE'
    iintro -
    iapply fupd_intro
    isplitl []
    · iapply storageBulkInv_empty.mpr
      itrivial
    · iintro -
      iapply fupd_intro
      itrivial
  | hadd x X hx IH =>
    intro E ss di
    simp only [insert_union] at ss di ⊢
    have hmemx : x ∈ ({x} ∪ X : PosSet) := mem_union.mpr (Or.inl (mem_singleton.mpr rfl))
    have hxE : x ∈ E := (ss x).mp (Or.inl hmemx)
    have hxE' : x ∉ E' := fun h => di x ⟨hmemx, h⟩
    have di' : ∀ y, y ∈ X ∧ y ∈ E' → False :=
      fun y h => di y ⟨mem_union.mpr (Or.inr h.1), h.2⟩
    have ss' : ∀ y, (y ∈ X ∨ y ∈ E') ↔ y ∈ (E \ {x} : CoPset) := by
      intro y
      rw [mem_diff, mem_singleton]
      constructor
      · rintro (hy | hy)
        · exact ⟨(ss y).mp (Or.inl (mem_union.mpr (Or.inr hy))), fun he => hx (he ▸ hy)⟩
        · exact ⟨(ss y).mp (Or.inr hy), fun he => hxE' (he ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        rcases (ss y).mpr hy with hy' | hy'
        · rcases mem_union.mp hy' with h1 | h1
          · exact absurd (mem_singleton.mp h1) hne
          · exact Or.inl h1
        · exact Or.inr hy'
    rw [(knowBulkInv_singleton_union (GF := GF) hx).to_eq]
    iintro ⟨kx, kbulk⟩
    imod wsat_split_one_diff E x hxE $$ kx with ⟨si, back⟩
    imod IH (E \ {x}) ss' di' $$ kbulk with ⟨sbi, back2⟩
    rw [(storageBulkInv_singleton_union (GF := GF) hx).to_eq]
    imodintro
    isplitl [si sbi]
    · isplitl [si]
      · iexact si
      · iexact sbi
    · iintro ⟨si, sbi⟩
      imod back2 $$ sbi
      imod back $$ si
      iapply fupd_intro
      itrivial

/-- `guarding.guard.wsat_split_superset` (`guard.v:543`). -/
theorem wsat_split_superset (E : CoPset) (F : PosSet) (E' : CoPset)
    (ss : ∀ x, (x ∈ F ∨ x ∈ E') → x ∈ E)
    (di : ∀ x, x ∈ F ∧ x ∈ E' → False) :
    knowBulkInv (GF := GF) F ⊢
      |={E, E'}=> storageBulkInv F ∗ (storageBulkInv F ={E', E}=∗ True) := by
  have hsub : (posSetToCoPset F ∪ E') ⊆ E := fun y hy =>
    ss y ((mem_union.mp hy).imp mem_posSetToCoPset.mp id)
  have ss2 : ∀ y, (y ∈ F ∨ y ∈ E') ↔ y ∈ (posSetToCoPset F ∪ E') := fun _ => by
    rw [mem_union, mem_posSetToCoPset]
  iintro #ki
  imod fupd_mask_subseteq hsub with back
  imod wsat_split_main (posSetToCoPset F ∪ E') F E' ss2 di $$ ki with ⟨sbi, back2⟩
  imodintro
  isplitl [sbi]
  · iexact sbi
  · iintro sbi
    imod back2 $$ sbi
    imod back
    iapply fupd_intro
    itrivial

/-- `guarding.guard.wsat_split_empty` (`guard.v:565`). -/
theorem wsat_split_empty (E : CoPset) (F : PosSet) (ss : ∀ x, x ∈ F → x ∈ E) :
    knowBulkInv (GF := GF) F ⊢
      |={E, ∅}=> storageBulkInv F ∗ (storageBulkInv F ={∅, E}=∗ True) :=
  wsat_split_superset E F ∅
    (fun y h => h.elim (ss y) (fun h' => absurd h' mem_empty))
    (fun _ h => absurd h.2 mem_empty)

/-! ### Opening a guard -/

/-- `guarding.guard.lfguards_open` (`guard.v:574`). -/
theorem lfguards_open (P Q : IProp GF) (E E' : CoPset) (F : PosSet) (n : Nat)
    (ss : ∀ x, (x ∈ F ∨ x ∈ E') → x ∈ E)
    (di : ∀ x, x ∈ F ∧ x ∈ E' → False) :
    ⊢ (P ∗ (P &&{F; n}&&$> Q)) ={E, E'}=∗ ▷^[n] (|={E'}=> (Q ∗ (Q ={E', E}=∗ P))) := by
  unfold lfguards lguardsWith
  iintro ⟨p, g, kf⟩
  imod wsat_split_superset E F E' ss di $$ kf with ⟨inv_f, back⟩
  ihave gg := g $$ %P [p inv_f]
  · isplitl [p]
    · iexact p
    · iintro p
      isplitl [inv_f]
      · iexact inv_f
      · iexact p
  iapply fupd_intro
  inext
  imod gg with ⟨q, gback⟩
  iapply fupd_intro
  isplitl [q]
  · iexact q
  · iintro q
    icases gback $$ q with ⟨inv_f, p⟩
    imod back $$ inv_f
    iapply fupd_intro
    iexact p

/-- `guarding.guard.lfguards_open_two_simultaneously` (`guard.v:607`). -/
theorem lfguards_open_two_simultaneously (P Q R : IProp GF) (E E' : CoPset) (F : PosSet)
    (n : Nat)
    (ss : ∀ x, (x ∈ F ∨ x ∈ E') → x ∈ E)
    (di : ∀ x, x ∈ F ∧ x ∈ E' → False) :
    ⊢ (P ∗ (P &&{F; n}&&$> Q) ∗ (P &&{F; n}&&$> R)) ={E, E'}=∗
        ∃ T : IProp GF, T
          ∗ (T -∗ ▷^[n] ◇ (Q ∗ (Q -∗ T)))
          ∗ (T -∗ ▷^[n] ◇ (R ∗ (R -∗ T)))
          ∗ (T ={E', E}=∗ P) := by
  unfold lfguards lguardsWith
  iintro ⟨p, ⟨g, kf⟩, g2, -⟩
  imod wsat_split_superset E F E' ss di $$ kf with ⟨inv_f, back⟩
  iapply fupd_intro
  iexists iprop(P ∗ (P -∗ storageBulkInv F ∗ P))
  isplitl [p inv_f]
  · isplitl [p]
    · iexact p
    · iintro p
      isplitl [inv_f]
      · iexact inv_f
      · iexact p
  · isplitl [g]
    · iintro x
      ihave t := g $$ %P x
      inext
      imod t with ⟨a, b⟩
      imodintro
      isplitl [a]
      · iexact a
      · iintro q
        icases b $$ q with ⟨bb, pp⟩
        isplitl [pp]
        · iexact pp
        · iintro pp2
          isplitl [bb]
          · iexact bb
          · iexact pp2
    · isplitl [g2]
      · iintro x
        ihave t := g2 $$ %P x
        inext
        imod t with ⟨a, b⟩
        imodintro
        isplitl [a]
        · iexact a
        · iintro r
          icases b $$ r with ⟨bb, pp⟩
          isplitl [pp]
          · iexact pp
          · iintro pp2
            isplitl [bb]
            · iexact bb
            · iexact pp2
      · iintro ⟨pp, x⟩
        icases x $$ pp with ⟨xx, pp⟩
        imod back $$ xx
        iapply fupd_intro
        iexact pp

/-! ### Further structural laws -/

/-- `guarding.guard.lfguards_include_pers` (`guard.v:643`). -/
theorem lfguards_include_pers (P X Q : IProp GF) (F : PosSet) (n : Nat) [Persistent P] :
    P ∗ □ (X &&{F; n}&&$> Q) ⊢ □ (X &&{F; n}&&$> iprop(Q ∗ P)) := by
  unfold lfguards lguardsWith
  iintro ⟨#p, ⟨#g, #kf⟩⟩
  imodintro
  isplit
  · iintro %T xk
    ihave H := g $$ %T xk
    inext
    imod H with ⟨q, m⟩
    imodintro
    isplitl [q]
    · isplitl [q]
      · iexact q
      · iexact p
    · iintro ⟨q, -⟩
      iapply m $$ q
  · iexact kf

/-- `guarding.guard.lfguards_weaken_mask_1` (`guard.v:661`). -/
theorem lfguards_weaken_mask_1 (P1 P2 : IProp GF) (E1 E2 : PosSet) (n : Nat) :
    (P1 &&{E1; n}&&$> P2) ∗ knowBulkInv E2 ⊢ P1 &&{E1 ∪ E2; n}&&$> P2 := by
  unfold lfguards lguardsWith
  iintro ⟨⟨x, k1⟩, k2⟩
  isplitl [x]
  · iintro %T ⟨p, q⟩
    rw [gset_diff_union (E := E1) (E' := E1 ∪ E2) Iris.Std.LawfulSet.union_subset_left,
      (storageBulkInv_union (GF := GF) (E := E1) (F := (E1 ∪ E2) \ E1)
        Iris.Std.LawfulSet.disjoint_diff_right).to_eq]
    ihave H := x $$ %(iprop(T ∗ storageBulkInv ((E1 ∪ E2) \ E1))) [p q]
    · isplitl [p]
      · iexact p
      · iintro p
        icases q $$ p with ⟨⟨e, d⟩, t⟩
        iframe
    inext
    imod H with ⟨q2, k⟩
    imodintro
    isplitl [q2]
    · iexact q2
    · iintro q2
      icases k $$ q2 with ⟨e, t, d⟩
      iframe
  · rw [← union_diff_eq_union E1 E2,
      (knowBulkInv_union (GF := GF) (E := E1) (F := E2 \ E1)
        Iris.Std.LawfulSet.disjoint_diff_right).to_eq]
    isplitl [k1]
    · iexact k1
    · iapply knowBulkInv_subseteq Iris.Std.LawfulSet.diff_subset_left
      iexact k2

/-- `guarding.guard.lfguards_weaken_mask_2` (`guard.v:704`). -/
theorem lfguards_weaken_mask_2 (P1 P2 Q1 Q2 : IProp GF) (E1 E2 : PosSet) (n m : Nat) :
    (P1 &&{E1; n}&&$> P2) ∗ (Q1 &&{E2; m}&&$> Q2)
      ⊢ (P1 &&{E1 ∪ E2; n}&&$> P2) ∗ (Q1 &&{E1 ∪ E2; m}&&$> Q2) := by
  iintro ⟨a, b⟩
  iunfold lfguards at a b
  icases a with ⟨g1, #k1⟩
  icases b with ⟨g2, #k2⟩
  isplitl [g1]
  · iapply lfguards_weaken_mask_1 P1 P2 E1 E2 n
    unfold lfguards
    iframe g1
    isplit
    · iexact k1
    · iexact k2
  · rw [Iris.Std.LawfulSet.union_comm (s₁ := E1) (s₂ := E2)]
    iapply lfguards_weaken_mask_1 Q1 Q2 E2 E1 m
    unfold lfguards
    iframe g2
    isplit
    · iexact k2
    · iexact k1

/-- `guarding.guard.lfguards_exists` (`guard.v:718`). -/
theorem lfguards_exists {X : Type _} (x0 : X) (F : X → IProp GF) (P : IProp GF)
    (E : PosSet) (n : Nat) :
    (∀ x, (F x) &&{E; n}&&$> P) ⊢ iprop(∃ x, F x) &&{E; n}&&$> P := by
  unfold lfguards lguardsWith
  iintro a
  ihave #kbi : knowBulkInv E $$ [a]
  · icases a $$ %x0 with ⟨-, kbi0⟩
    iexact kbi0
  isplitl [a]
  · iintro %T ⟨⟨%x, j1⟩, j2⟩
    icases a $$ %x with ⟨a1, -⟩
    iapply a1 $$ %T
    isplitl [j1]
    · iexact j1
    · iintro fx
      iapply j2
      iexists x
      iexact fx
  · iexact kbi

/-- `guarding.guard.fguards_from_inv` (`guard.v:753`). -/
theorem fguards_from_inv (P : IProp GF) (i : Pos) :
    ownI i P ⊢ iprop(True) &&{{i}; 0}&&$> iprop(▷ P) := by
  unfold lfguards lguardsWith
  iintro #oi
  isplit
  · iintro %T ⟨t, X⟩
    icases X $$ t with ⟨X, t⟩
    rw [(storageBulkInv_singleton (GF := GF) (i := i)).to_eq]
    unfold storageInv
    icases X with ⟨%P0, #Xi, HP⟩
    ihave #equ := ownIagree i P0 P $$ [Xi oi]
    · isplit
      · iexact Xi
      · iexact oi
    simp only [BIBase.laterN, Nat.repeat]
    imodintro (◇ _)
    isplitl [HP]
    · iapply internalEq.rewrite (Ψ := fun x => x) (hΨ := OFE.id_ne) $$ equ HP
    · iintro latP
      isplitl [latP]
      · iexists P
        isplitl []
        · iexact oi
        · iexact latP
      · iexact t
  · rw [(knowBulkInv_singleton (GF := GF) (i := i)).to_eq]
    unfold knowInv
    iexists P
    iexact oi

/-- `guarding.guard.fguards_sep_disjoint` (`guard.v:778`). -/
theorem fguards_sep_disjoint (Q R : IProp GF) (E1 E2 : PosSet) (n : Nat) (hdisj : E1 ## E2) :
    (iprop(True) &&{E1; n}&&$> Q) ∗ (iprop(True) &&{E2; n}&&$> R)
      ⊢ iprop(True) &&{E1 ∪ E2; n}&&$> iprop(Q ∗ R) := by
  unfold lfguards lguardsWith
  iintro ⟨⟨G1, #KI1⟩, ⟨G2, #KI2⟩⟩
  isplitl [G1 G2]
  · iintro %T ⟨Pp, Pback⟩
    icases Pback $$ Pp with ⟨SI, t⟩
    rw [(storageBulkInv_union (GF := GF) hdisj).to_eq]
    icases SI with ⟨SI1, SI2⟩
    ihave G1 := G1 $$ %T [SI1 t]
    · isplitl []
      · itrivial
      · iintro -
        isplitl [SI1]
        · iexact SI1
        · iexact t
    ihave G2 := G2 $$ %(iprop(True)) [SI2]
    · isplitl []
      · itrivial
      · iintro -
        isplitl [SI2]
        · iexact SI2
        · itrivial
    inext
    imod G1 with ⟨Qq, Qback⟩
    imod G2 with ⟨Rr, Rback⟩
    imodintro
    isplitl [Qq Rr]
    · isplitl [Qq]
      · iexact Qq
      · iexact Rr
    · iintro ⟨q, r⟩
      icases Qback $$ q with ⟨SI1, t⟩
      icases Rback $$ r with ⟨SI2, -⟩
      iframe
  · rw [(knowBulkInv_union (GF := GF) hdisj).to_eq]
    isplit
    · iexact KI1
    · iexact KI2

end GuardCore

end VerusBelt.Guarding
