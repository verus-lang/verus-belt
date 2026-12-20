/-
Port of `src/guarding/guard.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard.Core
public import VerusBelt.Guarding.Guard.CoreAnd

@[expose] public section

/-!
# `guarding.guard` — the derived public `guards_*` API

This file ports `guard.v:864-1680`: the public API of the guarding modality,
derived from the structural `lfguards` layer in `VerusBelt.Guarding.Guard.Core`
and the ∧-rules in `VerusBelt.Guarding.Guard.CoreAnd`.

Almost every proof here follows the same recipe as the Rocq source: unfold
`guards` (Rocq's `rewrite guards_unseal; unfold guards_def`), destructure the
`□ ∃ m, ⌜m ⊆ E⌝ ∗ lfguards …`, apply the corresponding `lfguards_*` lemma, and
repackage. That recipe is factored into `guards_of_lfguards` /
`guards_elim` below.

## Port notes

* Rocq states many of these with an `-∗` chain (`A -∗ B -∗ C`), which under
  `bi_emp_valid` means `⊢ A -∗ B -∗ C`. That spelling is preserved here, so
  callers can `iapply` them exactly as the Rocq proofs do. The helpers
  `wand_of_sep₂` … `wand_of_sep₄` turn the corresponding `∗`-entailment into
  that shape, and `sep_of_wand₂` … `sep_of_wand₄` convert back, which is how the
  `n = 0` specialisations are derived from their `_later` counterparts.
* Everywhere the Rocq proof collapses a `▷^[0]`, nothing is needed: `▷^[0] X` is
  `Nat.repeat later 0 X`, i.e. *definitionally* `X`. The accompanying nested
  `|={E1,E2}=> |={E2,E3}=>` is collapsed with `Iris.BI.fupd_trans`.
* `lguards_equiv_except0` is stated with `⊢` in the Rocq source (not `⊣⊢`).
  `lguards0_eq_guards` *is* a `⊣⊢`, and in Lean it is literally `.rfl`, since
  `P &&{E}&&> Q` is notation for `guards 0 E P Q`.
* `guards_exists` (`guard.v:1562-1568`) is **commented out** in the Rocq source — an
  abandoned attempt with an unfinished proof. It is deliberately *not* ported; see
  the section below for why it is not provable as stated.
* The `pointProp`-based rules inherit `[OrdIncN (IResUR GF)]` from
  `own_separates_out_*_point` (see `FactoringProps.lean`); they are grouped in a
  `Point` section.
* Rocq's `inG Σ A` becomes `{FF : COFE.OFunctorPre} [RFunctorContractive FF]
  [ElemG GF FF]` with resources in `FF.ap (IProp GF)` (see `AuthFragUtil.lean`).
-/

namespace VerusBelt.Guarding

open Iris Iris.BI Iris.BI.BigSepS OFE

section GuardLaws

open Iris.Std.LawfulSet

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]

local stepindex Nat
local bi (IProp GF)

/-! ### Plumbing

Rocq's `iIntros`/`iModIntro`/`iExists`/`iPureIntro` boilerplate around
`guards_unseal`, isolated. -/

/-- Turn an `A ∗ B ⊢ C` into Rocq's `⊢ A -∗ B -∗ C` spelling. -/
private theorem wand_of_sep₂ {A B C : IProp GF} (h : iprop(A ∗ B) ⊢ C) :
    ⊢ iprop(A -∗ B -∗ C) :=
  BI.wand_intro (emp_sep.mp.trans (BI.wand_intro h))

/-- Turn an `A ∗ B ∗ C ⊢ D` into Rocq's `⊢ A -∗ B -∗ C -∗ D` spelling. -/
private theorem wand_of_sep₃ {A B C D : IProp GF} (h : iprop(A ∗ B ∗ C) ⊢ D) :
    ⊢ iprop(A -∗ B -∗ C -∗ D) :=
  wand_of_sep₂ (BI.wand_intro (sep_assoc.mp.trans h))

/-- Turn an `A ∗ B ∗ C ∗ D ⊢ E` into Rocq's `⊢ A -∗ B -∗ C -∗ D -∗ E` spelling. -/
private theorem wand_of_sep₄ {A B C D E : IProp GF} (h : iprop(A ∗ B ∗ C ∗ D) ⊢ E) :
    ⊢ iprop(A -∗ B -∗ C -∗ D -∗ E) :=
  wand_of_sep₃ (BI.wand_intro (sep_assoc.mp.trans ((sep_mono_right sep_assoc.mp).trans h)))

/-- `⊢ A` and `A ⊢ B` give `⊢ A -∗ B`. -/
private theorem valid_wand {A B : IProp GF} (h : A ⊢ B) : ⊢ iprop(A -∗ B) :=
  BI.wand_intro (emp_sep.mp.trans h)

/-- `⊢ A` gives `⊢ □ A`. -/
private theorem valid_intuitionistically {A : IProp GF} (h : ⊢ A) : ⊢ iprop(□ A) :=
  intuitionistically_emp.mpr.trans (intuitionistically_mono h)

/-- `⊢ A` and `⊢ B` give `⊢ A ∗ B`. -/
private theorem valid_sep {A B : IProp GF} (hA : ⊢ A) (hB : ⊢ B) : ⊢ iprop(A ∗ B) :=
  (sep_emp (P := (emp : IProp GF))).mpr.trans (sep_mono hA hB)

/-- Feed an unconditionally valid `B` into the right-hand side of `A ∗ B ⊢ C`.

This is Rocq's `iDestruct (lem) as "g2"; iApply (… with "g g2")` idiom. -/
private theorem use_valid_right {A B C : IProp GF} (hB : ⊢ B) (h : iprop(A ∗ B) ⊢ C) : A ⊢ C :=
  sep_emp.mpr.trans ((sep_mono_right hB).trans h)

/-- Feed an unconditionally valid `A` into the left-hand side of `A ∗ B ⊢ C`. -/
private theorem use_valid_left {A B C : IProp GF} (hA : ⊢ A) (h : iprop(A ∗ B) ⊢ C) : B ⊢ C :=
  emp_sep.mpr.trans ((sep_mono_left hA).trans h)

/-- Use a lemma stated in Rocq's `⊢ A -∗ B -∗ C` shape as an `A ∗ B ⊢ C` entailment. -/
private theorem sep_of_wand₂ {A B C : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C)) :
    iprop(A ∗ B) ⊢ C :=
  ((sep_mono_left (emp_sep.mpr.trans (sep_mono_left h))).trans
    (sep_mono_left wand_elim_left)).trans wand_elim_left

/-- Use a lemma stated in Rocq's `⊢ A -∗ B -∗ C -∗ D` shape as an `A ∗ B ∗ C ⊢ D`
entailment. -/
private theorem sep_of_wand₃ {A B C D : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C -∗ D)) :
    iprop(A ∗ B ∗ C) ⊢ D :=
  (sep_assoc.mpr.trans (sep_mono_left (sep_of_wand₂ h))).trans wand_elim_left

/-- Use a lemma stated in Rocq's `⊢ A -∗ B -∗ C -∗ D -∗ E` shape as an
`A ∗ B ∗ C ∗ D ⊢ E` entailment. -/
private theorem sep_of_wand₄ {A B C D E : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C -∗ D -∗ E)) :
    iprop(A ∗ B ∗ C ∗ D) ⊢ E :=
  ((sep_mono_right sep_assoc.mpr).trans
      (sep_assoc.mpr.trans (sep_mono_left (sep_of_wand₃ h)))).trans wand_elim_left

/-- Rewrite the right-hand side of a `guards` along a bi-entailment. -/
private theorem guards_congr_right {n : Nat} {E : CoPset} {P Q Q' : IProp GF} (h : Q ⊣⊢ Q') :
    (P &&{E; n}&&> Q) ⊢ P &&{E; n}&&> Q' := by rw [h.to_eq]

/-- Build a `guards` out of a persistent `lfguards` at a concrete mask `m ⊆ E`.

This is the `iModIntro; iExists m; iSplit; [iPureIntro | …]` tail shared by
essentially every proof in this file. -/
private theorem guards_of_lfguards {n : Nat} {E : CoPset} {P Q : IProp GF} (m : PosSet)
    (hm : ∀ x, x ∈ m → x ∈ E) : iprop(□ (P &&{m; n}&&$> Q)) ⊢ P &&{E; n}&&> Q := by
  unfold guards
  iintro #g
  imodintro
  iexists m
  isplitl []
  · ipureintro
    exact hm
  · iexact g

/-- Build a `guards` out of an *unconditionally valid* `lfguards`. -/
private theorem guards_of_valid_lfguards {n : Nat} {E : CoPset} {P Q : IProp GF} (m : PosSet)
    (hm : ∀ x, x ∈ m → x ∈ E) (h : ⊢ P &&{m; n}&&$> Q) : ⊢ P &&{E; n}&&> Q :=
  (intuitionistically_emp.mpr.trans (intuitionistically_mono h)).trans
    (guards_of_lfguards m hm)

/-! ### Reflexivity (`guard.v:866`) -/

/-- `guarding.guard.guards_refl`: `⊢ P &&{ E ; n }&&> P`. -/
theorem guards_refl (E : CoPset) (P : IProp GF) (n : Nat) : ⊢ P &&{E; n}&&> P :=
  guards_of_valid_lfguards ∅ (fun _ h => absurd h mem_empty) (lfguards_refl P n)

/-! ### Transitivity (`guard.v:876-910`) -/

/-- The `∗`-form of `guards_transitive_additive`, from which the `-∗` forms follow. -/
private theorem guards_transitive_additive_sep (E : CoPset) (P Q R : IProp GF) (n m : Nat) :
    iprop((P &&{E; n}&&> Q) ∗ (Q &&{E; m}&&> R)) ⊢ P &&{E; n + m}&&> R := by
  unfold guards
  iintro ⟨#x, #y⟩
  icases x with ⟨%mx, %condx, x⟩
  icases y with ⟨%my, %condy, y⟩
  imodintro
  iexists (mx ∪ my)
  isplitl []
  · ipureintro
    intro z hz
    exact (mem_union.mp hz).elim (condx z) (condy z)
  · iapply lfguards_transitive (mx ∪ my) P Q R n m
    iapply lfguards_weaken_mask_2 P Q Q R mx my n m
    isplitl []
    · iexact x
    · iexact y

/-- `guarding.guard.guards_transitive_additive`:
`(P &&{E;n}&&> Q) -∗ (Q &&{E;m}&&> R) -∗ (P &&{E;n+m}&&> R)`. -/
theorem guards_transitive_additive (E : CoPset) (P Q R : IProp GF) (n m : Nat) :
    ⊢ iprop((P &&{E; n}&&> Q) -∗ (Q &&{E; m}&&> R) -∗ (P &&{E; n + m}&&> R)) :=
  wand_of_sep₂ (guards_transitive_additive_sep E P Q R n m)

/-- `guarding.guard.guards_transitive_left`. -/
theorem guards_transitive_left (E : CoPset) (P Q R : IProp GF) (n : Nat) :
    ⊢ iprop((P &&{E; n}&&> Q) -∗ (Q &&{E}&&> R) -∗ (P &&{E; n}&&> R)) :=
  guards_transitive_additive E P Q R n 0

/-- `guarding.guard.guards_transitive_right`. -/
theorem guards_transitive_right (E : CoPset) (P Q R : IProp GF) (m : Nat) :
    ⊢ iprop((P &&{E}&&> Q) -∗ (Q &&{E; m}&&> R) -∗ (P &&{E; m}&&> R)) := by
  have h := guards_transitive_additive E P Q R 0 m
  rwa [Nat.zero_add] at h

/-- `guarding.guard.guards_transitive`. -/
theorem guards_transitive (E : CoPset) (P Q R : IProp GF) :
    ⊢ iprop((P &&{E}&&> Q) -∗ (Q &&{E}&&> R) -∗ (P &&{E}&&> R)) :=
  guards_transitive_additive E P Q R 0 0

/-! ### Mask and later weakening (`guard.v:913-930`) -/

/-- `guarding.guard.guards_weaken_mask`. -/
theorem guards_weaken_mask (E E' : CoPset) (P Q : IProp GF) (n : Nat) (is_subset : E ⊆ E') :
    (P &&{E; n}&&> Q) ⊢ P &&{E'; n}&&> Q := by
  unfold guards
  iintro #x
  icases x with ⟨%m, %cond, x⟩
  imodintro
  iexists m
  isplitl []
  · ipureintro
    exact fun z hz => is_subset z (cond z hz)
  · iexact x

/-- `guarding.guard.lguards_weaken_later`. -/
theorem lguards_weaken_later (P Q : IProp GF) (E : CoPset) (n m : Nat) (n_le_m : n ≤ m) :
    (P &&{E; n}&&> Q) ⊢ P &&{E; m}&&> Q := by
  unfold guards
  iintro #J
  icases J with ⟨%m0, %k, J⟩
  imodintro
  iexists m0
  isplitl []
  · ipureintro
    exact k
  · iapply lfguards_weaken_later P Q m0 n m n_le_m
    iexact J

/-! ### Weaken-by-separation (`guard.v:933-991`) -/

/-- `guarding.guard.guards_weaken_sep_l`: `⊢ (P ∗ Q) &&{E;n}&&> P`. -/
theorem guards_weaken_sep_l (E : CoPset) (P Q : IProp GF) (n : Nat) :
    ⊢ iprop(P ∗ Q) &&{E; n}&&> P :=
  guards_of_valid_lfguards ∅ (fun _ h => absurd h mem_empty) (lfguards_weaken_sep P Q n)

/-- `guarding.guard.guards_weaken_sep_r`: `⊢ (P ∗ Q) &&{E;n}&&> Q`. -/
theorem guards_weaken_sep_r (E : CoPset) (P Q : IProp GF) (n : Nat) :
    ⊢ iprop(P ∗ Q) &&{E; n}&&> Q := by
  have h := guards_weaken_sep_l E Q P n
  rwa [(sep_comm : iprop(Q ∗ P) ⊣⊢ iprop(P ∗ Q)).to_eq] at h

/-- `guarding.guard.guards_weaken_rhs_sep_l`. -/
theorem guards_weaken_rhs_sep_l (E : CoPset) (P Q R : IProp GF) (n : Nat) :
    (P &&{E; n}&&> iprop(Q ∗ R)) ⊢ P &&{E; n}&&> Q :=
  use_valid_right (guards_weaken_sep_l E Q R 0)
    (guards_transitive_additive_sep E P iprop(Q ∗ R) Q n 0)

/-- `guarding.guard.guards_weaken_rhs_sep_r`. -/
theorem guards_weaken_rhs_sep_r (E : CoPset) (P Q R : IProp GF) (n : Nat) :
    (P &&{E; n}&&> iprop(Q ∗ R)) ⊢ P &&{E; n}&&> R :=
  use_valid_right (guards_weaken_sep_r E Q R 0)
    (guards_transitive_additive_sep E P iprop(Q ∗ R) R n 0)

/-- `guarding.guard.guards_weaken_lhs_sep_l`. -/
theorem guards_weaken_lhs_sep_l (E : CoPset) (P Q R : IProp GF) (n : Nat) :
    (P &&{E; n}&&> Q) ⊢ iprop(P ∗ R) &&{E; n}&&> Q := by
  have h := guards_transitive_additive_sep E iprop(P ∗ R) P Q 0 n
  rw [Nat.zero_add] at h
  exact use_valid_left (guards_weaken_sep_l E P R 0) h

/-- `guarding.guard.guards_weaken_lhs_sep_r`. -/
theorem guards_weaken_lhs_sep_r (E : CoPset) (P Q R : IProp GF) (n : Nat) :
    (P &&{E; n}&&> Q) ⊢ iprop(R ∗ P) &&{E; n}&&> Q := by
  have h := guards_transitive_additive_sep E iprop(R ∗ P) P Q 0 n
  rw [Nat.zero_add] at h
  exact use_valid_left (guards_weaken_sep_r E R P 0) h

/-- `guarding.guard.guards_true`: `⊢ P &&{E;n}&&> True`. -/
theorem guards_true (E : CoPset) (P : IProp GF) (n : Nat) :
    ⊢ P &&{E; n}&&> iprop(True) := by
  have h := guards_weaken_sep_r E P iprop(True) n
  rwa [(sep_true (P := P)).to_eq] at h

/-- `guarding.guard.guards_false`: `⊢ False &&{E;n}&&> P`. -/
theorem guards_false (E : CoPset) (P : IProp GF) (n : Nat) :
    ⊢ (iprop(False) : IProp GF) &&{E; n}&&> P := by
  have h := guards_weaken_sep_l E P (iprop(False) : IProp GF) n
  rwa [(sep_false (P := P)).to_eq] at h

/-! ### Opening and updating (`guard.v:1007-1078`) -/

/-- `guarding.guard.guards_open_later`. -/
theorem guards_open_later (P Q : IProp GF) (E F : CoPset) (n : Nat) (su : F ⊆ E) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ P ={E, E \ F}=∗
      ▷^[n] (|={E \ F}=> (Q ∗ (Q ={E \ F, E}=∗ P)))) := by
  unfold guards
  iintro #g p
  icases g with ⟨%m, %cond, g⟩
  have ss : ∀ x, (x ∈ m ∨ x ∈ (E \ F : CoPset)) → x ∈ E := by
    rintro x (h | h)
    · exact su x (cond x h)
    · exact (mem_diff.mp h).1
  have di : ∀ x, x ∈ m ∧ x ∈ (E \ F : CoPset) → False := by
    rintro x ⟨h1, h2⟩
    exact (mem_diff.mp h2).2 (cond x h1)
  iapply lfguards_open P Q E (E \ F) m n ss di
  isplitl [p]
  · iexact p
  · iexact g

/-- `guarding.guard.guards_open`. -/
theorem guards_open (P Q : IProp GF) (E F : CoPset) (su : F ⊆ E) :
    ⊢ iprop((P &&{F}&&> Q) -∗ P ={E, E \ F}=∗ (Q ∗ (Q ={E \ F, E}=∗ P))) :=
  -- `▷^[0] X` is definitionally `X`, so `guards_open_later … 0` already has the shape
  -- `|={E, E∖F}=> |={E∖F, E∖F}=> _`; `fupd_trans` collapses it.
  wand_of_sep₂ ((sep_of_wand₂ (guards_open_later P Q E F 0 su)).trans fupd_trans)

/-- `guarding.guard.guards_upd_later`. -/
theorem guards_upd_later (P Q X Y : IProp GF) (E F : CoPset) (n : Nat) (disj : E ## F) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ (Q ∗ X ={E}=∗ Q ∗ Y) -∗
      (P ∗ X ={E ∪ F, E}=∗ ▷^[n] (|={E, E ∪ F}=> P ∗ Y))) := by
  have he : ((E ∪ F) \ F : CoPset) = E := Iris.Std.LawfulSet.ext fun z => by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_diff.mp hz
      exact (mem_union.mp h1).elim id (fun h => absurd h h2)
    · exact mem_diff.mpr ⟨mem_union.mpr (Or.inl hz), fun h => disj z ⟨hz, h⟩⟩
  have h := guards_open_later P Q (E ∪ F) F n (fun z hz => mem_union.mpr (Or.inr hz))
  rw [he] at h
  iintro #G Upd ⟨p, x⟩
  imod h $$ G p with Opened
  imodintro
  inext
  imod Opened with ⟨q, back⟩
  ihave qx : iprop(Q ∗ X) $$ [q x]
  · isplitl [q]
    · iexact q
    · iexact x
  imod Upd $$ qx with ⟨q2, y⟩
  imod back $$ q2 with p2
  imodintro
  isplitl [p2]
  · iexact p2
  · iexact y

/-- `guarding.guard.guards_upd`. -/
theorem guards_upd (P Q X Y : IProp GF) (E F : CoPset) (disj : E ## F) :
    ⊢ iprop((P &&{F}&&> Q) -∗ (Q ∗ X ={E}=∗ Q ∗ Y) -∗ (P ∗ X ={E ∪ F}=∗ P ∗ Y)) :=
  wand_of_sep₃ ((sep_of_wand₃ (guards_upd_later P Q X Y E F 0 disj)).trans fupd_trans)

/-- `guarding.guard.lguards_open_two_simultaneously`. -/
theorem lguards_open_two_simultaneously (P Q R : IProp GF) (E F : CoPset) (n : Nat)
    (su : F ⊆ E) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ (P &&{F; n}&&> R) -∗ P ={E, E \ F}=∗
      (∃ T : IProp GF, T ∗ (T -∗ ▷^[n] ◇ (Q ∗ (Q -∗ T))) ∗ (T -∗ ▷^[n] ◇ (R ∗ (R -∗ T)))
        ∗ (T ={E \ F, E}=∗ P))) := by
  unfold guards
  iintro #q #r p
  icases q with ⟨%m1, %cond1, q⟩
  icases r with ⟨%m2, %cond2, r⟩
  have cond : ∀ x, x ∈ (m1 ∪ m2 : PosSet) → x ∈ F := fun x hx =>
    (mem_union.mp hx).elim (cond1 x) (cond2 x)
  have ss : ∀ x, (x ∈ (m1 ∪ m2 : PosSet) ∨ x ∈ (E \ F : CoPset)) → x ∈ E := by
    rintro x (h | h)
    · exact su x (cond x h)
    · exact (mem_diff.mp h).1
  have di : ∀ x, x ∈ (m1 ∪ m2 : PosSet) ∧ x ∈ (E \ F : CoPset) → False := by
    rintro x ⟨h1, h2⟩
    exact (mem_diff.mp h2).2 (cond x h1)
  ihave qr : iprop((P &&{m1 ∪ m2; n}&&$> Q) ∗ (P &&{m1 ∪ m2; n}&&$> R)) $$ []
  · iapply lfguards_weaken_mask_2 P Q P R m1 m2 n n
    isplitl []
    · iexact q
    · iexact r
  icases qr with ⟨q1, r1⟩
  iapply lfguards_open_two_simultaneously P Q R E (E \ F) (m1 ∪ m2) n ss di
  isplitl [p]
  · iexact p
  · isplitl [q1]
    · iexact q1
    · iexact r1

/-- `guarding.guard.guards_open_two_simultaneously`. -/
theorem guards_open_two_simultaneously (P Q R : IProp GF) (E F : CoPset) (su : F ⊆ E) :
    ⊢ iprop((P &&{F}&&> Q) -∗ (P &&{F}&&> R) -∗ P ={E, E \ F}=∗
      (∃ T : IProp GF, T ∗ (T -∗ ◇ (Q ∗ (Q -∗ T))) ∗ (T -∗ ◇ (R ∗ (R -∗ T)))
        ∗ (T ={E \ F, E}=∗ P))) :=
  -- `▷^[0]` is definitionally transparent.
  lguards_open_two_simultaneously P Q R E F 0 su

/-! ### `◇` / `▷` manipulation (`guard.v:1080-1174`) -/

/-- `guarding.guard.lguards_weaken_except0`. -/
theorem lguards_weaken_except0 (P Q : IProp GF) (n : Nat) (E : CoPset) :
    iprop(□ (P -∗ ▷^[n] ◇ (Q ∗ (Q -∗ P)))) ⊢ P &&{E; n}&&> Q :=
  (intuitionistically_idem.mpr.trans
      (intuitionistically_mono (lfguards_weaken_except0 P Q n))).trans
    (guards_of_lfguards ∅ (fun _ h => absurd h mem_empty))

/-- `guarding.guard.lguards_equiv_except0`.

Note: the Rocq statement is a plain `⊢`, not a `⊣⊢`. -/
theorem lguards_equiv_except0 (P Q : IProp GF) (n : Nat) (E : CoPset) :
    iprop(□ (P -∗ ▷^[n] ◇ Q) ∗ □ (Q -∗ P)) ⊢ P &&{E; n}&&> Q := by
  refine intuitionistically_sep.mpr.trans ?_
  refine (intuitionistically_mono (BI.wand_intro ?_)).trans (lguards_weaken_except0 P Q n E)
  -- `(A ∗ B) ∗ P ⊢ (A ∗ P) ∗ B`, use `A` on `P`, then frame `B` under `▷^[n] ◇`.
  refine sep_right_comm.mp.trans ?_
  refine (sep_mono_left wand_elim_left).trans ?_
  refine (sep_mono_right (laterN_intro n)).trans ?_
  exact (laterN_sep n).mpr.trans (laterN_mono n except0_frame_right)

/-- `guarding.guard.lguards_weaken`. -/
theorem lguards_weaken (P Q : IProp GF) (n : Nat) (E : CoPset) :
    iprop(□ (P -∗ ▷^[n] (Q ∗ (Q -∗ P)))) ⊢ P &&{E; n}&&> Q :=
  (intuitionistically_mono (wand_mono_right (laterN_mono n except0_intro))).trans
    (lguards_weaken_except0 P Q n E)

/-- `guarding.guard.guards_weaken`. -/
theorem guards_weaken (P Q : IProp GF) (E : CoPset) :
    iprop(□ (P -∗ (Q ∗ (Q -∗ P)))) ⊢ P &&{E; 0}&&> Q :=
  lguards_weaken P Q 0 E

/-- `guarding.guard.guards_later_add_1`. -/
theorem guards_later_add_1 (P : IProp GF) (E : CoPset) :
    ⊢ iprop(▷ P) &&{E; 1}&&> P := by
  refine (valid_intuitionistically (valid_wand ?_)).trans (lguards_weaken iprop(▷ P) P 1 E)
  exact laterN_mono 1 (sep_emp.mpr.trans (sep_mono_right (valid_wand (laterN_intro 1))))

/-- `guarding.guard.guards_later_add_n`. -/
theorem guards_later_add_n (P : IProp GF) (E : CoPset) (n : Nat) :
    ⊢ iprop(▷^[n] P) &&{E; n}&&> P := by
  refine (valid_intuitionistically (valid_wand ?_)).trans (lguards_weaken iprop(▷^[n] P) P n E)
  exact laterN_mono n
    (sep_emp.mpr.trans (sep_mono_right (valid_wand (laterN_intro n))))

/-- `guarding.guard.guards_remove_later_or_r`. -/
theorem guards_remove_later_or_r (P Q : IProp GF) (E : CoPset) [Timeless P] :
    ⊢ iprop(Q ∨ ▷ P) &&{E}&&> iprop(Q ∨ P) := by
  refine (valid_sep (valid_intuitionistically (valid_wand ?_))
    (valid_intuitionistically (valid_wand ?_))).trans
    (lguards_equiv_except0 iprop(Q ∨ ▷ P) iprop(Q ∨ P) 0 E)
  · exact BI.or_elim (BI.or_intro_l.trans except0_intro)
      (Timeless.timeless.trans (except0_mono BI.or_intro_r))
  · exact BI.or_elim BI.or_intro_l (BI.later_intro.trans BI.or_intro_r)

/-- `guarding.guard.guards_remove_later`. -/
theorem guards_remove_later (P : IProp GF) (E : CoPset) [Timeless P] :
    ⊢ iprop(▷ P) &&{E}&&> P :=
  (valid_sep (valid_intuitionistically (valid_wand Timeless.timeless))
      (valid_intuitionistically (valid_wand BI.later_intro))).trans
    (lguards_equiv_except0 iprop(▷ P) P 0 E)

/-- `guarding.guard.guards_remove_later_rhs`. -/
theorem guards_remove_later_rhs (X P : IProp GF) (E : CoPset) [Timeless P] :
    (X &&{E}&&> iprop(▷ P)) ⊢ X &&{E}&&> P :=
  use_valid_right (guards_remove_later P E)
    (guards_transitive_additive_sep E X iprop(▷ P) P 0 0)

/-- `guarding.guard.lguards0_eq_guards`.

In the Lean port `P &&{E}&&> Q` *is* notation for `guards 0 E P Q`, so this is
`.rfl` — it is kept only so the two developments can be cross-referenced. -/
theorem lguards0_eq_guards (P Q : IProp GF) (E : CoPset) :
    (P &&{E; 0}&&> Q) ⊣⊢ (P &&{E}&&> Q) := .rfl

/-- `guarding.guard.guards_later_absorb_n`. -/
theorem guards_later_absorb_n (P Q : IProp GF) (E : CoPset) (n m : Nat) :
    (P &&{E; n}&&> iprop(▷^[m] Q)) ⊢ P &&{E; n + m}&&> Q :=
  use_valid_right (guards_later_add_n Q E m)
    (guards_transitive_additive_sep E P iprop(▷^[m] Q) Q n m)

/-- `guarding.guard.guards_later_absorb_1`. -/
theorem guards_later_absorb_1 (P Q : IProp GF) (E : CoPset) (n : Nat) :
    (P &&{E; n}&&> iprop(▷ Q)) ⊢ P &&{E; n + 1}&&> Q :=
  guards_later_absorb_n P Q E n 1

/-! ### Extracting persistent propositions (`guard.v:1176-1259`) -/

/-- `guarding.guard.guards_extract_persistent_later`. -/
theorem guards_extract_persistent_later (P Q R : IProp GF) (E F : CoPset) (n : Nat)
    [Persistent R] (su : F ⊆ E) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ P -∗ (Q -∗ R) ={E, E \ F}=∗
      ▷^[n] (|={E \ F, E}=> P ∗ R)) := by
  iintro #G p qtor
  imod guards_open_later P Q E F n su $$ G p with Opened
  imodintro
  inext
  imod Opened with ⟨q, back⟩
  ihave #r : R $$ [qtor q]
  · iapply qtor $$ q
  imod back $$ q with p2
  imodintro
  isplitl [p2]
  · iexact p2
  · iexact r

/-- `guarding.guard.guards_extract_persistent`. -/
theorem guards_extract_persistent (P Q R : IProp GF) (E F : CoPset)
    [Persistent R] (su : F ⊆ E) :
    ⊢ iprop((P &&{F}&&> Q) -∗ P -∗ (Q -∗ R) ={E}=∗ P ∗ R) :=
  wand_of_sep₃ ((sep_of_wand₃ (guards_extract_persistent_later P Q R E F 0 su)).trans fupd_trans)

/-- `guarding.guard.guards_extract_persistent2_later`. -/
theorem guards_extract_persistent2_later (X P Q R : IProp GF) (E F : CoPset) (n : Nat)
    [Persistent R] (su : F ⊆ E) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ X -∗ P -∗ (X ∗ Q -∗ R) ={E, E \ F}=∗
      ▷^[n] (|={E \ F, E}=> X ∗ P ∗ R)) := by
  -- Rocq routes this through `guards_upd_later` at mask `∅` plus `fupd_mask_frame_r`
  -- gymnastics; going straight through `guards_open_later` is shorter and avoids the
  -- mask algebra entirely.
  iintro #G x p impl
  imod guards_open_later P Q E F n su $$ G p with Opened
  imodintro
  inext
  imod Opened with ⟨q, back⟩
  ihave #r : R $$ [impl x q]
  · iapply impl
    isplitl [x]
    · iexact x
    · iexact q
  imod back $$ q with p2
  imodintro
  isplitl [x]
  · iexact x
  · isplitl [p2]
    · iexact p2
    · iexact r

/-- `guarding.guard.guards_extract_persistent2`. -/
theorem guards_extract_persistent2 (X P Q R : IProp GF) (E F : CoPset)
    [Persistent R] (su : F ⊆ E) :
    ⊢ iprop((P &&{F}&&> Q) -∗ X -∗ P -∗ (X ∗ Q -∗ R) ={E}=∗ X ∗ P ∗ R) :=
  wand_of_sep₄
    ((sep_of_wand₄ (guards_extract_persistent2_later X P Q R E F 0 su)).trans fupd_trans)

/-- `guarding.guard.unguard_pers_later`. -/
theorem unguard_pers_later (A B C G : IProp GF) [Persistent C] (E : CoPset) (n : Nat)
    (hyp : iprop(A ∗ B) ⊢ C) :
    ⊢ iprop((G &&{E; n}&&> A) -∗ G -∗ B ={E, ∅}=∗
      ▷^[n] (|={∅, E}=> G ∗ (G &&{E; n}&&> A) ∗ B ∗ C)) := by
  have he : (E \ E : CoPset) = ∅ := Iris.Std.LawfulSet.ext fun z =>
    ⟨fun hz => absurd (mem_diff.mp hz).1 (mem_diff.mp hz).2, fun hz => absurd hz mem_empty⟩
  have h := guards_open_later G A E E n (fun _ hz => hz)
  rw [he] at h
  iintro #gu g b
  imod h $$ gu g with Opened
  imodintro
  inext
  imod Opened with ⟨a, back⟩
  ihave #c : C $$ [a b]
  · iapply hyp
    isplitl [a]
    · iexact a
    · iexact b
  imod back $$ a with g2
  imodintro
  isplitl [g2]
  · iexact g2
  · isplitl []
    · iexact gu
    · isplitl [b]
      · iexact b
      · iexact c

/-- `guarding.guard.unguard_pers` (Unguard-Pers). -/
theorem unguard_pers (A B C G : IProp GF) [Persistent C] (E : CoPset)
    (hyp : iprop(A ∗ B) ⊢ C) :
    ⊢ iprop((G &&{E}&&> A) -∗ G -∗ B ={E}=∗ G ∗ (G &&{E}&&> A) ∗ B ∗ C) :=
  wand_of_sep₃ ((sep_of_wand₃ (unguard_pers_later A B C G E 0 hyp)).trans fupd_trans)

/-! ### Moving persistent propositions into guards (`guard.v:1261-1283`) -/

/-- `guarding.guard.guards_include_pers`. -/
theorem guards_include_pers (P X Q : IProp GF) (F : CoPset) (n : Nat) [Persistent P] :
    ⊢ iprop(P -∗ (X &&{F; n}&&> Q) -∗ (X &&{F; n}&&> iprop(Q ∗ P))) := by
  unfold guards
  iintro #p #g
  icases g with ⟨%m, %cond, g⟩
  imodintro
  iexists m
  isplitl []
  · ipureintro
    exact cond
  · iapply (lfguards_include_pers P X Q m n).trans intuitionistically_elim
    isplitl []
    · iexact p
    · imodintro
      iexact g

/-- `guarding.guard.guards_include_pers_simple`. -/
theorem guards_include_pers_simple (C : IProp GF) (E : CoPset) (n : Nat) [Persistent C] :
    C ⊢ iprop(True) &&{E; n}&&> C := by
  iintro #r
  iapply guards_weaken_rhs_sep_r E iprop(True) iprop(True) C n
  iapply guards_include_pers C iprop(True) iprop(True) E n
  · iexact r
  · iapply guards_refl E iprop(True) n

/-! ### Conjunction and factoring (`guard.v:1287-1477`) -/

section Point

variable [OrdIncN (IResUR GF)]

/-- `guarding.guard.guards_point` (Guard-Implies). -/
theorem guards_point (P Q : IProp GF) (E : CoPset) (n : Nat) (point : pointProp Q)
    (p_entails_q : P ⊢ Q) : ⊢ P &&{E; n}&&> Q := by
  refine (valid_intuitionistically (valid_wand ?_)).trans (lguards_weaken P Q n E)
  refine Entails.trans ?_ (laterN_intro n)
  exact (emp_sep.mpr.trans (sep_mono_left (valid_wand p_entails_q))).trans
    (own_separates_out_point P Q point)

/-- `guarding.guard.guards_weaken_rhs_point`. -/
theorem guards_weaken_rhs_point (P Q S : IProp GF) (F : CoPset) (n : Nat)
    (point : pointProp S) (qrx : Q ⊢ S) :
    (P &&{F; n}&&> Q) ⊢ P &&{F; n}&&> S :=
  use_valid_right (guards_point Q S F 0 point qrx)
    (guards_transitive_additive_sep F P Q S n 0)

/-- `guarding.guard.guards_and_point`. -/
theorem guards_and_point (P Q R S : IProp GF) (F : CoPset) (n : Nat) (point : pointProp S)
    (qrx : iprop(Q ∧ R) ⊢ S) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ (P &&{F; n}&&> R) -∗ (P &&{F; n}&&> S)) := by
  unfold guards
  iintro #q #r
  icases q with ⟨%m1, %cond1, q⟩
  icases r with ⟨%m2, %cond2, r⟩
  imodintro
  iexists (m1 ∪ m2)
  isplitl []
  · ipureintro
    intro z hz
    exact (mem_union.mp hz).elim (cond1 z) (cond2 z)
  · iapply lfguards_and P Q R S (m1 ∪ m2) n point qrx
    iapply lfguards_weaken_mask_2 P Q P R m1 m2 n n
    isplitl []
    · iexact q
    · iexact r

/-- `guarding.guard.guards_and_point_or_false`.

Like `guards_and_point`, but the conjunction need only imply `S ∨ F`, for a
persistent `F` that itself guards `False`. -/
theorem guards_and_point_or_false (P Q R S F : IProp GF) (E : CoPset) (n m : Nat)
    (point : pointProp S) [Persistent F] (qrx : iprop(Q ∧ R) ⊢ iprop(S ∨ F)) :
    ⊢ iprop((P &&{E; n}&&> Q) -∗ (P &&{E; n}&&> R) -∗
      (F &&{E; m}&&> (iprop(False) : IProp GF)) -∗ (P &&{E; n + m}&&> S)) := by
  unfold guards
  iintro #q #r #f
  icases q with ⟨%m1, %cond1, q⟩
  icases r with ⟨%m2, %cond2, r⟩
  icases f with ⟨%m3, %cond3, f⟩
  imodintro
  iexists (m1 ∪ m2 ∪ m3)
  isplitl []
  · ipureintro
    intro z hz
    exact (mem_union.mp hz).elim
      (fun h => (mem_union.mp h).elim (cond1 z) (cond2 z)) (cond3 z)
  · ihave qr : iprop((P &&{m1 ∪ m2; n}&&$> Q) ∗ (P &&{m1 ∪ m2; n}&&$> R)) $$ []
    · iapply lfguards_weaken_mask_2 P Q P R m1 m2 n n
      isplitl []
      · iexact q
      · iexact r
    icases qr with ⟨q1, r1⟩
    ihave qf : iprop((P &&{m1 ∪ m2 ∪ m3; n}&&$> Q) ∗
        (F &&{m1 ∪ m2 ∪ m3; m}&&$> (iprop(False) : IProp GF))) $$ [q1]
    · iapply lfguards_weaken_mask_2 P Q F (iprop(False) : IProp GF) (m1 ∪ m2) m3 n m
      isplitl [q1]
      · iexact q1
      · iexact f
    icases qf with ⟨q2, f2⟩
    ihave rf : iprop((P &&{m1 ∪ m2 ∪ m3; n}&&$> R) ∗
        (F &&{m1 ∪ m2 ∪ m3; m}&&$> (iprop(False) : IProp GF))) $$ [r1]
    · iapply lfguards_weaken_mask_2 P R F (iprop(False) : IProp GF) (m1 ∪ m2) m3 n m
      isplitl [r1]
      · iexact r1
      · iexact f
    icases rf with ⟨r2, -⟩
    iapply lfguards_and_or_false P Q R S F (m1 ∪ m2 ∪ m3) n m point qrx
    isplitl [q2]
    · iexact q2
    · isplitl [r2]
      · iexact r2
      · iexact f2

/-- `guarding.guard.guards_and3_point_or_false`. -/
theorem guards_and3_point_or_false (P Q R B S F : IProp GF) (E : CoPset) (n m : Nat)
    (point : pointProp S) [Persistent F] (qrx : iprop(Q ∧ R ∧ B) ⊢ iprop(S ∨ F)) :
    ⊢ iprop((P &&{E; n}&&> Q) -∗ (P &&{E; n}&&> R) -∗ (P &&{E; n}&&> B) -∗
      (F &&{E; m}&&> (iprop(False) : IProp GF)) -∗ (P &&{E; n + m}&&> S)) := by
  unfold guards
  iintro #q #r #b #f
  icases q with ⟨%m1, %cond1, q⟩
  icases r with ⟨%m2, %cond2, r⟩
  icases b with ⟨%m3, %cond3, b⟩
  icases f with ⟨%m4, %cond4, f⟩
  imodintro
  iexists (m1 ∪ m2 ∪ m3 ∪ m4)
  isplitl []
  · ipureintro
    intro z hz
    refine (mem_union.mp hz).elim (fun h => ?_) (cond4 z)
    exact (mem_union.mp h).elim
      (fun h' => (mem_union.mp h').elim (cond1 z) (cond2 z)) (cond3 z)
  · ihave qr : iprop((P &&{m1 ∪ m2; n}&&$> Q) ∗ (P &&{m1 ∪ m2; n}&&$> R)) $$ []
    · iapply lfguards_weaken_mask_2 P Q P R m1 m2 n n
      isplitl []
      · iexact q
      · iexact r
    icases qr with ⟨q1, r1⟩
    ihave qb : iprop((P &&{m1 ∪ m2 ∪ m3; n}&&$> Q) ∗ (P &&{m1 ∪ m2 ∪ m3; n}&&$> B))
        $$ [q1]
    · iapply lfguards_weaken_mask_2 P Q P B (m1 ∪ m2) m3 n n
      isplitl [q1]
      · iexact q1
      · iexact b
    icases qb with ⟨q2, b2⟩
    ihave rb : iprop((P &&{m1 ∪ m2 ∪ m3; n}&&$> R) ∗ (P &&{m1 ∪ m2 ∪ m3; n}&&$> B))
        $$ [r1]
    · iapply lfguards_weaken_mask_2 P R P B (m1 ∪ m2) m3 n n
      isplitl [r1]
      · iexact r1
      · iexact b
    icases rb with ⟨r2, -⟩
    ihave qf : iprop((P &&{m1 ∪ m2 ∪ m3 ∪ m4; n}&&$> Q) ∗
        (F &&{m1 ∪ m2 ∪ m3 ∪ m4; m}&&$> (iprop(False) : IProp GF))) $$ [q2]
    · iapply lfguards_weaken_mask_2 P Q F (iprop(False) : IProp GF) (m1 ∪ m2 ∪ m3) m4 n m
      isplitl [q2]
      · iexact q2
      · iexact f
    icases qf with ⟨q3, f3⟩
    ihave rf : iprop((P &&{m1 ∪ m2 ∪ m3 ∪ m4; n}&&$> R) ∗
        (F &&{m1 ∪ m2 ∪ m3 ∪ m4; m}&&$> (iprop(False) : IProp GF))) $$ [r2]
    · iapply lfguards_weaken_mask_2 P R F (iprop(False) : IProp GF) (m1 ∪ m2 ∪ m3) m4 n m
      isplitl [r2]
      · iexact r2
      · iexact f
    icases rf with ⟨r3, -⟩
    ihave bf : iprop((P &&{m1 ∪ m2 ∪ m3 ∪ m4; n}&&$> B) ∗
        (F &&{m1 ∪ m2 ∪ m3 ∪ m4; m}&&$> (iprop(False) : IProp GF))) $$ [b2]
    · iapply lfguards_weaken_mask_2 P B F (iprop(False) : IProp GF) (m1 ∪ m2 ∪ m3) m4 n m
      isplitl [b2]
      · iexact b2
      · iexact f
    icases bf with ⟨b3, -⟩
    iapply lfguards_and3_or_false P Q R B S F (m1 ∪ m2 ∪ m3 ∪ m4) n m point qrx
    isplitl [q3]
    · iexact q3
    · isplitl [r3]
      · iexact r3
      · isplitl [b3]
        · iexact b3
        · iexact f3

section Own

variable {FF : COFE.OFunctorPre} [RFunctorContractive FF] [ElemG GF FF]

/-- `guarding.guard.guards_and_own` (Guard-And). -/
theorem guards_and_own (P Q R : IProp GF) (γ : GName) (x : FF.ap (IProp GF))
    (F : CoPset) (n : Nat) (qrx : iprop(Q ∧ R) ⊢ iOwn γ x) :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ (P &&{F; n}&&> R) -∗ (P &&{F; n}&&> iOwn γ x)) :=
  guards_and_point P Q R _ F n (pointProp_own γ x) qrx

/-- `guarding.guard.guards_and_own_sep_union`. -/
theorem guards_and_own_sep_union (P1 P2 Q R : IProp GF) (γ : GName) (x : FF.ap (IProp GF))
    (F1 F2 : CoPset) (qrx : iprop(Q ∧ R) ⊢ iOwn γ x) :
    ⊢ iprop((P1 &&{F1}&&> Q) -∗ (P2 &&{F2}&&> R) -∗
      (iprop(P1 ∗ P2) &&{F1 ∪ F2}&&> iOwn γ x)) := by
  refine wand_of_sep₂ ?_
  refine (sep_mono (guards_weaken_mask F1 (F1 ∪ F2) P1 Q 0 union_subset_left)
    (guards_weaken_mask F2 (F1 ∪ F2) P2 R 0 union_subset_right)).trans ?_
  refine (sep_mono
    (use_valid_left (guards_weaken_sep_l (F1 ∪ F2) P1 P2 0)
      (guards_transitive_additive_sep (F1 ∪ F2) iprop(P1 ∗ P2) P1 Q 0 0))
    (use_valid_left (guards_weaken_sep_r (F1 ∪ F2) P1 P2 0)
      (guards_transitive_additive_sep (F1 ∪ F2) iprop(P1 ∗ P2) P2 R 0 0))).trans ?_
  exact sep_of_wand₂ (guards_and_own iprop(P1 ∗ P2) Q R γ x (F1 ∪ F2) 0 qrx)

end Own

end Point

/-- The shared core of `guards_and_pers` / `guards_and_pers_with_excl`: the two
`lguards_open_two_simultaneously` views of `T` give `▷^[n] ◇ (Q ∧ R)`.

This is where Rocq's `iSplit` on a `∧` goal duplicates `T`; in Lean it is
`BI.and_intro`. -/
private theorem open_two_and (Q R T : IProp GF) (n : Nat) :
    iprop(T ∗ (T -∗ ▷^[n] ◇ (Q ∗ (Q -∗ T))) ∗ (T -∗ ▷^[n] ◇ (R ∗ (R -∗ T)))) ⊢
      iprop(▷^[n] ◇ (Q ∧ R)) := by
  refine (BI.and_intro ?_ ?_).trans ((laterN_and n).mpr.trans (laterN_mono n except0_and.mpr))
  · exact ((sep_mono_right sep_elim_left).trans (sep_comm.mp.trans wand_elim_left)).trans
      (laterN_mono n (except0_mono sep_elim_left))
  · exact ((sep_mono_right sep_elim_right).trans (sep_comm.mp.trans wand_elim_left)).trans
      (laterN_mono n (except0_mono sep_elim_left))

/-- `open_two_and` followed by the persistent implication `□ (Q ∧ R -∗ S)`. -/
private theorem open_two_pers (Q R S T : IProp GF) (n : Nat) :
    iprop(□ ((Q ∧ R) -∗ S) ∗
        (T ∗ (T -∗ ▷^[n] ◇ (Q ∗ (Q -∗ T))) ∗ (T -∗ ▷^[n] ◇ (R ∗ (R -∗ T))))) ⊢
      iprop(▷^[n] ◇ S) := by
  refine (sep_mono (intuitionistically_elim.trans (laterN_intro n))
    (open_two_and Q R T n)).trans ?_
  exact (laterN_sep n).mpr.trans
    (laterN_mono n (except0_frame_left.trans (except0_mono wand_elim_left)))

/-- `guarding.guard.guards_and_pers`. -/
theorem guards_and_pers (P Q R S : IProp GF) (E F : CoPset) (n : Nat) [Persistent S]
    (Hmask : F ⊆ E) :
    ⊢ iprop(□ (Q ∧ R -∗ S) -∗ (P &&{F; n}&&> Q) -∗ (P &&{F; n}&&> R) -∗
      P ={E, E \ F}=∗ ▷^[n] (|={E \ F, E}=> P ∗ S)) := by
  iintro #Impl G1 G2 p
  imod lguards_open_two_simultaneously P Q R E F n Hmask $$ G1 G2 p with
    ⟨%T, t, A1, A2, back⟩
  ihave #HS : iprop(▷^[n] ◇ S) $$ [t A1 A2]
  · iapply open_two_pers Q R S T n
    isplitl []
    · iexact Impl
    · isplitl [t]
      · iexact t
      · isplitl [A1]
        · iexact A1
        · iexact A2
  imodintro
  inext
  imod back $$ t with p2
  imod HS with HS2
  imodintro
  isplitl [p2]
  · iexact p2
  · iexact HS2

/-- The `_with_excl` variant of `open_two_pers`: the implication additionally
consumes an exclusive `T`. -/
private theorem open_two_pers_sep (Q R S T U : IProp GF) (n : Nat) :
    iprop((□ ((Q ∧ R) ∗ T -∗ S) ∗ T) ∗
        (U ∗ (U -∗ ▷^[n] ◇ (Q ∗ (Q -∗ U))) ∗ (U -∗ ▷^[n] ◇ (R ∗ (R -∗ U))))) ⊢
      iprop(▷^[n] ◇ S) := by
  refine (sep_mono (sep_mono_left intuitionistically_elim) (open_two_and Q R U n)).trans ?_
  refine (sep_mono_left (laterN_intro n)).trans ?_
  refine (laterN_sep n).mpr.trans (laterN_mono n ?_)
  refine except0_frame_left.trans (except0_mono ?_)
  exact sep_right_comm.mp.trans (sep_assoc.mp.trans wand_elim_left)

/-- `guarding.guard.guards_and_pers_with_excl`. -/
theorem guards_and_pers_with_excl (P Q R S T : IProp GF) (E F : CoPset) (n : Nat)
    [Persistent S] (Hmask : F ⊆ E) :
    ⊢ iprop(□ ((Q ∧ R) ∗ T -∗ S) -∗ (P &&{F; n}&&> Q) -∗ (P &&{F; n}&&> R) -∗
      P -∗ T ={E, E \ F}=∗ ▷^[n] (|={E \ F, E}=> P ∗ T ∗ S)) := by
  iintro #Impl G1 G2 p tt
  imod lguards_open_two_simultaneously P Q R E F n Hmask $$ G1 G2 p with
    ⟨%U, u, A1, A2, back⟩
  ihave #HS : iprop(▷^[n] ◇ S) $$ [u A1 A2 tt]
  · iapply open_two_pers_sep Q R S T U n
    isplitl [tt]
    · isplitl []
      · iexact Impl
      · iexact tt
    · isplitl [u]
      · iexact u
      · isplitl [A1]
        · iexact A1
        · iexact A2
  imodintro
  inext
  imod back $$ u with p2
  imod HS with HS2
  imodintro
  isplitl [p2]
  · iexact p2
  · isplitl [tt]
    · iexact tt
    · iexact HS2

/-! ### Guarding and disjunction (`guard.v:1479-1623`) -/

/-- `guarding.guard.guards_strengthen_exists`. -/
theorem guards_strengthen_exists {X : Type _} (P Q : IProp GF) (S R : X → IProp GF)
    (F : CoPset) (n : Nat) (pr_impl_s : ∀ x, iprop(Q ∧ R x) ⊢ S x)
    [∀ x, Persistent (S x)] :
    ⊢ iprop((P &&{F; n}&&> Q) -∗ (P &&{F; n}&&> iprop(∃ x : X, R x)) -∗
      (P &&{F; n}&&> iprop(∃ x : X, R x ∗ S x))) := by
  unfold guards
  iintro #a #b
  icases a with ⟨%m1, %cond1, q⟩
  icases b with ⟨%m2, %cond2, r⟩
  imodintro
  iexists (m1 ∪ m2)
  isplitl []
  · ipureintro
    intro z hz
    exact (mem_union.mp hz).elim (cond1 z) (cond2 z)
  · iapply lfguards_exists_strengthen P Q S R (m1 ∪ m2) n pr_impl_s
    iapply lfguards_weaken_mask_2 P Q P iprop(∃ x : X, R x) m1 m2 n n
    isplitl []
    · iexact q
    · iexact r

/-- `guarding.guard.guards_strengthen_exists_with_lhs`. -/
theorem guards_strengthen_exists_with_lhs {X : Type _} (P : IProp GF) (S R : X → IProp GF)
    (F : CoPset) (n : Nat) (pr_impl_s : ∀ x, iprop(P ∧ R x) ⊢ S x)
    [∀ x, Persistent (S x)] :
    (P &&{F; n}&&> iprop(∃ x : X, R x)) ⊢ P &&{F; n}&&> iprop(∃ x : X, R x ∗ S x) := by
  iintro #G
  iapply guards_strengthen_exists P P S R F n pr_impl_s
  · iapply guards_refl F P n
  · iexact G

/-- `guarding.guard.guards_cancel_or`. -/
theorem guards_cancel_or (P Q R S : IProp GF) (F1 F2 : CoPset) (n : Nat)
    (qrx : iprop(Q ∧ R) ⊢ (iprop(False) : IProp GF)) :
    iprop((P &&{F1; n}&&> Q) ∗ (P &&{F2; n}&&> iprop(R ∨ S))) ⊢
      P &&{F1 ∪ F2; n}&&> S := by
  -- Rocq's encoding: `R ∨ S ⊣⊢ ∃ b : bool, if b then R else S`, strengthen the
  -- existential with the persistent `⌜b = false⌝`, then read `S` back off.
  have he1 : iprop(R ∨ S) ⊣⊢ iprop(∃ b : Bool, cond b R S) := by
    refine ⟨BI.or_elim (exists_intro (Ψ := fun b : Bool => cond b R S) true)
      (exists_intro (Ψ := fun b : Bool => cond b R S) false), exists_elim fun b => ?_⟩
    cases b
    · exact BI.or_intro_r
    · exact BI.or_intro_l
  have he2 : iprop(∃ b : Bool, cond b R S ∗ ⌜b = false⌝) ⊣⊢ S := by
    refine ⟨exists_elim fun b => ?_,
      (sep_emp.mpr.trans (sep_mono_right (BI.pure_intro rfl))).trans
        (exists_intro (Ψ := fun b : Bool => iprop(cond b R S ∗ ⌜b = false⌝)) false)⟩
    cases b
    · exact sep_elim_left
    · exact (sep_mono_right (BI.pure_elim' (fun h => absurd h (by simp)))).trans
        (sep_false.mp.trans false_elim)
  have hpr : ∀ b : Bool, iprop(Q ∧ cond b R S) ⊢ (iprop(⌜b = false⌝) : IProp GF) := by
    intro b
    cases b
    · exact BI.pure_intro rfl
    · exact qrx.trans false_elim
  refine (sep_mono (guards_weaken_mask F1 (F1 ∪ F2) P Q n union_subset_left)
    (guards_weaken_mask F2 (F1 ∪ F2) P iprop(R ∨ S) n union_subset_right)).trans ?_
  refine (sep_mono_right (guards_congr_right he1)).trans ?_
  refine Entails.trans ?_ (guards_congr_right he2)
  exact sep_of_wand₂ (guards_strengthen_exists (X := Bool) P Q
    (fun b => iprop(⌜b = false⌝)) (fun b => cond b R S) (F1 ∪ F2) n hpr)

/-- `guarding.guard.guards_cancel_or_with_lhs`. -/
theorem guards_cancel_or_with_lhs (P R S : IProp GF) (F : CoPset) (n : Nat)
    (pr_impl_false : iprop(P ∧ R) ⊢ (iprop(False) : IProp GF)) :
    (P &&{F; n}&&> iprop(R ∨ S)) ⊢ P &&{F; n}&&> S := by
  have h := guards_cancel_or P P R S F F n pr_impl_false
  have e : (F ∪ F : CoPset) = F :=
    Iris.Std.LawfulSet.ext fun x => ⟨fun hx => (mem_union.mp hx).elim id id,
      fun hx => mem_union.mpr (Or.inl hx)⟩
  rw [e] at h
  exact use_valid_left (guards_refl F P n) h

/-! ### `guards_exists` is deliberately absent

`guard.v:1562-1568` contains

```coq
(*
Lemma guards_exists {X} (x0: X) (F: X -> iProp Σ) (P: iProp Σ) E
  : (∀ x , (F x) &&{E}&&> P)%I ⊢ (∃ x , F x) &&{E}&&> P.
Proof.
  unfold guards.
  iIntros "#g". iModIntro.
  *)
```

— i.e. it sits inside a comment block, with an abandoned two-line proof. It is **not a
lemma of the Rocq development**, so no Lean counterpart is provided: shipping it as a
`sorry`ed public theorem would let downstream files cite a result nobody has proved.

It is also not provable as stated. `lfguards_exists` needs a *single* mask `m`, whereas
each `F x` guard carries its own `m x ⊆ E`, and there is no union over an arbitrary index
type `X`. Anyone who needs this must restate it with a shared mask.
-/

/-- `guarding.guard.guards_cancel_or_by_chaining_additive`. -/
theorem guards_cancel_or_by_chaining_additive (E : CoPset) (P Q S : IProp GF) (n m : Nat) :
    ⊢ iprop((P &&{E; n}&&> iprop(Q ∨ S)) -∗ (Q &&{E; m}&&> (iprop(False) : IProp GF)) -∗
      (P &&{E; n + m}&&> S)) := by
  unfold guards
  iintro #x #y
  icases x with ⟨%mx, %condx, x⟩
  icases y with ⟨%my, %condy, y⟩
  imodintro
  iexists (mx ∪ my)
  isplitl []
  · ipureintro
    intro z hz
    exact (mem_union.mp hz).elim (condx z) (condy z)
  · iapply lfguards_or_guards_false (mx ∪ my) P Q S n m
    iapply lfguards_weaken_mask_2 P iprop(Q ∨ S) Q (iprop(False) : IProp GF) mx my n m
    isplitl []
    · iexact x
    · iexact y

/-- `guarding.guard.guards_cancel_or_by_chaining`. -/
theorem guards_cancel_or_by_chaining (E : CoPset) (P Q S : IProp GF) :
    ⊢ iprop((P &&{E}&&> iprop(Q ∨ S)) -∗ (Q &&{E}&&> (iprop(False) : IProp GF)) -∗
      (P &&{E}&&> S)) :=
  guards_cancel_or_by_chaining_additive E P Q S 0 0

/-! ### More lemmas about persistent props (`guard.v:1596-1623`) -/

/-- `guarding.guard.guards_pers_lhs_to_rhs`. -/
theorem guards_pers_lhs_to_rhs (E : CoPset) (n : Nat) (P Q R : IProp GF) [Persistent R]
    (PR : P ⊢ R) : (P &&{E; n}&&> Q) ⊢ P &&{E; n}&&> iprop(Q ∗ R) := by
  have hu : ∀ A : IProp GF, iprop(∃ _ : Unit, A) ⊣⊢ A := fun A =>
    ⟨exists_elim fun _ => .rfl, exists_intro (Ψ := fun _ : Unit => A) ()⟩
  refine (guards_congr_right (hu Q).symm).trans ?_
  refine Entails.trans ?_ (guards_congr_right (hu iprop(Q ∗ R)))
  exact guards_strengthen_exists_with_lhs (X := Unit) P (fun _ => R) (fun _ => Q) E n
    (fun _ => and_elim_l.trans PR)

/-- `guarding.guard.guards_pers_lhs_and_rhs`. -/
theorem guards_pers_lhs_and_rhs (E : CoPset) (n : Nat) (P Q R : IProp GF) [Persistent R] :
    (P &&{E; n}&&> Q) ⊢ iprop(P ∗ R) &&{E; n}&&> iprop(Q ∗ R) :=
  (guards_weaken_lhs_sep_l E P Q R n).trans
    (guards_pers_lhs_to_rhs E n iprop(P ∗ R) Q R sep_elim_right)

/-! ### Guarding and invariants (`guard.v:1625-1680`) -/

/-- `guarding.guard.guards_from_ownI`. -/
theorem guards_from_ownI (P : IProp GF) (i : Pos) (E : CoPset) (i_in_e : i ∈ E) :
    ownI i P ⊢ iprop(True) &&{E}&&> iprop(▷ P) := by
  unfold guards
  iintro #o
  imodintro
  iexists ({i} : PosSet)
  isplitl []
  · ipureintro
    intro z hz
    have hzi : z = i := mem_singleton.mp hz
    subst hzi
    exact i_in_e
  · iapply fguards_from_inv P i
    iexact o

/-- `guarding.guard.inv_from_guards`. -/
theorem inv_from_guards (P : IProp GF) (N : Namespace) :
    (iprop(True) &&{(↑N : CoPset)}&&> iprop(▷ P)) ⊢ Iris.inv N P := by
  unfold Iris.inv
  iintro #G
  imodintro
  iintro %E %NinE
  ihave tt : (iprop(True) : IProp GF) $$ []
  · itrivial
  imod guards_open iprop(True) iprop(▷ P) E (↑N) NinE $$ G tt with ⟨p, back⟩
  imodintro
  isplitl [p]
  · iexact p
  · iintro p
    imod back $$ p
    iapply fupd_intro
    itrivial

/-- `guarding.guard.guards_alloc`. -/
theorem guards_alloc (E : CoPset) (N : Namespace) (P : IProp GF) :
    ⊢ iprop(▷ P ={E}=∗ (iprop(True) &&{(↑N : CoPset)}&&> iprop(▷ P))) := by
  iintro HP
  imod Iris.own_inv_alloc N E P $$ HP with H
  unfold Iris.own_inv
  icases H with ⟨%i, %hi, OI⟩
  imodintro
  iapply guards_from_ownI P i (↑N) hi
  iexact OI

/-- `guarding.guard.guards_alloc_with_inv`. -/
theorem guards_alloc_with_inv (N : Namespace) (E : CoPset) (P : IProp GF) :
    ⊢ iprop(▷ P ={E}=∗ (Iris.inv N P ∗ (iprop(True) &&{(↑N : CoPset)}&&> iprop(▷ P)))) := by
  iintro HP
  imod guards_alloc E N P $$ HP with #G
  imodintro
  isplitl []
  · iapply inv_from_guards P N
    iexact G
  · iexact G

/-- `guarding.guard.guards_true_sep_mask_disjoint`. -/
theorem guards_true_sep_mask_disjoint (E1 E2 : CoPset) (n : Nat) (Q R : IProp GF)
    (Hdisj : E1 ## E2) :
    ⊢ iprop((iprop(True) &&{E1; n}&&> Q) -∗ (iprop(True) &&{E2; n}&&> R) -∗
      (iprop(True) &&{E1 ∪ E2; n}&&> iprop(Q ∗ R))) := by
  unfold guards
  iintro #x #y
  icases x with ⟨%m1, %Hsub1, G1⟩
  icases y with ⟨%m2, %Hsub2, G2⟩
  have hd : (m1 : PosSet) ## m2 := fun z h => Hdisj z ⟨Hsub1 z h.1, Hsub2 z h.2⟩
  imodintro
  iexists (m1 ∪ m2)
  isplitl []
  · ipureintro
    intro z hz
    exact mem_union.mpr ((mem_union.mp hz).imp (Hsub1 z) (Hsub2 z))
  · iapply fguards_sep_disjoint Q R m1 m2 n hd
    isplitl []
    · iexact G1
    · iexact G2

end GuardLaws

end VerusBelt.Guarding
