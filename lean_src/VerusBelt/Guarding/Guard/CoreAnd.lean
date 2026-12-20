/-
Port of `src/guarding/guard.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard
public import VerusBelt.Guarding.FactoringProps

@[expose] public section

/-!
# `guarding.guard` — the (∧)-rules of `lfguards`

This file ports the conjunction / strengthening laws of `lfguards`:

* `lfguards_and` (`guard.v:164`)
* `lfguards_and_or_false` (`guard.v:207`)
* `lfguards_and3_or_false` (`guard.v:262`)
* `lfguards_exists_strengthen` (`guard.v:320`)

These are the rules that make the guarding modality interesting: `P ∧ Q` and
`P ∗ Q` differ, and `lfguards` is *not* closed under plain entailment, but it
*is* closed under `∧`-strengthening along a `pointProp`. The first three
consume `VerusBelt.Guarding.own_separates_out_except0_point_later`.

## Port notes

* `point_prop S` is `pointProp S` (`VerusBelt/Guarding/FactoringProps.lean`).
* `own_separates_out_except0_point_later` carries the instance hypothesis
  `[OrdIncN (IResUR GF)]` (see the port notes in `FactoringProps.lean`), so the
  three `pointProp`-based rules inherit it. `lfguards_exists_strengthen` is pure
  BI and needs nothing extra.
* Rocq's `(pers: Persistent F)` / `(pers: ∀ x, Persistent (S x))` hypotheses are
  rendered as *instance* binders, so callers get them by synthesis.
* Rocq `bi.except_0_and` → `Iris.BI.except0_and`, `bi.except_0_sep` →
  `except0_sep`, `bi.sep_exist_r` → `sep_exists_right`, `bi.and_exist_l` →
  `and_exists_left`, `bi.and_or_r` → `and_or_right`,
  `bi.except_0_laterN` → `except0_laterN`, `bi.laterN_add` → `laterN_add`.
-/

namespace VerusBelt.Guarding

open Iris Iris.BI Iris.BI.BigSepS OFE

section GuardAnd

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]

local stepindex Nat
local bi (IProp GF)

/-! ### Shared plumbing

Every one of the four rules below ends with the same two bookkeeping steps that
Rocq performs with `iIntros "[[pq kf] [pr _]]"` / `iFrame "kf"`: regroup the
`lguardsWith` components of the hypotheses, and keep a single copy of the
(persistent) `knowBulkInv`. They are isolated here. -/

/-- `(G ∗ K) ∗ (G' ∗ K) ⊢ (G ∗ G') ∗ K`, i.e. Rocq's `iFrame "kf"` after
destructing two `lfguards` with the same mask. -/
private theorem regroup2 {G G' K : IProp GF} :
    iprop((G ∗ K) ∗ (G' ∗ K)) ⊢ iprop((G ∗ G') ∗ K) :=
  sep_sep_sep_comm.mp.trans (sep_mono_right sep_elim_left)

/-- `(G ∗ K) ∗ (G' ∗ K') ∗ (G'' ∗ K'') ⊢ (G ∗ G' ∗ G'') ∗ K`. -/
private theorem regroup3 {G G' G'' K K' K'' : IProp GF} :
    iprop((G ∗ K) ∗ (G' ∗ K') ∗ (G'' ∗ K'')) ⊢ iprop((G ∗ G' ∗ G'') ∗ K) :=
  (sep_mono_right (sep_mono sep_elim_left sep_elim_left)).trans sep_right_comm.mp

/-- `(G ∗ K) ∗ (G' ∗ K') ∗ (G'' ∗ K'') ∗ (G''' ∗ K''') ⊢ (G ∗ G' ∗ G'' ∗ G''') ∗ K`. -/
private theorem regroup4 {G G' G'' G''' K K' K'' K''' : IProp GF} :
    iprop((G ∗ K) ∗ (G' ∗ K') ∗ (G'' ∗ K'') ∗ (G''' ∗ K''')) ⊢
      iprop((G ∗ G' ∗ G'' ∗ G''') ∗ K) :=
  (sep_mono_right (sep_mono sep_elim_left
      (sep_mono sep_elim_left sep_elim_left))).trans sep_right_comm.mp

section Point

variable [OrdIncN (IResUR GF)]

/-- The common closing move of the three `pointProp` rules.

Rocq's
```coq
iDestruct (own_separates_out_except0_point_later _ S with "[X k]") as "[J T]".
... iIntros "o". iDestruct ("T" with "o") as "[p m]". iApply "m". iFrame "p".
```
Given that the bundled guards `G`, together with the opened resource
`L = P ∗ (P -∗ Z ∗ T)`, yield `▷^[k] ◇ S`, they also yield the full
`▷^[k] ◇ (S ∗ (S -∗ Z ∗ T))` — this is exactly where the factorizability of `S`
is consumed. -/
private theorem lguardsWith_close (G P S Z T : IProp GF) (k : Nat) (point : pointProp S)
    (h : iprop(G ∗ (P ∗ (P -∗ Z ∗ T))) ⊢ iprop(▷^[k] ◇ S)) :
    iprop(G ∗ (P ∗ (P -∗ Z ∗ T))) ⊢ iprop(▷^[k] ◇ (S ∗ (S -∗ Z ∗ T))) :=
  (sep_mono_left (BI.wand_intro h)).trans <|
    (own_separates_out_except0_point_later _ S k point).trans <|
      laterN_mono k
        ((sep_mono_right (wand_mono_right wand_elim_right)).trans except0_frame_right)

/-- The `lguardsWith` core of `lfguards_and`, with the ambient resource `Z`
abstract. -/
private theorem lguardsWith_and (P Q R S Z : IProp GF) (n : Nat)
    (point : pointProp S) (qrx : iprop(Q ∧ R) ⊢ S) :
    iprop(lguardsWith P Q Z n ∗ lguardsWith P R Z n) ⊢ lguardsWith P S Z n := by
  unfold lguardsWith
  refine forall_intro fun T => ?_
  refine (sep_mono (forall_elim T) (forall_elim T)).trans ?_
  -- Rocq's `iAssert (P ∗ (P -∗ Z ∗ T) -∗ ▷^n ◇ S)`.
  refine BI.wand_intro (lguardsWith_close _ P S Z T n point ?_)
  refine (BI.and_intro
    ((sep_mono_left sep_elim_left).trans
      (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left))))
    ((sep_mono_left sep_elim_right).trans
      (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left))))).trans ?_
  exact (laterN_and n).mpr.trans
    (laterN_mono n (except0_and.mpr.trans (except0_mono qrx)))

omit [OrdIncN (IResUR GF)] in
/-- The shared `F`-refutation step of `lfguards_and_or_false` and
`lfguards_and3_or_false`.

Rocq's
```coq
rewrite bi.laterN_add. iNext.
iAssert (◇ ▷^m ◇ S)%I with "[J pf]" as "G". { ... }
iDestruct (bi.except_0_laterN with "G") as "G". iNext. iMod "G" as ">G". by iModIntro.
```
`G` is the bundle of `P`-guards, whose conjunction gives `S ∨ F`; the second
conjunct of the hypothesis is `F &&{·; m}&&$> False` instantiated at `T`. In the
`F` branch the opened resource `L` is handed back through `F`'s guard, which
produces `False`. -/
private theorem lguardsWith_or_false_tail (G P S F Z T : IProp GF) (n m : Nat)
    [Persistent F]
    (hSF : iprop(G ∗ (P ∗ (P -∗ Z ∗ T))) ⊢ iprop(▷^[n] ◇ (S ∨ F))) :
    iprop((G ∗ (F ∗ (F -∗ Z ∗ T) -∗ ▷^[m] ◇ (False ∗ (False -∗ Z ∗ T)))) ∗
        (P ∗ (P -∗ Z ∗ T))) ⊢ iprop(▷^[n + m] ◇ S) := by
  -- `(G ∗ pf) ∗ L ⊢ (G ∗ L) ∗ pf`, then Rocq's `iAssert (▷^n ◇ ((S ∨ F) ∧ L))`.
  refine sep_right_comm.mp.trans ?_
  refine (sep_mono_left ((BI.and_intro hSF
      (sep_elim_right.trans (except0_intro.trans (laterN_intro n)))).trans
    ((laterN_and n).mpr.trans (laterN_mono n except0_and.mpr)))).trans ?_
  -- push the frame `pf` under `▷^[n]` and work inside
  refine ((sep_mono_right (laterN_intro n)).trans (laterN_sep n).mpr).trans ?_
  refine (laterN_mono n ?_).trans (laterN_add n m).mpr
  -- `◇ ((S ∨ F) ∧ L) ∗ pf ⊢ ▷^[m] ◇ S`
  refine except0_frame_right.trans ?_
  refine (except0_mono ?_).trans ((except0_laterN m).trans (laterN_mono m except0_idem.mp))
  refine (sep_mono_left and_or_right.mp).trans (sep_or_right.mp.trans (BI.or_elim ?_ ?_))
  · -- the `S` branch
    exact sep_elim_left.trans (and_elim_l.trans (except0_intro.trans (laterN_intro m)))
  · -- the `F` branch: give `L` back through `F`'s guard and derive `False`
    refine (sep_mono_left (persistent_and_sep_mp.trans
      ((sep_mono_right wand_elim_right).trans
        (sep_mono_right (BI.wand_intro (Q := F) sep_elim_left))))).trans ?_
    exact wand_elim_right.trans
      (laterN_mono m (except0_mono (false_sep.mp.trans false_elim)))

/-- The `lguardsWith` core of `lfguards_and_or_false`. -/
private theorem lguardsWith_and_or_false (P Q R S F Z : IProp GF) (n m : Nat)
    (point : pointProp S) [Persistent F] (qrx : iprop(Q ∧ R) ⊢ iprop(S ∨ F)) :
    iprop(lguardsWith P Q Z n ∗ lguardsWith P R Z n ∗
        lguardsWith F iprop(False) Z m) ⊢ lguardsWith P S Z (n + m) := by
  unfold lguardsWith
  refine forall_intro fun T => ?_
  refine (sep_mono (forall_elim T) (sep_mono (forall_elim T) (forall_elim T))).trans ?_
  refine BI.wand_intro (lguardsWith_close _ P S Z T (n + m) point ?_)
  refine (sep_mono_left sep_assoc.mpr).trans ?_
  refine lguardsWith_or_false_tail _ P S F Z T n m ?_
  refine (BI.and_intro
    ((sep_mono_left sep_elim_left).trans
      (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left))))
    ((sep_mono_left sep_elim_right).trans
      (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left))))).trans ?_
  exact (laterN_and n).mpr.trans
    (laterN_mono n (except0_and.mpr.trans (except0_mono qrx)))

/-- The `lguardsWith` core of `lfguards_and3_or_false`. -/
private theorem lguardsWith_and3_or_false (P Q R B S F Z : IProp GF) (n m : Nat)
    (point : pointProp S) [Persistent F] (qrx : iprop(Q ∧ R ∧ B) ⊢ iprop(S ∨ F)) :
    iprop(lguardsWith P Q Z n ∗ lguardsWith P R Z n ∗ lguardsWith P B Z n ∗
        lguardsWith F iprop(False) Z m) ⊢ lguardsWith P S Z (n + m) := by
  unfold lguardsWith
  refine forall_intro fun T => ?_
  refine (sep_mono (forall_elim T)
    (sep_mono (forall_elim T) (sep_mono (forall_elim T) (forall_elim T)))).trans ?_
  refine BI.wand_intro (lguardsWith_close _ P S Z T (n + m) point ?_)
  refine (sep_mono_left ((sep_mono_right sep_assoc.mpr).trans sep_assoc.mpr)).trans ?_
  refine lguardsWith_or_false_tail _ P S F Z T n m ?_
  refine (BI.and_intro
    ((sep_mono_left sep_elim_left).trans
      (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left))))
    (BI.and_intro
      ((sep_mono_left (sep_elim_right.trans sep_elim_left)).trans
        (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left))))
      ((sep_mono_left (sep_elim_right.trans sep_elim_right)).trans
        (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left)))))).trans ?_
  refine (and_mono_right (laterN_and n).mpr).trans ((laterN_and n).mpr.trans ?_)
  exact laterN_mono n
    (((and_mono_right except0_and.mpr).trans except0_and.mpr).trans (except0_mono qrx))

/-- `guarding.guard.lfguards_and` (Leaf's (∧)-rule).

```coq
Local Lemma lfguards_and (P Q R S : iProp Σ) F (n: nat)
    (point: point_prop S)
    (qrx: (Q ∧ R ⊢ S))
    : ((P &&{F ; n}&&$> Q) ∗ (P &&{F ; n}&&$> R) ⊢ (P &&{F ; n}&&$> S)).
```
-/
theorem lfguards_and (P Q R S : IProp GF) (F : PosSet) (n : Nat)
    (point : pointProp S) (qrx : iprop(Q ∧ R) ⊢ S) :
    iprop((P &&{F; n}&&$> Q) ∗ (P &&{F; n}&&$> R)) ⊢ iprop(P &&{F; n}&&$> S) := by
  unfold lfguards
  exact regroup2.trans (sep_mono_left (lguardsWith_and P Q R S _ n point qrx))

/-- `guarding.guard.lfguards_and_or_false`.

A variant of `lfguards_and` where the conjunction only implies `S ∨ F`, for a
persistent `F` that itself guards `False`. The `F` case is refuted inside the
guard.

```coq
Local Lemma lfguards_and_or_false (P Q R S F : iProp Σ) E (n m: nat)
    (point: point_prop S)
    (pers: Persistent F)
    (qrx: (Q ∧ R ⊢ S ∨ F))
    : ((P &&{E ; n}&&$> Q) ∗ (P &&{E ; n}&&$> R) ∗ (F &&{E ; m}&&$> False)
       ⊢ (P &&{E ; n + m}&&$> S)).
```
-/
theorem lfguards_and_or_false (P Q R S F : IProp GF) (E : PosSet) (n m : Nat)
    (point : pointProp S) [Persistent F] (qrx : iprop(Q ∧ R) ⊢ iprop(S ∨ F)) :
    iprop((P &&{E; n}&&$> Q) ∗ (P &&{E; n}&&$> R) ∗
        (F &&{E; m}&&$> (iprop(False) : IProp GF))) ⊢
      iprop(P &&{E; n + m}&&$> S) := by
  unfold lfguards
  exact regroup3.trans
    (sep_mono_left (lguardsWith_and_or_false P Q R S F _ n m point qrx))

/-- `guarding.guard.lfguards_and3_or_false`.

The three-way version of `lfguards_and_or_false`.

```coq
Local Lemma lfguards_and3_or_false (P Q R B S F : iProp Σ) E (n m: nat)
    (point: point_prop S)
    (pers: Persistent F)
    (qrx: (Q ∧ R ∧ B ⊢ S ∨ F))
    : ((P &&{E ; n}&&$> Q) ∗ (P &&{E ; n}&&$> R) ∗ (P &&{E ; n}&&$> B) ∗
       (F &&{E ; m}&&$> False)
       ⊢ (P &&{E ; n + m}&&$> S)).
```
-/
theorem lfguards_and3_or_false (P Q R B S F : IProp GF) (E : PosSet) (n m : Nat)
    (point : pointProp S) [Persistent F] (qrx : iprop(Q ∧ R ∧ B) ⊢ iprop(S ∨ F)) :
    iprop((P &&{E; n}&&$> Q) ∗ (P &&{E; n}&&$> R) ∗ (P &&{E; n}&&$> B) ∗
        (F &&{E; m}&&$> (iprop(False) : IProp GF))) ⊢
      iprop(P &&{E; n + m}&&$> S) := by
  unfold lfguards
  exact regroup4.trans
    (sep_mono_left (lguardsWith_and3_or_false P Q R B S F _ n m point qrx))

end Point

/-- The `lguardsWith` core of `lfguards_exists_strengthen`, with the ambient
resource `Z` abstract. -/
private theorem lguardsWith_exists_strengthen {Y : Type _} (P Q : IProp GF)
    (S R : Y → IProp GF) (Z : IProp GF) (n : Nat)
    (pr_impl_s : ∀ x, iprop(Q ∧ R x) ⊢ S x) [∀ x, Persistent (S x)] :
    iprop(lguardsWith P Q Z n ∗ lguardsWith P (∃ x : Y, R x) Z n) ⊢
      lguardsWith P iprop(∃ x : Y, R x ∗ S x) Z n := by
  unfold lguardsWith
  refine forall_intro fun T => ?_
  refine (sep_mono (forall_elim T) (forall_elim T)).trans ?_
  refine BI.wand_intro ?_
  -- Rocq's `iAssert (▷^n (◇ Q ∧ ◇ ((∃ x, R x) ∗ ((∃ x, R x) -∗ Z ∗ T))))`.
  refine (BI.and_intro
    ((sep_mono_left sep_elim_left).trans
      (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_left))))
    ((sep_mono_left sep_elim_right).trans wand_elim_left)).trans ?_
  refine (laterN_and n).mpr.trans (laterN_mono n ?_)
  refine except0_and.mpr.trans (except0_mono ?_)
  -- `rewrite bi.sep_exist_r; rewrite bi.and_exist_l`
  refine (and_mono_right sep_exists_right.mp).trans ?_
  refine and_exists_left.mp.trans (exists_elim fun x => ?_)
  -- `S x` is persistent, so it can be read off and kept.
  refine (persistent_entails_right
    ((BI.and_intro and_elim_l (and_elim_r.trans sep_elim_left)).trans (pr_impl_s x))).trans ?_
  refine (sep_mono_right and_elim_r).trans ?_
  refine sep_assoc.mpr.trans ((sep_congr_left sep_comm).mp.trans ?_)
  exact sep_mono (exists_intro (Ψ := fun a => iprop(R a ∗ S a)) x)
    (wand_mono_left (exists_mono fun _ => sep_elim_left))

/-- `guarding.guard.lfguards_exists_strengthen`.

```coq
Local Lemma lfguards_exists_strengthen X (P Q : iProp Σ) (S R : X -> iProp Σ) F n
    (pr_impl_s: (∀ x, Q ∧ R x ⊢ S x))
    (pers: ∀ x, Persistent (S x))
    : ((P &&{F; n}&&$> Q) ∗ (P &&{F; n}&&$> (∃ (x: X), R x))
       ⊢ (P &&{F; n}&&$> (∃ (x: X), R x ∗ S x))).
```
-/
theorem lfguards_exists_strengthen {X : Type _} (P Q : IProp GF) (S R : X → IProp GF)
    (F : PosSet) (n : Nat) (pr_impl_s : ∀ x, iprop(Q ∧ R x) ⊢ S x)
    [pers : ∀ x, Persistent (S x)] :
    iprop((P &&{F; n}&&$> Q) ∗ (P &&{F; n}&&$> (∃ x : X, R x))) ⊢
      iprop(P &&{F; n}&&$> iprop(∃ x : X, R x ∗ S x)) := by
  unfold lfguards
  exact regroup2.trans
    (sep_mono_left (lguardsWith_exists_strengthen P Q S R _ n pr_impl_s))

end GuardAnd

end VerusBelt.Guarding
