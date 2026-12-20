/-
Port of `src/guarding/factoring_props.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Internal.FactoringUPred

@[expose] public section

/-!
# `guarding.factoring_props` — propositions that can always be factored out

In general, it does *not* hold that

```coq
    (P ⊢ Q) → (P &&{_}&&> Q)
```

(see Appendix 1.4 of <https://arxiv.org/pdf/2309.04851> for a counter-example).

However, this *does* hold if we can "factor" `P` as `Q ∗ R`, because

```coq
    (Q ∗ R) &&{_}&&> Q.
```

For this reason it is useful to identify those propositions `Q` that are *always*
factor-out-able in this sense. This is true for propositions like `own γ x`; that is, we have

> if `P ⊢ own γ x` then there exists `Q` such that `P ⊣⊢ own γ x ∗ Q`

(specifically, one can take `Q := own γ x -∗ P`). This lets us prove

```coq
    (P ⊢ own γ x) → P &&{_}&&> own γ x
```

Now, it is not clear that this particular rule is very useful, but the factorizability
property *is* crucial for stating and proving Leaf's (∧)-related rules.

Unfortunately there is no clean description of the class of propositions `Q` meeting this
factorizability property, let alone one that also handles all the fiddly details with `◇`
and `▷` that are needed. What *is* known is that all propositions of the form `uPred_ownM x`
work for everything needed (thus any proposition of the form `own γ x`, and `∗`-conjunctions
thereof). So that is what is classified here.

This is definitely not the complete set — it should probably be extended to include
persistent propositions at the very least.

In principle it would be nice to have a clean definition like

```coq
    Definition can_always_factor_out Q := ∀ P , (P -∗ Q) ∗ P ⊢ Q ∗ (Q -∗ P).
```

However, nobody has figured out how to make use of such a definition. For example, basic
questions such as whether

```coq
    can_always_factor_out P →
    can_always_factor_out Q →
    can_always_factor_out (P ∗ Q)
```

holds remain unanswered.

## Port notes

* Rocq's `point_prop P := ∃ x Q, P ≡ (uPred_ownM x ∗ □Q)%I` uses the *meta-level* OFE
  equivalence `≡` on `iProp Σ`. iris-lean's OFEs are **Leibniz by construction**
  (`OFE.eq_dist' : x = y ↔ ∀ n, x ≡{n}≡ y`), so `≡` at `UPred M` *is* `=`; `pointProp` is
  therefore stated with plain equality. `BIBase.BiEntails.to_eq` / `.of_eq` convert between
  `⊣⊢` and `=` whenever a proof produces the former.
* Consequently `point_prop_proper` has no content as an `Eq`-congruence. It is kept here in
  its genuinely useful form, taking a `⊣⊢` (which Rocq's `≡` on `iProp Σ` is equivalent to).
* The five `..._separates_out...` lemmas inherit `VerusBelt.Guarding.Internal`'s instance
  hypothesis `[OrdIncN (IResUR GF)]` (`≼ₒ{n} → ≼{n}`, needed to subtract a resource and get
  an explicit remainder). `IncOrd (IResUR GF)` — and hence `BIAffine (IProp GF)`, which the
  `sep_elim_left` steps below use — is already an instance
  (`Iris.instIncOrdIResUR`), but `OrdIncN` is per-functor-list and must be carried by
  callers. The `pointProp_*` lemmas need no extra hypotheses.
* `own γ x` is `Iris.iOwn γ x`, which iris-lean defines *directly* as
  `UPred.ownM (iSingleton F γ x)` — `own.own_eq` / `own.own_def` are `#rocq_ignore`d, so
  Rocq's `rewrite own.own_eq; unfold own.own_def` becomes `unfold Iris.iOwn`.
-/

namespace VerusBelt.Guarding

open Iris Iris.BI Iris.BI.BigSepS OFE ORA

section Factoring

variable {GF : BundledGFunctors}

local stepindex Nat
local bi (IProp GF)

/-! ### Point props -/

/-- `guarding.factoring_props.point_prop`.

A "point prop" is anything of the form `uPred_ownM x ∗ □ Q`.

```coq
Definition point_prop (P: iProp Σ) := ∃ x (Q: iProp Σ), P ≡ (uPred_ownM x ∗ □Q)%I.
```

Note that Rocq's `≡` is the OFE equivalence of `iProp Σ`; iris-lean's `UPred` OFE is
Leibniz, so this is spelled with `=` here. -/
def pointProp (P : IProp GF) : Prop :=
  ∃ (x : IResUR GF) (Q : IProp GF), P = iprop(UPred.ownM x ∗ □ Q)

/-- `guarding.factoring_props.point_prop_proper`.

Rocq states this as `Proper ((≡) ==> (↔)) point_prop`. Since iris-lean's `UPred` OFE is
Leibniz, the `≡`-congruence is `Eq`-congruence and hence vacuous; the useful content is
that `pointProp` respects *bi-entailment*, which is what is recorded here. -/
theorem pointProp_proper {P Q : IProp GF} (h : P ⊣⊢ Q) : pointProp P ↔ pointProp Q := by
  rw [h.to_eq]

/-- `guarding.factoring_props.point_prop_True`. -/
theorem pointProp_True : pointProp (GF := GF) iprop(True) :=
  ⟨unit, iprop(emp),
    (((sep_congr UPred.ownM_unit_emp intuitionistically_emp).trans emp_sep).trans
      true_emp.symm).symm.to_eq⟩

/-- `guarding.factoring_props.point_prop_of_pers`.

Every persistent proposition is a point prop (witnessed by `x := ε`). -/
theorem pointProp_of_pers (P : IProp GF) [Persistent P] : pointProp P :=
  ⟨unit, P,
    ((sep_congr_left UPred.ownM_unit_emp).trans
      (emp_sep.trans intuitionistic_intuitionistically_alias)).symm.to_eq⟩

/-- `guarding.factoring_props.point_prop_sep` (PointProp-Sep). -/
theorem pointProp_sep {P Q : IProp GF} (a : pointProp P) (b : pointProp Q) :
    pointProp iprop(P ∗ Q) := by
  obtain ⟨x, Q1, rfl⟩ := a
  obtain ⟨y, Q2, rfl⟩ := b
  refine ⟨x • y, iprop(Q1 ∗ Q2), BiEntails.to_eq ?_⟩
  calc iprop((UPred.ownM x ∗ □ Q1) ∗ (UPred.ownM y ∗ □ Q2))
      ⊣⊢ iprop((UPred.ownM x ∗ UPred.ownM y) ∗ (□ Q1 ∗ □ Q2)) := sep_sep_sep_comm
    _ ⊣⊢ iprop(UPred.ownM (x • y) ∗ □ (Q1 ∗ Q2)) :=
        sep_congr (UPred.ownM_op x y).symm intuitionistically_sep.symm

/-- `guarding.factoring_props.point_prop_big_sepS`.

A `[∗set]`-conjunction of point props is a point prop. Rocq inducts over a `gset X` with
`set_ind_L`; here the induction is `Iris.Std.FiniteSet.set_ind`, which is stated for any
`LawfulFiniteSet`, so the statement is generic in the set type (instantiating `S := PosSet`
recovers the Rocq statement for `gset positive`). -/
theorem pointProp_bigSepS {S A : Type _} [Iris.Std.LawfulFiniteSet S A] (X : S)
    (Φ : A → IProp GF) (x_point : ∀ a, a ∈ X → pointProp (Φ a)) :
    pointProp iprop([∗set] a ∈ X, Φ a) := by
  revert x_point
  induction X using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    intro _
    rw [bigSepS_empty.to_eq, ← true_emp.to_eq]
    exact pointProp_True
  | hadd a Y ha ih =>
    intro h
    rw [(bigSepS_insert ha).to_eq]
    exact pointProp_sep (h a (Iris.Std.LawfulSet.mem_insert.mpr (Or.inl rfl)))
      (ih fun b hb => h b (Iris.Std.LawfulSet.mem_insert.mpr (Or.inr hb)))

/-! ### Separating out a point prop

The three lemmas `own_separates_out_point`, `own_separates_out_except0_point` and
`own_separates_out_except0_point_later` are what `guarding.guard`'s (∧)-rules consume.
Their proofs all share two moves, isolated below:

* the `□ R` component of the point prop is persistent, so it can be *duplicated* out of the
  hypothesis before the `ownM`-only version of the lemma is applied
  (`BI.persistent_entails_right`);
* afterwards the duplicated `□ R` is put back, which is the `recombine` step.
-/

/-- The "put `□ R` back" step of `own_separates_out_point`. -/
private theorem pointProp_recombine {x : IResUR GF} {R P : IProp GF} :
    iprop(□ R ∗ (UPred.ownM x ∗ (UPred.ownM x -∗ P)))
      ⊢ iprop((UPred.ownM x ∗ □ R) ∗ ((UPred.ownM x ∗ □ R) -∗ P)) :=
  sep_assoc.symm.mp.trans <|
    (sep_congr_left sep_comm).mp.trans <|
      sep_mono_right (wand_mono sep_elim_left .rfl)

/-- The "put `□ R` back" step of the `◇` variants. -/
private theorem pointProp_recombine_except0 {x : IResUR GF} {R P : IProp GF} :
    iprop(◇ □ R ∗ (◇ UPred.ownM x ∗ (UPred.ownM x -∗ P)))
      ⊢ iprop((◇ (UPred.ownM x ∗ □ R)) ∗ ((UPred.ownM x ∗ □ R) -∗ P)) :=
  sep_assoc.symm.mp.trans <|
    (sep_congr_left sep_comm).mp.trans <|
      (sep_congr_left except0_sep.symm).mp.trans <|
        sep_mono_right (wand_mono sep_elim_left .rfl)

section Point

variable [OrdIncN (IResUR GF)]

/-- `guarding.factoring_props.own_separates_out_point`.

```coq
Lemma own_separates_out_point (P : iProp Σ) (Q: iProp Σ) (point: point_prop Q)
  : (P -∗ Q) ∗ P ⊢ (Q ∗ (Q -∗ P)).
```
-/
theorem own_separates_out_point (P Q : IProp GF) (point : pointProp Q) :
    iprop((P -∗ Q) ∗ P) ⊢ iprop(Q ∗ (Q -∗ P)) := by
  obtain ⟨x, R, rfl⟩ := point
  -- duplicate the persistent `□ R` out of the hypothesis …
  refine (persistent_entails_right (wand_elim_left.trans sep_elim_right)).trans ?_
  -- … weaken the wand to produce only the `ownM x` …
  refine (sep_mono_right (sep_mono_left (wand_mono_right sep_elim_left))).trans ?_
  -- … split off the `ownM x` …
  refine (sep_mono_right (Internal.uPred_ownM_separates_out x P)).trans ?_
  -- … and put the `□ R` back.
  exact pointProp_recombine

/-- `guarding.factoring_props.own_separates_out_except0_point`.

```coq
Lemma own_separates_out_except0_point (P : iProp Σ) (Q: iProp Σ) (point: point_prop Q)
  : (P -∗ ◇ Q) ∗ P ⊢ ((◇ Q) ∗ (Q -∗ P)).
```
-/
theorem own_separates_out_except0_point (P Q : IProp GF) (point : pointProp Q) :
    iprop((P -∗ ◇ Q) ∗ P) ⊢ iprop((◇ Q) ∗ (Q -∗ P)) := by
  obtain ⟨x, R, rfl⟩ := point
  refine (persistent_entails_right (wand_elim_left.trans (except0_mono sep_elim_right))).trans ?_
  refine (sep_mono_right
    (sep_mono_left (wand_mono_right (except0_mono sep_elim_left)))).trans ?_
  refine (sep_mono_right (Internal.uPred_ownM_separates_out_except0 x P)).trans ?_
  exact pointProp_recombine_except0

/-- `guarding.factoring_props.own_separates_out_except0_point_later`.

```coq
Lemma own_separates_out_except0_point_later (P : iProp Σ) (Q: iProp Σ) (n: nat)
    (point: point_prop Q)
  : (P -∗ ▷^n ◇ Q) ∗ P ⊢ ▷^n ((◇ Q) ∗ (Q -∗ P)).
```
-/
theorem own_separates_out_except0_point_later (P Q : IProp GF) (n : Nat)
    (point : pointProp Q) :
    iprop((P -∗ ▷^[n] ◇ Q) ∗ P) ⊢ iprop(▷^[n] ((◇ Q) ∗ (Q -∗ P))) := by
  obtain ⟨x, R, rfl⟩ := point
  refine (persistent_entails_right
    (wand_elim_left.trans (laterN_mono n (except0_mono sep_elim_right)))).trans ?_
  refine (sep_mono_right (sep_mono_left
    (wand_mono_right (laterN_mono n (except0_mono sep_elim_left))))).trans ?_
  refine (sep_mono_right (Internal.uPred_ownM_separates_out_except0_later x P n)).trans ?_
  refine ((laterN_sep n).mpr).trans ?_
  exact laterN_mono n pointProp_recombine_except0

end Point

/-! ### `own` -/

section Own

variable {F : COFE.OFunctorPre} [RFunctorContractive F] [ElemG GF F]

/-- `guarding.factoring_props.point_prop_own` (PointProp-Own). -/
theorem pointProp_own (γ : GName) (a : F.ap (IProp GF)) : pointProp (iOwn (GF := GF) γ a) := by
  refine ⟨iSingleton F γ a, iprop(emp), ?_⟩
  unfold iOwn
  exact ((sep_congr_right intuitionistically_emp).trans sep_emp).symm.to_eq

/-- `guarding.factoring_props.own_separates_out` (Split-Own for `own`).

```coq
Lemma own_separates_out γ (x: A) (P : iProp Σ)
  : (P -∗ own γ x) ∗ P ⊢ (own γ x ∗ (own γ x -∗ P)).
```
-/
theorem own_separates_out [OrdIncN (IResUR GF)] (γ : GName) (a : F.ap (IProp GF))
    (P : IProp GF) :
    iprop((P -∗ iOwn γ a) ∗ P) ⊢ iprop(iOwn γ a ∗ (iOwn γ a -∗ P)) := by
  unfold iOwn
  exact Internal.uPred_ownM_separates_out _ P

/-- `guarding.factoring_props.own_separates_out_except0`.

```coq
Lemma own_separates_out_except0 γ (x: A) (P : iProp Σ)
  : (P -∗ ◇ own γ x) ∗ P ⊢ (◇ own γ x ∗ (own γ x -∗ P)).
```
-/
theorem own_separates_out_except0 [OrdIncN (IResUR GF)] (γ : GName) (a : F.ap (IProp GF))
    (P : IProp GF) :
    iprop((P -∗ ◇ iOwn γ a) ∗ P) ⊢ iprop((◇ iOwn γ a) ∗ (iOwn γ a -∗ P)) := by
  unfold iOwn
  exact Internal.uPred_ownM_separates_out_except0 _ P

end Own

end Factoring

end VerusBelt.Guarding
