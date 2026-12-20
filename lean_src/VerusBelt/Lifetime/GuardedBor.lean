/-
Port of `src/lambda_verus/lifetime/guarded_bor.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Lifetime.LifetimeFull
public import VerusBelt.Util.GmbState
public import VerusBelt.Guarding.Guard
public import VerusBelt.Guarding.Lib.Boxes
public import VerusBelt.Guarding.OwnAnd
public import VerusBelt.Guarding.Internal.AuthFragUtil

@[expose] public section

/-!
# `guarded_bor` — guarded mutable borrows (GMB)

An instance `γ` of the GMB library, over a family `c : S → T → IProp GF` of *contents*
(`s : S` is the *placement*, `t : T` the logical contents), provides

* the *move right* `gmbA γ s` (exclusive), and
* the *permission* `gmbB γ t` (exclusive),

together with a persistent instance invariant `gmbInv ce γ`.  The laws (see
`design_docs/guarded-mutable-borrows-plan.md`, §1) are:

* (L0) `gmb_create`, `gmb_destroy`;
* (L1) `gmb_move`: the owner of `gmbA γ s` takes the contents out, and puts back contents
  at the same `t` but any placement;
* (L2) `gmb_share`: guards of `gmbA γ s` and `gmbB γ t` give a guard of `c s t`;
* (L3) `gmb_lend`, `gmb_lend_guarded` (and `_later` variants for share guards with a
  step-index): a guard `llftAlive κ &&> gmbA γ s` and a borrow `&{κ} (∃ t, gmbB γ t)` give
  a borrow `&{κ} (∃ t, c s t)`;
* (L4) is automatic: when `κ` ends, the back-map of the lend puts the contents back.

Lazy lends: the back-map of a lend may instead store the final contents *lazily*, as a
payload with a *settle law* that forces the contents with the *bytes mask* `γ.gmb_bmask`
of the instance and a dead token for the lifetime of the lend (`gmb_lend_stop_lazy`); the
lender gets a *claim* `gmbClaim ce γ R`.  The lend is settled by the first of the mover
(`gmb_move` forces the payload) and the lender (`gmb_claim_take`); the settler fixes the
final value `t` of the contents, and the lender gets the permission at `t` with the
*residue* `R t` of the settle law.  Settling takes the *settle lock* (an exclusive token
in the invariant `gmbLN`, held for the whole settlement), so that the payload can be
forced with the other invariants of the instance closed; the bytes mask is disjoint from
`gmbN`.  A permission that may still be a claim is `gmbBUniq` (`gmb_b_uniq_settle` gives
the eager permission `gmbBShr`).

Model (plan §2.2): the state `(sa, tb)` is kept twice, as two halves of an authority per
ghost name, one in each invariant: the state invariant `gmbStateInv`, a guard
`True &&{↑NllftUsr2}&&> …` holding the contents when idle, and `gmbOtherInv`, an invariant
in `NllftUsr` holding, while lent out for `κ`, the token `specialOpen κ` and the guard
`specialOpen κ &&> gmbA γ s`.

We assume that `c` is timeless.

## Porting notes

* `gmb_tstate` is `GmbTState`; its constructors keep the Rocq names (`GmbIn`, `GmbOut`,
  `GmbPend`, `GmbGone`) and are `export`ed.  The `a`-side `gmb_sstate` lives in
  `VerusBelt/Util/GmbState.lean` as `GmbSState` (`GmbHere` / `GmbMoving` /
  `GmbDestroyed`).
* **`gmbΣ` and `subG_gmbΣ` are not ported**, as everywhere else in this development:
  they are superseded by Lean's direct `ElemG` typeclass synthesis (the same decision as
  for `llft_logicΣ` in `VerusBelt/Lifetime/LifetimeFull/Lifetimes.lean`).
* **`S`, `T` and `W` are `outParam`s of `GmbG`.**  Rocq's `gmb_a γ s` leaves `T` and `W`
  to be determined by instance resolution against the ambient `gmbG Σ S T W`; Lean can
  only reproduce that with `outParam`s (`PORTING.md`, "Rocq `Context`-guessed type
  parameters need `outParam`").  The practical consequence — one `GmbG` instance per
  bundle of functors — matches what Rocq's resolution can actually disambiguate.
* Rocq's `Context (ce : S → T → W → iProp Σ)` is a section variable here too, so every
  declaration whose body mentions the contents takes `ce` as its first explicit
  argument: `gmbInv ce γ`, `gmbClaim ce γ R`, `gmbBUniq ce γ R`, ….  Declarations that do
  not mention it (`gmbA`, `gmbB`, `gmbMoving`, `gmbLent`, `gmbLentLz`, `gmbPin`,
  `gmbSnap`, `gmbBdead`) do not, exactly as in Rocq.
* **Rocq's `Proof using ce_timeless` changes a lemma's arity.**  Every lemma whose Rocq
  proof ends `Proof using ce_timeless` carries `[∀ s t w, Timeless (ce s t w)]` here; the
  others deliberately do not.
* `excl_authR (leibnizO X)` is `ExclAuthOf X`; `●{#1/2} (Excl' x)` is
  `Iris.Auth.auth (DFrac.own (Qp.half 1)) (some (Excl.excl (DiscreteO.mk x)))` and
  `◯ (Excl' x)` is `Iris.ExclAuth.frag (DiscreteO.mk x)`.
* `gmultiset (lft * Qp)` is `LftQpMS := Iris.Std.ListPerm (Lft × Qp)` as data and
  `LftQpRa := Iris.LeibnizMultiSet LftQpMS` as the camera; stdpp's `elements` is
  `Iris.Std.FiniteMultiSet.toList`.
* Rocq's `Global Typeclasses Opaque …` has no counterpart and is dropped.
* Rocq's `Notation gmb_b_shr := gmb_b (only parsing)` is the `abbrev gmbBShr`.

## Status

All 58 public declarations are present with faithful statements, and the file
type-checks.  The file has 126 declarations in total (the public ones, the Rocq `Local`
ones they are built from, the re-derived `sep_of_wand₂` / `subset_diff_of` plumbing, the
namespace-disjointness helpers, and `multiset_choose_or_empty`, stdpp's
`gmultiset_choose_or_empty`, which iris-lean does not have).

**All of them are proved: the file has no `sorry` and no `PORT-TODO`.**  Verified with
`#print axioms` over the 120 proof-carrying declarations: every one shows only
`[propext, Classical.choice, Quot.sound]`, so the file is `sorryAx`-free.

### The one deviation: `[OrdIncN (IResUR GF)]` on six declarations

Six declarations carry an instance hypothesis their Rocq originals do not:
`gmb_freeze`, `gmb_lend_later`, `gmb_lend_guarded_later`, `gmb_lend_guarded_lazy`, and the
two one-liners built on them, `gmb_lend` and `gmb_lend_guarded`.  Their Rocq scripts go
through `llftl_bor_acc_special` / `_guarded` / `_guarded_dead`
(`VerusBelt/Lifetime/LifetimeFull/Borrows.lean`), which are themselves proved and
`sorryAx`-free but carry `[OrdIncN (IResUR GF)]`, inherited from `llftl_sep_join`:
iris-lean's `∗` decomposes *below* the ORA order, so Split-Own
(`FactoringProps.own_separates_out`, hence `Guard/Laws.lean`'s whole `Point` section)
genuinely needs `[OrdIncN M]`, and `OrdIncN (IResUR GF)` is **not** synthesizable from
iris-lean's bundle interface (`GFunctor` records only `contractive` and `affine`; see
`Internal/FactoringUPred.lean`).  The hypothesis is satisfiable, not vacuous: discharge it
at a concrete bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.  This is the same
deviation `Guard/Laws.lean`'s `Point` section and `Protocol.lean`'s
`sp_exchange_with_extra_guard*` already carry, and it is documented on each of the six.
Nothing else in the file is affected: the other 114 proof-carrying declarations have the
faithful Rocq statements.
-/

namespace VerusBelt.Lifetime

open Iris hiding box slice SliceName
open Iris.BI Iris.Std OFE Iris.Auth
open Iris.BI.BigSepMS
open VerusBelt.Guarding
open VerusBelt.Guarding.Internal (AuthCF)
open VerusBelt.Guarding.Lib (slice box)
open VerusBelt.Util
open VerusBelt.Lifetime.Internals hiding LlftLogicGS Nllft NllftG NllftUsr NllftUsr2 NllftO

local stepindex Nat

/-! ## Namespaces

The namespaces of the settle lock and of the claims of lazy lends.  The bytes mask of an
instance (the mask of its settle laws) is disjoint from `gmbN`. -/

/-- `guarded_bor.gmbN`. -/
def gmbN : Namespace := nroot .@ "gmb"

/-- `guarded_bor.gmbLN`. -/
def gmbLN : Namespace := gmbN .@ "lock"

/-- `guarded_bor.gmbCN`. -/
def gmbCN : Namespace := gmbN .@ "claim"

/-! ## The `b` side of the state -/

/-- `guarded_bor.gmb_tstate`.

The contents are `GmbIn t`, lent out at placement `s` for `κ` (`GmbOut s κ lz`; `lz` tells
whether the back-map may store the contents lazily), pending after a lazy lend
(`GmbPend s κ γc γp`, with the ghost names of the claim of the lender), or the instance is
destroyed (`GmbGone`). -/
inductive GmbTState (S T : Type) where
  /-- `guarded_bor.GmbIn`. -/
  | GmbIn (t : T) : GmbTState S T
  /-- `guarded_bor.GmbOut`. -/
  | GmbOut (s : S) (κ : Lft) (lz : Bool) : GmbTState S T
  /-- `guarded_bor.GmbPend`. -/
  | GmbPend (s : S) (κ : Lft) (γc γp : GName) : GmbTState S T
  /-- `guarded_bor.GmbGone`. -/
  | GmbGone : GmbTState S T

export GmbTState (GmbIn GmbOut GmbPend GmbGone)

/-- `guarded_bor.gmb_tstate_inhabited`. -/
instance gmbTState_inhabited (S T : Type) : Inhabited (GmbTState S T) := ⟨GmbGone⟩

/-! ## The multiset of freezes -/

/-- Rocq `gmultiset (lft * Qp)`, as data. -/
abbrev LftQpMS := Iris.Std.ListPerm (Lft × Qp)

/-- Rocq `gmultisetUR (lft * Qp)`, the camera. -/
abbrev LftQpRa := Iris.LeibnizMultiSet LftQpMS

/-! ## The ghost-state class -/

/-- `guarded_bor.gmbG` (Rocq constructor `GmbG`).

The `a` side (`GmbSState`, `VerusBelt/Util/GmbState.lean`) is kept in an a-store. -/
class GmbG (GF : BundledGFunctors) (S T W : outParam Type) where
  /-- `guarded_bor.gmb_aG`. -/
  gmb_aG : GmbAStore GF (GmbSState S T)
  /-- `guarded_bor.gmb_bG`. -/
  gmb_bG : ElemG GF (constOF (ExclAuthOf (GmbTState S T)))
  /-- `guarded_bor.gmb_tokG`. -/
  gmb_tokG : ElemG GF (constOF (Excl Unit))
  /-- `guarded_bor.gmb_wG`. -/
  gmb_wG : ElemG GF (constOF (DFracAgree.DFracAgreeR (DiscreteO W)))
  /-- `guarded_bor.gmb_fG`. -/
  gmb_fG : ElemG GF (AuthCF LftQpRa)

attribute [reducible, instance] GmbG.gmb_aG GmbG.gmb_bG GmbG.gmb_tokG GmbG.gmb_wG
  GmbG.gmb_fG

/-! ## The name of an instance -/

/-- `guarded_bor.gmb_name` (Rocq constructor `GmbName`).

An instance has two ghost names, one per side, the ghost name of its settle lock, the
ghost name of its witness, the ghost name of its freeze registry, and a *bytes mask* (the
mask of the settle laws of its lazy lends), fixed when it is created. -/
structure GmbName where
  /-- `guarded_bor.gmb_a_name`. -/
  gmb_a_name : GName
  /-- `guarded_bor.gmb_b_name`. -/
  gmb_b_name : GName
  /-- `guarded_bor.gmb_k_name`. -/
  gmb_k_name : GName
  /-- `guarded_bor.gmb_w_name`. -/
  gmb_w_name : GName
  /-- `guarded_bor.gmb_f_name`. -/
  gmb_f_name : GName
  /-- `guarded_bor.gmb_bmask`. -/
  gmb_bmask : CoPset

/-! ## The contents -/

section Contents

variable {GF : BundledGFunctors} {S T W : Type}

local bi (IProp GF)

/-- `guarded_bor.gmb_c`.

The contents, from the *exact contents* `ce s t w` (the contents with the witness `w`,
e.g. their exact fancy bytes). -/
def gmbC (ce : S → T → W → IProp GF) (s : S) (t : T) : IProp GF := iprop(∃ w : W, ce s t w)

end Contents

/-! ## The sum of the fractions of a list of freezes -/

/-- `guarded_bor.frz_sum`.

The sum of the fractions of the freezes `l` and of `q`. -/
def frzSum : List (Lft × Qp) → Qp → Qp
  | [], q => q
  | e :: l, q => e.2 + frzSum l q

/-- `guarded_bor.frz_sum_shift`. -/
theorem frz_sum_shift (l : List (Lft × Qp)) (q q' : Qp) :
    frzSum l (q + q') = q + frzSum l q' := by
  induction l with
  | nil => rfl
  | cons e l IH => simp only [frzSum, IH]; grind

/-- `guarded_bor.frz_sum_perm`. -/
theorem frz_sum_perm (l1 l2 : List (Lft × Qp)) (q : Qp) (h : l1.Perm l2) :
    frzSum l1 q = frzSum l2 q := by
  induction h with
  | nil => rfl
  | cons e _ IH => simp only [frzSum, IH]
  | swap e1 e2 l => simp only [frzSum]; grind
  | trans _ _ IH1 IH2 => exact IH1.trans IH2

/-- `guarded_bor.frz_sum_ins`. -/
theorem frz_sum_ins (ex : Lft × Qp) (K : LftQpMS) (q : Qp) :
    frzSum (Iris.Std.FiniteMultiSet.toList (({ex} : LftQpMS) ⊎ K)) q
      = ex.2 + frzSum (Iris.Std.FiniteMultiSet.toList K) q := by
  have hp : (Iris.Std.FiniteMultiSet.toList (({ex} : LftQpMS) ⊎ K)).Perm
      (ex :: Iris.Std.FiniteMultiSet.toList K) := by
    refine Iris.Std.LawfulFiniteMultiSet.toList_disjUnion.trans ?_
    rw [Iris.Std.LawfulFiniteMultiSet.toList_singleton]
    exact List.Perm.refl _
  rw [frz_sum_perm _ _ _ hp]
  rfl

/-! ## Plumbing

`VerusBelt/Guarding/Guard/Laws.lean` keeps these `private`, so they are re-derived here
(see the note in `PORTING.md`). -/

section Plumbing

variable {GF : BundledGFunctors}

local bi (IProp GF)

/-- Use a lemma stated in Rocq's `⊢ A -∗ B -∗ C` shape as an `A ∗ B ⊢ C` entailment. -/
private theorem sep_of_wand₂ {A B C : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C)) :
    iprop(A ∗ B) ⊢ C :=
  ((sep_mono_left (emp_sep.mpr.trans (sep_mono_left h))).trans
    (sep_mono_left wand_elim_left)).trans wand_elim_left

/-- Turn an `A ∗ B ⊢ C` into Rocq's `⊢ A -∗ B -∗ C` spelling. -/
private theorem wand_of_sep₂ {A B C : IProp GF} (h : iprop(A ∗ B) ⊢ C) :
    ⊢ iprop(A -∗ B -∗ C) :=
  BI.wand_intro (emp_sep.mp.trans (BI.wand_intro h))

end Plumbing

/-- stdpp's `gmultiset_choose_or_empty`.

iris-lean has `Iris.Std.multiset_ind` but no `choose_or_empty`; this is the same
`match` on `toList` that `multiset_ind` performs. -/
theorem multiset_choose_or_empty {MS A : Type _} [Iris.Std.LawfulFiniteMultiSet MS A]
    (X : MS) : (∃ a, a ∈ X) ∨ X = ∅ := by
  match hl : Iris.Std.FiniteMultiSet.toList X with
  | [] => exact Or.inr (Iris.Std.eq_empty_of_toList_nil hl)
  | a :: l =>
    exact Or.inl ⟨a, Iris.Std.LawfulFiniteMultiSet.mem_toList.mp
      (by rw [hl]; exact List.mem_cons_self)⟩

/-- `frz_sum` at the empty multiset (Rocq's `gmultiset_elements_empty` + `simpl`). -/
theorem frzSum_empty (q : Qp) :
    frzSum (Iris.Std.FiniteMultiSet.toList (∅ : LftQpMS)) q = q := by
  rw [show Iris.Std.FiniteMultiSet.toList (∅ : LftQpMS) = []
    from Iris.Std.LawfulFiniteMultiSet.toList_empty]
  rfl

/-! ## Mask arithmetic

`VerusBelt/Lifetime/LifetimeFull/Lifetimes.lean` keeps `subset_diff_of` and the
namespace facts `private`, so they are re-derived here (as in `Borrows.lean`).  These
discharge the Rocq `solve_ndisj` side conditions. -/

private theorem subset_diff_of {S A : Type _} [Iris.Std.LawfulSet S A] {X Y Z : S}
    (hsub : X ⊆ Z) (hdisj : X ## Y) : X ⊆ Z \ Y :=
  fun x hx => Iris.Std.LawfulSet.mem_diff.mpr ⟨hsub x hx, fun hy => hdisj x ⟨hx, hy⟩⟩

private theorem nllftG_sub_nllft : (↑NllftG : CoPset) ⊆ (↑Nllft : CoPset) :=
  nclose_subseteq Nllft "guarding"

private theorem nllftO_sub_nllft : (↑NllftO : CoPset) ⊆ (↑Nllft : CoPset) :=
  nclose_subseteq Nllft "other"

private theorem nllftUsr_sub_nllft : (↑NllftUsr : CoPset) ⊆ (↑Nllft : CoPset) :=
  nclose_subseteq Nllft "user"

private theorem nllftUsr2_sub_nllft : (↑NllftUsr2 : CoPset) ⊆ (↑Nllft : CoPset) :=
  Iris.Std.LawfulSet.subset_trans (nclose_subseteq NllftG "user") nllftG_sub_nllft

private theorem nllftUsr_disj_nllftG : (↑NllftUsr : CoPset) ## (↑NllftG : CoPset) :=
  ndot_ne_disjoint Nllft (show ("user" : String) ≠ "guarding" by decide)

private theorem nllftUsr_disj_nllftO : (↑NllftUsr : CoPset) ## (↑NllftO : CoPset) :=
  ndot_ne_disjoint Nllft (show ("user" : String) ≠ "other" by decide)

private theorem nllftUsr_disj_nllftUsr2 : (↑NllftUsr : CoPset) ## (↑NllftUsr2 : CoPset) :=
  Iris.Std.LawfulSet.disjoint_subset_right (nclose_subseteq NllftG "user") nllftUsr_disj_nllftG

private theorem nllftUsr_disj_nllftGO :
    (↑NllftUsr : CoPset) ## ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) := by
  intro x ⟨hx, hu⟩
  rcases Iris.Std.LawfulSet.mem_union.mp hu with h | h
  · exact nllftUsr_disj_nllftG x ⟨hx, h⟩
  · exact nllftUsr_disj_nllftO x ⟨hx, h⟩

private theorem nllftGO_sub_nllft :
    ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) ⊆ (↑Nllft : CoPset) := by
  intro x hx
  rcases Iris.Std.LawfulSet.mem_union.mp hx with h | h
  · exact nllftG_sub_nllft x h
  · exact nllftO_sub_nllft x h

/-! ## Exclusive fragments with two half authorities

Rocq keeps this whole section `Local` (between `begin hide` and `end hide`). -/

section ExclAuthHalves

variable {GF : BundledGFunctors} {X : Type} [GmbAStore GF X]

local bi (IProp GF)

/-- `●{dq} (Excl' x)` at the camera of an a-store. -/
def xaAuthDfrac (dq : DFrac) (x : X) : ExclAuthOf X :=
  Iris.Auth.auth dq (some (Excl.excl (DiscreteO.mk x)))

/-- `guarded_bor.xa_half` (a `Local Definition`). -/
def xaHalf (γ : GName) (x : X) : IProp GF :=
  gas_own γ (xaAuthDfrac (DFrac.own (Qp.half 1)) x)

/-- `guarded_bor.xa_frag` (a `Local Definition`). -/
def xaFrag (γ : GName) (x : X) : IProp GF :=
  gas_own γ (Iris.ExclAuth.frag (DiscreteO.mk x))

omit [GmbAStore GF X] in
/-- `guarded_bor.xa_auth_split` (a `Local Lemma`).

Rocq states this with `≡`; iris-lean's OFE is Leibniz, so it is an equation. -/
theorem xa_auth_split (x : X) :
    (Iris.ExclAuth.auth (DiscreteO.mk x) : ExclAuthOf X)
      = xaAuthDfrac (DFrac.own (Qp.half 1)) x • xaAuthDfrac (DFrac.own (Qp.half 1)) x := by
  show (Iris.Auth.auth (DFrac.own 1) _ : ExclAuthOf X) = _
  unfold xaAuthDfrac
  rw [← Iris.Auth.auth_dfrac_op, DFrac.op_own, Qp.half_add_half]

/-- `guarded_bor.gas_own_valid_2` (a `Local Lemma`). -/
theorem gas_own_valid_2 (γ : GName) (a b : ExclAuthOf X) :
    ⊢ iprop(gas_own (X := X) γ a -∗ gas_own (X := X) γ b -∗ ⌜✓ (a • b)⌝) := by
  exact wand_of_sep₂ ((gas_own_op γ a b).mpr.trans (wand_entails (gas_own_valid γ (a • b))))

/-- `guarded_bor.xa_alloc` (a `Local Lemma`). -/
theorem xa_alloc (I : GName → Prop) (x : X) (hI : PredInfinite I) :
    ⊢ iprop(|==> (∃ γ : GName,
      ⌜I γ⌝ ∗ xaHalf γ x ∗ xaHalf γ x ∗ xaFrag (GF := GF) γ x)) := by
  have hsplit : ∀ (g : GName) (z : X), gas_own (X := X) (GF := GF) g
      (Iris.ExclAuth.auth (DiscreteO.mk z) • Iris.ExclAuth.frag (DiscreteO.mk z))
      ⊣⊢ iprop((xaHalf g z ∗ xaHalf g z) ∗ xaFrag g z) := fun g z =>
    (gas_own_op g _ _).trans (sep_congr_left
      ((GmbAStore.gas_own_proper g _ _ (xa_auth_split z)).trans (gas_own_op g _ _)))
  imod (gas_own_alloc (X := X) I
      (Iris.ExclAuth.auth (DiscreteO.mk x) • Iris.ExclAuth.frag (DiscreteO.mk x))
      hI Iris.ExclAuth.valid) with ⟨%γ, %hIγ, H⟩
  icases (hsplit γ x).mp $$ H with ⟨⟨H1, H2⟩, F⟩
  imodintro
  iexists γ
  isplitl []
  · ipureintro
    exact hIγ
  · iframe

/-- `guarded_bor.xa_half_agree` (a `Local Lemma`). -/
theorem xa_half_agree (γ : GName) (x y : X) :
    ⊢ iprop(xaHalf (GF := GF) γ x -∗ xaHalf γ y -∗ ⌜x = y⌝) := by
  refine wand_of_sep₂ ?_
  unfold xaHalf xaAuthDfrac
  refine (sep_of_wand₂ (gas_own_valid_2 γ _ _)).trans (BI.pure_mono fun hv => ?_)
  have h := Iris.Auth.auth_dfrac_op_inv hv
  injection h with h
  injection h with h
  exact DiscreteO.eqv_inj h

/-- `guarded_bor.xa_half_frag_agree` (a `Local Lemma`). -/
theorem xa_half_frag_agree (γ : GName) (x y : X) :
    ⊢ iprop(xaHalf (GF := GF) γ x -∗ xaFrag γ y -∗ ⌜x = y⌝) := by
  refine wand_of_sep₂ ?_
  unfold xaHalf xaFrag xaAuthDfrac
  refine (sep_of_wand₂ (gas_own_valid_2 γ _ _)).trans (BI.pure_mono fun hv => ?_)
  have h := (Iris.Auth.both_dfrac_valid_discrete.mp hv).2.1
  exact (DiscreteO.eqv_inj (Iris.Excl.excl_included.mp h)).symm

/-- `guarded_bor.xa_frag_excl` (a `Local Lemma`). -/
theorem xa_frag_excl (γ : GName) (x y : X) :
    ⊢ iprop(xaFrag (GF := GF) γ x -∗ xaFrag γ y -∗ (iprop(False) : IProp GF)) := by
  refine wand_of_sep₂ ?_
  unfold xaFrag
  exact (sep_of_wand₂ (gas_own_valid_2 γ _ _)).trans
    (pure_false (fun hv => Iris.ExclAuth.frag_op_valid.mp hv)).mp

/-- `guarded_bor.excl_auth_and_eq` (a `Local Lemma`, stated before the section). -/
theorem excl_auth_and_eq (dq : DFrac) (x y : X) (w : ExclAuthOf X) (hv : ✓ w)
    (ha : xaAuthDfrac dq x ≼ w)
    (hf : (Iris.ExclAuth.frag (DiscreteO.mk y) : ExclAuthOf X) ≼ w) : y = x := by
  obtain ⟨wa, wf⟩ := w
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hf
  have hau : wa = (some (dq, toAgree (some (Excl.excl (DiscreteO.mk x)))) :
      Option (DFrac × Agree (Option (Excl (DiscreteO X))))) • View.auth c :=
    congrArg View.auth hc
  have hfr : wf = (some (Excl.excl (DiscreteO.mk y)) : Option (Excl (DiscreteO X)))
      • View.frag c' :=
    congrArg View.frag hc'
  rcases wa with _ | ⟨dqw, agw⟩
  · exfalso
    rcases hca : View.auth c with _ | ⟨dq2, ag2⟩ <;> rw [hca] at hau <;>
      simp [HasOp.op] at hau
  · have hvv : ✓ dqw ∧ (∀ n, ∃ a, agw ≡{n}≡ toAgree a
        ∧ Iris.AuthViewRel n a wf) := hv
    obtain ⟨hdqw, hall⟩ := hvv
    obtain ⟨ax, hax, hrel⟩ := hall 0
    have haxe : agw = toAgree ax := OFE.Discrete.discrete hax
    have hinc : (toAgree (some (Excl.excl (DiscreteO.mk x)))
        : Agree (Option (Excl (DiscreteO X)))) ≼ agw := by
      rcases hca : View.auth c with _ | ⟨dq2, ag2⟩ <;> rw [hca] at hau
      · have h2 : (some (dqw, agw) : Option (DFrac × Agree (Option (Excl (DiscreteO X)))))
            = some (dq, toAgree (some (Excl.excl (DiscreteO.mk x)))) := hau
        exact ⟨_, (congrArg Prod.snd (Option.some.inj h2)).trans
          (Agree.idemp (x := toAgree (some (Excl.excl (DiscreteO.mk x))))).symm⟩
      · have h2 : (some (dqw, agw) : Option (DFrac × Agree (Option (Excl (DiscreteO X)))))
            = some ((dq, toAgree (some (Excl.excl (DiscreteO.mk x)))) • (dq2, ag2)) := hau
        exact ⟨ag2, congrArg Prod.snd (Option.some.inj h2)⟩
    have hvag : ✓ agw := haxe ▸ Agree.toAgree_valid
    have hax2 : some (Excl.excl (DiscreteO.mk x)) = ax :=
      Agree.toAgree_inj ((Agree.valid_included hvag hinc).trans haxe)
    have hwf : wf ≼ ax := by
      obtain ⟨z, hz⟩ := (Iris.AuthViewRel.iff_inc.mp hrel).1
      exact ⟨z, OFE.Discrete.discrete hz⟩
    have hyx : (some (Excl.excl (DiscreteO.mk y)) : Option (Excl (DiscreteO X)))
        ≼ some (Excl.excl (DiscreteO.mk x)) := by
      rw [hax2]
      exact ORA.inc_trans ⟨View.frag c', hfr⟩ hwf
    exact DiscreteO.eqv_inj (Iris.Excl.excl_included.mp hyx)

/-- `guarded_bor.xa_frag_and_half` (a `Local Lemma`). -/
theorem xa_frag_and_half (γ : GName) (x y : X) :
    iprop(xaFrag (GF := GF) γ y ∧ xaHalf γ x) ⊢ iprop(⌜x = y⌝) := by
  unfold xaFrag xaHalf
  refine (gas_own_and γ _ _).trans (exists_elim fun w => ?_)
  refine sep_comm.mp.trans (sep_and.trans (BI.pure_elim_left fun h => ?_))
  refine (wand_entails (gas_own_valid γ w)).trans (BI.pure_mono fun hv => ?_)
  exact (excl_auth_and_eq _ x y w hv h.2 h.1).symm

/-- `guarded_bor.xa_update` (a `Local Lemma`). -/
theorem xa_update (γ : GName) (x y : X) :
    ⊢ iprop(xaHalf (GF := GF) γ x -∗ xaHalf γ x -∗ (xaFrag γ x
      ==∗ (xaHalf γ y ∗ xaHalf γ y ∗ xaFrag γ y))) := by
  have hsplit : ∀ (g : GName) (z : X), gas_own (X := X) (GF := GF) g
      (Iris.ExclAuth.auth (DiscreteO.mk z) • Iris.ExclAuth.frag (DiscreteO.mk z))
      ⊣⊢ iprop((xaHalf g z ∗ xaHalf g z) ∗ xaFrag g z) := fun g z =>
    (gas_own_op g _ _).trans (sep_congr_left
      ((GmbAStore.gas_own_proper g _ _ (xa_auth_split z)).trans (gas_own_op g _ _)))
  iintro H1 H2 F
  ihave H : gas_own (X := X) γ
      (Iris.ExclAuth.auth (DiscreteO.mk x) • Iris.ExclAuth.frag (DiscreteO.mk x))
      $$ [H1 H2 F]
  · iapply (hsplit γ x).mpr
    isplitl [H1 H2]
    · isplitl [H1]
      · iexact H1
      · iexact H2
    · iexact F
  · imod (gas_own_update γ
        (Iris.ExclAuth.auth (DiscreteO.mk x) • Iris.ExclAuth.frag (DiscreteO.mk x))
        (Iris.ExclAuth.auth (DiscreteO.mk y) • Iris.ExclAuth.frag (DiscreteO.mk y))
        Iris.ExclAuth.update) $$ H with H'
    icases (hsplit γ y).mp $$ H' with ⟨⟨A1, A2⟩, F2⟩
    imodintro
    iframe

end ExclAuthHalves

/-! ## The library -/

section GuardedBor

variable {GF : BundledGFunctors} [L : LlftLogicGS GF] [InvGS GF]
variable {S T W : Type} [GmbG GF S T W]
variable (ce : S → T → W → IProp GF)

local bi (IProp GF)

/-- `guarded_bor.gmb_c_timeless`. -/
instance gmb_c_timeless [∀ s t w, Timeless (ce s t w)] (s : S) (t : T) :
    Timeless (gmbC ce s t) := by
  unfold gmbC; infer_instance

/-! ### The fragments

`gmbA` and `gmbB` are exclusive, in disjoint ghost names. -/

/-- `guarded_bor.gmb_a`.  The move right. -/
def gmbA (γ : GmbName) (s : S) : IProp GF := xaFrag γ.gmb_a_name (GmbHere (T := T) s)

/-- `guarded_bor.gmb_b`.  The permission. -/
def gmbB (γ : GmbName) (t : T) : IProp GF := xaFrag γ.gmb_b_name (GmbIn (S := S) t)

/-- `guarded_bor.gmb_moving`.

The mover's half of (L1) (`a_out(t)` of the plan): the token of a move in progress
(`gmb_move_tok`); it is exclusive with `gmbA γ s` (`gmb_a_moving_excl`). -/
def gmbMoving (γ : GmbName) (t : T) : IProp GF := xaFrag γ.gmb_a_name (GmbMoving (S := S) t)

/-- `guarded_bor.gmb_lent`.

The lender's half of (L3) while the contents are lent out at placement `s` for `κ`
(`b_out(s, κ)` of the plan): it is held by the back-map of the lend, and given back for
`gmbB` by `gmb_lend_stop`. -/
def gmbLent (γ : GmbName) (s : S) (κ : Lft) : IProp GF :=
  xaFrag γ.gmb_b_name (GmbOut (T := T) s κ false)

/-- `guarded_bor.gmb_lent_lz`.

That of a lazy lend, given back for a claim by `gmb_lend_stop_lazy`. -/
def gmbLentLz (γ : GmbName) (s : S) (κ : Lft) : IProp GF :=
  xaFrag γ.gmb_b_name (GmbOut (T := T) s κ true)

/-! ### The witness -/

/-- `guarded_bor.gmb_wv` (a `Local Definition`).

The witness of the contents held by the instance (a fraction of an agreement on `w`). -/
def gmbWv (γ : GmbName) (q : Qp) (w : W) : IProp GF :=
  iOwn (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W))) γ.gmb_w_name
    (DFracAgree.Frac.mk q (DiscreteO.mk w))

/-- `guarded_bor.gmb_pin`.  The half of the witness held by the state invariant. -/
def gmbPin (γ : GmbName) (w : W) : IProp GF := gmbWv γ (Qp.half 1) w

/-- `guarded_bor.gmb_snap`.

A *snapshot*, which keeps `w` fixed until its lifetime ends (`gmb_freeze`). -/
def gmbSnap (γ : GmbName) (q : Qp) (w : W) : IProp GF := gmbWv γ q w

/-! ### Exclusive tokens -/

/-- `guarded_bor.gmb_tok` (a `Local Definition`).

Exclusive tokens: the settle lock, and the tokens of the claims. -/
def gmbTok (γt : GName) : IProp GF := iOwn (F := constOF (Excl Unit)) γt (Excl.excl ())

/-- `guarded_bor.gmb_bdead`.

A dead token for an outer lifetime of a borrow at `κ`, as given to the back-maps of the
guarded special openings (`llftl_bor_acc_special_guarded_dead`). -/
def gmbBdead (κ : Lft) : IProp GF := iprop(∃ κ' : Lft, llftIncl κ κ' ∗ llftDead κ')

/-! ### Lazy lends: payloads and claims -/

/-- `guarded_bor.gmb_payload_n` (a `Local Definition`).

The payload of a pending lazy lend: the final contents `Q` (under a later), and its settle
law, which forces the contents with the bytes mask and gives a residue `R t`; the credits
pay for the laters of the payload and of the residue, and for the pending state of
`gmbOtherInv` while the mover settles. -/
def gmbPayloadN (n : Nat) (γ : GmbName) (s : S) (κ : Lft) (R : T → IProp GF) : IProp GF :=
  iprop(∃ Q : IProp GF, (▷ Q)
    ∗ (Q -∗ (gmbBdead κ ={γ.gmb_bmask}=∗ (∃ t : T, gmbC ce s t ∗ R t)))
    ∗ gmbBdead κ ∗ £ n)

/-- `guarded_bor.gmb_payload` (a `Local Definition`). -/
def gmbPayload (γ : GmbName) (s : S) (κ : Lft) (R : T → IProp GF) : IProp GF :=
  gmbPayloadN ce 4 γ s κ R

/-- `guarded_bor.gmb_claim_inv` (a `Local Definition`).

The claim invariant of a lazy lend, with claim token `γc` and pending token `γp`: the lend
is pending (with the `b` fragment and the payload), being settled (the payload is with the
settler, who holds the lock), settled (the permission and the residue are deposited for
the lender, with a credit), or claimed. -/
def gmbClaimInv (γ : GmbName) (γc γp : GName) (R : T → IProp GF) : IProp GF :=
  iprop((∃ s : S, ∃ κ : Lft,
        xaFrag γ.gmb_b_name (GmbPend (T := T) s κ γc γp) ∗ gmbPayload ce γ s κ R)
    ∨ gmbTok (GF := GF) γ.gmb_k_name
    ∨ (gmbTok (GF := GF) γp ∗ £ 1 ∗ (∃ t : T, gmbB γ t ∗ R t))
    ∨ (gmbTok (GF := GF) γp ∗ gmbTok γc))

/-- `guarded_bor.gmb_claim`.

The lender's claim on a lazy lend: its residue predicate is `R`. -/
def gmbClaim (γ : GmbName) (R : T → IProp GF) : IProp GF :=
  iprop(∃ γc : GName, ∃ γp : GName,
    gmbTok (GF := GF) γc ∗ Iris.inv gmbCN (gmbClaimInv ce γ γc γp R))

/-- `guarded_bor.gmb_b_uniq`.

The permission held by the body of a unique borrow, which may still be a claim (L3/L3p
take it). -/
def gmbBUniq (γ : GmbName) (R : T → IProp GF) : IProp GF :=
  iprop((∃ t : T, gmbB γ t ∗ R t) ∨ gmbClaim ce γ R)

/-! ### The two invariants -/

/-- `guarded_bor.gmb_auth` (a `Local Definition`).

One authoritative copy of the state; the two invariants each hold one. -/
def gmbAuth (γ : GmbName) (sa : GmbSState S T) (tb : GmbTState S T) : IProp GF :=
  iprop(xaHalf γ.gmb_a_name sa ∗ xaHalf γ.gmb_b_name tb)

/-- `guarded_bor.gmb_state_body` (a `Local Definition`).

What the state invariant holds in each state, with the witness `w` (pinned by the half
`gmbPin` of the witness). -/
def gmbStateBody (sa : GmbSState S T) (tb : GmbTState S T) (w : W) : IProp GF :=
  match sa, tb with
  -- idle: the instance holds the contents
  | GmbHere s, GmbIn t => ce s t w
  -- lent out: the borrow holds them
  | GmbHere s, GmbOut s' _ _ => iprop(⌜s = s'⌝)
  -- pending: the payload holds them
  | GmbHere s, GmbPend s' _ _ _ => iprop(⌜s = s'⌝)
  -- moving: the mover holds them
  | GmbMoving t, GmbIn t' => iprop(⌜t = t'⌝)
  | GmbDestroyed, GmbGone => iprop(True)
  | _, _ => iprop(False)

/-- `guarded_bor.gmb_state_inv` (a `Local Definition`). -/
def gmbStateInv (γ : GmbName) : IProp GF :=
  iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
    gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2 ∗ gmbStateBody ce x.1.1 x.1.2 x.2)

/-- `guarded_bor.gmb_other_body` (a `Local Definition`).

What the other invariant holds: in state `GmbOut s κ lz`, the special token of the lend,
the guard that refutes an owned `gmbA γ s` while the token is not returned, the credits
that pay for that refutation (prepaid by the lender, so that (L1) needs no credits), and
(for a lazy lend) the credits of the payload; in state `GmbPend`, the pending token, a
credit for the later of the claim invariant, and the claim invariant. -/
def gmbOtherBody (γ : GmbName) (tb : GmbTState S T) : IProp GF :=
  match tb with
  | GmbOut s κ lz =>
      iprop(specialOpen κ
        ∗ (∃ n : Nat, (specialOpen (GF := GF) κ
              &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&> gmbA γ s) ∗ £ (1 + n))
        ∗ (if lz then (£ 4 : IProp GF) else (iprop(True) : IProp GF)))
  | GmbPend _ _ γc γp =>
      iprop(gmbTok (GF := GF) γp ∗ £ 1
        ∗ (∃ R : T → IProp GF, Iris.inv gmbCN (gmbClaimInv ce γ γc γp R)))
  | _ => iprop(True)

/-- `guarded_bor.gmb_frz_rec` (a `Local Definition`).

A freeze at `κ` (registered in the other invariant, as a lend): the special token of `κ`,
the guards that refute an owned `gmbA` or `gmbB` while the token is not returned, and the
credits for the refutation (prepaid by the freezer). -/
def gmbFrzRec (γ : GmbName) (κ : Lft) : IProp GF :=
  iprop(specialOpen κ ∗ ∃ s : S, ∃ t : T, ∃ n : Nat,
    (specialOpen (GF := GF) κ &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&> gmbA γ s)
      ∗ (specialOpen (GF := GF) κ
          &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&> gmbB γ t)
      ∗ £ (1 + n))

/-- `guarded_bor.gmb_frz` (a `Local Definition`).

The freezes `K` (each with the fraction of its snapshot) and the rest `q` of the other
half of the witness. -/
noncomputable def gmbFrz (γ : GmbName) (q : Qp) (K : LftQpMS) : IProp GF :=
  iprop(iOwn (F := AuthCF LftQpRa) γ.gmb_f_name (● (LeibnizMultiSet.ofSet K))
    ∗ (∃ w : W, gmbWv γ q w)
    ∗ ⌜frzSum (Iris.Std.FiniteMultiSet.toList K) q = Qp.half 1⌝
    ∗ [∗mset] e ∈ K, gmbFrzRec (T := T) γ e.1)

/-- `guarded_bor.gmb_frz_ok` (a `Local Definition`).

Freezes only exist in the idle state. -/
def gmbFrzOk (sa : GmbSState S T) (tb : GmbTState S T) (K : LftQpMS) : Prop :=
  K = ∅ ∨ ∃ s : S, ∃ t : T, sa = GmbHere s ∧ tb = GmbIn t

/-- `guarded_bor.gmb_other_inv` (a `Local Definition`). -/
noncomputable def gmbOtherInv (γ : GmbName) : IProp GF :=
  iprop(∃ sa : GmbSState S T, ∃ tb : GmbTState S T, ∃ q : Qp, ∃ K : LftQpMS,
    gmbAuth γ sa tb ∗ gmbOtherBody ce γ tb ∗ gmbFrz (T := T) γ q K ∗ ⌜gmbFrzOk sa tb K⌝)

/-- `guarded_bor.gmb_inv`.

The instance invariant: `guard_inv` and `other_inv` of the plan, and the settle lock. -/
noncomputable def gmbInv (γ : GmbName) : IProp GF :=
  iprop((iprop(True) &&{(↑NllftUsr2 : CoPset)}&&> gmbStateInv ce γ)
    ∗ Iris.inv NllftUsr (gmbOtherInv ce γ)
    ∗ Iris.inv gmbLN (gmbTok (GF := GF) γ.gmb_k_name)
    ∗ ⌜γ.gmb_bmask ## (↑gmbN : CoPset)⌝)

/-! ### Structural instances -/

/-- `guarded_bor.gmb_inv_persistent`. -/
instance gmb_inv_persistent (γ : GmbName) : Persistent (gmbInv ce γ) := by
  unfold gmbInv; infer_instance

/-- `guarded_bor.gmb_a_timeless`. -/
instance gmb_a_timeless (γ : GmbName) (s : S) : Timeless (gmbA (GF := GF) (T := T) (W := W) γ s) := by
  unfold gmbA xaFrag; infer_instance

/-- `guarded_bor.gmb_b_timeless`. -/
instance gmb_b_timeless (γ : GmbName) (t : T) : Timeless (gmbB (GF := GF) (S := S) (W := W) γ t) := by
  unfold gmbB xaFrag; infer_instance

/-- `guarded_bor.gmb_pin_timeless`. -/
instance gmb_pin_timeless (γ : GmbName) (w : W) :
    Timeless (gmbPin (GF := GF) (S := S) (T := T) γ w) := by
  unfold gmbPin gmbWv; infer_instance

/-- `guarded_bor.gmb_snap_timeless`. -/
instance gmb_snap_timeless (γ : GmbName) (q : Qp) (w : W) :
    Timeless (gmbSnap (GF := GF) (S := S) (T := T) γ q w) := by
  unfold gmbSnap gmbWv; infer_instance

/-- `guarded_bor.gmb_bdead_persistent`. -/
instance gmb_bdead_persistent (κ : Lft) : Persistent (gmbBdead (GF := GF) κ) := by
  unfold gmbBdead; infer_instance

/-- `guarded_bor.gmb_moving_timeless`. -/
instance gmb_moving_timeless (γ : GmbName) (t : T) :
    Timeless (gmbMoving (GF := GF) (S := S) (W := W) γ t) := by
  unfold gmbMoving xaFrag; infer_instance

/-- `guarded_bor.gmb_lent_timeless`. -/
instance gmb_lent_timeless (γ : GmbName) (s : S) (κ : Lft) :
    Timeless (gmbLent (GF := GF) (T := T) (W := W) γ s κ) := by
  unfold gmbLent xaFrag; infer_instance

/-! ### Exclusivity and point-propositions -/

omit L [InvGS GF] in
/-- `guarded_bor.gmb_a_excl`. -/
theorem gmb_a_excl (γ : GmbName) (s s' : S) :
    ⊢ iprop(gmbA (T := T) (W := W) γ s -∗ gmbA γ s' -∗ (iprop(False) : IProp GF)) :=
  xa_frag_excl _ _ _

omit L [InvGS GF] in
/-- `guarded_bor.gmb_b_excl`. -/
theorem gmb_b_excl (γ : GmbName) (t t' : T) :
    ⊢ iprop(gmbB (S := S) (W := W) γ t -∗ gmbB γ t' -∗ (iprop(False) : IProp GF)) :=
  xa_frag_excl _ _ _

omit L [InvGS GF] in
/-- `guarded_bor.gmb_a_point`. -/
theorem gmb_a_point (γ : GmbName) (s : S) : pointProp (gmbA (GF := GF) (T := T) (W := W) γ s) :=
  gas_own_point _ _

omit L [InvGS GF] in
/-- `guarded_bor.gmb_b_point`. -/
theorem gmb_b_point (γ : GmbName) (t : T) : pointProp (gmbB (GF := GF) (S := S) (W := W) γ t) :=
  gas_own_point _ _

omit L [InvGS GF] in
/-- `guarded_bor.gmb_a_moving_excl`.

The token of a move in progress excludes the move right. -/
theorem gmb_a_moving_excl (γ : GmbName) (s : S) (t : T) :
    ⊢ iprop(gmbA (W := W) γ s -∗ gmbMoving γ t -∗ (iprop(False) : IProp GF)) :=
  xa_frag_excl _ _ _

/-! ### Timelessness of the state invariant (Rocq `Local Instance`s) -/

/-- `guarded_bor.gmb_state_body_timeless` (a `Local Instance`). -/
instance gmb_state_body_timeless [∀ s t w, Timeless (ce s t w)]
    (sa : GmbSState S T) (tb : GmbTState S T) (w : W) :
    Timeless (gmbStateBody ce sa tb w) := by
  unfold gmbStateBody
  cases sa <;> cases tb <;> infer_instance

/-- `guarded_bor.gmb_state_inv_timeless` (a `Local Instance`). -/
instance gmb_state_inv_timeless [∀ s t w, Timeless (ce s t w)] (γ : GmbName) :
    Timeless (gmbStateInv ce γ) := by
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  haveI : ∀ (q : Qp) (w : W), Timeless (gmbWv (GF := GF) (S := S) (T := T) γ q w) :=
    fun _ _ => by unfold gmbWv; infer_instance
  unfold gmbStateInv
  infer_instance

/-! ### Tokens, the authority, and the witness (Rocq `Local Lemma`s) -/

omit L [InvGS GF] in
/-- `guarded_bor.gmb_tok_excl` (a `Local Lemma`). -/
theorem gmb_tok_excl (γt : GName) :
    ⊢ iprop(gmbTok (S := S) (T := T) (W := W) γt -∗ gmbTok γt
      -∗ (iprop(False) : IProp GF)) := by
  refine wand_of_sep₂ ?_
  unfold gmbTok
  refine (Iris.iOwn_cmraValid_op (F := constOF (Excl Unit))).trans ?_
  exact internalCmraValid_discrete.mp.trans
    (pure_false (fun hv => ORA.not_valid_excl_op_left hv)).mp

omit L [InvGS GF] in
/-- `guarded_bor.gmb_tok_alloc` (a `Local Lemma`). -/
theorem gmb_tok_alloc :
    ⊢ iprop(|==> (∃ γt : GName, gmbTok (S := S) (T := T) (W := W) γt)) := by
  exact Iris.iOwn_alloc (F := constOF (Excl Unit)) (Excl.excl ()) trivial

omit L [InvGS GF] in
/-- `guarded_bor.gmb_auth_agree` (a `Local Lemma`). -/
theorem gmb_auth_agree (γ : GmbName) (sa : GmbSState S T) (tb : GmbTState S T)
    (sa' : GmbSState S T) (tb' : GmbTState S T) :
    ⊢ iprop(gmbAuth (W := W) γ sa tb -∗ gmbAuth γ sa' tb' -∗ ⌜sa = sa' ∧ tb = tb'⌝) := by
  iintro A B
  iunfold gmbAuth at A B
  icases A with ⟨A1, B1⟩
  icases B with ⟨A2, B2⟩
  icases (sep_of_wand₂ (xa_half_agree (GF := GF) γ.gmb_a_name sa sa')) $$ [$A1 $A2] with %ha
  icases (sep_of_wand₂ (xa_half_agree (GF := GF) γ.gmb_b_name tb tb')) $$ [$B1 $B2] with %hb
  ipureintro
  exact ⟨ha, hb⟩

omit L [InvGS GF] in
/-- `guarded_bor.gmb_wv_agree` (a `Local Lemma`). -/
theorem gmb_wv_agree (γ : GmbName) (q1 q2 : Qp) (w1 w2 : W) :
    ⊢ iprop(gmbWv (S := S) (T := T) γ q1 w1 -∗ gmbWv γ q2 w2 -∗ ⌜w1 = w2⌝) := by
  refine wand_of_sep₂ ?_
  unfold gmbWv
  refine (Iris.iOwn_cmraValid_op
    (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W)))).trans ?_
  refine internalCmraValid_discrete.mp.trans (BI.pure_mono fun hv => ?_)
  exact DiscreteO.eqv_inj (DFracAgree.Frac.op_valid.mp hv).2

omit L [InvGS GF] in
/-- `guarded_bor.gmb_wv_and_agree` (a `Local Lemma`). -/
theorem gmb_wv_and_agree (γ : GmbName) (q1 q2 : Qp) (w1 w2 : W) :
    iprop(gmbWv (S := S) (T := T) γ q1 w1 ∧ gmbWv γ q2 w2) ⊢ iprop(⌜w1 = w2⌝) := by
  have key : ∀ (q : Qp) (w : W) (z : DFracAgree.DFracAgreeR (DiscreteO W)),
      ✓ z → (some (DFracAgree.Frac.mk q (DiscreteO.mk w))
        : Option (DFracAgree.DFracAgreeR (DiscreteO W))) ≼ some z →
      toAgree (DiscreteO.mk w) = z.2 := by
    rintro q w z hz ⟨zc, hzc⟩
    have hv2 : ✓ z.2 := hz.2
    rcases zc with _ | zc0
    · have h : (some z : Option (DFracAgree.DFracAgreeR (DiscreteO W)))
          = some (DFracAgree.Frac.mk q (DiscreteO.mk w)) := hzc
      exact (congrArg Prod.snd (Option.some.inj h)).symm
    · have h : (some z : Option (DFracAgree.DFracAgreeR (DiscreteO W)))
          = some (DFracAgree.Frac.mk q (DiscreteO.mk w) • zc0) := hzc
      have h2 : z.2 = toAgree (DiscreteO.mk w) • zc0.2 :=
        congrArg Prod.snd (Option.some.inj h)
      exact Agree.valid_included hv2 ⟨zc0.2, h2⟩
  unfold gmbWv
  refine (and_own_discrete (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W)))
    (γ := γ.gmb_w_name) _ _).trans (exists_elim fun z => ?_)
  refine sep_comm.mp.trans (sep_and.trans (BI.pure_elim_left fun h => ?_))
  refine (Iris.iOwn_cmraValid (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W)))).trans
    (internalCmraValid_discrete.mp.trans (BI.pure_mono fun hz => ?_))
  exact DiscreteO.eqv_inj
    (Agree.toAgree_inj ((key q1 w1 z hz h.1).trans (key q2 w2 z hz h.2).symm))

omit L [InvGS GF] in
/-- `guarded_bor.gmb_wv_split` (a `Local Lemma`). -/
theorem gmb_wv_split (γ : GmbName) (q1 q2 : Qp) (w : W) :
    gmbWv (S := S) (T := T) γ (q1 + q2) w ⊣⊢ iprop(gmbWv γ q1 w ∗ gmbWv γ q2 w) := by
  unfold gmbWv
  rw [DFracAgree.Frac.mk_op]
  exact Iris.iOwn_op

omit L [InvGS GF] in
/-- `guarded_bor.gmb_wv_update` (a `Local Lemma`). -/
theorem gmb_wv_update (γ : GmbName) (w1 w2 w' : W) :
    ⊢ iprop(gmbWv (S := S) (T := T) γ (Qp.half 1) w1
      -∗ (gmbWv γ (Qp.half 1) w2
          ==∗ (gmbWv γ (Qp.half 1) w' ∗ gmbWv γ (Qp.half 1) w'))) := by
  refine wand_of_sep₂ ?_
  unfold gmbWv
  refine (Iris.iOwn_update_op
      (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W)))
      (DFracAgree.Frac.update₂ (a' := DiscreteO.mk w') (Qp.half_add_half 1))).trans ?_
  exact Iris.bupd_mono (Iris.iOwn_op
    (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W)))).mp

/-! ### The freezes (Rocq `Local Lemma`s) -/

/-- `guarded_bor.gmb_frz_intro` (a `Local Lemma`). -/
theorem gmb_frz_intro (γ : GmbName) (w : W) :
    ⊢ iprop(gmbWv (S := S) (T := T) γ (Qp.half 1) w
      -∗ (iOwn (F := AuthCF LftQpRa) γ.gmb_f_name (● (LeibnizMultiSet.ofSet (∅ : LftQpMS)))
          -∗ gmbFrz (S := S) (T := T) γ (Qp.half 1) ∅)) := by
  iintro W A
  unfold gmbFrz
  isplitl [A]
  · iexact A
  · isplitl [W]
    · iexists w
      iexact W
    · isplitl []
      · ipureintro
        exact frzSum_empty _
      · iapply bigSepMS_empty.mpr
        itrivial

/-- `guarded_bor.gmb_frz_rec_refute_a` (a `Local Lemma`).

A registered freeze refutes an owned move right (with its prepaid credits). -/
theorem gmb_frz_rec_refute_a (E : CoPset) (γ : GmbName) (κ : Lft) (s' : S)
    (hmask : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E) :
    ⊢ iprop((▷ gmbFrzRec (T := T) (W := W) γ κ) -∗ gmbA γ s'
      ={E}=∗ (iprop(False) : IProp GF)) := by
  iintro R Fa
  iunfold gmbFrzRec at R
  icases R with ⟨>Tok, Rest⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Rest with ⟨%s, Rest1⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Rest1 with ⟨%t, Rest2⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Rest2 with ⟨%n, SGa, -, >Lc⟩
  icases (lc_split (PROP := IProp GF) (n := 1) (m := n)).mp $$ Lc with ⟨Lc1, Lc2⟩
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := E)) $$ Lc1 SGa with #SG
  imod (guards_open_later (specialOpen (GF := GF) κ) (gmbA (T := T) (W := W) γ s) E
      ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) n hmask) $$ SG Tok with H
  imod (lc_fupd_add_laterN (PROP := IProp GF) n) $$ Lc2 H with ⟨Fa', -⟩
  iexfalso
  iapply gmb_a_excl (T := T) (W := W) γ s' s $$ Fa Fa'

/-- `guarded_bor.gmb_frz_rec_refute_b` (a `Local Lemma`).

A registered freeze refutes an owned permission (with its prepaid credits). -/
theorem gmb_frz_rec_refute_b (E : CoPset) (γ : GmbName) (κ : Lft) (t' : T)
    (hmask : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E) :
    ⊢ iprop((▷ gmbFrzRec (S := S) (W := W) γ κ) -∗ gmbB γ t'
      ={E}=∗ (iprop(False) : IProp GF)) := by
  iintro R Fb
  iunfold gmbFrzRec at R
  icases R with ⟨>Tok, Rest⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Rest with ⟨%s, Rest1⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Rest1 with ⟨%t, Rest2⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Rest2 with ⟨%n, -, SGb, >Lc⟩
  icases (lc_split (PROP := IProp GF) (n := 1) (m := n)).mp $$ Lc with ⟨Lc1, Lc2⟩
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := E)) $$ Lc1 SGb with #SG
  imod (guards_open_later (specialOpen (GF := GF) κ) (gmbB (S := S) (W := W) γ t) E
      ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) n hmask) $$ SG Tok with H
  imod (lc_fupd_add_laterN (PROP := IProp GF) n) $$ Lc2 H with ⟨Fb', -⟩
  iexfalso
  iapply gmb_b_excl (S := S) (W := W) γ t' t $$ Fb Fb'

/-- `guarded_bor.gmb_frz_none_a` (a `Local Lemma`).

No freeze is registered while the move right is owned: the rest of the other half of the
witness is then a half. -/
theorem gmb_frz_none_a (E : CoPset) (γ : GmbName) (q : Qp) (K : LftQpMS) (s : S)
    (hmask : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E) :
    ⊢ iprop((▷ gmbFrz (T := T) γ q K) -∗ gmbA γ s
      ={E}=∗ (gmbA γ s ∗ ⌜K = ∅⌝ ∗ gmbFrz (T := T) γ (Qp.half 1) ∅)) := by
  haveI : ∀ (q : Qp) (w : W), Timeless (gmbWv (GF := GF) (S := S) (T := T) γ q w) :=
    fun _ _ => by unfold gmbWv; infer_instance
  iintro Frz Fa
  iunfold gmbFrz at Frz
  icases Frz with ⟨>Af, >⟨%w, W⟩, >%Hs, Recs⟩
  rcases multiset_choose_or_empty K with ⟨ex, hex⟩ | rfl
  · have hsp : (iprop([∗mset] e ∈ K, gmbFrzRec (T := T) (W := W) γ e.1) : IProp GF)
        ⊣⊢ iprop(gmbFrzRec (T := T) (W := W) γ ex.1
          ∗ [∗mset] e ∈ K \ ({ex} : LftQpMS), gmbFrzRec (T := T) (W := W) γ e.1) :=
      bigSepMS_delete hex
    rw [hsp.to_eq]
    icases Recs with ⟨Rec, -⟩
    imod (gmb_frz_rec_refute_a (T := T) (W := W) E γ ex.1 s hmask) $$ Rec Fa with F
    iexfalso
    iexact F
  · iclear Recs
    rw [frzSum_empty] at Hs
    subst Hs
    imodintro
    isplitl [Fa]
    · iexact Fa
    · isplitl []
      · ipureintro
        rfl
      · iapply gmb_frz_intro (S := S) (T := T) γ w $$ W Af

/-- `guarded_bor.gmb_frz_none_b` (a `Local Lemma`). -/
theorem gmb_frz_none_b (E : CoPset) (γ : GmbName) (q : Qp) (K : LftQpMS) (t : T)
    (hmask : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E) :
    ⊢ iprop((▷ gmbFrz (S := S) (T := T) γ q K) -∗ gmbB γ t
      ={E}=∗ (gmbB γ t ∗ ⌜K = ∅⌝ ∗ gmbFrz (S := S) (T := T) γ (Qp.half 1) ∅)) := by
  haveI : ∀ (q : Qp) (w : W), Timeless (gmbWv (GF := GF) (S := S) (T := T) γ q w) :=
    fun _ _ => by unfold gmbWv; infer_instance
  iintro Frz Fb
  iunfold gmbFrz at Frz
  icases Frz with ⟨>Af, >⟨%w, W⟩, >%Hs, Recs⟩
  rcases multiset_choose_or_empty K with ⟨ex, hex⟩ | rfl
  · have hsp : (iprop([∗mset] e ∈ K, gmbFrzRec (S := S) (T := T) (W := W) γ e.1) : IProp GF)
        ⊣⊢ iprop(gmbFrzRec (S := S) (T := T) (W := W) γ ex.1
          ∗ [∗mset] e ∈ K \ ({ex} : LftQpMS),
              gmbFrzRec (S := S) (T := T) (W := W) γ e.1) :=
      bigSepMS_delete hex
    rw [hsp.to_eq]
    icases Recs with ⟨Rec, -⟩
    imod (gmb_frz_rec_refute_b (S := S) (W := W) E γ ex.1 t hmask) $$ Rec Fb with F
    iexfalso
    iexact F
  · iclear Recs
    rw [frzSum_empty] at Hs
    subst Hs
    imodintro
    isplitl [Fb]
    · iexact Fb
    · isplitl []
      · ipureintro
        rfl
      · iapply gmb_frz_intro (S := S) (T := T) γ w $$ W Af

/-- `guarded_bor.gmb_frz_strip` (a `Local Lemma`). -/
theorem gmb_frz_strip (E : CoPset) (γ : GmbName) (q : Qp) :
    ⊢ iprop((▷ gmbFrz (S := S) (T := T) (W := W) γ q ∅)
      ={E}=∗ gmbFrz (S := S) (T := T) γ (Qp.half 1) ∅) := by
  haveI : ∀ (q : Qp) (w : W), Timeless (gmbWv (GF := GF) (S := S) (T := T) γ q w) :=
    fun _ _ => by unfold gmbWv; infer_instance
  iintro Frz
  iunfold gmbFrz at Frz
  icases Frz with ⟨>Af, >⟨%w, W⟩, >%Hs, -⟩
  rw [frzSum_empty] at Hs
  subst Hs
  imodintro
  iapply gmb_frz_intro (S := S) (T := T) γ w $$ W Af

/-- `guarded_bor.gmb_frz_set` (a `Local Lemma`).

Without freezes, the two halves of the witness can be updated. -/
theorem gmb_frz_set (γ : GmbName) (w1 w' : W) :
    ⊢ iprop(gmbWv (S := S) (T := T) γ (Qp.half 1) w1
      -∗ (gmbFrz (S := S) (T := T) γ (Qp.half 1) ∅
          ==∗ (gmbWv γ (Qp.half 1) w' ∗ gmbFrz (S := S) (T := T) γ (Qp.half 1) ∅))) := by
  iintro W1 Frz
  iunfold gmbFrz at Frz
  icases Frz with ⟨Af, ⟨%w2, W2⟩, -, -⟩
  imod (sep_of_wand₂ (gmb_wv_update (S := S) (T := T) γ w1 w2 w')) $$ [$W1 $W2]
    with ⟨N1, N2⟩
  imodintro
  isplitl [N1]
  · iexact N1
  · iapply gmb_frz_intro (S := S) (T := T) γ w' $$ N2 Af

/-! ### Opening the state invariant (Rocq `Local Lemma`s) -/

omit L in
/-- `guarded_bor.gmb_state_open` (a `Local Lemma`).

Open `guard_inv` (the state invariant) like an invariant.  Callers open `other_inv` first:
it is in `NllftUsr`, disjoint from the `NllftG ∪ NllftO` mask of the stored guard. -/
theorem gmb_state_open (E : CoPset) (γ : GmbName)
    (hmask : (↑NllftUsr2 : CoPset) ⊆ E) :
    ⊢ iprop((iprop(True) &&{(↑NllftUsr2 : CoPset)}&&> gmbStateInv ce γ)
      ={E, E \ (↑NllftUsr2 : CoPset)}=∗ (∃ sa : GmbSState S T, ∃ tb : GmbTState S T,
        ∃ w : W, gmbAuth γ sa tb ∗ gmbWv γ (Qp.half 1) w ∗ gmbStateBody ce sa tb w
          ∗ (∀ sa' : GmbSState S T, ∀ tb' : GmbTState S T, ∀ w' : W,
              (gmbAuth γ sa' tb' ∗ gmbWv γ (Qp.half 1) w' ∗ gmbStateBody ce sa' tb' w'
                ={E \ (↑NllftUsr2 : CoPset), E}=∗ (iprop(True) : IProp GF))))) := by
  iintro #G
  ihave Tr : (iprop(True) : IProp GF) $$ []
  · itrivial
  · imod (guards_open (iprop(True) : IProp GF) (gmbStateInv ce γ) E
        (↑NllftUsr2 : CoPset) hmask) $$ G Tr with ⟨I, Hcl⟩
    iunfold gmbStateInv at I
    icases I with ⟨%x, Auth, W, Body⟩
    imodintro
    iexists x.1.1
    iexists x.1.2
    iexists x.2
    isplitl [Auth]
    · iexact Auth
    · isplitl [W]
      · iexact W
      · isplitl [Body]
        · iexact Body
        · iintro %sa' %tb' %w' ⟨A2, W2, B2⟩
          iapply Hcl
          iunfold gmbStateInv
          iexists ((sa', tb'), w')
          isplitl [A2]
          · iexact A2
          · isplitl [W2]
            · iexact W2
            · iexact B2

omit [GmbG GF S T W] in
/-- `guarded_bor.gmb_payload_force` (a `Local Lemma`).

Forcing the payload of a pending lend, with the bytes mask: the credits strip the laters
of the payload (one of them is kept for the deposit of the residue). -/
theorem gmb_payload_force (E : CoPset) (n : Nat) (γ : GmbName) (s : S) (κ : Lft)
    (R : T → IProp GF) (hmask : γ.gmb_bmask ⊆ E) :
    ⊢ iprop((▷ gmbPayloadN ce (2 + n) γ s κ R)
      ={E}=∗ (£ n ∗ (∃ t : T, gmbC ce s t ∗ R t))) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  have hsplit : (iprop(£ (2 + n)) : IProp GF) ⊣⊢ iprop(£ 1 ∗ £ 1 ∗ £ n) := by
    rw [show 2 + n = 1 + (1 + n) by omega]
    exact lc_split.trans (sep_congr_right lc_split)
  iintro P
  iunfold gmbPayloadN at P
  icases P with ⟨%Q, HQ, Law, Dead, >Lc⟩
  icases hsplit.mp $$ Lc with ⟨L1, L2, L3⟩
  ihave QL : iprop(▷ ((▷ Q)
      ∗ (Q -∗ (gmbBdead κ ={γ.gmb_bmask}=∗ (∃ t : T, gmbC ce s t ∗ R t)))
      ∗ gmbBdead κ)) $$ [HQ Law Dead]
  · inext
    iframe
  · imod (lc_fupd_elim_later (PROP := IProp GF) (E := E)) $$ L1 QL
      with ⟨HQ2, Law2, Dead2⟩
    imod (lc_fupd_elim_later (PROP := IProp GF) (E := E)) $$ L2 HQ2 with HQ3
    ihave Res : iprop(|={γ.gmb_bmask}=> (∃ t : T, gmbC ce s t ∗ R t)) $$ [Law2 HQ3 Dead2]
    · iapply Law2 $$ HQ3 Dead2
    · imod (fupd_mask_mono (PROP := IProp GF) (E1 := γ.gmb_bmask) (E2 := E) hmask) $$ Res
        with Res2
      imodintro
      isplitl [L3]
      · iexact L3
      · iexact Res2

omit [GmbG GF S T W] in
/-- `guarded_bor.gmb_payload_credit` (a `Local Lemma`).  One of the credits of a payload. -/
theorem gmb_payload_credit (E : CoPset) (n : Nat) (γ : GmbName) (s : S) (κ : Lft)
    (R : T → IProp GF) :
    ⊢ iprop((▷ gmbPayloadN ce (1 + n) γ s κ R)
      ={E}=∗ (£ 1 ∗ (▷ gmbPayloadN ce n γ s κ R))) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  iintro P
  iunfold gmbPayloadN at P
  icases P with ⟨%Q, HQ, Law, Dead, >Lc⟩
  icases (lc_split (PROP := IProp GF) (n := 1) (m := n)).mp $$ Lc with ⟨L1, L2⟩
  imodintro
  isplitl [L1]
  · iexact L1
  · unfold gmbPayloadN
    iexists Q
    iframe

/-- `guarded_bor.gmb_settle_finish` (a `Local Lemma`).

The end of a settlement: the state goes from `GmbPend` to `GmbIn t`.  The caller holds the
`b` fragment of the pending state and the forced contents. -/
theorem gmb_settle_finish [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName)
    (s : S) (κ : Lft) (γc γp : GName) (t : T)
    (hmask : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ xaFrag γ.gmb_b_name (GmbPend (T := T) s κ γc γp)
      -∗ gmbC ce s t ={E}=∗ (gmbTok (GF := GF) γp ∗ gmbB γ t)) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  haveI : ∀ (γt : GName), Timeless (gmbTok (GF := GF) (S := S) (T := T) (W := W) γt) :=
    fun _ => by unfold gmbTok; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans Iris.Std.LawfulSet.union_subset_left hmask
  have hsub2 : (↑NllftUsr2 : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_right hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftUsr2)
  iintro #GI F C
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, -, -⟩
  iunfold gmbC at C
  icases C with ⟨%w', C⟩
  imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I with ⟨Inv, Hcl⟩
  iunfold gmbOtherInv at Inv
  icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, Other, Frz, >%Hok⟩
  iunfold gmbAuth at Auth2
  icases Auth2 with ⟨A2, B2⟩
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_frag_agree
      (X := GmbTState S T) γ.gmb_b_name tb2 (GmbPend (T := T) s κ γc γp))))
    $$ [$B2 $F] with ⟨%htb, B2, F⟩
  subst htb
  rcases Hok with rfl | ⟨s0, t0, -, hbad⟩
  case _ =>
    iunfold gmbOtherBody at Other
    dsimp only
    icases Other with ⟨>Tp, -⟩
    imod (gmb_frz_strip (S := S) (T := T) (W := W) _ γ q) $$ Frz with Frz2
    imod (gmb_state_open ce _ γ hsub2) $$ GS with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
    iunfold gmbAuth at Auth1
    icases Auth1 with ⟨A1, B1⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbSState S T) γ.gmb_a_name sa sa2))) $$ [$A1 $A2] with ⟨%hsa, A1, A2⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbTState S T) γ.gmb_b_name tb (GmbPend (T := T) s κ γc γp))))
      $$ [$B1 $B2] with ⟨%htb2, B1, B2⟩
    subst hsa
    subst htb2
    rcases sa with s0 | tm | -
    case GmbHere =>
      iunfold gmbStateBody at Body
      dsimp only
      icases Body with %hs0
      subst hs0
      ihave Upd : iprop(xaFrag (GF := GF) γ.gmb_b_name (GmbPend (T := T) s0 κ γc γp)
          ==∗ (xaHalf γ.gmb_b_name (GmbIn (S := S) t)
            ∗ xaHalf γ.gmb_b_name (GmbIn (S := S) t)
            ∗ xaFrag γ.gmb_b_name (GmbIn (S := S) t))) $$ [B1 B2]
      · iapply xa_update (X := GmbTState S T) γ.gmb_b_name (GmbPend (T := T) s0 κ γc γp)
          (GmbIn (S := S) t) $$ B1 B2
      · imod Upd $$ F with ⟨B1n, B2n, Fb⟩
        imod (sep_of_wand₂ (gmb_frz_set (S := S) (T := T) γ w w')) $$ [$W1 $Frz2]
          with ⟨W1n, Frz3⟩
        ihave Cl := Hcl2 $$ %(GmbHere (T := T) s0) %(GmbIn (S := S) t) %w'
        imod Cl $$ [A1 B1n W1n C] with -
        · unfold gmbAuth gmbStateBody
          dsimp only
          isplitl [A1 B1n]
          · isplitl [A1]
            · iexact A1
            · iexact B1n
          · isplitl [W1n]
            · iexact W1n
            · iexact C
        · ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2 B2n Frz3]
          · unfold gmbOtherInv
            iexists (GmbHere (T := T) s0)
            iexists (GmbIn (S := S) t)
            iexists (Qp.half 1)
            iexists (∅ : LftQpMS)
            unfold gmbAuth gmbOtherBody
            dsimp only
            isplitl [A2 B2n]
            · isplitl [A2]
              · iexact A2
              · iexact B2n
            · isplitl []
              · itrivial
              · isplitl [Frz3]
                · iexact Frz3
                · ipureintro
                  exact Or.inl rfl
          · imod Hcl $$ Oth with -
            imodintro
            unfold gmbB
            isplitl [Tp]
            · iexact Tp
            · iexact Fb
    case GmbMoving =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
    case GmbDestroyed =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
  case _ => exact absurd hbad (by intro h; cases h)

/-! ### (L0) Create -/

/-- `guarded_bor.gmb_create_key`.

Create, with a bytes mask `EB` for the settle laws of lazy lends, and the key of the `a`
side in its a-store chosen among the infinitely many keys satisfying `I`. -/
theorem gmb_create_key [∀ s t w, Timeless (ce s t w)] (E EB : CoPset) (I : GName → Prop)
    (s : S) (t : T) (hEB : EB ## (↑gmbN : CoPset)) (hI : PredInfinite I) :
    ⊢ iprop(gmbC ce s t ={E}=∗ (∃ γ : GmbName,
      ⌜γ.gmb_bmask = EB ∧ I γ.gmb_a_name⌝ ∗ gmbInv ce γ ∗ gmbA γ s ∗ gmbB γ t)) := by
  iintro C
  iunfold gmbC at C
  icases C with ⟨%w, C⟩
  imod (xa_alloc (X := GmbSState S T) I (GmbHere (T := T) s) hI)
    with ⟨%γa, %hIa, A1, A2, Fa⟩
  imod (xa_alloc (X := GmbTState S T) (fun _ => True) (GmbIn (S := S) t)
    PredInfinite.true) with ⟨%γb, -, B1, B2, Fb⟩
  imod (gmb_tok_alloc (S := S) (T := T) (W := W)) with ⟨%γk, K⟩
  imod (Iris.iOwn_alloc (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W)))
    (DFracAgree.Frac.mk 1 (DiscreteO.mk w))
    (DFracAgree.mk_valid.mpr Iris.DFrac.valid_own_one)) with ⟨%γw, Wv⟩
  imod (Iris.iOwn_alloc (F := AuthCF LftQpRa)
    (Iris.Auth.auth (DFrac.own 1) (Iris.LeibnizMultiSet.ofSet (∅ : LftQpMS)))
    (Iris.Auth.auth_valid.mpr ORA.unit_valid)) with ⟨%γf, Af⟩
  have hsplit0 := gmb_wv_split (GF := GF) (S := S) (T := T)
    (⟨γa, γb, γk, γw, γf, EB⟩ : GmbName) (Qp.half 1) (Qp.half 1) w
  rw [Qp.half_add_half 1] at hsplit0
  have hsplit : (iOwn (F := constOF (DFracAgree.DFracAgreeR (DiscreteO W))) γw
      (DFracAgree.Frac.mk 1 (DiscreteO.mk w)) : IProp GF)
      ⊣⊢ iprop(gmbWv (⟨γa, γb, γk, γw, γf, EB⟩ : GmbName) (Qp.half 1) w
        ∗ gmbWv (⟨γa, γb, γk, γw, γf, EB⟩ : GmbName) (Qp.half 1) w) := hsplit0
  icases hsplit.mp $$ Wv with ⟨W1, W2⟩
  ihave St : iprop(▷ gmbStateInv ce ⟨γa, γb, γk, γw, γf, EB⟩) $$ [A1 B1 W1 C]
  · unfold gmbStateInv
    iexists ((GmbHere (T := T) s, GmbIn (S := S) t), w)
    unfold gmbAuth gmbStateBody
    dsimp only
    isplitl [A1 B1]
    · isplitl [A1]
      · iexact A1
      · iexact B1
    · isplitl [W1]
      · iexact W1
      · iexact C
  · imod (guards_alloc E NllftUsr2 (gmbStateInv ce ⟨γa, γb, γk, γw, γf, EB⟩)) $$ St
      with #G
    ihave #G' : iprop(iprop(True)
        &&{(↑NllftUsr2 : CoPset)}&&> gmbStateInv ce ⟨γa, γb, γk, γw, γf, EB⟩) $$ [G]
    · iapply guards_remove_later_rhs (iprop(True) : IProp GF)
        (gmbStateInv ce ⟨γa, γb, γk, γw, γf, EB⟩) (↑NllftUsr2 : CoPset)
      iexact G
    · ihave Oth : iprop(▷ gmbOtherInv ce ⟨γa, γb, γk, γw, γf, EB⟩) $$ [A2 B2 W2 Af]
      · unfold gmbOtherInv
        iexists (GmbHere (T := T) s)
        iexists (GmbIn (S := S) t)
        iexists (Qp.half 1)
        iexists (∅ : LftQpMS)
        unfold gmbAuth gmbOtherBody
        dsimp only
        isplitl [A2 B2]
        · isplitl [A2]
          · iexact A2
          · iexact B2
        · isplitl []
          · itrivial
          · isplitl [W2 Af]
            · iapply gmb_frz_intro (S := S) (T := T) ⟨γa, γb, γk, γw, γf, EB⟩ w $$ W2 Af
            · ipureintro
              exact Or.inl rfl
      · imod (Iris.inv_alloc NllftUsr E
            (gmbOtherInv ce (⟨γa, γb, γk, γw, γf, EB⟩ : GmbName))) $$ Oth with #Inv
        ihave Lk : iprop(▷ gmbTok (GF := GF) (S := S) (T := T) (W := W) γk) $$ [K]
        · inext
          iexact K
        · imod (Iris.inv_alloc gmbLN E
              (gmbTok (GF := GF) (S := S) (T := T) (W := W) γk)) $$ Lk with #Lock
          imodintro
          iexists (⟨γa, γb, γk, γw, γf, EB⟩ : GmbName)
          unfold gmbInv gmbA gmbB
          dsimp only
          isplitl []
          · ipureintro
            exact ⟨rfl, hIa⟩
          · isplitl []
            · isplitl []
              · iexact G'
              · isplitl []
                · iexact Inv
                · isplitl []
                  · iexact Lock
                  · ipureintro
                    exact hEB
            · isplitl [Fa]
              · iexact Fa
              · iexact Fb

/-- `guarded_bor.gmb_create_mask`. -/
theorem gmb_create_mask [∀ s t w, Timeless (ce s t w)] (E EB : CoPset) (s : S) (t : T)
    (hEB : EB ## (↑gmbN : CoPset)) :
    ⊢ iprop(gmbC ce s t ={E}=∗ (∃ γ : GmbName,
      ⌜γ.gmb_bmask = EB⌝ ∗ gmbInv ce γ ∗ gmbA γ s ∗ gmbB γ t)) := by
  iintro C
  imod (gmb_create_key ce E EB (fun _ : GName => True) s t hEB PredInfinite.true) $$ C
    with ⟨%γ, %⟨hb, -⟩, GI, Fa, Fb⟩
  imodintro
  iexists γ
  isplitl []
  · ipureintro
    exact hb
  · iframe

/-- `guarded_bor.gmb_create`.  (L0) Create (with the empty bytes mask). -/
theorem gmb_create [∀ s t w, Timeless (ce s t w)] (E : CoPset) (s : S) (t : T) :
    ⊢ iprop(gmbC ce s t ={E}=∗ (∃ γ : GmbName,
      ⌜γ.gmb_bmask = (∅ : CoPset)⌝ ∗ gmbInv ce γ ∗ gmbA γ s ∗ gmbB γ t)) := by
  exact gmb_create_mask ce E ∅ s t Iris.Std.LawfulSet.disjoint_empty_left

/-- `guarded_bor.gmb_destroy`.

(L0) Destroy.  The instance moves to its terminal state. -/
theorem gmb_destroy [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName) (s : S)
    (t : T) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ gmbA γ s -∗ gmbB γ t ={E}=∗ gmbC ce s t) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans nllftUsr_sub_nllft hmask
  have hsub2 : (↑NllftUsr2 : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans nllftUsr2_sub_nllft hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftUsr2)
  have hsubGO : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans nllftGO_sub_nllft hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftGO)
  iintro #GI Fa Fb
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, -, -⟩
  imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I with ⟨Inv, Hcl⟩
  iunfold gmbOtherInv at Inv
  icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, -, Frz, >-⟩
  iunfold gmbAuth at Auth2
  icases Auth2 with ⟨A2, B2⟩
  imod (gmb_frz_none_a (T := T) _ γ q K s hsubGO) $$ Frz Fa with ⟨Fa, %hK, Frz2⟩
  subst hK
  imod (gmb_state_open ce _ γ hsub2) $$ GS with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
  iunfold gmbAuth at Auth1
  icases Auth1 with ⟨A1, B1⟩
  iunfold gmbA at Fa
  iunfold gmbB at Fb
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_frag_agree
      (X := GmbSState S T) γ.gmb_a_name sa (GmbHere (T := T) s))))
    $$ [$A1 $Fa] with ⟨%hsa, A1, Fa⟩
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_frag_agree
      (X := GmbTState S T) γ.gmb_b_name tb (GmbIn (S := S) t))))
    $$ [$B1 $Fb] with ⟨%htb, B1, Fb⟩
  subst hsa
  subst htb
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
      (X := GmbSState S T) γ.gmb_a_name (GmbHere (T := T) s) sa2)))
    $$ [$A1 $A2] with ⟨%hsa2, A1, A2⟩
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
      (X := GmbTState S T) γ.gmb_b_name (GmbIn (S := S) t) tb2)))
    $$ [$B1 $B2] with ⟨%htb2, B1, B2⟩
  subst hsa2
  subst htb2
  ihave UpdA : iprop(xaFrag (GF := GF) γ.gmb_a_name (GmbHere (T := T) s)
      ==∗ (xaHalf γ.gmb_a_name (GmbDestroyed (S := S) (T := T))
        ∗ xaHalf γ.gmb_a_name (GmbDestroyed (S := S) (T := T))
        ∗ xaFrag γ.gmb_a_name (GmbDestroyed (S := S) (T := T)))) $$ [A1 A2]
  · iapply xa_update (X := GmbSState S T) γ.gmb_a_name (GmbHere (T := T) s)
      (GmbDestroyed (S := S) (T := T)) $$ A1 A2
  · imod UpdA $$ Fa with ⟨A1n, A2n, -⟩
    ihave UpdB : iprop(xaFrag (GF := GF) γ.gmb_b_name (GmbIn (S := S) t)
        ==∗ (xaHalf γ.gmb_b_name (GmbGone (S := S) (T := T))
          ∗ xaHalf γ.gmb_b_name (GmbGone (S := S) (T := T))
          ∗ xaFrag γ.gmb_b_name (GmbGone (S := S) (T := T)))) $$ [B1 B2]
    · iapply xa_update (X := GmbTState S T) γ.gmb_b_name (GmbIn (S := S) t)
        (GmbGone (S := S) (T := T)) $$ B1 B2
    · imod UpdB $$ Fb with ⟨B1n, B2n, -⟩
      ihave Cl := Hcl2 $$ %(GmbDestroyed (S := S) (T := T)) %(GmbGone (S := S) (T := T)) %w
      imod Cl $$ [A1n B1n W1] with -
      · unfold gmbAuth gmbStateBody
        dsimp only
        isplitl [A1n B1n]
        · isplitl [A1n]
          · iexact A1n
          · iexact B1n
        · isplitl [W1]
          · iexact W1
          · itrivial
      · ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2n B2n Frz2]
        · unfold gmbOtherInv
          iexists (GmbDestroyed (S := S) (T := T))
          iexists (GmbGone (S := S) (T := T))
          iexists (Qp.half 1)
          iexists (∅ : LftQpMS)
          unfold gmbAuth gmbOtherBody
          dsimp only
          isplitl [A2n B2n]
          · isplitl [A2n]
            · iexact A2n
            · iexact B2n
          · isplitl []
            · itrivial
            · isplitl [Frz2]
              · iexact Frz2
              · ipureintro
                exact Or.inl rfl
        · imod Hcl $$ Oth with -
          imodintro
          unfold gmbC gmbStateBody
          dsimp only
          iexists w
          iexact Body

/-! ### (L1) Exchange (move) -/

omit L in
/-- `guarded_bor.gmb_move_in` (a `Local Lemma`).

The move from the idle state `GmbIn t`: inside `other_inv` (whose half is `GmbIn t`). -/
theorem gmb_move_in [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName) (s : S)
    (t : T) (hmask : (↑NllftUsr2 : CoPset) ⊆ E) :
    ⊢ iprop((iprop(True) &&{(↑NllftUsr2 : CoPset)}&&> gmbStateInv ce γ)
      -∗ xaHalf γ.gmb_a_name (GmbHere (T := T) s)
      -∗ xaHalf γ.gmb_b_name (GmbIn (S := S) t)
      -∗ gmbA γ s ={E}=∗ (xaHalf (GF := GF) γ.gmb_a_name (GmbMoving (S := S) t)
          ∗ xaHalf γ.gmb_b_name (GmbIn (S := S) t) ∗ gmbMoving γ t ∗ gmbC ce s t)) := by
  iintro #G A2 B2 Fa
  iunfold gmbA at Fa
  imod (gmb_state_open ce E γ hmask) $$ G with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
  ihave Auth2 : gmbAuth (W := W) γ (GmbHere (T := T) s) (GmbIn (S := S) t) $$ [A2 B2]
  · unfold gmbAuth
    isplitl [A2]
    · iexact A2
    · iexact B2
  · icases (BI.persistent_entails_right
        (sep_of_wand₂ (gmb_auth_agree (W := W) γ sa tb
          (GmbHere (T := T) s) (GmbIn (S := S) t))))
      $$ [$Auth1 $Auth2] with ⟨%hag, Auth1, Auth2⟩
    obtain ⟨rfl, rfl⟩ := hag
    iunfold gmbAuth at Auth1 Auth2
    icases Auth1 with ⟨A1, B1⟩
    icases Auth2 with ⟨A2, B2⟩
    ihave Upd : iprop(xaFrag (GF := GF) γ.gmb_a_name (GmbHere (T := T) s)
        ==∗ (xaHalf γ.gmb_a_name (GmbMoving (S := S) t)
          ∗ xaHalf γ.gmb_a_name (GmbMoving (S := S) t)
          ∗ xaFrag γ.gmb_a_name (GmbMoving (S := S) t))) $$ [A1 A2]
    · iapply xa_update (X := GmbSState S T) γ.gmb_a_name (GmbHere (T := T) s)
        (GmbMoving (S := S) t) $$ A1 A2
    · imod Upd $$ Fa with ⟨A1n, A2n, Fout⟩
      ihave Cl := Hcl2 $$ %(GmbMoving (S := S) t) %(GmbIn (S := S) t) %w
      imod Cl $$ [A1n B1 W1] with -
      · unfold gmbAuth gmbStateBody
        dsimp only
        isplitl [A1n B1]
        · isplitl [A1n]
          · iexact A1n
          · iexact B1
        · isplitl [W1]
          · iexact W1
          · ipureintro
            rfl
      · imodintro
        unfold gmbMoving gmbC gmbStateBody
        dsimp only
        isplitl [A2n]
        · iexact A2n
        · isplitl [B2]
          · iexact B2
          · isplitl [Fout]
            · iexact Fout
            · iexists w
              iexact Body

/-- `guarded_bor.gmb_move_back` (a `Local Lemma`).

The way back of a move: the contents at `t` are put back at `s'`, with a new witness. -/
theorem gmb_move_back [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName) (t : T)
    (s' : S) (hmask : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ gmbMoving γ t -∗ gmbC ce s' t ={E}=∗ gmbA γ s') := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans Iris.Std.LawfulSet.union_subset_left hmask
  have hsub2 : (↑NllftUsr2 : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_right hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftUsr2)
  iintro #GI Fout C
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, -, -⟩
  iunfold gmbC at C
  icases C with ⟨%w', C⟩
  iunfold gmbMoving at Fout
  imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I with ⟨Inv, Hcl⟩
  iunfold gmbOtherInv at Inv
  icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, -, Frz, >%Hok⟩
  iunfold gmbAuth at Auth2
  icases Auth2 with ⟨A2, B2⟩
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_frag_agree
      (X := GmbSState S T) γ.gmb_a_name sa2 (GmbMoving (S := S) t))))
    $$ [$A2 $Fout] with ⟨%hsa, A2, Fout⟩
  subst hsa
  rcases Hok with rfl | ⟨s0, t0, hbad, -⟩
  case _ =>
    imod (gmb_frz_strip (S := S) (T := T) (W := W) _ γ q) $$ Frz with Frz2
    imod (gmb_state_open ce _ γ hsub2) $$ GS with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
    iunfold gmbAuth at Auth1
    icases Auth1 with ⟨A1, B1⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbSState S T) γ.gmb_a_name sa (GmbMoving (S := S) t))))
      $$ [$A1 $A2] with ⟨%hsa, A1, A2⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbTState S T) γ.gmb_b_name tb tb2))) $$ [$B1 $B2] with ⟨%htb2, B1, B2⟩
    subst hsa
    subst htb2
    rcases tb with t0 | ⟨s1, κ1, lz1⟩ | ⟨s1, κ1, γc1, γp1⟩ | -
    case GmbIn =>
      iunfold gmbStateBody at Body
      dsimp only
      icases Body with %ht0
      subst ht0
      ihave Upd : iprop(xaFrag (GF := GF) γ.gmb_a_name (GmbMoving (S := S) t)
          ==∗ (xaHalf γ.gmb_a_name (GmbHere (T := T) s')
            ∗ xaHalf γ.gmb_a_name (GmbHere (T := T) s')
            ∗ xaFrag γ.gmb_a_name (GmbHere (T := T) s'))) $$ [A1 A2]
      · iapply xa_update (X := GmbSState S T) γ.gmb_a_name (GmbMoving (S := S) t)
          (GmbHere (T := T) s') $$ A1 A2
      · imod Upd $$ Fout with ⟨A1n, A2n, Fa⟩
        imod (sep_of_wand₂ (gmb_frz_set (S := S) (T := T) γ w w')) $$ [$W1 $Frz2]
          with ⟨W1n, Frz3⟩
        ihave Cl := Hcl2 $$ %(GmbHere (T := T) s') %(GmbIn (S := S) t) %w'
        imod Cl $$ [A1n B1 W1n C] with -
        · unfold gmbAuth gmbStateBody
          dsimp only
          isplitl [A1n B1]
          · isplitl [A1n]
            · iexact A1n
            · iexact B1
          · isplitl [W1n]
            · iexact W1n
            · iexact C
        · ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2n B2 Frz3]
          · unfold gmbOtherInv
            iexists (GmbHere (T := T) s')
            iexists (GmbIn (S := S) t)
            iexists (Qp.half 1)
            iexists (∅ : LftQpMS)
            unfold gmbAuth gmbOtherBody
            dsimp only
            isplitl [A2n B2]
            · isplitl [A2n]
              · iexact A2n
              · iexact B2
            · isplitl []
              · itrivial
              · isplitl [Frz3]
                · iexact Frz3
                · ipureintro
                  exact Or.inl rfl
          · imod Hcl $$ Oth with -
            imodintro
            unfold gmbA
            iexact Fa
    case GmbOut =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
    case GmbPend =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
    case GmbGone =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
  case _ => exact absurd hbad (by intro h; cases h)

/-- `guarded_bor.gmb_move_tok`.

(L1) Exchange (move), with the token of the move in progress.  The mover gets the contents
at the current `t` and the token `gmbMoving γ t`, and must put back contents at the same
`t`, at any placement `s'`, with the token.  No credits are needed: in the lent-out (or
frozen) state, the credits for the refutation of the state were prepaid by the lend (or
the freeze).  A pending lazy lend is settled first. -/
theorem gmb_move_tok [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName) (s : S)
    (hmask : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ gmbA γ s ={E}=∗ (∃ t : T, gmbC ce s t ∗ gmbMoving γ t
      ∗ (∀ s' : S, gmbMoving γ t -∗ gmbC ce s' t ={E}=∗ gmbA γ s'))) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited (T → IProp GF) := ⟨fun _ => iprop(emp)⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  haveI htok : ∀ (γt : GName),
      Timeless (gmbTok (GF := GF) (S := S) (T := T) (W := W) γt) :=
    fun _ => by unfold gmbTok; infer_instance
  haveI hfrb : ∀ (x : GmbTState S T), Timeless (xaFrag (GF := GF) γ.gmb_b_name x) :=
    fun _ => by unfold xaFrag; infer_instance
  -- mask arithmetic
  have hNllftE : (↑Nllft : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_left Iris.Std.LawfulSet.union_subset_left) hmask
  have hgmbNE : (↑gmbN : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_right Iris.Std.LawfulSet.union_subset_left) hmask
  have hbmaskE : γ.gmb_bmask ⊆ E :=
    Iris.Std.LawfulSet.subset_trans Iris.Std.LawfulSet.union_subset_right hmask
  have hLsub : (↑gmbLN : CoPset) ⊆ (↑gmbN : CoPset) := nclose_subseteq gmbN "lock"
  have hCsub : (↑gmbCN : CoPset) ⊆ (↑gmbN : CoPset) := nclose_subseteq gmbN "claim"
  have hgmbN_nllft : (↑gmbN : CoPset) ## (↑Nllft : CoPset) :=
    ndot_ne_disjoint nroot (show ("gmb" : String) ≠ "leaf_lifetime_logic" by decide)
  have hNllft_L : (↑Nllft : CoPset) ## (↑gmbLN : CoPset) :=
    Iris.Std.LawfulSet.disjoint_subset_right hLsub
      (Iris.Std.LawfulSet.disjoint_symm hgmbN_nllft)
  have hNllft_C : (↑Nllft : CoPset) ## (↑gmbCN : CoPset) :=
    Iris.Std.LawfulSet.disjoint_subset_right hCsub
      (Iris.Std.LawfulSet.disjoint_symm hgmbN_nllft)
  have hUU2sub : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ (↑Nllft : CoPset) := by
    intro x hx
    rcases Iris.Std.LawfulSet.mem_union.mp hx with h | h
    · exact nllftUsr_sub_nllft x h
    · exact nllftUsr2_sub_nllft x h
  have hLE : (↑gmbLN : CoPset) ⊆ E := Iris.Std.LawfulSet.subset_trans hLsub hgmbNE
  have hUU2E : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans hUU2sub hNllftE
  have hUsrL : (↑NllftUsr : CoPset) ⊆ E \ (↑gmbLN : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans nllftUsr_sub_nllft hNllftE)
      (Iris.Std.LawfulSet.disjoint_subset_left nllftUsr_sub_nllft hNllft_L)
  have hUU2L : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ E \ (↑gmbLN : CoPset) :=
    subset_diff_of hUU2E (Iris.Std.LawfulSet.disjoint_subset_left hUU2sub hNllft_L)
  have hLC : (↑gmbLN : CoPset) ## (↑gmbCN : CoPset) :=
    ndot_ne_disjoint gmbN (show ("lock" : String) ≠ "claim" by decide)
  have hCL : (↑gmbCN : CoPset) ⊆ E \ (↑gmbLN : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans hCsub hgmbNE)
      (Iris.Std.LawfulSet.disjoint_symm hLC)
  have hUsr2LU : (↑NllftUsr2 : CoPset)
      ⊆ (E \ (↑gmbLN : CoPset)) \ (↑NllftUsr : CoPset) :=
    subset_diff_of (subset_diff_of
      (Iris.Std.LawfulSet.subset_trans nllftUsr2_sub_nllft hNllftE)
      (Iris.Std.LawfulSet.disjoint_subset_left nllftUsr2_sub_nllft hNllft_L))
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftUsr2)
  have hGOLU : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset)
      ⊆ (E \ (↑gmbLN : CoPset)) \ (↑NllftUsr : CoPset) :=
    subset_diff_of (subset_diff_of
      (Iris.Std.LawfulSet.subset_trans nllftGO_sub_nllft hNllftE)
      (Iris.Std.LawfulSet.disjoint_subset_left nllftGO_sub_nllft hNllft_L))
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftGO)
  have hCLU : (↑gmbCN : CoPset) ⊆ (E \ (↑gmbLN : CoPset)) \ (↑NllftUsr : CoPset) :=
    subset_diff_of hCL (Iris.Std.LawfulSet.disjoint_subset_left hCsub
      (Iris.Std.LawfulSet.disjoint_subset_right nllftUsr_sub_nllft hgmbN_nllft))
  have hagA : ∀ (sa : GmbSState S T),
      iprop(xaHalf (GF := GF) γ.gmb_a_name sa ∗ gmbA (T := T) (W := W) γ s)
        ⊢ iprop(⌜sa = GmbHere (T := T) s⌝) := fun sa =>
    sep_of_wand₂ (xa_half_frag_agree (X := GmbSState S T) γ.gmb_a_name sa
      (GmbHere (T := T) s))
  iintro #GI Fa
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, #Lk, %HEB⟩
  have hbmaskL : γ.gmb_bmask ⊆ E \ (↑gmbLN : CoPset) :=
    subset_diff_of hbmaskE (Iris.Std.LawfulSet.disjoint_subset_right hLsub HEB)
  ihave #GIx : gmbInv ce γ $$ []
  · unfold gmbInv
    isplitl []
    · iexact GS
    · isplitl []
      · iexact I
      · isplitl []
        · iexact Lk
        · ipureintro
          exact HEB
  · imod (Iris.inv_acc (N := gmbLN)
      (P := gmbTok (GF := GF) (S := S) (T := T) (W := W) γ.gmb_k_name) hLE) $$ Lk
      with ⟨>K, HclL⟩
    imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hUsrL) $$ I
      with ⟨Inv, Hcl⟩
    iunfold gmbOtherInv at Inv
    icases Inv with ⟨%sa2, %tb2, %q, %Kf, >Auth2, Other, Frz, >%Hok⟩
    iunfold gmbAuth at Auth2
    icases Auth2 with ⟨A2, B2⟩
    icases (BI.persistent_entails_right (hagA sa2)) $$ [$A2 $Fa] with ⟨%hsa, A2, Fa⟩
    subst hsa
    rcases tb2 with t | ⟨s0, κ, lz⟩ | ⟨s0, κ, γc, γp⟩ | -
    case GmbIn =>
      iclear Other
      imod (gmb_frz_none_a (T := T) _ γ q Kf s hGOLU) $$ Frz Fa with ⟨Fa, %hK, Frz2⟩
      subst hK
      imod (gmb_move_in ce _ γ s t hUsr2LU) $$ GS A2 B2 Fa with ⟨A2n, B2n, Fout, C⟩
      ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2n B2n Frz2]
      · unfold gmbOtherInv
        iexists (GmbMoving (S := S) t)
        iexists (GmbIn (S := S) t)
        iexists (Qp.half 1)
        iexists (∅ : LftQpMS)
        unfold gmbAuth gmbOtherBody
        dsimp only
        isplitl [A2n B2n]
        · isplitl [A2n]
          · iexact A2n
          · iexact B2n
        · isplitl []
          · itrivial
          · isplitl [Frz2]
            · iexact Frz2
            · ipureintro
              exact Or.inl rfl
      · imod Hcl $$ Oth with -
        imod HclL $$ [K] with -
        · inext
          iexact K
        · imodintro
          iexists t
          isplitl [C]
          · iexact C
          · isplitl [Fout]
            · iexact Fout
            · iintro %s' Fout2 C2
              iapply gmb_move_back ce E γ t s' hUU2E $$ GIx Fout2 C2
    case GmbOut =>
      iunfold gmbOtherBody at Other
      dsimp only
      icases Other with ⟨>Tok, SGn, -⟩
      imod (later_exists_except0 (PROP := IProp GF)) $$ SGn with ⟨%n, SG, >Lc⟩
      icases (lc_split (PROP := IProp GF) (n := 1) (m := n)).mp $$ Lc with ⟨Lc1, Lc2⟩
      imod (lc_fupd_elim_later (PROP := IProp GF)) $$ Lc1 SG with #SG2
      imod (guards_open_later (specialOpen (GF := GF) κ) (gmbA (T := T) (W := W) γ s0)
          ((E \ (↑gmbLN : CoPset)) \ (↑NllftUsr : CoPset))
          ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) n hGOLU) $$ SG2 Tok with H
      imod (lc_fupd_add_laterN (PROP := IProp GF) n) $$ Lc2 H with ⟨Fa', -⟩
      iexfalso
      iapply gmb_a_excl (T := T) (W := W) γ s s0 $$ Fa Fa'
    case GmbPend =>
      iunfold gmbOtherBody at Other
      dsimp only
      icases Other with ⟨>Tp, >Lc1, CIx⟩
      imod (lc_fupd_elim_later (PROP := IProp GF)) $$ Lc1 CIx with ⟨%R, #CI⟩
      imod (Iris.inv_acc (N := gmbCN) (P := gmbClaimInv ce γ γc γp R) hCLU) $$ CI
        with ⟨CInv, HclC⟩
      iunfold gmbClaimInv at CInv
      icases CInv with (CIb | >K' | ⟨>Tp', -⟩ | ⟨>Tp', -⟩)
      · imod (later_exists_except0 (PROP := IProp GF)) $$ CIb with ⟨%s1, CIb1⟩
        imod (later_exists_except0 (PROP := IProp GF)) $$ CIb1 with ⟨%κ1, >F, P⟩
        icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_frag_agree
            (X := GmbTState S T) γ.gmb_b_name (GmbPend (T := T) s0 κ γc γp)
            (GmbPend (T := T) s1 κ1 γc γp)))) $$ [$B2 $F] with ⟨%heq, B2, F⟩
        injection heq with hs01 hk01 hgc0 hgp0
        subst hs01
        subst hk01
        have hpc : ⊢ iprop((▷ gmbPayload ce γ s0 κ R)
            ={((E \ (↑gmbLN : CoPset)) \ (↑NllftUsr : CoPset)) \ (↑gmbCN : CoPset)}=∗
              ((£ 1 : IProp GF) ∗ (▷ gmbPayloadN ce 3 γ s0 κ R))) :=
          gmb_payload_credit ce _ 3 γ s0 κ R
        imod hpc $$ P with ⟨Lc1b, P2⟩
        ihave CInv2 : iprop(▷ gmbClaimInv ce γ γc γp R) $$ [K]
        · unfold gmbClaimInv
          iright
          ileft
          iexact K
        · imod HclC $$ CInv2 with -
          ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2 B2 Tp Lc1b Frz]
          · unfold gmbOtherInv
            iexists (GmbHere (T := T) s)
            iexists (GmbPend (T := T) s0 κ γc γp)
            iexists q
            iexists Kf
            unfold gmbAuth gmbOtherBody
            dsimp only
            isplitl [A2 B2]
            · isplitl [A2]
              · iexact A2
              · iexact B2
            · isplitl [Tp Lc1b]
              · isplitl [Tp]
                · iexact Tp
                · isplitl [Lc1b]
                  · iexact Lc1b
                  · iexists R
                    iexact CI
              · isplitl [Frz]
                · iexact Frz
                · ipureintro
                  exact Hok
          · imod Hcl $$ Oth with -
            have hpf : ⊢ iprop((▷ gmbPayloadN ce 3 γ s0 κ R)
                ={E \ (↑gmbLN : CoPset)}=∗ ((£ 1 : IProp GF)
                  ∗ (∃ t : T, gmbC ce s0 t ∗ R t))) :=
              gmb_payload_force ce (E \ (↑gmbLN : CoPset)) 1 γ s0 κ R hbmaskL
            imod hpf $$ P2 with ⟨Lcx, %t, C, Res⟩
            imod (gmb_settle_finish ce (E \ (↑gmbLN : CoPset)) γ s0 κ γc γp t hUU2L)
              $$ GIx F C with ⟨Tp2, Fb⟩
            have hagBt : ∀ (tb : GmbTState S T),
                iprop(xaHalf (GF := GF) γ.gmb_b_name tb ∗ gmbB (S := S) (W := W) γ t)
                  ⊢ iprop(⌜tb = GmbIn (S := S) t⌝) := fun tb =>
              sep_of_wand₂ (xa_half_frag_agree (X := GmbTState S T) γ.gmb_b_name tb
                (GmbIn (S := S) t))
            imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hUsrL) $$ I
              with ⟨Inv2, Hcl2⟩
            iunfold gmbOtherInv at Inv2
            icases Inv2 with ⟨%sa3, %tb3, %q2, %Kf2, >Auth3, -, Frz3, >-⟩
            iunfold gmbAuth at Auth3
            icases Auth3 with ⟨A3, B3⟩
            icases (BI.persistent_entails_right (hagA sa3)) $$ [$A3 $Fa]
              with ⟨%hsa3, A3, Fa⟩
            icases (BI.persistent_entails_right (hagBt tb3)) $$ [$B3 $Fb]
              with ⟨%htb3, B3, Fb⟩
            subst hsa3
            subst htb3
            imod (gmb_frz_none_a (T := T) _ γ q2 Kf2 s hGOLU) $$ Frz3 Fa
              with ⟨Fa, %hK2, Frz4⟩
            subst hK2
            imod (gmb_move_in ce _ γ s t hUsr2LU) $$ GS A3 B3 Fa
              with ⟨A3n, B3n, Fout, C2⟩
            ihave Oth2 : iprop(▷ gmbOtherInv ce γ) $$ [A3n B3n Frz4]
            · unfold gmbOtherInv
              iexists (GmbMoving (S := S) t)
              iexists (GmbIn (S := S) t)
              iexists (Qp.half 1)
              iexists (∅ : LftQpMS)
              unfold gmbAuth gmbOtherBody
              dsimp only
              isplitl [A3n B3n]
              · isplitl [A3n]
                · iexact A3n
                · iexact B3n
              · isplitl []
                · itrivial
                · isplitl [Frz4]
                  · iexact Frz4
                  · ipureintro
                    exact Or.inl rfl
            · imod Hcl2 $$ Oth2 with -
              imod (Iris.inv_acc (N := gmbCN) (P := gmbClaimInv ce γ γc γp R) hCL) $$ CI
                with ⟨CInv3, HclC2⟩
              iunfold gmbClaimInv at CInv3
              icases CInv3 with (CIb2 | >K2 | ⟨>Tp', -⟩ | ⟨>Tp', -⟩)
              · imod (later_exists_except0 (PROP := IProp GF)) $$ CIb2 with ⟨%s2, CIb3⟩
                imod (later_exists_except0 (PROP := IProp GF)) $$ CIb3 with ⟨%κ2, >F2, -⟩
                iexfalso
                iunfold gmbB at Fb
                iapply xa_frag_excl (X := GmbTState S T) γ.gmb_b_name (GmbIn (S := S) t)
                  (GmbPend (T := T) s2 κ2 γc γp) $$ Fb F2
              · ihave CInv4 : iprop(▷ gmbClaimInv ce γ γc γp R) $$ [Tp2 Lcx Fb Res]
                · unfold gmbClaimInv
                  iright
                  iright
                  ileft
                  isplitl [Tp2]
                  · iexact Tp2
                  · isplitl [Lcx]
                    · iexact Lcx
                    · iexists t
                      isplitl [Fb]
                      · iexact Fb
                      · iexact Res
                · imod HclC2 $$ CInv4 with -
                  imod HclL $$ [K2] with -
                  · inext
                    iexact K2
                  · imodintro
                    iexists t
                    isplitl [C2]
                    · iexact C2
                    · isplitl [Fout]
                      · iexact Fout
                      · iintro %s' Fout2 C3
                        iapply gmb_move_back ce E γ t s' hUU2E $$ GIx Fout2 C3
              · iexfalso
                iapply gmb_tok_excl (S := S) (T := T) (W := W) γp $$ Tp2 Tp'
              · iexfalso
                iapply gmb_tok_excl (S := S) (T := T) (W := W) γp $$ Tp2 Tp'
      · iexfalso
        iapply gmb_tok_excl (S := S) (T := T) (W := W) γ.gmb_k_name $$ K K'
      · iexfalso
        iapply gmb_tok_excl (S := S) (T := T) (W := W) γp $$ Tp Tp'
      · iexfalso
        iapply gmb_tok_excl (S := S) (T := T) (W := W) γp $$ Tp Tp'
    case GmbGone =>
      imod (gmb_state_open ce _ γ hUsr2LU) $$ GS
        with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
      iunfold gmbAuth at Auth1
      icases Auth1 with ⟨A1, B1⟩
      icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
          (X := GmbSState S T) γ.gmb_a_name sa (GmbHere (T := T) s))))
        $$ [$A1 $A2] with ⟨%hsa, A1, A2⟩
      icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
          (X := GmbTState S T) γ.gmb_b_name tb (GmbGone (S := S) (T := T)))))
        $$ [$B1 $B2] with ⟨%htb, B1, B2⟩
      subst hsa
      subst htb
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body

/-- `guarded_bor.gmb_move`.  (L1) Exchange (move). -/
theorem gmb_move [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName) (s : S)
    (hmask : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ gmbA γ s ={E}=∗ (∃ t : T, gmbC ce s t
      ∗ (∀ s' : S, gmbC ce s' t ={E}=∗ gmbA γ s'))) := by
  iintro #GI Fa
  imod (gmb_move_tok ce E γ s hmask) $$ GI Fa with ⟨%t, C, Tok, Back⟩
  imodintro
  iexists t
  isplitl [C]
  · iexact C
  · iintro %s' C2
    ihave B := Back $$ %s'
    iapply B $$ Tok C2

/-- `guarded_bor.gmb_acc`.

Access by the owner of both the move right and the permission: the contents can be changed
(and moved), and the instance takes them back at the new placement and value. -/
theorem gmb_acc [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName) (s : S) (t : T)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ gmbA γ s -∗ gmbB γ t ={E}=∗ (gmbC ce s t
      ∗ (∀ s' : S, ∀ t' : T, gmbC ce s' t' ={E}=∗ (gmbA γ s' ∗ gmbB γ t')))) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans nllftUsr_sub_nllft hmask
  have hsub2 : (↑NllftUsr2 : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans nllftUsr2_sub_nllft hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftUsr2)
  have hsubGO : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans nllftGO_sub_nllft hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftGO)
  have hagA : ∀ (sa : GmbSState S T),
      iprop(xaHalf (GF := GF) γ.gmb_a_name sa ∗ gmbA (T := T) (W := W) γ s)
        ⊢ iprop(⌜sa = GmbHere (T := T) s⌝) := fun sa =>
    sep_of_wand₂ (xa_half_frag_agree (X := GmbSState S T) γ.gmb_a_name sa
      (GmbHere (T := T) s))
  have hagB : ∀ (tb : GmbTState S T),
      iprop(xaHalf (GF := GF) γ.gmb_b_name tb ∗ gmbB (S := S) (W := W) γ t)
        ⊢ iprop(⌜tb = GmbIn (S := S) t⌝) := fun tb =>
    sep_of_wand₂ (xa_half_frag_agree (X := GmbTState S T) γ.gmb_b_name tb
      (GmbIn (S := S) t))
  have hagM : ∀ (sa : GmbSState S T),
      iprop(xaHalf (GF := GF) γ.gmb_a_name sa ∗ gmbMoving (S := S) (W := W) γ t)
        ⊢ iprop(⌜sa = GmbMoving (S := S) t⌝) := fun sa =>
    sep_of_wand₂ (xa_half_frag_agree (X := GmbSState S T) γ.gmb_a_name sa
      (GmbMoving (S := S) t))
  iintro #GI Fa Fb
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, -, -⟩
  imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I with ⟨Inv, Hcl⟩
  iunfold gmbOtherInv at Inv
  icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, -, Frz, >-⟩
  iunfold gmbAuth at Auth2
  icases Auth2 with ⟨A2, B2⟩
  icases (BI.persistent_entails_right (hagA sa2)) $$ [$A2 $Fa] with ⟨%hsa, A2, Fa⟩
  icases (BI.persistent_entails_right (hagB tb2)) $$ [$B2 $Fb] with ⟨%htb, B2, Fb⟩
  subst hsa
  subst htb
  imod (gmb_frz_none_a (T := T) _ γ q K s hsubGO) $$ Frz Fa with ⟨Fa, %hK, Frz2⟩
  subst hK
  imod (gmb_move_in ce _ γ s t hsub2) $$ GS A2 B2 Fa with ⟨A2n, B2n, Fout, C⟩
  ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2n B2n Frz2]
  · unfold gmbOtherInv
    iexists (GmbMoving (S := S) t)
    iexists (GmbIn (S := S) t)
    iexists (Qp.half 1)
    iexists (∅ : LftQpMS)
    unfold gmbAuth gmbOtherBody
    dsimp only
    isplitl [A2n B2n]
    · isplitl [A2n]
      · iexact A2n
      · iexact B2n
    · isplitl []
      · itrivial
      · isplitl [Frz2]
        · iexact Frz2
        · ipureintro
          exact Or.inl rfl
  · imod Hcl $$ Oth with -
    imodintro
    isplitl [C]
    · iexact C
    · iintro %s' %t' C2
      iunfold gmbC at C2
      icases C2 with ⟨%w', C2⟩
      imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I
        with ⟨Inv2, Hcl'⟩
      iunfold gmbOtherInv at Inv2
      icases Inv2 with ⟨%sa3, %tb3, %q2, %K2, >Auth3, -, Frz3, >%Hok2⟩
      iunfold gmbAuth at Auth3
      icases Auth3 with ⟨A3, B3⟩
      icases (BI.persistent_entails_right (hagM sa3)) $$ [$A3 $Fout] with ⟨%hsa3, A3, Fout⟩
      icases (BI.persistent_entails_right (hagB tb3)) $$ [$B3 $Fb] with ⟨%htb3, B3, Fb⟩
      subst hsa3
      subst htb3
      rcases Hok2 with rfl | ⟨s0, t0, hbad, -⟩
      case _ =>
        imod (gmb_frz_strip (S := S) (T := T) (W := W) _ γ q2) $$ Frz3 with Frz4
        imod (gmb_state_open ce _ γ hsub2) $$ GS
          with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
        iunfold gmbAuth at Auth1
        icases Auth1 with ⟨A1, B1⟩
        icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
            (X := GmbSState S T) γ.gmb_a_name sa (GmbMoving (S := S) t))))
          $$ [$A1 $A3] with ⟨%hsa4, A1, A3⟩
        icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
            (X := GmbTState S T) γ.gmb_b_name tb (GmbIn (S := S) t))))
          $$ [$B1 $B3] with ⟨%htb4, B1, B3⟩
        subst hsa4
        subst htb4
        iclear Body
        ihave UpdA : iprop(xaFrag (GF := GF) γ.gmb_a_name (GmbMoving (S := S) t)
            ==∗ (xaHalf γ.gmb_a_name (GmbHere (T := T) s')
              ∗ xaHalf γ.gmb_a_name (GmbHere (T := T) s')
              ∗ xaFrag γ.gmb_a_name (GmbHere (T := T) s'))) $$ [A1 A3]
        · iapply xa_update (X := GmbSState S T) γ.gmb_a_name (GmbMoving (S := S) t)
            (GmbHere (T := T) s') $$ A1 A3
        · iunfold gmbMoving at Fout
          imod UpdA $$ Fout with ⟨A1n, A3n, Fa'⟩
          ihave UpdB : iprop(xaFrag (GF := GF) γ.gmb_b_name (GmbIn (S := S) t)
              ==∗ (xaHalf γ.gmb_b_name (GmbIn (S := S) t')
                ∗ xaHalf γ.gmb_b_name (GmbIn (S := S) t')
                ∗ xaFrag γ.gmb_b_name (GmbIn (S := S) t'))) $$ [B1 B3]
          · iapply xa_update (X := GmbTState S T) γ.gmb_b_name (GmbIn (S := S) t)
              (GmbIn (S := S) t') $$ B1 B3
          · iunfold gmbB at Fb
            imod UpdB $$ Fb with ⟨B1n, B3n, Fb'⟩
            imod (sep_of_wand₂ (gmb_frz_set (S := S) (T := T) γ w w')) $$ [$W1 $Frz4]
              with ⟨W1n, Frz5⟩
            ihave Cl := Hcl2 $$ %(GmbHere (T := T) s') %(GmbIn (S := S) t') %w'
            imod Cl $$ [A1n B1n W1n C2] with -
            · unfold gmbAuth gmbStateBody
              dsimp only
              isplitl [A1n B1n]
              · isplitl [A1n]
                · iexact A1n
                · iexact B1n
              · isplitl [W1n]
                · iexact W1n
                · iexact C2
            · ihave Oth2 : iprop(▷ gmbOtherInv ce γ) $$ [A3n B3n Frz5]
              · unfold gmbOtherInv
                iexists (GmbHere (T := T) s')
                iexists (GmbIn (S := S) t')
                iexists (Qp.half 1)
                iexists (∅ : LftQpMS)
                unfold gmbAuth gmbOtherBody
                dsimp only
                isplitl [A3n B3n]
                · isplitl [A3n]
                  · iexact A3n
                  · iexact B3n
                · isplitl []
                  · itrivial
                  · isplitl [Frz5]
                    · iexact Frz5
                    · ipureintro
                      exact Or.inl rfl
              · imod Hcl' $$ Oth2 with -
                imodintro
                unfold gmbA gmbB
                isplitl [Fa']
                · iexact Fa'
                · iexact Fb'
      case _ => exact absurd hbad (by intro h; cases h)

/-! ### (L2) Shared -/

omit L in
/-- `guarded_bor.gmb_share_state` (a `Local Lemma`).

The state, through guards of `gmbA γ s` and `gmbB γ t`: it is idle. -/
theorem gmb_share_state (G : IProp GF) (F : CoPset) (n : Nat) (γ : GmbName) (s : S)
    (t : T) (hmask : (↑NllftUsr2 : CoPset) ⊆ F) :
    ⊢ iprop((iprop(True) &&{(↑NllftUsr2 : CoPset)}&&> gmbStateInv ce γ)
      -∗ (G &&{F; n}&&> gmbA γ s) -∗ (G &&{F; n}&&> gmbB γ t)
      -∗ (G &&{F; n}&&> iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
            ((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
                ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
              ∗ ⌜x.1.2 = GmbIn t⌝))) := by
  have hGS : (iprop(iprop(True) &&{(↑NllftUsr2 : CoPset); 0}&&> gmbStateInv ce γ) : IProp GF)
      ⊢ iprop(G &&{F; n}&&> gmbStateInv ce γ) := by
    refine (guards_weaken_mask _ F _ _ 0 hmask).trans ?_
    refine .trans ?_ (lguards_weaken_later G (gmbStateInv ce γ) F 0 n (Nat.zero_le n))
    refine (emp_sep.mpr.trans (sep_mono_left (guards_true F G 0))).trans ?_
    exact sep_of_wand₂ (guards_transitive_right F G (iprop(True) : IProp GF)
      (gmbStateInv ce γ) 0)
  have hs1 : ∀ x : (GmbSState S T × GmbTState S T) × W,
      iprop(gmbA (T := T) (W := W) γ s ∧ (gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
        ∗ gmbStateBody ce x.1.1 x.1.2 x.2)) ⊢ iprop(⌜x.1.1 = GmbHere (T := T) s⌝) := by
    intro x
    refine .trans ?_
      (xa_frag_and_half (X := GmbSState S T) γ.gmb_a_name x.1.1 (GmbHere (T := T) s))
    refine BI.and_intro and_elim_l ?_
    refine and_elim_r.trans (sep_elim_left.trans ?_)
    unfold gmbAuth
    exact sep_elim_left
  have hs2 : ∀ x : (GmbSState S T × GmbTState S T) × W,
      iprop(gmbB (S := S) (W := W) γ t ∧ ((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
        ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere (T := T) s⌝))
        ⊢ iprop(⌜x.1.2 = GmbIn (S := S) t⌝) := by
    intro x
    refine .trans ?_
      (xa_frag_and_half (X := GmbTState S T) γ.gmb_b_name x.1.2 (GmbIn (S := S) t))
    refine BI.and_intro and_elim_l ?_
    refine and_elim_r.trans (sep_elim_left.trans (sep_elim_left.trans ?_))
    unfold gmbAuth
    exact sep_elim_right
  iintro #GI #Ga #Gb
  ihave #GS' : iprop(G &&{F; n}&&> gmbStateInv ce γ) $$ [GI]
  · iapply hGS
    iexact GI
  · iunfold gmbStateInv at GS'
    ihave #G1 : iprop(G &&{F; n}&&> iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
        (gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
          ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)) $$ [GS']
    · iapply guards_strengthen_exists G (gmbA (T := T) (W := W) γ s)
        (fun x : (GmbSState S T × GmbTState S T) × W =>
          iprop(⌜x.1.1 = GmbHere (T := T) s⌝))
        (fun x : (GmbSState S T × GmbTState S T) × W =>
          iprop(gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
            ∗ gmbStateBody ce x.1.1 x.1.2 x.2)) F n hs1
      · iexact Ga
      · iexact GS'
    · iapply guards_strengthen_exists G (gmbB (S := S) (W := W) γ t)
        (fun x : (GmbSState S T × GmbTState S T) × W =>
          iprop(⌜x.1.2 = GmbIn (S := S) t⌝))
        (fun x : (GmbSState S T × GmbTState S T) × W =>
          iprop((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
            ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)) F n hs2
      · iexact Gb
      · iexact G1

/-- `guarded_bor.gmb_share`.

(L2) Shared: guards of `gmbA γ s` and `gmbB γ t` give a guard of the contents, with the
half `gmbPin` of their witness (an opener cannot change the witness). -/
theorem gmb_share [∀ s t w, Timeless (ce s t w)] (G : IProp GF) (F : CoPset) (n : Nat)
    (γ : GmbName) (s : S) (t : T) (hmask : (↑NllftUsr2 : CoPset) ⊆ F) :
    ⊢ iprop(gmbInv ce γ -∗ (G &&{F; n}&&> gmbA γ s) -∗ (G &&{F; n}&&> gmbB γ t)
      -∗ (G &&{F; n}&&> iprop(∃ w : W, ce s t w ∗ gmbPin γ w))) := by
  iintro #GI #Ga #Gb
  iunfold gmbInv at GI
  icases GI with ⟨#GS, -, -, -⟩
  ihave #G2 : iprop(G &&{F; n}&&> iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
      ((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
          ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
        ∗ ⌜x.1.2 = GmbIn t⌝)) $$ [GS Ga Gb]
  · iapply gmb_share_state ce G F n γ s t hmask $$ GS Ga Gb
  · iapply guards_transitive_left F G
      (iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
        ((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
            ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
          ∗ ⌜x.1.2 = GmbIn t⌝) : IProp GF)
      (iprop(∃ w : W, ce s t w ∗ gmbPin γ w) : IProp GF) n
    · iexact G2
    · iapply guards_weaken
      imodintro
      iintro H
      icases H with ⟨%x, ⟨⟨Auth, W, Body⟩, %Ha⟩, %Hb⟩
      obtain ⟨⟨sa, tb⟩, w⟩ := x
      dsimp only at Ha Hb
      subst Ha
      subst Hb
      unfold gmbPin gmbStateBody
      dsimp only
      isplitl [Body W]
      · iexists w
        isplitl [Body]
        · iexact Body
        · iexact W
      · iintro ⟨%w', C, W'⟩
        iexists ((GmbHere (T := T) s, GmbIn (S := S) t), w')
        dsimp only
        isplitl [Auth W' C]
        · isplitl [Auth W' C]
          · isplitl [Auth]
            · iexact Auth
            · isplitl [W']
              · iexact W'
              · iexact C
          · ipureintro
            rfl
        · ipureintro
          rfl

/-- `guarded_bor.gmb_share_frz`.

(L2) Shared, frozen: with a snapshot of the witness (a freeze, `gmb_freeze`), the guard is
of the exact contents at the frozen witness. -/
theorem gmb_share_frz [∀ s t w, Timeless (ce s t w)] (G : IProp GF) (F : CoPset) (n : Nat)
    (γ : GmbName) (s : S) (t : T) (q : Qp) (w : W) (hmask : (↑NllftUsr2 : CoPset) ⊆ F) :
    ⊢ iprop(gmbInv ce γ -∗ (G &&{F; n}&&> gmbA γ s) -∗ (G &&{F; n}&&> gmbB γ t)
      -∗ (G &&{F; n}&&> gmbSnap γ q w) -∗ (G &&{F; n}&&> ce s t w)) := by
  have hs3 : ∀ x : (GmbSState S T × GmbTState S T) × W,
      iprop(gmbSnap (S := S) (T := T) γ q w ∧ (((gmbAuth γ x.1.1 x.1.2
        ∗ gmbWv γ (Qp.half 1) x.2 ∗ gmbStateBody ce x.1.1 x.1.2 x.2)
          ∗ ⌜x.1.1 = GmbHere (T := T) s⌝) ∗ ⌜x.1.2 = GmbIn (S := S) t⌝))
          ⊢ iprop(⌜w = x.2⌝) := by
    intro x
    refine .trans ?_ (gmb_wv_and_agree γ q (Qp.half 1) w x.2)
    refine BI.and_intro and_elim_l ?_
    exact and_elim_r.trans (sep_elim_left.trans (sep_elim_left.trans
      (sep_elim_right.trans sep_elim_left)))
  iintro #GI #Ga #Gb #Gw
  iunfold gmbInv at GI
  icases GI with ⟨#GS, -, -, -⟩
  ihave #G2 : iprop(G &&{F; n}&&> iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
      ((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
          ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
        ∗ ⌜x.1.2 = GmbIn t⌝)) $$ [GS Ga Gb]
  · iapply gmb_share_state ce G F n γ s t hmask $$ GS Ga Gb
  · ihave #G3 : iprop(G &&{F; n}&&> iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
        (((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
            ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
          ∗ ⌜x.1.2 = GmbIn t⌝) ∗ ⌜w = x.2⌝)) $$ [Gw G2]
    · iapply guards_strengthen_exists G (gmbSnap (S := S) (T := T) γ q w)
        (fun x : (GmbSState S T × GmbTState S T) × W => iprop(⌜w = x.2⌝))
        (fun x : (GmbSState S T × GmbTState S T) × W =>
          iprop(((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
            ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
              ∗ ⌜x.1.2 = GmbIn t⌝)) F n hs3
      · iexact Gw
      · iexact G2
    · iapply guards_transitive_left F G
        (iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
          (((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
              ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
            ∗ ⌜x.1.2 = GmbIn t⌝) ∗ ⌜w = x.2⌝) : IProp GF)
        (ce s t w) n
      · iexact G3
      · iapply guards_weaken
        imodintro
        iintro H
        icases H with ⟨%x, ⟨⟨⟨Auth, Wv, Body⟩, %Ha⟩, %Hb⟩, %Hw⟩
        obtain ⟨⟨sa, tb⟩, w'⟩ := x
        dsimp only at Ha Hb Hw
        subst Ha
        subst Hb
        subst w'
        unfold gmbStateBody
        dsimp only
        isplitl [Body]
        · iexact Body
        · iintro C
          iexists ((GmbHere (T := T) s, GmbIn (S := S) t), w)
          dsimp only
          isplitl [Auth Wv C]
          · isplitl [Auth Wv C]
            · isplitl [Auth Wv C]
              · isplitl [Auth]
                · iexact Auth
                · isplitl [Wv]
                  · iexact Wv
                  · iexact C
              · ipureintro
                rfl
            · ipureintro
              rfl
          · ipureintro
            rfl

/-- `guarded_bor.gmb_freeze`.

(L2f) Freeze.  Guards at `κ` of the move right and of the permission give a *snapshot* of
the witness at `κ`: until `κ` ends, the witness of the contents does not change
(`gmb_share_frz`).  The freeze is registered in `gmbOtherInv` with a special token of `κ`
(as a lend), so that a move, a lend or an access by the owner of both sides refutes it
(with the prepaid credits `£ (1 + n)`); the back-map of the special opening, when `κ`
ends, takes it out again.

**Deviation from Rocq: the extra instance hypothesis `[OrdIncN (IResUR GF)]`.**  Rocq's
`gmb_freeze` carries no such hypothesis.  It is inherited here from
`llftl_bor_acc_special_guarded` (`VerusBelt/Lifetime/LifetimeFull/Borrows.lean`), which in
turn inherits it from `llftl_sep_join`: iris-lean's `∗` decomposes *below* the ORA order,
so Split-Own (`FactoringProps.own_separates_out`, hence `Guard/Laws.lean`'s whole `Point`
section) genuinely needs `[OrdIncN M]`, and `OrdIncN (IResUR GF)` is **not** synthesizable
from iris-lean's bundle interface (`GFunctor` records only `contractive` and `affine`; see
`Internal/FactoringUPred.lean`).  It is satisfiable, not vacuous: discharge it at a concrete
bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.  Cf. `Protocol.lean`'s
`sp_exchange_with_extra_guard*` for the same deviation, documented the same way. -/
theorem gmb_freeze [∀ s t w, Timeless (ce s t w)] [OrdIncN (IResUR GF)] (E : CoPset)
    (G : IProp GF)
    (γ : GmbName) (κ : Lft) (s : S) (t : T) (n : Nat) [Timeless G]
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbB γ t)
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive (GF := GF) κ)
      -∗ G -∗ £ n -∗ (£ (1 + n) ={E}=∗ (G ∗ (∃ q : Qp, ∃ w : W,
          (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); 1}&&> gmbSnap γ q w))))) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : ∀ (q : Qp) (w : W), Timeless (gmbWv (GF := GF) (S := S) (T := T) γ q w) :=
    fun _ _ => by unfold gmbWv; infer_instance
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans nllftUsr_sub_nllft hmask
  have hsubGO : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans nllftGO_sub_nllft hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftGO)
  have hGsub : (↑NllftG : CoPset) ⊆ (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) :=
    Iris.Std.LawfulSet.union_subset_left
  have hsubU : (↑NllftUsr : CoPset) ⊆ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) :=
    Iris.Std.LawfulSet.union_subset_left
  have hUsr2sub : (↑NllftUsr2 : CoPset) ⊆ (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) :=
    Iris.Std.LawfulSet.subset_trans (nclose_subseteq NllftG "user") hGsub
  iintro #LFT #GI #Ga #Gb #Gk HG Lc Pre
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, -, -⟩
  ihave Tr : iprop(▷ (iprop(True) : IProp GF)) $$ []
  · inext
    itrivial
  · imod (llftl_borrow E κ (iprop(True) : IProp GF) hmask) $$ LFT Tr with ⟨Bor0, -⟩
    imod (llftl_bor_acc_special_guarded E G κ (iprop(True) : IProp GF) hmask)
      $$ LFT Bor0 Gk HG with ⟨-, Tok, Close⟩
    ihave #SG : iprop(specialOpen (GF := GF) κ
        &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset)}&&> llftAlive (GF := GF) κ) $$ [LFT]
    · iapply llftl_special_open_guard (GF := GF) κ $$ LFT
    · ihave #SA : iprop(specialOpen (GF := GF) κ
          &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&> gmbA γ s) $$ [Ga SG]
      · iapply guards_transitive_right ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset))
          (specialOpen (GF := GF) κ) (llftAlive (GF := GF) κ)
          (gmbA (T := T) (W := W) γ s) n
        · iexact SG
        · iapply guards_weaken_mask (↑NllftG : CoPset)
            ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) (llftAlive (GF := GF) κ)
            (gmbA (T := T) (W := W) γ s) n hGsub
          iexact Ga
      · ihave #SB : iprop(specialOpen (GF := GF) κ
            &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&> gmbB γ t) $$ [Gb SG]
        · iapply guards_transitive_right ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset))
            (specialOpen (GF := GF) κ) (llftAlive (GF := GF) κ)
            (gmbB (S := S) (W := W) γ t) n
          · iexact SG
          · iapply guards_weaken_mask (↑NllftG : CoPset)
              ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) (llftAlive (GF := GF) κ)
              (gmbB (S := S) (W := W) γ t) n hGsub
            iexact Gb
        · ihave #St : iprop(specialOpen (GF := GF) κ
              &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&>
                iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
                  ((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
                      ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
                    ∗ ⌜x.1.2 = GmbIn t⌝)) $$ [GS SA SB]
          · iapply gmb_share_state ce (specialOpen (GF := GF) κ)
              ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) n γ s t hUsr2sub $$ GS SA SB
          · imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I
              with ⟨Inv, Hcl⟩
            iunfold gmbOtherInv at Inv
            icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, -, Frz, >%Hok⟩
            iunfold gmbAuth at Auth2
            icases Auth2 with ⟨A2, B2⟩
            imod (guards_open_later (specialOpen (GF := GF) κ)
                (iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
                  ((gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
                      ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)
                    ∗ ⌜x.1.2 = GmbIn t⌝) : IProp GF)
                (E \ (↑NllftUsr : CoPset)) ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) n
                hsubGO) $$ St Tok with Op
            imod (lc_fupd_add_laterN (PROP := IProp GF) n) $$ Lc Op with ⟨Op2, Hcl2⟩
            icases Op2 with ⟨%x, ⟨⟨Auth1, W1, Body⟩, %Hsa⟩, %Htb⟩
            obtain ⟨⟨sa, tb⟩, w⟩ := x
            dsimp only at Hsa Htb
            subst Hsa
            subst Htb
            iunfold gmbAuth at Auth1
            icases Auth1 with ⟨A1, B1⟩
            icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
                (X := GmbSState S T) γ.gmb_a_name (GmbHere (T := T) s) sa2)))
              $$ [$A1 $A2] with ⟨%hsa2, A1, A2⟩
            icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
                (X := GmbTState S T) γ.gmb_b_name (GmbIn (S := S) t) tb2)))
              $$ [$B1 $B2] with ⟨%htb2, B1, B2⟩
            subst hsa2
            subst htb2
            imod Hcl2 $$ [A1 B1 W1 Body] with Tok2
            · iexists ((GmbHere (T := T) s, GmbIn (S := S) t), w)
              unfold gmbAuth
              dsimp only
              isplitl [A1 B1 W1 Body]
              · isplitl [A1 B1 W1 Body]
                · isplitl [A1 B1]
                  · isplitl [A1]
                    · iexact A1
                    · iexact B1
                  · isplitl [W1]
                    · iexact W1
                    · iexact Body
                · ipureintro
                  rfl
              · ipureintro
                rfl
            · iunfold gmbFrz at Frz
              icases Frz with ⟨>Af, >⟨%w2, W2⟩, >%Hs, Recs⟩
              have hsplitw := gmb_wv_split (GF := GF) (S := S) (T := T) γ
                (Qp.half q) (Qp.half q) w2
              rw [Qp.half_add_half q] at hsplitw
              icases hsplitw.mp $$ W2 with ⟨W2, Ws⟩
              have heq1 : (K ⊎ ({(κ, Qp.half q)} : LftQpMS))
                  = ((({(κ, Qp.half q)} : LftQpMS) ⊎ K) ⊎ (∅ : LftQpMS)) :=
                Iris.Std.LawfulMultiSet.ext fun a => by
                  simp only [Iris.Std.multiplicity_disjUnion, Iris.Std.multiplicity_empty]
                  omega
              have hlu : (((Iris.LeibnizMultiSet.ofSet K : LftQpRa),
                  (HasUnit.unit : LftQpRa)) ~l~>
                    ((Iris.LeibnizMultiSet.ofSet (({(κ, Qp.half q)} : LftQpMS) ⊎ K)
                        : LftQpRa),
                      (Iris.LeibnizMultiSet.ofSet ({(κ, Qp.half q)} : LftQpMS)
                        : LftQpRa))) :=
                Iris.LeibnizMultiSet.localUpdate heq1
              imod ((Iris.iOwn_update (F := AuthCF LftQpRa)
                  (Iris.Auth.auth_update_alloc hlu)).trans
                    (Iris.bupd_mono (Iris.iOwn_op (F := AuthCF LftQpRa)).mp)) $$ Af
                with ⟨Af, Fr⟩
              have hfrz : frzSum (Iris.Std.FiniteMultiSet.toList
                  (({(κ, Qp.half q)} : LftQpMS) ⊎ K)) (Qp.half q) = Qp.half 1 := by
                rw [frz_sum_ins]
                show Qp.half q + frzSum (Iris.Std.FiniteMultiSet.toList K) (Qp.half q)
                  = Qp.half 1
                rw [← frz_sum_shift, Qp.half_add_half]
                exact Hs
              have hbs : (iprop([∗mset] e ∈ (({(κ, Qp.half q)} : LftQpMS) ⊎ K),
                  gmbFrzRec (T := T) (W := W) γ e.1) : IProp GF)
                  ⊣⊢ iprop(gmbFrzRec (T := T) (W := W) γ κ
                    ∗ [∗mset] e ∈ K, gmbFrzRec (T := T) (W := W) γ e.1) :=
                bigSepMS_disjUnion.trans (sep_congr_left bigSepMS_singleton)
              ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2 B2 Af W2 Recs Tok2 Pre]
              · unfold gmbOtherInv
                iexists (GmbHere (T := T) s)
                iexists (GmbIn (S := S) t)
                iexists (Qp.half q)
                iexists (({(κ, Qp.half q)} : LftQpMS) ⊎ K)
                unfold gmbAuth gmbOtherBody
                dsimp only
                isplitl [A2 B2]
                · isplitl [A2]
                  · iexact A2
                  · iexact B2
                · isplitl []
                  · itrivial
                  · isplitl [Af W2 Recs Tok2 Pre]
                    · unfold gmbFrz
                      isplitl [Af]
                      · iexact Af
                      · isplitl [W2]
                        · iexists w2
                          iexact W2
                        · isplitl []
                          · ipureintro
                            exact hfrz
                          · iapply hbs.mpr
                            isplitl [Tok2 Pre]
                            · unfold gmbFrzRec
                              isplitl [Tok2]
                              · iexact Tok2
                              · iexists s
                                iexists t
                                iexists n
                                isplitl []
                                · iexact SA
                                · isplitl []
                                  · iexact SB
                                  · iexact Pre
                            · iexact Recs
                    · ipureintro
                      exact Or.inr ⟨s, t, rfl, rfl⟩
              · imod Hcl $$ Oth with -
                ihave Cl := Close $$ %(iprop(iOwn (F := AuthCF LftQpRa) γ.gmb_f_name
                    (◯ (Iris.LeibnizMultiSet.ofSet ({(κ, Qp.half q)} : LftQpMS)))
                  ∗ gmbWv (S := S) (T := T) γ (Qp.half q) w2) : IProp GF)
                ihave H : iprop(|={(↑Nllft : CoPset)}=> (fullBor κ
                    (iprop(iOwn (F := AuthCF LftQpRa) γ.gmb_f_name
                        (◯ (Iris.LeibnizMultiSet.ofSet ({(κ, Qp.half q)} : LftQpMS)))
                      ∗ gmbWv (S := S) (T := T) γ (Qp.half q) w2) : IProp GF) ∗ G))
                    $$ [Cl Fr Ws]
                · iapply Cl
                  isplitl []
                  · inext
                    iintro FrWs
                    icases FrWs with ⟨>Fr2, >Ws2⟩
                    imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsubU) $$ I
                      with ⟨Inv2, Hcl3⟩
                    iunfold gmbOtherInv at Inv2
                    icases Inv2 with ⟨%sa3, %tb3, %q3, %K3, Auth3, Other3, Frz3, >%Hok3⟩
                    iunfold gmbFrz at Frz3
                    icases Frz3 with ⟨>Af3, >⟨%w3, W3⟩, >%Hs3, Recs3⟩
                    have hin : iprop(iOwn (F := AuthCF LftQpRa) γ.gmb_f_name
                          (● (Iris.LeibnizMultiSet.ofSet K3))
                        ∗ iOwn (F := AuthCF LftQpRa) γ.gmb_f_name
                          (◯ (Iris.LeibnizMultiSet.ofSet
                            ({(κ, Qp.half q)} : LftQpMS))))
                        ⊢ iprop(⌜(κ, Qp.half q) ∈ K3⌝) :=
                      (Iris.iOwn_cmraValid_op (F := AuthCF LftQpRa)).trans
                        (internalCmraValid_discrete.mp.trans (BI.pure_mono fun hv => by
                          have hsb := Iris.LeibnizMultiSet.included_iff_subset.mp
                            (Iris.Auth.auth_both_valid_discrete.mp hv).1
                          have h1 := hsb (κ, Qp.half q)
                          rw [Iris.Std.multiplicity_singleton_eq] at h1
                          exact Iris.Std.mem_iff_multiplicity_pos.mpr (by omega)))
                    icases (BI.persistent_entails_right hin) $$ [$Af3 $Fr2]
                      with ⟨%He, Af3, Fr2⟩
                    have Hel : frzSum (Iris.Std.FiniteMultiSet.toList K3) q3
                        = Qp.half q + frzSum (Iris.Std.FiniteMultiSet.toList
                            (K3 \ ({(κ, Qp.half q)} : LftQpMS))) q3 := by
                      have h0 : K3 = ({(κ, Qp.half q)} : LftQpMS)
                          ⊎ (K3 \ ({(κ, Qp.half q)} : LftQpMS)) :=
                        Iris.Std.disjUnion_singleton_difference He
                      have h1 := frz_sum_ins (κ, Qp.half q)
                        (K3 \ ({(κ, Qp.half q)} : LftQpMS)) q3
                      rw [← h0] at h1
                      exact h1
                    have hfrz3 : frzSum (Iris.Std.FiniteMultiSet.toList
                        (K3 \ ({(κ, Qp.half q)} : LftQpMS))) (q3 + Qp.half q)
                          = Qp.half 1 := by
                      rw [show q3 + Qp.half q = Qp.half q + q3 from by grind]
                      rw [frz_sum_shift, ← Hel]
                      exact Hs3
                    have heq2 : (K3 ⊎ (∅ : LftQpMS))
                        = ((K3 \ ({(κ, Qp.half q)} : LftQpMS))
                          ⊎ ({(κ, Qp.half q)} : LftQpMS)) :=
                      Iris.Std.LawfulMultiSet.ext fun a => by
                        simp only [Iris.Std.multiplicity_disjUnion,
                          Iris.Std.multiplicity_empty, Iris.Std.multiplicity_difference]
                        rcases Classical.em (a = (κ, Qp.half q)) with rfl | hne
                        · rw [Iris.Std.multiplicity_singleton_eq]
                          have := Iris.Std.mem_iff_multiplicity_pos.mp He
                          omega
                        · rw [Iris.Std.multiplicity_singleton_ne hne]
                          omega
                    have hlu2 : (((Iris.LeibnizMultiSet.ofSet K3 : LftQpRa),
                        (Iris.LeibnizMultiSet.ofSet ({(κ, Qp.half q)} : LftQpMS)
                          : LftQpRa)) ~l~>
                          ((Iris.LeibnizMultiSet.ofSet
                              (K3 \ ({(κ, Qp.half q)} : LftQpMS)) : LftQpRa),
                            (HasUnit.unit : LftQpRa))) :=
                      Iris.LeibnizMultiSet.localUpdate heq2
                    have hdel : (iprop([∗mset] e ∈ K3,
                        gmbFrzRec (T := T) (W := W) γ e.1) : IProp GF)
                        ⊣⊢ iprop(gmbFrzRec (T := T) (W := W) γ κ
                          ∗ [∗mset] e ∈ K3 \ ({(κ, Qp.half q)} : LftQpMS),
                              gmbFrzRec (T := T) (W := W) γ e.1) :=
                      bigSepMS_delete He
                    rw [hdel.to_eq]
                    icases Recs3 with ⟨Rec, Recs4⟩
                    iunfold gmbFrzRec at Rec
                    icases Rec with ⟨>Tok3, -⟩
                    icases (BI.persistent_entails_right (sep_of_wand₂
                        (gmb_wv_agree (S := S) (T := T) γ q3 (Qp.half q) w3 w2)))
                      $$ [$W3 $Ws2] with ⟨%hw3, W3, Ws2⟩
                    subst w3
                    imod (Iris.iOwn_update_op (F := AuthCF LftQpRa)
                        (Iris.Auth.auth_update_dealloc hlu2)) $$ [$Af3 $Fr2] with Af4
                    have hcomb := gmb_wv_split (GF := GF) (S := S) (T := T) γ q3
                      (Qp.half q) w2
                    ihave W3n : gmbWv (S := S) (T := T) γ (q3 + Qp.half q) w2 $$ [W3 Ws2]
                    · iapply hcomb.mpr
                      isplitl [W3]
                      · iexact W3
                      · iexact Ws2
                    · ihave Oth3 : iprop(▷ gmbOtherInv ce γ)
                          $$ [Auth3 Other3 Af4 W3n Recs4]
                      · unfold gmbOtherInv
                        iexists sa3
                        iexists tb3
                        iexists (q3 + Qp.half q)
                        iexists (K3 \ ({(κ, Qp.half q)} : LftQpMS))
                        isplitl [Auth3]
                        · iexact Auth3
                        · isplitl [Other3]
                          · iexact Other3
                          · isplitl [Af4 W3n Recs4]
                            · unfold gmbFrz
                              isplitl [Af4]
                              · iexact Af4
                              · isplitl [W3n]
                                · iexists w2
                                  iexact W3n
                                · isplitl []
                                  · ipureintro
                                    exact hfrz3
                                  · iexact Recs4
                            · ipureintro
                              rcases Hok3 with hk | hr
                              · exact absurd (hk ▸ He) Iris.Std.not_mem_empty
                              · exact Or.inr hr
                      · imod Hcl3 $$ Oth3 with -
                        imodintro
                        isplitl []
                        · inext
                          itrivial
                        · iexact Tok3
                  · inext
                    isplitl [Fr]
                    · iexact Fr
                    · iexact Ws
                · imod (fupd_mask_mono (PROP := IProp GF) (E1 := (↑Nllft : CoPset))
                    (E2 := E) hmask) $$ H with ⟨Bor1, G1⟩
                  imod (llftl_bor_guard E κ
                      (iprop(iOwn (F := AuthCF LftQpRa) γ.gmb_f_name
                          (◯ (Iris.LeibnizMultiSet.ofSet ({(κ, Qp.half q)} : LftQpMS)))
                        ∗ gmbWv (S := S) (T := T) γ (Qp.half q) w2) : IProp GF) hmask)
                    $$ LFT Bor1 with #GQ
                  imodintro
                  isplitl [G1]
                  · iexact G1
                  · iexists (Qp.half q)
                    iexists w2
                    unfold gmbSnap
                    iapply guards_weaken_rhs_sep_r (↑NllftG : CoPset)
                      (llftAlive (GF := GF) κ)
                      (iOwn (F := AuthCF LftQpRa) γ.gmb_f_name
                        (◯ (Iris.LeibnizMultiSet.ofSet ({(κ, Qp.half q)} : LftQpMS))))
                      (gmbWv (S := S) (T := T) γ (Qp.half q) w2) 1
                    iexact GQ

/-! ### (L3) Lends, at the level of special openings -/

/-- `guarded_bor.gmb_lend_start_gen` (a `Local Lemma`).

(L3) at the level of special openings: `gmb_lend_start` and `gmb_lend_stop` are the two
halves of a lend, for any kind of borrow that has a special opening.  The lend prepays the
credits `£ (1 + n)` that (L1) would need to refute the lent-out state. -/
theorem gmb_lend_start_gen [∀ s t w, Timeless (ce s t w)] (lz : Bool) (E : CoPset)
    (γ : GmbName) (κ : Lft) (s : S) (t : T) (n : Nat) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n)
      -∗ (if lz then (£ 4 : IProp GF) else (iprop(True) : IProp GF))
      -∗ specialOpen κ -∗ (gmbB γ t ={E}=∗ (gmbC ce s t
          ∗ xaFrag (GF := GF) γ.gmb_b_name (GmbOut (T := T) s κ lz)))) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans nllftUsr_sub_nllft hmask
  have hsubGO : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E \ (↑NllftUsr : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans nllftGO_sub_nllft hmask)
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftGO)
  have hGsub : (↑NllftG : CoPset) ⊆ (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) :=
    Iris.Std.LawfulSet.union_subset_left
  have hUsr2sub : (↑NllftUsr2 : CoPset) ⊆ (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) :=
    Iris.Std.LawfulSet.subset_trans (nclose_subseteq NllftG "user") hGsub
  have hagB : ∀ (tb : GmbTState S T),
      iprop(xaHalf (GF := GF) γ.gmb_b_name tb ∗ gmbB (S := S) (W := W) γ t)
        ⊢ iprop(⌜tb = GmbIn (S := S) t⌝) := fun tb =>
    sep_of_wand₂ (xa_half_frag_agree (X := GmbTState S T) γ.gmb_b_name tb
      (GmbIn (S := S) t))
  have hs1 : ∀ x : (GmbSState S T × GmbTState S T) × W,
      iprop(gmbA (T := T) (W := W) γ s ∧ (gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
        ∗ gmbStateBody ce x.1.1 x.1.2 x.2)) ⊢ iprop(⌜x.1.1 = GmbHere (T := T) s⌝) := by
    intro x
    refine .trans ?_
      (xa_frag_and_half (X := GmbSState S T) γ.gmb_a_name x.1.1 (GmbHere (T := T) s))
    refine BI.and_intro and_elim_l ?_
    refine and_elim_r.trans (sep_elim_left.trans ?_)
    unfold gmbAuth
    exact sep_elim_left
  iintro #LFT #GI #Ga Lc Pre Lz Tok Fb
  iunfold gmbInv at GI
  icases GI with ⟨#GS0, #I, -, -⟩
  ihave #SG : iprop(specialOpen (GF := GF) κ
      &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset)}&&> llftAlive (GF := GF) κ) $$ [LFT]
  · iapply llftl_special_open_guard (GF := GF) κ $$ LFT
  · ihave #SA : iprop(specialOpen (GF := GF) κ
        &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&> gmbA γ s) $$ [Ga SG]
    · iapply guards_transitive_right ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset))
        (specialOpen (GF := GF) κ) (llftAlive (GF := GF) κ)
        (gmbA (T := T) (W := W) γ s) n
      · iexact SG
      · iapply guards_weaken_mask (↑NllftG : CoPset)
          ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) (llftAlive (GF := GF) κ)
          (gmbA (T := T) (W := W) γ s) n hGsub
        iexact Ga
    · ihave #GS' : iprop(specialOpen (GF := GF) κ
          &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&> gmbStateInv ce γ) $$ [GS0]
      · iapply lguards_weaken_later (specialOpen (GF := GF) κ) (gmbStateInv ce γ)
          ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) 0 n (Nat.zero_le n)
        iapply guards_transitive ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset))
          (specialOpen (GF := GF) κ) (iprop(True) : IProp GF) (gmbStateInv ce γ)
        · iapply guards_true ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset))
            (specialOpen (GF := GF) κ) 0
        · iapply guards_weaken_mask (↑NllftUsr2 : CoPset)
            ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) (iprop(True) : IProp GF)
            (gmbStateInv ce γ) 0 hUsr2sub
          iexact GS0
      · iunfold gmbStateInv at GS'
        ihave #G1 : iprop(specialOpen (GF := GF) κ
            &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); n}&&>
              iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
                (gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
                  ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝))
            $$ [SA GS']
        · iapply guards_strengthen_exists (specialOpen (GF := GF) κ)
            (gmbA (T := T) (W := W) γ s)
            (fun x : (GmbSState S T × GmbTState S T) × W =>
              iprop(⌜x.1.1 = GmbHere (T := T) s⌝))
            (fun x : (GmbSState S T × GmbTState S T) × W =>
              iprop(gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
                ∗ gmbStateBody ce x.1.1 x.1.2 x.2))
            ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) n hs1
          · iexact SA
          · iexact GS'
        · imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I
            with ⟨Inv, Hcl⟩
          iunfold gmbOtherInv at Inv
          icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, -, Frz, >-⟩
          iunfold gmbAuth at Auth2
          icases Auth2 with ⟨A2, B2⟩
          icases (BI.persistent_entails_right (hagB tb2)) $$ [$B2 $Fb] with ⟨%htb, B2, Fb⟩
          subst htb
          imod (gmb_frz_none_b (S := S) (T := T) _ γ q K t hsubGO) $$ Frz Fb
            with ⟨Fb, %hK, Frz2⟩
          subst hK
          imod (guards_open_later (specialOpen (GF := GF) κ)
              (iprop(∃ x : (GmbSState S T × GmbTState S T) × W,
                (gmbAuth γ x.1.1 x.1.2 ∗ gmbWv γ (Qp.half 1) x.2
                  ∗ gmbStateBody ce x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝) : IProp GF)
              (E \ (↑NllftUsr : CoPset)) ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) n
              hsubGO) $$ G1 Tok with St
          imod (lc_fupd_add_laterN (PROP := IProp GF) n) $$ Lc St with ⟨St2, Hcl2⟩
          icases St2 with ⟨%x, ⟨Auth1, W1, Body⟩, %Hsa⟩
          obtain ⟨⟨sa, tb⟩, w⟩ := x
          dsimp only at Hsa
          subst Hsa
          iunfold gmbAuth at Auth1
          icases Auth1 with ⟨A1, B1⟩
          icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
              (X := GmbSState S T) γ.gmb_a_name (GmbHere (T := T) s) sa2)))
            $$ [$A1 $A2] with ⟨%hsa2, A1, A2⟩
          icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
              (X := GmbTState S T) γ.gmb_b_name tb (GmbIn (S := S) t))))
            $$ [$B1 $B2] with ⟨%htb2, B1, B2⟩
          subst hsa2
          subst htb2
          iunfold gmbB at Fb
          ihave Upd : iprop(xaFrag (GF := GF) γ.gmb_b_name (GmbIn (S := S) t)
              ==∗ (xaHalf γ.gmb_b_name (GmbOut (T := T) s κ lz)
                ∗ xaHalf γ.gmb_b_name (GmbOut (T := T) s κ lz)
                ∗ xaFrag γ.gmb_b_name (GmbOut (T := T) s κ lz))) $$ [B1 B2]
          · iapply xa_update (X := GmbTState S T) γ.gmb_b_name (GmbIn (S := S) t)
              (GmbOut (T := T) s κ lz) $$ B1 B2
          · imod Upd $$ Fb with ⟨B1n, B2n, Fout⟩
            imod Hcl2 $$ [A1 B1n W1] with Tok2
            · iexists ((GmbHere (T := T) s, GmbOut (T := T) s κ lz), w)
              unfold gmbAuth gmbStateBody
              dsimp only
              isplitl [A1 B1n W1]
              · isplitl [A1 B1n]
                · isplitl [A1]
                  · iexact A1
                  · iexact B1n
                · isplitl [W1]
                  · iexact W1
                  · ipureintro
                    rfl
              · ipureintro
                rfl
            · ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2 B2n Tok2 Pre Lz Frz2]
              · unfold gmbOtherInv
                iexists (GmbHere (T := T) s)
                iexists (GmbOut (T := T) s κ lz)
                iexists (Qp.half 1)
                iexists (∅ : LftQpMS)
                unfold gmbAuth gmbOtherBody
                dsimp only
                isplitl [A2 B2n]
                · isplitl [A2]
                  · iexact A2
                  · iexact B2n
                · isplitl [Tok2 Pre Lz]
                  · isplitl [Tok2]
                    · iexact Tok2
                    · isplitl [Pre]
                      · iexists n
                        isplitl []
                        · iexact SA
                        · iexact Pre
                      · iexact Lz
                  · isplitl [Frz2]
                    · iexact Frz2
                    · ipureintro
                      exact Or.inl rfl
              · imod Hcl $$ Oth with -
                imodintro
                unfold gmbC gmbStateBody
                dsimp only
                isplitl [Body]
                · iexists w
                  iexact Body
                · iexact Fout

/-- `guarded_bor.gmb_lend_start`. -/
theorem gmb_lend_start [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName)
    (κ : Lft) (s : S) (t : T) (n : Nat) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n) -∗ specialOpen κ
      -∗ (gmbB γ t ={E}=∗ (gmbC ce s t ∗ gmbLent γ s κ))) := by
  iintro #LFT #GI #Ga Lc Pre Tok Fb
  have hgen : ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n) -∗ (iprop(True) : IProp GF) -∗ specialOpen κ
      -∗ (gmbB γ t ={E}=∗ (gmbC ce s t ∗ gmbLent γ s κ))) :=
    gmb_lend_start_gen ce false E γ κ s t n hmask
  ihave Tr : (iprop(True) : IProp GF) $$ []
  · itrivial
  · iapply hgen $$ LFT GI Ga Lc Pre Tr Tok Fb

/-- `guarded_bor.gmb_lend_start_lazy`.

The start of a lazy lend: as `gmb_lend_start`, storing four credits for the payload. -/
theorem gmb_lend_start_lazy [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName)
    (κ : Lft) (s : S) (t : T) (n : Nat) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n) -∗ £ 4 -∗ specialOpen κ
      -∗ (gmbB γ t ={E}=∗ (gmbC ce s t ∗ gmbLentLz γ s κ))) := by
  iintro #LFT #GI #Ga Lc Pre Lz Tok Fb
  have hgen : ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n) -∗ (£ 4 : IProp GF) -∗ specialOpen κ
      -∗ (gmbB γ t ={E}=∗ (gmbC ce s t ∗ gmbLentLz γ s κ))) :=
    gmb_lend_start_gen ce true E γ κ s t n hmask
  iapply hgen $$ LFT GI Ga Lc Pre Lz Tok Fb

/-- `guarded_bor.gmb_lend_stop`. -/
theorem gmb_lend_stop [∀ s t w, Timeless (ce s t w)] (γ : GmbName) (κ : Lft) (s : S)
    (t' : T) :
    ⊢ iprop(gmbInv ce γ -∗ gmbLent γ s κ -∗ (gmbC ce s t'
      ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ (gmbB γ t' ∗ specialOpen κ))) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) :=
    Iris.Std.LawfulSet.union_subset_left
  have hsub2 : (↑NllftUsr2 : CoPset)
      ⊆ ((↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)) \ (↑NllftUsr : CoPset) :=
    subset_diff_of Iris.Std.LawfulSet.union_subset_right
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftUsr2)
  iintro #GI Fout C
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, -, -⟩
  iunfold gmbC at C
  icases C with ⟨%w', C⟩
  iunfold gmbLent at Fout
  imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I with ⟨Inv, Hcl⟩
  iunfold gmbOtherInv at Inv
  icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, Other, Frz, >%Hok⟩
  iunfold gmbAuth at Auth2
  icases Auth2 with ⟨A2, B2⟩
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_frag_agree
      (X := GmbTState S T) γ.gmb_b_name tb2 (GmbOut (T := T) s κ false))))
    $$ [$B2 $Fout] with ⟨%htb, B2, Fout⟩
  subst htb
  rcases Hok with rfl | ⟨s0, t0, -, hbad⟩
  case _ =>
    imod (gmb_frz_strip (S := S) (T := T) (W := W) _ γ q) $$ Frz with Frz2
    iunfold gmbOtherBody at Other
    dsimp only
    icases Other with ⟨>Tok, -⟩
    imod (gmb_state_open ce _ γ hsub2) $$ GS with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
    iunfold gmbAuth at Auth1
    icases Auth1 with ⟨A1, B1⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbSState S T) γ.gmb_a_name sa sa2))) $$ [$A1 $A2] with ⟨%hsa, A1, A2⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbTState S T) γ.gmb_b_name tb (GmbOut (T := T) s κ false))))
      $$ [$B1 $B2] with ⟨%htb2, B1, B2⟩
    subst hsa
    subst htb2
    rcases sa with s0 | tm | -
    case GmbHere =>
      iunfold gmbStateBody at Body
      dsimp only
      icases Body with %hs0
      subst hs0
      ihave Upd : iprop(xaFrag (GF := GF) γ.gmb_b_name (GmbOut (T := T) s0 κ false)
          ==∗ (xaHalf γ.gmb_b_name (GmbIn (S := S) t')
            ∗ xaHalf γ.gmb_b_name (GmbIn (S := S) t')
            ∗ xaFrag γ.gmb_b_name (GmbIn (S := S) t'))) $$ [B1 B2]
      · iapply xa_update (X := GmbTState S T) γ.gmb_b_name (GmbOut (T := T) s0 κ false)
          (GmbIn (S := S) t') $$ B1 B2
      · imod Upd $$ Fout with ⟨B1n, B2n, Fb⟩
        imod (sep_of_wand₂ (gmb_frz_set (S := S) (T := T) γ w w')) $$ [$W1 $Frz2]
          with ⟨W1n, Frz3⟩
        ihave Cl := Hcl2 $$ %(GmbHere (T := T) s0) %(GmbIn (S := S) t') %w'
        imod Cl $$ [A1 B1n W1n C] with -
        · unfold gmbAuth gmbStateBody
          dsimp only
          isplitl [A1 B1n]
          · isplitl [A1]
            · iexact A1
            · iexact B1n
          · isplitl [W1n]
            · iexact W1n
            · iexact C
        · ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2 B2n Frz3]
          · unfold gmbOtherInv
            iexists (GmbHere (T := T) s0)
            iexists (GmbIn (S := S) t')
            iexists (Qp.half 1)
            iexists (∅ : LftQpMS)
            unfold gmbAuth gmbOtherBody
            dsimp only
            isplitl [A2 B2n]
            · isplitl [A2]
              · iexact A2
              · iexact B2n
            · isplitl []
              · itrivial
              · isplitl [Frz3]
                · iexact Frz3
                · ipureintro
                  exact Or.inl rfl
          · imod Hcl $$ Oth with -
            imodintro
            unfold gmbB
            isplitl [Fb]
            · iexact Fb
            · iexact Tok
    case GmbMoving =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
    case GmbDestroyed =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
  case _ => exact absurd hbad (by intro h; cases h)

/-- `guarded_bor.gmb_lend_stop_lazy`.

The end of a lazy lend, in the back-map of the borrow: the final contents `Q` are stored
lazily, with a settle law that forces them with the bytes mask of the instance and the
dead token, and gives a residue `R t`.  The lender gets a claim, the lifetime logic its
token.  No forcing happens here. -/
theorem gmb_lend_stop_lazy [∀ s t w, Timeless (ce s t w)] (γ : GmbName) (κ : Lft) (s : S)
    (Q : IProp GF) (R : T → IProp GF) :
    ⊢ iprop(gmbInv ce γ -∗ gmbLentLz γ s κ -∗ (▷ Q) -∗ gmbBdead κ
      -∗ ((Q -∗ (gmbBdead κ ={γ.gmb_bmask}=∗ (∃ t : T, gmbC ce s t ∗ R t)))
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
            (gmbClaim ce γ R ∗ specialOpen κ))) := by
  haveI : Inhabited (GmbSState S T) := ⟨GmbDestroyed⟩
  haveI : Inhabited (GmbTState S T) := ⟨GmbGone⟩
  haveI : Inhabited Qp := ⟨1⟩
  haveI : Inhabited LftQpMS := ⟨∅⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : ∀ (sa : GmbSState S T) (tb : GmbTState S T),
      Timeless (gmbAuth (GF := GF) (W := W) γ sa tb) := fun _ _ => by
    unfold gmbAuth xaHalf; infer_instance
  have hsub : (↑NllftUsr : CoPset) ⊆ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) :=
    Iris.Std.LawfulSet.union_subset_left
  have hsub2 : (↑NllftUsr2 : CoPset)
      ⊆ ((↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)) \ (↑NllftUsr : CoPset) :=
    subset_diff_of Iris.Std.LawfulSet.union_subset_right
      (Iris.Std.LawfulSet.disjoint_symm nllftUsr_disj_nllftUsr2)
  iintro #GI Fout HQ #Dead Law
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, -, -⟩
  iunfold gmbLentLz at Fout
  imod (gmb_tok_alloc (S := S) (T := T) (W := W)) with ⟨%γc, Tc⟩
  imod (gmb_tok_alloc (S := S) (T := T) (W := W)) with ⟨%γp, Tp⟩
  imod (Iris.inv_acc (N := NllftUsr) (P := gmbOtherInv ce γ) hsub) $$ I with ⟨Inv, Hcl⟩
  iunfold gmbOtherInv at Inv
  icases Inv with ⟨%sa2, %tb2, %q, %K, >Auth2, Other, Frz, >%Hok⟩
  iunfold gmbAuth at Auth2
  icases Auth2 with ⟨A2, B2⟩
  icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_frag_agree
      (X := GmbTState S T) γ.gmb_b_name tb2 (GmbOut (T := T) s κ true))))
    $$ [$B2 $Fout] with ⟨%htb, B2, Fout⟩
  subst htb
  rcases Hok with rfl | ⟨s0, t0, -, hbad⟩
  case _ =>
    iunfold gmbOtherBody at Other
    dsimp only
    icases Other with ⟨>Tok, SGn, Lz⟩
    have hlz : (iprop(▷ (if (true : Bool) then (£ 4 : IProp GF)
        else (iprop(True) : IProp GF))) : IProp GF) ⊣⊢ iprop(▷ (£ 4 : IProp GF)) := .rfl
    icases hlz.mp $$ Lz with Lz4
    imod (later_exists_except0 (PROP := IProp GF)) $$ SGn with ⟨%n, -, >Pre⟩
    icases (lc_split (PROP := IProp GF) (n := 1) (m := n)).mp $$ Pre with ⟨Lc1, -⟩
    imod (gmb_state_open ce _ γ hsub2) $$ GS with ⟨%sa, %tb, %w, Auth1, W1, Body, Hcl2⟩
    iunfold gmbAuth at Auth1
    icases Auth1 with ⟨A1, B1⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbSState S T) γ.gmb_a_name sa sa2))) $$ [$A1 $A2] with ⟨%hsa, A1, A2⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (xa_half_agree
        (X := GmbTState S T) γ.gmb_b_name tb (GmbOut (T := T) s κ true))))
      $$ [$B1 $B2] with ⟨%htb2, B1, B2⟩
    subst hsa
    subst htb2
    rcases sa with s0 | tm | -
    case GmbHere =>
      iunfold gmbStateBody at Body
      dsimp only
      icases Body with %hs0
      subst hs0
      ihave Upd : iprop(xaFrag (GF := GF) γ.gmb_b_name (GmbOut (T := T) s0 κ true)
          ==∗ (xaHalf γ.gmb_b_name (GmbPend (T := T) s0 κ γc γp)
            ∗ xaHalf γ.gmb_b_name (GmbPend (T := T) s0 κ γc γp)
            ∗ xaFrag γ.gmb_b_name (GmbPend (T := T) s0 κ γc γp))) $$ [B1 B2]
      · iapply xa_update (X := GmbTState S T) γ.gmb_b_name (GmbOut (T := T) s0 κ true)
          (GmbPend (T := T) s0 κ γc γp) $$ B1 B2
      · imod Upd $$ Fout with ⟨B1n, B2n, F⟩
        ihave Cl := Hcl2 $$ %(GmbHere (T := T) s0) %(GmbPend (T := T) s0 κ γc γp) %w
        imod Cl $$ [A1 B1n W1] with -
        · unfold gmbAuth gmbStateBody
          dsimp only
          isplitl [A1 B1n]
          · isplitl [A1]
            · iexact A1
            · iexact B1n
          · isplitl [W1]
            · iexact W1
            · ipureintro
              rfl
        · ihave CInv : iprop(▷ gmbClaimInv ce γ γc γp R) $$ [F HQ Law Lz4]
          · unfold gmbClaimInv
            ileft
            iexists s0
            iexists κ
            isplitl [F]
            · iexact F
            · unfold gmbPayload gmbPayloadN
              iexists Q
              isplitl [HQ]
              · iexact HQ
              · isplitl [Law]
                · iexact Law
                · isplitl []
                  · iexact Dead
                  · iexact Lz4
          · imod (Iris.inv_alloc gmbCN _ (gmbClaimInv ce γ γc γp R)) $$ CInv with #CI
            ihave Oth : iprop(▷ gmbOtherInv ce γ) $$ [A2 B2n Tp Lc1 Frz]
            · unfold gmbOtherInv
              iexists (GmbHere (T := T) s0)
              iexists (GmbPend (T := T) s0 κ γc γp)
              iexists q
              iexists (∅ : LftQpMS)
              unfold gmbAuth gmbOtherBody
              dsimp only
              isplitl [A2 B2n]
              · isplitl [A2]
                · iexact A2
                · iexact B2n
              · isplitl [Tp Lc1]
                · isplitl [Tp]
                  · iexact Tp
                  · isplitl [Lc1]
                    · iexact Lc1
                    · iexists R
                      iexact CI
                · isplitl [Frz]
                  · iexact Frz
                  · ipureintro
                    exact Or.inl rfl
            · imod Hcl $$ Oth with -
              imodintro
              unfold gmbClaim
              isplitl [Tc]
              · iexists γc
                iexists γp
                isplitl [Tc]
                · iexact Tc
                · iexact CI
              · iexact Tok
    case GmbMoving =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
    case GmbDestroyed =>
      iexfalso
      iunfold gmbStateBody at Body
      dsimp only
      iexact Body
  case _ => exact absurd hbad (by intro h; cases h)

/-- `guarded_bor.gmb_claim_take`.

The lender's claim: it settles the lend if it is still pending (forcing the payload with
the bytes mask, holding the settle lock), or takes the permission and the residue
deposited by the settler. -/
theorem gmb_claim_take [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName)
    (R : T → IProp GF)
    (hmask : (((↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)) ∪ (↑gmbN : CoPset))
      ∪ γ.gmb_bmask ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ gmbClaim ce γ R
      ={E}=∗ (∃ t : T, gmbB γ t ∗ R t)) := by
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI htok : ∀ (γt : GName),
      Timeless (gmbTok (GF := GF) (S := S) (T := T) (W := W) γt) :=
    fun _ => by unfold gmbTok; infer_instance
  haveI hfrb : ∀ (x : GmbTState S T), Timeless (xaFrag (GF := GF) γ.gmb_b_name x) :=
    fun _ => by unfold xaFrag; infer_instance
  -- mask arithmetic
  have hUU2 : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_left Iris.Std.LawfulSet.union_subset_left) hmask
  have hgmbNE : (↑gmbN : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_right Iris.Std.LawfulSet.union_subset_left) hmask
  have hbmaskE : γ.gmb_bmask ⊆ E :=
    Iris.Std.LawfulSet.subset_trans Iris.Std.LawfulSet.union_subset_right hmask
  have hLsub : (↑gmbLN : CoPset) ⊆ (↑gmbN : CoPset) := nclose_subseteq gmbN "lock"
  have hCsub : (↑gmbCN : CoPset) ⊆ (↑gmbN : CoPset) := nclose_subseteq gmbN "claim"
  have hLC : (↑gmbLN : CoPset) ## (↑gmbCN : CoPset) :=
    ndot_ne_disjoint gmbN (show ("lock" : String) ≠ "claim" by decide)
  have hgmbN_nllft : (↑gmbN : CoPset) ## (↑Nllft : CoPset) :=
    ndot_ne_disjoint nroot (show ("gmb" : String) ≠ "leaf_lifetime_logic" by decide)
  have hLE : (↑gmbLN : CoPset) ⊆ E := Iris.Std.LawfulSet.subset_trans hLsub hgmbNE
  have hCE : (↑gmbCN : CoPset) ⊆ E \ (↑gmbLN : CoPset) :=
    subset_diff_of (Iris.Std.LawfulSet.subset_trans hCsub hgmbNE)
      (Iris.Std.LawfulSet.disjoint_symm hLC)
  have hUU2sub : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ (↑Nllft : CoPset) := by
    intro x hx
    rcases Iris.Std.LawfulSet.mem_union.mp hx with h | h
    · exact nllftUsr_sub_nllft x h
    · exact nllftUsr2_sub_nllft x h
  have hUU2' : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ E \ (↑gmbLN : CoPset) :=
    subset_diff_of hUU2 (Iris.Std.LawfulSet.disjoint_subset_left hUU2sub
      (Iris.Std.LawfulSet.disjoint_subset_right hLsub
        (Iris.Std.LawfulSet.disjoint_symm hgmbN_nllft)))
  iintro #GI Cl
  iunfold gmbInv at GI
  icases GI with ⟨#GS, #I, #Lk, %HEB⟩
  have hbmask2 : γ.gmb_bmask ⊆ E \ (↑gmbLN : CoPset) :=
    subset_diff_of hbmaskE (Iris.Std.LawfulSet.disjoint_subset_right hLsub HEB)
  ihave #GIx : gmbInv ce γ $$ []
  · unfold gmbInv
    isplitl []
    · iexact GS
    · isplitl []
      · iexact I
      · isplitl []
        · iexact Lk
        · ipureintro
          exact HEB
  · iunfold gmbClaim at Cl
    icases Cl with ⟨%γc, %γp, Tc, #CI⟩
    imod (Iris.inv_acc (N := gmbLN)
      (P := gmbTok (GF := GF) (S := S) (T := T) (W := W) γ.gmb_k_name) hLE) $$ Lk
      with ⟨>K, HclL⟩
    imod (Iris.inv_acc (N := gmbCN) (P := gmbClaimInv ce γ γc γp R) hCE) $$ CI
      with ⟨CInv, HclC⟩
    iunfold gmbClaimInv at CInv
    icases CInv with (CIb | >K' | ⟨>Tp, >Lc, B⟩ | ⟨>Tp, >Tc'⟩)
    · imod (later_exists_except0 (PROP := IProp GF)) $$ CIb with ⟨%s, CIb1⟩
      imod (later_exists_except0 (PROP := IProp GF)) $$ CIb1 with ⟨%κ, >F, P⟩
      ihave CInv2 : iprop(▷ gmbClaimInv ce γ γc γp R) $$ [K]
      · unfold gmbClaimInv
        iright
        ileft
        iexact K
      · imod HclC $$ CInv2 with -
        have hpf : ⊢ iprop((▷ gmbPayload ce γ s κ R)
            ={E \ (↑gmbLN : CoPset)}=∗ ((£ 2 : IProp GF)
              ∗ (∃ t : T, gmbC ce s t ∗ R t))) :=
          gmb_payload_force ce (E \ (↑gmbLN : CoPset)) 2 γ s κ R hbmask2
        imod hpf $$ P with ⟨-, %t, C, Res⟩
        imod (gmb_settle_finish ce (E \ (↑gmbLN : CoPset)) γ s κ γc γp t hUU2')
          $$ GIx F C with ⟨Tp, Fb⟩
        imod (Iris.inv_acc (N := gmbCN) (P := gmbClaimInv ce γ γc γp R) hCE) $$ CI
          with ⟨CInv3, HclC2⟩
        iunfold gmbClaimInv at CInv3
        icases CInv3 with (CIb2 | >K2 | ⟨>Tp', -⟩ | ⟨>Tp', -⟩)
        · imod (later_exists_except0 (PROP := IProp GF)) $$ CIb2 with ⟨%s1, CIb3⟩
          imod (later_exists_except0 (PROP := IProp GF)) $$ CIb3 with ⟨%κ1, >F2, -⟩
          iexfalso
          iunfold gmbB at Fb
          iapply xa_frag_excl (X := GmbTState S T) γ.gmb_b_name (GmbIn (S := S) t)
            (GmbPend (T := T) s1 κ1 γc γp) $$ Fb F2
        · ihave CInv4 : iprop(▷ gmbClaimInv ce γ γc γp R) $$ [Tp Tc]
          · unfold gmbClaimInv
            iright
            iright
            iright
            isplitl [Tp]
            · iexact Tp
            · iexact Tc
          · imod HclC2 $$ CInv4 with -
            imod HclL $$ [K2] with -
            · inext
              iexact K2
            · imodintro
              iexists t
              isplitl [Fb]
              · iexact Fb
              · iexact Res
        · iexfalso
          iapply gmb_tok_excl (S := S) (T := T) (W := W) γp $$ Tp Tp'
        · iexfalso
          iapply gmb_tok_excl (S := S) (T := T) (W := W) γp $$ Tp Tp'
    · iexfalso
      iapply gmb_tok_excl (S := S) (T := T) (W := W) γ.gmb_k_name $$ K K'
    · imod (lc_fupd_elim_later (PROP := IProp GF) (E := (E \ (↑gmbLN : CoPset))
        \ (↑gmbCN : CoPset))) $$ Lc B with ⟨%t, Fb, Res⟩
      ihave CInv4 : iprop(▷ gmbClaimInv ce γ γc γp R) $$ [Tp Tc]
      · unfold gmbClaimInv
        iright
        iright
        iright
        isplitl [Tp]
        · iexact Tp
        · iexact Tc
      · imod HclC $$ CInv4 with -
        imod HclL $$ [K] with -
        · inext
          iexact K
        · imodintro
          iexists t
          isplitl [Fb]
          · iexact Fb
          · iexact Res
    · iexfalso
      iapply gmb_tok_excl (S := S) (T := T) (W := W) γc $$ Tc Tc'

/-- `guarded_bor.gmb_b_uniq_intro`. -/
theorem gmb_b_uniq_intro (γ : GmbName) (R : T → IProp GF) (t : T) :
    ⊢ iprop(gmbB γ t -∗ (R t -∗ gmbBUniq ce γ R)) := by
  iintro B HR
  unfold gmbBUniq
  ileft
  iexists t
  isplitl [B]
  · iexact B
  · iexact HR

/-- `guarded_bor.gmb_b_uniq_claim`. -/
theorem gmb_b_uniq_claim (γ : GmbName) (R : T → IProp GF) :
    ⊢ iprop(gmbClaim ce γ R -∗ gmbBUniq ce γ R) := by
  iintro C
  unfold gmbBUniq
  iright
  iexact C

/-- `guarded_bor.gmb_b_uniq_settle`.

A permission that may still be a claim gives the eager permission. -/
theorem gmb_b_uniq_settle [∀ s t w, Timeless (ce s t w)] (E : CoPset) (γ : GmbName)
    (R : T → IProp GF)
    (hmask : (((↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)) ∪ (↑gmbN : CoPset))
      ∪ γ.gmb_bmask ⊆ E) :
    ⊢ iprop(gmbInv ce γ -∗ gmbBUniq ce γ R ={E}=∗ (∃ t : T, gmbB γ t ∗ R t)) := by
  iintro #GI U
  iunfold gmbBUniq at U
  icases U with (B | C)
  · iapply fupd_intro
    iexact B
  · iapply gmb_claim_take ce E γ R hmask $$ GI C

/-! ### (L3) Mutable lends of full borrows -/

/-- `guarded_bor.gmb_lend_later`.

(L3) Mutable.  The guard of `gmbA γ s` comes from the owner's share.  Its step-index `n`
is arbitrary (it is stored in `gmbOtherInv` for (L1)); the credits `£ n` pay for it, the
credits `£ (1 + n)` are prepaid for (L1).

**Deviation from Rocq: the extra instance hypothesis `[OrdIncN (IResUR GF)]`.**  Rocq's
`gmb_lend_later` carries no such hypothesis.  It is inherited here from
`llftl_bor_acc_special` (`VerusBelt/Lifetime/LifetimeFull/Borrows.lean`), which in
turn inherits it from `llftl_sep_join`: iris-lean's `∗` decomposes *below* the ORA order,
so Split-Own (`FactoringProps.own_separates_out`, hence `Guard/Laws.lean`'s whole `Point`
section) genuinely needs `[OrdIncN M]`, and `OrdIncN (IResUR GF)` is **not** synthesizable
from iris-lean's bundle interface (`GFunctor` records only `contractive` and `affine`; see
`Internal/FactoringUPred.lean`).  It is satisfiable, not vacuous: discharge it at a concrete
bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.  Cf. `Protocol.lean`'s
`sp_exchange_with_extra_guard*` for the same deviation, documented the same way. -/
theorem gmb_lend_later [∀ s t w, Timeless (ce s t w)] [OrdIncN (IResUR GF)] (E : CoPset)
    (γ : GmbName)
    (κ : Lft) (s : S) (n : Nat) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n) -∗ fullBor κ iprop(∃ t : T, gmbB γ t)
      -∗ (llftAlive (GF := GF) κ ={E}=∗ (fullBor κ iprop(∃ t : T, gmbC ce s t)
          ∗ llftAlive κ))) := by
  iintro #LFT #GI #Ga Lc Pre Bor Alive
  imod (llftl_bor_acc_special E iprop(∃ t : T, gmbB γ t) κ hmask) $$ LFT Bor Alive
    with ⟨Fb, Tok, Close⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Fb with ⟨%t, >Fb⟩
  imod (gmb_lend_start ce E γ κ s t n hmask) $$ LFT GI Ga Lc Pre Tok Fb with ⟨C, Fout⟩
  ihave Cl := Close $$ %(iprop(∃ t' : T, gmbC ce s t') : IProp GF)
  ihave H : iprop(|={(↑Nllft : CoPset)}=> (fullBor κ (iprop(∃ t' : T, gmbC ce s t') : IProp GF)
      ∗ llftAlive (GF := GF) κ)) $$ [Cl Fout C]
  · iapply Cl
    isplitl [Fout]
    · inext
      iintro ⟨C2, -⟩
      imod (later_exists_except0 (PROP := IProp GF)) $$ C2 with ⟨%t', >C2⟩
      imod (gmb_lend_stop ce γ κ s t') $$ GI Fout C2 with ⟨Fb2, Tok2⟩
      imodintro
      isplitl [Fb2]
      · inext
        iexists t'
        iexact Fb2
      · iexact Tok2
    · inext
      iexists t
      iexact C
  · imod (fupd_mask_mono (PROP := IProp GF) (E1 := (↑Nllft : CoPset)) (E2 := E) hmask) $$ H
      with H2
    imodintro
    iexact H2

/-- `guarded_bor.gmb_lend_guarded_later`.

(L3), guarded: the lifetime is held through a guard `G &&> llftAlive κ`.

**Deviation from Rocq: the extra instance hypothesis `[OrdIncN (IResUR GF)]`.**  Rocq's
`gmb_lend_guarded_later` carries no such hypothesis.  It is inherited here from
`llftl_bor_acc_special_guarded` (`VerusBelt/Lifetime/LifetimeFull/Borrows.lean`), which in
turn inherits it from `llftl_sep_join`: iris-lean's `∗` decomposes *below* the ORA order,
so Split-Own (`FactoringProps.own_separates_out`, hence `Guard/Laws.lean`'s whole `Point`
section) genuinely needs `[OrdIncN M]`, and `OrdIncN (IResUR GF)` is **not** synthesizable
from iris-lean's bundle interface (`GFunctor` records only `contractive` and `affine`; see
`Internal/FactoringUPred.lean`).  It is satisfiable, not vacuous: discharge it at a concrete
bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.  Cf. `Protocol.lean`'s
`sp_exchange_with_extra_guard*` for the same deviation, documented the same way. -/
theorem gmb_lend_guarded_later [∀ s t w, Timeless (ce s t w)] [OrdIncN (IResUR GF)]
    (E : CoPset) (G : IProp GF)
    (γ : GmbName) (κ : Lft) (s : S) (n : Nat) [Timeless G]
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n) -∗ fullBor κ iprop(∃ t : T, gmbB γ t)
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive (GF := GF) κ)
      -∗ (G ={E}=∗ (fullBor κ iprop(∃ t : T, gmbC ce s t) ∗ G))) := by
  iintro #LFT #GI #Ga Lc Pre Bor #Gk HG
  imod (llftl_bor_acc_special_guarded E G κ iprop(∃ t : T, gmbB γ t) hmask)
    $$ LFT Bor Gk HG with ⟨Fb, Tok, Close⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Fb with ⟨%t, >Fb⟩
  imod (gmb_lend_start ce E γ κ s t n hmask) $$ LFT GI Ga Lc Pre Tok Fb with ⟨C, Fout⟩
  ihave Cl := Close $$ %(iprop(∃ t' : T, gmbC ce s t') : IProp GF)
  ihave H : iprop(|={(↑Nllft : CoPset)}=> (fullBor κ (iprop(∃ t' : T, gmbC ce s t') : IProp GF)
      ∗ G)) $$ [Cl Fout C]
  · iapply Cl
    isplitl [Fout]
    · inext
      iintro C2
      imod (later_exists_except0 (PROP := IProp GF)) $$ C2 with ⟨%t', >C2⟩
      imod (gmb_lend_stop ce γ κ s t') $$ GI Fout C2 with ⟨Fb2, Tok2⟩
      imodintro
      isplitl [Fb2]
      · inext
        iexists t'
        iexact Fb2
      · iexact Tok2
    · inext
      iexists t
      iexact C
  · imod (fupd_mask_mono (PROP := IProp GF) (E1 := (↑Nllft : CoPset)) (E2 := E) hmask) $$ H
      with H2
    imodintro
    iexact H2

/-- `guarded_bor.gmb_lend_guarded_lazy`.

Lazy (L3), guarded: the permission may still be a claim (it is settled first), and the
back-map stores the final contents `Q` lazily, with the settle law `Law`
(`gmb_lend_stop_lazy`): the lender's inheritance is a claim.

**Deviation from Rocq: the extra instance hypothesis `[OrdIncN (IResUR GF)]`.**  Rocq's
`gmb_lend_guarded_lazy` carries no such hypothesis.  It is inherited here from
`llftl_bor_acc_special_guarded_dead` (`VerusBelt/Lifetime/LifetimeFull/Borrows.lean`), which in
turn inherits it from `llftl_sep_join`: iris-lean's `∗` decomposes *below* the ORA order,
so Split-Own (`FactoringProps.own_separates_out`, hence `Guard/Laws.lean`'s whole `Point`
section) genuinely needs `[OrdIncN M]`, and `OrdIncN (IResUR GF)` is **not** synthesizable
from iris-lean's bundle interface (`GFunctor` records only `contractive` and `affine`; see
`Internal/FactoringUPred.lean`).  It is satisfiable, not vacuous: discharge it at a concrete
bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.  Cf. `Protocol.lean`'s
`sp_exchange_with_extra_guard*` for the same deviation, documented the same way. -/
theorem gmb_lend_guarded_lazy [∀ s t w, Timeless (ce s t w)] [OrdIncN (IResUR GF)]
    (E : CoPset) (G : IProp GF)
    (γ : GmbName) (κ : Lft) (s : S) (n : Nat) (Q : IProp GF) (R : T → IProp GF)
    [Timeless G]
    (hmask : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> gmbA γ s)
      -∗ £ n -∗ £ (1 + n) -∗ £ 1 -∗ £ 4 -∗ fullBor κ (gmbBUniq ce γ R)
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive (GF := GF) κ)
      -∗ G -∗ (∀ t : T, R t -∗ (gmbC ce s t ={E}=∗ (▷ Q)))
      -∗ (□ (Q -∗ (gmbBdead κ ={γ.gmb_bmask}=∗ (∃ t : T, gmbC ce s t ∗ R t)))
          ={E}=∗ (fullBor κ Q ∗ G))) := by
  have hNllftE : (↑Nllft : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_left Iris.Std.LawfulSet.union_subset_left) hmask
  have hgmbNE : (↑gmbN : CoPset) ⊆ E :=
    Iris.Std.LawfulSet.subset_trans (Iris.Std.LawfulSet.subset_trans
      Iris.Std.LawfulSet.union_subset_right Iris.Std.LawfulSet.union_subset_left) hmask
  have hbmaskE : γ.gmb_bmask ⊆ E :=
    Iris.Std.LawfulSet.subset_trans Iris.Std.LawfulSet.union_subset_right hmask
  have hUU2sub : (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) ⊆ (↑Nllft : CoPset) := by
    intro x hx
    rcases Iris.Std.LawfulSet.mem_union.mp hx with h | h
    · exact nllftUsr_sub_nllft x h
    · exact nllftUsr2_sub_nllft x h
  have hsettle : (((↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)) ∪ (↑gmbN : CoPset))
      ∪ γ.gmb_bmask ⊆ E := by
    intro x hx
    rcases Iris.Std.LawfulSet.mem_union.mp hx with h | h
    · rcases Iris.Std.LawfulSet.mem_union.mp h with h2 | h2
      · exact hNllftE x (hUU2sub x h2)
      · exact hgmbNE x h2
    · exact hbmaskE x h
  iintro #LFT #GI #Ga Lc Pre Lc1 Lz Bor #Gk HG ToQ #Law
  imod (llftl_bor_acc_special_guarded_dead E G κ (gmbBUniq ce γ R) hNllftE)
    $$ LFT Bor Gk HG with ⟨Fb, Tok, Close⟩
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := E)) $$ Lc1 Fb with Fb2
  imod (gmb_b_uniq_settle ce E γ R hsettle) $$ GI Fb2 with ⟨%t, B, Res⟩
  imod (gmb_lend_start_lazy ce E γ κ s t n hNllftE) $$ LFT GI Ga Lc Pre Lz Tok B
    with ⟨C, Lent⟩
  ihave Q2 := ToQ $$ %t
  imod Q2 $$ Res C with HQ
  ihave Cl := Close $$ %Q
  ihave H : iprop(|={(↑Nllft : CoPset)}=> (fullBor κ Q ∗ G)) $$ [Cl Lent HQ]
  · iapply Cl
    isplitl [Lent]
    · inext
      iintro ⟨HQ2, Dead⟩
      ihave Dead2 : gmbBdead (GF := GF) κ $$ [Dead]
      · unfold gmbBdead
        iexact Dead
      · imod (gmb_lend_stop_lazy ce γ κ s Q R) $$ GI Lent HQ2 Dead2 Law
          with ⟨ClJ, Tok2⟩
        imodintro
        isplitl [ClJ]
        · inext
          unfold gmbBUniq
          iright
          iexact ClJ
        · iexact Tok2
    · iexact HQ
  · imod (fupd_mask_mono (PROP := IProp GF) (E1 := (↑Nllft : CoPset)) (E2 := E) hNllftE)
      $$ H with H2
    imodintro
    iexact H2

/-- `guarded_bor.gmb_lend`.  (L3) with a guard at step-index 0.

**Deviation from Rocq: the extra instance hypothesis `[OrdIncN (IResUR GF)]`.**  Rocq's
`gmb_lend` carries no such hypothesis.  It is inherited here from
`llftl_bor_acc_special` (`VerusBelt/Lifetime/LifetimeFull/Borrows.lean`), which in
turn inherits it from `llftl_sep_join`: iris-lean's `∗` decomposes *below* the ORA order,
so Split-Own (`FactoringProps.own_separates_out`, hence `Guard/Laws.lean`'s whole `Point`
section) genuinely needs `[OrdIncN M]`, and `OrdIncN (IResUR GF)` is **not** synthesizable
from iris-lean's bundle interface (`GFunctor` records only `contractive` and `affine`; see
`Internal/FactoringUPred.lean`).  It is satisfiable, not vacuous: discharge it at a concrete
bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.  Cf. `Protocol.lean`'s
`sp_exchange_with_extra_guard*` for the same deviation, documented the same way.  (`gmb_lend` is a one-liner on
`gmb_lend_later`, so it inherits the hypothesis from there.) -/
theorem gmb_lend [∀ s t w, Timeless (ce s t w)] [OrdIncN (IResUR GF)] (E : CoPset)
    (γ : GmbName) (κ : Lft)
    (s : S) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> gmbA γ s)
      -∗ £ 1 -∗ fullBor κ iprop(∃ t : T, gmbB γ t)
      -∗ (llftAlive (GF := GF) κ ={E}=∗ (fullBor κ iprop(∃ t : T, gmbC ce s t)
          ∗ llftAlive κ))) := by
  iintro #LFT #GI #Ga Pre Bor Alive
  imod (lc_zero (PROP := IProp GF)) with Lc
  have hlat : ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> gmbA γ s)
      -∗ £ 0 -∗ £ 1 -∗ fullBor κ iprop(∃ t : T, gmbB γ t)
      -∗ (llftAlive (GF := GF) κ ={E}=∗ (fullBor κ iprop(∃ t : T, gmbC ce s t)
          ∗ llftAlive κ))) := gmb_lend_later ce E γ κ s 0 hmask
  iapply hlat $$ LFT GI Ga Lc Pre Bor Alive

/-- `guarded_bor.gmb_lend_guarded`.

**Deviation from Rocq: the extra instance hypothesis `[OrdIncN (IResUR GF)]`.**  Rocq's
`gmb_lend_guarded` carries no such hypothesis.  It is inherited here from
`llftl_bor_acc_special_guarded` (`VerusBelt/Lifetime/LifetimeFull/Borrows.lean`), which in
turn inherits it from `llftl_sep_join`: iris-lean's `∗` decomposes *below* the ORA order,
so Split-Own (`FactoringProps.own_separates_out`, hence `Guard/Laws.lean`'s whole `Point`
section) genuinely needs `[OrdIncN M]`, and `OrdIncN (IResUR GF)` is **not** synthesizable
from iris-lean's bundle interface (`GFunctor` records only `contractive` and `affine`; see
`Internal/FactoringUPred.lean`).  It is satisfiable, not vacuous: discharge it at a concrete
bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.  Cf. `Protocol.lean`'s
`sp_exchange_with_extra_guard*` for the same deviation, documented the same way.  (`gmb_lend_guarded`
is a one-liner on `gmb_lend_guarded_later`, so it inherits the hypothesis from there.) -/
theorem gmb_lend_guarded [∀ s t w, Timeless (ce s t w)] [OrdIncN (IResUR GF)] (E : CoPset)
    (G : IProp GF)
    (γ : GmbName) (κ : Lft) (s : S) [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> gmbA γ s)
      -∗ £ 1 -∗ fullBor κ iprop(∃ t : T, gmbB γ t)
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive (GF := GF) κ)
      -∗ (G ={E}=∗ (fullBor κ iprop(∃ t : T, gmbC ce s t) ∗ G))) := by
  iintro #LFT #GI #Ga Pre Bor #Gk HG
  imod (lc_zero (PROP := IProp GF)) with Lc
  have hlat : ⊢ iprop(llftCtx (GF := GF) -∗ gmbInv ce γ
      -∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> gmbA γ s)
      -∗ £ 0 -∗ £ 1 -∗ fullBor κ iprop(∃ t : T, gmbB γ t)
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive (GF := GF) κ)
      -∗ (G ={E}=∗ (fullBor κ iprop(∃ t : T, gmbC ce s t) ∗ G))) :=
    gmb_lend_guarded_later ce E G γ κ s 0 hmask
  iapply hlat $$ LFT GI Ga Lc Pre Bor Gk HG

end GuardedBor

/-- `guarded_bor.gmb_b_shr` (Rocq: `Notation gmb_b_shr := gmb_b (only parsing)`).

The permission with the contents held eagerly by the instance ((L2) takes it): it is
`gmbB` itself; `gmbBUniq` may still be a claim. -/
abbrev gmbBShr := @gmbB

end VerusBelt.Lifetime

