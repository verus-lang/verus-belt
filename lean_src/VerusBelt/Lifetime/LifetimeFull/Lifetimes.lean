/-
Port of `src/lambda_verus/lifetime/lifetime_full.v` (lines 1–900) from the VerusBelt
Rocq development.
-/
module

public import Iris
public import VerusBelt.Lifetime.Internals
public import VerusBelt.Guarding.Guard
public import VerusBelt.Guarding.Lib.Boxes
public import VerusBelt.Guarding.Internal.AuthFragUtil
public import VerusBelt.Guarding.FactoringProps
public import VerusBelt.Guarding.Tactics

@[expose] public section

/-!
# `lifetime_full` — the Leaf Lifetime Logic, part 1: lifetimes and tokens

This is the first half of `src/lambda_verus/lifetime/lifetime_full.v` (lines 1–900): the
lifetime type `Lft`, the tokens `llftAlive` / `llftDead`, the context `llftCtx`, lifetime
inclusion `llftIncl`, and the begin/end/eternalize/shared-borrow rules.  The borrow layer
(`Idx`, indexed borrows, full borrows — Rocq lines 900–2599) lives in a sibling module.

Based on RustBelt's lifetime logic, but incorporating Leaf's guarding operator to handle
both shared borrows and lifetime inclusions.

## Porting notes

* **`llft_logicΣ` / `subG_lt_logicΣ` are not ported.**  As everywhere else in this
  development they are superseded by Lean's direct `ElemG` typeclass synthesis (the same
  decision as in `VerusBelt/Lifetime/Internals/Ra.lean` and
  `VerusBelt/Guarding/Lib/Lifetime.lean`).  `llft_logicGpreS` becomes `LlftLogicGpreS`
  and `llft_logicGS` becomes `LlftLogicGS`; the five ghost names are read off with
  `llftName GF`, `oName GF`, `dName GF`, `spName GF`, `lkName GF`, which take `GF`
  **explicitly** because it occurs in `GName` only through the instance argument.
* Rocq's `invGS Σ` is `InvGS GF` (= `InvGS_gen .hasLC GF`).  The `lifetime_internals`
  layer is stated at the more general `InvGS_gen hlc GF`, and `hlc` is an `outParam`, so
  its lemmas apply directly.  `InvGS` (rather than `InvGS_gen hlc`) is required here
  because `£`-elimination (`lc_fupd_elim_later`, `lc_fupd_add_laterN`) needs it.
* **Rocq's notations `@[ κ ]` and `[† κ ]` cannot be reproduced**: `@[` is Lean's
  attribute syntax.  They are written out as `llftAlive κ` / `llftDead κ`.  The infix
  `⊓` (Rocq's `Meet lft` instance) and `⊑` (lifetime inclusion) are kept as *scoped*
  notations in `VerusBelt.Lifetime`.
* Rocq `seal`/`unseal` (`special_open`, `llft_alive`, `llft_dead`, `llft_ctx`) becomes a
  plain `def` plus an `_unseal` equation that holds by `rfl`, exactly as
  `VerusBelt.Guarding.guards` does.  Rocq's `Local Ltac unseal` has no analogue; the
  proofs `unfold`/`iunfold` the definitions instead.
* `lft := gset nat` is `Lft := Std.ExtTreeSet Nat compare`.  Rocq's
  `set_map LtAtomSwell κ : gset lt_atom` is `Iris.Std.FiniteSet.map` with the target set
  type pinned; it is wrapped as `setMapSwell` (the target type `LtAtomSet` occurs only in
  the result, so it has to be pinned at every use site).
* `gmultiset lft` is `LftMS := Iris.Std.ListPerm Lft` and the camera `gmultisetUR lft` is
  `LftMSRa := Iris.LeibnizMultiSet LftMS`; `authR (gmultisetUR lft)` as a *functor* is
  `AuthCF LftMSRa` (see `VerusBelt/Guarding/Internal/AuthFragUtil.lean`).  Rocq's
  `list_to_set_disj E.*1` is `Iris.Std.ListPerm.ofList (E.map Prod.fst)`.
* The namespaces `Nllft`, `NllftG`, `NllftUsr`, `NllftUsr2`, `NllftO` are *re-definitions*
  of the ones in `lifetime_internals/inv.v`, letter for letter.  Rather than shadow them,
  this file re-exports the `Internals` ones under the same names (they are literally the
  same `Namespace`s), so that `Nmain`/`Nbox` — which `lifetime_full.v` takes from `inv.v`
  — stay consistent with them.
* `pers_dead2` is a `Local Instance` in Rocq that re-declares `Internals`' `pers_dead2`
  inside the section.  `VerusBelt/Lifetime/Internals/Ra.lean` already registers it as a
  global instance, so it is not re-declared here.

## Status

All declarations of `lifetime_full.v:1-900` are present with faithful statements, and all
of them are proved: there is no `sorry` and no `PORT-TODO` left in this file.  The four
workhorses that were open longest — `llftl_incl_dead_implies_dead_unswell_later`
(Rocq 334), `llftl_begin_maybe_swell'` (Rocq 558), `spec_collect` (Rocq 630) and
`llftl_end_maybe_swell'` (Rocq 660) — are closed, and with them their five dependents
`llftl_incl_dead_implies_dead_unswell`, `llftl_incl_dead_implies_dead`, `llftl_begin'`,
`llftl_begin` and `llftl_end'`.  Verified with `#print axioms`: every declaration of this
file depends only on `[propext, Classical.choice, Quot.sound]`, i.e. no `sorryAx`.
-/

namespace VerusBelt.Lifetime

open Iris hiding box slice SliceName
open Iris.BI Iris.Std OFE Iris.Auth
open Iris.BI.BigSepS Iris.BI.BigSepL
open VerusBelt.Guarding
open VerusBelt.Guarding.Internal (AuthCF)
open VerusBelt.Guarding.Lib (slice box)
open VerusBelt.Lifetime.Internals hiding LlftLogicGS Nllft NllftG NllftUsr NllftUsr2 NllftO

local stepindex Nat

/-! ## Lifetimes

Rocq defines `lft` *inside* `Section LlftLogic`, after the `llft_logicG*` classes; in Lean
the classes mention `gmultiset lft`, so `Lft` has to come first. -/

/-- `lifetime_full.lft`.

A lifetime is a `gset nat`.  Although this should technically be an implementation
detail, it makes it easy to export the basic properties of `Lft` (decidable equality,
countability) and of `⊓` (associativity, commutativity). -/
abbrev Lft := Std.ExtTreeSet Nat compare

/-- Rocq `gmultiset lft`. -/
abbrev LftMS := Iris.Std.ListPerm Lft

/-- Rocq `gmultisetUR lft`, the camera. -/
abbrev LftMSRa := Iris.LeibnizMultiSet LftMS

/-! ## The ghost-state classes -/

/-- `lifetime_full.llft_logicGpreS`. -/
class LlftLogicGpreS (GF : BundledGFunctors) where
  llft_logic_inG : Internals.LlftLogicGS GF
  llft_boxG : Iris.BoxG GF
  llft_specialG : ElemG GF (AuthCF LftMSRa)

attribute [reducible, instance] LlftLogicGpreS.llft_logic_inG LlftLogicGpreS.llft_boxG
  LlftLogicGpreS.llft_specialG

/-- `lifetime_full.llft_logicGS` (Rocq constructor `LlftLogicG`). -/
class LlftLogicGS (GF : BundledGFunctors) where
  llft_in_preG : LlftLogicGpreS GF
  llft_name : GName
  o_name : GName
  d_name : GName
  sp_name : GName
  lk_name : GName

attribute [reducible, instance] LlftLogicGS.llft_in_preG

section Names

variable (GF : BundledGFunctors) [L : LlftLogicGS GF]

/-- `lifetime_full.llft_name`.  `GF` is explicit: it occurs in the type `GName` only
through the instance argument, so Lean cannot infer it. -/
abbrev llftName : GName := L.llft_name

/-- `lifetime_full.o_name`. -/
abbrev oName : GName := L.o_name

/-- `lifetime_full.d_name`. -/
abbrev dName : GName := L.d_name

/-- `lifetime_full.sp_name`. -/
abbrev spName : GName := L.sp_name

/-- `lifetime_full.lk_name`. -/
abbrev lkName : GName := L.lk_name

end Names

/-! ## A set-theoretic helper -/

/-- `lifetime_full.subseteq_not_subseteq_inter_ne`.

A helper for the choice of a dead atom of a lifetime that is not alive: Rocq's
`set_solver` takes about 10 s on it in the contexts below. -/
theorem subseteq_not_subseteq_inter_ne (A B C : LtAtomSet)
    (hsub : A ⊆ B ∪ C) (hnsub : ¬ (A ⊆ B)) : A ∩ C ≠ ∅ := by
  intro hemp
  refine hnsub fun x hx => ?_
  rcases LawfulSet.mem_union.mp (hsub x hx) with h | h
  · exact h
  · exact absurd (LawfulSet.eq_empty_iff.mp hemp x)
      (fun hn => hn (LawfulSet.mem_inter.mpr ⟨hx, h⟩))

/-- A set-level helper for the `solve_ndisj` obligations below: Rocq's mask bookkeeping
`↑N ⊆ E ∖ ↑N'` always factors as "included, and disjoint from what was removed". -/
private theorem subset_diff_of {S A : Type _} [Iris.Std.LawfulSet S A] {X Y Z : S}
    (hsub : X ⊆ Z) (hdisj : X ## Y) : X ⊆ Z \ Y :=
  fun x hx => LawfulSet.mem_diff.mpr ⟨hsub x hx, fun hy => hdisj x ⟨hx, hy⟩⟩

/-! ## Namespaces

These are the namespaces to know about as the user of the logic.  All view shifts take
place at `↑Nllft` and all guards (e.g., in lifetime inclusions) take place at `↑NllftG`.

`lifetime_full.v` re-defines `Nllft`, `NllftG`, `NllftUsr`, `NllftUsr2` and `NllftO`
identically to `lifetime_internals/inv.v`; here they are re-exported. -/

/-- `lifetime_full.Nllft` (= `Internals.Nllft` = `nroot .@ "leaf_lifetime_logic"`). -/
abbrev Nllft : Namespace := Internals.Nllft

/-- `lifetime_full.NllftG`
(= `Internals.NllftG` = `nroot .@ "leaf_lifetime_logic" .@ "guarding"`). -/
abbrev NllftG : Namespace := Internals.NllftG

/-- `lifetime_full.NllftUsr`
(= `Internals.NllftUsr` = `nroot .@ "leaf_lifetime_logic" .@ "user"`). -/
abbrev NllftUsr : Namespace := Internals.NllftUsr

/-- `lifetime_full.NllftUsr2`
(= `Internals.NllftUsr2` = `nroot .@ "leaf_lifetime_logic" .@ "guarding" .@ "user"`). -/
abbrev NllftUsr2 : Namespace := Internals.NllftUsr2

/-- `lifetime_full.NllftO`
(= `Internals.NllftO` = `nroot .@ "leaf_lifetime_logic" .@ "other"`).

The namespace of the part of the model outside `NllftG`; it appears in the mask of
`llftl_special_open_guard`. -/
abbrev NllftO : Namespace := Internals.NllftO

/-! ## Lifetime intersection -/

/-- `lifetime_full.llft_intersect`.

stdpp's `Meet lft` instance.  iris-lean has no `Meet`/`⊓` class, so this is a plain
definition with a scoped infix notation. -/
def llftIntersect (κ1 κ2 : Lft) : Lft := κ1 ∪ κ2

@[inherit_doc] scoped infixl:68 " ⊓ " => llftIntersect

/-- `lifetime_full.llft_empty`. -/
def llftEmpty : Lft := ∅

/-- Rocq's `set_map LtAtomSwell κ : gset lt_atom`.

The target set type occurs only in the result, so `Iris.Std.FiniteSet.map`'s `S'` has to
be pinned; this wrapper does it once. -/
abbrev setMapSwell (κ : Lft) : LtAtomSet :=
  Iris.Std.FiniteSet.map (S' := LtAtomSet) LtAtomSwell κ

/-- `lifetime_full.atom_unwrap`. -/
def atomUnwrap (atom : LtAtom) : Nat :=
  match atom with
  | LtAtomSwell k => k
  | LtAtomNotSwell k => k

/-- Rocq's `set_map atom_unwrap s : gset nat`. -/
abbrev setMapUnwrap (s : LtAtomSet) : Lft :=
  Iris.Std.FiniteSet.map (S' := Lft) atomUnwrap s

/-! ### `set_map` helpers

These are `Local Lemma`s inside Rocq's `Section LlftLogic`, but they do not mention `Σ`,
so they are stated here, outside the section. -/

/-- `lifetime_full.set_map_inter`. -/
theorem set_map_inter (κ1 κ2 : Lft) :
    setMapSwell (κ1 ⊓ κ2) = setMapSwell κ1 ∪ setMapSwell κ2 :=
  Iris.Std.FiniteSet.map_union (S' := LtAtomSet) LtAtomSwell κ1 κ2

/-- `lifetime_full.set_map_singleton`. -/
theorem set_map_singleton (x : Nat) :
    setMapSwell ({x} : Lft) = ({LtAtomSwell x} : LtAtomSet) :=
  Iris.Std.FiniteSet.map_singleton (S' := LtAtomSet) LtAtomSwell x

/-- `lifetime_full.swell_set_set_map`. -/
theorem swell_set_set_map (κ : Lft) : swellSet (setMapSwell κ) := by
  intro x hx
  obtain ⟨k, heq, -⟩ := (Iris.Std.FiniteSet.mem_map (S' := LtAtomSet) _ _ _).mp hx
  rw [← heq]
  rfl

/-- `lifetime_full.atom_not_in_swell`. -/
theorem atom_not_in_swell (k : Nat) (s : LtAtomSet) (hk : k ∉ setMapUnwrap s) :
    LtAtomSwell k ∉ s := fun hb =>
  hk ((Iris.Std.FiniteSet.mem_map (S' := Lft) _ _ _).mpr ⟨LtAtomSwell k, rfl, hb⟩)

/-- `lifetime_full.atom_not_in_not_swell`. -/
theorem atom_not_in_not_swell (k : Nat) (s : LtAtomSet) (hk : k ∉ setMapUnwrap s) :
    LtAtomNotSwell k ∉ s := fun hb =>
  hk ((Iris.Std.FiniteSet.mem_map (S' := Lft) _ _ _).mpr ⟨LtAtomNotSwell k, rfl, hb⟩)

section Plumbing

variable {GF : BundledGFunctors}

local bi (IProp GF)

/-! ### Plumbing

`VerusBelt/Guarding/Guard/Laws.lean` keeps these `private`, so they are re-derived here
(see the note in `PORTING.md`). -/

/-- `⊢ A` and `A ⊢ B` give `⊢ A -∗ B`. -/
private theorem valid_wand {A B : IProp GF} (h : A ⊢ B) : ⊢ iprop(A -∗ B) :=
  BI.wand_intro (emp_sep.mp.trans h)

/-- `⊢ A` gives `⊢ □ A`. -/
private theorem valid_intuitionistically {A : IProp GF} (h : ⊢ A) : ⊢ iprop(□ A) :=
  intuitionistically_emp.mpr.trans (intuitionistically_mono h)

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

/-- Feed an unconditionally valid `A` into the left-hand side of `A ∗ B ⊢ C`. -/
private theorem use_valid_left {A B C : IProp GF} (hA : ⊢ A) (h : iprop(A ∗ B) ⊢ C) :
    B ⊢ C :=
  emp_sep.mpr.trans ((sep_mono_left hA).trans h)

/-- Feed an unconditionally valid `B` into the right-hand side of `A ∗ B ⊢ C`. -/
private theorem use_valid_right {A B C : IProp GF} (hB : ⊢ B) (h : iprop(A ∗ B) ⊢ C) :
    A ⊢ C :=
  sep_emp.mpr.trans ((sep_mono_right hB).trans h)

/-- Turn an `A ∗ B ⊢ C` into Rocq's `⊢ A -∗ B -∗ C` spelling. -/
private theorem wand_of_sep₂ {A B C : IProp GF} (h : iprop(A ∗ B) ⊢ C) :
    ⊢ iprop(A -∗ B -∗ C) :=
  BI.wand_intro (emp_sep.mp.trans (BI.wand_intro h))

/-- Turn an `A ∗ B ∗ C ⊢ D` into Rocq's `⊢ A -∗ B -∗ C -∗ D` spelling. -/
private theorem wand_of_sep₃ {A B C D : IProp GF} (h : iprop(A ∗ B ∗ C) ⊢ D) :
    ⊢ iprop(A -∗ B -∗ C -∗ D) :=
  wand_of_sep₂ (BI.wand_intro (sep_assoc.mp.trans h))

end Plumbing

section LlftLogic

variable {GF : BundledGFunctors} [L : LlftLogicGS GF] [InvGS GF]

local bi (IProp GF)

/-! ## The sealed definitions -/

/-- `lifetime_full.llft_alive_def'`. -/
def llftAliveDef' (lt : LtAtomSet) : IProp GF :=
  iprop([∗set] k ∈ lt, Alive (GF := GF) (llftName GF) k)

/-- `lifetime_full.llft_dead_def'`. -/
def llftDeadDef' (lt : LtAtomSet) : IProp GF :=
  iprop(∃ k, ⌜k ∈ lt⌝ ∗ Dead (GF := GF) (llftName GF) k)

omit [InvGS GF] in
/-- Lean-side plumbing: Rocq sees `llft_dead_def'` through its (transparent) definition;
in Lean the `def` blocks instance search. -/
instance pers_llftDeadDef' (lt : LtAtomSet) : Persistent (llftDeadDef' (GF := GF) lt) := by
  unfold llftDeadDef'; infer_instance

omit [InvGS GF] in
/-- Lean-side plumbing: Rocq sees `llft_dead_def'` through its (transparent) definition;
in Lean the `def` blocks instance search. -/
instance timeless_llftDeadDef' (lt : LtAtomSet) : Timeless (llftDeadDef' (GF := GF) lt) := by
  unfold llftDeadDef'
  haveI : ∀ k : LtAtom, Timeless (Dead (GF := GF) (llftName GF) k) :=
    fun _ => by unfold Dead iOwnLt; infer_instance
  infer_instance

/-- `lifetime_full.llft_alive_def'`. -/
def llftAliveDef (κ : Lft) : IProp GF :=
  iprop([∗set] k ∈ κ, Alive (GF := GF) (llftName GF) (LtAtomSwell k))

/-- `lifetime_full.llft_dead_def`. -/
def llftDeadDef (κ : Lft) : IProp GF :=
  iprop(∃ k, ⌜k ∈ κ⌝ ∗ Dead (GF := GF) (llftName GF) (LtAtomSwell k))

/-- `lifetime_full.special_open_def`.

The tokens of special openings (`llftl_bor_acc_special`) are fragments of an
authoritative multiset of lifetimes, one element per token in circulation. -/
def specialOpenDef (κ : Lft) : IProp GF :=
  iOwn (F := AuthCF LftMSRa) (spName GF) (◯ (LeibnizMultiSet.ofSet ({κ} : LftMS)))

/-- `lifetime_full.special_open`.

The token of a special opening of a borrow at `κ` (see `llftl_bor_acc_special`).  It is
timeless but not persistent.  As long as it is held, `κ` is alive
(`llftl_special_open_guard`). -/
def specialOpen (κ : Lft) : IProp GF := specialOpenDef κ

omit [InvGS GF] in
/-- `lifetime_full.special_open_unseal`. -/
theorem specialOpen_unseal {κ : Lft} : specialOpen (GF := GF) κ = specialOpenDef κ := rfl

/-- `lifetime_full.timeless_special_open`. -/
instance timeless_special_open (κ : Lft) : Timeless (specialOpen (GF := GF) κ) := by
  unfold specialOpen specialOpenDef; infer_instance

/-- `lifetime_full.spec_inv`.

The registry of special tokens, stored in the `Nmain` invariant next to the alive/dead
registry `sa`.

Each token in circulation has an entry `(κ, sn)`: a reverse borrow `Borrow ∅ κ` at `sn`
whose contents is a token `specialOpen κ`.  When `κ` ends, the model's own invariant
guarantees that this slot is full: the token has been returned by the back-map chain.
The end procedure (`llftl_end_maybe_swell'`) collects the tokens from these slots.

The certificate: either every registered `κ` is alive (and both halves of the lock
`lkName` are here, at `none`), or an end of `k` is in progress: the end procedure holds
one half of the lock at `some (k, alive')`, and the other half is here together with the
`NllftO` half of `Delayed (some (k, alive'))`; every registered `κ` is then alive or
contains `k`.  Since the closed `NllftO` invariant holds `Delayed none`, the second state
cannot be observed while `NllftO` is closed. -/
def specInv (sa : LtAtomSet) : IProp GF :=
  iprop(∃ E : List (Lft × SliceName),
    iOwn (F := AuthCF LftMSRa) (spName GF)
        (● (LeibnizMultiSet.ofSet (Iris.Std.ListPerm.ofList (E.map Prod.fst))))
      ∗ ([∗list] e ∈ E, ▷ (OwnBorState (GF := GF) (llftName GF) e.2
              (Borrow ∅ (setMapSwell e.1))
            ∗ slice Nbox e.2 (specialOpen e.1)))
      ∗ ((⌜∀ e, e ∈ E → setMapSwell e.1 ⊆ sa⌝
            ∗ Delayed (GF := GF) (lkName GF) none
            ∗ Delayed (GF := GF) (lkName GF) none)
        ∨ (∃ k alive', Delayed (GF := GF) (lkName GF) (some (k, alive'))
              ∗ Delayed (GF := GF) (dName GF) (some (k, alive'))
              ∗ ⌜∀ e, e ∈ E → setMapSwell e.1 ⊆ alive' ∪ {k}⌝)))

/-- `lifetime_full.llft_ctx_def`. -/
def llftCtxDef : IProp GF :=
  iprop(Iris.inv NllftO
      iprop(∃ outlives, £ 1 ∗ Delayed (GF := GF) (dName GF) none
        ∗ Outlives (oName GF) outlives
        ∗ ∃ m, £ m ∗ ∀ o, ⌜o ∈ outlives⌝ -∗
            (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&> Alive (llftName GF) o.2))
    ∗ (iprop(True) &&{(↑Nmain : CoPset)}&&>
        iprop(∃ sa sd blocked : LtAtomSet,
          LtState (GF := GF) (llftName GF) sa sd
            ∗ llftAliveDef' sa
            ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
            ∗ llftAliveDef' blocked
            ∗ specInv sa))
    -- a guard view of the `NllftO` invariant, used by `llftl_special_open_guard`
    ∗ (iprop(True) &&{(↑NllftO : CoPset)}&&>
        iprop(▷ (∃ outlives, £ 1 ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m, £ m ∗ ∀ o, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&> Alive (llftName GF) o.2)))))

/-! ## `big_sepS`/`dead` transfer along `set_map` -/

omit [InvGS GF] in
/-- `lifetime_full.big_sepS_set_map`. -/
theorem big_sepS_set_map (κ : Lft) :
    iprop([∗set] k ∈ setMapSwell κ, Alive (GF := GF) (llftName GF) k) ⊣⊢
      iprop([∗set] k ∈ κ, Alive (GF := GF) (llftName GF) (LtAtomSwell k)) := by
  induction κ using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    rw [show setMapSwell (∅ : Lft) = (∅ : LtAtomSet) from
      Iris.Std.FiniteSet.map_empty (S' := LtAtomSet) LtAtomSwell]
    exact (bigSepS_empty (PROP := IProp GF) (S := LtAtomSet)
        (Φ := fun k => Alive (GF := GF) (llftName GF) k)).trans
      (bigSepS_empty (PROP := IProp GF) (S := Lft)
        (Φ := fun k => Alive (GF := GF) (llftName GF) (LtAtomSwell k))).symm
  | hadd x T hx IH =>
    have hmap : setMapSwell (({x} : Lft) ∪ T) = ({LtAtomSwell x} : LtAtomSet) ∪ setMapSwell T :=
      (Iris.Std.FiniteSet.map_union (S' := LtAtomSet) LtAtomSwell {x} T).trans
        (congrArg (· ∪ setMapSwell T)
          (Iris.Std.FiniteSet.map_singleton (S' := LtAtomSet) LtAtomSwell x))
    rw [LawfulSet.insert_union, hmap]
    have hd1 : ({LtAtomSwell x} : LtAtomSet) ## setMapSwell T :=
      LawfulSet.disjoint_singleton_left.mpr fun h => by
        obtain ⟨y, hy, hyT⟩ := (Iris.Std.FiniteSet.mem_map (S' := LtAtomSet) _ _ _).mp h
        cases hy; exact hx hyT
    have hd2 : ({x} : Lft) ## T := LawfulSet.disjoint_singleton_left.mpr hx
    have hsing :
        iprop([∗set] k ∈ ({LtAtomSwell x} : LtAtomSet), Alive (GF := GF) (llftName GF) k) ⊣⊢
          iprop([∗set] k ∈ ({x} : Lft), Alive (GF := GF) (llftName GF) (LtAtomSwell k)) :=
      (bigSepS_singleton (PROP := IProp GF) (S := LtAtomSet)
          (Φ := fun k => Alive (GF := GF) (llftName GF) k) (x := LtAtomSwell x)).trans
        (bigSepS_singleton (PROP := IProp GF) (S := Lft)
          (Φ := fun k => Alive (GF := GF) (llftName GF) (LtAtomSwell k)) (x := x)).symm
    exact ((bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
          (Φ := fun k => Alive (GF := GF) (llftName GF) k) hd1).trans
        (sep_congr hsing IH)).trans
      (bigSepS_union (PROP := IProp GF) (S := Lft)
        (Φ := fun k => Alive (GF := GF) (llftName GF) (LtAtomSwell k)) hd2).symm

omit [InvGS GF] in
/-- `lifetime_full.dead_def_set_map`. -/
theorem dead_def_set_map (κ : Lft) :
    iprop(∃ k : Nat, ⌜k ∈ κ⌝ ∗ Dead (GF := GF) (llftName GF) (LtAtomSwell k)) ⊣⊢
      iprop(∃ k : LtAtom, ⌜k ∈ setMapSwell κ⌝ ∗ Dead (GF := GF) (llftName GF) k) := by
  constructor
  · iintro ⟨%k, %Hin, Dead⟩
    iexists (LtAtomSwell k)
    isplitl []
    · ipureintro
      exact Iris.Std.FiniteSet.mem_map (S' := LtAtomSet) _ _ _ |>.mpr ⟨k, rfl, Hin⟩
    · iexact Dead
  · iintro ⟨%k, %Hin, Dead⟩
    obtain ⟨x, Heq, Hin'⟩ := (Iris.Std.FiniteSet.mem_map (S' := LtAtomSet) _ _ _).mp Hin
    subst Heq
    iexists x
    isplitl []
    · ipureintro; exact Hin'
    · iexact Dead

/-! ## The lifetime tokens

Note that these are *not* fractional: you use Leaf concepts instead. -/

/-- `lifetime_full.llft_alive` (Rocq notation `@[ κ ]`). -/
def llftAlive (κ : Lft) : IProp GF := llftAliveDef κ

/-- `lifetime_full.llft_dead` (Rocq notation `[† κ ]`). -/
def llftDead (κ : Lft) : IProp GF := llftDeadDef κ

/-- `lifetime_full.llft_ctx`. -/
def llftCtx : IProp GF := llftCtxDef

omit [InvGS GF] in
/-- `lifetime_full.llft_alive_unseal`. -/
theorem llftAlive_unseal {κ : Lft} : llftAlive (GF := GF) κ = llftAliveDef κ := rfl

omit [InvGS GF] in
/-- `lifetime_full.llft_dead_unseal`. -/
theorem llftDead_unseal {κ : Lft} : llftDead (GF := GF) κ = llftDeadDef κ := rfl

/-- `lifetime_full.llft_ctx_unseal`. -/
theorem llftCtx_unseal : llftCtx (GF := GF) = llftCtxDef := rfl

omit [InvGS GF] in
/-- `big_sepS_set_map`, in the form in which the Rocq proofs use it
(`rewrite <- big_sepS_set_map` under `unseal`). -/
private theorem llftAliveDef'_setMapSwell (κ : Lft) :
    llftAliveDef' (GF := GF) (setMapSwell κ) = llftAlive κ :=
  (big_sepS_set_map κ).to_eq

omit [InvGS GF] in
/-- `dead_def_set_map`, in the form in which the Rocq proofs use it. -/
private theorem llftDeadDef'_setMapSwell (κ : Lft) :
    llftDeadDef' (GF := GF) (setMapSwell κ) = llftDead κ :=
  (dead_def_set_map κ).symm.to_eq

/-! ## `spec_inv_raw` -/

/-- `lifetime_full.spec_inv_raw`.

The form in which `specInv` is allocated (see `llft_alloc`). -/
def specInvRaw (sa : LtAtomSet) : IProp GF :=
  iprop(∃ E : List (Lft × SliceName),
    iOwn (F := AuthCF LftMSRa) (spName GF)
        (● (LeibnizMultiSet.ofSet (Iris.Std.ListPerm.ofList (E.map Prod.fst))))
      ∗ ([∗list] e ∈ E, OwnBorState (GF := GF) (llftName GF) e.2
              (Borrow ∅ (setMapSwell e.1))
            ∗ slice Nbox e.2 (specialOpen e.1))
      ∗ ((⌜∀ e, e ∈ E → setMapSwell e.1 ⊆ sa⌝
            ∗ Delayed (GF := GF) (lkName GF) none
            ∗ Delayed (GF := GF) (lkName GF) none)
        ∨ (∃ k alive', Delayed (GF := GF) (lkName GF) (some (k, alive'))
              ∗ Delayed (GF := GF) (dName GF) (some (k, alive'))
              ∗ ⌜∀ e, e ∈ E → setMapSwell e.1 ⊆ alive' ∪ {k}⌝)))

/-- `lifetime_full.spec_inv_raw_later`. -/
theorem spec_inv_raw_later (sa : LtAtomSet) :
    iprop(▷ specInvRaw (GF := GF) sa) ⊢ iprop(◇ specInv sa) := by
  haveI : Inhabited (List (Lft × SliceName)) := ⟨[]⟩
  haveI htlk : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (lkName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold specInv specInvRaw
  iintro S
  icases S with ⟨%E, >A, B, >C⟩
  icases (bigSepL_later (PROP := IProp GF)
      (Φ := fun _ (e : Lft × SliceName) =>
        iprop(OwnBorState (GF := GF) (llftName GF) e.2 (Borrow ∅ (setMapSwell e.1))
          ∗ slice Nbox e.2 (specialOpen e.1))) (l := E)).mp $$ B with B'
  imodintro
  iexists E
  iframe

/-- `lifetime_full.spec_inv_to_raw`. -/
theorem spec_inv_to_raw (sa : LtAtomSet) :
    specInv (GF := GF) sa ⊢ iprop(▷ specInvRaw sa) := by
  unfold specInv specInvRaw
  iintro ⟨%E, A, B, C⟩
  inext
  iexists E
  iframe

/-- `lifetime_full.spec_inv_mono`. -/
theorem spec_inv_mono (sa sa' : LtAtomSet) (hsub : sa ⊆ sa') :
    specInv (GF := GF) sa ⊢ specInv sa' := by
  unfold specInv
  iintro ⟨%E, Auth, Entries, C⟩
  iexists E
  isplitl [Auth]
  · iexact Auth
  · isplitl [Entries]
    · iexact Entries
    · icases C with (⟨%Hc, Lk1, Lk2⟩ | ⟨%k, %alive', Lk1, D, %Hc2⟩)
      · ileft
        isplitl []
        · ipureintro
          exact fun e he => LawfulSet.subset_trans (Hc e he) hsub
        · isplitl [Lk1]
          · iexact Lk1
          · iexact Lk2
      · iright
        iexists k
        iexists alive'
        isplitl [Lk1]
        · iexact Lk1
        · isplitl [D]
          · iexact D
          · ipureintro; exact Hc2

/-! ## Lifetime inclusion

Lifetime inclusion is, by definition, a guard proposition.  This provides us with an
analogue of RustBelt's "dynamic lifetime inclusion": to derive new lifetime inclusions we
can use Leaf to derive new guard propositions. -/

/-- `lifetime_full.llft_incl` (Rocq infix `⊑`) — LeLiLo-Incl-Guard. -/
def llftIncl (κ1 κ2 : Lft) : IProp GF :=
  llftAlive κ1 &&{(↑NllftG : CoPset)}&&> llftAlive κ2

@[inherit_doc] scoped infix:70 " ⊑ " => llftIncl

/-! ## Lifetime tokens and their algebra -/

/-- `lifetime_full.pers_llft_ctx`. -/
instance pers_llft_ctx : Persistent (llftCtx (GF := GF)) := by
  unfold llftCtx llftCtxDef; infer_instance

/-- `lifetime_full.pers_llft_dead`. -/
instance pers_llft_dead (κ : Lft) : Persistent (llftDead (GF := GF) κ) := by
  unfold llftDead llftDeadDef; infer_instance

/-- `lifetime_full.timeless_llft_alive`. -/
instance timeless_llft_alive (κ : Lft) : Timeless (llftAlive (GF := GF) κ) := by
  unfold llftAlive llftAliveDef
  exact bigSepS_timeless fun _ => by unfold Alive iOwnLt; infer_instance

/-- `lifetime_full.timeless_llft_dead`. -/
instance timeless_llft_dead (κ : Lft) : Timeless (llftDead (GF := GF) κ) := by
  unfold llftDead llftDeadDef
  haveI : ∀ k : LtAtom, Timeless (Dead (GF := GF) (llftName GF) k) :=
    fun _ => by unfold Dead iOwnLt; infer_instance
  infer_instance

/-- Lean-side plumbing: Rocq sees `llft_incl` through its (transparent) definition and
picks up `guards_persistent`; in Lean the `def` blocks instance search. -/
instance pers_llft_incl (κ1 κ2 : Lft) : Persistent (llftIncl (GF := GF) κ1 κ2) := by
  unfold llftIncl; infer_instance

omit [InvGS GF] in
/-- `lifetime_full.point_prop_llft_alive`. -/
theorem point_prop_llft_alive (κ : Lft) : pointProp (llftAlive (GF := GF) κ) := by
  unfold llftAlive llftAliveDef
  exact pointProp_bigSepS κ _ fun _ _ => by
    unfold Alive iOwnLt; exact pointProp_own (F := constOF LtRa) _ _

/-! ## Not owning a dead lifetime -/

omit [InvGS GF] in
/-- `lifetime_full.llftl_not_own_end_unswell`. -/
theorem llftl_not_own_end_unswell (κ : LtAtomSet) :
    ⊢ iprop(llftAliveDef' (GF := GF) κ -∗ llftDeadDef' κ -∗ False) := by
  unfold llftAliveDef' llftDeadDef'
  iintro A D
  icases D with ⟨%k, %kk, D⟩
  icases (bigSepS_delete (PROP := IProp GF) (S := LtAtomSet)
    (Φ := fun k => Alive (GF := GF) (llftName GF) k) kk).mp $$ A with ⟨A1, -⟩
  iapply lt_alive_dead_false (GF := GF) (llftName GF) k
  isplit
  · iexact A1
  · iexact D

omit [InvGS GF] in
/-- `lifetime_full.llftl_not_own_end` — LeLiLo-Not-Own-End. -/
theorem llftl_not_own_end (κ : Lft) :
    ⊢ iprop(llftAlive (GF := GF) κ -∗ llftDead κ -∗ False) := by
  unfold llftAlive llftAliveDef llftDead llftDeadDef
  iintro A D
  icases D with ⟨%k, %kk, D⟩
  icases (bigSepS_delete (PROP := IProp GF) (S := Lft)
    (Φ := fun k => Alive (GF := GF) (llftName GF) (LtAtomSwell k)) kk).mp $$ A with ⟨A1, -⟩
  iapply lt_alive_dead_false (GF := GF) (llftName GF) (LtAtomSwell k)
  isplit
  · iexact A1
  · iexact D

omit [InvGS GF] in
/-- `lifetime_full.llftl_not_own_end_and`. -/
theorem llftl_not_own_end_and (κ : Lft) :
    iprop(llftAlive (GF := GF) κ ∧ llftDead κ) ⊢ (iprop(False) : IProp GF) :=
  -- Rocq notes that since `[† κ ]` is persistent there is an easier proof; this is it.
  persistent_and_sep_mp.trans (sep_of_wand₂ (llftl_not_own_end κ))

/-! ## Inclusion propagates death -/

omit [LlftLogicGS GF] in
/-- `guards_cancel_or_by_chaining_additive` with `n := 0`.

Rocq's `0 + m` is definitionally `m` (Coq's `Nat.add` recurses on its *first* argument);
Lean's is not, so the arithmetic has to be discharged once — exactly as iris-lean's own
`guards_transitive_right` does it. -/
private theorem guards_cancel_or_by_chaining_right (E : CoPset) (P Q S : IProp GF)
    (m : Nat) :
    ⊢ iprop((P &&{E}&&> iprop(Q ∨ S)) -∗ (Q &&{E; m}&&> (iprop(False) : IProp GF)) -∗
      (P &&{E; m}&&> S)) := by
  have h := guards_cancel_or_by_chaining_additive E P Q S 0 m
  rwa [Nat.zero_add] at h

/-- `lifetime_full.llftl_incl_dead_implies_dead_unswell_later`.

The inclusion may have laters `nl`, paid by `£ nl`. -/
theorem llftl_incl_dead_implies_dead_unswell_later (E : CoPset) (κ κ' : LtAtomSet)
    (nl : Nat) (hmask : (↑NllftG : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗
      (llftAliveDef' κ &&{(↑NllftG : CoPset); nl}&&> llftAliveDef' κ') -∗
      llftDeadDef' κ' -∗ £ nl ={E}=∗ llftDeadDef' κ) := by
  iintro ctx #incl #dead Lc
  iunfold llftCtx at ctx
  iunfold llftCtxDef at ctx
  icases ctx with ⟨-, #ctxm, -⟩
  obtain ⟨A, hA⟩ : ∃ A : IProp GF, A = iprop(∃ sa sd blocked : LtAtomSet,
      ⌜κ ⊆ sa⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked ∗ specInv sa) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : IProp GF, B = iprop(∃ sa sd blocked : LtAtomSet,
      ⌜¬(κ ⊆ sa)⌝ ∗ LtState (GF := GF) (llftName GF) sa sd ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked ∗ specInv sa) := ⟨_, rfl⟩
  leaf_hyp incl rhs to (iprop(False) : IProp GF) as G2
  · leaf_by_sep
    simp only [BIBase.laterN, Nat.repeat]
    iintro a
    iexfalso
    iapply llftl_not_own_end_unswell (GF := GF) κ' $$ a dead
  leaf_hyp ctxm rhs to (iprop(A ∨ B)) as ctx'
  · rw [hA, hB]
    leaf_by_sep
    simp only [BIBase.laterN, Nat.repeat]
    iintro T
    isplitl [T]
    · icases T with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
      rcases Decidable.em (κ ⊆ sa) with h | h
      · ileft
        iexists sa
        iexists sd
        iexists blocked
        isplitl []
        · ipureintro; exact h
        · iframe
      · iright
        iexists sa
        iexists sd
        iexists blocked
        isplitl []
        · ipureintro; exact h
        · iframe
    · iintro (⟨%sa, %sd, %blocked, -, State, Alive, Ou, Blo, Spec⟩
        | ⟨%sa, %sd, %blocked, -, State, Alive, Ou, Blo, Spec⟩)
      · iexists sa
        iexists sd
        iexists blocked
        iframe
      · iexists sa
        iexists sd
        iexists blocked
        iframe
  leaf_hyp ctx' mask to (↑NllftG : CoPset) as ctx2
  · exact nclose_subseteq NllftG "main"
  ihave GA : (A &&{(↑NllftG : CoPset); nl}&&> (iprop(False) : IProp GF)) $$ [G2]
  · leaf_goal lhs to (llftAliveDef' (GF := GF) κ)
    · rw [hA]
      leaf_by_sep
      simp only [BIBase.laterN, Nat.repeat]
      iintro T
      icases T with ⟨%sa, %sd, %blocked, %ksa, State, Alv, Ou, Blo, Spec⟩
      have hdisj : κ ## (sa \ κ) := LawfulSet.disjoint_diff_right
      have hu := bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j) hdisj
      rw [LawfulSet.subset_union_diff ksa] at hu
      have hsp : llftAliveDef' (GF := GF) sa ⊣⊢
          iprop(llftAliveDef' (GF := GF) κ ∗ llftAliveDef' (GF := GF) (sa \ κ)) := hu
      icases hsp.mp $$ Alv with ⟨A1, A2⟩
      isplitl [A1]
      · iexact A1
      · iintro rest
        ihave Alv2 : (llftAliveDef' (GF := GF) sa) $$ [rest A2]
        · iapply hsp.mpr
          isplitl [rest]
          · iexact rest
          · iexact A2
        · iexists sa
          iexists sd
          iexists blocked
          isplitl []
          · ipureintro; exact ksa
          · iframe
    · iexact G2
  · ihave G3 := guards_cancel_or_by_chaining_right (↑NllftG : CoPset)
        (iprop(True) : IProp GF) A B nl $$ ctx2 GA
    imod (sep_of_wand₂ (guards_open_later (iprop(True) : IProp GF) B E
      (↑NllftG : CoPset) nl hmask)) $$ [$G3] with J
    imod (sep_of_wand₂ (Iris.lc_fupd_add_laterN (PROP := IProp GF) nl
      (E1 := E \ (↑NllftG : CoPset)) (E2 := E \ (↑NllftG : CoPset))
      (P := iprop(B ∗ (B ={E \ (↑NllftG : CoPset),E}=∗ True))))) $$ [$Lc $J]
      with ⟨J2, back⟩
    rw [hB]
    icases J2 with ⟨%sa, %sd, %blocked, %ksa, State, Alv, Ou, Blo, Spec⟩
    obtain ⟨k, hkin, hknotin⟩ := Internals.not_subset_eq_get κ sa ksa
    rcases Decidable.em (k ∈ sd) with hksd | hksd
    · icases (BI.persistent_entails_right
          (Internals.LtState_entails_Dead (GF := GF) (llftName GF) k sa sd hksd)) $$ [$State]
        with ⟨#deadk, State2⟩
      imod back $$ [State2 Alv Ou Blo Spec] with -
      · iexists sa
        iexists sd
        iexists blocked
        isplitl []
        · ipureintro; exact ksa
        · iframe
      · imodintro
        iunfold llftDeadDef'
        iexists k
        isplitl []
        · ipureintro; exact hkin
        · iexact deadk
    · have hknotin2 : k ∉ sa ∪ sd := fun h =>
        (LawfulSet.mem_union.mp h).elim hknotin hksd
      have hsa : (sa ∪ ({k} : LtAtomSet)) \ {k} = sa := by
        refine LawfulSet.eq_subset (fun x hx => ?_) (fun x hx => ?_)
        · obtain ⟨h1, h2⟩ := LawfulSet.mem_diff.mp hx
          rcases LawfulSet.mem_union.mp h1 with h | h
          · exact h
          · exact absurd h h2
        · exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (Or.inl hx),
            fun hm => hknotin ((LawfulSet.mem_singleton.mp hm) ▸ hx)⟩
      imod (Internals.new_lt (GF := GF) (llftName GF) k sa sd hknotin hksd) $$ State
        with ⟨State2, Al1, Al2⟩
      imod (Internals.kill_lt (GF := GF) (llftName GF) k (sa ∪ {k}) sd)
        $$ [$State2 $Al1 $Al2] with ⟨State3, #deadk⟩
      have hkill2 : iprop(Dead (GF := GF) (llftName GF) k
            ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)) ⊢
          iprop(|={E \ (↑NllftG : CoPset)}=>
            ▷ outerInv (llftName GF) (oName GF) (dName GF) sa (sd ∪ {k}) blocked) :=
        (wand_entails (Internals.outer_instant_kill_lt (GF := GF) (llftName GF) (oName GF)
          (dName GF) sa sd blocked k hknotin2)).trans
            (fupd_mask_mono LawfulSet.empty_subset)
      imod hkill2 $$ [$deadk $Ou] with Ou2
      rw [hsa]
      imod back $$ [State3 Alv Ou2 Blo Spec] with -
      · iexists sa
        iexists (sd ∪ {k})
        iexists blocked
        isplitl []
        · ipureintro; exact ksa
        · iframe
      · imodintro
        iunfold llftDeadDef'
        iexists k
        isplitl []
        · ipureintro; exact hkin
        · iexact deadk

/-- `lifetime_full.llftl_incl_dead_implies_dead_unswell`. -/
theorem llftl_incl_dead_implies_dead_unswell (E : CoPset) (κ κ' : LtAtomSet)
    (hmask : (↑NllftG : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗
      (llftAliveDef' κ &&{(↑NllftG : CoPset)}&&> llftAliveDef' κ') -∗
      llftDeadDef' κ' ={E}=∗ llftDeadDef' κ) := by
  iintro #ctx #incl #dead
  imod (lc_zero (PROP := IProp GF)) with Lc
  iapply llftl_incl_dead_implies_dead_unswell_later E κ κ' 0 hmask $$ ctx incl dead Lc

/-- `lifetime_full.llftl_incl_dead_implies_dead` — LeLiLo-Incl-Dead. -/
theorem llftl_incl_dead_implies_dead (E : CoPset) (κ κ' : Lft)
    (hmask : (↑NllftG : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ llftIncl κ κ' -∗ llftDead κ' ={E}=∗ llftDead κ) := by
  have h := llftl_incl_dead_implies_dead_unswell (GF := GF) E (setMapSwell κ)
    (setMapSwell κ') hmask
  rw [llftAliveDef'_setMapSwell κ, llftAliveDef'_setMapSwell κ',
    llftDeadDef'_setMapSwell κ, llftDeadDef'_setMapSwell κ'] at h
  exact h

/-! ## The algebra of `⊓` and `⊑` -/

/-- `lifetime_full.llftl_intersect_incl_l`. -/
theorem llftl_intersect_incl_l (κ κ' : Lft) : ⊢ llftIncl (GF := GF) (κ ⊓ κ') κ := by
  unfold llftIncl
  refine Entails.trans ?_
    (guards_weaken (llftAlive (κ ⊓ κ')) (llftAlive κ) (↑NllftG : CoPset))
  refine valid_intuitionistically (valid_wand ?_)
  unfold llftAlive llftAliveDef llftIntersect
  rw [← LawfulSet.subset_union_diff (s₁ := κ) (s₂ := κ ∪ κ')
    (LawfulSet.union_subset_left (s₁ := κ) (s₂ := κ'))]
  exact (bigSepS_union (LawfulSet.disjoint_diff_right (s₁ := κ) (s₂ := κ ∪ κ'))).mp.trans
    (sep_mono_right (BI.wand_intro (sep_comm.mp.trans
      (bigSepS_union (LawfulSet.disjoint_diff_right (s₁ := κ) (s₂ := κ ∪ κ'))).mpr)))

/-- `lifetime_full.llftl_intersect_incl_r`. -/
theorem llftl_intersect_incl_r (κ κ' : Lft) : ⊢ llftIncl (GF := GF) (κ' ⊓ κ) κ := by
  have h : (κ' ⊓ κ) = (κ ⊓ κ') := LawfulSet.union_comm
  rw [h]
  exact llftl_intersect_incl_l κ κ'

/-- `lifetime_full.llftl_incl_trans`. -/
theorem llftl_incl_trans (κ κ' κ'' : Lft) :
    ⊢ iprop(llftIncl (GF := GF) κ κ' -∗ llftIncl κ' κ'' -∗ llftIncl κ κ'') :=
  guards_transitive (↑NllftG : CoPset) (llftAlive κ) (llftAlive κ') (llftAlive κ'')

/-- `lifetime_full.llftl_incl_glb`.

Carries an extra `[OrdIncN (IResUR GF)]`, inherited from `guards_and_point` (see
`PORTING.md`: `OrdIncN (IResUR GF)` is not derivable in iris-lean). -/
theorem llftl_incl_glb [OrdIncN (IResUR GF)] (κ κ' κ'' : Lft) :
    ⊢ iprop(llftIncl (GF := GF) κ κ' -∗ llftIncl κ κ'' -∗ llftIncl κ (κ' ⊓ κ'')) := by
  unfold llftIncl
  refine guards_and_point (llftAlive κ) (llftAlive κ') (llftAlive κ'')
    (llftAlive (κ' ⊓ κ'')) (↑NllftG : CoPset) 0 (point_prop_llft_alive _) ?_
  -- Rocq proves this *before* `llftl_tok_inter_and`, so the argument is re-derived here
  -- rather than reusing it (see `PORTING.md`: do not reorder the file).
  unfold llftAlive llftAliveDef
  rw [← (big_sepS_set_map (GF := GF) κ').to_eq, ← (big_sepS_set_map (GF := GF) κ'').to_eq,
    ← (big_sepS_set_map (GF := GF) (κ' ⊓ κ'')).to_eq, set_map_inter]
  exact alive_and_bigSepS (GF := GF) (llftName GF) (setMapSwell κ') (setMapSwell κ'')

/-- `lifetime_full.llftl_incl_weaken_lhs_l`. -/
theorem llftl_incl_weaken_lhs_l (κ κ' κ'' : Lft) :
    llftIncl (GF := GF) κ κ' ⊢ llftIncl (κ ⊓ κ'') κ' :=
  use_valid_left (llftl_intersect_incl_l κ κ'')
    (sep_of_wand₂ (guards_transitive (↑NllftG : CoPset) (llftAlive (κ ⊓ κ''))
      (llftAlive κ) (llftAlive κ')))

/-- `lifetime_full.llftl_incl_weaken_lhs_r`. -/
theorem llftl_incl_weaken_lhs_r (κ κ' κ'' : Lft) :
    llftIncl (GF := GF) κ κ' ⊢ llftIncl (κ'' ⊓ κ) κ' := by
  have h : (κ'' ⊓ κ) = (κ ⊓ κ'') := LawfulSet.union_comm
  rw [h]
  exact llftl_incl_weaken_lhs_l κ κ' κ''

omit [InvGS GF] in
/-- `lifetime_full.llftl_tok_inter_l`. -/
theorem llftl_tok_inter_l (κ κ' : Lft) :
    llftAlive (GF := GF) (κ ⊓ κ') ⊢ llftAlive κ := by
  unfold llftAlive llftAliveDef llftIntersect
  rw [← LawfulSet.subset_union_diff (s₁ := κ) (s₂ := κ ∪ κ')
    (LawfulSet.union_subset_left (s₁ := κ) (s₂ := κ'))]
  exact (bigSepS_union (LawfulSet.disjoint_diff_right (s₁ := κ) (s₂ := κ ∪ κ'))).mp.trans
    sep_elim_left

omit [InvGS GF] in
/-- `lifetime_full.llftl_tok_inter_r`. -/
theorem llftl_tok_inter_r (κ κ' : Lft) :
    llftAlive (GF := GF) (κ ⊓ κ') ⊢ llftAlive κ' := by
  have h : (κ ⊓ κ') = (κ' ⊓ κ) := LawfulSet.union_comm
  rw [h]
  exact llftl_tok_inter_l κ' κ

omit [InvGS GF] in
/-- `lifetime_full.llftl_tok_inter_and` — LeLiLo-Tok-Inter. -/
theorem llftl_tok_inter_and (κ κ' : Lft) :
    llftAlive (GF := GF) (κ ⊓ κ') ⊣⊢ iprop(llftAlive κ ∧ llftAlive κ') := by
  refine ⟨BI.and_intro (llftl_tok_inter_l κ κ') (llftl_tok_inter_r κ κ'), ?_⟩
  unfold llftAlive llftAliveDef
  rw [← (big_sepS_set_map (GF := GF) κ).to_eq, ← (big_sepS_set_map (GF := GF) κ').to_eq,
    ← (big_sepS_set_map (GF := GF) (κ ⊓ κ')).to_eq, set_map_inter]
  exact alive_and_bigSepS (GF := GF) (llftName GF) (setMapSwell κ) (setMapSwell κ')

omit [InvGS GF] in
/-- `lifetime_full.llftl_end_inter` — LeLiLo-End-Inter. -/
theorem llftl_end_inter (κ κ' : Lft) :
    llftDead (GF := GF) (κ ⊓ κ') ⊣⊢ iprop(llftDead κ ∨ llftDead κ') := by
  unfold llftDead llftDeadDef llftIntersect
  constructor
  · iintro ⟨%k, %kin, t⟩
    rcases LawfulSet.mem_union.mp kin with h | h
    · ileft
      iexists k
      isplitl []
      · ipureintro; exact h
      · iexact t
    · iright
      iexists k
      isplitl []
      · ipureintro; exact h
      · iexact t
  · iintro (⟨%k, %kin, t⟩ | ⟨%k, %kin, t⟩)
    · iexists k
      isplitl []
      · ipureintro; exact LawfulSet.mem_union.mpr (Or.inl kin)
      · iexact t
    · iexists k
      isplitl []
      · ipureintro; exact LawfulSet.mem_union.mpr (Or.inr kin)
      · iexact t

omit [InvGS GF] in
/-- `lifetime_full.llftl_tok_unit`. -/
theorem llftl_tok_unit : ⊢ llftAlive (GF := GF) llftEmpty := by
  unfold llftAlive llftAliveDef llftEmpty
  exact (bigSepS_empty (PROP := IProp GF) (S := Lft)
    (Φ := fun k => Alive (GF := GF) (llftName GF) (LtAtomSwell k))).mpr

omit [InvGS GF] in
/-- `lifetime_full.llftl_end_unit`. -/
theorem llftl_end_unit : llftDead (GF := GF) llftEmpty ⊢ (iprop(False) : IProp GF) := by
  unfold llftDead llftDeadDef llftEmpty
  exact exists_elim fun _ =>
    sep_elim_left.trans
      (BI.pure_elim' fun h => absurd h (LawfulSet.mem_empty (S := Lft)))

/-! ## Eternalization -/

/-- `lifetime_full.llftl_eternalize`.

Eternalizing a lifetime: its token is given up (into an invariant), so every lifetime is
included in it, and it never ends. -/
theorem llftl_eternalize (E : CoPset) (κ : Lft) :
    ⊢ iprop(llftAlive (GF := GF) κ ={E}=∗ □ (∀ κ' : Lft, llftIncl κ' κ)) := by
  have key : ∀ κ' : Lft,
      (iprop(True) &&{(↑NllftG : CoPset)}&&> iprop(▷ llftAlive (GF := GF) κ)) ⊢
        llftIncl κ' κ := fun κ' =>
    Entails.trans
      (use_valid_left (guards_true (↑NllftG : CoPset) (llftAlive κ') 0)
        (sep_of_wand₂ (guards_transitive (↑NllftG : CoPset) (llftAlive κ') iprop(True)
          iprop(▷ llftAlive κ))))
      (guards_remove_later_rhs (llftAlive κ') (llftAlive κ) (↑NllftG : CoPset))
  refine BI.wand_intro (emp_sep.mp.trans (BI.later_intro.trans ?_))
  refine (wand_entails (guards_alloc E NllftG (llftAlive (GF := GF) κ))).trans (fupd_mono ?_)
  exact intuitionistic_intuitionistically_alias.mpr.trans
    (intuitionistically_mono (forall_intro key))

/-! ## Allocating a new lifetime token -/

/-- `lifetime_full.llftl_begin_maybe_swell'`. -/
theorem llftl_begin_maybe_swell' (E : CoPset) (b : Bool) (hmask : (↑Nllft : CoPset) ⊆ E) :
    llftCtx (GF := GF) ⊢
      iprop(|={E}=> ∃ k : Nat, Alive (GF := GF) (llftName GF)
        (if b then LtAtomSwell k else LtAtomNotSwell k)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  -- Rocq's `solve_ndisj` obligations.
  have hNG : (↑NllftG : CoPset) ⊆ E := nclose_subseteq' "guarding" hmask
  have hNmain : (↑Nmain : CoPset) ⊆ E := nclose_subseteq' "main" hNG
  have hNbox : (↑Nbox : CoPset) ⊆ E := nclose_subseteq' "box" hNG
  have hNO : (↑NllftO : CoPset) ⊆ E := nclose_subseteq' "other" hmask
  have hOG : (↑NllftO : CoPset) ## (↑NllftG : CoPset) :=
    ndot_ne_disjoint Nllft (show ("other" : String) ≠ "guarding" by decide)
  have hOmain : (↑NllftO : CoPset) ## (↑Nmain : CoPset) :=
    LawfulSet.disjoint_subset_right (nclose_subseteq NllftG "main") hOG
  have hboxmain : (↑Nbox : CoPset) ## (↑Nmain : CoPset) :=
    ndot_ne_disjoint NllftG (show ("box" : String) ≠ "main" by decide)
  have hboxO : (↑Nbox : CoPset) ## (↑NllftO : CoPset) :=
    LawfulSet.disjoint_symm (LawfulSet.disjoint_subset_right
      (nclose_subseteq NllftG "box") hOG)
  have hNO2 : (↑NllftO : CoPset) ⊆ E \ (↑Nmain : CoPset) := subset_diff_of hNO hOmain
  have hNbox2 : (↑Nbox : CoPset) ⊆ (E \ (↑Nmain : CoPset)) \ (↑NllftO : CoPset) :=
    subset_diff_of (subset_diff_of hNbox hboxmain) hboxO
  unfold llftCtx llftCtxDef
  iintro #⟨Other, Ctx, Octx⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) E (↑Nmain : CoPset) hNmain)) $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alv, Ou, Blo, Spec⟩
  obtain ⟨k, hkfresh⟩ :=
    Iris.Std.FiniteSet.fresh (S := Lft) (A := Nat) (setMapUnwrap (sa ∪ sd))
  have hknotin0 : (if b then LtAtomSwell k else LtAtomNotSwell k) ∉ (sa ∪ sd) := by
    cases b with
    | true => exact atom_not_in_swell k (sa ∪ sd) hkfresh
    | false => exact atom_not_in_not_swell k (sa ∪ sd) hkfresh
  obtain ⟨kk, hkk⟩ : ∃ kk : LtAtom,
      (if b then LtAtomSwell k else LtAtomNotSwell k) = kk := ⟨_, rfl⟩
  rw [hkk] at hknotin0
  have hka : kk ∉ sa := fun h => hknotin0 (LawfulSet.mem_union.mpr (Or.inl h))
  have hkd : kk ∉ sd := fun h => hknotin0 (LawfulSet.mem_union.mpr (Or.inr h))
  -- `llft_alive_def'` gains the new atom.
  have haliveplus : iprop(Alive (GF := GF) (llftName GF) kk ∗ llftAliveDef' sa) ⊢
      llftAliveDef' (GF := GF) (sa ∪ ({kk} : LtAtomSet)) := by
    unfold llftAliveDef'
    rw [show (sa ∪ ({kk} : LtAtomSet)) = ({kk} : LtAtomSet) ∪ sa from LawfulSet.union_comm]
    exact (sep_mono_left (bigSepS_singleton (PROP := IProp GF) (S := LtAtomSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j) (x := kk)).mpr).trans
      (bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j)
        (LawfulSet.disjoint_singleton_left.mpr hka)).mpr
  imod (Iris.inv_acc (N := NllftO)
      (P := iprop(∃ outlives : OutlivesSet, £ 1 ∗ Delayed (GF := GF) (dName GF) none
        ∗ Outlives (oName GF) outlives
        ∗ ∃ m, £ m ∗ ∀ o, ⌜o ∈ outlives⌝ -∗
            (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&> Alive (llftName GF) o.2)))
      hNO2) $$ Other with ⟨OI, Hclose⟩
  icases OI with ⟨%outlives, Lc, >Delay, O⟩
  have hX : iprop((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ Delayed (GF := GF) (dName GF) none) ⊢
      iprop(|={(E \ (↑Nmain : CoPset)) \ (↑NllftO : CoPset)}=>
        ((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
            (sa ∪ ({kk} : LtAtomSet)) sd blocked)
          ∗ Delayed (GF := GF) (dName GF) none)) :=
    (wand_entails (outer_new_lt (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked
      kk hknotin0)).trans (fupd_mask_mono hNbox2)
  imod hX $$ [$Ou $Delay] with ⟨Ou2, Delay2⟩
  ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1 ∗ Delayed (GF := GF) (dName GF) none
      ∗ Outlives (oName GF) outlives
      ∗ ∃ m, £ m ∗ ∀ o, ⌜o ∈ outlives⌝ -∗
          (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&> Alive (llftName GF) o.2)))
      $$ [Lc Delay2 O]
  · iexists outlives
    isplitl [Lc]
    · iexact Lc
    · isplitl [Delay2]
      · inext
        iexact Delay2
      · iexact O
  · imod Hclose $$ [$Hback] with -
    imod (Internals.new_lt (GF := GF) (llftName GF) kk sa sd hka hkd) $$ State
      with ⟨State2, A1, A2⟩
    icases spec_inv_mono (GF := GF) sa (sa ∪ ({kk} : LtAtomSet))
      LawfulSet.union_subset_left $$ Spec with Spec2
    ihave Hmain : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) $$ [State2 Alv A1 Ou2 Blo Spec2]
    · iexists (sa ∪ ({kk} : LtAtomSet))
      iexists sd
      iexists blocked
      isplitl [State2]
      · iexact State2
      · isplitl [A1 Alv]
        · iapply haliveplus
          isplitl [A1]
          · iexact A1
          · iexact Alv
        · isplitl [Ou2]
          · iexact Ou2
          · isplitl [Blo]
            · iexact Blo
            · iexact Spec2
    · imod back $$ [$Hmain] with -
      imodintro
      iexists k
      rw [hkk]
      iexact A2

/-- `lifetime_full.llftl_begin'`. -/
theorem llftl_begin' (E : CoPset) (hmask : (↑Nllft : CoPset) ⊆ E) :
    llftCtx (GF := GF) ⊢
      iprop(|={E}=> ∃ κ : Lft, llftAlive κ ∗ ⌜κ ≠ llftEmpty⌝) := by
  iintro LFT
  imod (llftl_begin_maybe_swell' E true hmask) $$ LFT with ⟨%k, S⟩
  simp only [ite_true]
  imodintro
  iexists ({k} : Lft)
  isplitl [S]
  · iunfold llftAlive
    iunfold llftAliveDef
    iapply (bigSepS_singleton (PROP := IProp GF) (S := Lft)
      (Φ := fun j => Alive (GF := GF) (llftName GF) (LtAtomSwell j)) (x := k)).mpr
    iexact S
  · ipureintro
    intro h
    exact (LawfulSet.eq_empty_iff.mp h) k (LawfulSet.mem_singleton.mpr rfl)

/-! ## Ending a lifetime -/

omit [LlftLogicGS GF] in
/-- `lifetime_full.step_opt_mono`. -/
theorem step_opt_mono (E1 E2 : CoPset) (b : Bool) (P : IProp GF) (hmask : E1 ⊆ E2) :
    iprop(|={E1}=> ▷?b (|={E1}=> P)) ⊢ iprop(|={E2,∅}=> ▷?b (|={∅,E2}=> P)) := by
  iintro A
  imod (fupd_mask_subseteq_emptyset_difference (E1 := E2) (E2 := E1) hmask) with J
  imod A
  imod (fupd_mask_subseteq_emptyset_difference (E1 := E1) (E2 := (∅ : CoPset))
    LawfulSet.empty_subset) with J2
  imodintro
  inext
  imod J2 with -
  rw [show E1 \ (∅ : CoPset) = E1 from LawfulSet.diff_empty]
  imod A
  have hd : (∅ : CoPset) ## E1 := LawfulSet.disjoint_empty_left
  have h1 : (∅ : CoPset) ∪ E1 = E1 := LawfulSet.union_empty_left
  have h2 : (E2 \ E1) ∪ E1 = E2 := by
    rw [LawfulSet.union_comm]; exact LawfulSet.subset_union_diff hmask
  have hf : iprop(|={(∅ : CoPset),E2 \ E1}=> emp) ⊢ iprop(|={E1,E2}=> emp) := by
    have h := fupd_mask_frame_right (PROP := IProp GF) (E1 := (∅ : CoPset))
      (E2 := E2 \ E1) (Ef := E1) (P := (iprop(emp) : IProp GF)) hd
    rwa [h1, h2] at h
  imod hf $$ J with -
  imodintro
  iexact A

omit [InvGS GF] in
/-- `lifetime_full.delayed_three_false`. -/
theorem delayed_three_false (γ : GName) (a b c : Option (LtAtom × LtAtomSet)) :
    ⊢ iprop(Delayed (GF := GF) γ a -∗ Delayed γ b -∗ Delayed γ c -∗ False) := by
  refine wand_of_sep₃ ?_
  unfold Delayed
  refine ((sep_mono_right (iOwn_op (F := constOF DelayedRa)).mpr).trans
    (iOwn_op (F := constOF DelayedRa)).mpr).trans ?_
  refine (Iris.iOwn_cmraValid (F := constOF DelayedRa)).trans
    (internalCmraValid_discrete.mp.trans (BI.pure_elim' fun hv => ?_))
  exfalso
  have h2 : (Qp.half 1 + (Qp.half 1 + Qp.half 1)).val ≤ 1 := hv.1
  simp only [Qp.val_add, Qp.val_half, show ((1 : Qp).val) = 1 from rfl] at h2
  grind



omit [InvGS GF] in
/-- Rocq's `own_update_2` + `auth_update_dealloc` + `gmultiset_local_update` step inside
`spec_collect`: returning one special token removes its lifetime from the registry's
authoritative multiset. -/
private theorem spec_auth_dealloc (κ : Lft) (M : LftMS) :
    iprop(iOwn (F := AuthCF LftMSRa) (spName GF)
          (● (LeibnizMultiSet.ofSet (({κ} : LftMS) ⊎ M)))
        ∗ iOwn (F := AuthCF LftMSRa) (spName GF)
          (◯ (LeibnizMultiSet.ofSet ({κ} : LftMS)))) ⊢
      iprop(|==> iOwn (F := AuthCF LftMSRa) (spName GF)
        (● (LeibnizMultiSet.ofSet M))) := by
  have hlu : ((LeibnizMultiSet.ofSet (({κ} : LftMS) ⊎ M)),
        LeibnizMultiSet.ofSet ({κ} : LftMS))
      ~l~> ((LeibnizMultiSet.ofSet M : LftMSRa), (HasUnit.unit : LftMSRa)) :=
    Iris.LeibnizMultiSet.localUpdate (MS := LftMS)
      (X := ({κ} : LftMS) ⊎ M) (Y := ({κ} : LftMS)) (X' := M) (Y' := ∅)
      (Iris.Std.disjUnion_empty_right.trans Iris.Std.disjUnion_comm)
  exact Iris.iOwn_update_op (F := AuthCF LftMSRa) (Iris.Auth.auth_update_dealloc hlu)

/-- `lifetime_full.spec_collect`.

Collecting the special tokens of the registry entries `L`, all of whose lifetimes contain
the dead atom `k`: the model guarantees that their reverse borrows are full. -/
theorem spec_collect (k : LtAtom) (sa sd blocked : LtAtomSet) (outlives : OutlivesSet)
    (Lst : List (Lft × SliceName)) (R : LftMS)
    (hL : ∀ e, e ∈ Lst → setMapSwell e.1 ⊆ sa ∪ sd ∧ k ∈ setMapSwell e.1)
    (hk : k ∈ sd) :
    ⊢ iprop(Delayed (GF := GF) (dName GF) none
      ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
      ∗ Outlives (oName GF) outlives
      ∗ iOwn (F := AuthCF LftMSRa) (spName GF)
          (● (LeibnizMultiSet.ofSet (Iris.Std.ListPerm.ofList (Lst.map Prod.fst) ⊎ R)))
      ∗ ([∗list] e ∈ Lst, OwnBorState (GF := GF) (llftName GF) e.2
              (Borrow ∅ (setMapSwell e.1))
            ∗ slice Nbox e.2 (specialOpen e.1))
      ={(↑Nbox : CoPset)}=∗
      Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ Outlives (oName GF) outlives
        ∗ iOwn (F := AuthCF LftMSRa) (spName GF) (● (LeibnizMultiSet.ofSet R))) := by
  revert hL
  induction Lst with
  | nil =>
    intro _
    have hR : (Iris.Std.ListPerm.ofList
        (List.map Prod.fst ([] : List (Lft × SliceName))) ⊎ R) = R :=
      Iris.Std.disjUnion_empty_left
    rw [hR]
    iintro ⟨D, Inv, Outl, Auth, -⟩
    imodintro
    isplitl [D]
    · iexact D
    · isplitl [Inv]
      · iexact Inv
      · isplitl [Outl]
        · iexact Outl
        · iexact Auth
  | cons e L IH =>
    intro hL
    obtain ⟨hsub, hkin⟩ := hL e (List.mem_cons.mpr (Or.inl rfl))
    have hmc : (Iris.Std.ListPerm.ofList (List.map Prod.fst (e :: L)) : LftMS)
        = ({e.1} : LftMS) ⊎ Iris.Std.ListPerm.ofList (List.map Prod.fst L) := rfl
    have hcons : (Iris.Std.ListPerm.ofList (List.map Prod.fst (e :: L)) ⊎ R)
        = ({e.1} : LftMS) ⊎ (Iris.Std.ListPerm.ofList (List.map Prod.fst L) ⊎ R) := by
      rw [hmc]; exact Iris.Std.disjUnion_assoc
    rw [hcons]
    iintro ⟨D, Inv, Outl, Auth, ⟨OwnBor, #Sl⟩, Rest⟩
    imod (outer_unborrow_start (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd
        blocked outlives e.2 ∅ ∅ (setMapSwell e.1) (specialOpen e.1)
        LawfulSet.empty_subset hsub (fun hdisj => hdisj k ⟨hkin, hk⟩)
        LawfulSet.disjoint_empty_left LawfulSet.empty_subset
        (fun _ hm => absurd hm LawfulSet.mem_empty))
      $$ [$D $Inv $Outl $OwnBor $Sl] with ⟨D2, Inv2, Outl2, -, >Tok⟩
    rw [show (blocked ∪ (∅ : LtAtomSet)) = blocked from LawfulSet.union_empty_right]
    iunfold specialOpen at Tok
    iunfold specialOpenDef at Tok
    imod (spec_auth_dealloc (GF := GF) e.1
      (Iris.Std.ListPerm.ofList (List.map Prod.fst L) ⊎ R)) $$ [$Auth $Tok] with Auth2
    iapply IH (fun en hen => hL en (List.mem_cons.mpr (Or.inr hen)))
    isplitl [D2]
    · iexact D2
    · isplitl [Inv2]
      · iexact Inv2
      · isplitl [Outl2]
        · iexact Outl2
        · isplitl [Auth2]
          · iexact Auth2
          · iexact Rest

omit L [InvGS GF] in
/-- Use a lemma stated in Rocq's `⊢ A -∗ B -∗ C -∗ D -∗ E` shape as an `A ∗ B ∗ C ∗ D ⊢ E`
entailment (the four-premise companion of `sep_of_wand₃`). -/
private theorem sep_of_wand₄ {A B C D E : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C -∗ D -∗ E)) :
    iprop(A ∗ B ∗ C ∗ D) ⊢ E :=
  (((sep_mono_right sep_assoc.mpr).trans sep_assoc.mpr).trans
    (sep_mono_left (sep_of_wand₃ h))).trans wand_elim_left

/-! ### Mask arithmetic for the end procedure

Rocq discharges all of these with `solve_ndisj`. -/

private theorem nllftG_sub_nllft : (↑NllftG : CoPset) ⊆ (↑Nllft : CoPset) :=
  nclose_subseteq Nllft "guarding"

private theorem nllftO_sub_nllft : (↑NllftO : CoPset) ⊆ (↑Nllft : CoPset) :=
  nclose_subseteq Nllft "other"

private theorem nllftG_disj_nllftO : (↑NllftG : CoPset) ## (↑NllftO : CoPset) :=
  ndot_ne_disjoint Nllft (by decide)

/-- `↑NllftG ⊆ ↑Nllft ∖ ↑NllftO`. -/
private theorem nllftG_sub_outer : (↑NllftG : CoPset) ⊆ (↑Nllft : CoPset) \ (↑NllftO : CoPset) :=
  subset_diff_of nllftG_sub_nllft nllftG_disj_nllftO

/-- `↑Nmain ⊆ ↑Nllft ∖ ↑NllftO`, the mask at which `Nmain` is opened. -/
private theorem nmain_sub_outer : (↑Nmain : CoPset) ⊆ (↑Nllft : CoPset) \ (↑NllftO : CoPset) :=
  LawfulSet.subset_trans (nclose_subseteq NllftG "main") nllftG_sub_outer

/-- `↑Nbox ⊆ (↑Nllft ∖ ↑NllftO) ∖ ↑Nmain`, the mask inside both openings. -/
private theorem nbox_sub_inner : (↑Nbox : CoPset) ⊆
    ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) :=
  subset_diff_of (LawfulSet.subset_trans (nclose_subseteq NllftG "box") nllftG_sub_outer)
    (ndot_ne_disjoint NllftG (by decide))

/-- The mask of `outer_kill_lt_step2` sits inside both openings. -/
private theorem kill2_mask_sub_inner :
    ((↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)) ⊆
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) := by
  have husr : (↑NllftUsr : CoPset) ⊆
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) :=
    subset_diff_of
      (subset_diff_of (nclose_subseteq Nllft "user")
        (ndot_ne_disjoint Nllft (by decide)))
      (LawfulSet.disjoint_subset_right (nclose_subseteq NllftG "main")
        (ndot_ne_disjoint Nllft (by decide)))
  have husr2 : (↑NllftUsr2 : CoPset) ⊆
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) :=
    subset_diff_of
      (subset_diff_of
        (LawfulSet.subset_trans (nclose_subseteq NllftG "user") nllftG_sub_nllft)
        (LawfulSet.disjoint_subset_left (nclose_subseteq NllftG "user") nllftG_disj_nllftO))
      (ndot_ne_disjoint NllftG (by decide))
  intro x hx
  rcases LawfulSet.mem_union.mp hx with h | h
  · rcases LawfulSet.mem_union.mp h with h' | h'
    · exact nbox_sub_inner x h'
    · exact husr x h'
  · exact husr2 x h

/-- `lifetime_full.llftl_end_maybe_swell'`. -/
theorem llftl_end_maybe_swell' (k : LtAtom) (b : Bool) (hswell : swell k → b = true) :
    ⊢ iprop(llftCtx (GF := GF) -∗ Alive (GF := GF) (llftName GF) k
      ={(↑Nllft : CoPset),(∅ : CoPset)}=∗
        ▷?b (|={(∅ : CoPset),(↑Nllft : CoPset)}=> Dead (GF := GF) (llftName GF) k)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited (List (Lft × SliceName)) := ⟨[]⟩
  haveI htlk : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (lkName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  haveI hto : ∀ o : OutlivesSet, BI.Timeless (Outlives (GF := GF) (oName GF) o) := fun _ => by
    unfold Outlives; infer_instance
  unfold llftCtx llftCtxDef
  iintro #⟨Other, Ctx, Octx⟩ token
  imod (Iris.inv_acc (E := (↑Nllft : CoPset)) nllftO_sub_nllft) $$ Other
    with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives1, >Lc, >Delay, >O1, O2⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) (↑Nmain : CoPset) nmain_sub_outer))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa1, %sd1, %blocked1, State, Alive, Ou, Blo, Spec⟩
  have hpure : iprop(LtState (GF := GF) (llftName GF) sa1 sd1
      ∗ Alive (GF := GF) (llftName GF) k) ⊢ (iprop(⌜k ∈ sa1⌝) : IProp GF) :=
    sep_and.trans (lt_state_alive (GF := GF) (llftName GF) k sa1 sd1)
  icases (BI.persistent_entails_right hpure) $$ [$State $token]
    with ⟨%hksa1, State1, token1⟩
  icases (BI.persistent_entails_right (LtState_disjoint (GF := GF) (llftName GF) sa1 sd1))
    $$ [$State1] with ⟨%hdisj, State2⟩
  have hksd1 : k ∉ sd1 := fun h =>
    LawfulSet.eq_empty_iff.mp hdisj k (LawfulSet.mem_inter.mpr ⟨hksa1, h⟩)
  iunfold llftAliveDef' at Alive
  icases (bigSepS_delete (PROP := IProp GF) (S := LtAtomSet)
    (Φ := fun x => Alive (GF := GF) (llftName GF) x) hksa1).mp $$ Alive with ⟨token2, Alive1⟩
  iunfold specInv at Spec
  icases Spec with ⟨%E1, SpAuth, SpEnt, SpC⟩
  icases SpC with (⟨%Hcert1, Lk1, Lk2⟩ | ⟨%kbad, %abad, -, Dbad, -⟩)
  · imod (kill_lt (GF := GF) (llftName GF) k sa1 sd1) $$ [$State2 $token1 $token2]
      with ⟨State3, #dead⟩
    have hstep1 : iprop((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
            sa1 sd1 blocked1)
          ∗ Delayed (GF := GF) (dName GF) none) ⊢
        iprop(|={((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
          ((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                (sa1 \ {k}) (sd1 ∪ {k}) blocked1)
            ∗ Delayed (GF := GF) (dName GF) (some (k, sa1 \ {k})))) :=
      (wand_entails (outer_kill_lt_step1 (GF := GF) (llftName GF) (oName GF) (dName GF)
        sa1 sd1 blocked1 k hksa1 hksd1)).trans (fupd_mask_mono nbox_sub_inner)
    imod hstep1 $$ [$Ou $Delay] with ⟨Ou1, Delay1⟩
    imod (delayed_update (GF := GF) (lkName GF) none none (some (k, sa1 \ {k})))
      $$ [$Lk1 $Lk2] with ⟨Lk1a, Lk2a⟩
    have hcert1' : ∀ e : Lft × SliceName, e ∈ E1 →
        setMapSwell e.1 ⊆ (sa1 \ ({k} : LtAtomSet)) ∪ {k} := by
      intro e he x hx
      rcases Decidable.em (x = k) with hxk | hxk
      · exact LawfulSet.mem_union.mpr (Or.inr (LawfulSet.mem_singleton.mpr hxk))
      · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_diff.mpr
          ⟨Hcert1 e he x hx, fun hm => hxk (LawfulSet.mem_singleton.mp hm)⟩))
    ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      $$ [State3 Alive1 Ou1 Blo SpAuth SpEnt Lk2a Delay1]
    · iexists (sa1 \ ({k} : LtAtomSet))
      iexists (sd1 ∪ ({k} : LtAtomSet))
      iexists blocked1
      unfold llftAliveDef' specInv
      isplitl [State3]
      · iexact State3
      · isplitl [Alive1]
        · iexact Alive1
        · isplitl [Ou1]
          · iexact Ou1
          · isplitl [Blo]
            · iexact Blo
            · iexists E1
              isplitl [SpAuth]
              · iexact SpAuth
              · isplitl [SpEnt]
                · iexact SpEnt
                · iright
                  iexists k
                  iexists (sa1 \ ({k} : LtAtomSet))
                  isplitl [Lk2a]
                  · iexact Lk2a
                  · isplitl [Delay1]
                    · iexact Delay1
                    · ipureintro; exact hcert1'
    · imod back $$ Qq with -
      rcases Classical.em (∀ other : LtAtomSet, (other, k) ∈ outlives1 →
          ¬(other ⊆ sa1 \ ({k} : LtAtomSet))) with Houtlives | Hsome
      · -- the outlives relation is respected: run step 2 and collect the tokens
        imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
            iprop(∃ sa sd blocked : LtAtomSet,
              LtState (GF := GF) (llftName GF) sa sd
                ∗ llftAliveDef' sa
                ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                ∗ llftAliveDef' blocked
                ∗ specInv sa)
            ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) (↑Nmain : CoPset) nmain_sub_outer))
          $$ [$Ctx] with ⟨J2, back2⟩
        icases J2 with ⟨%sa2, %sd2, %blocked2, StateB, AliveB, OuB, BloB, SpecB⟩
        iunfold specInv at SpecB
        icases SpecB with ⟨%E2, SpAuthB, SpEntB, SpCB⟩
        icases SpCB with (⟨-, Lk2b, Lk3b⟩ | ⟨%k2, %a2, Lk2b, DelayB, %Hcert2⟩)
        · iexfalso
          iapply sep_of_wand₃ (delayed_three_false (GF := GF) (lkName GF)
            (some (k, sa1 \ {k})) none none)
          isplitl [Lk1a]
          · iexact Lk1a
          · isplitl [Lk2b]
            · iexact Lk2b
            · iexact Lk3b
        · icases (BI.persistent_entails_right (delayed_agree (GF := GF) (lkName GF)
            (some (k, sa1 \ ({k} : LtAtomSet))) (some (k2, a2))))
            $$ [$Lk1a $Lk2b] with ⟨%hlkeq, Lk1b, Lk2c⟩
          obtain ⟨hk2, ha2⟩ : k2 = k ∧ a2 = sa1 \ ({k} : LtAtomSet) := by
            injection hlkeq with hlkeq
            exact ⟨(congrArg Prod.fst hlkeq).symm, (congrArg Prod.snd hlkeq).symm⟩
          subst k2
          subst a2
          iunfold outerInv at OuB
          icases OuB with ⟨%optk, >Delayed2, OuX⟩
          icases (BI.persistent_entails_right (delayed_agree (GF := GF) (dName GF)
            (some (k, sa1 \ ({k} : LtAtomSet))) optk))
            $$ [$DelayB $Delayed2] with ⟨%hdeq, DelayB2, Delayed3⟩
          subst hdeq
          dsimp only
          icases OuX with ⟨OuX1, >%hou⟩
          obtain ⟨hksa2, hksd2, hsa2eq⟩ := hou
          subst sa2
          ihave OuC : iprop(▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
              (sa1 \ ({k} : LtAtomSet)) sd2 blocked2) $$ [Delayed3 OuX1]
          · unfold outerInv
            iexists (some (k, sa1 \ ({k} : LtAtomSet)))
            dsimp only
            inext
            isplitl [Delayed3]
            · iexact Delayed3
            · isplitl [OuX1]
              · iexact OuX1
              · ipureintro
                exact ⟨hksa2, hksd2, rfl⟩
          · rcases Decidable.em (k ∈ blocked2) with hkb | hkb
            · iexfalso
              iunfold llftAliveDef' at BloB
              icases (bigSepS_delete (PROP := IProp GF) (S := LtAtomSet)
                (Φ := fun x => Alive (GF := GF) (llftName GF) x) hkb).mp $$ BloB
                with ⟨BloK, -⟩
              iapply lt_alive_dead_false (GF := GF) (llftName GF) k
              isplit
              · iexact BloK
              · iexact dead
            · obtain ⟨Lsel, hLsel⟩ : ∃ l, l = List.filter
                  (fun e : Lft × SliceName => decide (k ∈ setMapSwell e.1)) E2 := ⟨_, rfl⟩
              obtain ⟨Rsel, hRsel⟩ : ∃ l, l = List.filter
                  (fun e : Lft × SliceName => !decide (k ∈ setMapSwell e.1)) E2 := ⟨_, rfl⟩
              have hperm : (Lsel ++ Rsel).Perm E2 := by
                rw [hLsel, hRsel]; exact List.filter_append_perm _ _
              have hms : (Iris.Std.ListPerm.ofList (List.map Prod.fst E2) : LftMS)
                  = Iris.Std.ListPerm.ofList (List.map Prod.fst Lsel)
                    ⊎ Iris.Std.ListPerm.ofList (List.map Prod.fst Rsel) := by
                have h1 : (Iris.Std.ListPerm.ofList
                      (List.map Prod.fst (Lsel ++ Rsel)) : LftMS)
                    = Iris.Std.ListPerm.ofList (List.map Prod.fst E2) :=
                  Quotient.sound (hperm.map Prod.fst)
                rw [← h1, List.map_append]
                rfl
              rw [hms]
              icases (bigSepL_perm (PROP := IProp GF)
                  (Φ := fun e : Lft × SliceName =>
                    iprop(▷ (OwnBorState (GF := GF) (llftName GF) e.2
                        (Borrow ∅ (setMapSwell e.1))
                      ∗ slice Nbox e.2 (specialOpen e.1)))) hperm).2 $$ SpEntB with SpEntC
              icases (bigSepL_append (PROP := IProp GF)
                  (Φ := fun _ (e : Lft × SliceName) =>
                    iprop(▷ (OwnBorState (GF := GF) (llftName GF) e.2
                        (Borrow ∅ (setMapSwell e.1))
                      ∗ slice Nbox e.2 (specialOpen e.1))))
                  (l₁ := Lsel) (l₂ := Rsel)).1 $$ SpEntC with ⟨EntL, EntR⟩
              have hLb : ∀ e : Lft × SliceName, e ∈ Lsel → b = true := by
                intro e he
                rw [hLsel] at he
                exact hswell
                  (swell_set_set_map e.1 k (of_decide_eq_true (List.mem_filter.mp he).2))
              have hLnil : b = false → Lsel = [] := by
                intro hb
                rcases hL2 : Lsel with _ | ⟨e, l⟩
                · rfl
                · exact absurd (hLb e (by rw [hL2]; exact List.mem_cons.mpr (Or.inl rfl)))
                    (by rw [hb]; exact Bool.noConfusion)
              have hEntLb : iprop([∗list] e ∈ Lsel,
                    ▷ (OwnBorState (GF := GF) (llftName GF) e.2
                        (Borrow ∅ (setMapSwell e.1))
                      ∗ slice Nbox e.2 (specialOpen e.1))) ⊢
                  iprop(▷?b ([∗list] e ∈ Lsel,
                    (OwnBorState (GF := GF) (llftName GF) e.2 (Borrow ∅ (setMapSwell e.1))
                      ∗ slice Nbox e.2 (specialOpen e.1)))) := by
                cases hb : b with
                | true => exact bigSepL_later_2
                | false => rw [hLnil hb]; exact .rfl
              icases hEntLb $$ EntL with EntLb
              have hX : iprop((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                      (sa1 \ {k}) sd2 blocked2)
                    ∗ Outlives (GF := GF) (oName GF) outlives1
                    ∗ Dead (GF := GF) (llftName GF) k
                    ∗ Delayed (GF := GF) (dName GF) (some (k, sa1 \ {k}))) ⊢
                  iprop(|={((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset),
                      (∅ : CoPset)}=>
                    ▷?b (|={(∅ : CoPset),
                        ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
                      ((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                            (sa1 \ {k}) sd2 blocked2)
                        ∗ Outlives (GF := GF) (oName GF) outlives1
                        ∗ Delayed (GF := GF) (dName GF) none))) :=
                (wand_entails (outer_kill_lt_step2 (GF := GF) (llftName GF) (oName GF)
                    (dName GF) (sa1 \ {k}) sd2 blocked2 outlives1 k (sa1 \ {k}) b
                    hswell hkb Houtlives)).trans
                  (step_opt_mono _ _ b _ kill2_mask_sub_inner)
              imod hX $$ [$OuC $O1 $dead $DelayB2] with X
              imodintro
              inext
              imod X with ⟨InvC, OutlC, DelayC⟩
              have hcollL : ∀ e : Lft × SliceName, e ∈ Lsel →
                  setMapSwell e.1 ⊆ (sa1 \ ({k} : LtAtomSet)) ∪ sd2
                    ∧ k ∈ setMapSwell e.1 := by
              -- `e ∈ Lsel` means `e ∈ E2` and `k ∈ setMapSwell e.1`
                intro e he
                rw [hLsel] at he
                obtain ⟨heE2, hkin⟩ := List.mem_filter.mp he
                refine ⟨fun x hx => ?_, of_decide_eq_true hkin⟩
                rcases LawfulSet.mem_union.mp (Hcert2 e heE2 x hx) with h | h
                · exact LawfulSet.mem_union.mpr (Or.inl h)
                · exact LawfulSet.mem_union.mpr
                    (Or.inr ((LawfulSet.mem_singleton.mp h) ▸ hksd2))
              have hcertR : ∀ e : Lft × SliceName, e ∈ Rsel →
                  setMapSwell e.1 ⊆ sa1 \ ({k} : LtAtomSet) := by
                intro e he
                rw [hRsel] at he
                obtain ⟨heE2, hknotin⟩ := List.mem_filter.mp he
                have hknot : ¬(k ∈ setMapSwell e.1) :=
                  of_decide_eq_false (by simpa using hknotin)
                intro x hx
                rcases LawfulSet.mem_union.mp (Hcert2 e heE2 x hx) with h | h
                · exact h
                · exact absurd ((LawfulSet.mem_singleton.mp h) ▸ hx) hknot
              have hcoll : iprop(Delayed (GF := GF) (dName GF) none
                    ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                        (sa1 \ {k}) sd2 blocked2)
                    ∗ Outlives (GF := GF) (oName GF) outlives1
                    ∗ iOwn (F := AuthCF LftMSRa) (spName GF)
                        (● (LeibnizMultiSet.ofSet
                          (Iris.Std.ListPerm.ofList (List.map Prod.fst Lsel)
                            ⊎ Iris.Std.ListPerm.ofList (List.map Prod.fst Rsel))))
                    ∗ ([∗list] e ∈ Lsel, (OwnBorState (GF := GF) (llftName GF) e.2
                          (Borrow ∅ (setMapSwell e.1))
                        ∗ slice Nbox e.2 (specialOpen e.1)))) ⊢
                  iprop(|={((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
                    (Delayed (GF := GF) (dName GF) none
                      ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                          (sa1 \ {k}) sd2 blocked2)
                      ∗ Outlives (GF := GF) (oName GF) outlives1
                      ∗ iOwn (F := AuthCF LftMSRa) (spName GF)
                          (● (LeibnizMultiSet.ofSet
                            (Iris.Std.ListPerm.ofList (List.map Prod.fst Rsel)))))) :=
                (wand_entails (spec_collect (GF := GF) k (sa1 \ {k}) sd2 blocked2 outlives1
                  Lsel (Iris.Std.ListPerm.ofList (List.map Prod.fst Rsel))
                  hcollL hksd2)).trans (fupd_mask_mono nbox_sub_inner)
              imod hcoll $$ [$DelayC $InvC $OutlC $SpAuthB $EntLb]
                with ⟨DelayD, InvD, OutlD, SpAuthD⟩
              imod (delayed_update (GF := GF) (lkName GF) (some (k, sa1 \ {k}))
                (some (k, sa1 \ {k})) none) $$ [$Lk1b $Lk2c] with ⟨Lk1c, Lk2d⟩
              ihave Qq2 : iprop(∃ sa sd blocked : LtAtomSet,
                  LtState (GF := GF) (llftName GF) sa sd
                    ∗ llftAliveDef' sa
                    ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                    ∗ llftAliveDef' blocked
                    ∗ specInv sa)
                $$ [StateB AliveB InvD BloB SpAuthD EntR Lk1c Lk2d]
              · iexists (sa1 \ ({k} : LtAtomSet))
                iexists sd2
                iexists blocked2
                unfold specInv
                isplitl [StateB]
                · iexact StateB
                · isplitl [AliveB]
                  · iexact AliveB
                  · isplitl [InvD]
                    · iexact InvD
                    · isplitl [BloB]
                      · iexact BloB
                      · iexists Rsel
                        isplitl [SpAuthD]
                        · iexact SpAuthD
                        · isplitl [EntR]
                          · iexact EntR
                          · ileft
                            isplitl []
                            · ipureintro; exact hcertR
                            · isplitl [Lk1c]
                              · iexact Lk1c
                              · iexact Lk2d
              · imod back2 $$ Qq2 with -
                ihave Cl : iprop(▷ (∃ outlives, £ 1
                      ∗ Delayed (GF := GF) (dName GF) none
                      ∗ Outlives (oName GF) outlives
                      ∗ ∃ m, £ m ∗ ∀ o, ⌜o ∈ outlives⌝ -∗
                          (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                            Alive (llftName GF) o.2)))
                  $$ [Lc DelayD OutlD O2]
                · iexists outlives1
                  inext
                  isplitl [Lc]
                  · iexact Lc
                  · isplitl [DelayD]
                    · iexact DelayD
                    · isplitl [OutlD]
                      · iexact OutlD
                      · iexact O2
                · imod Hclose $$ Cl with -
                  imodintro
                  iexact dead
      · obtain ⟨oalive, hoin, hosub⟩ :
            ∃ oalive : LtAtomSet, (oalive, k) ∈ outlives1
              ∧ oalive ⊆ sa1 \ ({k} : LtAtomSet) := by
          rcases Classical.em (∃ oalive : LtAtomSet, (oalive, k) ∈ outlives1
              ∧ oalive ⊆ sa1 \ ({k} : LtAtomSet)) with h | h
          · exact h
          · exact absurd (fun other hin hsub => h ⟨other, hin, hsub⟩) Hsome
        imod (fupd_mask_subseteq (PROP := IProp GF)
          (E1 := (↑Nllft : CoPset) \ (↑NllftO : CoPset)) (E2 := (∅ : CoPset))
          LawfulSet.empty_subset) with Hupd
        imod (sep_of_wand₂ (lc_fupd_elim_later (PROP := IProp GF) (E := (∅ : CoPset))
          (P := iprop(∃ m : Nat, £ m ∗ ∀ o, ⌜o ∈ outlives1⌝ -∗
            (llftAliveDef' (GF := GF) o.1 &&{(↑NllftG : CoPset); m}&&>
              Alive (llftName GF) o.2))))) $$ [$Lc $O2] with ⟨%m, Lcm, Oall⟩
        imodintro
        inext
        imod Hupd with -
        have hsing : llftAliveDef' (GF := GF) ({k} : LtAtomSet)
            = Alive (GF := GF) (llftName GF) k := by
          unfold llftAliveDef'
          exact (bigSepS_singleton (PROP := IProp GF) (S := LtAtomSet)
            (Φ := fun x => Alive (GF := GF) (llftName GF) x) (x := k)).to_eq
        have hg2 : (llftAliveDef' (GF := GF) oalive &&{(↑NllftG : CoPset); m}&&>
              Alive (GF := GF) (llftName GF) k) ⊢
            (llftAliveDef' (GF := GF) oalive &&{(↑NllftG : CoPset); m}&&>
              llftAliveDef' ({k} : LtAtomSet)) := by rw [hsing]
        ihave Pin : (iprop(⌜(oalive, k) ∈ outlives1⌝) : IProp GF) $$ []
        · ipureintro; exact hoin
        · ihave Oguard := Oall $$ %(oalive, k) Pin
          dsimp only
          icases hg2 $$ Oguard with Oguard2
          ihave LFT : llftCtx (GF := GF) $$ []
          · unfold llftCtx llftCtxDef
            isplitl []
            · iexact Other
            · isplitl []
              · iexact Ctx
              · iexact Octx
          · ihave Dk : llftDeadDef' (GF := GF) ({k} : LtAtomSet) $$ []
            · unfold llftDeadDef'
              iexists k
              isplitl []
              · ipureintro; exact LawfulSet.mem_singleton.mpr rfl
              · iexact dead
            · have hincl4 : iprop(llftCtx (GF := GF)
                    ∗ (llftAliveDef' (GF := GF) oalive &&{(↑NllftG : CoPset); m}&&>
                        llftAliveDef' ({k} : LtAtomSet))
                    ∗ llftDeadDef' (GF := GF) ({k} : LtAtomSet)
                    ∗ £ m) ⊢
                  iprop(|={(↑Nllft : CoPset) \ (↑NllftO : CoPset)}=>
                    llftDeadDef' (GF := GF) oalive) :=
                (sep_of_wand₄ (llftl_incl_dead_implies_dead_unswell_later (GF := GF)
                  (↑NllftG : CoPset) oalive ({k} : LtAtomSet) m (fun _ hx => hx))).trans
                  (fupd_mask_mono nllftG_sub_outer)
              imod hincl4 $$ [$LFT $Oguard2 $Dk $Lcm] with #Odead
              imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
                  iprop(∃ sa sd blocked : LtAtomSet,
                    LtState (GF := GF) (llftName GF) sa sd
                      ∗ llftAliveDef' sa
                      ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                      ∗ llftAliveDef' blocked
                      ∗ specInv sa)
                  ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) (↑Nmain : CoPset)
                  nmain_sub_outer)) $$ [$Ctx] with ⟨J3, back3⟩
              icases J3 with ⟨%sa3, %sd3, %blocked3, -, AliveC, OuD, -, SpecC⟩
              iunfold specInv at SpecC
              icases SpecC with ⟨%E3, -, -, SpCC⟩
              icases SpCC with (⟨-, Lk2e, Lk3e⟩ | ⟨%k3, %a3, Lk2e, DelayE, -⟩)
              · iexfalso
                iapply sep_of_wand₃ (delayed_three_false (GF := GF) (lkName GF)
                  (some (k, sa1 \ {k})) none none)
                isplitl [Lk1a]
                · iexact Lk1a
                · isplitl [Lk2e]
                  · iexact Lk2e
                  · iexact Lk3e
              · icases (BI.persistent_entails_right (delayed_agree (GF := GF) (lkName GF)
                  (some (k, sa1 \ ({k} : LtAtomSet))) (some (k3, a3))))
                  $$ [$Lk1a $Lk2e] with ⟨%hlkeq3, Lk1e, Lk2f⟩
                obtain ⟨hk3, ha3⟩ : k3 = k ∧ a3 = sa1 \ ({k} : LtAtomSet) := by
                  injection hlkeq3 with hlkeq3
                  exact ⟨(congrArg Prod.fst hlkeq3).symm, (congrArg Prod.snd hlkeq3).symm⟩
                subst k3
                subst a3
                iunfold outerInv at OuD
                icases OuD with ⟨%optk3, >Delayed4, OuY⟩
                icases (BI.persistent_entails_right (delayed_agree (GF := GF) (dName GF)
                  (some (k, sa1 \ ({k} : LtAtomSet))) optk3))
                  $$ [$DelayE $Delayed4] with ⟨%hdeq3, DelayE2, Delayed5⟩
                subst hdeq3
                dsimp only
                icases OuY with ⟨-, >%hou3⟩
                obtain ⟨-, -, hsa3eq⟩ := hou3
                subst sa3
                have hsub2 : llftAliveDef' (GF := GF) (sa1 \ ({k} : LtAtomSet)) ⊢
                    llftAliveDef' (GF := GF) oalive := by
                  unfold llftAliveDef'
                  exact bigSepS_subseteq (PROP := IProp GF) (S := LtAtomSet)
                    (Φ := fun x => Alive (GF := GF) (llftName GF) x) hosub
                icases hsub2 $$ AliveC with AliveD
                iexfalso
                iapply sep_of_wand₂ (llftl_not_own_end_unswell (GF := GF) oalive)
                isplitl [AliveD]
                · iexact AliveD
                · iexact Odead
  · icases (delayed_agree (GF := GF) (dName GF) none (some (kbad, abad)))
      $$ [$Delay $Dbad] with %hbad
    exact absurd hbad (by intro h; cases h)

/-- `lifetime_full.llftl_end'`. -/
theorem llftl_end' (κ : Lft) (hnotempty : κ ≠ llftEmpty) :
    ⊢ iprop(llftCtx (GF := GF) -∗ llftAlive κ
      ={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=∗ llftDead κ) := by
  obtain ⟨k, hk⟩ : ∃ k, k ∈ κ := LawfulSet.nonempty_iff.mp hnotempty
  iintro LFT A
  ihave A' : Alive (GF := GF) (llftName GF) (LtAtomSwell k) $$ [A]
  · iunfold llftAlive at A
    iunfold llftAliveDef at A
    icases (bigSepS_delete (PROP := IProp GF) (S := Lft)
      (Φ := fun j => Alive (GF := GF) (llftName GF) (LtAtomSwell j)) hk).mp $$ A
      with ⟨A1, -⟩
    iexact A1
  · imod (llftl_end_maybe_swell' (GF := GF) (LtAtomSwell k) true (fun _ => rfl))
      $$ LFT A' with J
    imodintro
    inext
    imod J with D
    imodintro
    iunfold llftDead
    iunfold llftDeadDef
    iexists k
    isplitl []
    · ipureintro; exact hk
    · iexact D

/-- `lifetime_full.llftl_begin` — LeLiLo-Begin. -/
theorem llftl_begin (E : CoPset) (hmask : (↑Nllft : CoPset) ⊆ E) :
    llftCtx (GF := GF) ⊢
      iprop(|={E}=> ∃ κ : Lft, llftAlive κ ∗ □ (llftAlive κ
        ={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=∗ llftDead κ)) := by
  iintro #ctx
  imod (llftl_begin' E hmask) $$ ctx with ⟨%κ, Alv, %nonemp⟩
  imodintro
  iexists κ
  isplitl [Alv]
  · iexact Alv
  · imodintro
    iapply llftl_end' κ nonemp $$ ctx

/-! ## Shared borrows -/

/-- `lifetime_full.llftl_borrow_shared_maybe_swell`. -/
theorem llftl_borrow_shared_maybe_swell (E : CoPset) (κ : LtAtomSet) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(▷ P ={E}=∗ ((llftAliveDef' (GF := GF) κ &&{(↑NllftG : CoPset)}&&> iprop(▷ P))
      ∗ (llftDeadDef' κ ={E}=∗ ▷ P))) := by
  have hNG : (↑NllftG : CoPset) ⊆ E := nclose_subseteq' "guarding" hmask
  -- The guard half: `guards_cancel_or` cancels the "dead" disjunct.
  have hguard : ∀ γc : GName,
      (iprop(True) &&{(↑NllftG : CoPset)}&&>
          iprop(▷ (P ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc)))) ⊢
        (llftAliveDef' (GF := GF) κ &&{(↑NllftG : CoPset)}&&> iprop(▷ P)) := by
    intro γc
    haveI : Timeless (CCancel (GF := GF) γc) := by unfold CCancel; infer_instance
    have qrx : iprop(llftAliveDef' (GF := GF) κ ∧ (llftDeadDef' κ ∗ CCancel γc)) ⊢
        (iprop(False) : IProp GF) :=
      (BI.and_intro and_elim_l (and_elim_r.trans sep_elim_left)).trans
        (persistent_and_sep_mp.trans (sep_of_wand₂ (llftl_not_own_end_unswell κ)))
    have h1 : (iprop(True) &&{(↑NllftG : CoPset)}&&>
          iprop(▷ (P ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc)))) ⊢
        (llftAliveDef' (GF := GF) κ &&{(↑NllftG : CoPset)}&&>
          iprop(▷ (P ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc)))) :=
      use_valid_left (guards_true (↑NllftG : CoPset) (llftAliveDef' κ) 0)
        (sep_of_wand₂ (guards_transitive (↑NllftG : CoPset) (llftAliveDef' κ) iprop(True)
          iprop(▷ (P ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc)))))
    have h2 : (llftAliveDef' (GF := GF) κ &&{(↑NllftG : CoPset)}&&>
          iprop(iprop(▷ P) ∨ iprop(▷ (llftDeadDef' (GF := GF) κ ∗ CCancel γc)))) ⊢
        (llftAliveDef' (GF := GF) κ &&{(↑NllftG : CoPset)}&&>
          iprop(iprop(▷ P) ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc))) :=
      use_valid_right (guards_remove_later_or_r
          iprop(llftDeadDef' (GF := GF) κ ∗ CCancel γc) iprop(▷ P) (↑NllftG : CoPset))
        (sep_of_wand₂ (guards_transitive (↑NllftG : CoPset) (llftAliveDef' κ)
          iprop(iprop(▷ P) ∨ iprop(▷ (llftDeadDef' (GF := GF) κ ∗ CCancel γc)))
          iprop(iprop(▷ P) ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc))))
    have hcancel := guards_cancel_or (llftAliveDef' (GF := GF) κ) (llftAliveDef' κ)
      iprop(llftDeadDef' (GF := GF) κ ∗ CCancel γc) iprop(▷ P)
      (↑NllftG : CoPset) (↑NllftG : CoPset) 0 qrx
    rw [show ((↑NllftG : CoPset) ∪ (↑NllftG : CoPset)) = (↑NllftG : CoPset) from
      LawfulSet.union_idem] at hcancel
    refine h1.trans ?_
    rw [(BI.later_or (P := P)
      (Q := iprop(llftDeadDef' (GF := GF) κ ∗ CCancel γc))).to_eq]
    refine h2.trans ?_
    rw [(BI.or_comm (P := iprop(▷ P))
      (Q := iprop(llftDeadDef' (GF := GF) κ ∗ CCancel γc))).to_eq]
    exact use_valid_left (guards_refl (↑NllftG : CoPset) (llftAliveDef' κ) 0) hcancel
  iintro HP
  imod (new_cancel (GF := GF)) with ⟨%γc, c1⟩
  haveI : Timeless (CCancel (GF := GF) γc) := by unfold CCancel; infer_instance
  ihave HPor : iprop(▷ (P ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc))) $$ [HP]
  · inext
    ileft
    iexact HP
  · imod (guards_alloc_with_inv NllftG E
      iprop(P ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc))) $$ HPor with ⟨#Tinv, #Tguard⟩
    imodintro
    isplit
    · iapply hguard γc
      iexact Tguard
    · iintro deadk
      imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
        iprop(▷ (P ∨ (llftDeadDef' (GF := GF) κ ∗ CCancel γc))) E (↑NllftG : CoPset) hNG))
        $$ [$Tguard] with ⟨J, K⟩
      rw [(BI.later_or (P := P)
        (Q := iprop(llftDeadDef' (GF := GF) κ ∗ CCancel γc))).to_eq]
      icases J with (HP2 | Jd)
      · ihave Kc : iprop(|={E \ (↑NllftG : CoPset),E}=> True) $$ [K deadk c1]
        · iapply K
          iright
          inext
          isplitl [deadk]
          · iexact deadk
          · iexact c1
        · imod Kc with -
          imodintro
          iexact HP2
      · icases Jd with ⟨-, c2⟩
        imod c2 with c2'
        iexfalso
        iapply cancel_cancel_false (GF := GF) γc
        isplitl [c1]
        · iexact c1
        · iexact c2'

/-- `lifetime_full.llftl_borrow_shared` — LeLiLo-Shr-Borrow. -/
theorem llftl_borrow_shared (E : CoPset) (κ : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(▷ P ={E}=∗ ((llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> iprop(▷ P))
      ∗ (llftDead κ ={E}=∗ ▷ P))) := by
  have h := llftl_borrow_shared_maybe_swell (GF := GF) E (setMapSwell κ) P hmask
  rw [llftAliveDef'_setMapSwell κ, llftDeadDef'_setMapSwell κ] at h
  exact h

/-- `lifetime_full.llftl_borrow_shared_persistent` — LeLiLo-Shr-Pers. -/
theorem llftl_borrow_shared_persistent (κ : Lft) (P : IProp GF) :
    Persistent (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> iprop(▷ P)) :=
  inferInstance

end LlftLogic

end VerusBelt.Lifetime
