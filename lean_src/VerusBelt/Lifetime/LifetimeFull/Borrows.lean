/-
Port of `src/lambda_verus/lifetime/lifetime_full.v` (lines 900–2599) from the VerusBelt
Rocq development.
-/
module

public import Iris
public import VerusBelt.Lifetime.LifetimeFull.Lifetimes
public import VerusBelt.Guarding.Lib.Fractional

@[expose] public section

/-!
# `lifetime_full` — the Leaf Lifetime Logic, part 2: the borrow layer

This is the second half of `src/lambda_verus/lifetime/lifetime_full.v` (lines 900–2599):
indexed borrows (`idxBor`), full borrows (`fullBor`), their accessors, the derived rules,
the guarded accessors, special openings, and the allocation of `llftCtx`.

`VerusBelt/Lifetime/LifetimeFull/Lifetimes.lean` is part 1 (lines 1–900).

## Porting notes

* Rocq's notations `&{ κ }` and `&{ κ , i }` *do* parse in Lean and are reproduced
  verbatim, as `scoped notation:max` in `VerusBelt.Lifetime` (so they are in scope inside
  this namespace and for anything that `open`s it, exactly like part 1's `⊓` and `⊑`).
  Rocq's `@[ κ ]` / `[† κ ]` cannot be reproduced (see part 1), so they still appear as
  `llftAlive κ` / `llftDead κ`.
* Rocq `seal`/`unseal` (`idx_bor`, `full_bor`) becomes a plain `def` plus an `_unseal`
  equation that holds by `rfl`, exactly as in part 1.
* `Idx := slice_name * gset nat` is `Idx := Iris.SliceName × Lft`.  Rocq destructs
  `let (sn, κ') := idx`; the Lean statements use `idx.1` / `idx.2` instead, which is the
  same proposition.
* The `Proper ((≡) ==> (≡))` instances (`full_bor_proper`, `idx_bor_proper`) are
  **vacuous** in Lean: iris-lean's OFE is Leibniz, so `P ≡ Q` on `IProp GF` is `P = Q`
  and the statements are `congrArg`.  Following `PORTING.md`, they are not re-declared;
  the `NonExpansive` / `Contractive` instances carry all the content.
* `VerusBelt.Guarding.Lib.Fractional` is a new `import` relative to part 1; it is needed
  only by `llftl_split_token`.

## Status

All declarations of `lifetime_full.v:900-2599` are present with faithful statements, and all
of them are proved: there is no `sorry` and no `PORT-TODO` left in this file.  Verified with
`#print axioms`: each of the 84 public declarations depends only on
`[propext, Classical.choice, Quot.sound]`, i.e. no `sorryAx`.

### The `[OrdIncN (IResUR GF)]` deviation

Three statements carry an extra `[OrdIncN (IResUR GF)]` instance that the Rocq originals do
not have: `llftl_sep_join`, `llftl_idx_bor_unnest` and `llftl_reborrow`.  Their Rocq proofs
go through `llftl_incl_glb`, which in Lean carries that instance — iris-lean's `sep` is an
*ordered* decomposition, and `OrdIncN (IResUR GF)` is not synthesizable from the bundle
interface (see `PORTING.md`).  It is discharge-able at a concrete bundle with
`Internal.ordIncN_iResUR`, exactly as in `Guard/Laws.lean`'s `Point` section,
`Protocol.lean`'s `sp_exchange_with_extra_guard*` and part 1's `llftl_incl_glb`.  The
instance is propagated to the seven downstream statements that use those three:
`llftl_bor_unnest`, `llftl_bor_acc_special`, `llftl_bor_acc_special_guarded`,
`llftl_bor_acc_special_guarded_dead` and their three indexed variants.

`llftl_idx_bor_guard'` would *also* need it if its Rocq proof were transcribed, because
Rocq takes the greatest lower bound `κ ⊓ κ'` there via `llftl_incl_glb`.  It is instead
proved by strengthening the two containments `set_map LtAtomSwell κ ⊆ sa` and
`set_map LtAtomSwell κ' ⊆ sa` separately (`guards_strengthen_exists3` applied twice, from
`@[κ]` and from `@[κ']`, then re-merged with a `leaf_hyp … rhs to …`), so its statement —
and hence `llftl_idx_bor_guard`, `llftl_bor_guard_later` and `llftl_bor_guard` — stays
exactly as in Rocq.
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

/-- `lifetime_full.Idx`.

The index of a borrow: the box slice holding the borrowed proposition, together with the
borrow's internal lifetime. -/
abbrev Idx : Type := Iris.SliceName × Lft

section Plumbing

variable {GF : BundledGFunctors}

local bi (IProp GF)

/-! ## Plumbing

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

/-- Use a lemma stated in Rocq's `⊢ A -∗ B -∗ C -∗ D -∗ E` shape as an `A ∗ B ∗ C ∗ D ⊢ E`
entailment (the four-premise companion of `sep_of_wand₃`). -/
private theorem sep_of_wand₄ {A B C D E : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C -∗ D -∗ E)) :
    iprop(A ∗ B ∗ C ∗ D) ⊢ E :=
  (((sep_mono_right sep_assoc.mpr).trans sep_assoc.mpr).trans
    (sep_mono_left (sep_of_wand₃ h))).trans wand_elim_left

end Plumbing

/-! ## Mask arithmetic

Rocq discharges all of these with `solve_ndisj`.  Part 1 keeps its copies `private`, so
they are re-derived here. -/

section Masks

/-- A set-level helper for the `solve_ndisj` obligations: Rocq's mask bookkeeping
`↑N ⊆ E ∖ ↑N'` always factors as "included, and disjoint from what was removed". -/
private theorem subset_diff_of {S A : Type _} [Iris.Std.LawfulSet S A] {X Y Z : S}
    (hsub : X ⊆ Z) (hdisj : X ## Y) : X ⊆ Z \ Y :=
  fun x hx => LawfulSet.mem_diff.mpr ⟨hsub x hx, fun hy => hdisj x ⟨hx, hy⟩⟩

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

/-- `↑Nbox ∪ ↑NllftUsr ⊆ (↑Nllft ∖ ↑NllftO) ∖ ↑Nmain`, the mask of `outer_unborrow_end`. -/
private theorem box_usr_sub_inner :
    ((↑Nbox : CoPset) ∪ (↑NllftUsr : CoPset)) ⊆
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) := by
  have husr : (↑NllftUsr : CoPset) ⊆
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) :=
    subset_diff_of
      (subset_diff_of (nclose_subseteq Nllft "user")
        (ndot_ne_disjoint Nllft (by decide)))
      (LawfulSet.disjoint_subset_right (nclose_subseteq NllftG "main")
        (ndot_ne_disjoint Nllft (by decide)))
  intro x hx
  rcases LawfulSet.mem_union.mp hx with h | h
  · exact nbox_sub_inner x h
  · exact husr x h

/-! ### The same, relative to an arbitrary outer mask `E ⊇ ↑Nllft` -/

private theorem nllftO_sub {E : CoPset} (hmask : (↑Nllft : CoPset) ⊆ E) :
    (↑NllftO : CoPset) ⊆ E :=
  LawfulSet.subset_trans nllftO_sub_nllft hmask

private theorem nllftG_sub_outer' {E : CoPset} (hmask : (↑Nllft : CoPset) ⊆ E) :
    (↑NllftG : CoPset) ⊆ E \ (↑NllftO : CoPset) :=
  subset_diff_of (LawfulSet.subset_trans nllftG_sub_nllft hmask) nllftG_disj_nllftO

private theorem nmain_sub_outer' {E : CoPset} (hmask : (↑Nllft : CoPset) ⊆ E) :
    (↑Nmain : CoPset) ⊆ E \ (↑NllftO : CoPset) :=
  LawfulSet.subset_trans (nclose_subseteq NllftG "main") (nllftG_sub_outer' hmask)

private theorem nbox_sub_inner' {E : CoPset} (hmask : (↑Nllft : CoPset) ⊆ E) :
    (↑Nbox : CoPset) ⊆ (E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) :=
  subset_diff_of
    (LawfulSet.subset_trans (nclose_subseteq NllftG "box") (nllftG_sub_outer' hmask))
    (ndot_ne_disjoint NllftG (by decide))

end Masks

section LlftLogic

variable {GF : BundledGFunctors} [L : LlftLogicGS GF] [InvGS GF]

local bi (IProp GF)

omit [InvGS GF] in
/-- `big_sepS_set_map`, in the form in which the Rocq proofs use it
(`rewrite <- big_sepS_set_map` under `unseal`).  Part 1 keeps its copy `private`, so it
is re-derived here. -/
private theorem llftAliveDef'_setMapSwell (κ : Lft) :
    llftAliveDef' (GF := GF) (setMapSwell κ) = llftAlive κ :=
  (big_sepS_set_map κ).to_eq

omit [InvGS GF] in
/-- `dead_def_set_map`, in the form in which the Rocq proofs use it. -/
private theorem llftDeadDef'_setMapSwell (κ : Lft) :
    llftDeadDef' (GF := GF) (setMapSwell κ) = llftDead κ :=
  (dead_def_set_map κ).symm.to_eq

omit [InvGS GF] in
/-- `big_sepS_singleton` at `llftAliveDef'`, in the form in which the Rocq proofs use it
(`unfold llft_alive_def'; rewrite big_sepS_singleton`). -/
private theorem llftAliveDef'_singleton (a : LtAtom) :
    llftAliveDef' (GF := GF) ({a} : LtAtomSet) = Alive (GF := GF) (llftName GF) a := by
  unfold llftAliveDef'
  exact (bigSepS_singleton (PROP := IProp GF) (S := LtAtomSet)
    (Φ := fun k => Alive (GF := GF) (llftName GF) k) (x := a)).to_eq

/-! ## The sealed definitions of indexed and full borrows -/

/-- `lifetime_full.idx_bor_def'`.

The "unswelled" form of an indexed borrow, whose outer lifetime is an arbitrary set of
atoms rather than a `Lft`. -/
def idxBorDef' (κ : LtAtomSet) (idx : Idx) (P : IProp GF) : IProp GF :=
  iprop((llftAliveDef' κ &&{(↑NllftG : CoPset)}&&> llftAlive idx.2)
    ∗ (∃ P' : IProp GF, ▷ □ (P' ↔ P) ∗ slice Nbox idx.1 P'))

/-- `lifetime_full.idx_bor_def`. -/
def idxBorDef (κ : Lft) (idx : Idx) (P : IProp GF) : IProp GF :=
  iprop(llftIncl κ idx.2 ∗ (∃ P' : IProp GF, ▷ □ (P' ↔ P) ∗ slice Nbox idx.1 P'))

/-- `lifetime_full.full_bor_def`. -/
def fullBorDef (κ : Lft) (P : IProp GF) : IProp GF :=
  iprop(∃ sn : Iris.SliceName, ∃ κ' : Lft,
    llftIncl κ κ'
      ∗ (∃ P' : IProp GF, ▷ □ (P' ↔ P) ∗ slice Nbox sn P')
      ∗ OwnBorState (GF := GF) (llftName GF) sn
          (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet)))

/-- `lifetime_full.idx_bor`. -/
def idxBor (κ : Lft) (idx : Idx) (P : IProp GF) : IProp GF := idxBorDef κ idx P

/-- `lifetime_full.full_bor`. -/
def fullBor (κ : Lft) (P : IProp GF) : IProp GF := fullBorDef κ P

/-- `lifetime_full.idx_bor_unseal`. -/
theorem idxBor_unseal {κ : Lft} {idx : Idx} {P : IProp GF} :
    idxBor κ idx P = idxBorDef κ idx P := rfl

/-- `lifetime_full.full_bor_unseal`. -/
theorem fullBor_unseal {κ : Lft} {P : IProp GF} : fullBor κ P = fullBorDef κ P := rfl

/-- `lifetime_full.idx_bor_tok`. -/
def idxBorTok (idx : Idx) : IProp GF :=
  OwnBorState (GF := GF) (llftName GF) idx.1
    (Borrow (setMapSwell idx.2) ({defaultDead} : LtAtomSet))

@[inherit_doc fullBor] scoped notation:max "&{" κ "}" => fullBor κ
@[inherit_doc idxBor] scoped notation:max "&{" κ ", " i "}" => idxBor κ i

/-- `lifetime_full.pers_idx_bor`. -/
instance pers_idx_bor (κ : Lft) (idx : Idx) (P : IProp GF) :
    Persistent (idxBor (GF := GF) κ idx P) := by
  unfold idxBor idxBorDef; infer_instance

/-! ## Non-expansiveness and contractiveness -/

omit [InvGS GF] in
/-- `lifetime_full.full_bor_nonexpansive`. -/
instance full_bor_nonexpansive (κ : Lft) : NonExpansive (fullBor (GF := GF) κ) where
  ne _ _ _ h := by
    simp only [fullBor, fullBorDef]
    exact exists_ne fun _ => exists_ne fun _ =>
      sep_ne.ne .rfl (sep_ne.ne (exists_ne fun _ =>
        sep_ne.ne (BI.later_ne.ne (intuitionistically_ne.ne (iff_ne.ne .rfl h))) .rfl) .rfl)

omit [InvGS GF] in
/-- `lifetime_full.full_bor_contractive`. -/
instance full_bor_contractive (κ : Lft) : Contractive (fullBor (GF := GF) κ) where
  distLater_dist h := by
    simp only [fullBor, fullBorDef]
    refine exists_ne fun _ => exists_ne fun _ =>
      sep_ne.ne .rfl (sep_ne.ne (exists_ne fun _ => sep_ne.ne ?_ .rfl) .rfl)
    exact Contractive.distLater_dist (f := BIBase.later (PROP := IProp GF))
      (fun m hm => intuitionistically_ne.ne (iff_ne.ne .rfl (h m hm)))

omit [InvGS GF] in
/-- `lifetime_full.idx_bor_nonexpansive`. -/
instance idx_bor_nonexpansive (κ : Lft) (i : Idx) :
    NonExpansive (idxBor (GF := GF) κ i) where
  ne _ _ _ h := by
    simp only [idxBor, idxBorDef]
    exact sep_ne.ne .rfl (exists_ne fun _ =>
      sep_ne.ne (BI.later_ne.ne (intuitionistically_ne.ne (iff_ne.ne .rfl h))) .rfl)

omit [InvGS GF] in
/-- `lifetime_full.idx_bor_contractive`. -/
instance idx_bor_contractive (κ : Lft) (i : Idx) :
    Contractive (idxBor (GF := GF) κ i) where
  distLater_dist h := by
    simp only [idxBor, idxBorDef]
    refine sep_ne.ne .rfl (exists_ne fun _ => sep_ne.ne ?_ .rfl)
    exact Contractive.distLater_dist (f := BIBase.later (PROP := IProp GF))
      (fun m hm => intuitionistically_ne.ne (iff_ne.ne .rfl (h m hm)))

omit [InvGS GF] in
/-- `lifetime_full.timeless_idx_bor_tok`. -/
instance timeless_idx_bor_tok (i : Idx) : Timeless (idxBorTok (GF := GF) i) := by
  unfold idxBorTok OwnBorState iOwnLt; infer_instance

/-! ## Indexed borrows versus full borrows -/

/-- `lifetime_full.llftl_bor_idx`. -/
theorem llftl_bor_idx (κ : Lft) (P : IProp GF) :
    fullBor κ P ⊣⊢ iprop(∃ idx : Idx, idxBor κ idx P ∗ idxBorTok idx) := by
  unfold fullBor fullBorDef idxBor idxBorDef idxBorTok
  constructor
  · iintro ⟨%sn, %κ', F, G, H⟩
    iexists ((sn, κ') : Idx)
    isplitl [F G]
    · isplitl [F]
      · iexact F
      · iexact G
    · iexact H
  · iintro ⟨%idx, ⟨F, G⟩, H⟩
    iexists idx.1
    iexists idx.2
    isplitl [F]
    · iexact F
    · isplitl [G]
      · iexact G
      · iexact H

/-- `lifetime_full.llftl_bor_idx_to_full`. -/
theorem llftl_bor_idx_to_full (κ : Lft) (idx : Idx) (P : IProp GF) :
    ⊢ iprop(idxBor (GF := GF) κ idx P -∗ idxBorTok idx -∗ fullBor κ P) := by
  refine wand_of_sep₂ ?_
  exact (exists_intro (Ψ := fun i : Idx =>
    iprop(idxBor (GF := GF) κ i P ∗ idxBorTok i)) idx).trans (llftl_bor_idx κ P).mpr

/-- `lifetime_full.llftl_idx_shorten`. -/
theorem llftl_idx_shorten (κ κ' : Lft) (idx : Idx) (P : IProp GF) :
    ⊢ iprop(llftIncl (GF := GF) κ' κ -∗ idxBor κ idx P -∗ idxBor κ' idx P) := by
  refine wand_of_sep₂ ?_
  unfold idxBor idxBorDef
  iintro ⟨#g, #g2, slice⟩
  isplitl []
  · iapply llftl_incl_trans κ' κ idx.2 $$ g g2
  · iexact slice

/-! ## Making a set of atoms alive -/

/-- `lifetime_full.make_everything_alive`. -/
theorem make_everything_alive (new sa sd blocked : LtAtomSet) (E : CoPset)
    (hmask : (↑Nbox : CoPset) ⊆ E) :
    ⊢ iprop(LtState (GF := GF) (llftName GF) sa sd
      -∗ llftAliveDef' sa
      -∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
      -∗ Delayed (GF := GF) (dName GF) none
      -∗ specInv sa
      -∗ |={E}=> (∃ sa' : LtAtomSet,
        ⌜new ⊆ sa' ∪ sd⌝
          ∗ LtState (GF := GF) (llftName GF) sa' sd
          ∗ llftAliveDef' sa'
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa' sd blocked)
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ specInv sa')) := by
  induction new using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    iintro State Alv Ou Dl Spc
    imodintro
    iexists sa
    isplitl []
    · ipureintro
      exact fun y hy => absurd hy LawfulSet.mem_empty
    · isplitl [State]
      · iexact State
      · isplitl [Alv]
        · iexact Alv
        · isplitl [Ou]
          · iexact Ou
          · isplitl [Dl]
            · iexact Dl
            · iexact Spc
  | hadd x T hx IH =>
    iintro State Alv Ou Dl Spc
    imod IH $$ State Alv Ou Dl Spc
      with ⟨%sa', %HTin, State2, Alv2, Ou2, Dl2, Spc2⟩
    by_cases hin : x ∈ (sa' ∪ sd : LtAtomSet)
    · imodintro
      iexists sa'
      isplitl []
      · ipureintro
        intro y hy
        rcases LawfulSet.mem_insert.mp hy with heq | hy'
        · exact heq ▸ hin
        · exact HTin y hy'
      · isplitl [State2]
        · iexact State2
        · isplitl [Alv2]
          · iexact Alv2
          · isplitl [Ou2]
            · iexact Ou2
            · isplitl [Dl2]
              · iexact Dl2
              · iexact Spc2
    · have hxa : x ∉ sa' := fun h => hin (LawfulSet.mem_union.mpr (Or.inl h))
      have hxd : x ∉ sd := fun h => hin (LawfulSet.mem_union.mpr (Or.inr h))
      -- `llft_alive_def'` gains the new atom (cf. part 1's `haliveplus`).
      have haliveplus : iprop(Alive (GF := GF) (llftName GF) x ∗ llftAliveDef' sa') ⊢
          llftAliveDef' (GF := GF) (sa' ∪ ({x} : LtAtomSet)) := by
        unfold llftAliveDef'
        rw [show (sa' ∪ ({x} : LtAtomSet)) = ({x} : LtAtomSet) ∪ sa' from LawfulSet.union_comm]
        exact (sep_mono_left (bigSepS_singleton (PROP := IProp GF) (S := LtAtomSet)
            (Φ := fun j => Alive (GF := GF) (llftName GF) j) (x := x)).mpr).trans
          (bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
            (Φ := fun j => Alive (GF := GF) (llftName GF) j)
            (LawfulSet.disjoint_singleton_left.mpr hxa)).mpr
      have hX : iprop((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
              sa' sd blocked)
            ∗ Delayed (GF := GF) (dName GF) none) ⊢
          iprop(|={E}=> ((▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
              (sa' ∪ ({x} : LtAtomSet)) sd blocked)
            ∗ Delayed (GF := GF) (dName GF) none)) :=
        (wand_entails (outer_new_lt (GF := GF) (llftName GF) (oName GF) (dName GF)
          sa' sd blocked x hin)).trans (fupd_mask_mono hmask)
      imod hX $$ [$Ou2 $Dl2] with ⟨Ou3, Dl3⟩
      imod (Internals.new_lt (GF := GF) (llftName GF) x sa' sd hxa hxd) $$ State2
        with ⟨State3, A1, -⟩
      icases spec_inv_mono (GF := GF) sa' (sa' ∪ ({x} : LtAtomSet))
        LawfulSet.union_subset_left $$ Spc2 with Spc3
      imodintro
      iexists (sa' ∪ ({x} : LtAtomSet))
      isplitl []
      · ipureintro
        intro y hy
        rcases LawfulSet.mem_insert.mp hy with heq | hy'
        · exact LawfulSet.mem_union.mpr (Or.inl
            (LawfulSet.mem_union.mpr (Or.inr (heq ▸ LawfulSet.mem_singleton.mpr rfl))))
        · rcases LawfulSet.mem_union.mp (HTin y hy') with h | h
          · exact LawfulSet.mem_union.mpr (Or.inl (LawfulSet.mem_union.mpr (Or.inl h)))
          · exact LawfulSet.mem_union.mpr (Or.inr h)
      · isplitl [State3]
        · iexact State3
        · isplitl [A1 Alv2]
          · iapply haliveplus
            isplitl [A1]
            · iexact A1
            · iexact Alv2
          · isplitl [Ou3]
            · iexact Ou3
            · isplitl [Dl3]
              · iexact Dl3
              · iexact Spc3

/-- `lifetime_full.outer_get_dead`. -/
theorem outer_get_dead (alive dead blocked : LtAtomSet) :
    ⊢ iprop(Delayed (GF := GF) (dName GF) none
      -∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) alive dead blocked)
      -∗ ▷ ⌜defaultDead ∈ dead⌝) := by
  iintro Delayed1 OuInv
  inext
  iunfold outerInv at OuInv
  icases OuInv with ⟨%opt_k, Delayed2, Inner⟩
  icases (delayed_agree (GF := GF) (dName GF) none opt_k) $$ [$Delayed1 $Delayed2]
    with %heq
  subst heq
  dsimp only
  iunfold innerInv at Inner
  icases Inner with ⟨%mbs, %mprops, %Ptotal, %olv, -, -, -, -, %pures, -, -⟩
  ipureintro
  exact pures.2.1.2.2.1

omit [InvGS GF] in
/-- `lifetime_full.alive_alive_disjoint`. -/
theorem alive_alive_disjoint (κ κ' sa : LtAtomSet) (hksa : κ ⊆ sa) :
    ⊢ iprop(llftAliveDef' (GF := GF) sa -∗ llftAliveDef' κ -∗ llftAliveDef' κ'
      -∗ ⌜κ ## κ'⌝) := by
  by_cases hdisj : κ ## κ'
  · iintro Set1 Set2 Set3
    ipureintro
    exact hdisj
  · obtain ⟨x, hxk, hxk'⟩ : ∃ x, x ∈ κ ∧ x ∈ κ' :=
      Classical.byContradiction fun h => hdisj fun y hy => h ⟨y, hy⟩
    have hxsa : x ∈ sa := hksa x hxk
    unfold llftAliveDef'
    iintro Set1 Set2 Set3
    icases (bigSepS_delete (PROP := IProp GF) (S := LtAtomSet)
      (Φ := fun k => Alive (GF := GF) (llftName GF) k) hxsa).mp $$ Set1 with ⟨A1, -⟩
    icases (bigSepS_delete (PROP := IProp GF) (S := LtAtomSet)
      (Φ := fun k => Alive (GF := GF) (llftName GF) k) hxk).mp $$ Set2 with ⟨A2, -⟩
    icases (bigSepS_delete (PROP := IProp GF) (S := LtAtomSet)
      (Φ := fun k => Alive (GF := GF) (llftName GF) k) hxk').mp $$ Set3 with ⟨A3, -⟩
    iexfalso
    iapply alive_alive_alive_false (GF := GF) (llftName GF) x
    isplitl [A1]
    · iexact A1
    · isplitl [A2]
      · iexact A2
      · iexact A3

/-- `lifetime_full.augment_outlives`. -/
theorem augment_outlives (sa sd blocked : LtAtomSet) (outlives : OutlivesSet)
    (κ κ' : LtAtomSet) (E : CoPset) (n : Nat) (hk : κ ⊆ sa) (hk' : κ' ⊆ sa)
    (hmask : (↑Nbox : CoPset) ⊆ E) :
    ⊢ iprop((llftAliveDef' (GF := GF) κ &&{(↑NllftG : CoPset); n}&&> llftAliveDef' κ')
      -∗ £ n
      -∗ Delayed (GF := GF) (dName GF) none
      -∗ (▷ (Outlives (GF := GF) (oName GF) outlives ∗ ∃ m : Nat, £ m ∗
            ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2)))
      -∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
      -∗ LtState (GF := GF) (llftName GF) sa sd
      -∗ |={E}=> (∃ outlives' : OutlivesSet,
        ⌜∀ k : LtAtom, k ∈ κ' → (κ, k) ∈ outlives'⌝
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ (▷ (Outlives (GF := GF) (oName GF) outlives' ∗ ∃ m : Nat, £ m ∗
                ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives'⌝ -∗
                  (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                    Alive (GF := GF) (llftName GF) o.2)))
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ LtState (GF := GF) (llftName GF) sa sd)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  haveI hto : ∀ o : OutlivesSet, BI.Timeless (Outlives (GF := GF) (oName GF) o) :=
    fun _ => by unfold Outlives; infer_instance
  -- Rocq's three `bi.later_mono` + `delayed_agree` destructurings, fused into one.
  have hpure : iprop(Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ Outlives (GF := GF) (oName GF) outlives) ⊢
      iprop(▷ ⌜(∀ o : LtAtomSet × LtAtom, o ∈ outlives →
            o.1 ⊆ sa ∪ sd ∧ o.2 ∈ sa ∪ sd)
          ∧ outlivesConsistent sd outlives ∧ sa ## sd⌝) := by
    iintro ⟨D1, Ouu, Outll⟩
    inext
    iunfold outerInv at Ouu
    icases Ouu with ⟨%opt_k, D2, Inner⟩
    icases (delayed_agree (GF := GF) (dName GF) none opt_k) $$ [$D1 $D2] with %heq
    subst heq
    dsimp only
    icases (BI.persistent_entails_right (inv_get_outlives_condition
      (γ := llftName GF) (γo := oName GF) sa sd blocked outlives))
      $$ [$Inner $Outll] with ⟨%h1, Inner2, Outll2⟩
    icases (BI.persistent_entails_right (inv_get_outlives_consistent
      (γ := llftName GF) (γo := oName GF) sa sd blocked outlives))
      $$ [$Inner2 $Outll2] with ⟨%h2, Inner3, -⟩
    icases (inv_get_alive_dead_disj (γ := llftName GF) (γd := oName GF) sa sd blocked)
      $$ Inner3 with %h3
    ipureintro
    exact ⟨h1, h2, h3⟩
  -- Membership in `outlives ∪ set_map (λ k, (κ, k)) κ'`.
  have hmemo' : ∀ o : LtAtomSet × LtAtom,
      o ∈ (outlives ∪ Iris.Std.FiniteSet.map (S' := OutlivesSet)
          (fun k => ((κ : LtAtomSet), k)) κ' : OutlivesSet) ↔
        (o ∈ outlives ∨ ∃ x, x ∈ κ' ∧ o = (κ, x)) := by
    intro o
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases LawfulSet.mem_union.mp h with h' | h'
      · exact Or.inl h'
      · obtain ⟨x, hx, hx'⟩ :=
          (Iris.Std.FiniteSet.mem_map (S' := OutlivesSet) _ _ _).mp h'
        exact Or.inr ⟨x, hx', hx.symm⟩
    · rcases h with h | ⟨x, hx, rfl⟩
      · exact LawfulSet.mem_union.mpr (Or.inl h)
      · exact LawfulSet.mem_union.mpr (Or.inr
          ((Iris.Std.FiniteSet.mem_map (S' := OutlivesSet) _ _ _).mpr ⟨x, rfl, hx⟩))
  iintro #Hincl Lcn Dl ⟨>Outl, Hf⟩ Ou State
  icases Hf with ⟨%m, >Lcm, Hf2⟩
  ihave #Hfacts : iprop(▷ ⌜(∀ o : LtAtomSet × LtAtom, o ∈ outlives →
        o.1 ⊆ sa ∪ sd ∧ o.2 ∈ sa ∪ sd)
      ∧ outlivesConsistent sd outlives ∧ sa ## sd⌝) $$ [Dl Ou Outl]
  · iapply hpure
    isplitl [Dl]
    · iexact Dl
    · isplitl [Ou]
      · iexact Ou
      · iexact Outl
  · imod Hfacts with %hfacts
    obtain ⟨Howf, Hoc, Hdisj⟩ := hfacts
    have howf : ∀ o : LtAtomSet × LtAtom,
        o ∈ (outlives ∪ Iris.Std.FiniteSet.map (S' := OutlivesSet)
            (fun k => ((κ : LtAtomSet), k)) κ' : OutlivesSet) →
          o.1 ⊆ sa ∪ sd ∧ o.2 ∈ sa ∪ sd := by
      intro o ho
      rcases (hmemo' o).mp ho with h | ⟨x, hx, rfl⟩
      · exact Howf o h
      · exact ⟨fun y hy => LawfulSet.mem_union.mpr (Or.inl (hk y hy)),
          LawfulSet.mem_union.mpr (Or.inl (hk' x hx))⟩
    have hoc : outlivesConsistent sd (outlives ∪ Iris.Std.FiniteSet.map
        (S' := OutlivesSet) (fun k => ((κ : LtAtomSet), k)) κ' : OutlivesSet) := by
      intro o ho hdead
      rcases (hmemo' o).mp ho with h | ⟨x, hx, rfl⟩
      · exact Hoc o h hdead
      · exact (Hdisj x ⟨hk' x hx, hdead⟩).elim
    have hY : iprop(Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ Outlives (GF := GF) (oName GF) outlives) ⊢
        iprop(|={E}=> (Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ Outlives (GF := GF) (oName GF)
              (outlives ∪ Iris.Std.FiniteSet.map (S' := OutlivesSet)
                (fun k => ((κ : LtAtomSet), k)) κ'))) :=
      (outer_augment_outlives (γ := llftName GF) (γo := oName GF) (γd := dName GF)
        sa sd blocked outlives
        (outlives ∪ Iris.Std.FiniteSet.map (S' := OutlivesSet)
          (fun k => ((κ : LtAtomSet), k)) κ')
        howf LawfulSet.union_subset_left hoc).trans (fupd_mask_mono hmask)
    imod hY $$ [$Dl $Ou $Outl] with ⟨Dl2, Ou2, Outl2⟩
    imodintro
    iexists (outlives ∪ Iris.Std.FiniteSet.map (S' := OutlivesSet)
      (fun k => ((κ : LtAtomSet), k)) κ' : OutlivesSet)
    isplitl []
    · ipureintro
      exact fun y hy => (hmemo' (κ, y)).mpr (Or.inr ⟨y, hy, rfl⟩)
    · isplitl [Dl2]
      · iexact Dl2
      · isplitl [Outl2 Lcm Lcn Hf2]
        · inext
          isplitl [Outl2]
          · iexact Outl2
          · iexists (m + n)
            isplitl [Lcm Lcn]
            · iapply (lc_split (PROP := IProp GF) (n := m) (m := n)).mpr
              isplitl [Lcm]
              · iexact Lcm
              · iexact Lcn
            · iintro %o %hoin
              rcases (hmemo' o).mp hoin with h | ⟨x, hx, rfl⟩
              · iapply lguards_weaken_later (llftAliveDef' (GF := GF) o.1)
                  (Alive (GF := GF) (llftName GF) o.2) (↑NllftG : CoPset) m (m + n)
                  (Nat.le_add_right m n)
                iapply Hf2 $$ %o %h
              · dsimp only
                have hsplit : llftAliveDef' (GF := GF) κ' =
                    iprop(Alive (GF := GF) (llftName GF) x
                      ∗ [∗set] y ∈ (κ' \ ({x} : LtAtomSet)),
                          Alive (GF := GF) (llftName GF) y) := by
                  unfold llftAliveDef'
                  exact (bigSepS_delete (PROP := IProp GF) (S := LtAtomSet)
                    (Φ := fun y => Alive (GF := GF) (llftName GF) y) hx).to_eq
                have hg : ⊢ (llftAliveDef' (GF := GF) κ' &&{(↑NllftG : CoPset); 0}&&>
                    Alive (GF := GF) (llftName GF) x) := by
                  rw [hsplit]
                  exact guards_weaken_sep_l (↑NllftG : CoPset)
                    (Alive (GF := GF) (llftName GF) x)
                    iprop([∗set] y ∈ (κ' \ ({x} : LtAtomSet)),
                      Alive (GF := GF) (llftName GF) y) 0
                iapply lguards_weaken_later (llftAliveDef' (GF := GF) κ)
                  (Alive (GF := GF) (llftName GF) x) (↑NllftG : CoPset) n (m + n)
                  (Nat.le_add_left n m)
                iapply guards_transitive_left (↑NllftG : CoPset)
                  (llftAliveDef' (GF := GF) κ) (llftAliveDef' (GF := GF) κ')
                  (Alive (GF := GF) (llftName GF) x) n
                · iexact Hincl
                · iapply hg
        · isplitl [Ou2]
          · iexact Ou2
          · iexact State

/-! ## The forward direction of the indexed accessor -/

/-- `lifetime_full.llftl_idx_acc_fwd_later`.

The inclusion may have `n` laters, paid by `£ n`: the credits are deposited in the
outlives registry (`augment_outlives`). -/
theorem llftl_idx_acc_fwd_later (E : CoPset) (κ : LtAtomSet) (sn : Iris.SliceName)
    (κ' : Lft) (P : IProp GF) (n : Nat) (hmask : (↑Nllft : CoPset) ⊆ E) :
    iprop(llftCtx (GF := GF)
        ∗ (llftAliveDef' κ &&{(↑NllftG : CoPset); n}&&> llftAlive κ')
        ∗ (∃ P' : IProp GF, ▷ □ (P' ↔ P) ∗ slice Nbox sn P')) ⊢
      iprop(idxBorTok ((sn, κ') : Idx) ∗ llftAliveDef' κ ∗ £ n ={E}=∗ ((▷ P)
        ∗ OwnBorState (GF := GF) (llftName GF) sn
            (Unborrow κ (setMapSwell κ') ({defaultDead} : LtAtomSet)))) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  haveI hto : ∀ o : OutlivesSet, BI.Timeless (Outlives (GF := GF) (oName GF) o) :=
    fun _ => by unfold Outlives; infer_instance
  unfold llftCtx llftCtxDef idxBorTok
  rw [← llftAliveDef'_setMapSwell κ']
  iintro ⟨#⟨Other, Ctx, Octx⟩, #Incl, #Slice⟩ ⟨OwnBor, k, Lcn⟩
  icases Slice with ⟨%P', #PEquiv, #Slice1⟩
  imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  imod (make_everything_alive (κ ∪ setMapSwell κ' ∪ ({defaultDead} : LtAtomSet))
      sa sd blocked ((E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset))
      (nbox_sub_inner' hmask)) $$ State Alive Ou Delay Spec
    with ⟨%sa', %Hsa, State2, Alive2, Ou2, Delay2, Spec2⟩
  ihave #Hdd : iprop(▷ ⌜defaultDead ∈ sd⌝) $$ [Delay2 Ou2]
  · iapply outer_get_dead sa' sd blocked $$ Delay2 Ou2
  · imod Hdd with %hdd
    have hks : iprop(LtState (GF := GF) (llftName GF) sa' sd
        ∗ llftAliveDef' (GF := GF) κ) ⊢ (iprop(⌜κ ⊆ sa'⌝) : IProp GF) :=
      lt_state_alive_set (GF := GF) (llftName GF) κ sa' sd
    ihave #Hksa : (iprop(⌜κ ⊆ sa'⌝) : IProp GF) $$ [State2 k]
    · iapply hks
      isplitl [State2]
      · iexact State2
      · iexact k
    · icases Hksa with %hksa'
      have hdewf : ({defaultDead} : LtAtomSet) ⊆ sa' ∪ sd := fun y hy =>
        LawfulSet.mem_union.mpr (Or.inr ((LawfulSet.mem_singleton.mp hy) ▸ hdd))
      have hde : ¬(({defaultDead} : LtAtomSet) ## sd) := fun h =>
        h defaultDead ⟨LawfulSet.mem_singleton.mpr rfl, hdd⟩
      by_cases hk'sa : setMapSwell κ' ⊆ sa'
      · -- `κ'` is still alive: start the unborrow
        ihave #Hbd : (iprop(⌜κ ## blocked⌝) : IProp GF) $$ [Alive2 k Blo]
        · iapply alive_alive_disjoint κ blocked sa' hksa' $$ Alive2 k Blo
        · icases Hbd with %hbldisj
          imod (augment_outlives sa' sd blocked outlives κ (setMapSwell κ')
              ((E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) n hksa' hk'sa
              (nbox_sub_inner' hmask)) $$ Incl Lcn Delay2 O Ou2 State2
            with ⟨%outlives', %Ho', Delay3, O3, Ou3, State3⟩
          icases O3 with ⟨>Ostate, Oguards⟩
          have hX : iprop(Delayed (GF := GF) (dName GF) none
                ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                    sa' sd blocked)
                ∗ Outlives (GF := GF) (oName GF) outlives'
                ∗ OwnBorState (GF := GF) (llftName GF) sn
                    (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
                ∗ slice Nbox sn P') ⊢
              iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
                (Delayed (GF := GF) (dName GF) none
                  ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                      sa' sd (blocked ∪ κ))
                  ∗ Outlives (GF := GF) (oName GF) outlives'
                  ∗ OwnBorState (GF := GF) (llftName GF) sn
                      (Unborrow κ (setMapSwell κ') ({defaultDead} : LtAtomSet))
                  ∗ (▷ P'))) :=
            (wand_entails (outer_unborrow_start (γ := llftName GF) (γo := oName GF)
              (γd := dName GF) sa' sd blocked outlives' sn κ (setMapSwell κ')
              ({defaultDead} : LtAtomSet) P' hk'sa hdewf hde hbldisj hksa' Ho')).trans
              (fupd_mask_mono (nbox_sub_inner' hmask))
          imod hX $$ [$Delay3 $Ou3 $Ostate $OwnBor $Slice1]
            with ⟨Delay4, Ou4, Ostate2, OwnBor2, HP'⟩
          have hblplus : iprop(llftAliveDef' (GF := GF) blocked
              ∗ llftAliveDef' (GF := GF) κ) ⊢
              llftAliveDef' (GF := GF) (blocked ∪ κ) := by
            unfold llftAliveDef'
            exact (bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
              (Φ := fun j => Alive (GF := GF) (llftName GF) j)
              (LawfulSet.disjoint_symm hbldisj)).mpr
          ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
              LtState (GF := GF) (llftName GF) sa sd
                ∗ llftAliveDef' sa
                ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                ∗ llftAliveDef' blocked
                ∗ specInv sa) $$ [State3 Alive2 Ou4 Blo k Spec2]
          · iexists sa'
            iexists sd
            iexists (blocked ∪ κ)
            isplitl [State3]
            · iexact State3
            · isplitl [Alive2]
              · iexact Alive2
              · isplitl [Ou4]
                · iexact Ou4
                · isplitl [Blo k]
                  · iapply hblplus
                    isplitl [Blo]
                    · iexact Blo
                    · iexact k
                  · iexact Spec2
          · imod back $$ Qq with -
            ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
                ∗ Delayed (GF := GF) (dName GF) none
                ∗ Outlives (oName GF) outlives
                ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
                    (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                      Alive (GF := GF) (llftName GF) o.2)))
                $$ [Lc Delay4 Ostate2 Oguards]
            · iexists outlives'
              isplitl [Lc]
              · iexact Lc
              · isplitl [Delay4]
                · inext
                  iexact Delay4
                · isplitl [Ostate2]
                  · inext
                    iexact Ostate2
                  · iexact Oguards
            · imod Hclose $$ [$Hback] with -
              imodintro
              isplitl [HP']
              · inext
                icases PEquiv with ⟨#E1, -⟩
                iapply E1 $$ HP'
              · iexact OwnBor2
      · -- an atom of `κ'` is already dead: contradiction with the token `k`
        have hsub : setMapSwell κ' ⊆ sa' ∪ sd := fun y hy =>
          Hsa y (LawfulSet.mem_union.mpr
            (Or.inl (LawfulSet.mem_union.mpr (Or.inr hy))))
        obtain ⟨x, hx⟩ : ∃ x, x ∈ (setMapSwell κ' ∩ sd : LtAtomSet) :=
          LawfulSet.nonempty_iff.mp
            (subseteq_not_subseteq_inter_ne (setMapSwell κ') sa' sd hsub hk'sa)
        obtain ⟨hxk', hxsd⟩ := LawfulSet.mem_inter.mp hx
        icases (BI.persistent_entails_right (LtState_entails_Dead (GF := GF)
          (llftName GF) x sa' sd hxsd)) $$ [$State2] with ⟨#Deadx, State2b⟩
        ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
            LtState (GF := GF) (llftName GF) sa sd
              ∗ llftAliveDef' sa
              ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
              ∗ llftAliveDef' blocked
              ∗ specInv sa) $$ [State2b Alive2 Ou2 Blo Spec2]
        · iexists sa'
          iexists sd
          iexists blocked
          isplitl [State2b]
          · iexact State2b
          · isplitl [Alive2]
            · iexact Alive2
            · isplitl [Ou2]
              · iexact Ou2
              · isplitl [Blo]
                · iexact Blo
                · iexact Spec2
        · imod back $$ Qq with -
          ihave #ctxFull : llftCtx (GF := GF) $$ []
          · iunfold llftCtx
            iunfold llftCtxDef
            isplitl []
            · iexact Other
            · isplitl []
              · iexact Ctx
              · iexact Octx
          · ihave Hdead' : llftDeadDef' (GF := GF) (setMapSwell κ') $$ []
            · iunfold llftDeadDef'
              iexists x
              isplitl []
              · ipureintro; exact hxk'
              · iexact Deadx
            · have hdi : iprop(llftCtx (GF := GF)
                    ∗ (llftAliveDef' (GF := GF) κ &&{(↑NllftG : CoPset); n}&&>
                        llftAliveDef' (setMapSwell κ'))
                    ∗ llftDeadDef' (GF := GF) (setMapSwell κ')
                    ∗ £ n) ⊢
                  iprop(|={E \ (↑NllftO : CoPset)}=> llftDeadDef' (GF := GF) κ) :=
                (sep_of_wand₄ (llftl_incl_dead_implies_dead_unswell_later (GF := GF)
                  (↑NllftG : CoPset) κ (setMapSwell κ') n (fun _ h => h))).trans
                  (fupd_mask_mono (nllftG_sub_outer' hmask))
              imod hdi $$ [$ctxFull $Incl $Hdead' $Lcn] with #Hdeadk
              iexfalso
              iapply llftl_not_own_end_unswell (GF := GF) κ $$ k Hdeadk

/-- `lifetime_full.llftl_idx_acc_fwd`. -/
theorem llftl_idx_acc_fwd (E : CoPset) (κ : LtAtomSet) (idx : Idx) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    iprop(llftCtx (GF := GF) ∗ idxBorDef' κ idx P) ⊢
      iprop(idxBorTok idx ∗ llftAliveDef' κ ={E}=∗ ((▷ P)
        ∗ OwnBorState (GF := GF) (llftName GF) idx.1
            (Unborrow κ (setMapSwell idx.2) ({defaultDead} : LtAtomSet)))) := by
  unfold idxBorDef'
  iintro ⟨#ctx, #Incl, #Slice⟩ ⟨OwnBor, k⟩
  imod (lc_zero (PROP := IProp GF)) with Lc
  icases (llftl_idx_acc_fwd_later E κ idx.1 idx.2 P 0 hmask) $$ [$ctx $Incl $Slice] with W
  iapply W
  isplitl [OwnBor]
  · iexact OwnBor
  · isplitl [k]
    · iexact k
    · iexact Lc

/-- `lifetime_full.pers_idx_bor_def'`. -/
instance pers_idx_bor_def' (κ : LtAtomSet) (idx : Idx) (P : IProp GF) :
    Persistent (idxBorDef' (GF := GF) κ idx P) := by
  unfold idxBorDef'; infer_instance

/-! ## The backward direction of the indexed accessor -/

/-- `lifetime_full.llftl_idx_acc_back_vs`. -/
theorem llftl_idx_acc_back_vs (κ : LtAtomSet) (idx : Idx) (P Q : IProp GF) :
    iprop(llftCtx (GF := GF) ∗ idxBorDef' κ idx P) ⊢
      iprop(OwnBorState (GF := GF) (llftName GF) idx.1
            (Unborrow κ (setMapSwell idx.2) ({defaultDead} : LtAtomSet))
          ∗ (▷ Q)
          ∗ (▷ ((▷ Q) ∗ llftDeadDef' κ ∗ llftDeadDef' (setMapSwell idx.2)
                ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P))
        ={(↑Nllft : CoPset)}=∗ (∃ sn : Iris.SliceName,
          idxBorDef' κ ((sn, idx.2) : Idx) Q
            ∗ idxBorTok ((sn, idx.2) : Idx)
            ∗ llftAliveDef' κ)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef idxBorDef' idxBorTok
  iintro ⟨#⟨Other, Ctx, Octx⟩, #incl, #slice⟩ ⟨OwnBor, HQ, vs⟩
  icases slice with ⟨%P', #PEquiv, #slice1⟩
  imod (Iris.inv_acc (E := (↑Nllft : CoPset)) nllftO_sub_nllft) $$ Other
    with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) (↑Nmain : CoPset) nmain_sub_outer))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  ihave vs' : iprop(▷ ((▷ Q) ∗ llftDeadDef' (GF := GF) κ
      ∗ llftDeadDef' (setMapSwell idx.2)
      ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P')) $$ [vs]
  · inext
    iintro A
    imod vs $$ A with HP
    imodintro
    inext
    icases PEquiv with ⟨-, #E2⟩
    iapply E2 $$ HP
  · have hX : iprop(Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) idx.1
              (Unborrow κ (setMapSwell idx.2) ({defaultDead} : LtAtomSet))
          ∗ slice Nbox idx.1 P'
          ∗ (▷ ((▷ Q) ∗ llftDeadDef' (GF := GF) κ
              ∗ llftDeadDef' (setMapSwell idx.2)
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P'))
          ∗ (▷ Q)) ⊢
        iprop(|={((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
          (∃ sn2 : Iris.SliceName, Delayed (GF := GF) (dName GF) none
            ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd
                (blocked \ κ))
            ∗ OwnBorState (GF := GF) (llftName GF) sn2
                (Borrow (setMapSwell idx.2) ({defaultDead} : LtAtomSet))
            ∗ slice Nbox sn2 Q
            ∗ ⌜κ ⊆ blocked⌝)) :=
      (wand_entails (outer_unborrow_end (GF := GF) (llftName GF) (oName GF)
        (dName GF) sa sd blocked idx.1 κ (setMapSwell idx.2)
        ({defaultDead} : LtAtomSet) P' Q (swell_set_set_map idx.2)
        swell_set_default_dead)).trans (fupd_mask_mono box_usr_sub_inner)
    imod hX $$ [$Delay $Ou $OwnBor $slice1 $vs' $HQ]
      with ⟨%sn2, Delay2, Ou2, OwnBor2, #slice2, %Hbl⟩
    have hdisj : ((blocked \ κ : LtAtomSet)) ## κ :=
      fun x hx => (LawfulSet.mem_diff.mp hx.1).2 hx.2
    have heq : ((blocked \ κ) ∪ κ : LtAtomSet) = blocked :=
      LawfulSet.ext fun x => ⟨fun hx => (LawfulSet.mem_union.mp hx).elim
          (fun h => (LawfulSet.mem_diff.mp h).1) (fun h => Hbl x h),
        fun hx => (Decidable.em (x ∈ κ)).elim
          (fun h => LawfulSet.mem_union.mpr (Or.inr h))
          (fun h => LawfulSet.mem_union.mpr
            (Or.inl (LawfulSet.mem_diff.mpr ⟨hx, h⟩)))⟩
    have hblsplit : llftAliveDef' (GF := GF) blocked ⊢
        iprop(llftAliveDef' (GF := GF) (blocked \ κ) ∗ llftAliveDef' κ) := by
      unfold llftAliveDef'
      have h := (bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j) (X := blocked \ κ) (Y := κ)
        hdisj).mp
      rwa [heq] at h
    icases hblsplit $$ Blo with ⟨Blo2, Ret⟩
    ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) $$ [State Alive Ou2 Blo2 Spec]
    · iexists sa
      iexists sd
      iexists (blocked \ κ)
      isplitl [State]
      · iexact State
      · isplitl [Alive]
        · iexact Alive
        · isplitl [Ou2]
          · iexact Ou2
          · isplitl [Blo2]
            · iexact Blo2
            · iexact Spec
    · imod back $$ Qq with -
      ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay2 O]
      · iexists outlives
        isplitl [Lc]
        · iexact Lc
        · isplitl [Delay2]
          · inext
            iexact Delay2
          · iexact O
      · imod Hclose $$ [$Hback] with -
        imodintro
        iexists sn2
        isplitl []
        · isplitl []
          · iexact incl
          · iexists Q
            isplitl []
            · inext
              imodintro
              isplit
              · iintro H
                iexact H
              · iintro H
                iexact H
            · iexact slice2
        · isplitl [OwnBor2]
          · iexact OwnBor2
          · iexact Ret

/-- `lifetime_full.llftl_idx_acc_back_at_same_idx`. -/
theorem llftl_idx_acc_back_at_same_idx (κ : LtAtomSet) (idx : Idx) (P : IProp GF) :
    iprop(llftCtx (GF := GF)
        ∗ (∃ P' : IProp GF, ▷ □ (P' ↔ P) ∗ slice Nbox idx.1 P')) ⊢
      iprop(OwnBorState (GF := GF) (llftName GF) idx.1
            (Unborrow κ (setMapSwell idx.2) ({defaultDead} : LtAtomSet))
          ∗ (▷ P)
        ={(↑Nllft : CoPset)}=∗ (idxBorTok idx ∗ llftAliveDef' κ)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef idxBorTok
  iintro ⟨#⟨Other, Ctx, Octx⟩, #slice⟩ ⟨OwnBor, Q⟩
  icases slice with ⟨%P', #PEquiv, #slice1⟩
  imod (Iris.inv_acc (E := (↑Nllft : CoPset)) nllftO_sub_nllft) $$ Other
    with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) (↑Nmain : CoPset) nmain_sub_outer))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  ihave PL : iprop(▷ P') $$ [Q]
  · inext
    icases PEquiv with ⟨-, #E2⟩
    iapply E2 $$ Q
  · have hX : iprop(Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) idx.1
              (Unborrow κ (setMapSwell idx.2) ({defaultDead} : LtAtomSet))
          ∗ slice Nbox idx.1 P'
          ∗ (▷ P')) ⊢
        iprop(|={((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
          (Delayed (GF := GF) (dName GF) none
            ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd
                (blocked \ κ))
            ∗ OwnBorState (GF := GF) (llftName GF) idx.1
                (Borrow (setMapSwell idx.2) ({defaultDead} : LtAtomSet))
            ∗ ⌜κ ⊆ blocked⌝)) :=
      (wand_entails (outer_unborrow_end_at_same_idx (GF := GF) (llftName GF) (oName GF)
        (dName GF) sa sd blocked idx.1 κ (setMapSwell idx.2)
        ({defaultDead} : LtAtomSet) P' (swell_set_set_map idx.2)
        swell_set_default_dead)).trans (fupd_mask_mono nbox_sub_inner)
    imod hX $$ [$Delay $Ou $OwnBor $slice1 $PL] with ⟨Delay2, Ou2, OwnBor2, %Hbl⟩
    have hdisj : ((blocked \ κ : LtAtomSet)) ## κ :=
      fun x hx => (LawfulSet.mem_diff.mp hx.1).2 hx.2
    have heq : ((blocked \ κ) ∪ κ : LtAtomSet) = blocked :=
      LawfulSet.ext fun x => ⟨fun hx => (LawfulSet.mem_union.mp hx).elim
          (fun h => (LawfulSet.mem_diff.mp h).1) (fun h => Hbl x h),
        fun hx => (Decidable.em (x ∈ κ)).elim
          (fun h => LawfulSet.mem_union.mpr (Or.inr h))
          (fun h => LawfulSet.mem_union.mpr
            (Or.inl (LawfulSet.mem_diff.mpr ⟨hx, h⟩)))⟩
    have hblsplit : llftAliveDef' (GF := GF) blocked ⊢
        iprop(llftAliveDef' (GF := GF) (blocked \ κ) ∗ llftAliveDef' κ) := by
      unfold llftAliveDef'
      have h := (bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
        (Φ := fun j => Alive (GF := GF) (llftName GF) j) (X := blocked \ κ) (Y := κ)
        hdisj).mp
      rwa [heq] at h
    icases hblsplit $$ Blo with ⟨Blo2, Ret⟩
    ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) $$ [State Alive Ou2 Blo2 Spec]
    · iexists sa
      iexists sd
      iexists (blocked \ κ)
      isplitl [State]
      · iexact State
      · isplitl [Alive]
        · iexact Alive
        · isplitl [Ou2]
          · iexact Ou2
          · isplitl [Blo2]
            · iexact Blo2
            · iexact Spec
    · imod back $$ Qq with -
      ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay2 O]
      · iexists outlives
        isplitl [Lc]
        · iexact Lc
        · isplitl [Delay2]
          · inext
            iexact Delay2
          · iexact O
      · imod Hclose $$ [$Hback] with -
        imodintro
        isplitl [OwnBor2]
        · iexact OwnBor2
        · iexact Ret

/-! ## The full-borrow accessor -/

/-- `lifetime_full.llftl_bor_acc_maybe_swell'`. -/
theorem llftl_bor_acc_maybe_swell' (E : CoPset) (P : IProp GF) (κ' : LtAtomSet) (κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ (llftAliveDef' κ' &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ fullBor κ P
      -∗ llftAliveDef' κ'
      -∗ |={E}=> ((▷ P) ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ llftAliveDef' κ')))) := by
  iintro #ctx #incl1 fb alive
  iunfold fullBor at fb
  iunfold fullBorDef at fb
  icases fb with ⟨%sn, %κ'', #incl, slice, OwnBor⟩
  ihave #idxb : idxBorDef' (GF := GF) κ' ((sn, κ'') : Idx) P $$ [slice]
  · unfold idxBorDef'
    isplitl []
    · iunfold llftIncl at incl
      iapply guards_transitive (↑NllftG : CoPset) (llftAliveDef' (GF := GF) κ')
        (llftAlive κ) (llftAlive κ'') $$ incl1 incl
    · iexact slice
  · icases (llftl_idx_acc_fwd E κ' ((sn, κ'') : Idx) P hmask) $$ [$ctx $idxb] with W
    ihave Tok : idxBorTok (GF := GF) ((sn, κ'') : Idx) $$ [OwnBor]
    · iunfold idxBorTok
      iexact OwnBor
    imod W $$ [$Tok $alive] with ⟨HP, OwnBor2⟩
    imodintro
    isplitl [HP]
    · iexact HP
    · iintro %Q ⟨vs, HQ⟩
      ihave vs2 : iprop(▷ ((▷ Q) ∗ llftDeadDef' (GF := GF) κ'
            ∗ llftDeadDef' (setMapSwell κ'')
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) $$ [vs]
      · inext
        iintro ⟨HQ2, -⟩
        iapply vs $$ HQ2
      · icases (llftl_idx_acc_back_vs κ' ((sn, κ'') : Idx) P Q) $$ [$ctx $idxb] with W2
        imod W2 $$ [$OwnBor2 $HQ $vs2] with ⟨%sn2, #bor2, tok2, alive2⟩
        imodintro
        iunfold idxBorDef' at bor2
        iunfold idxBorTok at tok2
        icases bor2 with ⟨-, #slice'⟩
        isplitl [tok2]
        · iunfold fullBor
          iunfold fullBorDef
          iexists sn2
          iexists κ''
          isplitl []
          · iexact incl
          · isplitl []
            · iexact slice'
            · iexact tok2
        · iexact alive2

/-- `lifetime_full.llftl_bor_acc_maybe_swell'_dead`.

The same accessor, whose back-map also receives a dead token for an outer lifetime of the
borrow: `κ ⊑ κ''` and `[†κ'']`, where `κ''` is the borrow's internal lifetime.  This is
the dead token of the atom being killed when the back-map runs (in step 2 of
`llftl_end`).  With `↑NllftG` one gets `[†κ]` from it
(`llftl_incl_dead_implies_dead`); the back-map's own mask does not include `↑NllftG`. -/
theorem llftl_bor_acc_maybe_swell'_dead (E : CoPset) (P : IProp GF) (κ' : LtAtomSet)
    (κ : Lft) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ (llftAliveDef' κ' &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ fullBor κ P
      -∗ llftAliveDef' κ'
      -∗ |={E}=> ((▷ P) ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ∗ (∃ κ'' : Lft, llftIncl κ κ'' ∗ llftDead κ'')
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ llftAliveDef' κ')))) := by
  iintro #ctx #incl1 fb alive
  iunfold fullBor at fb
  iunfold fullBorDef at fb
  icases fb with ⟨%sn, %κ'', #incl, slice, OwnBor⟩
  ihave #idxb : idxBorDef' (GF := GF) κ' ((sn, κ'') : Idx) P $$ [slice]
  · unfold idxBorDef'
    isplitl []
    · iunfold llftIncl at incl
      iapply guards_transitive (↑NllftG : CoPset) (llftAliveDef' (GF := GF) κ')
        (llftAlive κ) (llftAlive κ'') $$ incl1 incl
    · iexact slice
  · icases (llftl_idx_acc_fwd E κ' ((sn, κ'') : Idx) P hmask) $$ [$ctx $idxb] with W
    ihave Tok : idxBorTok (GF := GF) ((sn, κ'') : Idx) $$ [OwnBor]
    · iunfold idxBorTok
      iexact OwnBor
    imod W $$ [$Tok $alive] with ⟨HP, OwnBor2⟩
    imodintro
    isplitl [HP]
    · iexact HP
    · iintro %Q ⟨vs, HQ⟩
      ihave vs2 : iprop(▷ ((▷ Q) ∗ llftDeadDef' (GF := GF) κ'
            ∗ llftDeadDef' (setMapSwell κ'')
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) $$ [vs]
      · rw [llftDeadDef'_setMapSwell κ'']
        inext
        iintro ⟨HQ2, -, D⟩
        iapply vs
        isplitl [HQ2]
        · iexact HQ2
        · iexists κ''
          isplitl []
          · iexact incl
          · iexact D
      · icases (llftl_idx_acc_back_vs κ' ((sn, κ'') : Idx) P Q) $$ [$ctx $idxb] with W2
        imod W2 $$ [$OwnBor2 $HQ $vs2] with ⟨%sn2, #bor2, tok2, alive2⟩
        imodintro
        iunfold idxBorDef' at bor2
        iunfold idxBorTok at tok2
        icases bor2 with ⟨-, #slice'⟩
        isplitl [tok2]
        · iunfold fullBor
          iunfold fullBorDef
          iexists sn2
          iexists κ''
          isplitl []
          · iexact incl
          · isplitl []
            · iexact slice'
            · iexact tok2
        · iexact alive2

/-- `lifetime_full.llftl_bor_acc'`. -/
theorem llftl_bor_acc' (E : CoPset) (P : IProp GF) (κ' κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ llftIncl κ' κ -∗ fullBor κ P -∗ llftAlive κ'
      -∗ |={E}=> ((▷ P) ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ llftAlive κ')))) := by
  have h := llftl_bor_acc_maybe_swell' (GF := GF) E P (setMapSwell κ') κ hmask
  rw [llftAliveDef'_setMapSwell κ'] at h
  unfold llftIncl
  exact h

/-- `lifetime_full.llftl_bor_acc` — LeLiLo-Bor-Acc. -/
theorem llftl_bor_acc (E : CoPset) (P : IProp GF) (κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P -∗ llftAlive κ
      -∗ |={E}=> ((▷ P) ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ∗ llftDead κ
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ llftAlive κ)))) := by
  iintro #ctx fb alive
  iunfold fullBor at fb
  iunfold fullBorDef at fb
  icases fb with ⟨%sn, %κ', #incl, slice, OwnBor⟩
  ihave #idxb : idxBorDef' (GF := GF) (setMapSwell κ) ((sn, κ') : Idx) P $$ [slice]
  · unfold idxBorDef'
    rw [llftAliveDef'_setMapSwell κ]
    isplitl []
    · iunfold llftIncl at incl
      iexact incl
    · iexact slice
  · icases (llftl_idx_acc_fwd E (setMapSwell κ) ((sn, κ') : Idx) P hmask) $$ [$ctx $idxb]
      with W
    ihave Tok : idxBorTok (GF := GF) ((sn, κ') : Idx) $$ [OwnBor]
    · iunfold idxBorTok
      iexact OwnBor
    ihave AliveS : llftAliveDef' (GF := GF) (setMapSwell κ) $$ [alive]
    · rw [llftAliveDef'_setMapSwell κ]
      iexact alive
    imod W $$ [$Tok $AliveS] with ⟨HP, OwnBor2⟩
    imodintro
    isplitl [HP]
    · iexact HP
    · iintro %Q ⟨vs, HQ⟩
      ihave vs2 : iprop(▷ ((▷ Q) ∗ llftDeadDef' (GF := GF) (setMapSwell κ)
            ∗ llftDeadDef' (setMapSwell κ')
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) $$ [vs]
      · rw [llftDeadDef'_setMapSwell κ]
        inext
        iintro ⟨HQ2, D, -⟩
        iapply vs
        isplitl [HQ2]
        · iexact HQ2
        · iexact D
      · icases (llftl_idx_acc_back_vs (setMapSwell κ) ((sn, κ') : Idx) P Q)
          $$ [$ctx $idxb] with W2
        imod W2 $$ [$OwnBor2 $HQ $vs2] with ⟨%sn2, #bor2, tok2, alive2⟩
        imodintro
        iunfold idxBorDef' at bor2
        iunfold idxBorTok at tok2
        icases bor2 with ⟨-, #slice'⟩
        isplitl [tok2]
        · iunfold fullBor
          iunfold fullBorDef
          iexists sn2
          iexists κ'
          isplitl []
          · iexact incl
          · isplitl []
            · iexact slice'
            · iexact tok2
        · rw [llftAliveDef'_setMapSwell κ]
          iexact alive2

/-- `lifetime_full.llftl_bor_acc_atomic` — LeLiLo-Bor-Acc-Atomic. -/
theorem llftl_bor_acc_atomic (P : IProp GF) (κ : Lft) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      -∗ |={(↑Nllft : CoPset),(∅ : CoPset)}=> (((▷ P) ∗ (∀ Q : IProp GF,
            (▷ ((▷ Q) ∗ llftDead κ
                  ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P))
              -∗ (▷ Q) ={(∅ : CoPset),(↑Nllft : CoPset)}=∗ fullBor κ Q))
        ∨ (llftDead κ ∗ (|={(∅ : CoPset),(↑Nllft : CoPset)}=> True)))) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  haveI hto : ∀ o : OutlivesSet, BI.Timeless (Outlives (GF := GF) (oName GF) o) :=
    fun _ => by unfold Outlives; infer_instance
  have hinner : ((↑Nbox : CoPset)) ⊆
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset) := nbox_sub_inner
  unfold llftCtx llftCtxDef fullBor fullBorDef
  iintro #⟨Other, Ctx, Octx⟩ fb
  icases fb with ⟨%sn, %κ', #Incl, #slice, OwnBor⟩
  icases slice with ⟨%P', #PEquiv, #slice1⟩
  imod (Iris.inv_acc (E := (↑Nllft : CoPset)) nllftO_sub_nllft) $$ Other
    with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) (↑Nmain : CoPset) nmain_sub_outer))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  imod (make_everything_alive (setMapSwell κ ∪ setMapSwell κ') sa sd blocked
      (((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) nbox_sub_inner)
      $$ State Alive Ou Delay Spec
    with ⟨%sa', %Hsa, State2, Alive2, Ou2, Delay2, Spec2⟩
  ihave #Hdd : iprop(▷ ⌜defaultDead ∈ sd⌝) $$ [Delay2 Ou2]
  · iapply outer_get_dead sa' sd blocked $$ Delay2 Ou2
  · imod Hdd with %hdd
    have hde : ¬(({defaultDead} : LtAtomSet) ## sd) := fun h =>
      h defaultDead ⟨LawfulSet.mem_singleton.mpr rfl, hdd⟩
    by_cases hksa : setMapSwell κ ⊆ sa'
    · by_cases hk'sa : setMapSwell κ' ⊆ sa'
      · -- both alive: run the atomic unborrow
        have hIncl2 : llftIncl (GF := GF) κ κ' =
            (llftAliveDef' (GF := GF) (setMapSwell κ) &&{(↑NllftG : CoPset); 0}&&>
              llftAliveDef' (setMapSwell κ')) := by
          unfold llftIncl
          rw [llftAliveDef'_setMapSwell κ, llftAliveDef'_setMapSwell κ']
        ihave #Incl2 : (llftAliveDef' (GF := GF) (setMapSwell κ)
            &&{(↑NllftG : CoPset); 0}&&> llftAliveDef' (setMapSwell κ')) $$ []
        · rw [← hIncl2]
          iexact Incl
        · imod (lc_zero (PROP := IProp GF)) with Lc0
          imod (augment_outlives sa' sd blocked outlives (setMapSwell κ)
              (setMapSwell κ')
              (((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) 0 hksa
              hk'sa nbox_sub_inner) $$ Incl2 Lc0 Delay2 O Ou2 State2
            with ⟨%outlives', %Ho', Delay3, O3, Ou3, State3⟩
          icases O3 with ⟨>Ostate, Oguards⟩
          have hAtomic : iprop(Delayed (GF := GF) (dName GF) none
                ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                    sa' sd blocked)
                ∗ Outlives (GF := GF) (oName GF) outlives'
                ∗ OwnBorState (GF := GF) (llftName GF) sn
                    (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
                ∗ slice Nbox sn P') ⊢
              iprop(|={(↑Nbox : CoPset),(∅ : CoPset)}=> ((▷ P')
                ∗ (∀ Q : IProp GF,
                    (▷ ((▷ Q) ∗ llftDeadDef' (GF := GF) (setMapSwell κ)
                        ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P'))
                      ∗ (▷ Q)
                    ={(∅ : CoPset),(↑Nbox : CoPset)}=∗ ∃ sn2 : Iris.SliceName,
                      Delayed (GF := GF) (dName GF) none
                        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                            sa' sd blocked)
                        ∗ Outlives (GF := GF) (oName GF) outlives'
                        ∗ OwnBorState (GF := GF) (llftName GF) sn2
                            (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
                        ∗ slice Nbox sn2 Q))) :=
            wand_entails (outer_unborrow_atomic (γ := llftName GF) (γo := oName GF)
              (γd := dName GF) sa' sd blocked outlives' sn (setMapSwell κ)
              (setMapSwell κ') ({defaultDead} : LtAtomSet) P' hk'sa hde Ho')
          imod (Iris.fupd_mask_subseteq hinner) with Upd
          imod hAtomic $$ [$Delay3 $Ou3 $Ostate $OwnBor $slice1] with ⟨HP, X⟩
          imodintro
          ileft
          isplitl [HP]
          · inext
            icases PEquiv with ⟨#PE1, -⟩
            iapply PE1 $$ HP
          · iintro %Q Y Y2
            ihave Y3 : iprop(▷ ((▷ Q) ∗ llftDeadDef' (GF := GF) (setMapSwell κ)
                ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P')) $$ [Y]
            · rw [llftDeadDef'_setMapSwell κ]
              inext
              iintro A
              imod Y $$ A with HP2
              imodintro
              inext
              icases PEquiv with ⟨-, #PE2⟩
              iapply PE2 $$ HP2
            · ihave X2 := X $$ %Q
              imod X2 $$ [$Y3 $Y2]
                with ⟨%sn2, Delay4, Ou4, Ostate2, OwnBor2, #slice2⟩
              imod Upd with -
              ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
                  LtState (GF := GF) (llftName GF) sa sd
                    ∗ llftAliveDef' sa
                    ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                    ∗ llftAliveDef' blocked
                    ∗ specInv sa) $$ [State3 Alive2 Ou4 Blo Spec2]
              · iexists sa'
                iexists sd
                iexists blocked
                isplitl [State3]
                · iexact State3
                · isplitl [Alive2]
                  · iexact Alive2
                  · isplitl [Ou4]
                    · iexact Ou4
                    · isplitl [Blo]
                      · iexact Blo
                      · iexact Spec2
              · imod back $$ Qq with -
                ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
                    ∗ Delayed (GF := GF) (dName GF) none
                    ∗ Outlives (oName GF) outlives
                    ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
                        (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                          Alive (GF := GF) (llftName GF) o.2)))
                    $$ [Lc Delay4 Ostate2 Oguards]
                · iexists outlives'
                  isplitl [Lc]
                  · iexact Lc
                  · isplitl [Delay4]
                    · inext
                      iexact Delay4
                    · isplitl [Ostate2]
                      · inext
                        iexact Ostate2
                      · iexact Oguards
                · imod Hclose $$ [$Hback] with -
                  imodintro
                  iexists sn2
                  iexists κ'
                  isplitl []
                  · iexact Incl
                  · isplitl []
                    · iexists Q
                      isplitl []
                      · inext
                        imodintro
                        isplit
                        · iintro H
                          iexact H
                        · iintro H
                          iexact H
                      · iexact slice2
                    · iexact OwnBor2
      · -- `κ` is alive but an atom of `κ'` is dead
        have hsub : setMapSwell κ' ⊆ sa' ∪ sd := fun y hy =>
          Hsa y (LawfulSet.mem_union.mpr (Or.inr hy))
        obtain ⟨x, hx⟩ : ∃ x, x ∈ (setMapSwell κ' ∩ sd : LtAtomSet) :=
          LawfulSet.nonempty_iff.mp
            (subseteq_not_subseteq_inter_ne (setMapSwell κ') sa' sd hsub hk'sa)
        obtain ⟨hxk', hxsd⟩ := LawfulSet.mem_inter.mp hx
        icases (BI.persistent_entails_right (LtState_entails_Dead (GF := GF)
          (llftName GF) x sa' sd hxsd)) $$ [$State2] with ⟨#Deadx, State2b⟩
        ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
            LtState (GF := GF) (llftName GF) sa sd
              ∗ llftAliveDef' sa
              ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
              ∗ llftAliveDef' blocked
              ∗ specInv sa) $$ [State2b Alive2 Ou2 Blo Spec2]
        · iexists sa'
          iexists sd
          iexists blocked
          isplitl [State2b]
          · iexact State2b
          · isplitl [Alive2]
            · iexact Alive2
            · isplitl [Ou2]
              · iexact Ou2
              · isplitl [Blo]
                · iexact Blo
                · iexact Spec2
        · imod back $$ Qq with -
          ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
              ∗ Delayed (GF := GF) (dName GF) none
              ∗ Outlives (oName GF) outlives
              ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
                  (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                    Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay2 O]
          · iexists outlives
            isplitl [Lc]
            · iexact Lc
            · isplitl [Delay2]
              · inext
                iexact Delay2
              · iexact O
          · imod Hclose $$ [$Hback] with -
            ihave #ctxFull : llftCtx (GF := GF) $$ []
            · iunfold llftCtx
              iunfold llftCtxDef
              isplitl []
              · iexact Other
              · isplitl []
                · iexact Ctx
                · iexact Octx
            · ihave #Dead' : llftDead (GF := GF) κ' $$ []
              · iunfold llftDead
                iunfold llftDeadDef
                rw [(dead_def_set_map (GF := GF) κ').to_eq]
                iexists x
                isplitl []
                · ipureintro; exact hxk'
                · iexact Deadx
              · imod (llftl_incl_dead_implies_dead (↑Nllft : CoPset) κ κ'
                  nllftG_sub_nllft) $$ ctxFull Incl Dead' with #Deadk
                imod (Iris.fupd_mask_subseteq
                  (LawfulSet.empty_subset (s := (↑Nllft : CoPset)))) with Upd2
                imodintro
                iright
                isplitl []
                · iexact Deadk
                · imod Upd2 with -
                  imodintro
                  itrivial
    · -- an atom of `κ` itself is dead
      have hsub : setMapSwell κ ⊆ sa' ∪ sd := fun y hy =>
        Hsa y (LawfulSet.mem_union.mpr (Or.inl hy))
      obtain ⟨x, hx⟩ : ∃ x, x ∈ (setMapSwell κ ∩ sd : LtAtomSet) :=
        LawfulSet.nonempty_iff.mp
          (subseteq_not_subseteq_inter_ne (setMapSwell κ) sa' sd hsub hksa)
      obtain ⟨hxk, hxsd⟩ := LawfulSet.mem_inter.mp hx
      icases (BI.persistent_entails_right (LtState_entails_Dead (GF := GF)
        (llftName GF) x sa' sd hxsd)) $$ [$State2] with ⟨#Deadx, State2b⟩
      ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
          LtState (GF := GF) (llftName GF) sa sd
            ∗ llftAliveDef' sa
            ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
            ∗ llftAliveDef' blocked
            ∗ specInv sa) $$ [State2b Alive2 Ou2 Blo Spec2]
      · iexists sa'
        iexists sd
        iexists blocked
        isplitl [State2b]
        · iexact State2b
        · isplitl [Alive2]
          · iexact Alive2
          · isplitl [Ou2]
            · iexact Ou2
            · isplitl [Blo]
              · iexact Blo
              · iexact Spec2
      · imod back $$ Qq with -
        ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
            ∗ Delayed (GF := GF) (dName GF) none
            ∗ Outlives (oName GF) outlives
            ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
                (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                  Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay2 O]
        · iexists outlives
          isplitl [Lc]
          · iexact Lc
          · isplitl [Delay2]
            · inext
              iexact Delay2
            · iexact O
        · imod Hclose $$ [$Hback] with -
          imod (Iris.fupd_mask_subseteq
            (LawfulSet.empty_subset (s := (↑Nllft : CoPset)))) with Upd2
          imodintro
          iright
          isplitl []
          · iunfold llftDead
            iunfold llftDeadDef
            rw [(dead_def_set_map (GF := GF) κ).to_eq]
            iexists x
            isplitl []
            · ipureintro; exact hxk
            · iexact Deadx
          · imod Upd2 with -
            imodintro
            itrivial

/-! ## The indexed accessor -/

/-- `lifetime_full.llftl_bor_idx_acc_maybe_swell_later`. -/
theorem llftl_bor_idx_acc_maybe_swell_later (E : CoPset) (P : IProp GF) (κ : LtAtomSet)
    (sn : Iris.SliceName) (κ' : Lft) (n : Nat) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ (llftAliveDef' κ &&{(↑NllftG : CoPset); n}&&> llftAlive κ')
      -∗ (∃ P' : IProp GF, ▷ □ (P' ↔ P) ∗ slice Nbox sn P')
      -∗ idxBorTok ((sn, κ') : Idx)
      -∗ llftAliveDef' κ
      -∗ £ n
      -∗ |={E}=> ((▷ P) ∗ ((▷ P) ={(↑Nllft : CoPset)}=∗
          (idxBorTok ((sn, κ') : Idx) ∗ llftAliveDef' κ)))) := by
  iintro #ctx #Incl #X OwnBor alive Lc
  icases (llftl_idx_acc_fwd_later E κ sn κ' P n hmask) $$ [$ctx $Incl $X] with W
  imod W $$ [$OwnBor $alive $Lc] with ⟨HP, OwnBor2⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · iintro HP2
    icases (llftl_idx_acc_back_at_same_idx κ ((sn, κ') : Idx) P) $$ [$ctx $X] with W2
    imod W2 $$ [$OwnBor2 $HP2] with ⟨tok, alive2⟩
    imodintro
    isplitl [tok]
    · iexact tok
    · iexact alive2

/-- `lifetime_full.llftl_bor_idx_acc_maybe_swell`. -/
theorem llftl_bor_idx_acc_maybe_swell (E : CoPset) (P : IProp GF) (κ : LtAtomSet)
    (idx : Idx) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBorDef' κ idx P -∗ idxBorTok idx
      -∗ llftAliveDef' κ
      -∗ |={E}=> ((▷ P) ∗ ((▷ P) ={(↑Nllft : CoPset)}=∗
          (idxBorTok idx ∗ llftAliveDef' κ)))) := by
  unfold idxBorDef'
  iintro #ctx ⟨#Incl, #X⟩ OwnBor alive
  imod (lc_zero (PROP := IProp GF)) with Lc
  iapply llftl_bor_idx_acc_maybe_swell_later E P κ idx.1 idx.2 0 hmask
    $$ ctx Incl X OwnBor alive Lc

/-- `lifetime_full.llftl_bor_idx_acc`. -/
theorem llftl_bor_idx_acc (E : CoPset) (P : IProp GF) (κ : Lft) (idx : Idx)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ idxBorTok idx -∗ llftAlive κ
      -∗ |={E}=> ((▷ P) ∗ ((▷ P) ={(↑Nllft : CoPset)}=∗
          (idxBorTok idx ∗ llftAlive κ)))) := by
  have h := llftl_bor_idx_acc_maybe_swell (GF := GF) E P (setMapSwell κ) idx hmask
  unfold idxBorDef' at h
  rw [llftAliveDef'_setMapSwell κ] at h
  unfold idxBor idxBorDef llftIncl
  exact h

/-! ## Creating a borrow -/

/-- `lifetime_full.llftl_borrow_fwd`. -/
theorem llftl_borrow_fwd (E : CoPset) (P : IProp GF) (κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ ▷ P -∗ |={E}=>
      (∃ sn1 : Iris.SliceName, ∃ sn2 : Iris.SliceName,
        slice Nbox sn1 P
          ∗ slice Nbox sn2 P
          ∗ OwnBorState (GF := GF) (llftName GF) sn1
              (Borrow (setMapSwell κ) ({defaultDead} : LtAtomSet))
          ∗ OwnBorState (GF := GF) (llftName GF) sn2
              (Borrow (∅ : LtAtomSet) (setMapSwell κ)))) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef
  iintro #⟨Other, Ctx, Octx⟩ HP
  imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  imod (make_everything_alive (setMapSwell κ) sa sd blocked
      ((E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) (nbox_sub_inner' hmask))
      $$ State Alive Ou Delay Spec
    with ⟨%sa', %Hsa', State2, Alive2, Ou2, Delay2, Spec2⟩
  have hX : iprop(Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
        ∗ LtState (GF := GF) (llftName GF) sa' sd
        ∗ (▷ P)) ⊢
      iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
        (Delayed (GF := GF) (dName GF) none
          ∗ ∃ sn sn2 : Iris.SliceName,
            (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
              ∗ LtState (GF := GF) (llftName GF) sa' sd
              ∗ OwnBorState (GF := GF) (llftName GF) sn
                  (Borrow (setMapSwell κ) ({defaultDead} : LtAtomSet))
              ∗ OwnBorState (GF := GF) (llftName GF) sn2
                  (Borrow (∅ : LtAtomSet) (setMapSwell κ))
              ∗ slice Nbox sn P
              ∗ slice Nbox sn2 P)) :=
    (wand_entails (outer_borrow_create (γ := llftName GF) (γo := oName GF)
      (γd := dName GF) sa' sd blocked (setMapSwell κ) P (swell_set_set_map κ)
      Hsa')).trans (fupd_mask_mono (nbox_sub_inner' hmask))
  imod hX $$ [$Delay2 $Ou2 $State2 $HP]
    with ⟨Delay3, %sn1, %sn2, Ou3, State3, OwnBor1, OwnBor2, #slice1, #slice2⟩
  ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
      LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked
        ∗ specInv sa) $$ [State3 Alive2 Ou3 Blo Spec2]
  · iexists sa'
    iexists sd
    iexists blocked
    isplitl [State3]
    · iexact State3
    · isplitl [Alive2]
      · iexact Alive2
      · isplitl [Ou3]
        · iexact Ou3
        · isplitl [Blo]
          · iexact Blo
          · iexact Spec2
  · imod back $$ Qq with -
    ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
        ∗ Delayed (GF := GF) (dName GF) none
        ∗ Outlives (oName GF) outlives
        ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
            (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
              Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay3 O]
    · iexists outlives
      isplitl [Lc]
      · iexact Lc
      · isplitl [Delay3]
        · inext
          iexact Delay3
        · iexact O
    · imod Hclose $$ [$Hback] with -
      imodintro
      iexists sn1
      iexists sn2
      isplitl []
      · iexact slice1
      · isplitl []
        · iexact slice2
        · isplitl [OwnBor1]
          · iexact OwnBor1
          · iexact OwnBor2

/-- `lifetime_full.llftl_borrow_rev`. -/
theorem llftl_borrow_rev (P : IProp GF) (κ : Lft) (sn : Iris.SliceName) :
    ⊢ iprop(llftCtx (GF := GF) -∗ slice Nbox sn P
      -∗ OwnBorState (GF := GF) (llftName GF) sn
          (Borrow (∅ : LtAtomSet) (setMapSwell κ))
      -∗ llftDead κ
      -∗ |={(↑Nllft : CoPset)}=> ▷ P) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  haveI hto : ∀ o : OutlivesSet, BI.Timeless (Outlives (GF := GF) (oName GF) o) :=
    fun _ => by unfold Outlives; infer_instance
  unfold llftCtx llftCtxDef llftDead llftDeadDef
  iintro #⟨Other, Ctx, Octx⟩ #Slice OwnBor #Dead
  icases Dead with ⟨%k, %Hkdead, #Deadkin⟩
  imod (Iris.inv_acc (E := (↑Nllft : CoPset)) nllftO_sub_nllft) $$ Other
    with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      ((↑Nllft : CoPset) \ (↑NllftO : CoPset)) (↑Nmain : CoPset) nmain_sub_outer))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  imod (make_everything_alive (setMapSwell κ) sa sd blocked
      (((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) nbox_sub_inner)
      $$ State Alive Ou Delay Spec
    with ⟨%sa', %Hsa', State2, Alive2, Ou2, Delay2, Spec2⟩
  ihave #Hksd : (iprop(⌜LtAtomSwell k ∈ sd⌝) : IProp GF) $$ [State2]
  · iapply lt_state_dead (GF := GF) (llftName GF) (LtAtomSwell k) sa' sd
    isplit
    · iexact State2
    · iexact Deadkin
  · icases Hksd with %hksd
    icases O with ⟨>Ostate, Oguards⟩
    have hde : ¬(setMapSwell κ ## sd) := fun h =>
      h (LtAtomSwell k)
        ⟨(Iris.Std.FiniteSet.mem_map (S' := LtAtomSet) _ _ _).mpr ⟨k, rfl, Hkdead⟩, hksd⟩
    have hunion : (blocked ∪ (∅ : LtAtomSet)) = blocked := LawfulSet.union_empty_right
    have hX : iprop(Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
          ∗ Outlives (GF := GF) (oName GF) outlives
          ∗ OwnBorState (GF := GF) (llftName GF) sn
              (Borrow (∅ : LtAtomSet) (setMapSwell κ))
          ∗ slice Nbox sn P) ⊢
        iprop(|={((↑Nllft : CoPset) \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
          (Delayed (GF := GF) (dName GF) none
            ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
            ∗ Outlives (GF := GF) (oName GF) outlives
            ∗ OwnBorState (GF := GF) (llftName GF) sn
                (Unborrow (∅ : LtAtomSet) (∅ : LtAtomSet) (setMapSwell κ))
            ∗ (▷ P))) := by
      have h := (wand_entails (outer_unborrow_start (γ := llftName GF) (γo := oName GF)
        (γd := dName GF) sa' sd blocked outlives sn (∅ : LtAtomSet) (∅ : LtAtomSet)
        (setMapSwell κ) P LawfulSet.empty_subset Hsa' hde
        LawfulSet.disjoint_empty_left LawfulSet.empty_subset
        (fun _ h => absurd h LawfulSet.mem_empty))).trans
        (fupd_mask_mono nbox_sub_inner)
      rwa [hunion] at h
    imod hX $$ [$Delay2 $Ou2 $Ostate $OwnBor $Slice]
      with ⟨Delay3, Ou3, Ostate2, OwnBor2, HP⟩
    ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) $$ [State2 Alive2 Ou3 Blo Spec2]
    · iexists sa'
      iexists sd
      iexists blocked
      isplitl [State2]
      · iexact State2
      · isplitl [Alive2]
        · iexact Alive2
        · isplitl [Ou3]
          · iexact Ou3
          · isplitl [Blo]
            · iexact Blo
            · iexact Spec2
    · imod back $$ Qq with -
      ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2)))
          $$ [Lc Delay3 Ostate2 Oguards]
      · iexists outlives
        isplitl [Lc]
        · iexact Lc
        · isplitl [Delay3]
          · inext
            iexact Delay3
          · isplitl [Ostate2]
            · inext
              iexact Ostate2
            · iexact Oguards
      · imod Hclose $$ [$Hback] with -
        imodintro
        iexact HP

/-- `lifetime_full.llftl_weaken`. -/
theorem llftl_weaken (E : CoPset) (sn : Iris.SliceName) (κ κ' : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ OwnBorState (GF := GF) (llftName GF) sn
          (Borrow (setMapSwell κ) ({defaultDead} : LtAtomSet))
      -∗ slice Nbox sn P
      ={E}=∗ (∃ sn' : Iris.SliceName,
        OwnBorState (GF := GF) (llftName GF) sn'
            (Borrow (setMapSwell κ ∪ setMapSwell κ') ({defaultDead} : LtAtomSet))
          ∗ slice Nbox sn' P)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef
  iintro #⟨Other, Ctx, Octx⟩ OwnBor #Slice
  imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  imod (make_everything_alive (setMapSwell κ') sa sd blocked
      ((E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) (nbox_sub_inner' hmask))
      $$ State Alive Ou Delay Spec
    with ⟨%sa', %Hsa', State2, Alive2, Ou2, Delay2, Spec2⟩
  have hX : iprop(Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
        ∗ OwnBorState (GF := GF) (llftName GF) sn
            (Borrow (setMapSwell κ) ({defaultDead} : LtAtomSet))
        ∗ slice Nbox sn P) ⊢
      iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
        (∃ sn1 sn2 : Iris.SliceName, Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) sn1
              (Borrow (setMapSwell κ ∪ setMapSwell κ') ({defaultDead} : LtAtomSet))
          ∗ OwnBorState (GF := GF) (llftName GF) sn2
              (Borrow (setMapSwell κ) (setMapSwell κ'))
          ∗ slice Nbox sn1 P
          ∗ slice Nbox sn2 P)) :=
    (wand_entails (outer_reborrow (γ := llftName GF) (γo := oName GF)
      (γd := dName GF) sa' sd blocked P sn (setMapSwell κ) (setMapSwell κ')
      (swell_set_set_map κ') Hsa')).trans (fupd_mask_mono (nbox_sub_inner' hmask))
  imod hX $$ [$Delay2 $Ou2 $OwnBor $Slice]
    with ⟨%sn1, %sn2, Delay3, Ou3, OwnBor1, OwnBor2, #slice1, #slice2⟩
  ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
      LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked
        ∗ specInv sa) $$ [State2 Alive2 Ou3 Blo Spec2]
  · iexists sa'
    iexists sd
    iexists blocked
    isplitl [State2]
    · iexact State2
    · isplitl [Alive2]
      · iexact Alive2
      · isplitl [Ou3]
        · iexact Ou3
        · isplitl [Blo]
          · iexact Blo
          · iexact Spec2
  · imod back $$ Qq with -
    ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
        ∗ Delayed (GF := GF) (dName GF) none
        ∗ Outlives (oName GF) outlives
        ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
            (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
              Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay3 O]
    · iexists outlives
      isplitl [Lc]
      · iexact Lc
      · isplitl [Delay3]
        · inext
          iexact Delay3
        · iexact O
    · imod Hclose $$ [$Hback] with -
      imodintro
      iexists sn1
      isplitl [OwnBor1]
      · iexact OwnBor1
      · iexact slice1

/-- `lifetime_full.llftl_borrow` — LeLiLo-Borrow. -/
theorem llftl_borrow (E : CoPset) (κ : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ ▷ P -∗ |={E}=>
      (fullBor κ P ∗ (llftDead κ ={(↑Nllft : CoPset)}=∗ ▷ P))) := by
  iintro #ctx HP
  imod (llftl_borrow_fwd E P κ hmask) $$ ctx HP
    with ⟨%sn1, %sn2, #slice1, #slice2, OwnBor1, OwnBor2⟩
  imodintro
  isplitl [OwnBor1]
  · iunfold fullBor
    iunfold fullBorDef
    iexists sn1
    iexists κ
    isplitl []
    · iunfold llftIncl
      iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
    · isplitl []
      · iexists P
        isplitl []
        · inext
          imodintro
          isplit
          · iintro H
            iexact H
          · iintro H
            iexact H
        · iexact slice1
      · iexact OwnBor1
  · iintro #kdead
    iapply llftl_borrow_rev P κ sn2 $$ ctx slice2 OwnBor2 kdead

/-- `lifetime_full.llftl_sep_split` — LeLiLo-Bor-Split. -/
theorem llftl_sep_split (E : CoPset) (P Q : IProp GF) (κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ iprop(P ∗ Q)
      ={E}=∗ (fullBor κ P ∗ fullBor κ Q)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef fullBor fullBorDef
  iintro #⟨Other, Ctx, Octx⟩ fbPQ
  icases fbPQ with ⟨%sn, %κ', #incl, #slice, OwnBor⟩
  icases slice with ⟨%PQ, #PQEquiv, #slice1⟩
  imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  have hIff : iprop(Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ OwnBorState (GF := GF) (llftName GF) sn
            (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
        ∗ slice Nbox sn PQ
        ∗ ▷ □ (PQ ↔ iprop(P ∗ Q))) ⊢
      iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
        (∃ sn1 : Iris.SliceName, Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) sn1
              (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
          ∗ slice Nbox sn1 iprop(P ∗ Q))) :=
    (outer_iff (γ := llftName GF) (γo := oName GF) (γd := dName GF) sa sd blocked sn
      (setMapSwell κ') ({defaultDead} : LtAtomSet) PQ iprop(P ∗ Q)).trans
      (fupd_mask_mono (nbox_sub_inner' hmask))
  imod hIff $$ [$Delay $Ou $OwnBor $slice1 $PQEquiv]
    with ⟨%sn0, Delay2, Ou2, OwnBor0, #slice0⟩
  have hSplit : iprop(Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ OwnBorState (GF := GF) (llftName GF) sn0
            (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
        ∗ slice Nbox sn0 iprop(P ∗ Q)) ⊢
      iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
        (∃ sn1 sn2 : Iris.SliceName, Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) sn1
              (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
          ∗ OwnBorState (GF := GF) (llftName GF) sn2
              (Borrow (setMapSwell κ') ({defaultDead} : LtAtomSet))
          ∗ slice Nbox sn1 P
          ∗ slice Nbox sn2 Q)) :=
    (outer_split (γ := llftName GF) (γo := oName GF) (γd := dName GF) sa sd blocked sn0
      (setMapSwell κ') ({defaultDead} : LtAtomSet) P Q).trans
      (fupd_mask_mono (nbox_sub_inner' hmask))
  imod hSplit $$ [$Delay2 $Ou2 $OwnBor0 $slice0]
    with ⟨%sn1, %sn2, Delay3, Ou3, OwnBor1, OwnBor2, #sliceP, #sliceQ⟩
  ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
      LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked
        ∗ specInv sa) $$ [State Alive Ou3 Blo Spec]
  · iexists sa
    iexists sd
    iexists blocked
    isplitl [State]
    · iexact State
    · isplitl [Alive]
      · iexact Alive
      · isplitl [Ou3]
        · iexact Ou3
        · isplitl [Blo]
          · iexact Blo
          · iexact Spec
  · imod back $$ Qq with -
    ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
        ∗ Delayed (GF := GF) (dName GF) none
        ∗ Outlives (oName GF) outlives
        ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
            (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
              Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay3 O]
    · iexists outlives
      isplitl [Lc]
      · iexact Lc
      · isplitl [Delay3]
        · inext
          iexact Delay3
        · iexact O
    · imod Hclose $$ [$Hback] with -
      imodintro
      isplitl [OwnBor1]
      · iexists sn1
        iexists κ'
        isplitl []
        · iexact incl
        · isplitl []
          · iexists P
            isplitl []
            · inext
              imodintro
              isplit
              · iintro H
                iexact H
              · iintro H
                iexact H
            · iexact sliceP
          · iexact OwnBor1
      · iexists sn2
        iexists κ'
        isplitl []
        · iexact incl
        · isplitl []
          · iexists Q
            isplitl []
            · inext
              imodintro
              isplit
              · iintro H
                iexact H
              · iintro H
                iexact H
            · iexact sliceQ
          · iexact OwnBor2

/-- `lifetime_full.llftl_sep_join` — LeLiLo-Bor-Join.

**Deviation from Rocq:** the extra `[OrdIncN (IResUR GF)]` instance.  The Rocq proof goes
through `llftl_incl_glb`, which in Lean carries that instance (iris-lean's `sep` is an
*ordered* decomposition, and `OrdIncN (IResUR GF)` is not synthesizable from the bundle
interface — see `PORTING.md`).  Discharge it at a concrete bundle with
`Internal.ordIncN_iResUR`; cf. `Guard/Laws.lean`'s `Point` section and `Protocol.lean`'s
`sp_exchange_with_extra_guard*`. -/
theorem llftl_sep_join [OrdIncN (IResUR GF)] (E : CoPset) (P Q : IProp GF) (κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P -∗ fullBor κ Q
      ={E}=∗ fullBor κ iprop(P ∗ Q)) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited Lft := ⟨∅⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef fullBor fullBorDef
  iintro #⟨Other, Ctx, Octx⟩ fbP fbQ
  icases fbP with ⟨%sn1, %κ1, #incl1, #sliceP, OwnBor1⟩
  icases fbQ with ⟨%sn2, %κ2, #incl2, #sliceQ, OwnBor2⟩
  icases sliceP with ⟨%P', #PEquiv, #sliceP1⟩
  icases sliceQ with ⟨%Q', #QEquiv, #sliceQ1⟩
  ihave #ctx : llftCtx (GF := GF) $$ []
  · iunfold llftCtx
    iunfold llftCtxDef
    isplitl []
    · iexact Other
    · isplitl []
      · iexact Ctx
      · iexact Octx
  · have hw2 : ⊢ iprop(llftCtx (GF := GF)
        -∗ OwnBorState (GF := GF) (llftName GF) sn2
            (Borrow (setMapSwell κ2) ({defaultDead} : LtAtomSet))
        -∗ slice Nbox sn2 Q'
        ={E}=∗ (∃ sn' : Iris.SliceName,
          OwnBorState (GF := GF) (llftName GF) sn'
              (Borrow (setMapSwell κ1 ∪ setMapSwell κ2) ({defaultDead} : LtAtomSet))
            ∗ slice Nbox sn' Q')) := by
      have h := llftl_weaken (GF := GF) E sn2 κ2 κ1 Q' hmask
      rwa [show (setMapSwell κ2 ∪ setMapSwell κ1 : LtAtomSet)
        = setMapSwell κ1 ∪ setMapSwell κ2 from LawfulSet.union_comm] at h
    imod (llftl_weaken E sn1 κ1 κ2 P' hmask) $$ ctx OwnBor1 sliceP1
      with ⟨%sn1', OwnBor1', #sliceP2⟩
    imod hw2 $$ ctx OwnBor2 sliceQ1 with ⟨%sn2', OwnBor2', #sliceQ2⟩
    imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
    icases OInv with ⟨%outlives, Lc, >Delay, O⟩
    imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
        iprop(∃ sa sd blocked : LtAtomSet,
          LtState (GF := GF) (llftName GF) sa sd
            ∗ llftAliveDef' sa
            ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
            ∗ llftAliveDef' blocked
            ∗ specInv sa)
        (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
      $$ [$Ctx] with ⟨J, back⟩
    icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
    imod (make_everything_alive ({defaultDead} : LtAtomSet) sa sd blocked
        ((E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) (nbox_sub_inner' hmask))
        $$ State Alive Ou Delay Spec
      with ⟨%sa', %Hsa, State2, Alive2, Ou2, Delay2, Spec2⟩
    have hJoin : iprop(Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) sn1'
              (Borrow (setMapSwell κ1 ∪ setMapSwell κ2) ({defaultDead} : LtAtomSet))
          ∗ OwnBorState (GF := GF) (llftName GF) sn2'
              (Borrow (setMapSwell κ1 ∪ setMapSwell κ2) ({defaultDead} : LtAtomSet))
          ∗ slice Nbox sn1' P'
          ∗ slice Nbox sn2' Q') ⊢
        iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
          (∃ sn : Iris.SliceName, Delayed (GF := GF) (dName GF) none
            ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
            ∗ OwnBorState (GF := GF) (llftName GF) sn
                (Borrow (setMapSwell κ1 ∪ setMapSwell κ2) ({defaultDead} : LtAtomSet))
            ∗ slice Nbox sn iprop(P' ∗ Q'))) :=
      (outer_join (γ := llftName GF) (γo := oName GF) (γd := dName GF) sa' sd blocked
        sn1' sn2' (setMapSwell κ1 ∪ setMapSwell κ2) ({defaultDead} : LtAtomSet) P' Q'
        swell_set_default_dead Hsa).trans (fupd_mask_mono (nbox_sub_inner' hmask))
    imod hJoin $$ [$Delay2 $Ou2 $OwnBor1' $OwnBor2' $sliceP2 $sliceQ2]
      with ⟨%sn, Delay3, Ou3, OwnBor, #slicePQ⟩
    ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) $$ [State2 Alive2 Ou3 Blo Spec2]
    · iexists sa'
      iexists sd
      iexists blocked
      isplitl [State2]
      · iexact State2
      · isplitl [Alive2]
        · iexact Alive2
        · isplitl [Ou3]
          · iexact Ou3
          · isplitl [Blo]
            · iexact Blo
            · iexact Spec2
    · imod back $$ Qq with -
      ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay3 O]
      · iexists outlives
        isplitl [Lc]
        · iexact Lc
        · isplitl [Delay3]
          · inext
            iexact Delay3
          · iexact O
      · imod Hclose $$ [$Hback] with -
        imodintro
        iexists sn
        iexists (κ1 ⊓ κ2)
        rw [set_map_inter κ1 κ2]
        isplitl []
        · iapply llftl_incl_glb κ κ1 κ2 $$ incl1 incl2
        · isplitl []
          · iexists iprop(P' ∗ Q')
            isplitl []
            · inext
              imodintro
              icases PEquiv with ⟨#PE1, #PE2⟩
              icases QEquiv with ⟨#QE1, #QE2⟩
              isplit
              · iintro ⟨hp, hq⟩
                isplitl [hp]
                · iapply PE1 $$ hp
                · iapply QE1 $$ hq
              · iintro ⟨hp, hq⟩
                isplitl [hp]
                · iapply PE2 $$ hp
                · iapply QE2 $$ hq
            · iexact slicePQ
          · iexact OwnBor

/-- `lifetime_full.llftl_idx_bor_unnest`.

**Deviation from Rocq:** the extra `[OrdIncN (IResUR GF)]` instance; see `llftl_sep_join`
for the reason. -/
theorem llftl_idx_bor_unnest [OrdIncN (IResUR GF)] (E : CoPset) (κ κ' : Lft) (idx : Idx)
    (P : IProp GF) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ fullBor κ' (idxBorTok idx)
      -∗ |={E}=> fullBor (κ ⊓ κ') P) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  haveI : Inhabited Lft := ⟨∅⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef idxBor idxBorDef fullBor fullBorDef
  iintro #⟨Other, Ctx, Octx⟩ ⟨#incl, #slice⟩ fb
  icases fb with ⟨%sn', %κ2', #incl2, #slice2, OwnBor2⟩
  icases slice with ⟨%P', #PEquiv, #slice1⟩
  icases slice2 with ⟨%Pibt, #PibtEquiv, #slice2a⟩
  imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  have hIff : iprop(Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ OwnBorState (GF := GF) (llftName GF) sn'
            (Borrow (setMapSwell κ2') ({defaultDead} : LtAtomSet))
        ∗ slice Nbox sn' Pibt
        ∗ ▷ □ (Pibt ↔ idxBorTok (GF := GF) idx)) ⊢
      iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
        (∃ sn0 : Iris.SliceName, Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) sn0
              (Borrow (setMapSwell κ2') ({defaultDead} : LtAtomSet))
          ∗ slice Nbox sn0 (OwnBorState (GF := GF) (llftName GF) idx.1
              (Borrow (setMapSwell idx.2) ({defaultDead} : LtAtomSet))))) :=
    (outer_iff (γ := llftName GF) (γo := oName GF) (γd := dName GF) sa sd blocked sn'
      (setMapSwell κ2') ({defaultDead} : LtAtomSet) Pibt
      (idxBorTok (GF := GF) idx)).trans (fupd_mask_mono (nbox_sub_inner' hmask))
  imod hIff $$ [$Delay $Ou $OwnBor2 $slice2a $PibtEquiv]
    with ⟨%sn0, Delay2, Ou2, OwnBor0, #slice0⟩
  have hUnnest : iprop(Delayed (GF := GF) (dName GF) none
        ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ slice Nbox idx.1 P'
        ∗ OwnBorState (GF := GF) (llftName GF) sn0
            (Borrow (setMapSwell κ2') ({defaultDead} : LtAtomSet))
        ∗ slice Nbox sn0 (OwnBorState (GF := GF) (llftName GF) idx.1
            (Borrow (setMapSwell idx.2) ({defaultDead} : LtAtomSet)))) ⊢
      iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
        (∃ sn2 : Iris.SliceName, Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ OwnBorState (GF := GF) (llftName GF) sn2
              (Borrow (setMapSwell idx.2 ∪ setMapSwell κ2')
                ({defaultDead} : LtAtomSet))
          ∗ slice Nbox sn2 P')) :=
    (wand_entails (outer_unnest (γ := llftName GF) (γo := oName GF) (γd := dName GF)
      sa sd blocked idx.1 sn0 (setMapSwell idx.2) (setMapSwell κ2') P')).trans
      (fupd_mask_mono (nbox_sub_inner' hmask))
  imod hUnnest $$ [$Delay2 $Ou2 $slice1 $OwnBor0 $slice0]
    with ⟨%sn2, Delay3, Ou3, OwnBor, #slice3⟩
  ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
      LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked
        ∗ specInv sa) $$ [State Alive Ou3 Blo Spec]
  · iexists sa
    iexists sd
    iexists blocked
    isplitl [State]
    · iexact State
    · isplitl [Alive]
      · iexact Alive
      · isplitl [Ou3]
        · iexact Ou3
        · isplitl [Blo]
          · iexact Blo
          · iexact Spec
  · imod back $$ Qq with -
    ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
        ∗ Delayed (GF := GF) (dName GF) none
        ∗ Outlives (oName GF) outlives
        ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
            (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
              Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay3 O]
    · iexists outlives
      isplitl [Lc]
      · iexact Lc
      · isplitl [Delay3]
        · inext
          iexact Delay3
        · iexact O
    · imod Hclose $$ [$Hback] with -
      imodintro
      iexists sn2
      iexists (idx.2 ⊓ κ2')
      rw [set_map_inter idx.2 κ2']
      isplitl []
      · iapply llftl_incl_glb (κ ⊓ κ') idx.2 κ2'
        · iapply llftl_incl_weaken_lhs_l κ idx.2 κ'
          iexact incl
        · iapply llftl_incl_weaken_lhs_r κ' κ2' κ
          iexact incl2
      · isplitl []
        · iexists P'
          isplitl []
          · iexact PEquiv
          · iexact slice3
        · iexact OwnBor

/-- `lifetime_full.llftl_bor_fake` — LeLiLo-Bor-Fake. -/
theorem llftl_bor_fake (E : CoPset) (κ : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ llftDead κ ={E}=∗ fullBor κ P) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  unfold llftCtx llftCtxDef llftDead llftDeadDef fullBor fullBorDef
  iintro #⟨Other, Ctx, Octx⟩ #Dead
  icases Dead with ⟨%k, %HkK, #deadk⟩
  imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  ihave #Hksd : (iprop(⌜LtAtomSwell k ∈ sd⌝) : IProp GF) $$ [State]
  · iapply lt_state_dead (GF := GF) (llftName GF) (LtAtomSwell k) sa sd
    isplit
    · iexact State
    · iexact deadk
  · icases Hksd with %hksd
    have hal : ¬(setMapSwell κ ## sd) := fun h =>
      h (LtAtomSwell k)
        ⟨(Iris.Std.FiniteSet.mem_map (S' := LtAtomSet) _ _ _).mpr ⟨k, rfl, HkK⟩, hksd⟩
    have hX : iprop(Delayed (GF := GF) (dName GF) none
          ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)) ⊢
        iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
          (∃ sn : Iris.SliceName, Delayed (GF := GF) (dName GF) none
            ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa sd blocked)
            ∗ OwnBorState (GF := GF) (llftName GF) sn
                (Borrow (setMapSwell κ) ({defaultDead} : LtAtomSet))
            ∗ slice Nbox sn P)) :=
      (wand_entails (outer_fake (γ := llftName GF) (γo := oName GF) (γd := dName GF)
        sa sd blocked (setMapSwell κ) ({defaultDead} : LtAtomSet) P hal)).trans
        (fupd_mask_mono (nbox_sub_inner' hmask))
    imod hX $$ [$Delay $Ou] with ⟨%sn, Delay2, Ou2, OwnBor, #slice1⟩
    ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) $$ [State Alive Ou2 Blo Spec]
    · iexists sa
      iexists sd
      iexists blocked
      isplitl [State]
      · iexact State
      · isplitl [Alive]
        · iexact Alive
        · isplitl [Ou2]
          · iexact Ou2
          · isplitl [Blo]
            · iexact Blo
            · iexact Spec
    · imod back $$ Qq with -
      ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay2 O]
      · iexists outlives
        isplitl [Lc]
        · iexact Lc
        · isplitl [Delay2]
          · inext
            iexact Delay2
          · iexact O
      · imod Hclose $$ [$Hback] with -
        imodintro
        iexists sn
        iexists κ
        isplitl []
        · iunfold llftIncl
          iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
        · isplitl []
          · iexists P
            isplitl []
            · inext
              imodintro
              isplit
              · iintro H
                iexact H
              · iintro H
                iexact H
            · iexact slice1
          · iexact OwnBor

/-! ## Indexed borrows and guards -/

omit L [InvGS GF] in
/-- `lifetime_full.exists_combine`. -/
theorem exists_combine {X Y : Type _} (R : X → Y → IProp GF) :
    iprop(∃ x : X, ∃ y : Y, R x y) ⊣⊢ iprop(∃ xy : X × Y, R xy.1 xy.2) := by
  constructor
  · iintro ⟨%x, %y, R⟩
    iexists ((x, y) : X × Y)
    iexact R
  · iintro ⟨%xy, R⟩
    iexists xy.1
    iexists xy.2
    iexact R

omit L [InvGS GF] in
/-- Rocq's two iterated `setoid_rewrite exists_combine`s, in one step: the three-fold
existential collapsed into one over `(X × Y) × Z` (Rocq's `*` is left-associative). -/
private theorem exists_combine3 {X Y Z : Type _} (R : X → Y → Z → IProp GF) :
    iprop(∃ x : X, ∃ y : Y, ∃ z : Z, R x y z) ⊣⊢
      iprop(∃ w : (X × Y) × Z, R w.1.1 w.1.2 w.2) := by
  constructor
  · iintro ⟨%x, %y, %z, HR⟩
    iexists (((x, y), z) : (X × Y) × Z)
    iexact HR
  · iintro ⟨%w, HR⟩
    iexists w.1.1
    iexists w.1.2
    iexists w.2
    iexact HR

omit L in
/-- `lifetime_full.guards_strengthen_exists3`. -/
theorem guards_strengthen_exists3 {X Y Z : Type _} (P Q : IProp GF)
    (S R : X → Y → Z → IProp GF) (F : CoPset) (n : Nat)
    (pr_impl_s : ∀ x y z, iprop(Q ∧ R x y z) ⊢ S x y z)
    [∀ x y z, Persistent (S x y z)] :
    ⊢ iprop((P &&{F; n}&&> Q)
      -∗ (P &&{F; n}&&> iprop(∃ x : X, ∃ y : Y, ∃ z : Z, R x y z))
      -∗ (P &&{F; n}&&> iprop(∃ x : X, ∃ y : Y, ∃ z : Z, R x y z ∗ S x y z))) := by
  haveI : ∀ w : (X × Y) × Z, Persistent ((fun w : (X × Y) × Z => S w.1.1 w.1.2 w.2) w) :=
    fun w => inferInstance
  rw [(exists_combine3 (GF := GF) R).to_eq,
    (exists_combine3 (GF := GF) (fun x y z => iprop(R x y z ∗ S x y z))).to_eq]
  exact guards_strengthen_exists P Q (fun w : (X × Y) × Z => S w.1.1 w.1.2 w.2)
    (fun w : (X × Y) × Z => R w.1.1 w.1.2 w.2) F n
    (fun w => pr_impl_s w.1.1 w.1.2 w.2)

omit L [InvGS GF] in
/-- `lifetime_full.exists_commute_helper`. -/
theorem exists_commute_helper {X Y Z : Type _} (P : X → Y → Z → IProp GF) (Q : IProp GF) :
    iprop(∃ x : X, ∃ y : Y, ∃ z : Z, P x y z ∗ Q) ⊣⊢
      iprop(iprop(∃ x : X, ∃ y : Y, ∃ z : Z, P x y z) ∗ Q) := by
  constructor
  · iintro ⟨%x, %y, %z, HP, HQ⟩
    isplitl [HP]
    · iexists x
      iexists y
      iexists z
      iexact HP
    · iexact HQ
  · iintro ⟨⟨%x, %y, %z, HP⟩, HQ⟩
    iexists x
    iexists y
    iexists z
    isplitl [HP]
    · iexact HP
    · iexact HQ

omit L [InvGS GF] in
/-- `lifetime_full.exists_commute_helper2`. -/
theorem exists_commute_helper2 {X Y Z W : Type _} [Inhabited W]
    (P R : X → Y → Z → IProp GF) (Q : W → IProp GF) :
    iprop(∃ x : X, ∃ y : Y, ∃ z : Z,
        (P x y z ∗ ▷ (iprop(∃ w : W, Q w) : IProp GF)) ∗ R x y z) ⊣⊢
      iprop(∃ w : W, iprop(∃ x : X, ∃ y : Y, ∃ z : Z, P x y z ∗ R x y z) ∗ ▷ Q w) := by
  constructor
  · iintro ⟨%x, %y, %z, ⟨HP, HW⟩, HR⟩
    icases (later_exists (PROP := IProp GF) (Φ := Q)).mpr $$ HW with ⟨%w, HQ⟩
    iexists w
    isplitl [HP HR]
    · iexists x
      iexists y
      iexists z
      isplitl [HP]
      · iexact HP
      · iexact HR
    · iexact HQ
  · iintro ⟨%w, ⟨%x, %y, %z, HP, HR⟩, HQ⟩
    iexists x
    iexists y
    iexists z
    isplitl [HP HQ]
    · isplitl [HP]
      · iexact HP
      · iapply (later_exists (PROP := IProp GF) (Φ := Q)).mp
        iexists w
        iexact HQ
    · iexact HR

omit L [InvGS GF] in
/-- Rocq's `rewrite bi.sep_exist_r; rewrite bi.and_exist_l` prelude, as a single step:
an existential buried in the left conjunct of the `∗` on the right of an `∧` is pulled all
the way out.  `Ψ` is solved by unification against the goal, so applying this repeatedly
replaces the whole `setoid_rewrite` blob. -/
private theorem and_sep_exists_elim {X : Type _} (P C R : IProp GF) (Ψ : X → IProp GF)
    (h : ∀ a, iprop(P ∧ (Ψ a ∗ C)) ⊢ R) :
    iprop(P ∧ (iprop(∃ a : X, Ψ a) ∗ C)) ⊢ R :=
  (and_mono_right sep_exists_right.mp).trans (and_exists_left.mp.trans (exists_elim h))

/-- `lifetime_full.guard_helper2`. -/
theorem guard_helper2 (sn : Iris.SliceName) (κ' : Lft) (b : Bool)
    (sa sd blocked : LtAtomSet) (hsub : setMapSwell κ' ⊆ sa) :
    iprop(idxBorTok (GF := GF) ((sn, κ') : Idx)
      ∧ (innerInv (llftName GF) (oName GF) sa sd blocked
          ∗ Lib.box_own_auth sn (Iris.ExclAuth.auth (⟨b⟩ : BoolO)))) ⊢ iprop(⌜b = true⌝) := by
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  unfold innerInv idxBorTok
  refine and_sep_exists_elim _ _ _ _ fun mbs => ?_
  refine and_sep_exists_elim _ _ _ _ fun mprops => ?_
  refine and_sep_exists_elim _ _ _ _ fun Ptotal => ?_
  refine and_sep_exists_elim _ _ _ _ fun olv => ?_
  iintro A
  -- the `map_wf` conjunct of `inner_inv`
  ihave #Hwf : (iprop(⌜mapWf sa sd blocked olv mbs⌝) : IProp GF) $$ [A]
  · iapply (and_elim_r.trans (sep_elim_left.trans
      (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans
        (sep_elim_right.trans (sep_elim_left.trans
          (BI.pure_mono fun h : (Iris.Std.PartialMap.dom (M := GmapOf) mbs
                = Iris.Std.PartialMap.dom (M := GmapOf) mprops)
              ∧ mapWf sa sd blocked olv mbs ∧ outlivesConsistent sd olv =>
            h.2.1))))))))
    iexact A
  · icases Hwf with %hwf
    have hdisj : setMapSwell κ' ## sd := fun x hx => hwf.1 x ⟨hsub x hx.1, hx.2⟩
    -- the borrow state at `sn` agrees with the registry up to the dead set
    ihave #Hagree : (iprop(∃ de' : LtAtomSet,
        ⌜bsGet mbs sn = some (Borrow (setMapSwell κ') de')
          ∧ (({defaultDead} : LtAtomSet) = de'
            ∨ (¬(de' ## sd) ∧ ¬(({defaultDead} : LtAtomSet) ## sd)))⌝) : IProp GF) $$ [A]
    · iapply agree_bor_state_borrow_lts_and (GF := GF) (llftName GF) sn mbs sd
        (setMapSwell κ') ({defaultDead} : LtAtomSet) hdisj
      isplit
      · iapply and_elim_l
        iexact A
      · iapply (and_elim_r.trans (sep_elim_left.trans
          ((sep_mono_right sep_elim_left).trans sep_comm.mp)))
        iexact A
    · icases Hagree with ⟨%de', %Hde'⟩
      have hdedisj : ¬(de' ## sd) := by
        rcases Hde'.2 with heq | ⟨h1, _⟩
        · rw [← heq]
          exact fun h => h defaultDead ⟨LawfulSet.mem_singleton.mpr rfl, hwf.2.2.1⟩
        · exact h1
      have htrue : Iris.Std.get? (M := GmapOf) (boxmap sa sd mbs) sn = some true := by
        unfold boxmap
        rw [Iris.Std.LawfulPartialMap.get?_map (M := GmapOf),
          show Iris.Std.get? (M := GmapOf) mbs sn
            = some (Borrow (setMapSwell κ') de') from Hde'.1]
        exact congrArg some (decide_eq_true ⟨hsub, hdedisj⟩)
      have hbox : box (M := GmapOf) Nbox (boxmap sa sd mbs) Ptotal ⊢
          Lib.box_own_auth (GF := GF) sn (Iris.ExclAuth.frag (⟨true⟩ : BoolO)) := by
        unfold box
        refine exists_elim fun Φ => ?_
        refine sep_elim_right.trans ?_
        refine (Iris.BI.BigSepM.bigSepM_delete (M := GmapOf) htrue).mp.trans ?_
        exact sep_elim_left.trans sep_elim_left
      iapply Lib.box_own_auth_agree (γ := sn) (b1 := b) (b2 := true)
      iapply (and_elim_r.trans (sep_comm.mp.trans (sep_mono_right
        (sep_elim_right.trans (sep_elim_right.trans (sep_elim_left.trans hbox))))))
      iexact A

/-- `lifetime_full.guard_helper1`. -/
theorem guard_helper1 (sn : Iris.SliceName) (κ' : Lft) (b : Bool)
    (sa sd blocked : LtAtomSet) :
    iprop(idxBorTok (GF := GF) ((sn, κ') : Idx)
      ∧ (outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked
          ∗ LtState (GF := GF) (llftName GF) sa sd
          ∗ ⌜setMapSwell κ' ⊆ sa⌝
          ∗ Lib.box_own_auth sn (Iris.ExclAuth.auth (⟨b⟩ : BoolO)))) ⊢ iprop(⌜b = true⌝) := by
  haveI : Inhabited (Option (LtAtom × LtAtomSet)) := ⟨none⟩
  refine BI.pure_elim (setMapSwell κ' ⊆ sa)
    (and_elim_r.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))
    fun hsub => ?_
  unfold outerInv
  refine and_sep_exists_elim _ _ _ _ fun opt_k => ?_
  rcases opt_k with _ | ⟨k, alive'⟩
  · dsimp only
    refine Entails.trans ?_ (guard_helper2 sn κ' b sa sd blocked hsub)
    exact BI.and_intro and_elim_l (and_elim_r.trans
      (sep_mono sep_elim_right (sep_elim_right.trans sep_elim_right)))
  · dsimp only
    have hsub' : setMapSwell κ' ⊆ sa ∪ ({k} : LtAtomSet) :=
      fun x hx => LawfulSet.mem_union.mpr (Or.inl (hsub x hx))
    refine Entails.trans ?_
      (guard_helper2 sn κ' b (sa ∪ ({k} : LtAtomSet)) (sd \ ({k} : LtAtomSet))
        blocked hsub')
    exact BI.and_intro and_elim_l (and_elim_r.trans
      (sep_mono (sep_elim_right.trans sep_elim_left)
        (sep_elim_right.trans sep_elim_right)))

omit [InvGS GF] in
/-- Rocq's inner `iAssert (∀ k, ⌜k ∈ … → LtAtomSwell k ∈ sa⌝)` step of
`llftl_idx_bor_guard'`: a lifetime token and the alive/dead registry of the `Nmain`
invariant force the lifetime's atoms to be alive. -/
private theorem alive_and_state_sub (κ₀ : Lft) (sa sd : LtAtomSet) (X : IProp GF)
    (hX : X ⊢ LtState (GF := GF) (llftName GF) sa sd) :
    iprop(llftAlive (GF := GF) κ₀ ∧ X) ⊢ (iprop(⌜setMapSwell κ₀ ⊆ sa⌝) : IProp GF) := by
  have hconv : (∀ k : Nat, k ∈ κ₀ → LtAtomSwell k ∈ sa) → setMapSwell κ₀ ⊆ sa := by
    intro h x hx
    obtain ⟨k, hk, hkin⟩ := (Iris.Std.FiniteSet.mem_map (S' := LtAtomSet) _ _ _).mp hx
    exact hk ▸ h k hkin
  have hgoal : (iprop(∀ k : Nat, ⌜k ∈ κ₀ → LtAtomSwell k ∈ sa⌝) : IProp GF) ⊢
      (iprop(⌜∀ k : Nat, k ∈ κ₀ → LtAtomSwell k ∈ sa⌝) : IProp GF) := pure_forall.mpr
  refine Entails.trans ?_ (hgoal.trans (BI.pure_mono hconv))
  refine forall_intro fun k => ?_
  by_cases hk : k ∈ κ₀
  · refine (BI.and_intro (and_elim_r.trans hX) (and_elim_l.trans ?_)).trans
      ((lt_state_alive (GF := GF) (llftName GF) (LtAtomSwell k) sa sd).trans
        (BI.pure_mono fun h _ => h))
    unfold llftAlive llftAliveDef
    exact (bigSepS_delete (PROP := IProp GF) (S := Lft)
      (Φ := fun j => Alive (GF := GF) (llftName GF) (LtAtomSwell j)) hk).mp.trans
      sep_elim_left
  · exact BI.pure_intro fun h => absurd h hk

/-- `lifetime_full.llftl_idx_bor_guard'`. -/
theorem llftl_idx_bor_guard' (κ : Lft) (i : Idx) (P G : IProp GF) (n : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ i P
      -∗ (G &&{(↑NllftG : CoPset); n}&&> llftAlive κ)
      -∗ (G &&{(↑NllftG : CoPset); n}&&> idxBorTok i)
      -∗ (G &&{(↑NllftG : CoPset); n}&&> iprop(llftAlive (GF := GF) κ ∗ ▷ P))) := by
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  have hdisjmb : (↑Nmain : CoPset) ## (↑Nbox : CoPset) :=
    ndot_ne_disjoint NllftG (by decide)
  have hmainbox : ((↑Nmain : CoPset) ∪ (↑Nbox : CoPset)) ⊆ (↑NllftG : CoPset) := by
    intro x hx
    rcases LawfulSet.mem_union.mp hx with h | h
    · exact nclose_subseteq NllftG "main" x h
    · exact nclose_subseteq NllftG "box" x h
  have halive : ∀ sa : LtAtomSet, setMapSwell κ ⊆ sa →
      (llftAliveDef' (GF := GF) sa ⊣⊢
        iprop(llftAlive (GF := GF) κ ∗ llftAliveDef' (sa \ setMapSwell κ))) := by
    intro sa hsub
    have hdisj : (setMapSwell κ : LtAtomSet) ## (sa \ setMapSwell κ) :=
      fun x hx => (LawfulSet.mem_diff.mp hx.2).2 hx.1
    have heq : ((setMapSwell κ) ∪ (sa \ setMapSwell κ) : LtAtomSet) = sa :=
      LawfulSet.ext fun x => ⟨fun hx => (LawfulSet.mem_union.mp hx).elim
          (fun h => hsub x h) (fun h => (LawfulSet.mem_diff.mp h).1),
        fun hx => (Decidable.em (x ∈ setMapSwell κ)).elim
          (fun h => LawfulSet.mem_union.mpr (Or.inl h))
          (fun h => LawfulSet.mem_union.mpr
            (Or.inr (LawfulSet.mem_diff.mpr ⟨hx, h⟩)))⟩
    have h := bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
      (Φ := fun j => Alive (GF := GF) (llftName GF) j) (X := setMapSwell κ)
      (Y := sa \ setMapSwell κ) hdisj
    rw [heq] at h
    unfold llftAliveDef'
    rw [← llftAliveDef'_setMapSwell (GF := GF) κ]
    exact h
  unfold llftCtx llftCtxDef idxBor idxBorDef llftIncl
  iintro #⟨-, Ctx, -⟩ ⟨#Incl, #Slice⟩ #Galive #Gtok
  icases Slice with ⟨%P', #PEquiv, #Slice1⟩
  iunfold slice at Slice1
  icases Slice1 with ⟨#BoxOwnProp, #SliceGuard⟩
  ihave #G0 := guards_true_sep_mask_disjoint (↑Nmain : CoPset) (↑Nbox : CoPset) 0
    iprop(∃ sa sd blocked : LtAtomSet,
      LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked
        ∗ specInv sa)
    iprop(▷ Lib.slice_inv (GF := GF) i.1 P') hdisjmb $$ Ctx SliceGuard
  leaf_hyp G0 mask to (↑NllftG : CoPset) as G1
  · exact hmainbox
  leaf_hyp G1 lhs to G as G2
  · iapply guards_true _ _ 0
  rw [← (exists_commute_helper (GF := GF)
    (P := fun sa sd blocked : LtAtomSet => iprop(LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked
        ∗ specInv sa))
    (Q := iprop(▷ Lib.slice_inv (GF := GF) i.1 P'))).to_eq]
  leaf_hyp G2 laters to n as G2n
  · exact Nat.zero_le n
  -- Rocq takes the greatest lower bound `κ ⊓ κ'` here (via `llftl_incl_glb`, which in
  -- Lean would force an extra `[OrdIncN (IResUR GF)]` onto this statement).  Instead the
  -- two containments `set_map LtAtomSwell κ ⊆ sa` and `set_map LtAtomSwell i.2 ⊆ sa` are
  -- strengthened in one by one, from `@[κ]` and from `@[i.2]` (= `@[κ]` chained with the
  -- inclusion); the `leaf_hyp` below merges them back into Rocq's single conjunct.
  ihave #G3a := guards_strengthen_exists3 (X := LtAtomSet) (Y := LtAtomSet)
    (Z := LtAtomSet) G (llftAlive (GF := GF) κ)
    (fun sa _sd _blocked => iprop(⌜setMapSwell κ ⊆ sa⌝))
    (fun sa sd blocked => iprop((LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
        ∗ (▷ Lib.slice_inv (GF := GF) i.1 P')))
    (↑NllftG : CoPset) n
    (fun sa sd _blocked =>
      alive_and_state_sub κ sa sd _ (sep_elim_left.trans sep_elim_left))
    $$ Galive G2n
  ihave #Gk2 : (G &&{(↑NllftG : CoPset); n}&&> llftAlive (GF := GF) i.2) $$ []
  · iapply guards_transitive_left (↑NllftG : CoPset) G (llftAlive (GF := GF) κ)
      (llftAlive (GF := GF) i.2) n
    · iexact Galive
    · iexact Incl
  · ihave #G3b := guards_strengthen_exists3 (X := LtAtomSet) (Y := LtAtomSet)
      (Z := LtAtomSet) G (llftAlive (GF := GF) i.2)
      (fun sa _sd _blocked => iprop(⌜setMapSwell i.2 ⊆ sa⌝))
      (fun sa sd blocked => iprop(((LtState (GF := GF) (llftName GF) sa sd
              ∗ llftAliveDef' sa
              ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
              ∗ llftAliveDef' blocked
              ∗ specInv sa)
            ∗ (▷ Lib.slice_inv (GF := GF) i.1 P'))
          ∗ ⌜setMapSwell κ ⊆ sa⌝))
      (↑NllftG : CoPset) n
      (fun sa sd _blocked =>
        alive_and_state_sub i.2 sa sd _
          (sep_elim_left.trans (sep_elim_left.trans sep_elim_left)))
      $$ Gk2 G3a
    leaf_hyp G3b rhs to iprop(∃ sa sd blocked : LtAtomSet,
        ((LtState (GF := GF) (llftName GF) sa sd
              ∗ llftAliveDef' sa
              ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
              ∗ llftAliveDef' blocked
              ∗ specInv sa)
            ∗ (▷ Lib.slice_inv (GF := GF) i.1 P'))
          ∗ ⌜setMapSwell κ ∪ setMapSwell i.2 ⊆ sa⌝) as G3
    · leaf_by_sep
      simp only [BIBase.laterN, Nat.repeat]
      iintro ⟨%sa, %sd, %blocked, ⟨⟨Mm, Sl⟩, %h1⟩, %h2⟩
      isplitl [Mm Sl]
      · iexists sa
        iexists sd
        iexists blocked
        isplitl [Mm Sl]
        · isplitl [Mm]
          · iexact Mm
          · iexact Sl
        · ipureintro
          intro x hx
          rcases LawfulSet.mem_union.mp hx with h | h
          · exact h1 x h
          · exact h2 x h
      · iintro ⟨%sa2, %sd2, %blocked2, ⟨Mm2, Sl2⟩, %h3⟩
        iexists sa2
        iexists sd2
        iexists blocked2
        isplitl [Mm2 Sl2]
        · isplitl [Mm2 Sl2]
          · isplitl [Mm2]
            · iexact Mm2
            · iexact Sl2
          · ipureintro
            exact fun x hx => h3 x (LawfulSet.mem_union.mpr (Or.inl hx))
        · ipureintro
          exact fun x hx => h3 x (LawfulSet.mem_union.mpr (Or.inr hx))
    · rw [show (Lib.slice_inv (GF := GF) i.1 P')
          = iprop(∃ b : Bool, Lib.box_own_auth (GF := GF) i.1
                (Iris.ExclAuth.auth (⟨b⟩ : BoolO))
              ∗ (if b then P' else (iprop(True) : IProp GF))) from rfl]
      rw [(exists_commute_helper2 (GF := GF) (W := Bool)
        (fun sa sd blocked : LtAtomSet => iprop(LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa))
        (fun sa _sd _blocked : LtAtomSet =>
          iprop(⌜setMapSwell κ ∪ setMapSwell i.2 ⊆ sa⌝))
        (fun b : Bool => iprop(Lib.box_own_auth (GF := GF) i.1
            (Iris.ExclAuth.auth (⟨b⟩ : BoolO))
          ∗ (if b then P' else (iprop(True) : IProp GF))))).to_eq]
      have hpr : ∀ b : Bool, iprop(idxBorTok (GF := GF) i
          ∧ ((iprop(∃ sa sd blocked : LtAtomSet,
                (LtState (GF := GF) (llftName GF) sa sd
                    ∗ llftAliveDef' sa
                    ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                    ∗ llftAliveDef' blocked
                    ∗ specInv sa)
                  ∗ ⌜setMapSwell κ ∪ setMapSwell i.2 ⊆ sa⌝) : IProp GF)
              ∗ ▷ (Lib.box_own_auth (GF := GF) i.1 (Iris.ExclAuth.auth (⟨b⟩ : BoolO))
                  ∗ (if b then P' else (iprop(True) : IProp GF))))) ⊢
            (iprop(▷ ⌜b = true⌝) : IProp GF) := by
        intro b
        refine and_sep_exists_elim _ _ _ _ fun sa => ?_
        refine and_sep_exists_elim _ _ _ _ fun sd => ?_
        refine and_sep_exists_elim _ _ _ _ fun blocked => ?_
        refine BI.pure_elim (setMapSwell i.2 ⊆ sa) ?_ fun hsub => ?_
        · exact and_elim_r.trans (sep_elim_left.trans (sep_elim_right.trans
            (BI.pure_mono fun h x hx => h x (LawfulSet.mem_union.mpr (Or.inr hx)))))
        · refine Entails.trans ?_
            (BI.later_mono (guard_helper1 i.1 i.2 b sa sd blocked))
          refine (BI.and_intro (and_elim_l.trans BI.later_intro)
            (and_elim_r.trans ?_)).trans BI.later_and.mpr
          iintro ⟨⟨⟨State, -, Ou, -, -⟩, -⟩, BA⟩
          icases BA with ⟨BA1, -⟩
          inext
          isplitl [Ou]
          · iexact Ou
          · isplitl [State]
            · iexact State
            · isplitl []
              · ipureintro
                exact hsub
              · iexact BA1
      haveI hpersb : ∀ b : Bool, Persistent ((fun b : Bool => iprop(▷ ⌜b = true⌝)) b) :=
        fun b => (inferInstance : Persistent ((iprop(▷ ⌜b = true⌝) : IProp GF)))
      ihave #G4 := guards_strengthen_exists G (idxBorTok (GF := GF) i)
        (fun b : Bool => iprop(▷ ⌜b = true⌝))
        (fun b : Bool => iprop((iprop(∃ sa sd blocked : LtAtomSet,
              (LtState (GF := GF) (llftName GF) sa sd
                  ∗ llftAliveDef' sa
                  ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                  ∗ llftAliveDef' blocked
                  ∗ specInv sa)
                ∗ ⌜setMapSwell κ ∪ setMapSwell i.2 ⊆ sa⌝) : IProp GF)
            ∗ ▷ (Lib.box_own_auth (GF := GF) i.1 (Iris.ExclAuth.auth (⟨b⟩ : BoolO))
                ∗ (if b then P' else (iprop(True) : IProp GF)))))
        (↑NllftG : CoPset) n hpr $$ Gtok G3
      iapply guards_transitive_left (↑NllftG : CoPset) G
        iprop(∃ b : Bool, ((iprop(∃ sa sd blocked : LtAtomSet,
              (LtState (GF := GF) (llftName GF) sa sd
                  ∗ llftAliveDef' sa
                  ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
                  ∗ llftAliveDef' blocked
                  ∗ specInv sa)
                ∗ ⌜setMapSwell κ ∪ setMapSwell i.2 ⊆ sa⌝) : IProp GF)
            ∗ ▷ (Lib.box_own_auth (GF := GF) i.1 (Iris.ExclAuth.auth (⟨b⟩ : BoolO))
                ∗ (if b then P' else (iprop(True) : IProp GF))))
          ∗ (iprop(▷ ⌜b = true⌝) : IProp GF))
        iprop(llftAlive (GF := GF) κ ∗ ▷ P) n
      · iexact G4
      · leaf_by_sep_except0
        simp only [BIBase.laterN, Nat.repeat]
        iintro ⟨%x, ⟨B, Qb⟩, Xtrue⟩
        imod Xtrue with %hxtrue
        subst hxtrue
        simp only [reduceIte]
        icases Qb with ⟨BoxAuth, ITE⟩
        icases B with ⟨%sa, %sd, %blocked, ⟨State, Alive, Ou, Blo, Spec⟩, %Sub⟩
        have hsubk : setMapSwell κ ⊆ sa :=
          fun y hy => Sub y (LawfulSet.mem_union.mpr (Or.inl hy))
        icases (halive sa hsubk).mp $$ Alive with ⟨Alive1, Alive2⟩
        imodintro
        isplitl [Alive1 ITE]
        · isplitl [Alive1]
          · iexact Alive1
          · inext
            icases PEquiv with ⟨#E1, -⟩
            iapply E1 $$ ITE
        · iintro ⟨Alive1b, HP⟩
          iexists true
          simp only [reduceIte]
          isplitl [State Alive1b Alive2 Ou Blo Spec BoxAuth HP]
          · isplitl [State Alive1b Alive2 Ou Blo Spec]
            · iexists sa
              iexists sd
              iexists blocked
              isplitl [State Alive1b Alive2 Ou Blo Spec]
              · isplitl [State]
                · iexact State
                · isplitl [Alive1b Alive2]
                  · iapply (halive sa hsubk).mpr
                    isplitl [Alive1b]
                    · iexact Alive1b
                    · iexact Alive2
                  · isplitl [Ou]
                    · iexact Ou
                    · isplitl [Blo]
                      · iexact Blo
                      · iexact Spec
              · ipureintro
                exact Sub
            · inext
              isplitl [BoxAuth]
              · iexact BoxAuth
              · icases PEquiv with ⟨-, #E2⟩
                iapply E2 $$ HP
          · inext
            ipureintro
            trivial

/-- `lifetime_full.llftl_idx_bor_guard`. -/
theorem llftl_idx_bor_guard (κ : Lft) (i : Idx) (P : IProp GF) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ i P
      -∗ (iprop(llftAlive (GF := GF) κ ∗ idxBor κ i P ∗ idxBorTok i)
        &&{(↑NllftG : CoPset)}&&> iprop(llftAlive (GF := GF) κ ∗ ▷ P))) := by
  iintro #ctx #idx
  iapply llftl_idx_bor_guard' κ i P
      iprop(llftAlive (GF := GF) κ ∗ idxBor κ i P ∗ idxBorTok i) 0 $$ ctx idx
  · iapply guards_weaken_sep_l (↑NllftG : CoPset) (llftAlive (GF := GF) κ)
      iprop(idxBor (GF := GF) κ i P ∗ idxBorTok i) 0
  · iapply guards_weaken_rhs_sep_r (↑NllftG : CoPset)
      iprop(llftAlive (GF := GF) κ ∗ idxBor κ i P ∗ idxBorTok i)
      (idxBor (GF := GF) κ i P) (idxBorTok i) 0
    iapply guards_weaken_sep_r (↑NllftG : CoPset) (llftAlive (GF := GF) κ)
      iprop(idxBor (GF := GF) κ i P ∗ idxBorTok i) 0

/-- `lifetime_full.llftl_idx_bor_iff`. -/
theorem llftl_idx_bor_iff (κ : Lft) (i : Idx) (P P' : IProp GF) :
    ⊢ iprop((▷ □ (P ↔ P')) -∗ idxBor (GF := GF) κ i P -∗ idxBor κ i P') := by
  refine wand_of_sep₂ ?_
  unfold idxBor idxBorDef
  iintro ⟨#Eq, #Incl, S⟩
  icases S with ⟨%P'', #Eq', slice⟩
  isplitl []
  · iexact Incl
  · iexists P''
    isplitl []
    · inext
      imodintro
      icases Eq with ⟨#E1, #E2⟩
      icases Eq' with ⟨#E1', #E2'⟩
      isplit
      · iintro H
        iapply E1
        iapply E1'
        iexact H
      · iintro H
        iapply E2'
        iapply E2
        iexact H
    · iexact slice

/-! ## Derived rules about full borrows

All derived from the above, without using the model. -/

/-- `lifetime_full.llftl_bor_shorten` — LeLiLo-Bor-Shorten. -/
theorem llftl_bor_shorten (κ κ' : Lft) (P : IProp GF) :
    ⊢ iprop(llftIncl (GF := GF) κ' κ -∗ fullBor κ P -∗ fullBor κ' P) := by
  refine wand_of_sep₂ ?_
  rw [(llftl_bor_idx (GF := GF) κ P).to_eq, (llftl_bor_idx (GF := GF) κ' P).to_eq]
  iintro ⟨#incl, %idx, bor, tok⟩
  iexists idx
  isplitl [bor]
  · iapply llftl_idx_shorten κ κ' idx P $$ incl bor
  · iexact tok

/-- `lifetime_full.llftl_reborrow` — LeLiLo-Reborrow.

**Deviation from Rocq:** the extra `[OrdIncN (IResUR GF)]` instance; see `llftl_sep_join`
for the reason. -/
theorem llftl_reborrow [OrdIncN (IResUR GF)] (E : CoPset) (κ κ' : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ llftIncl κ' κ -∗ fullBor κ P
      -∗ |={E}=> (fullBor κ' P ∗ (llftDead κ' ={(↑Nllft : CoPset)}=∗ fullBor κ P))) := by
  iintro #ctx #incl fb
  rw [(llftl_bor_idx (GF := GF) κ P).to_eq]
  icases fb with ⟨%idx, #idxb, tok⟩
  imod (llftl_borrow E κ' (idxBorTok (GF := GF) idx) hmask) $$ ctx [$tok]
    with ⟨tokbor, back⟩
  imod (llftl_idx_bor_unnest E κ κ' idx P hmask) $$ ctx idxb tokbor with fullbor
  imodintro
  isplitl [fullbor]
  · ihave #incl2 : llftIncl (GF := GF) κ' (κ ⊓ κ') $$ []
    · iapply llftl_incl_glb κ' κ κ' $$ incl
      iunfold llftIncl
      iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ') 0
    · iapply llftl_bor_shorten (κ ⊓ κ') κ' P $$ incl2 fullbor
  · iintro #dead
    imod back $$ dead with >tok2
    imodintro
    iexists idx
    isplitl []
    · iexact idxb
    · iexact tok2

/-- `lifetime_full.llftl_bor_freeze`. -/
theorem llftl_bor_freeze {T : Type _} [Inhabited T] (E : CoPset) (κ : Lft)
    (P : T → IProp GF) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ iprop(∃ x : T, P x)
      ={E}=∗ (∃ x : T, fullBor κ (P x))) := by
  iintro #ctx fb
  imod (Iris.fupd_mask_subseteq hmask) with Upd
  imod (llftl_bor_acc_atomic iprop(∃ x : T, P x) κ) $$ ctx fb
    with (⟨HP, back⟩ | ⟨#dead, back⟩)
  · icases (later_exists (PROP := IProp GF) (Φ := P)).mpr $$ HP with ⟨%x, HPx⟩
    ihave back2 := back $$ %(P x)
    ihave vsP : iprop(▷ ((▷ P x) ∗ llftDead (GF := GF) κ
        ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ (∃ x : T, P x))) $$ []
    · inext
      iintro ⟨p, -⟩
      imodintro
      iapply (later_exists (PROP := IProp GF) (Φ := P)).mp
      iexists x
      iexact p
    · imod back2 $$ vsP HPx with fb2
      imod Upd with -
      imodintro
      iexists x
      iexact fb2
  · imod back with -
    imod (llftl_bor_fake (↑Nllft : CoPset) κ (P default) (fun _ h => h)) $$ ctx dead
      with fb2
    imod Upd with -
    imodintro
    iexists (default : T)
    iexact fb2

/-- `lifetime_full.llftl_bor_pers_from_wand`. -/
theorem llftl_bor_pers_from_wand (E : CoPset) (κ : Lft) (P Q : IProp GF) [Persistent Q]
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P -∗ iprop(P -∗ Q)
      ={E}=∗ (fullBor κ P ∗ (iprop(▷ Q) ∨ llftDead κ))) := by
  iintro #ctx fb Hw
  imod (Iris.fupd_mask_subseteq hmask) with Upd
  imod (llftl_bor_acc_atomic P κ) $$ ctx fb with (⟨HP, back⟩ | ⟨#dead, back⟩)
  · ihave #HQ : iprop(▷ Q) $$ [HP Hw]
    · inext
      iapply Hw $$ HP
    · ihave back2 := back $$ %P
      ihave vsP : iprop(▷ ((▷ P) ∗ llftDead (GF := GF) κ
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) $$ []
      · inext
        iintro ⟨p, -⟩
        imodintro
        iexact p
      · imod back2 $$ vsP HP with fb2
        imod Upd with -
        imodintro
        isplitl [fb2]
        · iexact fb2
        · ileft
          iexact HQ
  · imod back with -
    imod (llftl_bor_fake (↑Nllft : CoPset) κ P (fun _ h => h)) $$ ctx dead with fb2
    imod Upd with -
    imodintro
    isplitl [fb2]
    · iexact fb2
    · iright
      iexact dead

/-- `lifetime_full.llftl_bor_pers_from_wand2`. -/
theorem llftl_bor_pers_from_wand2 (E : CoPset) (κ : Lft) (P Q R : IProp GF) [Persistent Q]
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P -∗ iprop(R -∗ P -∗ Q) -∗ R
      ={E}=∗ (fullBor κ P ∗ (iprop(▷ Q) ∨ llftDead κ) ∗ R)) := by
  iintro #ctx fb Hw HR
  imod (Iris.fupd_mask_subseteq hmask) with Upd
  imod (llftl_bor_acc_atomic P κ) $$ ctx fb with (⟨HP, back⟩ | ⟨#dead, back⟩)
  · ihave #HQ : iprop(▷ Q) $$ [HP Hw HR]
    · inext
      iapply Hw $$ HR HP
    · ihave back2 := back $$ %P
      ihave vsP : iprop(▷ ((▷ P) ∗ llftDead (GF := GF) κ
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) $$ []
      · inext
        iintro ⟨p, -⟩
        imodintro
        iexact p
      · imod back2 $$ vsP HP with fb2
        imod Upd with -
        imodintro
        isplitl [fb2]
        · iexact fb2
        · isplitl []
          · ileft
            iexact HQ
          · iexact HR
  · imod back with -
    imod (llftl_bor_fake (↑Nllft : CoPset) κ P (fun _ h => h)) $$ ctx dead with fb2
    imod Upd with -
    imodintro
    isplitl [fb2]
    · iexact fb2
    · isplitl []
      · iright
        iexact dead
      · iexact HR

/-- `lifetime_full.llftl_bor_pers`. -/
theorem llftl_bor_pers (E : CoPset) (κ : Lft) (P : IProp GF) [Persistent P]
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      ={E}=∗ (fullBor κ P ∗ (iprop(▷ P) ∨ llftDead κ))) := by
  iintro #ctx fb
  iapply llftl_bor_pers_from_wand E κ P P hmask $$ ctx fb
  iintro H
  iexact H

/-- `lifetime_full.llftl_bor_unnest` — LeLiLo-Bor-Unnest. -/
theorem llftl_bor_unnest [OrdIncN (IResUR GF)] (E : CoPset) (κ κ' : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ' (fullBor κ P)
      -∗ |={E}▷=> fullBor (κ ⊓ κ') P) := by
  haveI : Inhabited Idx := ⟨(0, ∅)⟩
  rw [(llftl_bor_idx (GF := GF) κ P).to_eq]
  iintro #ctx fb
  imod (llftl_bor_freeze (T := Idx) E κ'
      (fun idx => iprop(idxBor (GF := GF) κ idx P ∗ idxBorTok idx)) hmask) $$ ctx fb
    with ⟨%idx, fb'⟩
  imod (llftl_sep_split E (idxBor (GF := GF) κ idx P) (idxBorTok idx) κ' hmask)
    $$ ctx fb' with ⟨fb1, fb2⟩
  imod (llftl_bor_pers E κ' (idxBor (GF := GF) κ idx P) hmask) $$ ctx fb1
    with ⟨-, (#idxbor | dead)⟩
  · imodintro
    inext
    imod (llftl_idx_bor_unnest E κ κ' idx P hmask) $$ ctx idxbor fb2 with fb3
    imodintro
    iexact fb3
  · ihave dead2 : llftDead (GF := GF) (κ ⊓ κ') $$ [dead]
    · rw [(llftl_end_inter κ κ').to_eq]
      iright
      iexact dead
    · imod (llftl_bor_fake E (κ ⊓ κ') P hmask) $$ ctx dead2 with fb3
      imodintro
      inext
      imodintro
      iexact fb3

/-- `lifetime_full.llftl_bor_iff` — LeLiLo-Bor-Iff. -/
theorem llftl_bor_iff (κ : Lft) (P P' : IProp GF) :
    ⊢ iprop((▷ □ (P ↔ P')) -∗ fullBor (GF := GF) κ P -∗ fullBor κ P') := by
  refine wand_of_sep₂ ?_
  rw [(llftl_bor_idx (GF := GF) κ P).to_eq, (llftl_bor_idx (GF := GF) κ P').to_eq]
  iintro ⟨#HP, %i, Hbor, Htok⟩
  iexists i
  isplitl [Hbor]
  · iapply llftl_idx_bor_iff κ i P P' $$ HP Hbor
  · iexact Htok

/-- `lifetime_full.llftl_bor_simple_atomic`. -/
theorem llftl_bor_simple_atomic (P : IProp GF) (κ : Lft) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      -∗ |={(↑Nllft : CoPset),(∅ : CoPset)}=>
        (((▷ P) ∗ ((▷ P) ={(∅ : CoPset),(↑Nllft : CoPset)}=∗ fullBor κ P))
          ∨ (llftDead κ ∗ (|={(∅ : CoPset),(↑Nllft : CoPset)}=> True)))) := by
  iintro ctx bor
  imod (llftl_bor_acc_atomic P κ) $$ ctx bor with (⟨HP, back⟩ | ⟨dead, back⟩)
  · ihave back2 := back $$ %P
    imodintro
    ileft
    isplitl [HP]
    · iexact HP
    · iintro HP2
      iapply back2
      · inext
        iintro ⟨HP3, -⟩
        imodintro
        iexact HP3
      · iexact HP2
  · imodintro
    iright
    isplitl [dead]
    · iexact dead
    · iexact back

/-! ## Guarded accessors

To use the guarded accessor laws without incurring a later, it is slightly difficult
because ending a lifetime usually incurs a later.  To implement guarded accessor laws
without a later, we use special lifetime tokens that cannot be used for full borrows. -/

/-- `lifetime_full.llftl_guarded_tok_to_tmp_later`. -/
theorem llftl_guarded_tok_to_tmp_later (E : CoPset) (G : IProp GF) (κ : Lft) (n : Nat)
    [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ (G &&{(↑NllftG : CoPset); n}&&> llftAlive κ)
      -∗ G ={E}=∗ (∃ κ' : LtAtomSet,
        (llftAliveDef' (GF := GF) κ' &&{(↑NllftG : CoPset); n}&&> llftAlive κ)
          ∗ llftAliveDef' κ'
          ∗ □ (llftAliveDef' (GF := GF) κ' ={(↑Nllft : CoPset)}=∗ llftDeadDef' κ')
          ∗ (llftDeadDef' (GF := GF) κ' ={(↑Nllft : CoPset)}=∗ G))) := by
  iintro #ctx #Gk G
  imod (llftl_begin_maybe_swell' E false hmask) $$ ctx with ⟨%k1, A1⟩
  rw [show (if (false : Bool) = true then LtAtomSwell k1 else LtAtomNotSwell k1)
    = LtAtomNotSwell k1 from rfl]
  ihave GL : iprop(▷ G) $$ [G]
  · inext
    iexact G
  ihave X : iprop(|={(↑Nllft : CoPset)}=>
      ((llftAliveDef' (GF := GF) ({LtAtomNotSwell k1} : LtAtomSet)
            &&{(↑NllftG : CoPset)}&&> iprop(▷ G))
        ∗ (llftDeadDef' (GF := GF) ({LtAtomNotSwell k1} : LtAtomSet)
            ={(↑Nllft : CoPset)}=∗ ▷ G))) $$ [GL]
  · iapply llftl_borrow_shared_maybe_swell (↑Nllft : CoPset)
      ({LtAtomNotSwell k1} : LtAtomSet) G (fun _ h => h) $$ GL
  · ihave X2 : iprop(|={E}=>
        ((llftAliveDef' (GF := GF) ({LtAtomNotSwell k1} : LtAtomSet)
              &&{(↑NllftG : CoPset)}&&> iprop(▷ G))
          ∗ (llftDeadDef' (GF := GF) ({LtAtomNotSwell k1} : LtAtomSet)
              ={(↑Nllft : CoPset)}=∗ ▷ G))) $$ [X]
    · iapply fupd_mask_mono (PROP := IProp GF) (E1 := (↑Nllft : CoPset)) (E2 := E) hmask
      iexact X
    · imod X2 with ⟨#G1later, back⟩
      imodintro
      iexists ({LtAtomNotSwell k1} : LtAtomSet)
      rw [llftAliveDef'_singleton (GF := GF) (LtAtomNotSwell k1)]
      isplitl []
      · iapply guards_transitive_right (↑NllftG : CoPset)
          (Alive (GF := GF) (llftName GF) (LtAtomNotSwell k1)) G (llftAlive κ) n
        · iapply guards_remove_later_rhs
            (Alive (GF := GF) (llftName GF) (LtAtomNotSwell k1)) G (↑NllftG : CoPset)
          iexact G1later
        · iexact Gk
      · isplitl [A1]
        · iexact A1
        · isplitl []
          · imodintro
            iintro Alive
            -- `▷?false X` is `rfl`-equal to `X`, but the proof mode will not frame
            -- through it; ascribe the plain form (see `PORTING.md`).
            have hend : ⊢ iprop(llftCtx (GF := GF)
                -∗ Alive (GF := GF) (llftName GF) (LtAtomNotSwell k1)
                ={(↑Nllft : CoPset),(∅ : CoPset)}=∗ (|={(∅ : CoPset),(↑Nllft : CoPset)}=>
                  Dead (GF := GF) (llftName GF) (LtAtomNotSwell k1))) :=
              llftl_end_maybe_swell' (GF := GF) (LtAtomNotSwell k1) false (fun h => h)
            imod hend $$ ctx Alive with D
            imod D with D2
            imodintro
            iunfold llftDeadDef'
            iexists (LtAtomNotSwell k1)
            isplitl []
            · ipureintro
              exact LawfulSet.mem_singleton.mpr rfl
            · iexact D2
          · iintro A
            imod back $$ A with >A2
            imodintro
            iexact A2

/-- `lifetime_full.llftl_guarded_tok_to_tmp`. -/
theorem llftl_guarded_tok_to_tmp (E : CoPset) (G : IProp GF) (κ : Lft) [Timeless G]
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ (∃ κ' : LtAtomSet,
        (llftAliveDef' (GF := GF) κ' &&{(↑NllftG : CoPset)}&&> llftAlive κ)
          ∗ llftAliveDef' κ'
          ∗ □ (llftAliveDef' (GF := GF) κ' ={(↑Nllft : CoPset)}=∗ llftDeadDef' κ')
          ∗ (llftDeadDef' (GF := GF) κ' ={(↑Nllft : CoPset)}=∗ G))) :=
  llftl_guarded_tok_to_tmp_later E G κ 0 hmask

/-- `lifetime_full.llftl_bor_idx_acc_guarded`. -/
theorem llftl_bor_idx_acc_guarded (E : CoPset) (G : IProp GF) (κ : Lft) (idx : Idx)
    (P : IProp GF) [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ idxBorTok idx
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ ((▷ P) ∗ ((▷ P) ={(↑Nllft : CoPset)}=∗ (idxBorTok idx ∗ G)))) := by
  iintro #ctx #bor tok #Gk G
  imod (llftl_guarded_tok_to_tmp E G κ hmask) $$ ctx Gk G
    with ⟨%κ', #Incl, Alive, #Kill, Back⟩
  ihave #bor' : idxBorDef' (GF := GF) κ' idx P $$ [bor]
  · iunfold idxBor at bor
    iunfold idxBorDef at bor
    icases bor with ⟨#B1, #B2⟩
    iunfold llftIncl at B1
    unfold idxBorDef'
    isplitl []
    · iapply guards_transitive (↑NllftG : CoPset) (llftAliveDef' (GF := GF) κ')
        (llftAlive κ) (llftAlive idx.2) $$ Incl B1
    · iexact B2
  · imod (llftl_bor_idx_acc_maybe_swell E P κ' idx hmask) $$ ctx bor' tok Alive
      with ⟨HP, Pback⟩
    imodintro
    isplitl [HP]
    · iexact HP
    · iintro HP2
      imod Pback $$ HP2 with ⟨tok2, alive2⟩
      imod Kill $$ alive2 with X
      imod Back $$ X with G2
      imodintro
      isplitl [tok2]
      · iexact tok2
      · iexact G2

/-- `lifetime_full.llftl_bor_idx_acc_guarded_later`.

A variant of `llftl_bor_idx_acc_guarded` whose guard of the borrow's lifetime has `n`
laters, paid in advance by `£ n`.  The credits are deposited in the outlives registry of
the lifetime logic and spent only if a lifetime of the borrow ends while the borrow is
open (a contradiction).  The close needs no credits. -/
theorem llftl_bor_idx_acc_guarded_later (E : CoPset) (G : IProp GF) (κ : Lft) (idx : Idx)
    (P : IProp GF) (n : Nat) [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ idxBorTok idx
      -∗ (G &&{(↑NllftG : CoPset); n}&&> llftAlive κ)
      -∗ £ n
      -∗ G ={E}=∗ ((▷ P) ∗ ((▷ P) ={(↑Nllft : CoPset)}=∗ (idxBorTok idx ∗ G)))) := by
  iintro #ctx #bor tok #Gk Lc G
  imod (llftl_guarded_tok_to_tmp_later E G κ n hmask) $$ ctx Gk G
    with ⟨%κ', #Incl, Alive, #Kill, Back⟩
  iunfold idxBor at bor
  iunfold idxBorDef at bor
  icases bor with ⟨#B1, #B2⟩
  iunfold llftIncl at B1
  ihave #Incl2 :
      (llftAliveDef' (GF := GF) κ' &&{(↑NllftG : CoPset); n}&&> llftAlive idx.2) $$ []
  · iapply guards_transitive_left (↑NllftG : CoPset) (llftAliveDef' (GF := GF) κ')
      (llftAlive κ) (llftAlive idx.2) n $$ Incl B1
  · imod (llftl_bor_idx_acc_maybe_swell_later E P κ' idx.1 idx.2 n hmask)
      $$ ctx Incl2 B2 tok Alive Lc with ⟨HP, Pback⟩
    imodintro
    isplitl [HP]
    · iexact HP
    · iintro HP2
      imod Pback $$ HP2 with ⟨tok2, alive2⟩
      imod Kill $$ alive2 with X
      imod Back $$ X with G2
      imodintro
      isplitl [tok2]
      · iexact tok2
      · iexact G2

/-- `lifetime_full.llftl_bor_idx_acc_later`.

The same, with the token of a lifetime `κ'` that includes `κ` with `n` laters. -/
theorem llftl_bor_idx_acc_later (E : CoPset) (P : IProp GF) (κ κ' : Lft) (idx : Idx)
    (n : Nat) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ idxBorTok idx
      -∗ (llftAlive (GF := GF) κ' &&{(↑NllftG : CoPset); n}&&> llftAlive κ)
      -∗ £ n
      -∗ llftAlive κ' ={E}=∗ ((▷ P) ∗ ((▷ P) ={(↑Nllft : CoPset)}=∗
          (idxBorTok idx ∗ llftAlive κ')))) :=
  llftl_bor_idx_acc_guarded_later E (llftAlive κ') κ idx P n hmask

/-- `lifetime_full.llftl_bor_acc_guarded`. -/
theorem llftl_bor_acc_guarded (E : CoPset) (G : IProp GF) (κ : Lft) (P : IProp GF)
    [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ ((▷ P) ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ G)))) := by
  iintro #ctx bor #Gk G
  imod (llftl_guarded_tok_to_tmp E G κ hmask) $$ ctx Gk G
    with ⟨%κ', #Incl, Alive, #Kill, Back⟩
  imod (llftl_bor_acc_maybe_swell' E P κ' κ hmask) $$ ctx Incl bor Alive
    with ⟨HP, Pback⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · iintro %Q ⟨vs, HQ⟩
    ihave Pb := Pback $$ %Q
    imod Pb $$ [$vs $HQ] with ⟨Bor2, alive2⟩
    imod Kill $$ alive2 with X
    imod Back $$ X with G2
    imodintro
    isplitl [Bor2]
    · iexact Bor2
    · iexact G2

/-- `lifetime_full.llftl_bor_acc_guarded_dead`.

A variant whose back-map receives a dead token for an outer lifetime of the borrow
(`κ ⊑ κ''`, `[†κ'']`).  The back-map only runs when (an atom of) `κ` ends, at which point
the token is available. -/
theorem llftl_bor_acc_guarded_dead (E : CoPset) (G : IProp GF) (κ : Lft) (P : IProp GF)
    [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ ((▷ P) ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ∗ (∃ κ'' : Lft, llftIncl κ κ'' ∗ llftDead κ'')
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ P)) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ G)))) := by
  iintro #ctx bor #Gk G
  imod (llftl_guarded_tok_to_tmp E G κ hmask) $$ ctx Gk G
    with ⟨%κ', #Incl, Alive, #Kill, Back⟩
  imod (llftl_bor_acc_maybe_swell'_dead E P κ' κ hmask) $$ ctx Incl bor Alive
    with ⟨HP, Pback⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · iintro %Q ⟨vs, HQ⟩
    ihave Pb := Pback $$ %Q
    imod Pb $$ [$vs $HQ] with ⟨Bor2, alive2⟩
    imod Kill $$ alive2 with X
    imod Back $$ X with G2
    imodintro
    isplitl [Bor2]
    · iexact Bor2
    · iexact G2

/-! ## Freezing a full borrow into a guard

A full borrow can be given up for good in exchange for a (persistent) guard of its
contents by `llftAlive κ`: the borrow's index token is itself put under a shared borrow at
`κ`.  Since the contents of an indexed borrow are only available under a later, the guard
has a step-index of `1`. -/

/-- `lifetime_full.llftl_bor_guard_later`. -/
theorem llftl_bor_guard_later (E : CoPset) (κ : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      ={E}=∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> iprop(▷ P))) := by
  iintro #ctx Bor
  icases (llftl_bor_idx (GF := GF) κ P).mp $$ Bor with ⟨%idx, #Idx, Tok⟩
  ihave TokL : iprop(▷ idxBorTok (GF := GF) idx) $$ [Tok]
  · inext
    iexact Tok
  imod (llftl_borrow_shared E κ (idxBorTok (GF := GF) idx) hmask) $$ TokL with ⟨#Glat, -⟩
  imodintro
  iapply guards_weaken_rhs_sep_r (↑NllftG : CoPset) (llftAlive (GF := GF) κ)
    (llftAlive (GF := GF) κ) iprop(▷ P) 0
  iapply llftl_idx_bor_guard' κ idx P (llftAlive (GF := GF) κ) 0 $$ ctx Idx
  · iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
  · iapply guards_remove_later_rhs (llftAlive (GF := GF) κ) (idxBorTok (GF := GF) idx)
      (↑NllftG : CoPset)
    iexact Glat

/-- `lifetime_full.llftl_bor_guard`. -/
theorem llftl_bor_guard (E : CoPset) (κ : Lft) (P : IProp GF)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      ={E}=∗ (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); 1}&&> P)) := by
  iintro #ctx Bor
  imod (sep_of_wand₂ (llftl_bor_guard_later E κ P hmask)) $$ [$ctx $Bor] with #G
  imodintro
  iapply guards_later_absorb_1 (llftAlive (GF := GF) κ) P (↑NllftG : CoPset) 0
  iexact G

/-- `lifetime_full.llftl_bor_fupd_guarded`.

Running a fancy update inside a full borrow, given a guard for `κ`.  One later credit pays
for stripping the later off the borrowed contents. -/
theorem llftl_bor_fupd_guarded (E M : CoPset) (G : IProp GF) (κ : Lft) (P : IProp GF)
    [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) (hM : M ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G -∗ £ 1 -∗ fullBor κ iprop(|={M}=> P) ={E}=∗ (fullBor κ P ∗ G)) := by
  iintro #ctx #Gk G Lc Bor
  imod (llftl_bor_acc_guarded E G κ iprop(|={M}=> P) hmask) $$ ctx Bor Gk G
    with ⟨Upd, Back⟩
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := E) (P := iprop(|={M}=> P)))
    $$ Lc Upd with Upd2
  imod (fupd_mask_mono (PROP := IProp GF) (E1 := M) (E2 := E) (P := P) hM) $$ Upd2 with HP
  ihave Cl := Back $$ %P
  ihave HPl : iprop(▷ P) $$ [HP]
  · inext
    iexact HP
  ihave vsP : iprop(▷ ((▷ P)
      ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗ ▷ (|={M}=> P))) $$ []
  · inext
    iintro p
    imodintro
    inext
    imodintro
    iexact p
  · ihave Cl2 : iprop(|={E}=> (fullBor (GF := GF) κ P ∗ G)) $$ [Cl vsP HPl]
    · iapply fupd_mask_mono (PROP := IProp GF) (E1 := (↑Nllft : CoPset)) (E2 := E) hmask
      iapply Cl
      isplitl [vsP]
      · iexact vsP
      · iexact HPl
    · imod Cl2 with ⟨Bor2, G2⟩
      imodintro
      isplitl [Bor2]
      · iexact Bor2
      · iexact G2

/-! ## Special openings

A special opening of a full borrow is like `llftl_bor_acc`, but it also hands out a token
`specialOpen κ`, which the closer's back-map must return.  While the token is held, `κ` is
alive: `specialOpen κ` guards `llftAlive κ` (`llftl_special_open_guard`).

Model: when the token is minted, it is put in a fresh borrow `&{κ} (specialOpen κ)`, whose
reverse borrow (at `κ`) is recorded in the registry `specInv`.  This borrow is joined with
the user's borrow and the result is opened normally.  When `κ` ends, the model's own
invariant (the box of the reverse borrow) guarantees that the back-map chain has returned
a token into the reverse borrow; the end procedure collects it, before re-establishing the
certificate of the registry.  Since this does not depend on the shape of the chain, the
closed borrow supports every operation of the logic. -/

/-- `lifetime_full.llft_other_body` (a `Local Notation` in Rocq). -/
def llftOtherBody : IProp GF :=
  iprop(∃ outlives : OutlivesSet, £ 1 ∗ Delayed (GF := GF) (dName GF) none
    ∗ Outlives (oName GF) outlives
    ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
        (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
          Alive (GF := GF) (llftName GF) o.2))

omit L [InvGS GF] in
/-- `lifetime_full.auth_gmultiset_and_incl`. -/
theorem auth_gmultiset_and_incl (T f : LftMS) (w : Iris.Auth LftMSRa)
    (hv : ✓ w) (hT : (● (LeibnizMultiSet.ofSet T) : Iris.Auth LftMSRa) ≼ w)
    (hf : (◯ (LeibnizMultiSet.ofSet f) : Iris.Auth LftMSRa) ≼ w) : f ⊆ T :=
  -- The `View`-level case split on the frame's authoritative component is already done,
  -- once and for all, by `auth_frag_util.auth_frag_incl`.
  LeibnizMultiSet.included_iff_subset.mp
    (Internal.auth_frag_incl (C := LftMSRa) (LeibnizMultiSet.ofSet T)
      (LeibnizMultiSet.ofSet f) w hT hf hv)

/-- The body of `special_open_and_spec` at a fixed registry list.

Rocq's `rewrite bi.sep_exist_l, bi.and_exist_l` pulls `spec_inv`'s existential out of the
`∧`; in Lean the resulting goal is this lemma, applied through `exists_elim`. -/
private theorem special_open_and_spec_aux (κ : Lft) (sa : LtAtomSet)
    (E1 : List (Lft × Iris.SliceName)) :
    iprop(specialOpen (GF := GF) κ
      ∧ ((▷ llftOtherBody)
        ∗ (iOwn (F := AuthCF LftMSRa) (spName GF)
              (● (LeibnizMultiSet.ofSet (Iris.Std.ListPerm.ofList (E1.map Prod.fst))))
          ∗ ([∗list] e ∈ E1, ▷ (OwnBorState (GF := GF) (llftName GF) e.2
                  (Borrow ∅ (setMapSwell e.1))
                ∗ slice Nbox e.2 (specialOpen e.1)))
          ∗ ((⌜∀ e, e ∈ E1 → setMapSwell e.1 ⊆ sa⌝
                ∗ Delayed (GF := GF) (lkName GF) none
                ∗ Delayed (GF := GF) (lkName GF) none)
            ∨ (∃ k alive', Delayed (GF := GF) (lkName GF) (some (k, alive'))
                  ∗ Delayed (GF := GF) (dName GF) (some (k, alive'))
                  ∗ ⌜∀ e, e ∈ E1 → setMapSwell e.1 ⊆ alive' ∪ {k}⌝))))) ⊢
      iprop(▷ ⌜setMapSwell κ ⊆ sa⌝) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  -- The authoritative/fragment conjunction gives the pure membership fact.
  have hfrag : iprop(iOwn (F := AuthCF LftMSRa) (spName GF)
        (◯ (LeibnizMultiSet.ofSet ({κ} : LftMS)))
      ∧ iOwn (F := AuthCF LftMSRa) (spName GF)
        (● (LeibnizMultiSet.ofSet (Iris.Std.ListPerm.ofList (E1.map Prod.fst))))) ⊢
      (iprop(⌜κ ∈ (Iris.Std.ListPerm.ofList (E1.map Prod.fst) : LftMS)⌝) : IProp GF) := by
    by_cases hk : κ ∈ (Iris.Std.ListPerm.ofList (E1.map Prod.fst) : LftMS)
    · exact BI.pure_intro hk
    · refine (Iris.iOwn_and_discrete_total_false (F := AuthCF LftMSRa)
        (a1 := (◯ (LeibnizMultiSet.ofSet ({κ} : LftMS)) : Iris.Auth LftMSRa))
        (a2 := (● (LeibnizMultiSet.ofSet
          (Iris.Std.ListPerm.ofList (E1.map Prod.fst))) : Iris.Auth LftMSRa))
        ?_).trans false_elim
      intro w hv h1 h2
      exact hk (singleton_subset_iff.mp
        (auth_gmultiset_and_incl _ _ w hv h2 h1))
  -- The certificate gives the (later) pure containment fact; the "end in progress"
  -- disjunct is ruled out by `delayed_agree` against the `NllftO` half.
  have hcert : iprop((▷ llftOtherBody (GF := GF))
        ∗ (iOwn (F := AuthCF LftMSRa) (spName GF)
              (● (LeibnizMultiSet.ofSet (Iris.Std.ListPerm.ofList (E1.map Prod.fst))))
          ∗ ([∗list] e ∈ E1, ▷ (OwnBorState (GF := GF) (llftName GF) e.2
                  (Borrow ∅ (setMapSwell e.1))
                ∗ slice Nbox e.2 (specialOpen e.1)))
          ∗ ((⌜∀ e, e ∈ E1 → setMapSwell e.1 ⊆ sa⌝
                ∗ Delayed (GF := GF) (lkName GF) none
                ∗ Delayed (GF := GF) (lkName GF) none)
            ∨ (∃ k alive', Delayed (GF := GF) (lkName GF) (some (k, alive'))
                  ∗ Delayed (GF := GF) (dName GF) (some (k, alive'))
                  ∗ ⌜∀ e, e ∈ E1 → setMapSwell e.1 ⊆ alive' ∪ {k}⌝)))) ⊢
      iprop(▷ ⌜∀ e : Lft × Iris.SliceName, e ∈ E1 → setMapSwell e.1 ⊆ sa⌝) := by
    iintro ⟨Other, -, -, C⟩
    inext
    icases C with (⟨%Hcert, -, -⟩ | ⟨%k, %a, -, D', -⟩)
    · ipureintro
      exact Hcert
    · iunfold llftOtherBody at Other
      icases Other with ⟨%outl, -, D, -⟩
      icases (delayed_agree (GF := GF) (dName GF) none (some (k, a))) $$ [$D $D']
        with %hbad
      exact absurd hbad (by intro hh; cases hh)
  refine (BI.and_intro
      ((BI.and_intro and_elim_l
        (and_elim_r.trans (sep_elim_right.trans sep_elim_left))).trans hfrag)
      (and_elim_r.trans hcert)).trans ?_
  refine BI.pure_elim_left fun hin => BI.later_mono (BI.pure_mono fun hc => ?_)
  have hmem : κ ∈ E1.map Prod.fst := by
    have h := mem_iff_multiplicity_pos.mp hin
    rw [Iris.Std.ListPerm.multiplicity_ofList] at h
    exact List.count_pos_iff.mp h
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  exact heq ▸ hc e he

/-- `lifetime_full.special_open_and_spec`. -/
theorem special_open_and_spec (κ : Lft) (sa : LtAtomSet) :
    iprop(specialOpen (GF := GF) κ ∧ ((▷ llftOtherBody) ∗ specInv sa)) ⊢
      iprop(▷ ⌜setMapSwell κ ⊆ sa⌝) := by
  unfold specInv
  exact (and_mono_right sep_exists_left.mp).trans
    (and_exists_left.mp.trans (exists_elim (special_open_and_spec_aux κ sa)))

/-- `lifetime_full.llftl_special_open_guard`.

The guard law of special tokens.  The mask contains `NllftO`: the end procedure keeps
`NllftO` open while the registry is out of sync with the alive/dead registry, so in
particular back-maps (which run during the end) cannot use this guard. -/
theorem llftl_special_open_guard (κ : Lft) :
    ⊢ iprop(llftCtx (GF := GF) -∗ (specialOpen (GF := GF) κ
      &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset)}&&> llftAlive κ)) := by
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI hpers : ∀ sa sd blocked : LtAtomSet,
      Persistent ((fun sa _sd _blocked => iprop(▷ ⌜setMapSwell κ ⊆ sa⌝)) sa sd blocked) :=
    fun sa _ _ => (inferInstance :
      Persistent ((iprop(▷ ⌜setMapSwell κ ⊆ sa⌝) : IProp GF)))
  -- Rocq's `solve_ndisj` obligations.
  have hOG : (↑NllftO : CoPset) ## (↑NllftG : CoPset) :=
    LawfulSet.disjoint_symm nllftG_disj_nllftO
  have hOmain : (↑NllftO : CoPset) ## (↑Nmain : CoPset) :=
    LawfulSet.disjoint_subset_right (nclose_subseteq NllftG "main") hOG
  have hmasksub : ((↑NllftO : CoPset) ∪ (↑Nmain : CoPset)) ⊆
      ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) := by
    intro x hx
    rcases LawfulSet.mem_union.mp hx with h | h
    · exact LawfulSet.mem_union.mpr (Or.inr h)
    · exact LawfulSet.mem_union.mpr (Or.inl (nclose_subseteq NllftG "main" x h))
  -- The two halves of `llft_alive_def' sa` at `set_map LtAtomSwell κ`.
  have halive : ∀ sa : LtAtomSet, setMapSwell κ ⊆ sa →
      (llftAliveDef' (GF := GF) sa ⊣⊢
        iprop(llftAlive (GF := GF) κ ∗ llftAliveDef' (sa \ setMapSwell κ))) := by
    intro sa hsub
    have hdisj : (setMapSwell κ : LtAtomSet) ## (sa \ setMapSwell κ) :=
      fun x hx => (LawfulSet.mem_diff.mp hx.2).2 hx.1
    have heq : ((setMapSwell κ) ∪ (sa \ setMapSwell κ) : LtAtomSet) = sa :=
      LawfulSet.ext fun x => ⟨fun hx => (LawfulSet.mem_union.mp hx).elim
          (fun h => hsub x h) (fun h => (LawfulSet.mem_diff.mp h).1),
        fun hx => (Decidable.em (x ∈ setMapSwell κ)).elim
          (fun h => LawfulSet.mem_union.mpr (Or.inl h))
          (fun h => LawfulSet.mem_union.mpr
            (Or.inr (LawfulSet.mem_diff.mpr ⟨hx, h⟩)))⟩
    have h := bigSepS_union (PROP := IProp GF) (S := LtAtomSet)
      (Φ := fun j => Alive (GF := GF) (llftName GF) j) (X := setMapSwell κ)
      (Y := sa \ setMapSwell κ) hdisj
    rw [heq] at h
    unfold llftAliveDef'
    rw [← llftAliveDef'_setMapSwell (GF := GF) κ]
    exact h
  unfold llftCtx llftCtxDef
  iintro #⟨Other, Ctx, Octx⟩
  ihave #G := guards_true_sep_mask_disjoint (↑NllftO : CoPset) (↑Nmain : CoPset) 0
    iprop(▷ (∃ outlives : OutlivesSet, £ 1 ∗ Delayed (GF := GF) (dName GF) none
      ∗ Outlives (oName GF) outlives
      ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
          (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
            Alive (GF := GF) (llftName GF) o.2)))
    iprop(∃ sa sd blocked : LtAtomSet,
      LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
        ∗ llftAliveDef' blocked
        ∗ specInv sa) hOmain $$ Octx Ctx
  leaf_hyp G mask to ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) as G1
  · exact hmasksub
  leaf_hyp G1 lhs to (specialOpen (GF := GF) κ) as G2
  · iapply guards_true _ _ 0
  leaf_hyp G2 rhs to iprop(∃ sa sd blocked : LtAtomSet,
      (▷ llftOtherBody (GF := GF))
        ∗ (LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)) as G3
  · leaf_by_sep
    simp only [BIBase.laterN, Nat.repeat]
    iintro ⟨X, %sa, %sd, %blocked, M⟩
    isplitl [X M]
    · iexists sa
      iexists sd
      iexists blocked
      isplitl [X]
      · iunfold llftOtherBody
        iexact X
      · iexact M
    · iintro ⟨%sa2, %sd2, %blocked2, A, M2⟩
      isplitl [A]
      · iunfold llftOtherBody at A
        iexact A
      · iexists sa2
        iexists sd2
        iexists blocked2
        iexact M2
  ihave #Grefl : (specialOpen (GF := GF) κ
      &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset); 0}&&> specialOpen (GF := GF) κ) $$ []
  · iapply guards_refl _ _ 0
  · ihave #G4 := guards_strengthen_exists3 (X := LtAtomSet) (Y := LtAtomSet)
      (Z := LtAtomSet) (specialOpen (GF := GF) κ) (specialOpen (GF := GF) κ)
      (fun sa _sd _blocked => iprop(▷ ⌜setMapSwell κ ⊆ sa⌝))
      (fun sa sd blocked => iprop((▷ llftOtherBody (GF := GF))
        ∗ (LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)))
      ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) 0
      (fun sa _sd _blocked =>
        (and_mono_right (sep_mono_right (sep_elim_right.trans
          (sep_elim_right.trans (sep_elim_right.trans sep_elim_right))))).trans
          (special_open_and_spec κ sa)) $$ Grefl G3
    iapply guards_transitive_left ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset))
      (specialOpen (GF := GF) κ)
      iprop(∃ sa sd blocked : LtAtomSet,
        ((▷ llftOtherBody (GF := GF))
          ∗ (LtState (GF := GF) (llftName GF) sa sd
            ∗ llftAliveDef' sa
            ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
            ∗ llftAliveDef' blocked
            ∗ specInv sa))
        ∗ (▷ ⌜setMapSwell κ ⊆ sa⌝)) (llftAlive (GF := GF) κ) 0
    · iexact G4
    · leaf_by_sep_except0
      simp only [BIBase.laterN, Nat.repeat]
      iintro ⟨%sa, %sd, %blocked, ⟨X, State, Alive, Ou, Blo, Spec⟩, Hsub⟩
      imod Hsub with %hsub
      icases (halive sa hsub).mp $$ Alive with ⟨Alive1, Alive2⟩
      imodintro
      isplitl [Alive1]
      · iexact Alive1
      · iintro Alive1b
        iexists sa
        iexists sd
        iexists blocked
        isplitl [X State Alive1b Alive2 Ou Blo Spec]
        · isplitl [X]
          · iexact X
          · isplitl [State]
            · iexact State
            · isplitl [Alive1b Alive2]
              · iapply (halive sa hsub).mpr
                isplitl [Alive1b]
                · iexact Alive1b
                · iexact Alive2
              · isplitl [Ou]
                · iexact Ou
                · isplitl [Blo]
                  · iexact Blo
                  · iexact Spec
        · inext
          ipureintro
          exact hsub

/-- `lifetime_full.llftl_special_register`.

Mint a token for `κ` and its reverse borrow, given an alive witness `κ'` for `κ`. -/
theorem llftl_special_register (E : CoPset) (κ' : LtAtomSet) (κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF)
      -∗ (llftAliveDef' κ' &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ llftAliveDef' κ' ={E}=∗ (fullBor κ (specialOpen κ) ∗ llftAliveDef' κ')) := by
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited Iris.SliceName := ⟨0⟩
  haveI : Inhabited (List (Lft × Iris.SliceName)) := ⟨[]⟩
  haveI htd : ∀ d : Option (LtAtom × LtAtomSet),
      BI.Timeless (Delayed (GF := GF) (dName GF) d) := fun _ => by
    unfold Delayed; infer_instance
  have hNG : (↑NllftG : CoPset) ⊆ E := LawfulSet.subset_trans nllftG_sub_nllft hmask
  unfold llftCtx llftCtxDef fullBor fullBorDef
  rw [← llftAliveDef'_setMapSwell (GF := GF) κ]
  iintro #⟨Other, Ctx, Octx⟩ #Incl Alive'
  imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
  icases OInv with ⟨%outlives, Lc, >Delay, O⟩
  imod (sep_of_wand₂ (guards_open (iprop(True) : IProp GF)
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa)
      (E \ (↑NllftO : CoPset)) (↑Nmain : CoPset) (nmain_sub_outer' hmask)))
    $$ [$Ctx] with ⟨J, back⟩
  icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
  imod (make_everything_alive (setMapSwell κ) sa sd blocked
      ((E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)) (nbox_sub_inner' hmask))
      $$ State Alive Ou Delay Spec
    with ⟨%sa', %Hsa, State2, Alive2, Ou2, Delay2, Spec2⟩
  by_cases hk : setMapSwell κ ⊆ sa'
  · iunfold specInv at Spec2
    icases Spec2 with ⟨%E1, SpAuth, SpEnt, SpC⟩
    icases SpC with (⟨%Hcert, Lk1, Lk2⟩ | ⟨%k2, %a2, -, D', -⟩)
    · -- allocate the registry fragment
      have hlu : ((LeibnizMultiSet.ofSet
              (Iris.Std.ListPerm.ofList (E1.map Prod.fst)) : LftMSRa),
            (LeibnizMultiSet.ofSet (∅ : LftMS) : LftMSRa)) ~l~>
          (LeibnizMultiSet.ofSet
              (({κ} : LftMS) ⊎ Iris.Std.ListPerm.ofList (E1.map Prod.fst)),
            LeibnizMultiSet.ofSet ({κ} : LftMS)) :=
        LeibnizMultiSet.localUpdate (by
          rw [Iris.Std.disjUnion_empty_right]
          exact Iris.Std.disjUnion_comm)
      have hup : (● (LeibnizMultiSet.ofSet
              (Iris.Std.ListPerm.ofList (E1.map Prod.fst))) : Iris.Auth LftMSRa) ~~>
          ((● (LeibnizMultiSet.ofSet
                (({κ} : LftMS) ⊎ Iris.Std.ListPerm.ofList (E1.map Prod.fst)))
              : Iris.Auth LftMSRa)
            • ◯ (LeibnizMultiSet.ofSet ({κ} : LftMS))) :=
        Iris.Auth.auth_update_alloc hlu
      imod ((Iris.iOwn_update (F := AuthCF LftMSRa) hup).trans
        (Iris.bupd_mono (Iris.iOwn_op (F := AuthCF LftMSRa)).mp)) $$ SpAuth
        with ⟨SpAuth2, Tok⟩
      ihave TokL : iprop(▷ specialOpen (GF := GF) κ) $$ [Tok]
      · inext
        iunfold specialOpen
        iunfold specialOpenDef
        iexact Tok
      · have hX : iprop(Delayed (GF := GF) (dName GF) none
              ∗ (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF) sa' sd blocked)
              ∗ LtState (GF := GF) (llftName GF) sa' sd
              ∗ (▷ specialOpen (GF := GF) κ)) ⊢
            iprop(|={(E \ (↑NllftO : CoPset)) \ (↑Nmain : CoPset)}=>
              (Delayed (GF := GF) (dName GF) none
                ∗ ∃ sn sn2 : Iris.SliceName,
                  (▷ outerInv (GF := GF) (llftName GF) (oName GF) (dName GF)
                      sa' sd blocked)
                    ∗ LtState (GF := GF) (llftName GF) sa' sd
                    ∗ OwnBorState (GF := GF) (llftName GF) sn
                        (Borrow (setMapSwell κ) ({defaultDead} : LtAtomSet))
                    ∗ OwnBorState (GF := GF) (llftName GF) sn2
                        (Borrow (∅ : LtAtomSet) (setMapSwell κ))
                    ∗ slice Nbox sn (specialOpen (GF := GF) κ)
                    ∗ slice Nbox sn2 (specialOpen (GF := GF) κ))) :=
          (wand_entails (outer_borrow_create (γ := llftName GF) (γo := oName GF)
            (γd := dName GF) sa' sd blocked (setMapSwell κ) (specialOpen (GF := GF) κ)
            (swell_set_set_map κ) Hsa)).trans
            (fupd_mask_mono (nbox_sub_inner' hmask))
        imod hX $$ [$Delay2 $Ou2 $State2 $TokL]
          with ⟨Delay3, %sn1, %sn2, Ou3, State3, OwnBor1, OwnBor2, #slice1, #slice2⟩
        have hlist : (Iris.Std.ListPerm.ofList
              ((((κ, sn2) : Lft × Iris.SliceName) :: E1).map Prod.fst) : LftMS)
            = ({κ} : LftMS) ⊎ Iris.Std.ListPerm.ofList (E1.map Prod.fst) := by
          rw [Iris.Std.ListPerm.singleton_eq, Iris.Std.ListPerm.disjUnion_ofList]
          rfl
        have hcert' : ∀ e : Lft × Iris.SliceName,
            e ∈ (((κ, sn2) : Lft × Iris.SliceName) :: E1) → setMapSwell e.1 ⊆ sa' := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hk
          · exact Hcert e he'
        ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
            LtState (GF := GF) (llftName GF) sa sd
              ∗ llftAliveDef' sa
              ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
              ∗ llftAliveDef' blocked
              ∗ specInv sa)
            $$ [State3 Alive2 Ou3 Blo SpAuth2 SpEnt Lk1 Lk2 OwnBor2]
        · iexists sa'
          iexists sd
          iexists blocked
          isplitl [State3]
          · iexact State3
          · isplitl [Alive2]
            · iexact Alive2
            · isplitl [Ou3]
              · iexact Ou3
              · isplitl [Blo]
                · iexact Blo
                · iunfold specInv
                  iexists (((κ, sn2) : Lft × Iris.SliceName) :: E1)
                  rw [hlist]
                  isplitl [SpAuth2]
                  · iexact SpAuth2
                  · isplitl [SpEnt OwnBor2]
                    · isplitl [OwnBor2]
                      · inext
                        isplitl [OwnBor2]
                        · iexact OwnBor2
                        · iexact slice2
                      · iexact SpEnt
                    · ileft
                      isplitl []
                      · ipureintro
                        exact hcert'
                      · isplitl [Lk1]
                        · iexact Lk1
                        · iexact Lk2
        · imod back $$ Qq with -
          ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
              ∗ Delayed (GF := GF) (dName GF) none
              ∗ Outlives (oName GF) outlives
              ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
                  (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                    Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay3 O]
          · iexists outlives
            isplitl [Lc]
            · iexact Lc
            · isplitl [Delay3]
              · inext
                iexact Delay3
              · iexact O
          · imod Hclose $$ [$Hback] with -
            imodintro
            isplitl [OwnBor1]
            · iexists sn1
              iexists κ
              isplitl []
              · iunfold llftIncl
                iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
              · isplitl []
                · iexists (specialOpen (GF := GF) κ)
                  isplitl []
                  · inext
                    imodintro
                    isplit
                    · iintro H
                      iexact H
                    · iintro H
                      iexact H
                  · iexact slice1
                · iexact OwnBor1
            · iexact Alive'
    · icases (delayed_agree (GF := GF) (dName GF) none (some (k2, a2)))
        $$ [$Delay2 $D'] with %hbad
      exact absurd hbad (by intro hh; cases hh)
  · -- `κ` is dead: contradiction with the alive witness `κ'`
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (setMapSwell κ ∩ sd : LtAtomSet) :=
      LawfulSet.nonempty_iff.mp
        (subseteq_not_subseteq_inter_ne (setMapSwell κ) sa' sd Hsa hk)
    obtain ⟨hxk, hxsd⟩ := LawfulSet.mem_inter.mp hx
    icases (BI.persistent_entails_right (LtState_entails_Dead (GF := GF)
      (llftName GF) x sa' sd hxsd)) $$ [$State2] with ⟨#Deadx, State2b⟩
    ihave Qq : iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ (▷ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked)
          ∗ llftAliveDef' blocked
          ∗ specInv sa) $$ [State2b Alive2 Ou2 Blo Spec2]
    · iexists sa'
      iexists sd
      iexists blocked
      isplitl [State2b]
      · iexact State2b
      · isplitl [Alive2]
        · iexact Alive2
        · isplitl [Ou2]
          · iexact Ou2
          · isplitl [Blo]
            · iexact Blo
            · iexact Spec2
    · imod back $$ Qq with -
      ihave Hback : iprop(▷ (∃ outlives : OutlivesSet, £ 1
          ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Delay2 O]
      · iexists outlives
        isplitl [Lc]
        · iexact Lc
        · isplitl [Delay2]
          · inext
            iexact Delay2
          · iexact O
      · imod Hclose $$ [$Hback] with -
        ihave #ctxFull : llftCtx (GF := GF) $$ []
        · iunfold llftCtx
          iunfold llftCtxDef
          isplitl []
          · iexact Other
          · isplitl []
            · iexact Ctx
            · iexact Octx
        · ihave #Dead' : llftDeadDef' (GF := GF) (setMapSwell κ) $$ []
          · iunfold llftDeadDef'
            iexists x
            isplitl []
            · ipureintro; exact hxk
            · iexact Deadx
          · imod (llftl_incl_dead_implies_dead_unswell E κ' (setMapSwell κ) hNG)
              $$ ctxFull Incl Dead' with #Deadk
            iexfalso
            iapply llftl_not_own_end_unswell (GF := GF) κ' $$ Alive' Deadk

/-- `lifetime_full.llftl_bor_acc_special` — LeLiLo-Bor-Acc-Special. -/
theorem llftl_bor_acc_special [OrdIncN (IResUR GF)] (E : CoPset) (P : IProp GF) (κ : Lft)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P -∗ llftAlive κ
      ={E}=∗ ((▷ P) ∗ specialOpen κ ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ∗ llftDead κ ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
              ((▷ P) ∗ specialOpen (GF := GF) κ))) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ llftAlive κ)))) := by
  iintro #ctx Bor Alive
  ihave Incl :
      (llftAliveDef' (GF := GF) (setMapSwell κ) &&{(↑NllftG : CoPset)}&&> llftAlive κ) $$ []
  · rw [llftAliveDef'_setMapSwell κ]
    iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
  ihave AliveS : llftAliveDef' (GF := GF) (setMapSwell κ) $$ [Alive]
  · rw [llftAliveDef'_setMapSwell κ]
    iexact Alive
  imod (llftl_special_register E (setMapSwell κ) κ hmask) $$ ctx Incl AliveS
    with ⟨SBor, Alive2⟩
  ihave Alive3 : llftAlive (GF := GF) κ $$ [Alive2]
  · rw [llftAliveDef'_setMapSwell κ]
    iexact Alive2
  imod (llftl_sep_join E P (specialOpen (GF := GF) κ) κ hmask) $$ ctx Bor SBor with Bor2
  imod (llftl_bor_acc E iprop(P ∗ specialOpen (GF := GF) κ) κ hmask) $$ ctx Bor2 Alive3
    with ⟨⟨HP, >Tok⟩, Close⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · isplitl [Tok]
    · iexact Tok
    · iintro %Q ⟨vs, HQ⟩
      ihave vs2 : iprop(▷ ((▷ Q) ∗ llftDead (GF := GF) κ
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
            ▷ (P ∗ specialOpen (GF := GF) κ))) $$ [vs]
      · inext
        iintro QD
        imod vs $$ QD with ⟨HP2, T⟩
        imodintro
        iframe
      · ihave Cl := Close $$ %Q
        iapply Cl
        isplitl [vs2]
        · iexact vs2
        · iexact HQ

/-- `lifetime_full.llftl_bor_acc_special_guarded`. -/
theorem llftl_bor_acc_special_guarded [OrdIncN (IResUR GF)] (E : CoPset) (G : IProp GF)
    (κ : Lft) (P : IProp GF)
    [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ ((▷ P) ∗ specialOpen κ ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
              ((▷ P) ∗ specialOpen (GF := GF) κ))) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ G)))) := by
  iintro #ctx Bor #Gk G
  imod (llftl_guarded_tok_to_tmp E G κ hmask) $$ ctx Gk G
    with ⟨%κ', #Incl, Alive, #Kill, Back⟩
  imod (llftl_special_register E κ' κ hmask) $$ ctx Incl Alive with ⟨SBor, Alive2⟩
  imod (llftl_sep_join E P (specialOpen (GF := GF) κ) κ hmask) $$ ctx Bor SBor with Bor2
  imod (llftl_bor_acc_maybe_swell' E iprop(P ∗ specialOpen (GF := GF) κ) κ' κ hmask)
    $$ ctx Incl Bor2 Alive2 with ⟨⟨HP, >Tok⟩, Pback⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · isplitl [Tok]
    · iexact Tok
    · iintro %Q ⟨vs, HQ⟩
      ihave vs2 : iprop(▷ ((▷ Q)
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
            ▷ (P ∗ specialOpen (GF := GF) κ))) $$ [vs]
      · inext
        iintro HQ2
        imod vs $$ HQ2 with ⟨HP2, T⟩
        imodintro
        iframe
      · ihave Pb := Pback $$ %Q
        imod Pb $$ [$vs2 $HQ] with ⟨Bor3, alive3⟩
        imod Kill $$ alive3 with X
        imod Back $$ X with G2
        imodintro
        isplitl [Bor3]
        · iexact Bor3
        · iexact G2

/-- `lifetime_full.llftl_bor_acc_special_guarded_dead`.

The guarded special accessor, whose back-map also receives a dead token for an outer
lifetime of the borrow (`κ ⊑ κ''`, `[†κ'']`; cf. `llftl_bor_acc_guarded_dead`). -/
theorem llftl_bor_acc_special_guarded_dead [OrdIncN (IResUR GF)] (E : CoPset) (G : IProp GF)
    (κ : Lft) (P : IProp GF) [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ fullBor κ P
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ ((▷ P) ∗ specialOpen κ ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ∗ (∃ κ'' : Lft, llftIncl κ κ'' ∗ llftDead κ'')
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
              ((▷ P) ∗ specialOpen (GF := GF) κ))) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ G)))) := by
  iintro #ctx Bor #Gk G
  imod (llftl_guarded_tok_to_tmp E G κ hmask) $$ ctx Gk G
    with ⟨%κ', #Incl, Alive, #Kill, Back⟩
  imod (llftl_special_register E κ' κ hmask) $$ ctx Incl Alive with ⟨SBor, Alive2⟩
  imod (llftl_sep_join E P (specialOpen (GF := GF) κ) κ hmask) $$ ctx Bor SBor with Bor2
  imod (llftl_bor_acc_maybe_swell'_dead E iprop(P ∗ specialOpen (GF := GF) κ) κ' κ hmask)
    $$ ctx Incl Bor2 Alive2 with ⟨⟨HP, >Tok⟩, Pback⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · isplitl [Tok]
    · iexact Tok
    · iintro %Q ⟨vs, HQ⟩
      ihave vs2 : iprop(▷ ((▷ Q) ∗ (∃ κ'' : Lft, llftIncl (GF := GF) κ κ'' ∗ llftDead κ'')
          ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
            ▷ (P ∗ specialOpen (GF := GF) κ))) $$ [vs]
      · inext
        iintro HQ2
        imod vs $$ HQ2 with ⟨HP2, T⟩
        imodintro
        iframe
      · ihave Pb := Pback $$ %Q
        imod Pb $$ [$vs2 $HQ] with ⟨Bor3, alive3⟩
        imod Kill $$ alive3 with X
        imod Back $$ X with G2
        imodintro
        isplitl [Bor3]
        · iexact Bor3
        · iexact G2

/-! ### Indexed versions

The closer turns the indexed borrow into a full borrow of the new contents.  (A closer at
the same index, returning `idxBorTok idx`, is not offered: the token's reverse borrow is
attached to a borrow at `κ` that is joined with the opened one, so the opened borrow
cannot keep its index.) -/

/-- `lifetime_full.llftl_bor_idx_acc_special`. -/
theorem llftl_bor_idx_acc_special [OrdIncN (IResUR GF)] (E : CoPset) (P : IProp GF)
    (κ : Lft) (idx : Idx)
    (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ idxBorTok idx -∗ llftAlive κ
      ={E}=∗ ((▷ P) ∗ specialOpen κ ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ∗ llftDead κ ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
              ((▷ P) ∗ specialOpen (GF := GF) κ))) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ llftAlive κ)))) := by
  iintro #ctx #Bor Tok Alive
  ihave Full : fullBor (GF := GF) κ P $$ [Bor Tok]
  · iapply llftl_bor_idx_to_full κ idx P $$ Bor Tok
  · iapply llftl_bor_acc_special E P κ hmask $$ ctx Full Alive

/-- `lifetime_full.llftl_bor_idx_acc_special_guarded`. -/
theorem llftl_bor_idx_acc_special_guarded [OrdIncN (IResUR GF)] (E : CoPset) (G : IProp GF)
    (κ : Lft) (idx : Idx) (P : IProp GF) [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ idxBorTok idx
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ ((▷ P) ∗ specialOpen κ ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
              ((▷ P) ∗ specialOpen (GF := GF) κ))) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ G)))) := by
  iintro #ctx #Bor Tok #Gk G
  ihave Full : fullBor (GF := GF) κ P $$ [Bor Tok]
  · iapply llftl_bor_idx_to_full κ idx P $$ Bor Tok
  · iapply llftl_bor_acc_special_guarded E G κ P hmask $$ ctx Full Gk G

/-- `lifetime_full.llftl_bor_idx_acc_special_guarded_dead`. -/
theorem llftl_bor_idx_acc_special_guarded_dead [OrdIncN (IResUR GF)] (E : CoPset)
    (G : IProp GF) (κ : Lft) (idx : Idx) (P : IProp GF) [Timeless G] (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ idxBor κ idx P -∗ idxBorTok idx
      -∗ (G &&{(↑NllftG : CoPset)}&&> llftAlive κ)
      -∗ G ={E}=∗ ((▷ P) ∗ specialOpen κ ∗ (∀ Q : IProp GF,
        (▷ ((▷ Q) ∗ (∃ κ'' : Lft, llftIncl κ κ'' ∗ llftDead κ'')
              ={(↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)}=∗
              ((▷ P) ∗ specialOpen (GF := GF) κ))) ∗ (▷ Q)
          ={(↑Nllft : CoPset)}=∗ (fullBor κ Q ∗ G)))) := by
  iintro #ctx #Bor Tok #Gk G
  ihave Full : fullBor (GF := GF) κ P $$ [Bor Tok]
  · iapply llftl_bor_idx_to_full κ idx P $$ Bor Tok
  · iapply llftl_bor_acc_special_guarded_dead E G κ P hmask $$ ctx Full Gk G

end LlftLogic

/-! ## Initializing the `llftCtx` -/

section Alloc

variable {GF : BundledGFunctors} [LlftLogicGpreS GF] [InvGS GF]

local bi (IProp GF)

/-- `lifetime_full.llft_alloc`. -/
theorem llft_alloc (E : CoPset) :
    iprop(£ 1) ⊢ iprop(|={E}=> (∃ L : LlftLogicGS GF, llftCtx (L := L))) := by
  haveI : Inhabited LtAtomSet := ⟨∅⟩
  haveI : Inhabited OutlivesSet := ⟨∅⟩
  haveI : Inhabited (List (Lft × Iris.SliceName)) := ⟨[]⟩
  haveI : Inhabited (IProp GF) := ⟨iprop(emp)⟩
  -- the pure side conditions of the initial state
  have hdd : defaultDead ∈ ({defaultDead} : LtAtomSet) :=
    LawfulSet.mem_singleton.mpr rfl
  have he2 : ((∅ : LtAtomSet) ∪ {defaultDead}) = ({defaultDead} : LtAtomSet) :=
    LawfulSet.union_empty_left
  have he1 : (({defaultDead} : LtAtomSet) \ {defaultDead}) = (∅ : LtAtomSet) :=
    LawfulSet.ext fun x =>
      ⟨fun h => absurd (LawfulSet.mem_diff.mp h).1 (LawfulSet.mem_diff.mp h).2,
        fun h => absurd h LawfulSet.mem_empty⟩
  have hbsempty : ∀ sn : Iris.SliceName, bsGet (∅ : GmapBorState) sn = none :=
    fun sn => Iris.Std.LawfulPartialMap.get?_empty (M := GmapOf) sn
  have hdom : Iris.Std.PartialMap.dom (M := GmapOf) (∅ : GmapBorState)
      = Iris.Std.PartialMap.dom (M := GmapOf) (∅ : GmapOf (IProp GF)) := by
    funext x
    simp only [Iris.Std.PartialMap.dom, Iris.Std.LawfulPartialMap.get?_empty]
    rfl
  have hmapwf : mapWf (∅ : LtAtomSet) ({defaultDead} : LtAtomSet) (∅ : LtAtomSet)
      (∅ : OutlivesSet) (∅ : GmapBorState) :=
    ⟨LawfulSet.disjoint_empty_left, LawfulSet.empty_subset, hdd,
      fun sn bs h => absurd ((hbsempty sn) ▸ h) (by intro hh; cases hh),
      fun sn1 bs1 sn2 bs2 _ h => absurd ((hbsempty sn1) ▸ h) (by intro hh; cases hh),
      fun o ho => absurd ho LawfulSet.mem_empty⟩
  have hoc : outlivesConsistent ({defaultDead} : LtAtomSet) (∅ : OutlivesSet) :=
    fun o ho _ => absurd ho LawfulSet.mem_empty
  iintro Lc
  imod lt_alloc with ⟨%γ, State, Ab, Modulo⟩
  imod (outlives_alloc (GF := GF) (∅ : OutlivesSet)) with ⟨%γo, O1, O2⟩
  imod (delayed_alloc (GF := GF) (none : Option (LtAtom × LtAtomSet)))
    with ⟨%γd, D1, D2⟩
  imod (Iris.iOwn_alloc (F := AuthCF LftMSRa)
      ((● (LeibnizMultiSet.ofSet (∅ : LftMS)) : Iris.Auth LftMSRa))
      (Iris.Auth.auth_valid.mpr trivial)) with ⟨%γsp, Sp⟩
  imod (delayed_alloc (GF := GF) (none : Option (LtAtom × LtAtomSet)))
    with ⟨%γlk, Lk1, Lk2⟩
  letI L : LlftLogicGS GF :=
    { llft_in_preG := inferInstance, llft_name := γ, o_name := γo, d_name := γd,
      sp_name := γsp, lk_name := γlk }
  haveI hte : BI.Timeless (iprop(emp) : IProp GF) := ⟨Affine.affine.trans except0_intro⟩
  haveI htls : ∀ (g : GName) (x y : LtAtomSet),
      BI.Timeless (LtState (GF := GF) g x y) := fun _ _ _ => by
    unfold LtState iOwnLt; infer_instance
  haveI htal : ∀ x : LtAtomSet, BI.Timeless (llftAliveDef' (GF := GF) x) := fun _ => by
    unfold llftAliveDef'
    exact bigSepS_timeless fun _ => by unfold Alive iOwnLt; infer_instance
  have hboxempty : boxmap (∅ : LtAtomSet) ({defaultDead} : LtAtomSet)
      (∅ : GmapBorState) = (∅ : GmapOf Bool) :=
    Iris.Std.LawfulPartialMap.map_empty (M := GmapOf)
  imod (new_lt (GF := GF) γ defaultDead (∅ : LtAtomSet) (∅ : LtAtomSet)
    LawfulSet.mem_empty LawfulSet.mem_empty) $$ State with ⟨State1, A1, A2⟩
  imod (kill_lt (GF := GF) γ defaultDead ((∅ : LtAtomSet) ∪ {defaultDead})
    (∅ : LtAtomSet)) $$ [$State1 $A1 $A2] with ⟨State2, #dd⟩
  imod (modulo_dead_new (GF := GF) γ defaultDead (∅ : LtAtomSet)) $$ [$dd $Modulo]
    with Modulo1
  rw [he2, he1]
  -- the content of the `Nmain` invariant
  ihave RawBody : iprop(▷ (∃ sa sd blocked : LtAtomSet,
      LtState (GF := GF) (llftName GF) sa sd
        ∗ llftAliveDef' sa
        ∗ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked
        ∗ llftAliveDef' blocked
        ∗ specInvRaw sa)) $$ [State2 Ab Modulo1 O1 D1 Sp Lk1 Lk2]
  · inext
    iexists (∅ : LtAtomSet)
    iexists ({defaultDead} : LtAtomSet)
    iexists (∅ : LtAtomSet)
    isplitl [State2]
    · iexact State2
    · isplitl []
      · unfold llftAliveDef'
        rw [(bigSepS_empty (PROP := IProp GF) (S := LtAtomSet)
          (Φ := fun k => Alive (GF := GF) (llftName GF) k)).to_eq]
        itrivial
      · isplitl [Ab Modulo1 O1 D1]
        · unfold outerInv
          iexists (none : Option (LtAtom × LtAtomSet))
          isplitl [D1]
          · iexact D1
          · dsimp only
            unfold innerInv
            iexists (∅ : GmapBorState)
            iexists (∅ : GmapOf (IProp GF))
            iexists (iprop(emp) : IProp GF)
            iexists (∅ : OutlivesSet)
            isplitl [Ab]
            · iexact Ab
            · isplitl [Modulo1]
              · iexact Modulo1
              · isplitl []
                · rw [hboxempty]
                  iapply Lib.box_alloc (GF := GF) (M := GmapOf) Nbox
                · isplitl []
                  · iapply (future_vs_def (GF := GF) (llftName GF) (∅ : LtAtomSet)
                      ({defaultDead} : LtAtomSet) (∅ : OutlivesSet) (∅ : GmapBorState)
                      (∅ : GmapOf (IProp GF))).mpr
                    iintro %k %hk
                    exact (LawfulSet.mem_empty hk.1).elim
                  · isplitl []
                    · ipureintro
                      exact ⟨hdom, hmapwf, hoc⟩
                    · isplitl []
                      · iapply (Iris.BI.BigSepM.bigSepM_empty (M := GmapOf)).mpr
                        itrivial
                      · iexact O1
        · isplitl []
          · unfold llftAliveDef'
            rw [(bigSepS_empty (PROP := IProp GF) (S := LtAtomSet)
              (Φ := fun k => Alive (GF := GF) (llftName GF) k)).to_eq]
            itrivial
          · unfold specInvRaw
            iexists ([] : List (Lft × Iris.SliceName))
            isplitl [Sp]
            · rw [show (Iris.Std.ListPerm.ofList
                  (([] : List (Lft × Iris.SliceName)).map Prod.fst) : LftMS)
                = (∅ : LftMS) from Iris.Std.ListPerm.empty_eq.symm]
              iexact Sp
            · isplitl []
              · iapply bigSepL_nil.mpr
                itrivial
              · ileft
                isplitl []
                · ipureintro
                  exact fun e he => absurd he (by intro hh; cases hh)
                · isplitl [Lk1]
                  · iexact Lk1
                  · iexact Lk2
  · imod (guards_alloc_with_inv Nmain E
      iprop(∃ sa sd blocked : LtAtomSet,
        LtState (GF := GF) (llftName GF) sa sd
          ∗ llftAliveDef' sa
          ∗ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked
          ∗ llftAliveDef' blocked
          ∗ specInvRaw sa)) $$ RawBody with ⟨-, #K⟩
    imod (lc_zero (PROP := IProp GF)) with Lc0
    ihave OtherBody : iprop(▷ (∃ outlives : OutlivesSet, £ 1
        ∗ Delayed (GF := GF) (dName GF) none
        ∗ Outlives (oName GF) outlives
        ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
            (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
              Alive (GF := GF) (llftName GF) o.2))) $$ [Lc Lc0 O2 D2]
    · inext
      iexists (∅ : OutlivesSet)
      isplitl [Lc]
      · iexact Lc
      · isplitl [D2]
        · iexact D2
        · isplitl [O2]
          · iexact O2
          · iexists 0
            isplitl [Lc0]
            · iexact Lc0
            · iintro %o %ho
              exact (LawfulSet.mem_empty ho).elim
    · imod (guards_alloc_with_inv NllftO E
        iprop(∃ outlives : OutlivesSet, £ 1 ∗ Delayed (GF := GF) (dName GF) none
          ∗ Outlives (oName GF) outlives
          ∗ ∃ m : Nat, £ m ∗ ∀ o : LtAtomSet × LtAtom, ⌜o ∈ outlives⌝ -∗
              (llftAliveDef' o.1 &&{(↑NllftG : CoPset); m}&&>
                Alive (GF := GF) (llftName GF) o.2))) $$ OtherBody with ⟨Inv, #OG⟩
      imodintro
      iexists L
      iunfold llftCtx
      iunfold llftCtxDef
      isplitl [Inv]
      · iexact Inv
      · isplitl []
        · leaf_goal rhs to iprop(▷ (∃ sa sd blocked : LtAtomSet,
            LtState (GF := GF) (llftName GF) sa sd
              ∗ llftAliveDef' sa
              ∗ outerInv (llftName GF) (oName GF) (dName GF) sa sd blocked
              ∗ llftAliveDef' blocked
              ∗ specInvRaw sa))
          · leaf_by_sep_except0
            simp only [BIBase.laterN, Nat.repeat]
            iintro Raw
            icases Raw with ⟨%sa, %sd, %blocked, Aa, Bb, Cc, Dd, Ss⟩
            imod Aa with Aa1
            imod Bb with Bb1
            imod Dd with Dd1
            imod (spec_inv_raw_later (GF := GF) sa) $$ Ss with Ss1
            imodintro
            isplitl [Aa1 Bb1 Cc Dd1 Ss1]
            · iexists sa
              iexists sd
              iexists blocked
              isplitl [Aa1]
              · iexact Aa1
              · isplitl [Bb1]
                · iexact Bb1
                · isplitl [Cc]
                  · iexact Cc
                  · isplitl [Dd1]
                    · iexact Dd1
                    · iexact Ss1
            · iintro ⟨%sa1, %sd1, %blocked1, Aa2, Bb2, Cc2, Dd2, Ss2⟩
              icases (spec_inv_to_raw (GF := GF) sa1) $$ Ss2 with Ss3
              inext
              iexists sa1
              iexists sd1
              iexists blocked1
              isplitl [Aa2]
              · iexact Aa2
              · isplitl [Bb2]
                · iexact Bb2
                · isplitl [Cc2]
                  · iexact Cc2
                  · isplitl [Dd2]
                    · iexact Dd2
                    · iexact Ss3
          · iexact K
        · iexact OG

end Alloc

section SplitToken

variable {GF : BundledGFunctors} [L : LlftLogicGS GF] [InvGS GF] [Lib.FracLogicG GF]

local bi (IProp GF)

/-! One difference between the Leaf Lifetime Logic and the classic RustBelt lifetime logic
is that our tokens are not fractional.  This might seem limiting, for example because
rules like `llftl_bor_acc` require relinquishing the entire lifetime token `llftAlive κ`,
whereas in the classic lifetime logic you could instead relinquish an arbitrary fraction
of it.

Is it possible to use `llftl_bor_acc` in a more fine-grained way in the Leaf Lifetime
Logic?  It is, if you combine it with other guarding capabilities; `llftl_split_token`
demonstrates one way. -/

/-- `lifetime_full.llftl_split_token`. -/
theorem llftl_split_token (E : CoPset) (κ : Lft) (hmask : (↑Nllft : CoPset) ⊆ E) :
    ⊢ iprop(llftCtx (GF := GF) -∗ llftAlive κ ={E}=∗ (∃ κ1 : Lft, ∃ κ2 : Lft,
      llftIncl κ1 κ
        ∗ llftIncl κ2 κ
        ∗ llftAlive κ1
        ∗ llftAlive κ2
        ∗ □ (llftAlive (GF := GF) κ1
              ={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=∗ llftDead κ1)
        ∗ □ (llftAlive (GF := GF) κ2
              ={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=∗ llftDead κ2)
        ∗ (iprop(llftDead (GF := GF) κ1 ∗ llftDead κ2) ={E}=∗ llftAlive κ))) := by
  have hNG : (↑NllftG : CoPset) ⊆ E := nclose_subseteq' "guarding" hmask
  haveI : ∀ γ : Pos, Timeless (Lib.half (GF := GF) γ) := fun _ => by
    unfold Lib.half Lib.ownFrac; infer_instance
  iintro #ctx aliveK
  imod (Lib.frac_split_in_half NllftG (llftAlive (GF := GF) κ) E hNG) $$ aliveK
    with ⟨%γ, F1, F2, #gHalf, #back⟩
  imod (llftl_begin E hmask) $$ ctx with ⟨%κ1, A1, #Kill1⟩
  imod (llftl_begin E hmask) $$ ctx with ⟨%κ2, A2, #Kill2⟩
  imod (llftl_borrow_shared E κ1 (Lib.half (GF := GF) γ) hmask) $$ [$F1] with ⟨#G1, F1b⟩
  imod (llftl_borrow_shared E κ2 (Lib.half (GF := GF) γ) hmask) $$ [$F2] with ⟨#G2, F2b⟩
  imodintro
  iexists κ1
  iexists κ2
  isplitl []
  · iunfold llftIncl
    iapply guards_transitive (↑NllftG : CoPset) (llftAlive (GF := GF) κ1)
      (Lib.half (GF := GF) γ) (llftAlive (GF := GF) κ)
    · iapply guards_remove_later_rhs (llftAlive (GF := GF) κ1) (Lib.half (GF := GF) γ)
        (↑NllftG : CoPset)
      iexact G1
    · iexact gHalf
  · isplitl []
    · iunfold llftIncl
      iapply guards_transitive (↑NllftG : CoPset) (llftAlive (GF := GF) κ2)
        (Lib.half (GF := GF) γ) (llftAlive (GF := GF) κ)
      · iapply guards_remove_later_rhs (llftAlive (GF := GF) κ2) (Lib.half (GF := GF) γ)
          (↑NllftG : CoPset)
        iexact G2
      · iexact gHalf
    · isplitl [A1]
      · iexact A1
      · isplitl [A2]
        · iexact A2
        · isplitl []
          · iexact Kill1
          · isplitl []
            · iexact Kill2
            · iintro ⟨D1, D2⟩
              imod F1b $$ D1 with >Fa
              imod F2b $$ D2 with >Fb
              ihave R := back $$ Fa Fb
              iapply fupd_mask_mono (PROP := IProp GF) (E1 := (↑NllftG : CoPset))
                (E2 := E) hNG
              iexact R

end SplitToken

end VerusBelt.Lifetime
