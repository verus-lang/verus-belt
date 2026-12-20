/-
Port of `src/guarding/internal/na_invariants_fork.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.internal.na_invariants_fork`

The Rocq file `src/guarding/internal/na_invariants_fork.v` is a *fork* of Iris's own
`iris.base_logic.lib.na_invariants`. iris-lean already ports the upstream file as
`Iris.NonAtomicInvariant.*` (see `Iris/Instances/Lib/NaInvariants.lean`), so this module
re-exports everything the fork leaves untouched and re-proves only what it changes.

## The complete diff against upstream

```diff
+Definition nainvN : namespace := nroot .@ "non_atomic_inv".

   Definition na_inv (p : na_inv_pool_name) (N : namespace) (P : iProp Σ) : iProp Σ :=
     ∃ i, ⌜i ∈ (↑N:coPset)⌝ ∧
-         inv N (P ∗ own p (ε, GSet {[i]}) ∨ na_own p {[i]}).
+         inv nainvN (P ∗ own p (ε, GSet {[i]}) ∨ na_own p {[i]}).

   Lemma na_inv_acc p E F N P :
-    ↑N ⊆ E → ↑N ⊆ F →
+    ↑nainvN ⊆ E → ↑N ⊆ F →

-  Global Instance into_acc_na ...   (* commented out in the fork *)
```

In words: the fork keeps `N` as the *name of the token index pool* (`i ∈ ↑N` still picks the
single-token index out of `N`), but allocates the backing *atomic* invariant in one fixed
namespace `nainvN = nroot.@"non_atomic_inv"` shared by every non-atomic invariant. The
consequence visible to clients is in `na_inv_acc`: the fancy-update mask `E` must contain
`↑nainvN` rather than `↑N`. The `IntoAcc` instance is commented out in the fork (it would
have the wrong side condition), so it is deliberately *not* provided here either.

Because `na_inv` is a genuinely different proposition in the fork, it cannot be re-exported;
`VerusBelt.Guarding.Internal.naInv` is a fresh definition and the three results that mention
it (`na_inv_iff`, `na_inv_alloc`, `na_inv_acc`) are re-proved. Everything else — the pool
name, the ghost state class, `na_own` and all of its lemmas, `na_alloc` — is bit-for-bit
identical to upstream and is re-exported.

| Rocq (`na_invariants_fork`) | iris-lean / this module                               | status      |
| --------------------------- | ----------------------------------------------------- | ----------- |
| `na_inv_pool_name`          | `Iris.NaInvPoolName`                                   | re-exported |
| `na_invG`                   | `Iris.NaInvG`                                          | re-exported |
| `na_invΣ`                   | superseded by the `NaInvG`/`ElemG` classes             | n/a         |
| `subG_na_invG`              | superseded by Lean's `ElemG` instance synthesis        | n/a         |
| `na_own`                    | `Iris.NonAtomicInvariant.own`                          | re-exported |
| `na_own_timeless`           | `Iris.NonAtomicInvariant.instTimeless_own`             | re-exported |
| `na_own_empty_persistent`   | `Iris.NonAtomicInvariant.instPersistent_own`           | re-exported |
| `na_alloc`                  | `Iris.NonAtomicInvariant.alloc`                        | re-exported |
| `na_own_disjoint`           | `Iris.NonAtomicInvariant.own_disjoint`                 | re-exported |
| `na_own_union`              | `Iris.NonAtomicInvariant.own_union`                    | re-exported |
| `na_own_acc`                | `Iris.NonAtomicInvariant.own_acc`                      | re-exported |
| `na_own_empty`              | `Iris.NonAtomicInvariant.own_empty`                    | re-exported |
| `nainvN`                    | `nainvN`                                               | **new**     |
| `na_inv`                    | `naInv`                                                | **forked**  |
| `na_inv_ne`                 | `instNonExpansive_naInv`                               | **forked**  |
| `na_inv_proper`             | subsumed by the `NonExpansive` instance                | n/a         |
| `na_inv_persistent`         | `instPersistent_naInv`                                 | **forked**  |
| `na_inv_iff`                | `naInv_iff`                                            | **forked**  |
| `na_inv_alloc`              | `naInv_alloc`                                          | **forked**  |
| `na_inv_acc`                | `naInv_acc`                                            | **forked**  |
| `into_inv_na`               | `intoInv_naInv`                                        | **forked**  |
| `into_acc_na`               | commented out in the fork; intentionally absent        | n/a         |
-/

namespace VerusBelt.Guarding.Internal

open Iris Iris.BI ORA OFE Iris.Std LawfulSet DisjointLeibnizSet COFE Iris.ProofMode

section NaInvariantsFork

local stepindex Nat

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [W : Iris.NaInvG GF]

local bi (IProp GF)

/-! ## Re-exported from upstream Iris -/

/-- `na_invariants_fork.na_inv_pool_name` = `Iris.NaInvPoolName` (= `GName`). -/
abbrev NaInvPoolName := Iris.NaInvPoolName

/-- `na_invariants_fork.na_invG` = `Iris.NaInvG`.

The fork does not touch the ghost-state class: a single
`inG Σ (prodR coPset_disjR (gset_disjR positive))`. (`na_invΣ`/`subG_na_invG` have no
counterpart — iris-lean replaces functor lists with `ElemG` instance synthesis.) -/
abbrev NaInvG := Iris.NaInvG

/-- `na_invariants_fork.na_own`.

Unchanged by the fork; this is `Iris.NonAtomicInvariant.own`. -/
abbrev naOwn (p : NaInvPoolName) (E : CoPset) : IProp GF :=
  Iris.NonAtomicInvariant.own p E

/-- `na_invariants_fork.na_own_timeless` = `Iris.NonAtomicInvariant.instTimeless_own`.

Reachable by instance synthesis through the `naOwn` abbreviation; this is just the named
re-export. -/
theorem na_own_timeless (p : NaInvPoolName) (E : CoPset) :
    Timeless (naOwn (GF := GF) p E) :=
  Iris.NonAtomicInvariant.instTimeless_own p E

/-- `na_invariants_fork.na_own_empty_persistent` =
`Iris.NonAtomicInvariant.instPersistent_own`. -/
theorem na_own_empty_persistent (p : NaInvPoolName) :
    Persistent (naOwn (GF := GF) p ∅) :=
  Iris.NonAtomicInvariant.instPersistent_own p

/-- `na_invariants_fork.na_alloc`.

Unchanged by the fork: a fresh pool owns the full token mask. -/
theorem na_alloc : ⊢ |==> ∃ p : NaInvPoolName, naOwn (GF := GF) p ⊤ :=
  Iris.NonAtomicInvariant.alloc

/-- `na_invariants_fork.na_own_disjoint`. Unchanged by the fork. -/
theorem na_own_disjoint {p : NaInvPoolName} {E1 E2 : CoPset} :
    ⊢ naOwn (GF := GF) p E1 -∗ naOwn p E2 -∗ ⌜E1 ## E2⌝ :=
  Iris.NonAtomicInvariant.own_disjoint

/-- `na_invariants_fork.na_own_union`. Unchanged by the fork. -/
theorem na_own_union {p : NaInvPoolName} {E1 E2 : CoPset} (Hdisj : E1 ## E2) :
    naOwn (GF := GF) p (E1 ∪ E2) ⊣⊢ naOwn p E1 ∗ naOwn p E2 :=
  Iris.NonAtomicInvariant.own_union Hdisj

/-- `na_invariants_fork.na_own_acc`. Unchanged by the fork. -/
theorem na_own_acc {E2 E1 : CoPset} {tid : NaInvPoolName} (Hsub : E2 ⊆ E1) :
    ⊢ naOwn (GF := GF) tid E1 -∗ naOwn tid E2 ∗ (naOwn tid E2 -∗ naOwn tid E1) :=
  Iris.NonAtomicInvariant.own_acc Hsub

/-- `na_invariants_fork.na_own_empty`. Unchanged by the fork. -/
theorem na_own_empty (p : NaInvPoolName) : ⊢ |==> naOwn (GF := GF) p ∅ :=
  Iris.NonAtomicInvariant.own_empty p

/-! ## The fork proper -/

/-- `na_invariants_fork.nainvN`.

```coq
Definition nainvN : namespace := nroot .@ "non_atomic_inv".
```

The single namespace in which *all* non-atomic invariants allocate their backing atomic
invariant. This is the whole point of the fork. -/
def nainvN : Namespace := nroot .@ "non_atomic_inv"

/-- `na_invariants_fork.na_inv`.

```coq
Definition na_inv (p : na_inv_pool_name) (N : namespace) (P : iProp Σ) : iProp Σ :=
  ∃ i, ⌜i ∈ (↑N:coPset)⌝ ∧
       inv nainvN (P ∗ own p (ε, GSet {[i]}) ∨ na_own p {[i]}).
```

Differs from `Iris.NonAtomicInvariant.inv` *only* in that the atomic invariant lives at the
fixed namespace `nainvN` rather than at `N`. `N` still names the index pool from which the
disabling token `i` is drawn. -/
def naInv (p : NaInvPoolName) (N : Namespace) (P : IProp GF) : IProp GF :=
  iprop(∃ i, ⌜i ∈ (↑N : CoPset)⌝ ∧
    Iris.inv nainvN iprop(P ∗ iOwn (E := W.inv) p (.valid ∅, .valid {i}) ∨ naOwn p {i}))

/-- `na_invariants_fork.na_inv` is contractive in its proposition argument.

(Upstream iris-lean proves `Iris.NonAtomicInvariant.instContractive_inv`; the same proof
works verbatim for the fork since the namespace plays no role.) -/
instance instContractive_naInv (p : NaInvPoolName) (N : Namespace) :
    Contractive (naInv (GF := GF) p N) where
  distLater_dist {n x y} H := by
    refine exists_ne fun i => and_ne.ne .rfl ?_
    refine Contractive.distLater_dist fun m hm => ?_
    exact or_ne.ne (sep_ne.ne (H _ hm) .rfl) .rfl

/-- `na_invariants_fork.na_inv_ne`. -/
instance instNonExpansive_naInv (p : NaInvPoolName) (N : Namespace) :
    NonExpansive (naInv (GF := GF) p N) :=
  ne_of_contractive _

/-- `na_invariants_fork.na_inv_persistent`. -/
instance instPersistent_naInv (p : NaInvPoolName) (N : Namespace) (P : IProp GF) :
    Persistent (naInv p N P) := by
  unfold naInv; infer_instance

/-- `na_invariants_fork.na_inv_iff`.

```coq
Lemma na_inv_iff p N P Q : na_inv p N P -∗ ▷ □ (P ↔ Q) -∗ na_inv p N Q.
```

Statement and proof are unchanged from upstream; only the namespace handed to `inv_iff`
differs, and `Iris.inv_iff` is namespace-polymorphic. -/
theorem naInv_iff {p : NaInvPoolName} {N : Namespace} {P Q : IProp GF} :
    ⊢ naInv p N P -∗ ▷ □ (P ↔ Q) -∗ naInv p N Q := by
  unfold naInv
  iintro ⟨%i, %Hin, HI⟩ #HPQ
  iexists i
  isplit; (· itrivial)
  iapply Iris.inv_iff $$ HI
  inext; imodintro
  isplit
  · iintro (⟨HP, Ho⟩ | Htok)
    · ileft
      isplitr [Ho]
      · icases HPQ with ⟨HPQm, _⟩
        iapply HPQm $$ HP
      · iassumption
    · iright; iassumption
  · iintro (⟨HQ, Ho⟩ | Htok)
    · ileft
      isplitr [Ho]
      · icases HPQ with ⟨_, HQPm⟩
        iapply HQPm $$ HQ
      · iassumption
    · iright; iassumption

/-- `na_invariants_fork.na_inv_alloc`.

```coq
Lemma na_inv_alloc p E N P : ▷ P ={E}=∗ na_inv p N P.
```

Same statement as upstream, but the backing atomic invariant is allocated at `nainvN`
instead of at `N`. Note that no mask side condition appears: `inv_alloc` needs none. -/
theorem naInv_alloc {p : NaInvPoolName} {E : CoPset} {N : Namespace} {P : IProp GF} :
    ⊢ ▷ P ={E}=∗ naInv p N P := by
  iintro HP
  imod (iOwn_unit (E := W.inv) (γ := p) (ε := (.valid ∅, .valid ∅))) with Hempty
  have Hupd : (.valid (∅ : CoPset), .valid (∅ : PosSet)) ~~>:
      fun y : NaInvF.ap (IProp GF) => ∃ i, y = (.valid ∅, .valid {i}) ∧ i ∈ (↑N : CoPset) :=
    .prod (P := (· = .valid ∅)) (.id rfl) (alloc_empty_updateP_strong' (fresh_name · N))
      (fun a b ha ⟨i, hb, hi⟩ => ⟨i, Prod.ext ha hb, hi⟩)
  imod iOwn_updateP Hupd $$ Hempty with ⟨%y, %Hy, Hown⟩
  obtain ⟨i, rfl, Hi⟩ := Hy
  unfold naInv
  imod Iris.inv_alloc nainvN E
    iprop( P ∗ iOwn (E := W.inv) p (.valid ∅, .valid {i}) ∨ naOwn p {i}) $$ [HP Hown]
    with HI
  · inext; ileft; isplitl [HP] <;> iassumption
  imodintro
  iexists i
  isplit
  · ipureintro; assumption
  · iassumption

/-- `na_invariants_fork.na_inv_acc`.

```coq
Lemma na_inv_acc p E F N P :
  ↑nainvN ⊆ E → ↑N ⊆ F →
  na_inv p N P -∗ na_own p F ={E}=∗ ▷ P ∗ na_own p (F∖↑N) ∗
                     (▷ P ∗ na_own p (F∖↑N) ={E}=∗ na_own p F).
```

**This is the one statement the fork changes.** The fancy-update mask `E` must contain
`↑nainvN` (the shared atomic-invariant namespace), not `↑N`; only the *token* mask `F` is
still constrained by `↑N ⊆ F`. -/
theorem naInv_acc {p : NaInvPoolName} {E F : CoPset} {N : Namespace} {P : IProp GF}
    (HNE : ↑nainvN ⊆ E) (HNF : ↑N ⊆ F) :
    ⊢ naInv p N P -∗ naOwn p F ={E}=∗
      ▷ P ∗ naOwn p (F \ ↑N) ∗ (▷ P ∗ naOwn p (F \ ↑N) ={E}=∗ naOwn p F) := by
  unfold naInv
  iintro #⟨%i, %Hin, Hinv⟩ Htoks
  have HNminusi : ↑N = {i} ∪ ((↑N : CoPset) \ {i}) := by
    refine (subset_union_diff ?_).symm
    intro x hx; rw [mem_singleton] at hx; exact hx ▸ Hin
  icases (na_own_union disjoint_diff_right).mp $$ [Htoks] with ⟨HtokN, HtokRest⟩
  · rw [subset_union_diff HNF]
    iassumption
  icases (na_own_union disjoint_diff_right).mp $$ [HtokN] with ⟨Htoki, HtokNdi⟩
  · rw [← HNminusi]; iassumption
  imod Iris.inv_acc HNE $$ Hinv with ⟨Hcontent, Hclose⟩
  icases Hcontent with (⟨HP, >Hdis⟩ | >Htoki2)
  · ihave Hreturn : ▷ (P ∗ iOwn (E := W.inv) p (.valid ∅, .valid {i}) ∨ naOwn p {i}) $$ [Htoki]
    · inext; iright; iassumption
    imod Hclose $$ Hreturn with _
    imodintro
    isplitl [HP]; iassumption
    isplitl [HtokRest]; iassumption
    iintro ⟨HPret, HtokFret⟩
    imod Iris.inv_acc HNE $$ Hinv with ⟨Hcontent2, Hclose2⟩
    icases Hcontent2 with (⟨_HPconflict, >Hdis2⟩ | >Htoki_back)
    · iexfalso
      ihave Hk := iOwn_op (E := W.inv) $$ [Hdis Hdis2]
      · isplitl [Hdis] <;> iassumption
      ihave Hk := iOwn_cmraValid $$ Hk
      icases internalCmraValid_discrete $$ Hk with %Hbad
      have Hk := DisjointLeibnizSet.valid_op_iff_disj.mp Hbad.2
      exact Hk i ⟨mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩ |>.elim
    · ihave Hreturn2 : ▷ (P ∗ iOwn (E := W.inv) p (.valid ∅, .valid {i}) ∨ naOwn p {i})
        $$ [HPret Hdis]
      · inext; ileft; isplitl [HPret] <;> iassumption
      imod Hclose2 $$ Hreturn2 with _
      imodintro
      ihave HtokN_new : naOwn p ((↑N : CoPset)) $$ [Htoki_back HtokNdi]
      · conv => rhs; rw [HNminusi]
        iapply (na_own_union disjoint_diff_right).mpr
        isplitl [Htoki_back]
        · iexact Htoki_back
        · iexact HtokNdi
      conv => rhs; rw [← subset_union_diff HNF]
      iapply (na_own_union disjoint_diff_right).mpr
      isplitl [HtokN_new]
      · iexact HtokN_new
      · iexact HtokFret
  · iexfalso
    ihave Hbad : ⌜({i} : CoPset) ## {i}⌝ $$ [Htoki Htoki2]
    · iapply na_own_disjoint $$ Htoki Htoki2
    icases Hbad with %Hbad
    exact Hbad i ⟨mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩ |>.elim

/-- `na_invariants_fork.into_inv_na`. -/
instance intoInv_naInv (p : NaInvPoolName) (N : Namespace) (P : IProp GF) :
    IntoInv (naInv p N P) N := {}

end NaInvariantsFork

end VerusBelt.Guarding.Internal
