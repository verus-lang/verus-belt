# Porting VerusBelt from Rocq/Iris to Lean/iris-lean

This directory holds the Lean 4 port of the VerusBelt Rocq development, built on
[iris-lean](https://github.com/leanprover-community/iris-lean).

## Build & check

Everything runs from `/local/home/trhance/verus-belt/lean_src`.

```sh
# Full build (takes the Lake lock — ONE at a time, coordinator only)
~/.elan/bin/lake build VerusBelt

# Type-check ONE file, lock-free, safe to run concurrently.
# Use this while iterating. Imported VerusBelt modules must already be
# `lake build`-ed by the coordinator.
./check.sh VerusBelt/Guarding/Guard.lean
```

`check.sh` exits 0 on success and prints Lean diagnostics otherwise. A `sorry`
produces a *warning*, not an error, so `check.sh` still exits 0 — grep the output
for `declaration uses 'sorry'` to see what is still open.

## Looking up the Rocq → Lean name for an Iris lemma

iris-lean annotates its declarations with `@[rocq_alias <coq_name>]`. The full
table (6291 entries) has been dumped here:

```sh
grep -P '^own_and\t'      porting_map.txt      # coq name -> lean name
grep -P '^cmra_transport_op\t' porting_ignores.txt  # deliberately not ported, + why
```

If a name is in neither file, search the source directly:

```sh
grep -rn 'theorem bigSepM_insert' .lake/packages/iris/Iris/Iris/
```

**Always look the name up before inventing one.** iris-lean is large and renames
aggressively (`own` → `iOwn`, `gset positive` → `PosSet`, `iRes_singleton` →
`iSingleton`, `uPred_ownM` → `UPred.ownM`, ...).

## File header boilerplate

Every module starts like this:

```lean
/-
Port of `src/guarding/<file>.v` from the VerusBelt Rocq development.
-/
module

public import Iris
public import VerusBelt.Guarding.Guard   -- whatever this file's `Require Import`s map to

@[expose] public section

namespace VerusBelt.Guarding

open Iris Iris.BI OFE

section Foo

variable {GF : BundledGFunctors}

local stepindex Nat      -- VerusBelt is ℕ-step-indexed throughout
local bi (IProp GF)      -- makes `⊢`, `∗`, `▷`, `iprop(...)` elaborate at `IProp GF`

...

end Foo

end VerusBelt.Guarding
```

- `module` / `public import` / `@[expose] public section` is iris-lean's module
  system discipline. Copy it; omitting `@[expose]` makes definitions opaque
  downstream and causes baffling errors.
- `local stepindex Nat` is required whenever you reason about concrete step
  indices (`▷^n`, `n - m`, `S n`). iris-lean's `UPred` is generic over an
  abstract `SIdx`; VerusBelt's proofs are ℕ-specific.

## ⚠️ READ FIRST: `|==> A ∗ B` parses as `(|==> A) ∗ B`

iris-lean's modality precedences are **inconsistent**, and this has already produced six
wrong statements in one file:

```lean
iprop(|==> A ∗ B)      -- parses as  (|==> A) ∗ B        ← SURPRISE
iprop(|={E}=> A ∗ B)   -- parses as  |={E}=> (A ∗ B)
iprop(C ==∗ A ∗ B)     -- parses as  C ==∗ (A ∗ B)
iprop(|==> ∃ x, A ∗ B) -- parses as  |==> (∃ x, A ∗ B)   ← fine, `∃` extends maximally
```

(All four verified with `set_option pp.parens true`.)

**Why**, so you can predict the rest: `∗` *produces* `term:35`, while `▷` and `|==>` each take
`term:40` — so they bind tighter than `∗` and stop before it. `|={E}=>` takes an *unannotated*
`term`, so it swallows the whole chain. And `P ={E}=∗ Q` is `syntax:25 term:26 … term:25`, so
`A ∗ B ={E}=∗ C ∗ D` parses exactly as in Rocq. Corollary: **`▷ A ∗ B` is `(▷ A) ∗ B`**, same
as Rocq — that one is safe.

(Note the docstring in iris-lean's `BI/Updates.lean` claiming "`P ={E}=∗ Q` is shorthand for
`|={E}=> P -∗ Q`" is **wrong**: the macro produces `P -∗ |={E}=> Q`, as in Rocq.)

**Always parenthesise a bare `|==>` body: write `|==> (A ∗ B)`.** A Rocq
`|==> A ∗ B` silently becomes a *strictly stronger* — and usually unprovable — Lean
statement, and nothing flags it: the file still type-checks, because the `sorry`ed proof
never tests it.

When you finish a file, sweep it:

```sh
grep -nE '\|==> ' YourFile.lean | grep -vE '\|==> \(|\|==> ∃'
```

Every hit must be a single conjunct. More generally: **when a modality or notation wraps
more than one connective, check the parse with `set_option pp.parens true` rather than
trusting it to match Rocq.**

## ⚠️ READ FIRST: two more silent fidelity traps

### Rocq's `*` is LEFT-associative; Lean's `×` is RIGHT-associative

```coq
Exc (bool * Z * S)          (* Rocq: Exc ((bool * Z) * S) *)
list (K * V * vco V)        (* Rocq: list ((K * V) * vco V) *)
```
```lean
Exc ((Bool × Int) × S)      -- correct
List ((K × V) × Vco V)      -- correct;  K × V × Vco V is WRONG
```

So projections are `e.1.1 : K`, `e.1.2 : V`, `e.2`. This only surfaces as a type error if
something downstream happens to project; a statement using the tuple opaquely will compile
while meaning something different.

### A `def` whose *type* omits a section type parameter silently drops it

```lean
variable {K V : Type} {GF} [DecidableEq V] [VCountingLogicG K V GF]
def vcEmpty (γ : Pos) (k : K) : IProp GF := …   -- V appears nowhere in the TYPE
-- elaborates as:  @vcEmpty : {K} → {GF} → Pos → K → IProp GF
--   no `V`, no `DecidableEq V`, no `VCountingLogicG` — AND NO ERROR.
```

This is a **silent fidelity bug**, not just an inconvenience: the definition is simply a
different, weaker thing than the Rocq original. Force the parameter in the *body*
(`Vco.VCnt (V := V) 0 none`), then pin it at **every** use site (`vcEmpty (V := V) γ k`) — the
same treatment `spSto` needs with `(P := P)`. The symptom of forgetting a use-site pin is
`typeclass instance problem is stuck: VCountingLogicG K ?m GF`.

**Check every `def` you write against the Rocq original's argument list**, not just its
conclusion.

## ⚠️ READ FIRST: `∪` at a concrete map type picks the WRONG `Union` instance

`GmapOf V = Std.ExtTreeMap SliceName V compare` carries `Std.ExtTreeMap.instUnionOfTransCmp`,
while any iris-lean lemma stated over an abstract `M` (`Lib.slice_empty_many`,
`slice_fill_many`, `LawfulPartialMap.get?_union`, …) uses `Iris.Std.PartialMap.instUnion`.
**They are not defeq** — `have h : a ∪ b = Iris.Std.PartialMap.union a b := rfl` fails.

The symptom is a `Type mismatch` on a `have` whose ascription looks *identical* to the
lemma's type in the pretty-printer. This is the same family as the `PosSet`-`Insert` clash
noted below, but strictly worse: a hard type error rather than a failed rewrite, and the error
message is actively misleading.

Fix: write the instance explicitly in the ascription —
`@Union.union (GmapOf Bool) Iris.Std.PartialMap.instUnion A B` — and restate `get?_union`
through a local wrapper declared over an abstract `M`, so `simp`/`rw` patterns match.

## Dictionary: Rocq Iris → iris-lean

| Rocq | iris-lean |
| --- | --- |
| `gFunctors`, `Σ` | `BundledGFunctors`, `GF` |
| `inG Σ A` | `[RFunctorContractive F] [ElemG GF F]`, resources are `F.ap (IProp GF)` |
| `iProp Σ` | `IProp GF` |
| `own γ a` | `iOwn γ a` |
| `uPred_ownM x` | `UPred.ownM x` |
| `invGS_gen hlc Σ` | `InvGS_gen hlc GF` |
| `gname` | `GName` |
| `positive` | `Pos` |
| `gset positive` | `PosSet` (`Std.ExtTreeSet Pos compare`) |
| `gmap K V` | `Std.ExtTreeMap K V compare`, generically `[LawfulFiniteMap M K]` |
| `gmultiset A` | `LeibnizMultiSet`, generically `[LawfulFiniteMultiSet MS A]` |
| `coPset` | `CoPset` |
| `✓ a` / `✓{n} a` | `✓ a` / `✓{n} a` (same notation) |
| `a ≼ b` (pure) | `a ≼ b` |
| `uPred_cmra_incl a b` (internal) | `internalCmraIncluded a b`, i.e. `iprop(a ≼ b)` |
| `✓ a` (internal, `uPred_cmra_valid`) | `internalCmraValid a`, i.e. `iprop(✓ a)` |
| `ownI i P`, `ownE E`, `ownD D`, `wsat` | same names, in `Iris` |
| `box`, `slice` | `Iris.box`, `Iris.slice` |
| `na_inv`, `na_own` | `Iris.NonAtomicInvariant.inv` / `.own` |
| `[∗ map] k ↦ v ∈ m, P` | `[∗map] k ↦ v ∈ m, P` (note: no space) |
| `≡{n}≡` | `≡{n}≡` |
| `Proper ((≡) ==> (≡)) f` | `instance : NonExpansive f` / `OFE.NonExpansive₂` |
| `Timeless`, `Persistent` | `BI.Timeless`, `BI.Persistent` |

### Two things that are genuinely different, not just renamed

1. **`UPred` bundles validity.** iris-lean's `UPred M` is
   `holds : (n : SI) → ValidAt M n → Prop` where `ValidAt M n` packages `x` with a
   proof of `✓{n} x`. Rocq's `uPred_holds P n x` takes the validity as a separate
   side condition. Raw model-level proofs (`uPred.unseal` in Rocq) therefore need
   real adaptation, not transcription.

2. **iris-lean is ORA-based.** Monotonicity uses the *ordered* relation `≼ₒ{n}`
   (`OrderN`), not plain `≼{n}` (`IncludedN`). `UPred.mono` wants `≼ₒ{n}`. Bridge
   with `IncOrd.inc_ord` / `OrdInc.ord_inc` and the `[OrdIncN A]`, `[OrdInc A]`,
   `[IsTotal A]` instance arguments — see how `Iris.iOwn_and` is stated.

## Proof mode cheat sheet

iris-lean's proof mode is `i`-prefixed and *not* string-based:

| Rocq | iris-lean |
| --- | --- |
| `iIntros "H1 H2"` | `iintro H1 H2` |
| `iIntros (x) "H"` | `iintro %x H` (`%` = pure/Coq-level binder) |
| `iIntros "[H1 H2]"` | `iintro ⟨H1, H2⟩` |
| `iIntros "#H"` | `iintro #H` (persistent) |
| `iDestruct (lem with "H") as "[A B]"` | `icases lem $$ H with ⟨A, B⟩` |
| `iDestruct "H" as (x) "H2"` | `icases H with ⟨%x, H2⟩` |
| `iApply lem` | `iapply lem` |
| `iApply ("H" with "H2")` | `iapply H $$ H2` |
| `iExact "H"` / `iAssumption` | `iexact H` / `iassumption` |
| `iSplitL "H1"` / `iSplitR "H1"` | `isplitl [H1]` / `isplitr [H1]` |
| `iSplit` | `isplit` |
| `iFrame "H"` | `iframe H` |
| `iExists x` | `iexists x` |
| `iMod lem as "H"` | `imod lem with H` |
| `iModIntro` | `imodintro` |
| `iNext` | `inext` |
| `iPureIntro` | `ipureintro` |
| `iAssert P with "[H]" as "X"` | `ihave X : P $$ [H]` |
| `iDestruct (lem with "H") as "%x"` | `icases lem $$ H with %x` |
| `iExFalso` | `iexfalso` |
| `iClear "H"` | `iclear H` |
| `iLeft` / `iRight` | `ileft` / `iright` |
| `done` / `trivial` in proof mode | `itrivial` |
| `iRewrite` | `internalEq.rewrite` (as a lemma) |
| `iSimpl` | `isimp only [...]` |
| `iSpecialize ("H" with "H2")` | `ihave H := H $$ H2` |

`$$` applies an iris lemma/hypothesis to proof-mode hypotheses; `%x` passes a
pure/Lean-level argument; `[H1 H2]` groups hypotheses to consume. Read existing
proofs in `.lake/packages/iris/Iris/Iris/Instances/Lib/` — especially
`WSat.lean`, `Invariants.lean`, `Boxes.lean`, `FUpd.lean` — they are the best
available style reference and cover almost every tactic you will need.

Pure Lean steps (`simp`, `rcases`, `obtain`, `exact`, `omega`) are freely
interleaved; the proof-mode goal is an ordinary Lean goal.

## Porting conventions for this project

- **One Lean module per Rocq file**, named in `UpperCamelCase`:
  `src/guarding/own_and_own_sep.v` → `VerusBelt/Guarding/OwnAndOwnSep.lean`.
- **Names:** keep the Rocq name, converted to iris-lean style
  (`lowerCamelCase` for defs, `snake_case` suffixes kept for theorem names as
  iris-lean does, e.g. `lfguards_and`). Put the original Rocq name in the
  docstring so the two developments can be cross-referenced. If iris-lean already
  has the result, **do not re-prove it** — re-export it with a docstring giving
  the correspondence (see `VerusBelt/Guarding/OwnAnd.lean` for the pattern).
- **Statements come first and must be faithful.** Getting the *statement* right,
  in idiomatic iris-lean (type classes rather than `Context`, bundled
  non-expansiveness, `≼ₒ` where iris-lean uses `≼ₒ`), matters more than closing
  the proof.
- **Open proofs:** if a proof does not close, write
  ```lean
  theorem foo : ... := by
    -- PORT-TODO(own_and_own_sep.v:364): needs `cmra_extend` at bundled validity
    sorry
  ```
  Always `sorry` with a `PORT-TODO` comment naming the Rocq source location and
  what is blocking. Never fake a proof by weakening the statement — a weakened
  statement is worse than a `sorry`, because it silently breaks downstream files.
- **Rocq `Local` / unnamed helper lemmas** may be restructured, merged, or
  dropped if Lean's library makes them unnecessary. Public lemmas may not.
- The file must **type-check** (`./check.sh <file>` exits 0) when you are done,
  `sorry`s included.

## Discovered gotchas (append findings here as you hit them)

- **`NonExpansive₂.ne` / `NonExpansive₃.ne` take strict-implicit step/argument
  binders.** Writing `ne h1 h2` silently binds `n` to `h1`. Write
  `ne _ _ _ h1 _ _ h2` (and `ne _ _ _ h1 _ _ h2 _ _ h3` for `₃`).
- **There is no `solve_proper`.** Non-expansiveness is proved by explicit
  composition. Working example, `lguardsWith_ne` in `VerusBelt/Guarding/Guard.lean`:
  ```lean
  instance : NonExpansive₃ (fun P Q X => lguardsWith P Q X n) where
    ne _ _ _ hP _ _ hQ _ _ hX :=
      forall_ne fun _ =>
        wand_ne.ne (sep_ne.ne hP (wand_ne.ne hP (sep_ne.ne hX .rfl)))
          ((laterN_ne n).ne (except0_ne.ne (sep_ne.ne hQ (wand_ne.ne hQ (sep_ne.ne hX .rfl)))))
  ```
  The pieces: `sep_ne.ne`, `wand_ne.ne`, `and_ne.ne`, `or_ne.ne` (`NonExpansive₂`);
  `forall_ne`/`exists_ne` (take `fun a => ...`); `(laterN_ne n).ne`, `except0_ne.ne`,
  `later_ne.ne`, `persistently_ne.ne`, `intuitionistically_ne.ne` (`NonExpansive`);
  `.rfl` for an unchanged argument.
- **`▷^n P` is written `▷^[n] P`** in iris-lean (`BIBase.laterN`).
- **Big-op lemma namespaces.** `[∗set]` lemmas are in `Iris.BI.BigSepS`,
  `[∗map]` in `Iris.BI.BigSepM`, `[∗list]` in `Iris.BI.BigSepL`. You must
  `open Iris.BI.BigSepS` etc. — `open Iris.BI` alone is not enough.
- **`PosSet` has two competing `Insert` instances** (`Std.LawfulSet.instInsert`,
  which is `{x} ∪ s`, and `Std.ExtTreeSet.instInsertOfTransCmp`). They are not
  defeq-visible to the elaborator, so `bigSepS_insert` will not unify against a
  goal stated with `insert i X`. Prefer stating things with `{i} ∪ X` — which is
  also what the Rocq source writes (`{[i]} ∪ X`) — and prove them from
  `bigSepS_union` + `bigSepS_singleton` via `sep_congr_left`.
- **Set disjointness:** `Std.LawfulSet.disjoint_singleton_left : {x} ## s ↔ x ∉ s`,
  `disjoint_comm`, `disjoint_symm`, `disjoint_empty_left/right`. `X ## Y` unfolds
  to `∀ x, ¬(x ∈ X ∧ x ∈ Y)` — note the *conjunction*, not two arguments.
- **Congruence for `⊣⊢`:** `sep_congr`, `sep_congr_left`, `sep_congr_right`
  (as opposed to `sep_mono`, `sep_mono_left`, `sep_mono_right` for `⊢`).
- **Applying a library lemma to a `def`-wrapped body** (e.g. `storageBulkInv` is a
  `def` around `[∗set] ...`) often fails to unify. `unfold` the def first, or pass
  `(PROP := IProp GF)` and the motive explicitly.
- **iris-lean already ports `guarding/own_and.v`.** See
  `VerusBelt/Guarding/OwnAnd.lean`. `project` is `Iris.iResProject`;
  `iRes_singleton` is `Iris.iSingleton`. The `iResProject_*` family lives at the
  end of `Instances/IProp/Instance.lean` (`section own_forall`).
- **iris-lean's `Lib/*` files are NOT sealed.** They sit under
  `@[expose] public section`, so definition bodies, the raw ghost resources, and
  the upstream proof scripts are all available. Forking an iris-lean library file
  (as `NaInvariantsFork.lean` forks `NaInvariants.lean`) needs nothing hidden —
  you can usually lift the upstream proof almost verbatim.
- **Namespaces live at the root, not under `Iris`.** `Iris/Std/Namespaces.lean`
  defines `Namespace := List Pos`, `nroot`, `ndot` and infix `.@` top-level, so
  Rocq's `nroot .@ "x"` ports *verbatim*. `↑N : CoPset` is `nclose` via `CoeOut`.
  `fresh_inv_name` → `fresh_name : (E : S) → (N : Namespace) → ∃ i, i ∉ E ∧ i ∈ ↑N`.
- **Do not `open Iris.NonAtomicInvariant`** — its `inv` collides with `Iris.inv`.
  Qualify instead (`Iris.inv`, `Iris.NonAtomicInvariant.own`).
- **`union_difference_L` → `Std.LawfulSet.subset_union_diff`, with the orientation
  reversed**: it reads `E2 ⊆ E1 → E2 ∪ (E1 \ E2) = E1`, so use `rw [← subset_union_diff h]`
  where Rocq writes `rewrite (union_difference_L ...)`. Also `disjoint_diff_right`,
  `mem_singleton`.
- **`GSet`/`CoPsetDisj` resources:** `ε` and `GSet ∅` are both `.valid ∅`;
  `GSet {[i]}` is `.valid {i}`. `gset_disj_valid_op` →
  `DisjointLeibnizSet.valid_op_iff_disj`; `coPset_disj_valid_op` → `valid_op_iff_disj`;
  `gset_disj_alloc_empty_updateP_strong'` → `alloc_empty_updateP_strong'`;
  `own_updateP` → `iOwn_updateP`; `own_unit` → `iOwn_unit`; `prod_updateP'` →
  `ORA.Updates.prod` (takes an extra explicit combining function).
- **`local stepindex Nat` works inside a `section`**, not only at file level.
- **Two proof-mode idioms not in the cheat sheet:** `icases H with (⟨A, >B⟩ | >C)` —
  a `>` prefix is Rocq's timeless-strip (`iDestruct "... >H"` / `iNext` under a
  modality). And `ihave X : P $$ [H1 H2]` opens the side goal for `P` *first*, then
  continues with `X` in scope.
- **`check.sh` must stay in sync with `lakefile.toml`'s `[leanOptions]`.** The
  project builds with `autoImplicit = false` and `relaxedAutoImplicit = false`.
  check.sh passes the matching `-D` flags; if you add a Lean option to the
  lakefile, add it to check.sh too, or files will pass check.sh and fail
  `lake build`. The usual symptom of the mismatch is an identifier you expected
  Lean to bind for you — e.g. `[InvGS_gen hlc GF]` without a preceding
  `{hlc : HasLC}` — being accepted locally and rejected by the build.
- **Keep files warning-clean too.** `warning: automatically included section
  variable(s) unused in theorem ...` means a `variable` is being dragged into a
  theorem that does not need it; fix with `omit [...] in theorem ...` or by
  restructuring the `variable` lines.

## Model-level (`uPred.unseal`-style) proofs — hard-won facts

From the `factoring_upred.v` port (`VerusBelt/Guarding/Internal/FactoringUPred.lean`,
which closed all three public lemmas with no `sorry`). Read that file before
attempting any other raw-model proof.

- **`intro`/`obtain`/anonymous constructors see through the `BIBase` projections.**
  On a goal `A ⊢ B` at `UPred M`: `intro n x0 h` works directly;
  `obtain ⟨x1, x2, hsum, t1, t2⟩ := h` destructs a `sep`; `exact ⟨x, z, hord, hP, hQ⟩`
  closes a `sep` goal. No `unfold`/`simp only [UPred.sep]` needed.
- **iris-lean's `UPred.sep` is an *ordered* decomposition, and this makes life easier.**
  `(P ∗ Q).holds n x := ∃ x1 x2, x1 • x2 ≼ₒ{n} x.val ∧ P n ⟨x1,_⟩ ∧ Q n ⟨x2,_⟩` —
  **not** Rocq's `x ≡{n}≡ x1 ⋅ x2`. Consequence: Rocq proofs that invoke
  `cmra_extend` to rebuild an exact decomposition at a lower index do not need it
  at all in Lean; you just weaken the order along `hsum.le`. Conversely, because
  `x0` may sit *strictly above* `x1 • x2`, Rocq steps of the form "`P` holds at
  `x0` because `x0 ≡ x1 ⋅ x2`" must be rerouted through `x2 ≼ₒ x1 • x2`, which is
  where the `[IncOrd M]` hypothesis comes from.
- **`UPred.wand` holds-form:**
  `∀ n' x', n' ≤ n → (H : ✓{n'} (x.val • x')) → P n' ⟨x', validN_op_right H⟩ → Q n' ⟨x • x', H⟩`.
  Apply a wand hypothesis as `t1 n x2 (Nat.le_refl n) hv12 t2`; discharge a wand
  goal with `intro n' x' hn' H huh`. Validity arguments line up by **definitional
  proof irrelevance** — never transport them; just name `hv12` once and reuse it.
- **`ValidAt` coercions are defeq-transparent.** `x.le h`, `(x.le h1).le h2` and `x`
  are interchangeable (`ValidAt.le_rfl`, `ValidAt.le_val` are both `rfl`). Let
  unification fill `ValidAt` arguments in.
- **`UPred.mono` is the workhorse for index arithmetic:**
  `P.mono hP (ordN_refl _) (by omega)`. Use it rather than fighting `Nat.sub` defeq —
  `(n+1) - (m+1)` is **not** defeq to `n - m` (Lean's `Nat.sub` recurses on the
  second argument), so `exact hP` fails where `P.mono hP (ordN_refl _) (by omega)` works.
- **`▷ False` is resource-independent:** `(▷ False).holds n x` reduces to
  `∀ m, m < n → False`, with no occurrence of `x`. So an `except0`'s left disjunct
  transfers between *different* resources by `exact Or.inl hlf`. No need for Rocq's
  `destruct n; try contradiction` dance. (`◇ P` is literally `iprop(▷ False ∨ P)`,
  so `◇` destructs with plain `rcases h with hlf | h`.)
- **There is no `laterN` model lemma in iris-lean.** `BI/DerivedLawsLater.lean` has
  only `laterN_0/1/succ_left/succ_right/add/le/mono/ne/intro`. Use
  `VerusBelt.Guarding.Internal.laterN_holds_iff` (new, in `FactoringUPred.lean`) — it
  merges Rocq's `uPred_holds_later_m`, `_m2` and `_m3`. Do not reprove it.
- **Instance hypotheses Rocq gets for free.** Raw-model lemmas typically need
  `[IncOrd M]` (every element `Increasing`, i.e. `≼ → ≼ₒ`; this is the affineness
  `iProp Σ` has silently) and `[OrdIncN M]` (`≼ₒ{n} → ≼{n}`, needed to "subtract" a
  resource and get an explicit remainder). **`IncOrd (IResUR GF)` is an instance**
  (`Iris.instIncOrdIResUR`); **`OrdIncN (IResUR GF)` is NOT** — it is per-functor-list,
  so carry it as a hypothesis.

### Model-level name corrections (all under `open Iris Iris.BI OFE ORA`)

| Rocq | iris-lean |
| --- | --- |
| `uPred_mono` | `UPred.mono` (ORA order `≼ₒ{n}`); `UPred.mono_unpacked` unbundled |
| `includedN` | `IncludedN`; `x ≼{n} y := ∃ z, y ≡{n}≡ x • z` (witness on **`y`**) |
| `cmra_comm` / `cmra_assoc` at an index | `op_commN` / `op_assocN` |
| op monotonicity | `op_monoN_left_ord`, `op_monoN_right_ord`, `op_monoN_ord` |
| `cmra_validN_le` | `validN_of_le` |
| `✓{n} y → ✓{n} x` from an order | `validN_of_ordN`; also `validN_op_left` / `validN_op_right` |
| `dist_le` | `OFE.Dist.le` / `OrderN.le` (`le` proof first, but dot-notation works: `hsum.le hn'`) |
| `ucmra_unit_left_id` | `unit_left_id` — a real `Eq`, not `≡`; for an order use `unit_left_id.dist.to_ordN` |
| `ε ≼ x`, climbing an op | `ordN_op_left n x y` (`x ≼ₒ{n} x • y`, needs `[Increasing y]`), `ordN_op_right n x y` (needs `[Increasing x]`); `instIncreasingOfIncOrd` gets `Increasing` from `[IncOrd M]` |
| `setoid_rewrite` into an order | `ordN_of_dist_of_ordN`, `ordN_of_ordN_of_dist`, `ordN_iff_left`, `ordN_iff_right` |

**Best trick for porting Rocq `setoid_rewrite` + `cmra_assoc` + `cmra_comm` blobs:**
there are `Trans` instances mixing `≼ₒ{n}` and `≡{n}≡`, so `calc` chains that
alternate order and distance steps just work:

```lean
calc x2 ≼ₒ{n'} x1 • x2 := ordN_op_right n' x1 x2
  _ ≡{n'}≡ x • z := hz.le hn'
  _ ≡{n'}≡ z • x := op_commN
  _ ≼ₒ{n'} z • x' := op_monoN_right_ord z huh
```

## Building a camera (CMRA/UCMRA/ORA) — the recipe

From the `inved.v` port (`VerusBelt/Guarding/Internal/Inved.lean`, all 16 declarations
closed with no `sorry`). Read that file before building any other camera.

**iris-lean's OFE is Leibniz — there is no setoid `≡`.** `OFE.eq_dist' : x = y ↔ ∀ n, dist n x y`.
Every Rocq `Equiv` / `Equivalence` / `Proper ((≡) ==> _)` obligation either vanishes
or becomes `congrArg`; the upstream `#rocq_ignore`s say exactly this ("OFE is Leibniz;
use equality"). Any Rocq file whose bulk is `setoid_rewrite`/properness plumbing
shrinks dramatically.

For a **discrete** carrier `T` (there is no `discreteR`/`discreteO`):

```lean
instance : COFE T := COFE.ofDiscrete _          -- Rocq's discreteO; registers OFE + IsCOFE
instance : OFE.Discrete T := ⟨fun h => h⟩       -- dist is literally Eq
@[instance_reducible] def cmraData : CMRAData T where ...
instance : CMRA T := ORA.ofCMRAData cmraData    -- installs extension inclusion as the ORA order
@[instance_reducible] def ucmraData : UCMRAData T where ...
instance : UCMRA T := UORA.ofUCMRAData ucmraData
instance : ORA.Discrete T where discrete_valid := id; discrete_ord h := h
```

Discrete-carrier boilerplate for `CMRAData`'s mixin fields (copy verbatim):

```lean
op_ne.ne _ _ _ h := by rw [(h : _ = _)]
pcore_ne h hcx    := ⟨_, (h : _ = _) ▸ hcx, .rfl⟩
validN_ne h hv    := (h : _ = _) ▸ hv
valid_iff_validN  := (forall_const _).symm
validN_lt h _     := h
extend _ h        := ⟨_, _, h, .rfl, .rfl⟩
```

Note `op_ne` is a *nested* field, set with dot-notation (`op_ne.ne`). Worked models
in iris-lean: `Algebra/LeibnizMultiSet.lean`, `Algebra/Mra.lean`, `Algebra/Excl.lean`.
`CMRA.ofDiscrete` / `ORA.ofDiscreteORAData` also exist but take the operations
positionally; `CMRAData` + `ofCMRAData` is nicer because the fields are named.

### Gotchas when building a camera

- **`CMRAData.pcore_op_mono` is NOT Rocq's `ra_pcore_mono`.** iris-lean wants the
  *frame* form `pcore x = some cx → ∀ y, ∃ cy, pcore (x • y) = some (cx • cy)`.
  `CMRAData.pcore_op_mono_of_pcore_mono` (and `..._of_core_mono` for total cores)
  converts from the Rocq `≼`-form — but they take `[HasOp α] [HasPCore α]` as
  instances, so they are unusable *inside* the very `CMRAData` that creates those
  instances. Either prove the frame form directly (usually easy), or prove the
  `≼`-form standalone and inline the two-line conversion.
- **Some Rocq `RAMixin`/`UcmraMixin` fields have moved into the operation classes:**
  `HasOp α` carries `assoc` and `comm`; `HasPCore α` carries `pcore_idem`;
  `HasValidN α` carries `validN_lt`; `HasOrder`/`HasOrderN` carry
  `ord_trans`/`ordN_lt`/`ordN_trans`. So a bare `instance : HasOp T` already makes
  `•` and `≼` usable — handy for porting lemmas Rocq states *before* its RA mixin.
  **To avoid a `HasOp` diamond, have the camera reuse it:**
  `def cmraData : CMRAData T where toHasOp := instHasOp; ...` (setting a flattened
  parent by name in structure-instance notation works, and keeps `•`-lemmas `rfl`
  under both instance paths). Same trick for `toHasUnit := instHasUnit` in `UCMRAData`.
- **Rocq's `RAMixin` record has no Lean counterpart** (`#rocq_ignore RAMixin`). If a
  Rocq file abstracts over `RAMixin P`, either require `[CMRA P] [ORA.Discrete P]`
  or spell the laws out; there is no record to port.
- `UORA.ofUCMRAData` wants the same three laws as Rocq's `UcmraMixin`
  (`unit_valid`, `unit_left_id`, `pcore_unit`) but additionally derives `OrderRefl`
  via `IncOrd.inc_ord`, so its argument must be a `CMRA`, not a bare `ORA`.
- **`•` is overloaded with Lean core's `HSMul`.** `(.Inved a : T) • .Nah` fails with
  "Ambiguous term" / "expected type of `.Nah` could not be determined", because the
  `HSMul` reading leaves the RHS type a metavariable. Ascribe both sides, or write
  the constructors unqualified: `(Inved a : T) • (Nah : T)`. Dotted-ident notation
  on the right of `•` essentially never elaborates.
- **`omit [...] in` must come BEFORE the docstring.** `/-- doc -/` then
  `omit ... in theorem ...` is a parse error. Correct order:
  ```lean
  omit [HasOp P] in
  /-- doc -/
  theorem foo ...
  ```
  And you cannot `omit` an instance that a *later* section variable's type mentions —
  the symptom is a confusing "failed to synthesize instance" at the use site.
- Misc: `ORA.inc_op_left x y : x ≼ x • y`, `ORA.inc_op_right`,
  `Included x y := ∃ z, y = x • z` (Leibniz `=`, not `≡`), `IsTotal.total`,
  `OFE.Discrete.discrete : x ≡{n}≡ y → x = y`. `OFE.ofDiscrete` / `COFE.ofDiscrete`
  are `@[reducible] def`s, not instances — you must write
  `instance : COFE T := COFE.ofDiscrete _`.

## Checking your work

**`./check.sh F | head` always reports exit code 0** — the pipe masks it. Use:

```sh
./check.sh VerusBelt/Foo.lean > /tmp/out 2>&1; echo "exit=$?"; cat /tmp/out
```

## `own`-construction internals, `IResUR`, finiteness

From the `wsat_util.v` port (`VerusBelt/Guarding/Internal/WSatUtil.lean`, all 8
declarations closed with no `sorry`). `Instances/IProp/Instance.lean` is the Rosetta
stone for any `own_*` port — read it before starting one.

- `own.iRes_singleton γ a` → `Iris.iSingleton F γ a` — **takes the functor `F`
  explicitly**, not just `γ` and `a`.
- Rocq's `own_updateP2` is already upstream as **`Iris.singleton_updateP`**. It is
  unaliased, so it does NOT appear in `porting_map.txt`; worse,
  `grep -P '^singleton_updateP\t'` finds `Iris.Heap.singleton_updateP`, a *different*
  lemma. Watch for that collision.
- `cmra_transport inG_prf` → `ElemG.bundle` / `ElemG.unbundle`;
  `valN_transport` → `Iris.ElemG.bundle_validN`.
- `inG_id j` → `ElemG.τ GF G` (a `GType = Nat`);
  `inG_unfold` / `inG_fold` → `IProp.unfoldi` / `IProp.foldi`.
- Further undocumented helpers in that file, worth knowing before you reprove
  anything: `iResUR_op_eval`, `iSingleton_free_at_ne`, `iSingleton_ne_eq_unit`,
  `iSingleton_op_alter`, `validN_iSingleton`, `validN_of_iSingleton`,
  `validN_iSingleton_op`, `iSingleton_op_validN_free/_notfree`,
  `iSingleton_op_validN_at_γ`, `IProp.unfoldi_bundle_validN`, `extract_frame_validN`.

### `IResUR` / `GenMap`

- `IResUR GF = (τ : GType) → GenMap ((GF τ).F (IPre GF) (IPre GF))`, and
  `GName = GType = Nat`.
- `GenMap β = { car : Nat → Option β, bound : ∃ N, ∀ k, N ≤ k → car k = none }`.
  **`.bound` replaces stdpp's `dom_finite`/`gmap_finite`** — it is how you obtain a
  finite covering list for a frame's domain (`γ :: List.range N`).
- `✓{n} (r : IResUR GF)` is proved pointwise: `intro τ γ`, then
  `Hv τ γ : ✓{n} ((r τ).car γ)`. Unfold option validity/op with
  `simp only [op, optionOp, ValidN, optionValidN]` — these names are **bare in
  `Iris`**, not `CMRA.op` / `CMRA.ValidN`.
- `⋅?` → `•?` (`Iris.op?`, exported from `Op`; `Iris.CMRA.op?` does not exist).
  `simp only [op?]` reduces `x •? none` / `x •? some m`.

### `Pos` is not `Nat`

`Pos` is a genuine binary-positive inductive. `Pos.toNat` (`CoeOut Pos Nat`),
`Pos.ofNat`, `Pos.toNat_ofNat : (ofNat n).toNat = n + 1`, `Pos.Pos_toNat_inj`,
`Pos.Pos_toNat_pos`, `instance : InfiniteType Pos`. **Any Rocq lemma that exploits
`gname = positive` to identify an invariant index with a ghost name needs an explicit
transfer in Lean** (invariant indices are `Pos`, ghost names are `Nat`).

### Finiteness / infiniteness

- `set_infinite X` → `Iris.Std.LawfulSet.setInfinite X : ∀ xs : List A, ∃ x ∈ X, x ∉ xs`;
  `setFinite X := ∃ xs, ∀ x ∈ X, x ∈ xs`.
- `Iris.Std.FiniteSet.is_finite` / `.toList` / `.mem_toList` give a covering list for
  any `LawfulFiniteSet` (so `PosSet` is always finite). **`mem_toList` is ambiguous**
  between `FiniteSet.mem_toList` and `LawfulFiniteSet.mem_toList` — qualify it.
- `pred_infinite` → `PredInfinite` (`Iris/Std/Infinite.lean`). **`pred_finite` has no
  counterpart** — define it yourself.
- `dom I` → `Iris.Std.FiniteMap.dom_set I : PosSet` (namespace **`FiniteMap`**, not
  `PartialMap`/`LawfulPartialMap`), with
  `LawfulFiniteMap.mem_dom_set : k ∈ dom_set m ↔ (get? m k).isSome`.

### wsat specifics

- `own_unit … disabled_name` → `imod ownD_empty with HD` then a bare `unfold ownD`
  (the `unfold` reaches *into* the proof-mode hypothesis context; upstream `ownI_alloc`
  relies on this). Do **not** try `iOwn_unit (ε := DisjointLeibnizSet.valid ∅)` —
  there is no `IsUnit (valid ∅)` instance, only `IsUnit (UORA.unit)`, so `iOwn_unit`
  must be called with `(ε := UORA.unit)`.
- `gmap_view_alloc _ i DfracDiscarded (to_agree _)` →
  `Iris.HeapView.update_one_alloc Hfresh DFrac.valid_discard (fun _ => ⟨⟩)` under
  `imod iOwn_update (E := W.inv) … $$ Hown`. The freshness side goal closes with
  `simpa [LawfulPartialMap.get?_map]`. **The `(E := W.inv)` ascription is required** —
  upstream carries a `-- FIXME: removing E causes a PM error` comment.
- `rewrite !fmap_insert` → `simp only [liftInv, map_insert]`.
- Useful open list for wsat work: `open Iris.Std.PartialMap Iris.Std.LawfulPartialMap
  Iris.Std.FiniteMap Iris.Std.LawfulFiniteMap Iris.BI.BigSepM Iris.HeapView Iris.DFrac`.

### More tactic gotchas

- **`by_contra` does not exist.** Use `Classical.byContradiction (fun h => …)` or
  `Nat.lt_of_not_le`.
- `simp` will not prove `x ∈ x :: l`; use `List.mem_cons.mpr (Or.inl rfl)`.
- A proof-mode goal of shape `⌜φ⌝ ∗ A ∗ B` takes a plain `isplit` for the pure
  conjunct, then `ipureintro`.
- Implicit functor arguments occurring only in a lemma's *conclusion* must be pinned
  at the call site: `updates_inf_1 (G := G) …`.

## BI algebra instead of proof mode

From the `factoring_props.v` port (`VerusBelt/Guarding/FactoringProps.lean`, all 12
declarations closed with no `sorry` and **no proof mode at all**). Worth imitating:
for wand/sep/later rearrangement, plain BI lemma composition is usually shorter and
more robust than `iintro`/`icases` scripts.

- `BIAffine (UPred M)` is an instance given `[IncOrd M]`
  (`Instances/UPred/Instance.lean:494`), so `BIAffine (IProp GF)` is automatic and the
  `Affine`/`Absorbing` side conditions on `sep_elim_left`, `sep_elim_right`,
  `true_emp`, `persistent_and_sep` all discharge themselves at `IProp GF`.
- `BI.persistent_entails_right (h : P ⊢ Q) [Persistent Q] : P ⊢ Q ∗ P` (and
  `_left`) is the Lean idiom for Rocq's `iAssert (□R) as "#R"`. With
  `persistent_sep_dup` it replaces `#`-intro patterns entirely.
- The working vocabulary: `wand_elim_left`, `wand_mono_right`, `sep_mono_left/right`,
  `sep_assoc`, `sep_comm`, `sep_sep_sep_comm`, `except0_sep`, `(laterN_sep n)`,
  `laterN_mono n`, `except0_mono`, `intuitionistically_sep`, `intuitionistically_emp`,
  `intuitionistic_intuitionistically_alias` (`□P ⊣⊢ P` for `[Persistent P] [Affine P]`).
- `unit` needs `open ORA` (it is `HasUnit.unit`). `UPred.ownM_unit_emp : ownM unit ⊣⊢ emp`
  is literally `.rfl` and is usually handier than `UPred.ownM_unit` (`P ⊢ □ ownM unit`).
- **`calc` indentation trap:** `:= calc` at the end of a signature line, with the first
  step's relation on a deeper-indented continuation, makes Lean parse the *next*
  `_ ⊣⊢ …` step as an argument to the previous step's proof term ("Function expected
  at … applied to the argument `_`"). For long `iprop(...)` chains prefer a `by` block
  of `refine h.trans ?_` steps — shorter, and it never restates the propositions.
- `Iris.iOwn` is `@[irreducible]`, but `unfold Iris.iOwn` works fine (upstream
  `iOwn_op` does exactly that) and reduces to `UPred.ownM (iSingleton F γ a)`. Rocq's
  `own.own_eq` / `own.own_def` rewrites all become that one `unfold`.

### `≡` on propositions is `=`

`class OFE α extends HasDistᵢ SI α where eq_dist' : x = y ↔ ∀ n, dist n x y` — there is
**no `Equiv` field**. OFE equivalence *is* Leibniz equality by construction, and
`UPred`'s instance proves `eq_dist'` by `ext`. So a Rocq `P ≡ Q` between `iProp Σ`
terms ports to `P = Q`. Bridge with `BIBase.BiEntails.to_eq : (P ⊣⊢ Q) → P = Q` and
`.of_eq`. This is also the *usable* form: `obtain ⟨x, Q, rfl⟩ := point` substitutes
directly.

Corollary: every Rocq `Proper ((≡) ==> _)` instance for a `Prop`-valued predicate on
`iProp` is **vacuous** in Lean. Do not write a vacuous instance — either restate it
with `⊣⊢` so it has content, or drop it with a comment. Before porting any `_proper`,
check whether upstream already dismissed it:
`grep 'OFE is Leibniz' porting_ignores.txt`.

### Set induction

`Iris.Std.FiniteSet.set_ind` is the `set_ind_L` analogue, generic over
`[LawfulFiniteSet S A]`:
`(hemp : P ∅) → (hadd : ∀ x X, x ∉ X → P X → P (insert x X)) → ∀ X, P X`.
Use `induction X using Iris.Std.FiniteSet.set_ind`. **Stating your lemma generically in
`S` rather than at `PosSet` avoids the `insert`-instance clash** noted above, so
`bigSepS_insert ha` unifies directly. Also `Std.LawfulSet.mem_insert`, `insert_union`.

## `auth` / `View`

From the `auth_frag_util.v` port (`VerusBelt/Guarding/Internal/AuthFragUtil.lean`, all 13
declarations closed with no `sorry`).

| Rocq | iris-lean |
| --- | --- |
| `auth C` / `authUR C` (type) | `Iris.Auth C` = `View (AuthViewRel (A := C))` |
| `authUR C` as a functor, for `inG` | `Iris.Auth.AuthRF (constOF C)` — **not** `AuthURF`: same `.ap`, but `AuthURF` is only a `URFunctor` and `ElemG` demands `RFunctorContractive` |
| `● a`, `◯ b`, `●{dq} a` | same notation; `Iris.Auth.auth` / `Iris.Auth.frag` (needs `open Iris.Auth`) |
| `●V b`, `◯V b` | `View.Auth` / `View.Frag` (notation at `Iris` top level); `Auth.frag = View.Frag` definitionally |
| `View x y` | `View.mk x y`, fields `auth : Option (DFrac × Agree A)` and `frag : B` |
| `view_auth_proj` / `view_frag_proj` | `View.auth` / `View.frag` (structure projections) |
| `auth_view_rel_raw` / `auth_view_rel` | `Iris.AuthViewRel` / `instViewRel_authViewRel` |
| `auth_both_valid_discrete` | `Iris.Auth.auth_both_valid_discrete` (needs `[ORA.Discrete A] [OrdInc A]`) |
| `auth_frag_op` | `Iris.Auth.frag_op : ◯ (b1 • b2) = ◯ b1 • ◯ b2` |
| `auth_both_valid_2` | `Iris.Auth.auth_both_valid_2` |
| `cmra_discrete_total_update(P)` | `Iris.Update.discrete_total` / `Iris.UpdateP.discrete_total` (iff-lemmas — use `.mpr`) |
| `own_update`/`own_updateP`/`own_op`/`own_valid` | `iOwn_update`/`iOwn_updateP`/`iOwn_op`/`iOwn_cmraValid` |
| `dfrac_valid_own_l` | `Iris.DFrac.valid_own_op : ✓ (own q • dq) → q.val < 1` |

Translating Rocq's `inG Σ (authUR C)`:

```lean
variable {C : Type} [UORA C] [IsInc C] [ORA.Discrete C]
variable {GF : BundledGFunctors} [ElemG GF (AuthCF C)]
-- where  abbrev AuthCF (C : Type) [UORA C] : COFE.OFunctorPre := Iris.Auth.AuthRF (constOF C)
```

`iOwn (F := AuthCF C) γ (● p)` with `p : C` elaborates: `(AuthCF C).ap (IProp GF)` is all
`abbrev`s and reduces to `Auth C`. `[IsInc C]` is the faithful stand-in for "Rocq plain
CMRA"; `omit` it on lemmas that do not need it.

### Gotchas

- **`View`/`Auth` op is *definitional*:** `View.Op v1 v2 = ⟨v1.auth • v2.auth, v1.frag • v2.frag⟩`
  reduces through the ORA instance (upstream proves `frag_op_eq := rfl`). So you can
  type-ascribe `congrArg View.frag eq` straight into the reduced form:
  ```lean
  have h : (q • af : C) = HasUnit.unit • bf := congrArg View.frag eq1
  ```
  This replaces the entire `view_op_rw` / `inversion` / `setoid_rewrite` dance in the Rocq
  proofs. **`simp`/`simpa` will not do it** — it cannot see through the projection of `•`.
  Use type ascription or `show`.
- **`open Iris.Auth` shadows the `View` field projections.** With `Auth.auth`/`Auth.frag`
  in scope, `z.frag` on `z : Auth C` resolves to `Auth.frag` and fails with "Function
  `frag` does not have a usable parameter of type `Auth ...`". Write `View.frag z`.
- There is no `ε` notation in scope — it is `HasUnit.unit` / `UORA.unit`, with
  `ORA.ucmra_unit_left_id` and `ORA.unit_right_id`.
- `UORA ⇒ IsTotal` via `instance unit_total`, so `IsTotal (Auth C)` is automatic;
  `OrdInc`/`OrdIncN`/`IncOrd` for `View R` lift componentwise (`View.instOrdInc`,
  `instOrdIncN`).
- **`valid_op_left` and `valid_op_right` have different binders**: `ORA.valid_op_left val`
  (x y implicit) but `ORA.valid_op_right x y val` (explicit).
- **`local stepindex Nat` must precede any `COFE.OFunctorPre`-valued definition** at file
  scope, else `SIdx ?m` is stuck.
- To get a **pure** conclusion out of `iOwn ∧ iOwn`, don't chase
  `internalCmraIncluded`-to-pure lemmas: `by_cases` on the pure goal, discharge the
  negative branch with `Iris.iOwn_and_discrete_total_false` + `BI.false_elim`, and the
  positive branch with `BI.pure_intro`.
- Pre-compose entailments before `imod` rather than rewriting the goal:
  `imod (iOwn_op.mpr.trans (iOwn_updateP hupd)) $$ H with ⟨%a, %Heq, G⟩` — a
  `rw [← iOwn_op.to_eq]` would also rewrite the `iOwn ∗ iOwn` you want to keep in the
  conclusion. To split a pure-left separating conjunction: `isplitl []`, then
  `ipureintro`, with `iframe` on the right.

## The `sep` / ORA mismatch — read this before any model-level port

From the `own_and_own_sep.v` port (`VerusBelt/Guarding/OwnAndOwnSep.lean`, all 26
declarations closed with no `sorry`). This is the single most important structural
difference between the two developments.

iris-lean defines
`(P ∗ Q).holds n x := ∃ x1 x2, ∃ _ : x1 • x2 ≼ₒ{n} x.val, P n x1 ∧ Q n x2`
— the conjuncts split a resource **below** `x` in the ORA order, whereas Rocq demands
`x ≡{n}≡ x1 ⋅ x2`. In **conclusion** position that is a gift (you can weaken along
`hsum.le`, and `cmra_extend` becomes unnecessary). In **hypothesis** position it is
strictly weaker, so some Rocq model lemmas are **not provable at a general ORA** and
genuinely need `[IncOrd M] [OrdIncN M]` (together: "the ORA order *is* the extension
inclusion", true of every camera-as-ORA including Rocq's `iResUR Σ`). Adding those two
is legitimate; weakening the statement is not.

**`OrdIncN (IResUR GF)` is NOT derivable** (checked with `infer_instance`): the bundle's
`GFunctor`s are only `RFunctorAffine` (= `IncOrd`), and `IResUR` is a `def`, so the
pointwise instances never fire. When a Rocq proof goes through a model lemma that needs
it, you must restructure rather than assume it. The pattern that works — mirroring how
upstream `Iris.iOwn_forall` dodges the same problem:

1. project the order facts at `γ` with `iResProject_ord_monoN` + `iResProject_iSingleton`
   / `iResProject_op`;
2. convert `≼ₒ{n} → ≼{n}` **only after projecting**, where `[OrdIncN (F.ap (IProp GF))]`
   *is* available, then `OFE.Discrete.discrete` to drop the step index;
3. absorb the slack iris-lean's `sep` allows by feeding the Rocq side condition a frame
   (`p2 • sf`);
4. build the right-hand witness by γ-slot surgery on the *ambient* resource, so the
   order obligations become pointwise-trivial.

### More gotchas

- **`local stepindex Nat` must precede the `variable` block.** `variable {M} [UORA M]`
  before it fails with "typeclass instance problem is stuck: `SIdx ?m`". Working order:
  `local stepindex Nat` → `variable {GF ...}` → `local bi (IProp GF)`.
  (`OwnAnd.lean` gets away with the other order only because `ElemG` /
  `RFunctorContractive` are not `@[indexed SI]`.)
- **`Iris.iOwn` is `@[irreducible]`** — model-level proofs must `simp only [iOwn.eq_def]`
  *before* destructuring, or `replace hx : iSingleton F γ x ≼ₒ{n} w.val := hx` fails with
  a type mismatch.
- **There is no `set` tactic** (no Mathlib). Use
  `obtain ⟨a, ha⟩ : ∃ a, a = e := ⟨_, rfl⟩` then `rw [← ha] at h`.
- **`≼ₒ{n}` and `≼{n}` on `IResUR GF` are pointwise definitionally** — `h τ γ'`
  eliminates, `intro τ γ'` introduces (`DiscreteFun.ordN_iff` and `GenMap.raOrdered` are
  `.rfl`). But `(r₁ • r₂) τ γ'` is **not** `rfl`: use `Iris.iResUR_op_eval`.
- **`discreteFunInsert_self` / `_of_ne` often refuse to `rw`** (dependent motive; the
  error mentions `function expected: GF (ElemG.τ GF F)`). `simp [discreteFunInsert]` works.
- **γ-slot surgery primitive is `GenMap.alter g γ (v : Option β)`** — it covers both
  Rocq's `<[γ:=v]>` (`some v`) and `delete γ` (`none`). Unfold with
  `simp [GenMap.alter, Iris.alter]`.
- **`Option.map_ne` is in the root `Option` namespace**, not `OFE.Option`.
- **Rocq `Context {A : ucmra}` ports to `[HasUnit A] [Unital A]`, not `[UORA A]`** — the
  latter introduces a second, conflicting `ORA A` instance alongside the one coming from
  `RFunctorContractive F`.
- `Nat.le_refl` needs its argument (`Nat.le_refl n`); bare `Nat.le_refl` is the ∀-statement.
- Further names worth knowing: `OFE.some_dist_some`,
  `Iris.Option.none_ordN_some_iff` (`none ≼ₒ{n} some b ↔ Increasing b`),
  `ORA.valid_iff_validN'` (= Rocq `cmra_discrete_valid_iff`), `IncOrd.incN_ordN`,
  `OrdIncN.ordN_incN`, `incN_iff_ordN`, `OFE.Dist.to_ordN`, `Ordered.ordN_ne`,
  `ORA.incN_op_left/right`, `ORA.op_monoN_left/right`, `ORA.assoc'`/`comm'`,
  `ORA.op_left_dist`, `ElemG.unbundle_validN`, `IProp.foldi_validN`,
  `IProp.foldi_unfoldi`/`unfoldi_foldi`/`foldi_op`, `bundle_op`/`unbundle_op`,
  `Iris.instIncOrdIResUR`.

## `iprop(...)` and project-local notation

From the `guard.v` ∧-rules port (`VerusBelt/Guarding/Guard/CoreAnd.lean`, all four
declarations closed with no `sorry`).

`Guard.lean`'s `notation:99 P " &&{" E "; " n "}&&$> " Q` **does** work inside `iprop(...)`
— the macro falls through to plain term elaboration. But its `P`/`Q` slots are elaborated
**outside** `iprop`, so BI connectives appearing in them must be re-wrapped:

```lean
iprop(F &&{E; m}&&> False)              -- WRONG: elaborates `False : Prop`
(iprop(False) : IProp GF)               -- right
iprop(P &&{F; n}&&$> iprop(∃ x, R x ∗ S x))   -- right
```

The symptom of getting this wrong is the opaque
`elaboration function for 'Iris.BI.BIBase.«term_∗_»' has not been implemented`.
Note `∃` *is* a global macro producing `BIBase.exists`, so a bare `∃ x : X, R x` in a
notation slot works; `∗`, `∧`, `-∗`, `▷` do not.

### Core BI introduction rules are class fields

`and_intro`, `or_elim` and `wand_intro` live on `class BI`, so under `open Iris.BI` you
must write `BI.and_intro`, `BI.or_elim`, `BI.wand_intro` (iris-lean's own files get them
via an additional `open BI`). `BI.wand_intro : (P ∗ Q ⊢ R) → P ⊢ Q -∗ R` is Rocq's
`wand_intro_r`; `wand_intro_left : (Q ∗ P ⊢ R) → P ⊢ Q -∗ R` is the derived theorem.
`BI.wand_intro` often needs its domain pinned — building `X ⊢ (F -∗ X)` from
`sep_elim_left` leaves `Q` a metavariable, so write `BI.wand_intro (Q := F) sep_elim_left`.

### More name mappings (all confirmed)

| Rocq | iris-lean |
| --- | --- |
| `bi.except_0_and` | `except0_and` |
| `bi.except_0_sep` | `except0_sep` |
| `bi.except_0_laterN` | `except0_laterN` |
| `bi.except_0_idemp` | `except0_idem` |
| `bi.sep_exist_r` | `sep_exists_right` |
| `bi.and_exist_l` | `and_exists_left` — **no `Inhabited` side condition**, unlike Rocq |
| `bi.and_or_r` | `and_or_right` |
| `bi.laterN_add` | `laterN_add` |
| `bi.persistent_and_sep_1` | `persistent_and_sep_mp` (takes a `TCOr (Persistent P) (Persistent Q)`, resolved automatically) |

Also useful: **`sep_right_comm : (P ∗ Q) ∗ R ⊣⊢ (P ∗ R) ∗ Q`** is the one-step way to move
a persistent conjunct (e.g. `knowBulkInv`) to the outside — far shorter than assoc/comm
chains. Plus `except0_frame_right : ◇ P ∗ Q ⊢ ◇ (P ∗ Q)`, `except0_frame_left`,
`laterN_intro (n) : P ⊢ ▷^[n] P`, `(laterN_and n)`, `(laterN_sep n)`, `laterN_le`.

**`▷^[m] ◇ False` does not collapse to `▷ False`.** Follow the Rocq proofs' structure
(assert `◇ ▷^[m] ◇ S`, then `except0_laterN` + `except0_idem`); shortcutting via
`laterN_le` is unsound in that direction.

## Proof-mode tactics: the sharp edges

From the `guard.v` structural-core port (`VerusBelt/Guarding/Guard/Core.lean`, 28
declarations, all closed with no `sorry`). These cost real time to discover.

- **`imodintro` takes the *outermost* modality, and `_` matches `laterN` greedily.** On a
  goal `▷^[0] ◇ P` it strips the (vacuous) `▷^[0]` and leaves the `◇`; `imodintro (◇ _)`
  then fails with "is not a modality matching". Fix with
  `simp only [BIBase.laterN, Nat.repeat]` first. (`BIBase.laterN n P := n.repeat later P`,
  so `laterN_0` / `laterN_succ_left` are `.rfl` but **not syntactic**.)
- **`▷^[m] ◇ P` is not an `IsExcept0` instance** — `isExcept0_later` only fires on a literal
  `▷`. Register
  `attribute [local instance] ⟨(except0_laterN m).trans (laterN_mono m except0_idem.mp)⟩`
  and `imod` works. This replaces Rocq's hand-rolled `destruct m; unfold "◇" at 1; iExFalso`
  dance. **`IsExcept0` lives in `Iris.ProofMode`, not `Iris.BI`.**
- **`ihave X : P $$ [H…]` puts the side goal FIRST.** It needs its own `·` bullet before the
  continuation, or the next tactic silently runs on the side goal.
- **`ihave` adds its result to the *spatial* context by default**, so a later `isplitl` moves
  it to the other branch and you get "iapply: invalid hypothesis X". Use `ihave #X := …` for
  persistent results (e.g. `internalEq`).
- **`ihave #X : P $$ [H]` duplicates the context** (Rocq's `iAssert … as "#H"`): `[H]`
  restricts the *side goal*'s hypotheses, the rest survive into the continuation, and `H`
  itself is kept when the pattern is `#`.
- **`iapply` does not unfold plain `def`s.** Against an already-`unfold`ed goal it fails
  ("cannot apply … to iprop(lguardsWith … ∗ knowBulkInv …)"). Use `iunfold lfguards at H1 H2`
  (hypotheses only) and keep the goal folded.
- **`rw` works on proof-mode goals**, rewriting hypotheses and conclusion simultaneously (the
  whole `Entails` term is one Lean goal). `rw [(bientails_lemma).to_eq]` is the idiom for a
  `⊣⊢`. Rocq's `rewrite … at 1` occurrence targeting has **no analogue** — restructure instead.
- **`induction F using Iris.Std.FiniteSet.set_ind` needs side hypotheses reverted explicitly.**
  Revert *all* of them (`revert E ss di`), not just the one mentioning the set: a hypothesis
  depending on `F` but not `E` gets auto-generalised after the others, and `intro` then pulls
  the step index out of the unfolded `Entails`, giving a bizarre
  `istart: … is not an emp valid` error.
- **Bare `isplitl` means `isplitr []`** and vice versa (see `ProofMode/Tactics/Split.lean`), so
  write `isplitl []` explicitly when you mean "nothing to the left".
- **`isplitl` on `◇ (A ∗ B)` distributes the `◇`** (via `FromSep`/`except0_sep`) rather than
  failing — strip the modality first if that is not what you want.
- `attribute [local instance] foo` for a Prop-valued class needs `foo` to be a `theorem`; a
  `def` triggers `linter.defProp` plus a class-reducibility warning.

### `InvGS_gen` carries two distinct `WsatGpreS` instances

`InvGS_gen.toInvGpreS.toWsatGpreS` and `InvGS_gen.toWsatGS.toWsatGpreS` are genuinely
different structure fields, **not** defeq. `ownI`/`ownE`/`ownD` use the `WsatGS` one, so
unfolding them to `iOwn` under `[InvGS_gen hlc GF]` lets synthesis pick the `InvGpreS` one
and you get "synthesized type class instance is not definitionally equal".

**Any file that unfolds `ownI`/`ownE`/`ownD` down to `iOwn` must do it in a
`variable [W : WsatGS GF]` section**, where only one candidate exists. This is strictly more
general than Rocq, and because `InvGS_gen.toWsatGS` is a reducible instance, callers holding
`[InvGS_gen hlc GF]` get exactly the `ownI` they already had.

### fupd / wsat mapping

| Rocq | iris-lean |
| --- | --- |
| `rewrite fancy_updates.uPred_fupd_unseal; unfold uPred_fupd_def` | `simp only [fupd, uPred_fupd]` |
| `uPred_fupd_def E1 E2 P` | `wsat ∗ ownE E1 -∗ \|==£> (wsat ∗ ownE E2 ∗ P)` — **no `◇`**: it is absorbed into `le_upd`, so Rocq's `iModIntro; iModIntro` becomes **one** `imodintro` |
| `fupd_mask_subseteq` | `Iris.fupd_mask_subseteq (h : E2 ⊆ E1) : ⊢ \|={E1,E2}=> \|={E2,E1}=> emp` |
| `fupd_mask_frame_r` / `fupd_mask_frame_r'` | `Iris.BI.fupd_mask_frame_right` / `fupd_mask_frame_right_strong` |
| `iModIntro` on `\|={E,E}=> _` | `iapply fupd_intro` (plain `imodintro` also works) |
| `iMod (lem with "H") as "pat"` | `imod lem $$ H with pat` — chains masks exactly as in Rocq |
| `own_valid_2` | `Iris.iOwn_cmraValid_op` |
| `gmap_view_frag_op_validI` | `Iris.BI.frag_op_frag_validI` |
| `to_agree_op_validI` | `Iris.BI.toAgree_op_validI` |
| `later_equivI_1` / `f_equivI_contractive` | `BI.later_equivI_mp` / `BI.f_equivI_contractive BIBase.later` |
| `iRewrite "eq" in "H"` | `iapply internalEq.rewrite (Ψ := fun x => x) (hΨ := OFE.id_ne) $$ eq H` |
| `gset_to_coPset` | absent — use `Iris.Std.LawfulSet.ofList (FiniteSet.toList F)`; `VerusBelt.Guarding.posSetToCoPset` + `mem_posSetToCoPset` wrap it |

**`iprop($a ≡ $b)` does not wrap its arguments.** Write `iprop(▷ X) ≡ iprop(▷ Y)`, not
`▷ X ≡ ▷ Y` — the bare form fails with "elaboration function for `BIBase.«term▷_»` has not
been implemented". Same root cause as the `&&{…}&&$>` notation-slot issue above.

## Beware: the alias table matches NAMES, not STATEMENTS

A hard lesson from the `lib/boxes.v` port. The `porting_map.txt` cross-reference said 30 of
36 declarations "already exist upstream" as `Iris.box` / `Iris.slice` / …, which suggested a
mostly-re-export job. **That was wrong, and following it would have produced unclosable
`sorry`s.**

`guarding/lib/boxes.v` is a fork of Iris's `boxes.v` that **redefines the central
definitions**:

```coq
slice N γ P := box_own_prop γ P ∗ inv N (slice_inv γ P)
           ↦  box_own_prop γ P ∗ (True &&{↑N}&&> ▷ slice_inv γ P)
box N f P   := … inv N (slice_inv γ (Φ γ)) …
           ↦  … (True &&{↑N}&&> ▷ slice_inv γ (Φ γ)) …
```

Guarding implies `inv` (`guard.v:1635 inv_from_guards`), but **`inv` does not imply
guarding** — the only converse, `guards_from_ownI`, needs a concrete `ownI i P`. So the
forked `slice`/`box` are *strictly stronger* than the upstream ones, and the upstream
`Iris.slice_fill` / `Iris.box_fill` / … are **not reusable**: their conclusions produce
`inv`-based boxes. The fork's new `box_guard` is not even provable from the upstream
`inv`-based `box`.

**Rule: before re-exporting anything on the strength of a name match, diff the Rocq fork
against the vendored upstream Rocq at `src/iris/iris/...` and read the diff.** A name match
is a hint, not a license. Re-exporting something that proves a *different* statement is the
worst defect available here, because the docstring then asserts an equivalence that does not
hold. (Two of the three findings in the project's first fidelity audit were exactly this.)

Useful corollary: **`#rocq_ignore` is itself a per-file lookup table.**
`grep '#rocq_ignore' .lake/packages/iris/Iris/Iris/Instances/Lib/Boxes.lean` is faster than
`porting_ignores.txt` when you want to know what upstream deliberately dropped from *this*
file and why.

### More tactic and name facts

- **∀-elimination on a proof-mode hypothesis** is `ihave H' := H $$ %a %b`, or
  `ispecialize H $$ %a`. Pure side conditions go the same way (`%rfl`, `%hStep`, or inline
  `%(show φ by …)`). Examples: `IrisTest/Tactics.lean:1103`, `ProgramLogic/Adequacy.lean:54`.
- **In a `$$` spec list, bare `H` and `$H` mean different things and both are needed.**
  `$H` *frames* `H` into the premise. Bare `H` hands the premise to an explicit subgoal,
  **which comes first** — that is how you discharge an existentially-quantified premise:
  `imod back $$ [State2 Alv Ou Blo Spec] with -`, then a bullet building `∃ sa sd blocked, …`.
  This is the exact port of Rocq's `iMod ("back" with "[State alive ou Blo]")`.
  So for the *framing* form specifically, `imod lem $$ [$H1 $H2]` needs the `$`s, and omitting
  them gives the misleading `icases: cannot frame <prop>`; but do not add `$` reflexively.
  (`ihave X : P $$ [H1 H2]` is the framing form and needs no `$`.)
- **Map induction:** Rocq `map_ind` → `Iris.Std.LawfulFiniteMap.induction_on` (cases `hemp` /
  `hins i x m hnone ih`, result shaped `insert m i x`), needs `[DecidableEq K]`. `revert` the
  Rocq-style side hypothesis first so the motive quantifies over it.
- **`gmap` plumbing:** `fmap_insert` → `LawfulPartialMap.map_insert`, `fmap_empty` →
  `map_empty`, `map_empty_union` → `union_empty_left`, `insert_union_l` →
  `union_insert_left` (`insert (m₁ ∪ m₂) i x = insert m₁ i x ∪ m₂` — note the orientation),
  `lookup_union` → `get?_union` (via `Option.orElse`), `lookup_insert`/`lookup_insert_ne` →
  the `LawfulPartialMap` **fields** `get?_insert_eq`/`get?_insert_ne` (so `get?_insert_eq rfl`).
- **Projecting an internal `≼` onto a product component is `Iris.prod_includedI`**
  (`x ≼ y ⊣⊢ x.1 ≼ y.1 ∧ x.2 ≼ y.2`), companion to `prod_validI`/`prod_ordI` in
  `BI/Algebra.lean`. With `icases … with ⟨%h, -⟩` (which silently discharges internal→pure at
  a *discrete* component) this replaces the whole Rocq
  `setoid_rewrite option_equivI/prod_equivI/discrete_eq_1` dance.
- `Excl_included` → `Iris.Excl.excl_included : some (excl a) ≼ some (excl b) ↔ a = b`; on
  `BoolO = DiscreteO Bool` finish with `DiscreteO.eqv_inj`.
- **`local stepindex Nat` must precede the `variable` line** whenever the variables mention a
  stepindex-dependent class (e.g. `Iris.BoxG GF`).
- The `[∗map] γ ↦ Q ∈ m, Q` idiom trips the unused-variable linter on the key binder; write
  `[∗map] _γ ↦ Q ∈ m, Q`.

## Multisets, `gset` at a custom element type, and `gmap`

From the `lifetime_internals/ra.v` port (`VerusBelt/Lifetime/Internals/Ra.lean`, 152
declarations, 125 proved). **Needed by `inv.v`, `lifetime_full.v`, `guarded_bor.v`,
`lib/lifetime.v`, `lib/counting.v` and `lib/vcounting.v`.**

`gmultiset A` → **`Iris.Std.ListPerm A`** (concrete, `[DecidableEq A]`; its
`FiniteMultiSet` instance is `noncomputable`, which is harmless). Generic form:
`[Iris.Std.LawfulFiniteMultiSet MS A]`. All of the following are in namespace `Iris.Std`.

| Rocq / stdpp | iris-lean |
| --- | --- |
| `gmultiset A` | `Iris.Std.ListPerm A` / `[LawfulFiniteMultiSet MS A]` |
| `multiplicity x X` | `MultiSet.multiplicity x X` |
| `X ⊎ Y` | `X ⊎ Y` (`MultiSet.disjUnion`, `infixl:65`, stdpp's associativity) |
| `{[+ x +]}` | `{x}` (plain `Singleton`) |
| `x ∈ X` | `x ∈ X` (defeq to `0 < multiplicity x X`) |
| `elem_of_multiplicity` | `mem_iff_multiplicity_pos` |
| `gmultiset_elem_of_singleton` | `mem_singleton_iff` |
| `gmultiset_elem_of_disj_union` | `mem_disjUnion_iff` |
| `multiplicity_singleton` | `multiplicity_singleton_eq` |
| `multiplicity_singleton_ne` | `multiplicity_singleton_ne` (same orientation: *element* first) |
| `multiplicity_disj_union` | `multiplicity_disjUnion` |
| `gmultiset_disj_union_left_id` / `_right_id` | `disjUnion_empty_left` / `_right` |
| `gmultiset_disj_union_assoc` / `_comm` | `disjUnion_assoc` / `disjUnion_comm` |
| `gmultiset_eq` | `LawfulMultiSet.ext` |
| `gmultiset_included` | `Iris.LeibnizMultiSet.included_iff_subset` |
| `list_to_set_disj l` | `Iris.Std.ListPerm.ofList l` (+ `multiplicity_ofList`) |
| `set_ind_L` on multisets | `Iris.Std.multiset_ind` |
| camera `gmultisetUR A` | `Iris.LeibnizMultiSet MS` (`.ofSet`) — **not** `ListPerm` itself |

`LeibnizMultiSet` is the *camera wrapper*. Where a Rocq file uses multisets as bare data
inside another camera, use `ListPerm` directly and build the camera by hand.

### `gset A` for a non-`Pos` element type

`Std.ExtTreeSet A compare`, requiring `[Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]` —
Rocq's `Countable A` instances must be *replaced* by these. Recipe: inject into `Nat` and
use `compareOn`:

```lean
instance : Ord LtAtom := ⟨compareOn LtAtom.toNat⟩
instance : Std.TransOrd LtAtom := inferInstanceAs (Std.TransCmp (compareOn LtAtom.toNat))
instance : Std.LawfulEqOrd LtAtom where
  eq_of_compare h := LtAtom.toNat_inj (Std.LawfulEqOrd.eq_of_compare (α := Nat) h)
```

For a *set of sets*, order the inner set by its (sorted, nodup) `toList`:
`⟨compareOn (·.toList)⟩`, with `LawfulEqOrd` via `Std.ExtTreeSet.ext_mem` / `mem_toList`.
**`Ord (α × β)` is not a global instance** — declare `instance : Ord (A × B) := lexOrd`
(it is `@[instance_reducible]`, so Std's product `TransOrd`/`LawfulEqOrd` still apply).

`Iris.BI.BigSepS` is generic over `[LawfulFiniteSet S A]`, so `[∗set]` works at any such
element type, not just `PosSet`.

### `Iris.Std.LawfulSet` replaces most of `set_solver`

`union_empty_left/right`, `union_idem`, `inter_empty_left`, `union_comm/assoc`,
`empty_subset`, `union_subset_left/right`,
`union_subset_absorption (s₁ ⊆ s₂ → s₁ ∪ s₂ = s₂)`, `disjoint_subset_left/right`,
`disjoint_singleton_left/right`, `disjoint_intersection`,
`mem_union/mem_inter/mem_diff/mem_singleton/mem_empty`, `eq_empty_iff`. Idiom:
`ext x; simp [mem_union, …]; grind only`.
**Do not `open Iris.Std.LawfulSet`** — its `delete`/`insert` collide with
`Iris.Std.PartialMap`'s. Qualify as `LawfulSet.foo`.

### `gmap K V` and the higher-order unification trap

`gmap K V` is `Std.ExtTreeMap K V compare`, but `Iris.Std.get?/insert/delete` are indexed by
`M : Type → Type` and **Lean cannot solve that higher-order unification**. You must pass
`(M := fun V => Std.ExtTreeMap K V compare)` explicitly. The workable pattern is an
`abbrev` plus thin wrappers and rewrite lemmas:

```lean
abbrev GmapOf := fun V => Std.ExtTreeMap SliceName V compare
-- then bsGet / bsInsert / bsDelete + bsGet_insert_eq / _insert_ne / _delete_ne
```

Lemma names: `get?_empty`, `get?_insert_eq (k = k' → …)`, `get?_insert_ne (k ≠ k' → …)`,
`get?_delete_eq/_ne`. **Argument order is `insert m k v` / `delete m k` — map first**, so
Rocq's `<[k:=v]> m` flips.

### Building a discrete RA by hand

`Iris.CMRA.ofDiscrete pcore op Valid assoc comm pcore_op_left pcore_idem valid_op_left
pcore_op_mono` is Rocq's `discrete_cmra_mixin` (`RAMixin` is just its argument list).
**Caveat:** its last field is the *strong* `∀ y, ∃ cy, pcore (x • y) = some (cx • cy)`, not
Rocq's `x ≼ y →` form — if `op` can fail you must choose `cy` by a `match` on `x.op' y`.
Then `COFE α := COFE.ofDiscrete _`, `OFE.Discrete α := ⟨fun h => h⟩`,
`ORA.Discrete α := { discrete_valid := id }`, `IsTotal`, and
`UCMRA := UORA.ofUCMRAData {unit, unit_valid, unit_left_id, pcore_unit}`. `CMRA` extends
`IsInc`, so `IncOrd`/`OrdInc`/`OrdIncN` come for free (which `iOwn_and_*` needs).
**`local stepindex Nat` at file level is required when you define a camera**, and
downstream importers must also be at `SI = Nat`.

### `inG Σ A` for a constant functor

`ElemG GF (constOF A)` (needs `ORA A`). The `*GS` class pattern that works (cf.
`Instances/Lib/TimeReceipts.lean`):

```lean
class LlftLogicGS (GF) where llft_logic_inG : ElemG GF (constOF LtRa); …
attribute [reducible, instance] LlftLogicGS.llft_logic_inG
```

Then **always pass `F` explicitly** to `iOwn`: `iOwn (F := constOF LtRa) γ a`, else
`?F.ap (IProp GF) =?= LtRa` is unsolvable. A local `iOwnLt γ a` abbreviation pays for itself.

### `own`-to-pure and `own`-update idioms (discrete camera)

```lean
-- own γ a ⊢ ⌜φ⌝
iOwn_cmraValid.trans (internalCmraValid_discrete.mp.trans (pure_mono h))
-- own γ a ∗ own γ b ⊢ False
iOwn_cmraValid_op.trans (internalCmraValid_discrete.mp.trans (pure_false hneg).mp)
-- own_update
(iOwn_update upd).trans (bupd_mono iOwn_op.mp)      -- `iOwn_op.mpr.trans …` to merge the premise
```

`own_valid_2` = `iOwn_cmraValid_op`; exclusivity is `ORA.not_valid_excl_op_left`;
`P ⊢ Q` ↔ `⊢ P -∗ Q` via `entails_wand` / `wand_entails`; `cmra_discrete_total_update` =
`Update.discrete_total` (an `Iff`, so `rw [Update.discrete_total]`).

### Misc

- **`dfrac_agree`:** `Iris.DFracAgree.DFracAgreeR A`; `to_frac_agree q a` =
  `DFracAgree.Frac.mk q a`; `frac_agree_op_valid` = `DFracAgree.Frac.op_valid`;
  `frac_agree_update_2` = `DFracAgree.Frac.update₂`. `1/2` is `Qp.half 1`, with
  `Qp.half_add_half 1`. `leibnizO X` = `DiscreteO X` (`DiscreteO.mk`, `DiscreteO.eqv_inj`).
- `CoreId` is `Iris.ORA.CoreId` (`⟨rfl⟩` when `pcore x = some x` definitionally);
  `own_core_persistent` then fires automatically for `Persistent (iOwn γ a)`.
- `slice_name` → `Iris.SliceName` (= `GName` = `Nat`), defined in `Instances/Lib/Boxes.lean`.
- `simp` will **not** discharge `¬(C₁ … = C₂ …)` for distinct constructors as a *goal* —
  use `by intro h; cases h`.
- Rocq's `eq_dec_*` → `deriving DecidableEq`; `countable_*` → the `Ord`/`TransOrd`/
  `LawfulEqOrd` trio; `*_equiv`/`*O` → the discrete `COFE`; `fooΣ`/`subG_fooΣ` → `ElemG`
  synthesis.

## Section variables, `outParam`, and other elaboration traps

From the `storage_protocol/protocol.v` port (`VerusBelt/Guarding/StorageProtocol/Protocol.lean`,
82 declarations, 80 proved).

- **Rocq `Context`-guessed type parameters need `outParam`.** Any
  `instance {P B} [C P B] : D P` is rejected with "cannot find synthesization order …
  all remaining arguments have metavariables: `C P ?B`" unless `B` is an `outParam` of `C`.
  Mark it `outParam` and `D P`'s resolution happily solves `C P ?B`. This is the general
  recipe for Rocq's `Local Instance foo {P B} {ir : Cls P B} : Other P` idiom. Caveat: with
  `B` an `outParam` you must not register two `C P _` instances for one `P`.
- **Section-variable auto-inclusion is statement-driven and silently drops instances.** A
  theorem whose *statement* never mentions `B` does not get `[StorageMixin P B]`, surfacing
  as a confusing "Invalid argument name `B`" or "unsolved goals". Fix by naming the instance
  variable and using `include`:
  ```lean
  variable [storage_mixin : StorageMixin P B]
  include storage_mixin in
  /-- doc -/
  theorem foo …
  ```
  — a pleasingly exact analogue of Rocq's `Proof using storage_mixin`. Note **`omit` takes
  types, not variable names, for *anonymous* instance variables**: `omit [sprel] in` fails
  ("did not match any variables in the current scope"); `omit [SPRel P B] in` works. But a
  variable declared *with* a name (`variable [L : LlftLogicGS GF]`) **is** omitted by bare name:
  `omit L [InvGS GF] in`. The unused-section-var linter prints the correct incantation verbatim —
  follow it rather than guessing.
- **Symmetrically, a `def` whose *type* does not mention a type parameter is unusable
  without pinning it.** `spSto γ f : IProp GF` never mentions `P`, so every use site needs
  `spSto (P := P) γ f`, else you get "typeclass instance problem is stuck:
  `ElemG GF (AuthCF (InvedProtocol ?m))`".
- **`$`-prefixed hypothesis arguments are mandatory for multi-conjunct entailment lemmas.**
  `icases ownI_open $$ [Hw Hm HE] with ⟨A, B, C⟩` *silently fails to bind the outputs* — the
  error surfaces much later as "invalid hypothesis B". Write `[$Hw $Hm $HE]`. The `$` form
  also makes the listed order irrelevant.
- **Never reuse an input hypothesis name as an output name in `icases … with`** — doing so
  can make an *unrelated* hypothesis silently vanish.
- **`iexact` does not see through ORA-instance `•` reduction.** `iOwn γ (● (Inved p2 • Nah))`
  will not unify with `iOwn γ (● Inved p2)`. Rewrite the goal first with an auxiliary
  `have he : Inved (p2 • unit) = Inved p2 • Nah := by rw [op_unit, InvedProtocol.op_Inved_Nah]`.
- **`P ==∗ Q` and `X ⊢ Y ={E}=∗ Z` are proposition-level wands.** Composing with `.trans`
  needs `wand_mono_right (BIUpdate.mono …)` / `wand_mono_right (fupd_mono …)`; passing
  `BIUpdate.mono …` directly gives an "Application type mismatch".
- `IsExcept0 (le_upd P)` is an instance (`Instances/Lib/LaterCredits.lean:420`), which is why
  `imod` / `>`-stripping still work even though iris-lean's `fupd` carries no `◇`.
  `Instances/Lib/Invariants.lean`'s `own_inv_acc` / `own_inv_alloc` are the best style
  templates for wsat-level proofs.
- Names confirmed here: `fupd_mask_mono : E1 ⊆ E2 → (|={E1}=> P) ⊢ |={E2}=> P` (Rocq's
  `fupd_mask_frame_r` plus union-diff bookkeeping, in one step), `fupd_mono`, `fupd_trans`,
  `later_exists_except0` (= `bi.later_exist_except_0`), `internalCmraValid_discrete`,
  `iOwn_timeless`, `nclose_infinite N : ¬setFinite ↑N` (combine with
  `Std.LawfulSet.not_finite_infinite.mp`), `Auth.frag_valid`,
  `Auth.auth_both_valid_discrete`, and
  `BI.pure_elim (φ) (h1 : Q ⊢ ⌜φ⌝) (h2 : φ → Q ⊢ R) : Q ⊢ R` — the clean way to pull a pure
  side condition out of a `⌜…⌝ ∗ …` definition. `⊆` on iris sets unfolds to
  `∀ x, x ∈ A → x ∈ B`, so `{γ} ⊆ E` is
  `fun _ hx => (Std.LawfulSet.mem_singleton.mp hx) ▸ is_in`.

## Orientation traps and namespace traps

From the `lib/boxes.v` completion pass (all 7 remaining proofs closed; verified
non-vacuous with `#print axioms` — only `[propext, Classical.choice, Quot.sound]`,
no `sorryAx`).

- **`later_exists` is stated in the OPPOSITE orientation from Rocq's `bi.later_exist`,
  despite carrying `@[rocq_alias bi.later_exist]`.**
  * iris-lean: `later_exists [Inhabited α] : (∃ a, ▷ Φ a) ⊣⊢ ▷ (∃ a, Φ a)`
  * Rocq: `▷ (∃ a, Φ a) ⊣⊢ ∃ a, ▷ Φ a`

  So a Rocq `rewrite bi.later_exist` needs `.symm.to_eq`, **not** `.to_eq`. This is the
  "alias table matches names, not statements" lesson again — but about *orientation*
  rather than content, which is easier to miss because the types still look plausible.
  `later_exists_mp`, `later_exists_false` and `later_exists_except0` are all oriented the
  Rocq way; only the `⊣⊢` one is flipped. **When a `rw` with an aliased `⊣⊢` lemma fails
  with "motive is not type correct" or just does nothing, check the orientation first.**
- **`istart` on a goal of literal shape `emp ⊢ X` treats `emp` as a hypothesis**, not as
  "emp-valid". After e.g. `refine intuitionistically_emp.mpr.trans (intuitionistically_mono ?_)`,
  `imodintro` fails with "`iprop(emp -∗ □ …)` is not a modality" and `iintro H` binds
  `H : emp` instead of introducing the wand. Consume it with **`iintro - H`**. A goal written
  `⊢ X` via `emp_valid` does *not* have this problem.
- **`Iris.BigSepM` and `Iris.BI.BigSepM` are different namespaces.** `bigSepM_fupd` is
  `Iris.BigSepM.bigSepM_fupd` (declared inside `namespace Iris` in `BI/Updates.lean`), so
  `open Iris.BI.BigSepM` alone will not find it. Upstream `Instances/Lib/Boxes.lean` gets it
  for free only because that file is itself inside `namespace Iris`.
- **Names that are not where the dictionary suggests:** `toAgree` is `Iris.toAgree` (root of
  `Iris`, *not* `Iris.Agree.toAgree`), while `toAgree_valid` *is* `Iris.Agree.toAgree_valid`.
  `unit` is `Iris.HasUnit.unit` (`ORA.unit` fails). Watch the cascade: an unknown constant
  inside a `•` expression surfaces as the misleading "Ambiguous term … Possible
  interpretations" `HSMul` error, because the failed elaboration leaves the operand type a
  metavariable. **Fix the constant name first, not the `•`.**
- **`unfold` on an `abbrev` alias does not reach the aliased `def`.** If you write
  `abbrev slice_inv := Iris.slice_inv`, then `unfold slice_inv` only rewrites to
  `Iris.slice_inv`; upstream's `unfold slice_inv` becomes `unfold slice_inv Iris.slice_inv`.
  Conversely, `unfold`ing an alias that does not *syntactically* occur in the goal is a hard
  error, so the alias list must be trimmed to exactly what is present even though the terms
  are defeq.
- **When porting a forked Iris file, diff against the *iris-lean* script, not the Rocq one.**
  iris-lean sometimes restructures: its `slice_delete_empty` never opens the slice invariant
  (no `inv_acc`), deriving `Q ≡ Φ γ` from the two `box_own_prop`s via `box_own_agree`
  instead. So the fork's "insert one `inv_from_guards` line" recipe had nowhere to apply, and
  the port is upstream-verbatim with the guard carried through untouched.

## Writing Lean tactics that drive the proof mode

From the `tactics.v` port (`VerusBelt/Guarding/Tactics.lean` — all 10 helper lemmas and all
14 Rocq `Tactic Notation`s ported, plus Rocq's own `TacticsTests` section as 8 proved
theorems). Porting Rocq Ltac turned out to be feasible: iris-lean's proof mode has exact
counterparts of both mechanisms Rocq relies on.

- **Lean-level lemma arguments become goals automatically.** `iHaveCore`
  (`ProofMode/Tactics/HaveCore.lean`) runs `forallMetaTelescope` on the elaborated term and
  `addMVarGoal`s every argument it cannot solve. So pure side conditions (`E ⊆ E'`, `n ≤ m`,
  `F ⊆ E`) of a lemma used via `ihave` / `iapply` / `imod … $$ …` are left as goals exactly
  as Rocq's `iApply (lem …)` does — **and they come *before* the proof-mode subgoals.**
  Corollary: an `_` placeholder unification cannot solve surfaces as a bare `⊢ IProp GF`
  goal, not as an elaboration error.
- **The `[]` spec pattern is the exact analogue of Rocq's `iPoseProof (lem with "g []")`:**
  `[H₁ … Hₙ]` generates a subgoal for the premise with those hypotheses (the persistent
  context stays available); `[]` means "no spatial hypotheses". `ProofMode/Patterns/SpecPattern.lean`
  also documents `[- …]`, `[> …]`, `[# …]`, `[$]`, `[//]`.
- **Antiquotation trap when writing a `macro` that calls the proof mode.** Splicing an
  `ident` into a `specPat` or `icasesPat` slot **must** be written `$g:ident`. The
  `$(⟨g.raw⟩)` spelling type-checks and pretty-prints *identically* but produces a node that
  `SpecPat.parse` / `iCasesPat.parse` reject with `Macro.throwUnsupported`, surfacing as the
  thoroughly misleading `error: Unexpected syntax  icases+keep … with …`. (Note
  `icasesPat`'s ident alternative is `binderIdent`, not `ident`, yet `$g:ident` still works.)
- **Syntax-design notes that transferred well:** make argument slots `term:max` (so callers
  write `iprop(B ∗ C)`, `(∅ : CoPset)`, `20`) — a full `term` slot swallows following
  keywords as a function application. Make secondary keywords `nonReservedSymbol`s
  (`&"rhs"`, `&"mask"`, `&"laters"`, …) so those words stay usable as identifiers
  project-wide. Rocq's hypothesis-name *strings* become idents; `constr(pat)` becomes an
  `icasesPat`.
- **Validate a tactic port by porting the Rocq test section too.** `tactics.v` has a
  `Section TacticsTests`; porting those as `private theorem`s and proving them is far
  stronger evidence than "the macro elaborates".

### More BI names

- **`BI.later_sep` and `BI.later_mono` are `class BI` fields** — under `open Iris.BI` they
  need the `BI.` prefix (same trap as `BI.and_intro` / `BI.wand_intro`).
  `Iris.BI.later_sep_alias` is the plain-theorem `⊣⊢` alias.
- `true_sep_flip : P ⊣⊢ True ∗ P`, `sep_true_flip : P ⊣⊢ P ∗ True` (both `[Absorbing P]`,
  automatic at `IProp GF`), `sep_sep_sep_comm : (P ∗ Q) ∗ (R ∗ S) ⊣⊢ (P ∗ R) ∗ (Q ∗ S)`,
  `sep_congr`; instances `later_persistent`, `sep_persistent`, `sep_timeless`,
  `pure_timeless`, `pure_persistent`.
- **`rw [h.to_eq]` fails with "motive is not type correct" when `h : P ⊣⊢ f P` and the goal's
  RHS mentions a typeclass projection applied to `P`.** Compose with
  `sep_congr … |>.trans …` instead of rewriting.
- `inext` strips `▷` from an *intuitionistic* hypothesis, just as Rocq's `iNext` does.

## `Rat`, `Qp`, and more name-match coincidences

From the `lib/fractional.v` + `storage_protocol/base_storage_opt.v` port.

- **`Iris/BI/Lib/Fractional.lean` is NOT the counterpart of `guarding/lib/fractional.v`.**
  It is iris-lean's port of *Iris's own* `bi/lib/fractional.v` (`Fractional Φ` /
  `AsFractional` over `Qp → PROP`) — an unrelated development. Every `fractional_*` entry in
  `porting_map.txt` belongs to it. Pure name collision; it provided nothing. (Third instance
  of the name-vs-statement hazard — **always diff against the vendored upstream Rocq at
  `src/iris/iris/...` first.**)
- **`Rat.ceil` and friends are in Lean core**, so Rocq `QArith`/`Qcanon` ports are nearly
  free: `Rat.ceil_add_one` (= `Qceiling_plus_1`), `Rat.le_ceil`, `Rat.ceil_lt`,
  `Rat.ceil_intCast`, `Rat.ceil_le_iff`, `Rat.lt_ceil_iff`, `Rat.ceil_add_intCast`,
  `Rat.ceil_sub_one`, `Rat.floor`. `Rat` is always canonical, so Rocq's `Q`/`Qc` split,
  `==` vs `=`, and all `Qred`/`Q2Qc`/`Qc_decomp` plumbing simply vanish.
- **`✓ (x : Qp)` is `x.val ≤ 1`**, not `True` — this trips any port of a Rocq file that
  installs its own `Valid Qp`. `Qp_to_Qc q` is `q.val`; `(1/2)%Qp` is `Qp.half 1`;
  `Qp.half_half` is `Qp.half_add_half 1`.
- **`Iris.CommMonoidLike`'s (ℕ, +) CMRA/UCMRA instances are *scoped*** — a downstream file
  must `open scoped Iris.CommMonoidLike` or e.g. a `StorageMixinII P Nat` instance is
  unsynthesizable.
- `ORA.pcore_op_left`, `ORA.pcore_mono` (needs `[OrdInc α]`), `ORA.valid_op_left`,
  `ORA.unit_left_id` (needs `[Unital α]`) discharge all the `StorageMixin` /
  `StorageMixinII` / `InternalProtocolMixin` RA fields when the carrier is already a (U)CMRA.
- **`BI.persistent_entails_right (h : P ⊢ Q) [Persistent Q] : P ⊢ Q ∗ P` is the right port of
  Rocq's `iDestruct (lem with "x") as "%pure"`-that-keeps-`x`.** Rocq's `as "%p"` leaves the
  hypothesis usable; `icases` does not, and the downstream symptom is a misleading "invalid
  hypothesis". Write `icases BI.persistent_entails_right lem $$ H with ⟨%p, H'⟩`.
- `sep_left_comm : P ∗ Q ∗ R ⊣⊢ Q ∗ P ∗ R` (companion to `sep_right_comm`) is the one-step
  way to move an `own` to the front of a right-nested sep before `andsep_to_sepand_ucmra`.
- **`rw [h.to_eq]` rewrites straight through the `&&{E;n}&&>` notation**, which is how Rocq's
  `setoid_rewrite` under a guard ports.
- **Anonymous-constructor + `by`/`nomatch` parse trap:** `⟨fun h => by cases h, fun …⟩` and
  `⟨fun h => nomatch h, fun …⟩` both swallow the comma (`by` is greedy; `nomatch a, b` takes
  a discriminant *list*). Symptom: "Constructor `And.intro` has 2 explicit fields, but only 1
  was provided". Parenthesize each component.
- **Never name a proof-mode hypothesis `guard`** — `iintro HG #guard` silently ends the
  tactic block, because `#guard` is a Lean command. Symptom: bogus "unsolved goals" on the
  `:= by` line.
- **A `def` wrapping a persistent proposition loses its `Persistent` instance**
  (`icases … with #H` fails); restate via `unfold <def>; infer_instance`. `unfold <def>` does
  work on a proof-mode goal.
- **`theorem foo : CMRA T := inferInstance` is rejected** ("type of theorem is not a
  proposition") — use `@[instance_reducible] def`.
- `HasOp` field laws take binders in `where` syntax:
  `assoc {x y z} := by cases x <;> cases y <;> cases z <;> rfl`.

## Proof-mode hypothesis lifetimes, and `def` opacity

From the `lib/lifetime.v` port (48 declarations, all proved, zero `sorry`).

- **`ihave X : P $$ [H1 H2]` *consumes* `H1 H2`** — they are gone in the continuation.
  `ihave #X : P $$ [H1 H2]` keeps them (which is what Rocq's `iAssert … as "%pure"` relies
  on). The symptom of getting this wrong appears much later as "unknown hypothesis H1".
- **`icases H with ⟨-, >c2⟩` fails** with "`iprop(▷ …)` is not a modality" when the `>` sits
  on a nested conjunct under `▷`. Inside a fupd goal, `imod H with ⟨-, c2⟩` strips the `▷` of
  a timeless `∗`-conjunction and is the right analogue of Rocq's
  `iDestruct "J" as "[_ c2]"; iMod "c2"`.
- **`iexact` does not see through plain `def`s** ("cannot unify `llftAliveDef sa` and
  `[∗set] y ∈ sa, …`"), while term-mode `.trans`/`exact` does. `iunfold foo at H` / `unfold
  foo` first — and unfold goal *and* hypotheses consistently, or a folded hypothesis will not
  `iexact` against an unfolded goal.
- **A `def` blocks instance search.** Rocq gets persistence of a transparently-defined
  predicate for free; a Lean `def` does not, so `iintro #incl` fails. Add an explicit
  `instance pers_foo : Persistent (foo …) := by unfold foo; infer_instance`.
- **`Timeless` of a `[∗set]`/`∃` whose body is an `iOwn` is not found by `infer_instance`**,
  even though the body's own instance is. What works:
  `exact bigSepS_timeless fun _ => by unfold Alive iOwnLt; infer_instance`; for `∃`, a
  preceding `haveI : ∀ k, Timeless (Dead γ k) := …` then `infer_instance`.
- **`LawfulFiniteSet.toList` ≠ `FiniteSet.toList` for `Std.ExtTreeSet`** — separate instances,
  not defeq-visible, so `List.Nodup.count_of_mem toList_nodup` fails against a term built with
  the other one. Always spell `Iris.Std.LawfulFiniteSet.toList` if you will also use
  `toList_nodup` / `mem_toList`.
- **`C.injEq` does not exist for a 3-field inductive constructor** ("unknown constant
  `LtRa.LtOk.injEq`"). Use `injection h with h1 h2 h3`; for `some (a,b) = some (c,d)` chain
  `injection` then `congrArg Prod.fst`/`Prod.snd`.
- **`simp only [...] at h` silently `subst`s** when `h` becomes `x = e` for a local `x`, which
  *closes* the goal — a following bullet then errors "No goals to be solved". Pattern that
  survives: `cases … <;> simp only […] at h; all_goals injection h`.
- **`obtain ⟨rfl, -⟩ := lemma … sa1 …` clears `sa1`**, so later references fail with "Unknown
  identifier". Compute everything mentioning the soon-to-be-substituted variable *before* the
  `rfl` destructuring.
- **`hsplit ▸ bigSepS_union hdisj` rewrites the *expected* type backwards** (and also hits
  occurrences inside e.g. `sa \ κ`). Use `have h := …; rwa [hsplit] at h`.
- A `def` whose type mentions a type parameter only through an instance needs that parameter
  explicit: `llftName GF`, else "typeclass instance problem is stuck `LlftLogicGS (?m k)`".
- `Iris.Std.List.fresh (LawfulFiniteSet.toList X)` + `mem_toList` ports stdpp's
  `fresh`/`is_fresh` for a finite set over an `InfiniteType`.
- `guards_open` with `E = F = ↑N` leaves the mask as the literal `↑N \ ↑N`;
  `elimModal_fupd_fupd` chains it fine, so there is no need to normalise it to `∅`.
- **Rocq's `leaf_*` tactics, in term form** (useful when you do not want to import
  `Tactics.lean`): `leaf_by_sep` is `Laws.guards_weaken : □(P -∗ (Q ∗ (Q -∗ P))) ⊢ P &&{E;0}&&> Q`;
  `leaf_hyp "H" rhs to Q'` is `use_valid_*` + `guards_transitive`; `leaf_open` is
  `sep_true.mpr.trans (sep_of_wand₂ (guards_open …))`.
  **Known friction:** `Laws.lean` keeps `valid_wand`, `valid_intuitionistically`,
  `use_valid_left/right`, `sep_of_wand₂/₃` `private`, so downstream files re-derive them
  (two lines each). Worth making public in a later cleanup.

## `gmap_view` → `HeapView`, and pinning `iOwn`'s functor

From the `lib/non_atomic_map.v` + `lib/cancellable.v` port (86 declarations, all proved).

**`gmap_view` is `Iris.HeapView`, and `Instances/Lib/WSat.lean` is the template.**

```lean
-- gmap_viewRF K (agreeRF (laterOF idOF))
HeapView.HeapViewURF (H := GmapOf K) (AgreeRF (LaterOF IdOF))
-- constant value camera
HeapView.HeapViewURF (H := GmapOf K) (constOF A)
```

`HeapViewURF` is only a `URFunctorContractive`, but `ElemG` accepts it
(`URFunctorContractive.toRFunctorContractive` fires).

| Rocq | iris-lean |
| --- | --- |
| `gmap_view_auth` / `gmap_view_frag` | `HeapView.Auth` / `HeapView.Frag` |
| `gmap_view_replace` | `HeapView.update_replace` |
| `gmap_view_alloc` | `HeapView.update_one_alloc` |
| `gmap_view_delete` | `HeapView.update_one_delete` |
| `gmap_view_both_dfrac_valid_discrete_total` | `HeapView.auth_op_frag_valid_total_discrete_iff` |
| `gmap_view_both_validI_total` | `Iris.auth_op_frag_validI_total` |
| `gmap_view_frag_valid` | `HeapView.frag_op_valid_iff` |
| `to_agree <$> m` | `Iris.Std.PartialMap.map (M := …) toAgree m` |
| `Next` | `Later.next` |

`✓ (DFrac.own 1)` is `Iris.DFrac.valid_own_one`; `✓ (toAgree a)` is
`Iris.Agree.toAgree_valid`.

### Pinning functors and namespaces

- **`iOwn_update` / `iOwn_op` need `F` pinned.** `iOwn_update hupd` fails with
  `?m • ?m ~~> ?m • ?m` because `?F.ap (IProp GF) =?= HeapView …` is higher-order. Write
  `Iris.iOwn_update (F := MyF) hupd`, `(Iris.iOwn_op (F := MyF)).mpr`. Rocq's
  `iCombine "a b"; iMod (own_update …)` becomes
  ```lean
  imod ((iOwn_op (F := F)).mpr.trans
    ((iOwn_update (F := F) h).trans (Iris.bupd_mono (iOwn_op (F := F)).mp))) $$ [oh pt]
      with ⟨oh2, pt2⟩
  ```
- **`bupd_mono` is `Iris.bupd_mono`, not `Iris.BI.bupd_mono`**; `fupd_mask_mono` is plain
  `fupd_mask_mono` under `open Iris Iris.BI` (`Iris.BI.fupd_mask_mono` does not exist).
- **`FiniteMap.toList` has two non-syntactic instance paths.**
  `Iris.Std.FiniteMap.toList (M := M)` picks `Std.ExtTreeMap.instFiniteMap`, while
  `LawfulFiniteMap.toList_insert/_delete` elaborate `toList` through
  `LawfulFiniteMap.toFiniteMap`. Defeq, but **`rw` will not match**. Workaround: restate the
  fact as a `have` with the *explicit type you want* (defeq check happens at elaboration),
  then `rw [thatHave]`.
- **`abbrev` wrappers around `get?`/`insert` block `rw`.** A hypothesis stated with `naGet`
  will not rewrite into a goal containing `get?`. Either `unfold` the wrappers or provide
  wrapper-level rewrite lemmas and use them consistently — do not mix.
- **Big-op `Φ` is not inferred** by `icases (bigSepM_delete h).mp $$ [big]` ("cannot destruct
  `?Φ k x`"). Pass `(Φ := fun k v => iprop(…))` explicitly.
- **`iapply Iris.iOwn_cmraValid_op` leaves `?a1 • ?a2` unsolved.** For
  `own γ a ∗ own γ b ⊢ ⌜φ⌝` use pure BI composition instead:
  ```lean
  BI.sep_comm.mp.trans (Iris.iOwn_cmraValid_op.trans
    (internalCmraValid_discrete.mp.trans (BI.pure_mono fun Hv => …)))
  ```
- Rocq's `iRewrite -"equ" in "g"` is
  `BI.internalEq.rewrite' (Ψ := fun x => x) Heq HΨa` with
  `letI : OFE.NonExpansive (fun x : IProp GF => x) := OFE.id_ne`.
  `Next x ≡ Next y ⊣⊢ ▷ (x ≡ y)` is `BI.later_equivI`.

### More proof-mode traps

- **`inext` is `imodintro (▷^[_] _)`; `imodintro (▷ _)` does NOT work** on a `▷ Q` goal
  ("is not a modality matching"). `inext` can also fail with the opaque
  "parameter #3 0 of `ProofMode.NatCancel` … is an out parameter that is not an mvar" when a
  *persistent* internal-equality hypothesis is in context — `iclear` the stale persistent
  hypothesis first.
- **`#guard` is a Lean command token**, so `icases H with #guard` is a parse error. Never name
  a proof-mode hypothesis `guard`.
- **`iintro ⟨#H, …⟩` is not valid** — `#` cannot appear inside a `⟨…⟩` pattern (only at the
  top, `iintro #⟨…⟩`, or standalone, `iintro #H p`). Introduce spatially, then
  `icases H with #H'`.
- **`Nat.pair`/`Nat.unpair` do not exist** in this toolchain (not core, Batteries, or
  iris-lean). A Rocq file using stdpp's `prod_encode`/`prod_decode_*` on `gname` needs its own
  pairing function (bit-interleaving works: `gpair 0 b = 2b`,
  `gpair (a+1) b = 2 * gpair a b + 1`).
- Toolchain deprecations: `if_neg`/`if_pos`/`if_false` are deprecated — use the `split`
  tactic. `List.not_mem_nil` now *takes* the membership proof and returns `False`, so write
  `exact List.not_mem_nil hmem`.

## `grind`, big-ops over lists, and finitely-supported functions

From the `counting.v` / `rwlock.v` / `vcounting.v` port (205 declarations, all proved).

- **`grind [f]` is the right tool for constructor case-bashes over a `def`-by-pattern-match.**
  A 64-case nested-`if` associativity lemma dies at the 200 000-heartbeat limit under
  `simp_all`/`split` chains, but
  `cases x <;> cases y <;> cases z <;> simp only [vcoOp] <;> grind [vcoOp]` closes it in ~2 s.
  This replaces Rocq's `destruct …; intuition; lia` wholesale.
- **When a Rocq setoid is strictly coarser than equality of the carrier, a `gmap` carrier
  gives the WRONG (too fine) Lean equality.** `counting.v`'s `kp_equiv p q := ∀ k, kp_get p k = kp_get q k`
  identifies `KP_of ∅` with `KP_of {[k := Refs 0]}`. Under Leibniz OFE the fix is to pick a
  representation whose *equality is* the Rocq setoid — here a finitely-supported function:
  ```lean
  structure KP (K : Type) where
    get : K → Co
    fin : ∃ l : List K, ∀ k, get k ≠ .Refs 0 → k ∈ l
  ```
  with `KP.ext` by `funext` + proof irrelevance. Bonus: assoc/comm become
  `KP.ext fun k => co_op_assoc _ _ _`, and `Countable K` collapses to just `[DecidableEq K]`.
  `Iris.Std.ListPerm` works the same way for multisets — it is a `Quotient`, so multiset
  equality *is* Lean equality, and Rocq's `gmultiset_eq`/`leibniz_equiv_iff` become
  `LawfulMultiSet.ext`.
- **`bigSepL_cons` and `bigSepL_nil` are `.rfl`** — `[∗list] x ∈ a :: l, Φ x` is
  *definitionally* `Φ a ∗ [∗list] x ∈ l, Φ x`, so list inductions need no rewriting.
- **`bigSepL_map` is an `Eq`**, so it `rw`s (this is Rocq's `big_sepL_fmap`).
- **`Timeless (emp : IProp GF)` is NOT an instance** — `bigSepL_timeless_*` need it; supply
  `⟨Affine.affine.trans except0_intro⟩`.
- **Passing `(Φ := …)` to `bigSepMS_singleton` does not pin the predicate.** State the
  bi-entailment at the `def`-wrapped form instead:
  `have hs : vcF R {(k, v)} ⊣⊢ R k v := by unfold vcF; exact bigSepMS_singleton`.
- **`fupd_sep : (|={E}=> P) ∗ (|={E}=> Q) ⊢ |={E}=> P ∗ Q`** (`BI/Updates.lean:505`), with
  `persistent_sep_dup` and `sep_sep_sep_comm`, replaces Rocq's
  `iApply big_sepL_fupd; iApply (big_sepL_impl with "L")` with a 6-line induction. The
  reusable shape: `X ⊢ ([∗list] a ∈ l, Φ a) ={E}=∗ ([∗list] a ∈ l, Ψ a)` given `[Persistent X]`
  and `∀ a, X ⊢ Φ a ={E}=∗ Ψ a`.
- **`intuitionistic_intuitionistically_alias.mpr : P ⊢ □ P`** (persistent affine `P`) is how
  to feed `guards_weaken`'s `□ (P -∗ (Q ∗ (Q -∗ P)))` premise from a persistent hypothesis:
  ```lean
  refine (intuitionistic_intuitionistically_alias.mpr.trans
    (intuitionistically_mono (BI.wand_intro ?_))).trans (guards_weaken _ _ _)
  ```
- Multiset inclusion witnesses: `gmultiset_disj_union_difference` →
  `Iris.Std.disjUnion_difference_of_subseteq (h : Y ⊆ X) : X = Y ⊎ (X \ Y)`;
  `..._difference'` → `disjUnion_singleton_difference (h : x ∈ X) : X = {x} ⊎ (X \ {x})`.
  These are exactly what `storageProtocolGuardsII` wants. Note the multiset lemmas are
  **exported into `Iris.Std`**, not `Iris.Std.MultiSet`.
- `List.dedup` does not exist (no Mathlib) — use `List.eraseDups` with `List.nodup_eraseDups`
  / `List.mem_eraseDups` (both need `[LawfulBEq]`, supplied by `DecidableEq`). There is no
  `List.Nodup.of_map` either.
- `if_pos`/`if_neg` → `ite_eq_left (hc : c)` / `ite_eq_right (hnc : ¬c)`, same signatures.
- **`cases h : f x` does not reliably generalise `f x` in the goal** once hypotheses have been
  `revert`ed — use `generalize f x = c` then `cases c`.
- `Prod.mk.injEq` and single-field `Ctor.injEq` leave a trailing `True` conjunct in some
  shapes: `exact ⟨heq, trivial⟩`, not `⟨heq, rfl⟩` (and `omega` will fail on the pair).
- **`set_option linter.unusedSectionVars false in`** is the escape hatch when `omit [C] in`
  reports "cannot omit referenced section variable" for an instance the unused-section-var
  linter simultaneously calls unused.

## Agent hygiene

**Use a unique scratch filename.** Several agents were handed `/tmp/o.out` by the task
template and overwrote each other's `check.sh` output, costing a debugging round chasing
errors that belonged to another agent's file. Use `/tmp/<yourfile>.out`.

## Destructuring invariants under `▷`, and `▷?q`

From the `augment_outlives` / `iff` / `split` / `join` port (20 declarations, all proved).

- **Correction to an earlier note: `>` nested inside an `icases ⟨…⟩` pattern DOES work.**
  The earlier "`icases H with ⟨-, >c2⟩` fails" entry was a special case (missing `Timeless`),
  not a general limitation. This destructs `▷ (∃ a b c d, A ∗ B ∗ …)` in one shot when the
  goal is a fupd:
  ```lean
  icases Inv with ⟨%mbs, %mprops, %Ptotal, %olv, >auth, >Modulo, box, vs, >%pures, #slices, outlives⟩
  ```
  `>%name` = strip the modality, then move to the Lean context. The enabling instances are
  `Iris.ProofMode.intoExists_later` (needs `[Inhabited α]`) and `intoSep_later`.
- **What actually blocks a `>`-strip is a missing `Timeless` on a `def`-wrapped `iOwn`.**
  Register it for *all* witnesses before the `icases`, since the existential variable is not
  yet bound — a `∀`-quantified `haveI` is picked up by instance search:
  ```lean
  haveI : ∀ m, BI.Timeless (AuthBorState (GF := GF) γ m) := fun m => by
    unfold AuthBorState iOwnLt; infer_instance
  ```
- **`▷?q P` is `laterN (Bool.toNat q) P`, and is not syntactically `▷ P` even at `q := true`.**
  Passing a `▷ box …` hypothesis to a premise written `▷?q box …` fails with the opaque
  `icases: cannot frame iprop(▷ box …)`. Fix: restate via
  `have hsi : <type spelled with ▷> := lem …` — defeq, so the ascription is accepted at
  elaboration, and `imod hsi $$ […]` then works. (Needed for `Lib.slice_iff` / `slice_split`
  / `slice_combine`.)
- **`imod` needs its term's type fully resolved before it runs.** `fupd_mask_mono`'s `E2` is
  implicit and only fixed by the goal, so `imod (h.trans (fupd_mask_mono hsub)) $$ …` dies
  with "`?m.360` is not a modality" — and `(E2 := …)` is *not* enough inside `imod`. Same
  `have`-with-explicit-type fix.
- **`later_intuitionistically [BIAffine PROP] : □ ▷ P ⊣⊢ ▷ □ P`** bridges a Rocq `▷ □ (P ↔ P')`
  hypothesis to iris-lean's `slice_iff`, whose premise is `□ (▷ (Q ↔ Q'))`. Pre-compose with
  `sep_mono_left later_intuitionistically.2`.
- **`▷ □ (P ↔ P')` uses the *BI* `iff`, not Lean's `Iff`** (confirmed by `pp.notation false`
  printing `later (intuitionistically (iff P P'))`). No `iprop(…)` wrapper needed, since `▷`/`□`
  already put the body in BI position. BI `iff` is BI-*implication*, not wand, yet the proof
  mode applies it like one: `icases Hiff with ⟨#H1, -⟩` then `iapply H1 $$ p`.
- **Plain term slots still need `iprop(…)`:** `Some (P ∗ Q)` and `slice Nbox sn (P ∗ Q)` must be
  written `some iprop(P ∗ Q)` / `slice Nbox sn iprop(P ∗ Q)`.
- **Re-packing an invariant transcribes almost literally:** `iexists` works under `▷`
  (`FromExists` through later), `iframe` lifts a non-later hypothesis into a `▷`-guarded
  conjunct, and `inext` strips `▷` from intuitionistic hypotheses. So Rocq's
  `iModIntro; iFrame; iNext; iExists …; iFrame` ports directly. `unfold <def>` works on the
  proof-mode *goal*; `iunfold <def> at H` on hypotheses.
- **`Iris.Std.PartialMap.dom m : K → Prop := fun k => (get? m k).isSome`** — a *predicate*, not
  a set. Rocq's `rewrite dom_insert_L, dom_delete_L, Hdom` ports as `funext x` +
  `congrFun hdom_old x` + `simp only [dom, …, get?_insert, get?_delete] at h ⊢` +
  `rcases Decidable.em … <;> simp_all`. Also available: `dom_eq_of_option_rel`,
  `dom_insert_iff`, `dom_map`.
- Rocq's `rewrite big_sepM_forall; iIntros (x R) "%Dm"; iApply "slices"` is unnecessary:
  `bigSepM_subseteq (Φ := fun k Q => slice Nbox k Q) LawfulPartialMap.delete_subset_self` does
  it in one step.
- `decide_eq_false_iff_not` / `decide_eq_true_eq` are the simp lemmas for Rocq's
  `bool_decide_eq_false` / `bool_decide_eq_true`.

### Resolved: the `outer_fake` "Rocq proof looks wrong" flag

An earlier port note suspected `outer_fake`'s Rocq script of consuming both `Delayed` tokens
in `delayed_agree` and then re-framing them. **The Rocq proof is fine.**
`iDestruct (lem with "[H1 H2]") as "%pure"` does *not* consume `H1 H2` when the conclusion is
persistent. The faithful port is

```lean
icases (BI.persistent_entails_right lem) $$ [$H1 $H2] with ⟨%pure, H1', H2'⟩
```

and it works even when the conclusion is `∃ x, ⌜φ⌝` (nested pattern
`⟨⟨%x, %⟨a, b⟩⟩, H1', H2'⟩`). This idiom unblocked six `inner_*`/`outer_*` proofs.

## Soundness accounting: "no `sorry`" ≠ "`sorryAx`-free"

A file can have zero `sorry` of its own and still depend transitively on an open lemma
upstream. **Report both.** Run `#print axioms <decl>` (then delete the block): a fully closed
result shows only `[propext, Classical.choice, Quot.sound]`; anything citing `sorryAx` is
resting on an upstream `sorry`. State which upstream lemma, so the chain is auditable.

## Opening an invariant under `▷`, and other late findings

From the `new_lt` / `reborrow` / `unnest` port (24 declarations, all proved).

- **`Iris.ProofMode.intoExists_later` DOES exist** (needs `[Inhabited α]`), so
  `icases H with ⟨%x, …⟩` *does* work on `H : ▷ (∃ x, Φ x)`. (An earlier revision of this guide
  claimed otherwise; that was wrong, and has been corrected — confirmed in anger by three
  independent ports.) When the instances are awkward to arrange you can instead route through
  `later_exists.2 : ▷ (∃ a, Φ a) ⊢ ∃ a, ▷ Φ a` plus `later_sep.1`; the reusable shape is a pair
  of local entailments `hopen` / `hclose` — see `Reborrow.inner_reborrow`.
  **`Inhabited (IProp GF)` / `Inhabited (GmapOf V)` / `Inhabited OutlivesSet` are not
  instances** — supply `haveI … := ⟨iprop(emp)⟩` / `⟨∅⟩`.
  (This and the earlier "`>` inside `icases` works" note are both true: the `>`-strip route
  works when the `Timeless` instances are registered; the `later_exists` route is for when
  they are not, or for non-timeless bodies.)
- **`iframe` does not pick up persistent (`□`) hypotheses** — it leaves the conjunct as a
  residual goal. Finish with an explicit `isplitl […]` + `iexact`.
- **`Persistent (∀ d, ⌜φ d⌝ -∗ Q d)` is unavailable**: `wand_persistent` lives in
  `BI/Plainly.lean` and needs `[Plain P]`, which `IProp GF` does not have. A Rocq proof that
  introduces such a thing as `#H` and uses it twice must either use it once per `isplit`
  branch (`∧`-split duplicates the spatial context) or re-derive it.
- **`rw` cannot see through the `bsGet`/`bmGet`/`bsInsert`/`mpGet` abbrevs** (keyed matching at
  instances transparency): `rw [Iris.Std.get?_delete_ne h]` fails with "Did not find an
  occurrence of the pattern". Either `simp only [bmGet, bmDelete, …]` first — `simp only`
  *does* see through them — or `rw [show <abbrev-level equation> from …]`.
- **`exfalso` inside the proof mode** is just `exact (h₁ h₂).elim`: the proof-mode goal is an
  ordinary `Prop`, so `False.elim` applies.
- **Bare `isplitr` = everything goes right** (equivalently `isplitl []` = nothing goes left),
  matching Rocq's bare `iSplitR`.
- `Inv.set_ind_strong` is best used in **term form** —
  `refine set_ind_strong (fun X => ∀ d, …) ?_ alive dead h₁ h₂` — rather than
  `induction … using`: it lets you keep hypotheses that do not depend on the generalised set
  outside the motive, sidestepping the `revert` fragility noted above.
- Names confirmed: `Iris.Std.LawfulSet.eq_subset`, `nonempty_iff` (= Rocq `set_choose_L`),
  `Iris.Std.LawfulPartialMap.insert_delete : insert (delete m i) i x = insert m i x`,
  `LawfulPartialMap.equiv_iff_eq`, `Iris.Std.PartialMap.subset_trans` (**not**
  `LawfulPartialMap.subset_trans`), `Option.map_eq_none_iff`, `Option.map_some`,
  `sep_exists_left`/`sep_exists_right`, `later_intro`, `fupd_intro`.
- Rocq `bool_decide_eq_true`/`_false` ⇒ `decide_eq_true` / `decide_eq_false` /
  `of_decide_eq_true`, applied after `simp only [invalidated]` to iota-reduce the `match`.

## Build-order note for agents

`check.sh` reads `.lake/build`, and **Lean's module resolution does not fall through
`LEAN_PATH` entries** — it commits to the first root containing a `VerusBelt/` directory. So
if your file imports a sibling module that the coordinator has not `lake build`-ed yet,
`check.sh` fails on the *import line* regardless of your file's content. Workaround: copy the
whole built tree to a scratch dir, compile the missing sibling into it, and **prepend** that
dir to `LEAN_PATH`. Report the situation so the coordinator can build and re-verify — do not
conclude your file is broken.

## The `update_helper2` template (lifetime RA updates)

From closing all 27 open proofs in `Ra.lean` (now 152/152, all `sorryAx`-free). Every
`iOwn_update`-shaped lifetime-RA proof fits one template:

```lean
refine (iOwn_update_op_op (F := constOF LtRa) (a' := <y as a • expr>) ?_).trans
  (bupd_mono (iOwn_op.mp.trans (sep_mono_right iOwn_op.mp)))
refine update_helper2 fun o a d g gs w wp lti => ?_
rcases o with _ | ⟨sa0, sd0⟩ <;> rcases g with _ | g0 <;> rcases w with _ | w0 <;>
  simp only [<the component defs>, LtRa.op_eq, LtRa.op', ltInv,
    LawfulSet.union_empty_left, LawfulSet.union_empty_right,
    Std.disjUnion_empty_left, Std.disjUnion_empty_right] at lti ⊢ <;>
  try exact lti.elim
obtain ⟨h1, h2, h3, h4, h5, hcm⟩ := lti
exact ⟨h1, h2, h3, h4, h5, consistentModulo_for_… hcm⟩
```

The triple `rcases` + `try exact lti.elim` leaves **exactly one** surviving case, and the
`simp only` normalises both `lti` and the goal into the six bare `ltInv` conjuncts.

- **`Iris.iOwn_update_op` / `iOwn_update_op_op` are Rocq's `own_update_2` / `own_update_3`**
  and save the `iOwn_op.mpr` prelude:
  `iOwn_update_op (h : a1 • a2 ~~> a') : iOwn γ a1 ∗ iOwn γ a2 ⊢ |==> iOwn γ a'`.
  Note the premise is right-nested `∗` while the update is **left**-nested `•`. `(F := …)`
  still has to be pinned.
- **A `Prop`-valued hypothesis whose implicit args appear only in a *later* explicit argument
  must be postponed.** `consistentModulo_for_update hdisj hcm` fails with "expected
  `isNotPermanentlyDead ?sd ?bs`" even though `hcm` determines `bs1`;
  `refine consistentModulo_for_update ?_ hcm` then `exact hdisj` works.
- **`simp only [… , ltInv] at lti` on a dead branch closes the goal itself**, so a following
  `exact lti.elim` errors "No goals to be solved". When the composed resource is literally
  `x.op' LtFail`, plain `exact lti.elim` alone works — the `match` reduces definitionally.
- **The "pure conclusion out of `iOwn ∧ iOwn`" trick extends past `False`:**
  ```lean
  by_cases hk : k ∈ sa
  · exact BI.pure_intro hk
  · refine (iOwn_and_discrete_total_false (F := constOF LtRa) (a1 := …) (a2 := …) ?_).trans false_elim
  ```
  (`false_elim` is a plain theorem; `pure_intro` is a `class BI` field, so `BI.pure_intro`.)
- **`P ⊢ ⌜∀ x, φ x⌝` out of per-element reasoning** (Rocq's `iIntros (x) "%H"` on a `⊆` goal):
  ```lean
  have hgoal : (iprop(∀ x : A, ⌜φ x⌝) : IProp GF) ⊢ ⌜lt ⊆ sa⌝ := pure_forall.mpr
  refine .trans ?_ hgoal; refine forall_intro fun x => ?_
  ```
  The `have`-with-explicit-type is required: `⊆` unfolds to `∀ x, x ∈ A → x ∈ B` only by
  defeq, which `refine`/`exact` accept but unification against `pure_forall` does not solve.
- **`⌜φ⌝ ∗ Q ⊢ R` needs `sep_and` first** (`pure_elim_left` is stated for `⌜φ⌝ ∧ Q`):
  `sep_comm.mp.trans (sep_and.trans (BI.pure_elim_left fun h => …))`.
- **`BI.persistent_entails_left (h : P ⊢ Q) [Persistent Q] : P ⊢ P ∗ Q`** mirrors the
  documented `_right`. For a `∀`/wand-shaped target (which is *not* persistent), the
  persistent witness must be the `own` of the **core**: register
  `haveI : ORA.CoreId (… : LtRa) := ⟨rfl⟩` plus
  `haveI : Persistent (iOwnLt …) := by unfold iOwnLt; infer_instance`, and introduce the
  `∀`/wand afterwards.
- **The `insert`-instance clash bites at any `ExtTreeSet`, not just `PosSet`.**
  `FiniteSet.set_ind` produces a goal whose `insert` is `LawfulSet.instInsert`, while an
  `insert x X` you write yourself elaborates to `ExtTreeSet.instInsertOfTransCmp`; they are
  not `rw`-compatible. Fix: `rw [LawfulSet.insert_union]` on the goal first, then state every
  auxiliary fact with `{x} ∪ X` and use `bigSepS_union` + `bigSepS_singleton`.
- **`Iris.BI.BigSepS` must be qualified** if the file only has `open Iris Iris.BI` — the
  `[∗set]` *notation* works without the `open`, but the lemmas need
  `Iris.BI.BigSepS.bigSepS_delete/_union/_singleton`.
- **`PredInfinite.exists_ge`** bridges `PredInfinite I` to `iOwn_alloc_strong`'s
  `∀ N, ∃ k, N ≤ k ∧ P k` — they are *not* the same shape, and `iOwn_alloc_strong` does not
  take a `PredInfinite`. Also `PredInfinite.true`, `PredInfinite.not_mem`.
- **Caveat to "do not reprove":** a Rocq file's declaration order can put the lemma you want
  *after* its use site (e.g. `bigSepS_alive_equiv_own` precedes `mult_list_to_set_disj_in`).
  Re-deriving a 3-line fact locally is correct there; do not reorder the file.
- `linter.unusedSimpArgs` reports line:col of the offending lemma token, which makes a
  mechanical clean-up loop over `check.sh` output practical.

## `map_imap`, symbolic `▷?b`, and `dsimp only`

From the `expire_lt.v` port (19/19 declarations, all `sorryAx`-free).

- **stdpp's `map_imap` is `Iris.Std.bindAlter`** — a *field* of `class PartialMap`
  (`bindAlter : (K → V → Option V') → M V → M V'`), same argument order as stdpp,
  characterised by
  `LawfulPartialMap.get?_bindAlter : get? (bindAlter f m) k = (get? m k).bind (f k)`.
  `PartialMap.map`/`filterMap`/`filter`/`intersectionWith`/`differenceWith`/`zipWith` are all
  derived from it. **stdpp's `map_lookup_imap` / `map_imap_empty` / `map_imap_insert` /
  `map_imap_delete` have no counterparts** — re-derive the ones you need.
  stdpp's `from_option f d o` is `Option.elim o d f` — **the argument order flips**.
- **`▷?false X` *is* `rfl`-equal to `X`.** The earlier `▷?q`-pinning note over-generalises: a
  type-ascribed `have` with the plain (no-`▷`) form is accepted at `q := false`
  (`example (X : IProp GF) : iprop(▷?false X) = X := rfl`). The trap is specifically the proof
  mode's *syntactic* framing, not defeq.
- **Framing past a *symbolic* `▷^[n]`.** First try plain `inext`: it **does** handle a symbolic
  `▷?b` (`laterN (Bool.toNat b)`), both introducing and stripping, so Rocq's
  `iMod "X". iModIntro. iNext. iMod "X".` often ports literally as
  `imod X; imodintro; inext; imod X`. Only if that fails, use the explicit frame lemma
  (a `▷?b` goal where `inext` and `cases b` are both awkward):
  ```lean
  private theorem laterN_frame_trans {n : Nat} {A B R : IProp GF} (h : iprop(A ∗ R) ⊢ B) :
      iprop((▷^[n] A) ∗ R) ⊢ ▷^[n] B :=
    (sep_mono_right (laterN_intro n)).trans ((laterN_sep n).2.trans (laterN_mono n h))
  ```
  This ports Rocq's `iModIntro; iNext; iMod "X"; iModIntro` under a `▷?b`. **Key trick:
  `iapply` it leaving `B` a metavariable** — because `B` is solved *from* the goal, this
  sidesteps the "`iapply` does not unfold plain `def`s" problem. (If you instead *state* `B`
  with a `def` folded while the goal has been `simp only`-expanded, `iapply` fails.) The
  explicit `h` argument becomes the **first** subgoal, the proof-mode goal second.
- **`dsimp only` (no lemmas) iota-reduces a `match` on a literal constructor inside a
  proof-mode goal**, hypotheses and conclusion together. This is what makes `outerInv`'s
  `match opt_k with …` tractable after `subst`/`rcases`: without it, `rw` fails with "Did not
  find an occurrence of the pattern" even though `iexact`/`imod` still work (they unify up to
  defeq).
- **`have h := lemma args` with no expected type leaves `GF` a metavariable** →
  "typeclass instance problem is stuck: `BoxG ?m`". Pin it:
  `have hkill := inner_kill_lt_maybe_swell (GF := GF) (hlc := hlc) …`.
- **Rocq `Proof using` changes a lemma's arity.** `unborrow.v` ends `inner_unborrow_atomic`
  with `Proof using invGS_gen0 Σ γ γd γo`, which forces Rocq to generalise over the *unused*
  `γd`; the Lean port generalises only over the names the statement mentions. So the Lean
  lemma takes two ghost names where Rocq's takes three. **Expect this off-by-one on any Rocq
  lemma with a `Proof using` clause** — check the Rocq `Proof using` list, not just the
  statement.
- The `hopen`/`hclose` invariant-opening pair **has to be re-stated per lemma** — which
  conjuncts of `innerInv` sit under `▷` versus timeless-stripped differs between call sites.
  Mechanical, but not copy-pasteable.
- Names confirmed: `LawfulPartialMap.equiv_iff_eq`, `get?_bindAlter`,
  `get?_union` (`= (get? m₁ k).orElse (fun _ => get? m₂ k)`),
  `LawfulFiniteMap.induction_on`, `BI.BigSepM.bigSepM_lookup` (its
  `TCOr (∀ k v, Affine (Φ k v)) (Absorbing (Φ i x))` resolves automatically at `IProp GF`),
  `Affine.affine : P ⊢ emp` (how Rocq's affine `True ⊣⊢ emp` ports), `and_congr_right'`,
  `of_decide_eq_false`.

## Closing large invariant-manipulation proofs

From closing the four biggest `lifetime_full.v` scripts (`Lifetimes.lean` is now 104/104,
all `sorryAx`-free).

### Tooling

- **`check.sh` accepts an absolute path to a file outside the repo root.**
  `./check.sh /tmp/scratch.lean` type-checks normally (it `cd`s to `$ROOT` and only needs
  `LEAN_PATH` for imports). This is the clean way to iterate on one logical file from several
  places at once without adding throwaway modules under `VerusBelt/`.
- **`trace_state` works inside the iris-lean proof mode** and prints the Lean context *plus* a
  readable `□H :` / `∗H :` proof-mode context and the fupd goal with its masks. A 500-line
  proof is best built by `trace_state; sorry`, diffing against the Rocq `iDestruct` state.

### Proof mode

- **`unfold <def>` with no `at` also rewrites the proof-mode *hypotheses*** (the whole
  `Entails` is one Lean term — same as the documented `rw` behaviour). Symptom of forgetting: a
  later `iunfold <def> at H` fails with "failed to unfold", because `H` was already unfolded.
- **`#` IS allowed inside an `icases ⟨…⟩` pattern** (unlike `iintro`): `icases H with ⟨-, #X, -⟩`
  works, as does `iintro #⟨A, B, C⟩`.
- **`>` is `icases`-only.** It works nested inside an `icases ⟨…⟩` pattern but **not** inside an
  `iintro` pattern: `iintro ⟨⟨HP2, >T⟩, -⟩` fails with "is not a modality". Split it —
  `iintro ⟨PT, -⟩` then `icases PT with ⟨HP2, >T⟩`.
- **A `-` in the *middle* of an `iintro` list drops a wand premise** — `iintro %t0 - C` is the
  port of Rocq's `iIntros (t0) "_ C"`.
- **`icases H with ⟨-, >%hp⟩`** on `H : ▷ (A ∗ ⌜φ⌝)` inside a fupd goal distributes the `▷`,
  strips it off the timeless pure conjunct, and moves it to the Lean context in one step — the
  port of Rocq's `iDestruct "X" as "[X1 >%H]"`.
- **`iapply lem` with `lem : ⊢ A -∗ B -∗ C -∗ D -∗ E` does not give usable per-premise bullets**
  once the premises are *spatial*: the bullets appear but the hypotheses are not in them
  ("unknown hypothesis"). `Tactics.lean`'s 2-premise tests pass only because those hypotheses
  are persistent. For ≥3 spatial premises use `sep_of_wandₙ` + `imod lem $$ [$H1 $H2 $H3 $H4]`.
- **Re-packing `▷ (∃ x, A ∗ B ∗ C)`** needs nothing exotic: `iexists x` then `isplitl […]` works
  through `fromExists_later` / `fromSep_later`, with `inext` for a non-latered conjunct. See
  `Iris/ProofMode/InstancesLater.lean` for the full `from*_later` family.
- **Discharging a `⌜φ⌝ -∗ Q` premise of a `∀`-quantified proof-mode hypothesis:** manufacture
  the pure hypothesis first — `ihave Pin : (iprop(⌜φ⌝) : IProp GF) $$ []`, `· ipureintro; exact h`
  — then `ihave Og := Oall $$ %(a, b) Pin` does the ∀-elim and wand-elim together.
- **`BI.persistent_entails_right (delayed_agree …)` is *the* "agree without consuming" move.**
  For lemmas whose premise is an `∧` (`lt_state_alive`, `LtState_disjoint`), pre-compose with
  `sep_and`:
  `have hpure : iprop(LtState … ∗ Alive …) ⊢ ⌜k ∈ sa⌝ := sep_and.trans (lt_state_alive …)`,
  then wrap. Faithful port of Rocq's `iAssert (⌜…⌝)%I as "%h". { iApply lem. iSplit; iFrame. }`.
- **`Timeless (Outlives γo o)` must be registered by hand**
  (`haveI : ∀ o, BI.Timeless (Outlives (GF := GF) (oName GF) o) := fun _ => by unfold Outlives; infer_instance`),
  else a `>`-strip fails with "is not a modality". `£ 1` *is* timeless out of the box.
- **`wand_entails`, not `sep_of_wand₂`, is the adapter for a lemma stated `A ∗ B ={E}=∗ C`** —
  that notation is a *single* wand with a `∗` premise.
  `(wand_entails lem).trans (fupd_mask_mono h)` ports Rocq's
  `iDestruct (lem with "[a b]") as "x"; iMod (fupd_mask_mono with "x")`.

### Terms, sets, masks

- **Hoist big `iProp`-valued propositions** with
  `obtain ⟨A, hA⟩ : ∃ A : IProp GF, A = iprop(…) := ⟨_, rfl⟩`, then `rw [hA]` to expand on
  demand. This is the practical substitute for the missing `set` tactic. Expanding later with one
  `rw [hB]` rewrites the *whole* `Entails`, hitting both the hypothesis you want to `icases` and
  the `back` wand you must re-close — exactly right for invariant reopening.
- **`subst <var>` names the variable to eliminate and so forces the direction; `obtain ⟨rfl, rfl⟩`
  guesses, and guesses wrong.** It will happily eliminate your *theorem binder* in favour of a
  freshly-introduced witness, breaking everything downstream with "Unknown identifier". Use
  `obtain ⟨h1, h2⟩ := …; subst k2; subst a2`.
- **Set splitting without the self-rewrite hazard:** `rw [← LawfulSet.subset_union_diff h]` on the
  *goal* also rewrites the `sa` inside `sa \ κ`. State the split forward and rewrite the
  hypothesis instead — `have hu := bigSepS_union … hdisj; rw [LawfulSet.subset_union_diff ksa] at hu`
  — then a type-ascribed `have hsp : llftAliveDef' sa ⊣⊢ iprop(… ∗ …) := hu`, which re-folds the
  `def` for free so `icases hsp.mp $$ Alv` / `iapply hsp.mpr` need no `iunfold`.
- **Mask arithmetic recipe** (all at the root namespace): `nclose_subseteq N x : ↑(N.@x) ⊆ ↑N`,
  `nclose_subseteq' x h`, `ndot_ne_disjoint N (hxy : x ≠ y)` — **the `x ≠ y` on string literals
  closes by `by decide`** — plus `LawfulSet.subset_trans`, `LawfulSet.disjoint_subset_left/right`,
  and `subset_diff_of : X ⊆ Z → X ## Y → X ⊆ Z \ Y`, which is the shape *every* Rocq
  `↑N ⊆ E ∖ ↑N'` obligation factors into. A union mask is easiest by
  `intro x hx; rcases LawfulSet.mem_union.mp hx …`. `exact` sees through the namespace `def`s —
  no `unfold`.
- **`Iris.Std.FiniteSet.fresh [InfiniteType A] (X : S) : ∃ a : A, a ∉ X`** ports stdpp's
  `fresh`/`is_fresh` in one step (better than the `List.fresh (toList X)` + `mem_toList` route
  documented earlier).
- **Every Rocq `guards_*_additive` instantiated with a literal `0` in the left slot needs a
  wrapper.** `guards_cancel_or_by_chaining_additive` at `n := 0` yields `0 + m`, which Lean does
  not reduce (Rocq's `Nat.add` recurses on the first argument, Lean's on the second). One line:
  `rwa [Nat.zero_add] at h`.

### Multisets and `auth` dealloc

- **There is a `MultiSet` instance-path clash, same family as `∪`/`Insert`.** `⊎` at the concrete
  `ListPerm Lft` elaborates through `ListPerm.instMultiSet`, while every generic lemma is stated
  through `LawfulMultiSet.toMultiSet`. They *are* defeq, so `exact`/`have` work, but `rw` and
  direct term application fail with a "Type mismatch" whose two sides pretty-print identically.
  Fix: a type-ascribed `have` first, then `rw`.
- `ListPerm.ofList (a :: l) = {a} ⊎ ofList l` and `ofList (l₁ ++ l₂) = ofList l₁ ⊎ ofList l₂` are
  both **`rfl`** (via `disjUnion_ofList`); `ofList [] = ∅` is `rfl`; `ofList l₁ = ofList l₂` from
  `l₁.Perm l₂` is `Quotient.sound hp`. Together these port Rocq's
  `rewrite fmap_app, list_to_set_disj_app` and `left_id_L`.
- **Rocq's `own_update_2 … auth_update_dealloc … gmultiset_local_update` is exactly**
  `Iris.iOwn_update_op (Iris.Auth.auth_update_dealloc (Iris.LeibnizMultiSet.localUpdate h))`
  with `h : X ⊎ Y' = X' ⊎ Y`. The unit obligation discharges itself (`HasUnit.unit` at
  `LeibnizMultiSet MS` reduces to `ofSet ∅`, so `Y' := ∅` unifies definitionally — state the
  `LocalUpdate` as a type-ascribed `have` to be safe). `auth_update_dealloc` wants `[OrdIncN A]`,
  which `LeibnizMultiSet` gets free via `CMRA extends IsInc`.
- **Rocq's `filter_app_complement` is `List.filter_append_perm`** in Lean core. With
  `Iris.BI.BigSepL.bigSepL_perm (hp : l₁.Perm l₂)` and `bigSepL_append`, Rocq's
  `rewrite -HE2; rewrite big_sepL_app` ports directly. `of_decide_eq_false (by simpa using h)`
  converts the `(!decide p) = true` side back to `¬p`.

### Using the ported `leaf_*` tactics in anger

`Tactics.lean`'s macros work. `llftl_incl_dead_implies_dead_unswell_later` transcribed from the
Rocq script essentially line-for-line: `leaf_hyp g rhs to Q as g2`, `leaf_hyp g mask to E as g2`,
`leaf_goal lhs to Q`, `leaf_by_sep` all behaved, with pure side goals arriving **first** as
documented. Two caveats:

- the `term:max` slots must be parenthesised — `(iprop(False) : IProp GF)`, `(↑NllftG : CoPset)`,
  `(llftAliveDef' (GF := GF) κ)`;
- after `leaf_by_sep` you still need `simp only [BIBase.laterN, Nat.repeat]` before `iintro`,
  even at `n = 0`.

`leaf_open` / `leaf_open_laters` are **not** usable when `P = True` with no hypothesis of that
type in context (their `sel` slot wants one). Use `imod (sep_of_wand₂ (guards_open …)) $$ [$g]`
there; a `leaf_open … with [] as …` variant would close the gap.

## `ghost_map`, later credits, and test-porting notes

From the `lifetime_special_tests.v` + `guarded_bor_tests.v` port (13/13 declarations stated
faithfully; 10 proved, 3 recording a propagating instance deviation — see below).

**`ghost_map` is fully ported upstream** at `Iris/Instances/Lib/GhostMap.lean`:
`Iris.GhostMapG GF K V H` with `H : outParam (Type → Type)` and `[LawfulFiniteMap H K]`;
`ghost_map_auth γ dq m` (notation `γ ↪●MAP m`), `ghost_map_elem γ dq k v` (`γ ↪◯MAP[k] v`),
plus `ghost_map_lookup/insert/delete/update/alloc*` and big-op versions. All `@[rocq_alias]`ed,
so they *are* in `porting_map.txt`. Rocq `γm ↪[γ] t` ⇒ `ghost_map_elem γm (DFrac.own 1) s t`.
**The map type must be named as an `abbrev` because it is an `outParam`:**
`abbrev NatMap : Type → Type := fun V => Std.ExtTreeMap Nat V compare`.
`m !! s` ⇒ `get? m s`; `<[s:=t]> m` ⇒ `insert m s t`; `delete s m` ⇒ `delete m s`;
`lookup_insert` ⇒ `LawfulPartialMap.get?_insert_eq rfl`; `lookup_delete_ne` ⇒
`get?_delete_ne (h : k ≠ k')` — **key first, then the looked-up key**.

- **`lc_split` will not split a numeral.** `lc_split.mp` against `£ 6 ⊢ £ 1 ∗ £ 5` fails with a
  type mismatch that also shows two instance paths (`BILaterCredits.toLaterCredits` vs
  `uPred_bi_lc.toLaterCredits`). Working idiom:
  ```lean
  have hsp : (iprop(£ (6 : Nat)) : IProp GF) ⊢ iprop(£ (1 : Nat) ∗ £ (5 : Nat)) :=
    (lc_split (PROP := IProp GF) (n := 1) (m := 5)).mp
  icases hsp $$ Lc with ⟨Pre, Lc⟩
  ```
  `lc_split`, `lc_zero`, `lc_fupd_elim_later` are **class fields** and are **not** in
  `porting_map.txt`. `lc_fupd_elim_later (E := …)` needs its mask given.
- **Bare vs `$` spec arguments, refined once more:** `imod lem $$ [H]` (bare) creates the
  premise subgoal **and leaves `H` usable inside it**; `[$H]` frames and *consumes* `H`. Rocq's
  `iMod (lem with "[H]")` is always the **bare** form. Getting it wrong is quiet — the lemma
  just succeeds and your next bullet silently runs on the main goal, erroring ~10 lines later.
  With several bracketed premises the subgoals arrive **in premise order, before** the
  proof-mode continuation.
- **`iexfalso` works on a `fupd` goal**, and `iapply <entailment-into-False>` then reduces it to
  that entailment's LHS — the clean port of Rocq's `iDestruct (own_valid_2 …) as %[]`.
  Conversely `iexact Hfalse` against `|={E₁,E₂}=> False` fails; prefix with `iexfalso`.
- **`iapply` cannot see through a plain `def` around `guards`** (e.g. `llftIncl`). Where
  `iunfold` has nowhere to apply, restate in guard shape with a type-ascribed `have`, which
  forces the unfolding at elaboration.
- **`fupd_mask_subseteq` + a `Restore` hypothesis beats `imod` when several consecutive steps
  happen at the smaller mask** — it avoids spelling out the big intermediate `|={E}=> …` type
  that `imod` would demand. For a *single* step, `(wand_entails lem).trans (fupd_mask_mono h)`
  is still shorter.
- Misc confirmed: `Iris.inv_acc`'s closing wand concludes `True`, not Rocq's `emp` (same at an
  affine BI). `ndot_ne_disjoint nroot (by decide)`. `LawfulSet.union_subset_left/right` are the
  `↑N ⊆ ↑N ∪ ↑M` workhorses. `Option.noConfusion h` does not apply to `some t = none` at
  `Option Nat` (universe metavariable) — use `cases h`.

## The `Nmain`/`NllftO` invariant-opening template

The lifetime-layer counterpart of the `update_helper2` template. Every `Nmain`/`NllftO`
workhorse in `Borrows.lean` fits it:

```
unfold llftCtx llftCtxDef <the defs in the statement>
iintro #⟨Other, Ctx, Octx⟩ …
imod (Iris.inv_acc (E := E) (nllftO_sub hmask)) $$ Other with ⟨OInv, Hclose⟩
icases OInv with ⟨%outlives, Lc, >Delay, O⟩
imod (sep_of_wand₂ (guards_open True <Nmain body> (E \ ↑NllftO) ↑Nmain
    (nmain_sub_outer' hmask))) $$ [$Ctx] with ⟨J, back⟩
icases J with ⟨%sa, %sd, %blocked, State, Alive, Ou, Blo, Spec⟩
imod (make_everything_alive … (nbox_sub_inner' hmask)) $$ State Alive Ou Delay Spec with …
have hX : <sep of inputs> ⊢ iprop(|={(E \ ↑NllftO) \ ↑Nmain}=> <sep of outputs>) :=
  (wand_entails (outer_* …)).trans (fupd_mask_mono (nbox_sub_inner' hmask))
imod hX $$ [$…] with …
ihave Qq : <Nmain body> $$ […]            -- re-pack
· …
· imod back $$ Qq with -
  ihave Hback : iprop(▷ <NllftO body>) $$ [Lc Delay' O]
  · …                                     -- `inext; iexact Delay'` for the timeless half
  · imod Hclose $$ [$Hback] with -
    imodintro; …
```

The `E`-relative mask lemmas (`nllftO_sub`, `nllftG_sub_outer'`, `nmain_sub_outer'`,
`nbox_sub_inner'`, `box_usr_sub_inner`) live in `Borrows.lean`'s `Masks` section. **They, and
`Lifetimes.lean`'s `private` namespace facts, are re-derived in every downstream file — worth
making public in a cleanup.**

### `$$` argument forms: the final word

Three distinct behaviours, all load-bearing:

| form | meaning |
| --- | --- |
| `$$ [$H]` | **frames** `H` into a *single* premise; consumes it |
| `$$ [H]` | creates a subgoal for a *single* premise, with `H` usable inside it |
| `$$ H1 H2 H3` | **positional** — one argument per wand in a chain `⊢ A -∗ B -∗ C -∗ …` |

- **`[...]` is ONE premise.** `imod lem $$ [$H1 $H2 $H3]` is for a single premise that happens
  to be a 3-fold `∗`; for a wand *chain* you must write `imod lem $$ H1 H2 H3`. Getting it
  wrong gives the misleading `icases: cannot frame …`.
- **The bracketed form runs `IntoWand` typeclass search *before* unification.** When the
  lemma's premise contains metavariables (e.g. a `BI.and_intro (and_elim_l) (and_elim_r.trans …)`
  chain), `$$ [$H]` either fails with `IntoWand type class synthesis failed with …?m…` or
  silently binds nothing (symptom: "Unknown identifier" on the *next* line). The **positional**
  `$$ H` form succeeds, because framing `H` solves the metavariables first.
- **`iapply <metavariable-heavy entailment>` then `iexact H` is the robust fallback**:
  `iapply` defers the premise to a fresh goal and `iexact`'s `isDefEq` assigns the
  metavariables structurally.

### A reusable replacement for Rocq's `sep_exist_r` / `and_exist_l` blobs

```lean
private theorem and_sep_exists_elim {X} (P C R : IProp GF) (Ψ : X → IProp GF)
    (h : ∀ a, iprop(P ∧ (Ψ a ∗ C)) ⊢ R) : iprop(P ∧ (iprop(∃ a : X, Ψ a) ∗ C)) ⊢ R :=
  (and_mono_right sep_exists_right.mp).trans (and_exists_left.mp.trans (exists_elim h))
```

`Ψ` is solved by unification, so `refine and_sep_exists_elim _ _ _ _ fun a => ?_` applied once
per existential replaces the whole Rocq `rewrite bi.sep_exist_r; setoid_rewrite …;
rewrite bi.and_exist_l; setoid_rewrite …` sequence.

### More

- **`simp only [reduceIte]` reduces `if (true : Bool) = true then A else B`; `dsimp only` does
  not** ("made no progress"), and nor does a hand-written `show … from rfl` (the `Decidable`
  instance does not match syntactically). Beware `reduceIte` also rewrites `⌜true = true⌝` to
  `⌜True⌝`, so a following `ipureintro` closes with `trivial`, not `rfl`.
- **`box_alloc` resolves to `Iris.box_alloc`, not the fork's**, even with
  `open Iris hiding box slice` + `open VerusBelt.Guarding.Lib (slice box)` — only `box`/`slice`
  are hidden/aliased, **not the lemmas**. Write `Lib.box_alloc`. (The fork's also produces
  `box N ∅ iprop(emp)` where Rocq's gives `box N ∅ True`.)
- **`Iris.BI.BigSepM` needs its own `open`** — a file that opens `BigSepS`/`BigSepL` still needs
  the `Iris.BI.BigSepM.` prefix.
- `BI.pure_mono (fun h => h.2.1)` fails with "Type of `h` is not known" when the source `φ` is
  pinned only later in the chain — annotate the binder.
- **`[∀ x y z, Persistent (S x y z)]` for a lambda `S` gets stuck on the beta-redex.**
  `fun _ _ _ => inferInstance` gives "stuck: `Persistent ((fun sa _ _ => …) x y z)`";
  `fun sa _ _ => (inferInstance : Persistent (<beta-reduced form>))` works — the ascription
  forces the reduction.
- `Iris.Auth.auth_update_alloc [OrdIncN A] (hup : (a, unit) ~l~> (a', b')) : ● a ~~> ● a' • ◯ b'`
  is Rocq's `auth_update_alloc`; `LeibnizMultiSet.localUpdate (h : X ⊎ Y' = X' ⊎ Y)` is
  `gmultiset_local_update`. `LeibnizMultiSet.ofSet (∅ : MS)` in the `unit` slot is accepted by
  defeq.
- **`guarding.internal.auth_frag_util.auth_frag_incl` already does the whole `View`-level case
  split** that a hand-written `auth_*_and_incl` would redo — check it before reproving.
- `simp [HasOp.op] at h` is how you reduce an `Option` `•` (`simp only [op, optionOp]` fails
  with "Unknown identifier `op`" — the class is `Iris.HasOp`, the `@[simp] def` is
  `Iris.optionOp`).
- `DFracAgree.mk_valid : ✓ mk d a ↔ ✓ d` is the only usable route to `✓ (Frac.mk 1 a)` for
  `iOwn_alloc` — the anonymous constructor is rejected because `✓` goes through the
  bundled-functor ORA instance.
- `later_exists_except0 : ▷ (∃ a, Φ a) ⊢ ◇ (∃ a, ▷ Φ a)` **needs no `Inhabited`** and is the
  right port of Rocq's `bi.later_exist_except_0` when `Inhabited` is unobtainable.
- `rw [h.to_eq] at H` on a proof-mode hypothesis fails ("Unknown identifier `H`") — bare
  `rw [h.to_eq]` rewrites the whole `Entails`, which is what you want.
- `injection h with h1 h2 h3 h4` does **not** accept `_`/`-` placeholders; name every field.
  `rcases` on a multi-field constructor needs `⟨…⟩`, not `-`.

### Fast iteration on a large file

A scratch `/tmp/probe.lean` that is `module` + `public import`s the *already-built* target
module and restates the one open lemma as an `example` (replicating the section's `variable`
block) checks in **~2 s versus ~25 s** for the real file, and the built `.olean` still supplies
every already-closed helper. `check.sh` accepts absolute paths outside the repo. Develop there,
paste in when green.
