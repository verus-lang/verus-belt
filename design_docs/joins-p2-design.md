# Joins, Possibility 2: `Either` places

Status: design evaluation; not planned for now (candidate follow-up to P3 if the number of signatures grows too large).

Design evaluation only (no code changes, no builds). Written 2026-12-14 against `main` at `6441a2e5`. Paths are relative to `src/lambda_verus/typing/` unless stated otherwise. Companion
documents: `joins-p3-design.md` (P3); P1 is evaluated separately.

## 0. Verdict

P2 is worth doing, but at the **granularity of a whole context element**, not as a new `lty`
constructor nested in the tree:

- **Element-level Either (recommended).** A new context element `p ◁ Φ₁ ⊕ Φ₂`, with refinement
  `sumₛ 𝔄 𝔅`. Its ownership is `Φ₁ x` for `inl x` and `Φ₂ y` for `inr y`. So the witness is the
  element's own refinement. The spec sees it as a `match`/`if`. There is no ghost state, no
  runtime discriminant and no new `lty` constructor. Every existing rule applies to each branch
  through about ten meta-rules (`tctx_incl`, `typed_instr`, `typed_ctx_instr`, `unblock_tctx`,
  `resolve_tctx`, `resolve_unblock_tctx`, `typed_body`). Each meta-rule is proved by a case on
  the refinement.
  - It covers every acyclic join case in the brief, partial overlaps and differently shaped
    trees included, at any root (owned locals, `&uniq` roots, views). It works because each
    branch is a complete `vplace_own` with its own `lty_rfn`, receipts and `lty_wf`.
  - No printed statement changes.
  - Estimate: about 5–8 days, about 1,000–1,800 lines, most of it examples.
- **Nested `EitherLty` (an `lty` constructor; not recommended now).** It hits a structural
  obstacle: a place's refinement is computed statically, `lty_rfn lt x ζm q` (lpath.v:196), so a
  ghost choice cannot select the branch's refinement. A runtime witness would make it
  `SumAnyLty`/`MaybeMoved` again. It is feasible only for leaf-vs-leaf branches, with a
  ghost-choice element as in `MaybeMoved` and special refinement handling. It costs about as
  much as `SumAnyLty` S1–S3 (10–15 days), and it buys only factoring: linear size instead of a
  product. Keep it as a later option if blow-up shows up in practice.

The key semantic observation: rustc's borrow check at joins is **per place** (a union of loans,
and maybe-initialised data flow), and it is **path-insensitive**. An operation after a join is
accepted iff it is accepted against every loan that may be live, and the place must be
definitely initialised. That is exactly "apply the operation to every branch of each place's
Either", with no correlation between places. So uncorrelated, element-level Eithers accept what
NLL accepts. The spec is still path-sensitive, because the tags are refinements. The
correlation between the tags of different elements (`a` and `x` are both `inl` on the then-path)
is visible to the VC through the jumps.

What P2 does **not** solve:
- different lifetime contexts `L` at a join (`type_jump` needs the continuation's `L` exactly,
  cont.v:21);
- operations whose *program* differs per branch (drop elaboration of `OfTy` vs `Moved`, case on
  a sum at different variants). Those still need a runtime witness. The Either converts into
  `MaybeMoved` or `SumAnyLty` first (collapse rules, §4.4);
- loops whose states grow without bound (reborrow chains).

## 1. How joins work today

### 1.1 Continuations

- `typed_body E L I C T e tr` (programs.v:15). A continuation entry `k ◁cont{L', I', T'} trk`
  has one context `T' : vec val n → tctx 𝔅l`, one `L'`, one `I'` and one transformer
  (cont_context.v:14-33).
- `letcont` is `type_cont_norec` (cont.v:62). The closure form is `type_cont_val` (cont.v:79).
  There is **no recursive-continuation rule**, so loops are not typed today.
- `type_jump` (cont.v:21) needs the same `L` (`k ◁cont{L, I, T'} tr ∈ C` with the jumping
  body's `L`). It extracts `T' vl` from the current context by `tctx_extract_ctx`, which is a
  `tctx_incl` (type_context.v:295), and resolves the rest (`resolve_tctx`). `type_jump_ctx`
  (cont.v:53) needs the context exactly.
- So a join requires every jumping path to convert its context, through `tctx_incl`, into the
  same `T'`, with the same `L` and `I`.

### 1.2 Context elements are semantic

- `tctx_elt 𝔄 := TCtx_sem p Φ`. Its interpretation is `∃ v, eval_path p = Some v ∗ Φ x tid v`
  (type_context.v:90).
- A place element is `p ◁ₗ lt := TCtx_sem _ p (vplace_own lt)`, with refinement
  `vplaceₛ 𝔄 = 𝔄 * blk_mapₛ` (vplace.v:36). For an owned root it is `oplace_own n lt`
  (vplace.v:51), which contains `⧗(lty_num_receipts lt 0 0)` and
  `vroot_bown lt (lty_rfn lt x₀ ζm [])`.
- So **the refinement and the receipts of a place are functions of its `lty`**, computed from
  the element's refinement `(x₀, ζm)`.
- All the judgments that rules produce are semantic statements quantified over the refinements:
  `tctx_incl`, `typed_instr`, `unblock_tctx` (type_context.v:370), `resolve_tctx` (:135) and
  `resolve_unblock_tctx` (:327). A rule that cases on an element's refinement and dispatches to
  per-case premises is therefore always provable. Precedents: `type_if_val`, `type_if_dflag`
  (drop_flag.v:234), `tctx_incl_oplace_sumany_elim`.

### 1.3 Existing restricted Eithers

| | witness | scope | operations |
|---|---|---|---|
| `SumAnyLty EL lts` (ltype.v; place_sum_any.v; place_sum_any_deep.v) | the **runtime discriminant**, i.e. the variant of the value, so the refinement selects the component (`prfn_sum j …`) | joins of paths that opened **different variants** of an enum; owned positions and below `&uniq` (deep) | join `tctx_oplace_sum_sumany`; case `type_case_oplace_sumany` (runtime `GetDiscr`, needs `sumany_discr`); meta-rules: elim `tctx_incl_oplace_sumany_elim`, map, unblock `unblock_tctx_oplace_sumany`; resolve; forget; `edt_ok_enum_any` |
| `MaybeMoved φ ty` (maybe_moved.v, drop_flag.v) | a **ghost name** `φ`: half of a `dfrac_agree` token, whose other half is held by a **runtime** flag element `f ◁ᵇ{φ, true} o`, so the flag's memory mirrors the choice | `OfTy ty` vs `Moved ty` only; owned positions outside views; sized | intro/elim with a known flag; `type_if_maybe_moved` (runtime test); resolve and forget; `ECond` in drop elaboration |

Both are Eithers whose witness can be tested **at run time**. That is why they can type code
that differs per branch (drop glue in one branch, nothing in the other). Neither applies when
the branches differ only in *ghost* state: blocked by `&uniq` vs `&shr`, blocked at `κ₁` vs
`κ₂`, blocked vs not.

### 1.4 What is impossible today

All of these have **the same folded type and the same runtime state** on both paths. They
differ only in the ghost status of a place. Neither `SumAnyLty` nor `MaybeMoved` applies, and no
`tctx_incl` relates the two states. Today the only way out is to end the lifetime before the join
on each path, which is impossible when a reference is used after the join.

| # | Rust (κ alive after the join) | path 1 | path 2 |
|---|---|---|---|
| J1 | `let r: &T = if c { let m = &mut a; m.f(); &*m } else { &a }; use(r)` | `a: UniqBlocked ty κ` | `a: ShrBlocked (OfTy ty) κ` |
| J2 | `let r: &mut i32 = if c { &mut a.0 } else { &mut a.1 }` | `a: StructLty [UB; OfTy]` | `a: StructLty [OfTy; UB]` |
| J2' | `if c { x = &mut a.0 } else { y = &a.1 }`, with `x` and `y` used later on their own paths (for example after a re-test of `c` that Rust rejects, so they are not used) | `[UB; OfTy]` | `[OfTy; SB(OfTy)]` |
| J3 | `let r: &T = if c { &*(&mut a) } else { &a.0 }` (shapes differ) | `a: UB ty κ` (leaf) | `a: StructLty [SB(OfTy t0) κ; OfTy t1]` |
| J4 | `let r = if c { consume(a); &b } else { &a }` | `a: Moved`, `b: SB κ` | `a: SB κ`, `b: OfTy` |
| J5 | `let r: &T = if c { &a } else { &b }` (a borrow on one path, nothing on the other) | `a: SB κ`, `b: OfTy` | `a: OfTy`, `b: SB κ` |
| J6 | two `&mut` at different lifetimes: `if c { x = &mut a /*κ1*/ } else { y = &mut a /*κ2*/ }`, with κ1 and κ2 created before the `if` | `a: UB ty κ1` | `a: UB ty κ2` |
| J7 | `let x: &mut T; if c { x = &mut a; … }` (no drop flag: `&mut` needs no drop) | `x: OfTy (&uniq{κ} T)` | `x: Moved` |
| J8 | the same inside a `&mut` referent: `match`/`if` on `&mut *r` | `r ◁ₗ UniqLty (…UB…) κr` | `r ◁ₗ UniqLty (…SB…) κr` |

Also impossible, and out of P2's reach: a lifetime created on one path only (`L` differs), and
loops (no rule).

## 2. Design: the element-level Either

### 2.1 Definition (new file `typing/either.v`)

```coq
(* An element that is [Φ₁] (refinement [inl x]) or [Φ₂] (refinement [inr y]), at the same
   path: the join of two paths on which [p] has different types. *)
Definition either_own {𝔄 𝔅} (Φ₁: ~~𝔄 → thread_id → val → iProp Σ)
    (Φ₂: ~~𝔅 → thread_id → val → iProp Σ) : ~~(𝔄 + 𝔅)%ST → thread_id → val → iProp Σ :=
  λ s tid v, match s with inl x => Φ₁ x tid v | inr y => Φ₂ y tid v end.

Notation "p ◁⊕ t₁ | t₂" := (TCtx_sem _ p (either_own (tctx_elt_pred t₁) (tctx_elt_pred t₂))).
(* the usual instance: p ◁⊕ (p ◁ₗ lt₁) | (p ◁ₗ lt₂), written p ◁ₗ lt₁ ⊕ lt₂ *)
```

- **Granularity: a whole element.** Each branch is any element at the same path `p`: two place
  types of the same folded type, or different kinds (`◁ᵥ` vs `◁ₗ`, a flag, a function value).
  The refinements may differ (`sumₛ 𝔄 𝔅`).
- **n-ary** by nesting: `t₁ ⊕ (t₂ ⊕ t₃)`, refinement `𝔄 + (𝔅 + ℭ)`. Flattening and
  reassociation are `tctx_incl` lemmas with a reshuffling transformer.
- **Ownership** is a disjunction tagged by the refinement. The witness is the tag. It is a
  plain value, so it is non-prophetic, it is supplied by each jump, and the spec can see it.
- **Refinement:** the sum of the branches' refinements. A spec writes
  `match s with inl (a, ζm) => … | inr (a, ζm) => … end`. In examples, the continuation's
  transformer gets `inl` from the then-path and `inr` from the else-path, so the VC is the
  tail-duplicated VC, case by case.
- Inside a branch everything is unchanged: the `lty_rfn`, the blocking map `ζm`, the receipts
  `⧗(lty_num_receipts lt_i)`, and `lty_wf`. So F2 (static receipts) and F6 (shared blocking
  paths) of `SumAnyLty` do not arise.

### 2.2 Rules (all new; each proof is a case on the tag)

| rule | statement (sketch) | proof |
|---|---|---|
| `tctx_either_inl` / `_inr` (intro) | `tctx_incl +[t₁] +[p ◁⊕ t₁ \| t₂] (λ post '-[x], post -[inl x])` | trivial |
| `tctx_either_elim` (to a common target) | `tctx_incl (t₁ +:: T) T' tr₁ → tctx_incl (t₂ +:: T) T' tr₂ → tctx_incl (p ◁⊕ t₁\|t₂ +:: T) T' (λ post '(s -:: xl), match s with inl x => tr₁ post (x -:: xl) \| inr y => tr₂ post (y -:: xl) end)` | case |
| `tctx_either_collapse` | `p ◁⊕ t \| t ⇒ t`, transformer `post -[sum_elim s]` (instance of elim) | |
| `tctx_either_map` | branchwise `tctx_incl (tᵢ +:: T) (tᵢ' +:: T') trᵢ`, giving `p ◁⊕ t₁'\|t₂' +:: T'` with the same tag | case, re-wrap |
| `typed_instr_either` | `typed_instr (tᵢ +:: T) e (λ v, tᵢ' v +:: T' v) trᵢ` for i = 1, 2 (**the same `e`, the same `T'` types**) gives `typed_instr (p ◁⊕ t₁\|t₂ +:: T) e (λ v, p ◁⊕ t₁' v\|t₂' v +:: T' v) (tag case)` | case, `wp_wand`, re-wrap |
| `typed_ctx_instr_either` | the same with `L ⇝ L'` and `I ⇝ I'` (the same `L'` and `I'` in both branches) | |
| `unblock_tctx_either` | branchwise `unblock_tctx κ +[tᵢ] +[tᵢ'] gᵢ` gives `unblock_tctx κ +[⊕] +[⊕'] (λ π '-[s] '-[s'], same tag ∧ gᵢ …)`; combined with the rest by `unblock_tctx_cons` (place_sum_any.v:853) | case; `d` is chosen after the case |
| `resolve_tctx_either`, `resolve_unblock_tctx_either` | branchwise criteria, giving a criterion by case on the tag | case |
| `typed_body_either` (fallback: P3 locally) | `typed_body (tᵢ +:: T) e trᵢ` for i = 1, 2 gives `typed_body (⊕ +:: T) e (tag case)` | case |

`typed_body_either` types the rest of the body once per branch. That is P3 at this point, and it
costs an exponential in nested uses. `typed_instr_either` and the others re-join immediately, so
the derivation stays linear in the program: each instruction that touches an Either element is
typed once per branch of *that* element.

### 2.3 Operations on every branch

| operation | how | Rust agreement |
|---|---|---|
| read `!p.f` | `typed_instr_either` with `type_read_place_instr` in each branch; it fails if a branch is `UB`/`Moved` | read allowed iff no possibly-live `&mut` loan and definitely initialised ✓ |
| write `p.f := v` | the same with `type_write_place_instr`; it fails at an `SB`/`UB` branch | write allowed iff no possibly-live loan ✓ |
| `&p.f`, `&mut p.f` | the same; the new reference element (`T'`) has the same type in both branches, and the lender branch states become `SB`/`UB` | ✓ |
| move out | the same; it fails if a branch is not movable | ✓ |
| `endlft κ` | `resolve_unblock_tctx_either` and `unblock_tctx_either` in `type_endlft`: each branch unblocks its own leaves (a branch without κ uses `unblock_tctx_just`) | NLL: loans end ✓ |
| resolve at a jump or at `endlft` | `resolve_tctx_either` | — |
| forget, `StorageDead` | `typed_instr_either`, or collapse to `Moved` first | ✓ |
| drop elaboration, `case` on the discriminant | **only after a collapse** (§4.4): the code of `elaborated_drop t` / `case` depends on the state, and ghost tags cannot drive it | rustc uses a drop flag or the discriminant ✓ |
| function call | the argument values are values; the Either elements are framed | ✓ |

**Program equality.** A meta-rule needs the same program `e` in every branch.
- Place programs depend only on the path (`pctx_vexpr K p` uses `pctx_place K`, which does not
  depend on the siblings' place types) and on the leaf's MiniRust type. Those are equal.
- Exceptions: the share rules emit `skips (lty_num_skips lt)` (place_fat.v:1183), and
  `lty_num_skips` depends on `lty_leafb`/`lty_scnt`. The compound share emits
  `skips (lty_scnt lt)`. The fix is a padding lemma: `typed_instr e …` gives
  `typed_instr (skips k e) …`. Extra steps are always harmless; the receipts are a lower bound.
  Each branch is padded to the max (§6 D5). `type_sum_sumany_vplace_skips_instr` is the
  precedent.

### 2.4 Collapse and generalisation

An Either is removed when the branches become equal (`tctx_either_collapse`), or by
`tctx_either_elim` with a common target. Typical targets:
- **Equal after unblocking.** After `endlft κ`, `UB ty κ` and `SB (OfTy ty) κ` both give
  `OfTy ty`, so the Either collapses. The new value is `match s with inl _ => final(ξ) | inr _
  => old end`, which is precise.
- **Equal after folding.** In J3, path 2 unblocks and folds the struct, then collapses.
- **To `SumAnyLty`.** `tctx_oplace_sum_sumany` in each branch, to the same `SumAnyLty EL lts`
  (needs runtime discriminant reads later). No spec fact is needed: the variant is in the value.
- **To `MaybeMoved`.** `tctx_either_maybe_moved`:
  `+[f ◁ᵇ{φ} None; p ◁ₗown K[OfTy ty] ⊕ K[Moved ty]] ⇒ +[f ◁ᵇ{φ,true} None; p ◁ₗown K[MaybeMoved φ ty]]`,
  with transformer `λ post -[xf; s], (dflag_val xf = is_inl s) ∧ post -[xf; sum_elim s]`.
  - The ownership-level correlation between the flag memory and the tag comes from the spec
    fact through `proph_obs_sat`, as in `tctx_oplace_sumany_sum` (gsp_typing.v:253).
  - Then the proof runs `tctx_maybe_moved_intro_init` or `_moved` per branch.
  - The VC (`flag = tag`) is discharged at each jump, where both are constants.
- **Forget.** `Moved` in each branch, for values that need no drop (J7: `x: &mut` resolved, then
  forgotten).
- **Weakening by P1.** If P1 gives a common weaker state (for example `UB` ⊒ `SB`), the elim rule
  uses it. P2 and P1 compose.

## 3. Examples

### 3.1 J1: `&mut` vs `&`

```rust
let r: &T = if c { let m = &mut a; m.bump(); &*m } else { &a };
use(r);              // κ alive
// κ ends: a usable again
```

| point | `a` | other elements |
|---|---|---|
| then, before the jump | `a ◁ₗown UB ty κ` | `m ◁ₗown OfTy(&uniq{κ} T)` (resolved later), `r ◁ᵥ &shr{κ} T` |
| else, before the jump | `a ◁ₗown SB(OfTy ty) κ` | `m ◁ₗown Moved`, `r ◁ᵥ &shr{κ} T` |
| jump (intro) | `a ◁ₗown UB ty κ ⊕ SB(OfTy ty) κ` (tag inl/inr) | `m: OfTy(&uniq) ⊕ Moved`; `r` uniform |
| `use(r)` | framed | |
| `endlft κ` | each branch unblocks; the result is `OfTy ⊕ OfTy` | `m` resolved per branch (`^m = *m`) |
| collapse | `a ◁ₗown OfTy ty`, value `if tag then *m_final else a₀` | |

Accessing `a` between the join and `endlft` fails in the `UB` branch. Rust rejects it too: the
`&mut` loan may be live.

### 3.2 J2 and J3: partial overlap and different shapes

- J2: `a ◁ₗown StructLty [UB; OfTy] ⊕ StructLty [OfTy; UB]`.
  - A read of `a.1` fails (branch 2). Rust rejects it ✓.
  - In J2', a read of `a.1` succeeds in both branches (`OfTy` and `SB(OfTy)`), and Rust accepts
    it ✓. A write to `a.1` fails in branch 2, and Rust rejects it ✓.
- J3: `UB ty κ ⊕ StructLty [SB(OfTy t0) κ; OfTy t1]`. The shapes differ, and nothing special is
  needed. A read of `a.1` fails in branch 1, and Rust rejects it (the loan of `a` covers `a.1`) ✓.
  After `endlft`, branch 2 is unblocked and folded, then the Either collapses.

### 3.3 J4: moved vs borrowed (drop needed)

At the end of κ, `a: Moved ⊕ OfTy`. rustc emits a drop flag `f` for `a` (`f := false` at the
move). `tctx_either_maybe_moved` gives `MaybeMoved φ ty`, and `ECond f …` drops it. The VC
`dflag_val xf = is_inl s` holds at each jump.

### 3.4 J6: two lifetimes

`a: UB ty κ1 ⊕ UB ty κ2`.
- `endlft κ1` gives `OfTy ⊕ UB κ2`: branch 1 unblocks, branch 2 uses `unblock_tctx_just`.
- `endlft κ2` gives `OfTy ⊕ OfTy`, which collapses.
- κ1 and κ2 must both be in `L` on both paths, so they are created before the `if`. P2 does not
  relax this.

### 3.5 J8: below a `&mut`

`r ◁ₗ UniqLty lt₁ κr ⊕ UniqLty lt₂ κr`. The element-level Either works at any root, because each
branch is a complete `vplace_own`, in `Uniq` mode included. That is more than `MaybeMoved`
(owned only).
- The prophecy of `r` is per branch: at resolution, `^r = match s with … end`.
- A whole-referent fold or a resolution after both branches unblock collapses it.

## 4. Coverage table

| case | today | P2 (element ⊕) | notes |
|---|---|---|---|
| J1 `&mut a` vs `&a` | ✗ | ✓ | collapses after `endlft` |
| J2 `&mut a.0` vs `&mut a.1` | ✗ | ✓ | |
| J2' `&mut a.0` vs `&a.1` | ✗ | ✓ | reads of `a.1` allowed, as in Rust |
| J3 `&mut a` vs `&a.0` (shapes differ) | ✗ | ✓ | any shapes |
| J4 moved vs borrowed | ✗ | ✓, then `MaybeMoved` for the drop | needs the rustc drop flag and a VC `flag = tag` |
| J5 borrow vs nothing | ✗ | ✓ | reads allowed, as in Rust |
| J6 two `&mut`, κ1 vs κ2 | ✗ (if both in `L`) | ✓ | partial unblocking |
| J7 conditionally initialised `&mut` local | ✗ (no drop flag) | ✓ | forget/resolve per branch |
| J8 joins below `&mut` | `SumAnyLty` deep only | ✓ | any mode |
| different variants (`SumAnyLty` case) | ✓ | ✓ (ghost), convert to `SumAnyLty` for `case`/drop | |
| same variant, moved or not (`MaybeMoved` case) | ✓ | ✓ (ghost), convert to `MaybeMoved` for the drop | |
| value temporary on one path only | resolved at the jump | ✓ also: `t ⊕ (p ◁ unit)` ("optional element") | rarely needed |
| lifetime created on one path only (`L` differs) | ✗ | ✗ | P3 or hoisting `newlft` in translation |
| different invariant contexts `I` | ✗ | ✗ | P3 |
| code that differs per branch (drop, case) | via SumAny/MaybeMoved | only after a collapse | ghost tags cannot drive runtime code |
| loops with finitely many head states | ✗ (no rule) | ✓ once a recursive `letcont` exists | tags re-supplied per iteration; no ghost name to reset |
| loops with growing states (reborrow chains) | ✗ | ✗ | needs abstraction (P1-style or `&mut` reborrow rules) |

## 5. Blow-up and its control

- Each Either element has its own tag. n joins that touch **different** elements stay linear:
  n elements with one ⊕ each.
- n joins that change **the same** element at independent subplaces nest, up to 2ⁿ branches of
  that element. For example: `if c1 { r1 = &mut s.0 }; if c2 { r2 = &mut s.1 }; …` with all the
  `rᵢ` alive.
  - Each instruction on `s` is then typed 2ⁿ times. Kernel `Qed` time grows the same way, and it
    is already the bottleneck (AGENT-WORKFLOW §3).
- Controls, in order of cost:
  1. **Collapse and dedupe**: merge equal branches (`t ⊕ t`, after reassociation). NLL ends
     loans soon after their last use, so branches usually converge at the next `endlft`.
  2. **Elim to a common weakening**: `SumAnyLty`, `MaybeMoved`, forget, or a P1 lattice join.
  3. **Do not split**: the translator ends lifetimes before the join when nothing borrowed is
     used after it.
  4. **Factoring (optional, §7)**: a nested `EitherLty` at the differing leaves gives n leaf
     Eithers instead of 2ⁿ branches.
- The VC size is linear in the number of instructions × branches. Each re-joining meta-rule
  contributes `match s with inl … | inr …` around the per-branch transformers, not a duplicated
  continuation. Only `typed_body_either` duplicates the continuation.

## 6. Soundness, statements, effort

### 6.1 Soundness

`either_own` is an ordinary semantic element. Every meta-rule destructs the tag and calls the
premise of that branch.
- The `unblock_tctx` and `resolve_*` judgments existentially pick the step count `d` after the
  destruct, so differing step counts per branch are fine.
- `typed_instr_either` needs the *same* program, so the WP is the same expression. Its
  postcondition rebuilds the tag from the branch.
- No ghost state is involved, and nothing is shared between branches, so there is no
  token-accounting risk.
- The `MaybeMoved` conversion uses the existing `proph_obs_sat` pattern. Uncorrelated Eithers
  over several elements are a weakening, `(A₁∗B₁) ∨ (A₂∗B₂) ⊢ (A₁∨A₂) ∗ (B₁∨B₂)`, so the
  elements are sound separately.
- The soundness theorem and adequacy are unaffected.

### 6.2 Printed statements

No existing statement changes. There is no new `lty` constructor, so `lty_fold`, `lty_rfn` and
the other printed fixpoints are untouched. New entries:
- the definition `either_own` and its notation;
- the meta-rules of §2.2;
- `tctx_either_maybe_moved`, `tctx_either_sumany` (corollary) and the padding lemma;
- examples J1–J4 and J6.

### 6.3 Estimate

| stage | content | lines | days |
|---|---|---|---|
| E1 | `either.v`: definition, intro, elim, collapse, map, reassociation, `typed_instr`/`typed_ctx_instr`/`typed_body` meta-rules, unblock and resolve meta-rules; padding lemma `skips` | 400–700 | 2–3 |
| E2 | corollaries: to `MaybeMoved` (spec fact), to `SumAnyLty`; tactic support (`tctx_extract` instances, a `tyapply` pattern that types both branches) | 200–400 | 1–2 |
| E3 | examples J1, J2', J3, J4, J6 (`examples/either.v`); manifest and `!assumptions` lines; `make interface` | 400–700 | 2–3 |
| total | | 1,000–1,800 | 5–8 |

Main risks:
- **R1** `Qed` time of duplicated sub-derivations. Mitigation: keep examples in separate files
  and collapse early.
- **R2** Branch programs that are not syntactically equal (skip counts, or rules whose program
  depends on the place type). The audit is part of E1, and padding lemmas fix it.
- **R3** Automation: `tctx_extract_ctx` must find `p ◁⊕ …` as one element. That is the same as
  for flag elements.

## 7. The nested `EitherLty` (considered, deferred)

`| EitherLty {𝔄} (φ: gname) (lt₁ lt₂: lty 𝔄) : lty 𝔄`: the Either anywhere in the tree.

- **Witness.** The element refinement `vplaceₛ 𝔄` is fixed by the folded type, so the tag cannot
  live there. It must be a ghost choice element `φ ◁ᶜ b`, with refinement `b` and half of a
  `dfrac_agree` token of `φ` (the `MaybeMoved` scheme without memory). The place holds the other
  half.
  - One place per name (as `MaybeMoved`). The correlation between places is in the spec.
  - `φ` must be bound before the branch (the continuation's context mentions it). It is set on
    each path and reset after an elim, which is what loops need.
- **Refinement: the obstacle.** `ltype_obown … lt m p r` interprets a *refinement*
  `r = lty_rfn lt x ζm q`, a pure function of the static `lt` (lpath.v:196), and `lty_rfn` cannot
  see `b`.
  - The branches' refinements differ in general: `UB` gives `inl (PlaceGhost x (blk_lookup ζm q))`
    (lpath.v:199), while `SB(OfTy)`, `OfTy` and `Moved` give `inl (PlaceIn x)`. Struct branches
    give `inr …` with ghost entries at different subpaths.
  - A single `r` cannot serve both. Interpreting branch 2 at `r` of branch 1 loses the `ξ`
    needed by `oplace_blk_fin` (vplace.v:84) at unblocking.
  - It is workable only for **leaf branches**: `lty_rfn (EitherLty φ l₁ l₂) := inl (PlaceGhost x
    (blk_lookup ζm q))` (carrying the `ξ` of the path), and each branch is interpreted at its
    projection (`PlaceIn (prfn_wit r)` for the unblocked leaves). Same-shape compound joins
    distribute down to leaves, and different-shape joins stay at the element level.
  - Every lemma that relates a node's refinement denotation to its bytes (`bown_obs`,
    `prfn_bmask`, peeks) then gets a per-branch case. The `prfn_den` of `PlaceGhost` is
    prophetic, while that of the `PlaceIn` branch is the current value. This is the main proof
    risk.
- **Cost.** A new constructor touches the ~40 fixpoints and ~70 `lty_ind'` cases (`SumAnyLty`
  S1 measured +1,400–2,200 lines), plus the refinement special case. Estimate: 10–15 days. It
  changes the printed `lty` and its printed matches (allowed, as for `SumAnyLty`/`MaybeMoved`).
- **Gain.** Only factoring (§5.4) and a smaller derivation.
- **Subsumption.** `MaybeMoved φ ty` ≅ `EitherLty φ (OfTy ty) (Moved ty)`, where the other half
  of the token is held by a *runtime* flag instead of a ghost choice. `SumAnyLty` is an Either
  whose choice is a function of the value. Neither can be removed (printed statements). Even
  with `EitherLty`, both stay as the runtime-witnessed forms.

## 8. Comparison with P3 and P1 (from the P2 side)

- **vs P3.** Element ⊕ with `typed_body_either` *is* P3, localised to one element.
  - With the re-joining meta-rules, ⊕ avoids P3's duplication of the continuation body: only
    instructions that touch the Either are typed per branch, and the common part of the context
    is shared.
  - P3 also handles different `L`/`I` at the join, which ⊕ cannot.
  - The two compose. P3's `letcont` with several signatures works for the cases ⊕ cannot do,
    and ⊕ bounds P3's blow-up.
- **vs P1.** P1 changes the lattice (a place both `UB` and `SB`) inside `lty`. That is invasive,
  and the contradictions must be resolved one by one.
  - ⊕ needs no semantic merge of states. It keeps them apart and tags them.
  - P1 joins, where they exist, are *targets* of `tctx_either_elim` and reduce blow-up.

## 9. Open decisions

- **D1 Granularity.**
  - (a) Element-level ⊕ only. **Recommended.**
  - (b) Also a nested `EitherLty` (§7), later, if blow-up is observed.
- **D2 Tag.**
  - (a) Binary `sumₛ 𝔄 𝔅`, n-ary by nesting, with reassociation lemmas. **Recommended**: the
    branches may have different refinement types.
  - (b) n-ary over a list of place types of one refinement type, with a `positiveₛ` index.
- **D3 Branch kinds.**
  - (a) Any element predicates (places, values, flags). **Recommended**: no extra cost.
  - (b) Place elements only.
- **D4 `typed_body_either`** (the local P3 fallback). Include it, documented as exponential.
- **D5 Program mismatch.** The `skips` padding lemma: pad each branch to the max of
  `lty_num_skips`. Alternatively, restate the share programs with a fixed skip count (this
  changes printed statements, so it needs approval).
- **D6 Conversion to `MaybeMoved`.** With the spec fact `flag = tag` through `proph_obs_sat`
  (recommended), or a combined join rule at the jump that needs no fact.
- **D7 Lifetime contexts at joins.** Out of scope for P2 (hoist `newlft` in translation, or P3).
- **D8 Loops.** P2 is ready for a future recursive `letcont` (tags are refinements). Bounded
  head states only.
- **D9 Notation and name.** `p ◁⊕ t₁ | t₂` / `p ◁ₗ lt₁ ⊕ lt₂`; alternatives `EitherElt`,
  `OrElt`.
