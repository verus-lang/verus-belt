# Joins, Possibility 1: a richer lattice of place states

Status: design evaluation; not planned for now (candidate follow-up to P3: weakenings that collapse common joins).

Design evaluation only (no code, no build). Written 2026-12-14 against `main` at `6441a2e5`. Paths
are relative to `src/lambda_verus/typing/` unless stated otherwise. Names marked *(new)* do not
exist yet.

## 0. Verdict in brief

P1 works for most of the join cases that matter, and it is cheaper than it looks. The reason is
a fact about the current code: **in `Owned` mode a `UniqBlocked ty κ` leaf is not tied to any
borrow token.** Its interpretation `uniq_blocked_owned_b` (uniq_util.v:535) is:
- an observation relating the prophetic bytes to the refinement;
- an inheritance `[†κ] ={lazyB}=∗ ∃ fv fbs, fbytes_at ty l fv fbs ∗ … ofty_gho_b … lr bπ …`,
  which gives back a value *equalized* with the prophecy `PlaceGhost x ζi`.

So anything that can (a) give its contents back after `κ` and (b) produce a prophecy variable
equal to its final value is a `UniqBlocked ty κ` leaf. Both the shared-blocked state and the
unblocked state can do this:
- a fresh prophecy variable, resolved at once to the current value, gives (b). The dependency
  tokens come through the guards of `ty_shr_guard_proph`, with `proph_resolve_guarded`
  (prophecy/prophecy.v:1395);
- the inheritance composed with `lft_incl_dead` gives (a).

The key mechanism is therefore: **join by weakening to an upper bound, with every blocked leaf
refined uniformly as a prophecy**.
- On the paths where the leaf was not uniquely borrowed, the prophecy is pinned to the current
  value. The transformer stays deterministic: no demonic choice and no tag.
- Unblocking then needs no new rule. The existing `unblock_tctx_oplace` (place_own.v:778)
  gives the final value `oplace_blk_fin`. That is the real prophecy on the `&mut` path and the
  old value on the other paths.
- No existing constructor or printed statement changes. Only new rules are added.

The limits are as follows.
1. Real (live) unique loans at different granularities on the two paths (`&mut a` against
   `&mut a.0`, both live) do not join. A live prophecy cannot be split or merged from the
   lender's side.
2. Moved against blocked needs a drop-flag-tagged state. That is a generalised
   `MaybeMoved φ lt`, i.e. Possibility 2 restricted to a runtime flag.
3. Unrelated lifetimes need a common upper bound in `L`. A "blocked until all of κs" leaf is
   possible but costly (a new constructor).

## 1. How joins work today

### 1.1 Continuations and jumps

- `letcont`/`type_cont_norec` (cont.v:64) and `type_cont_val` (cont.v:79) add
  `k ◁cont{L', I', T'} trk` to `C`. The continuation has **one** context `T' vl` and **one**
  lifetime context `L'`.
- `type_jump` (cont.v:21) works like this:
  - it requires the jumping path to have exactly the lifetime context `L` of the continuation
    (`k ◁cont{L, I, T'} tr ∈ C`);
  - it extracts `T' vl` from the current context by `tctx_extract_ctx E L (T' vl) T Tx trx`, a
    `tctx_incl` (type_context.v:162, :295);
  - it **resolves the remainder** `Tx` (`resolve_tctx E L Tx Φ`).

  `type_jump_ctx` (cont.v:53) needs the context exactly. `typed_body_cctx_mono` only weakens
  `C`.
- So a join is: every path converts its context into the *same* `T'` by `tctx_incl` (or by
  instructions of `Skip`s before the jump), with the *same* `L`. The transformers of the paths
  are separate: the context's refinement on each path goes into `trk` through that path's own
  `trx`. Refinements can differ per path; only the *types* must agree.
- Lifetimes: `type_newlft` binds `κ` universally for its body. A lifetime that is alive at the
  join must therefore have been created **before** the branch and is in `L'`. A lifetime
  created in a branch must end in that branch. As a result, every lifetime alive at a join is
  known to both paths, and the elaborator can choose shared or nested lifetimes for the loans of
  both paths. P1 uses this freedom.
- `unblock_tctx`/`resolve_unblock_tctx` (type_context.v:370, :327) are used by `type_endlft`
  (programs.v:296). After the join, ending a lifetime unblocks whatever the joined context says
  is blocked at it.

### 1.2 Existing machinery for differing states

| mechanism | where the "which state" tag lives | file |
|---|---|---|
| `SumAnyLty EL lts` | in the **value** (the variant of the enum) | place_sum_any.v, place_sum_any_deep.v; design_docs/multi-variant-sum.md |
| `MaybeMoved φ ty` | in a **runtime drop flag**, linked by a ghost name `φ` (dfrac_agree halves) | maybe_moved.v, drop_flag.v; design_docs/maybe-moved.md §2 (R2) |
| `RsvBlocked ty κ κ'` | none: a *conjunction* of states (blocked at `κ` and shared at `κ'`) | place_two_phase.v; design_docs/two-phase-borrows.md |

The SumAny join rules already show the pattern P1 needs:
- `tctx_oplace_sum_sumany` (place_sum_any.v:301) and `type_sum_sumany_oplace_instr` (:320) are
  weakenings of one path's state into the joined state;
- the instruction form pays extra receipts with `Skip`s ("a path that did not borrow joined
  with one that did").

`RsvBlocked` shows that a combined leaf state can reuse the refinement of `UniqBlocked`
(`PlaceGhost`, two-phase-borrows.md §0) and turn into `UniqBlocked` when its shared part ends
(`unblock_tctx_vplace_rsv_deep`, place_two_phase.v:567).

### 1.3 What is impossible today

Nothing converts between leaf states except borrowing, sharing, unblocking and moving. There is
no rule that produces `UniqBlocked` other than the borrow rules (interface.md: no weakening rule
for blocked leaves). So:

| case (both loans live across the join) | path A | path B | today |
|---|---|---|---|
| J1 `&mut a` / `&a` | `UniqBlocked T κ` | `ShrBlocked (OfTy T) κ` | fails |
| J2 `&mut a.0` / `&a.1` | `S[UB T0 κ; OfTy T1]` | `S[OfTy T0; SB T1 κ]` | fails |
| J3 `&mut a` / `&a.0` | `UB S κ` | `S[SB T0 κ; OfTy T1]` | fails |
| J4 moved / borrowed | `Moved T` | `SB T κ` or `UB T κ` | fails |
| J5 borrow / nothing | `UB T κ` (or `SB`) | `OfTy T` | fails |
| J6 two `&mut`, different lifetimes | `UB T κ1` | `UB T κ2` | fails (same `κ`: works) |
| J7 two `&a`, different lifetimes | `SB T κ1` | `SB T κ2` | fails (same `κ`: works) |
| J8 `&mut a` / `&mut a.0` | `UB S κ` | `S[UB T0 κ; OfTy T1]` | fails |
| J9 moved / initialized | `Moved T` | `OfTy T` | works: `MaybeMoved` |
| J10 different variants | `SumLty i _` | `SumLty j _` | works: `SumAnyLty` |
| J11 loop header | entry state | back-edge state | needs the two to be equal |

The only workaround today: the loans must be dead at the join, so that each branch ends its
own lifetime before the jump, or the states must be identical.

Rust examples (NLL accepts each one):
```rust
// J5 / canonical: r live after the join
let r: &mut T = if c { &mut a } else { &mut b };   // a: UB|OfTy, b: OfTy|UB
*r = v;                                             // a, b unusable until r dies
// J1: the result is live
let s: &T = if c { let m = &mut a; m.f(); &*m } else { &a };
use(s);                     // a not readable here (loan of &mut a may be live)
// J2
let (p, q): (Option<&mut T0>, Option<&T1>) =
    if c { (Some(&mut a.0), None) } else { (None, Some(&a.1)) };
```
NLL semantics at a join: the set of live loans is the **union** of those of the
predecessors (a loan is live if it is live on some path). A place is unusable while any
conflicting loan is live:
- writes conflict with any loan;
- reads conflict with `&mut` loans;
- moves conflict with any loan.

So after J1 `a` is neither readable nor writable. After J7 it is readable but not writable.

## 2. The P1 design: an order on place states, and join by upper bounds

### 2.1 The order (leaf level)

Write `A ≼ B` ("A weakens to B") for a ghost conversion (a `tctx_incl` or an instruction of
`Skip`s) from a place with state `A` at a hole into the same place with `B`. These are the
weakenings P1 needs:

| rule *(new)* | from | to | side conditions | refinement / transformer |
|---|---|---|---|---|
| W1 ghost share | `OfTy T` | `ShrBlocked (OfTy T) κ` | as `type_share_place_instr` (κ ⊑ `pctx_blft K`, alive), sized | unchanged (`PlaceIn x`) |
| W2 pin | `ShrBlocked (OfTy T) α` | `UniqBlocked T κ` | `α ⊑ κ` (`lctx_lft_incl`), `α` alive (for the guards), one receipt | `x` unchanged; `ζm := (q, ζ') :: ζm` with `⟨π, (π (uniq_prvar x ζ')).1 = vπ x π⟩`; transformer `∀ ζ', fin = cur → post (x, (q,ζ')::ζm)` |
| W3 = W1;W2 | `OfTy T` | `UniqBlocked T κ` | | as W2 |
| W4 later unblock | `UniqBlocked T κ1` | `UniqBlocked T κ` | `κ1 ⊑ κ` | unchanged |
| W5 shared pair | `ShrBlocked (OfTy T) α` | `RsvBlocked T κ α'` | `α ⊑ κ`, `α' ⊑ α` | as W2 |
| W6 forget view | `RsvBlocked T κ α'` | `UniqBlocked T κ` | none (the view is persistent; drop it) | unchanged |
| W7 moved memory | `Moved T` | `DropBlocked T α` | none expected (the inheritance is the identity) | unchanged |
| W8 shared merge | `S[SB (OfTy T0) α; …; SB (OfTy Tn) α]` | `ShrBlocked (S[OfTy..]) α`, then `type_shrblk_fold_struct_instr` (place_shrblk_conv.v:266) | structural `ty_shr` of structs | unchanged |
| W9 block-fold | compound `lt` whose leaves are `OfTy`/`SB`/pinned or resolved `UB`, all lifetimes ⊑ κ, no `Moved` | `UniqBlocked (lty_fold lt) κ` | W8 then W2; or W2 per leaf then merge pinned leaves | one fresh pinned prophecy for the whole |

The join of two states is an upper bound in this order. Below, `κu` stands for any lifetime of
`L` with `κ1 ⊑ κu` and `κ2 ⊑ κu`. Usually `κu = κ1 = κ2`: the elaborator gives both loans the
same lifetime, created before the branch. NLL does the same: one region for both loans that
flow into the joined variable.

```
          UniqBlocked T κu        ← unreadable, unwritable until κu ends
           ↑              ↑
 RsvBlocked T κu (κ1⊓κ2)   UniqBlocked T κi (κi ⊑ κu)
           ↑
 ShrBlocked (OfTy T) κi   ← readable while κi alive
           ↑
        OfTy T

 Moved T ≼ DropBlocked T α         (separate chain)
 Moved T ⊔ OfTy T = MaybeMoved φ T (existing, needs a drop flag)
```

### 2.2 Refinement and prophecy semantics of the joined leaf

The user's question was: in the uniq branch the value is a prophecy, in the shared branch it
is the current value; how is the refinement of the joined place defined?

**Answer: it is prophetic on every path.** The joined leaf is `UniqBlocked T κu`. Its
refinement is the existing `lty_rfn (UniqBlocked _ _) x ζm q = inl (PlaceGhost x (blk_lookup ζm q))`
(lpath.v:199), where `blk_lookup` returns the first entry (lpath.v:72).
- On the `&mut` path the entry is the borrow's variable, pushed by `type_borrow_place_instr`
  (`(pctx_vpath K, uniq_bor_ξi m1) :: x.2`, place_puniq.v:2160).
- On the other path W2 pushes a fresh `ζ'` whose final value is observed equal to the current
  value.

The witness `x` (the current value) is irrelevant for a blocked leaf, except for its metadata.

So the per-path information is kept in the per-path transformer:

```
path A (&mut a): post (x_A)                 where fin(x_A) = ^m   (the borrower's prophecy)
path B (&a):     ∀ ζ'. fin(x_B) = a₀ → post (x_B)
```

After `endlft κu`, `unblock_tctx_oplace` gives `vπ a' π = oplace_blk_fin K x π`. That is `^m`
on path A and `a₀` on path B. The VC is the RustHorn one: a precise case split, with no demonic
`∧`.

Why this is sound (W2, Owned mode):
1. *Prophecy.* `proph_intro` (prophecy.v:912) creates `ζ'`, with the constraint of
   `uniq_prvar`. The constraint holds at the current value, which is a valid value.
   `ty_shr_guard_proph` turns the shared leaf's `ty_shr α x` into
   `proph_grd (llft_alive α) n (vπ x)`: an observation `vπ = wπ` and guarded tokens of the
   dependencies of `wπ` (type.v:271). `proph_resolve_guarded` (prophecy.v:1395) resolves `ζ'`
   to `(wπ, fbs)`, using `£ n` from the `Skip`s.
   The bytes: `PlaceGhostB x ζ'` (lstate.v:211) is then `fbs`, the frozen bytes that
   `shr_blocked_owned_bb` (ltype.v:1180) already holds, so `place_rfn_bpin` and the byte
   observation hold.
2. *Inheritance.* The inheritance of `shr_blocked_owned_bb` is
   `[†α] ={lazyB}=∗ ofty_owned_atb … x fbs`. It is precomposed with `[†κ] ⊢ [†α]` (from
   `α ⊑ κ`). The equalizer `place_rfn_brel (PlaceGhost x ζ') bπ x fbs` (uniq_util.v:500) follows
   from the observation (`proph_eqz_obs`, prophecy.v:1757). This gives
   `uniq_blocked_owned_b … κ …`.
3. *Shared references still alive.* The `&shr{α}` reference handed out earlier stays valid:
   the contents come back only after `†α`. Nothing mutates the place while it is blocked,
   because the place is unwritable and shared references are read-only. A cell type does not
   break the pin: the refinement of a `ShrBlocked` leaf is already "the same value" when it is
   unblocked (`unblock_tctx_vplace_shr_deep`), and its inheritance gives back the same frozen
   bytes `fbs`.
4. *Receipts.* `lty_num_receipts` counts `S e` for `UniqBlocked` and `shr_num_receipts e`
   (= 0 in Owned mode) for a `ShrBlocked` leaf (lpath.v:618). W2 needs one `⧗`, so it is an
   instruction of `Skip`s, like `type_sum_sumany_oplace_instr`. `Skip`s do not matter.
5. *Hole change.* The value is unchanged, so the box's recorded bytes are unchanged. The byte
   tree of the hole changes from constant to prophetic, but is pinned equal. This is a
   `hole_bconv` (place_own.v:205), with one extension: `tctx_oplace_change_bhole(_rel)` must
   allow pushing a blocking-map entry. That is a new variant, modelled on the borrow rule.

W4 is the precomposition of the inheritance alone. W5 is W2 plus
`rsv_lview α' T (PlaceGhost x ζ')`, which is `vbytes_shr`/`ty_shr` at `α'` of the witness `x`.
It is obtained from the shared leaf by lifetime monotonicity (`α' ⊑ α`), and is the Owned-mode
`RsvBlocked` interpretation (ltype.v:1435).

### 2.3 Unblocking: which lender gives the value back

There is only one lender per execution, so nothing is new.
- On the `&mut` path: the borrow's inheritance. The value is the borrower's final value.
- On the other path: the share's inheritance, behind the pin. The value is the old value, and
  `^ζ'` equals it.

The joined leaf's inheritance is whichever one the path built. It is hidden inside the same
`uniq_blocked_owned_b` predicate, so the place type does not need to know. A shared reference
from path B that is still live in the joined context keeps lifetime `κ2`. The joined lender
waits for `κu ⊒ κ2`, which is sound.

If `κ1` and `κ2` are unrelated in `L` (neither includes the other and no common upper bound is
convenient), the elaborator can usually create them nested before the branch. NLL's ending
order at the join is static, so the later-ending one can be the parent. The general fallback is
a leaf "blocked until all of `κs`" *(new constructor, §5 D3)*:
- interpretation `[∗ κ∈κs] [†κ] ={lazyB}=∗ …`;
- unblocking at one `κ ∈ κs` removes it from the list, keeping `[†κ]` in the closure.

The lifetime logic has no union lifetime, so this cannot be expressed by a single `lft`.

### 2.4 Partial overlap and differently shaped trees

The join is computed pointwise on a common shape. To get one:
- **One side folded and unblocked** (`OfTy S`), the other unfolded: unfold the `OfTy` side with
  the existing unfold rules, then join pointwise. J2: `S[UB T0 κ; OfTy T1] ⊔ S[OfTy T0; SB T1 κ]
  = S[UB T0 κ; SB T1 κ]`. That is W3 on field 0 of path B and W1 on field 1 of path A.
  The joined field 1 is readable but not writable, as in Rust: the `&a.1` loan may be live.
- **One side a blocked leaf, the other unfolded with no live `&mut` inside**: fold the unfolded
  side with W9 to the blocked leaf. J3: `UB S κ ⊔ S[SB T0 κ; OfTy T1]`. On path B: W1 on field
  1, W8 (merge into `ShrBlocked (OfTy S) κ`), then W2. Result: `UB S κ`.
- **Both sides hold a *live* `&mut` loan, at different granularities over overlapping paths**
  (J8: `UB S κ ⊔ S[UB T0 κ; OfTy T1]`). **Not joinable in P1.**
  - Folding path B needs a fresh `ζ` with `π ζ = (π ζ0, x1)`. It must be resolved or reserved
    against `ζ0`, whose token the live borrower holds: `proph_resolve` and `proph_reserve`
    (prophecy.v:1095) both need `q:+[ζl]`.
  - Splitting path A needs a variable for field 0 equal to `(π ζ).0`, where the borrower holds
    `ζ`.

  The case becomes joinable when the borrower at the coarser granularity has already been
  resolved, so that its prophecy is *observed* equal to a composite. The equalizers can then be
  projected or composed (the "derive an equalizer" lemmas, prophecy.v:1760ff). This is often
  what happens: `type_jump` resolves every element that the join does not keep (`Tx`).
- **Enums**: at different variants, `SumAnyLty` (existing). A blocked whole enum against a
  `SumLty` with a live `&mut` payload is the J8 situation (not joinable). With only shared
  loans or `OfTy` inside, it folds (W9).
- **Nested** (boxes, `&mut` referents): the same, recursively. Below `&uniq` see §3.2.

### 2.5 How far the lattice goes

Joinable in P1, with all lifetimes alive at the join in `L` and an upper bound `κu`:
- any two states built from `OfTy`, `ShrBlocked`, `UniqBlocked`, `RsvBlocked` on the same
  shape, or on shapes made equal by unfolding `OfTy` or by block-folding a side that has no
  live `&mut` loan;
- `Moved` with `Moved`/`DropBlocked`;
- `Moved` with `OfTy` (`MaybeMoved`, with a flag).

Not joinable in P1:
- **N1** (J8): live `&mut` loans at different granularities on overlapping paths. This needs a
  tag (P2/P3) or resolving one borrower before the join.
- **N2** (J4): `Moved` against any blocked state, or `MaybeMoved` against blocked. The final
  state after the loans end is "initialized or not", which needs rustc's drop flag (rustc has
  one here, because the place is maybe-initialized). That is a generalised `MaybeMoved φ lt`
  with `lt` a leaf state *(new constructor)*. It is P2 restricted to flags, so it lies outside a
  pure state lattice. Without a flag, the only sound join drops ownership, i.e. leaks. That
  disagrees with the program that rustc elaborates, so it is not acceptable.
- **N3**: `ShrBlocked κ1` with `ShrBlocked κ2`, keeping readability after *one* of them has
  ended. W5 gives `RsvBlocked T κu (κ1⊓κ2)`: readable while both are alive, then `UniqBlocked`
  until `κu` ends. Rust allows reading as long as only shared loans are live. This loses
  precision but stays sound. Exact readability needs D3's multi-lifetime leaf.
- **N4**: anything that writes into the joined place before the lifetimes end. Rust forbids
  this too.

Loops (J11): the loop header's `T'` must be an upper bound of the entry state and the back-edge
state.
- The leaf order has finite height for fixed lifetimes.
- Shapes do not grow in the common patterns. For a cursor `cur = &mut (*cur).next`, the old
  `cur` is consumed or given up, and the root stays `UB list κ`.
- A loop that grows the tree of a single owned place (unboundedly many disjoint live
  sub-borrows of one place) has no finite upper bound except a block-folded leaf. That is W9,
  which needs the borrowers resolved (N1). Rust programs of this shape store the borrows in a
  collection, which consumes the reborrowed paths.
- The lifetimes used across iterations must exist before the loop: the same λRust constraint
  as today.

## 3. Effect on the development

### 3.1 Existing statements

- **No change** to `lty`, `lty_rfn`, the interpretations, or any printed statement for W1–W8 in
  Owned mode. All of them are new lemmas.
- The interface gains a section "Joins (weakenings of place states)".
- Only D3 (multi-lifetime leaf) or N2 (`MaybeMoved φ lt`) would add a constructor. That touches
  every `lty` fixpoint and induction principle: `lty_fold`, `lty_core`, `lty_pat`, `lty_rfn`,
  `lty_num_receipts`, `lty_wfg`, `lty_excl`, `lty_uok`/`bok`, `lty_forget`, `lty_ind'`, and
  about 30 more. By the SumAny and RsvBlocked precedents, existing statements keep their shape;
  some side-condition definitions gain a case.

### 3.2 Modes and positions

- **Owned paths** (`p ◁ₗown{n} K`, `PctxOwnedPath K`): W1–W9 as in §2.2. They are the bulk of
  the use cases (locals).
- **Strictly inside the referent of `&uniq`**: the leaves are byte-tree nodes (`ltype_obown`)
  of a compound body (`cpd_own_t`) whose tree and refinement are pinned in the borrow's state.
  A W2 changes the body's refinement (`PlaceIn` → `PlaceGhost`, equal only *under
  observation*) and its byte tree, so it is a body switch. Precedent: the SumAny S4 rules
  `type_sum_sumany_vplace_instr` (place_sum_any_deep.v:352). Risk: the body state may require
  syntactic equality of the denotation, not observational equality. If so, the switch also
  needs the observer's reservation to be updated. Not checked.
- **Whole referent of `&uniq`**:
  - the interpretations differ (`uniq_blocked_uniq` requires `PlaceProph`, `shr_blocked_uniq`
    requires `PlaceIn`, ltype.v:2466/2487);
  - the outer variable is "reserved on the variable of the reborrow"
    (design_docs/blocked-referent-resolve.md). For a pinned `ζ'` the reservation can be on `[]`,
    since `proph_reserve` with `ζl = []` needs no tokens;
  - the precedent for the pattern switch is `unblock_tctx_vplace_rsv_deep` (PatRsvBlocked →
    PatUniqBlocked, "in either mode").
- **Views** (below `&shr`, resolved referents): nothing is blocked there, so no join rules are
  needed. Places differ only by unfolding, which views already handle.
- **Unions**: `UniqBlocked` leaves have exclusive bytes (`lty_excl`, ltype.v:2092). W2 inside a
  union field changes `lty_excl`, so it needs a `PctxNoExclBlockedUnderUnion`-style side
  condition, as the SumAny rules have.
- **Fat/unsized leaves**: `uniq_blocked_fat_owned_b` and `rshr_blocked_owned_b` (ltype.v:1187,
  :1196) need a second copy of W2.

## 4. Pros, cons, risks

Pros:
- It reuses `UniqBlocked`, `RsvBlocked` and `unblock_tctx_*` unchanged. The refinement stays
  deterministic, and the VC stays RustHorn-precise (pinned prophecies).
- It matches NLL exactly for the cases that matter:
  - union of loans = upper bound;
  - `&mut` on some path ⇒ unreadable;
  - only shared loans ⇒ readable (while all are alive).
- It can be built incrementally. Owned mode first covers locals, which is the common case.
- It composes with `SumAnyLty` (variant joins) and `MaybeMoved` (moved/initialized joins).

Cons:
- Not complete:
  - N1 (live `&mut` loans at different granularities) is unreachable;
  - N2 needs a flag-tagged state, i.e. P2's mechanism;
  - N3 loses precision.
- The elaborator must compute the upper bound and choose the lifetimes. This is static and
  local, but it is a lattice algorithm with a fold/unfold strategy.
- A family of rules (W1–W9) × positions (owned, inside referent, whole referent, fat). The
  interface grows by about 15–25 statements.

Risks:
- **R1**: Uniq-mode body switches (§3.2): observational equality against the body state; the
  reservation of the outer variable.
- **R2**: the constraint of `uniq_prvar` for `proph_intro` at a current value. The values of
  valid leaves should satisfy it; to check against design_docs/constrained-prophecies.md.
- **R3**: the guard depth and later credits for `proph_resolve_guarded` inside the
  `Skip`-instruction. This is routine but adds a `Skip` count.
- **R4**: `blk_lookup` shadowing. Stale entries stay after unblocking (`x'.2 = x.2` in
  `unblock_tctx_oplace`), and W2 pushes at the head, like borrows. This is fine for lookups,
  but lemmas about `blk_map` well-formedness, if any, must accept the pushes.

## 5. Estimate and open decisions

Stages, sized by the closest precedents: place_two_phase.v is 640 lines; place_sum_any.v plus
place_sum_any_deep.v is 1490 lines.

| stage | content | size | risk |
|---|---|---|---|
| P1-a | Owned mode leaves: W1 (ghost share, `Skip`s), W2 pin lemma (`proph_intro` + `proph_resolve_guarded` + inheritance), W3, W4, W5, W6, W7; hole-change lemma that pushes a `blk_map` entry; examples J1, J5, J6, J7 | ~1000–1400 lines | low–medium |
| P1-b | Compound: W8 (struct/array shared merge), W9 block-fold of compounds without live `&mut`; examples J2, J3 | ~600–900 | medium |
| P1-c | Inside referents and whole referents of `&uniq` (body switches); fat leaves | ~1200–1800 | **high** (R1) |
| P1-d (opt.) | D3 multi-lifetime blocked leaf, or N2 `MaybeMoved φ lt` | ~2000+ (new constructor) | medium–high |

P1-a and P1-b give J1, J2, J3, J5, J6 and J7 for locals. All four stages are comparable to the
SumAny project.

Open decisions:
- **D1**: whether to state the weakenings as `tctx_incl` (zero-step, usable directly inside
  `type_jump`'s extraction) where no receipt is needed (W4, W6, W7, W8), and as `Skip`
  instructions elsewhere. Recommended: yes, as the SumAny rules do.
- **D2**: whether the elaborator always uses one lifetime for all loans that may reach a join
  (`κ1 = κ2`). Recommended: yes. This makes `κu` trivial and N3 disappear.
- **D3**: a multi-lifetime blocked leaf. Recommended: defer until a real program needs
  unrelated lifetimes.
- **D4**: N2 (moved against blocked). Either a generalised `MaybeMoved φ lt` (a P2 idea with a
  runtime tag), or require the elaborator to end the loans before the join. Recommended: defer;
  it belongs with the P2 evaluation.
- **D5**: N1. Accept it as unsupported. Programs can resolve the coarser borrower before the
  join, which is what `type_jump` does for dead borrowers anyway. Revisit if P3 (typing the
  continuation several times) is adopted, because P3 handles it for free.
