# Two-phase borrows: `reserved_uniq_ty` and reserved-blocked places

Status (2026-11-15): **implemented** (stages 1–6; decisions D1–D7 of §7 approved as
recommended; outcome and deviations in §10). Stage 1 done: `uniq_body_share_tok` (place_shr.v), `reserved_uniq_ty`,
`unblock_tctx_reserved_uniq`, `reserved_uniq_resolve`, `tctx_reserved_uniq_shr` (new
`typing/reserved_uniq.v`); `ty_shr_guard_proph` fits without the `▷▷` fallback.
Stage 2 done: `RsvBlocked ty κ κ'` (last constructor of `lty`, last hypothesis of `lty_ind'`)
and `PatRsvBlocked κ κ'`; the leaves (`rsv_lview`, the persistent view, next to the blocked
leaf, in `leaf_uniq`, `leaf_owned_s`, `rleaf_owned_s`, `leaf_bown`, `rleaf_bown`). Deviations
from §3.2–3.3: (i) the leaf views of `uniq_util.v` are unchanged (their fallback case, as for
`PatShrBlocked`: a reserved leaf is never in a pinned state); (ii) instead of excluding views
in `lty_wfg`, `view_leaf` reads `PatRsvBlocked α _` as `PatBlocked α` (the view drops the
shared view; `share_view_frsvblk`), so `lty_wfg` is unchanged.
Stage 3 done: `type_two_phase_borrow_place_instr` and its three case lemmas (new
`typing/place_two_phase.v`); `b1` is assembled and shared inside the closer's continuation in
all three cases; the extra receipt of `RsvBlocked` comes from the second step (no extra
`Skip`). Interface manifest: section "Two-phase borrows".
Stages 4–5 done: reads (`lty_rleaf_rsvblk`, both modes, branch of `wp_vplace_racc_noshr`) and
shares (`lty_sleaf_rsvblk`, owned part only; `type_share_vplace_{noshr,uend,fat}_rsvblk` in
place_fat.v); `unblock_tctx_vplace_rsv_deep` (and the `oplace` form). Deviations: (iii)
`lty_rleaf_rfn` keeps `PlaceIn` (with a hypothesis `lty_nrsv`); a reserved leaf is not
readable in the view of a resolved referent: `pctx_rleaf (PResUniq _ K)` adds `lty_nrsv lt`
(two calls in examples/place_res.v now prove it by `split`); (iv) `unblock_tctx_vplace_rsv_deep`
has the premise `lctx_lft_incl E L α (pctx_blft K)` (that of the creation rule): the closer
needs `pat_ok` of the new pattern `PatBlocked α` for the enclosing borrows (§4.5's
"same `pat_blk_lfts`" is not enough for the closer); D6 (i) (the conversion as an instruction)
not done. The projection rules needed no change. Branch
`two-phase`, from `memory-model` at `e4e953d`. Every `file:line` below is for that commit; paths are relative to
`src/lambda_verus/`. Claims marked *(expected)* were not checked in Coq.

## 0. Summary

- **What is asked (user).**
  - A new type `reserved_uniq_ty κ κ' ty` ("phase 1"): when `κ'` ends it becomes `&uniq{κ} ty`.
  - A new kind of blocked place for the place borrowed in phase 1 ("reserved-blocked"). It
    becomes an ordinary `Blocked ty κ` when `κ'` ends.
  - The mechanism:
    1. borrow `b1` at `κ`, whose inheritance `i1` gives the place back when `κ` dies;
    2. reborrow `b1` to `b2`, whose inheritance `i2` gives `b1` back when `κ'` dies;
    3. turn `b2` into a shared borrow at once.
    The reserved-blocked place holds `i1` and the shared `b2`; `reserved_uniq_ty` holds `i2`
    and the shared `b2`. Both sides can read.
  - The place refinement of the reserved-blocked place holds the current (pre-borrow) value
    and the prophesied (post-borrow) value.
  - A new rule `type_two_phase_borrow_place_instr`, modelled on `type_borrow_place_instr`,
    which stays.
- **The design in one paragraph.**
  - `reserved_uniq_ty κ κ' ty : type (uniq_borₛ 𝔄)` has the refinement of `&uniq{κ} ty`:
    `(l, x, ξi, d', g', idx)` is the pair (current `x`, final `(π ξ₁).1`).
  - Its ownership is the shared view of `x` at `κ'` (the shared `b2`), a guard of the token
    of `ξ₁` at `κ'`, and `i2 : [†κ'] ={lazyB}=∗ uniq_body ty x ξ₁ … κ`.
  - The new place type is `RsvBlocked ty κ κ'`, with the pattern `PatRsvBlocked κ κ'`. Its
    refinement is that of `Blocked`, `PlaceGhost x ξ₁` (lpath.v:131). Its witness `x`, the
    spec value at the hole, is the current value, and the blocking-map entry `ξ₁` gives the
    final value. So **no new refinement type is needed** (item 6).
  - Its interpretation is the blocked leaf of today (`i1`) together with the same persistent
    shared view at `κ'`.
  - When `κ'` ends: the value side fires `i2` (`reserved_uniq_ty` → `&uniq{κ} ty`, same
    value); the place side forgets the view (`RsvBlocked` → `Blocked`, same refinement).
- **The one realization choice (D1).** Steps 2–3 can be done in two ways:
  - **(R-a)**: a prophetic `&uniq` reborrow with a fresh variable `ζ₂`
    (`uniq_body_reborrow`), shared and resolved at once;
  - **(R-b)**: a lifetime-logic reborrow of `b1`: `b1`'s token is borrowed at `κ'` (`i2` is
    the inheritance of that borrow) and shared. This is the existing `uniq_body_share`
    (place_shr.v:85), the mechanism of M7 (b).
  The rule statements are the same. (R-a) needs a new settle lemma, or else a value change at
  the `κ'` conversion that shows in the spec (§7, D1). **Recommendation: (R-b)**, which needs
  the user's confirmation.
- **Size.** About +2,000 lines in 6 stages, 4–6 working days (§8). The highest risk is in
  stage 2: a new `lty` constructor touches 56 inductions and every leaf dispatcher.

## 1. Grounding: what exists

**`&uniq`.**
- `uniq_ty κ ty : type (uniq_borₛ 𝔄)` (uniq_bor.v:20). The value is
  `(l, x0, ξi, d', g', idx)` (syn_type.v:103), and `vπ = (vπ x0, (π (uniq_prvar x0 ξi)).1)`
  (syn_type.v:596).
- `ξl = uniq_prvar x0 ξi :: ξl x0` (syn_type.v:601).
- Ownership: `κ ⊑ ty_lft ty ∗ ⌜ty_vvalid⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ uniq_body …`
  (uniq_bor.v:24–31).
- `ty_lfts := κ :: ty_lfts ty` and `ty_E := ty_E ty ++ ty_outlives_E ty κ` (uniq_bor.v:21–22).
- The MiniRust value is `ptr_val l (syn_pmeta x0)` (syn_type.v:896), the same as for
  `at_thin_ptrₛ` (`&shr`, syn_type.v:895).

**The type record** (type.v:398).
- `ty_share` runs from a full borrow of the ownership (type.v:460).
- `ty_shr_guard_proph` must guard `1:[ξ]` for every `ξ ∈ ξl x` from the sharing predicate,
  with `n + (d+1)*(g+1)` laters, under `▷^(d*(g+2))` (type.v:473).

**Bodies, reborrow, share.**
- `uniq_body` (uniq_util.v:1225) is the token, `⧗1`, and the persistent indexed borrow
  `uniq_persγ`.
- `uniq_body_reborrow` (uniq_util.v:2624) creates a fresh `ζi`. Its inheritance gives
  `uniq_restored` (uniq_util.v:2611), which `uniq_restored_settle` (uniq_util.v:2717) turns
  into `∃ x d g idx, uniq_body ty x ξi … ∗ ▷ ((π ζi).1 :== vπ x)`. The new current value `x`
  is existential.
- `uniq_body_share` (place_shr.v:85) shares a body at `α ⊑ κ` while keeping it. It gives
  `vbytes_shr α (g+1) ty l x ∗ ty_shr α x d g ∗ ty_gho_pers x d g ∗ ([†α] ={lazyB}=∗ uniq_body ty x ξi d g idx κ tid l)`.
  - Inside, it borrows the token at `α` (`llftl_borrow`) and calls `proph_bor_tok_share_gen`
    (proph_bor.v:873).
  - That lemma also returns the guard `@[α ⊓ κ] &&{↑NllftG; 1}&&> 1:[ξ]`, which
    `uniq_body_share` currently drops (the `_` at place_shr.v:103).
  - Its only caller is place_share.v:404.
- `resolve_uniq_body` (uniq_util.v:2034) is resolution by sharing
  (`proph_idx_bor_gen_resolve_share`, proph_bor.v:823).

**Leaves.**
- `Blocked` in `Owned` mode is `blocked_owned_b` (uniq_util.v:783): the `pbrel` observation,
  `place_rfn_bdep`, and the inheritance at `[†α]`.
- At a fat position it is `rblk_owned_b` (ltype.v:627).
- In `Uniq` mode it is `blocked_uniq` (ltype.v:554).
- The shared-blocked leaves:
  - `shr_blocked_owned_b` (ltype.v:613) and `rshr_blocked_owned_b` (ltype.v:618);
  - `shr_blocked_uniq` (ltype.v:565), the shared whole referent of M7 (b). Its view is
    `vbytes_shr α (g+1) ty l x ∗ ty_shr α x d g ∗ ty_gho_pers x d g`.
- The leaves are dispatched on the **pattern**, not on the place type:
  - `leaf_uniq` (ltype.v:571), `leaf_owned_s` (652), `rleaf_owned_s` (707), `leaf_bown` (730),
    `rleaf_bown` (742) and `view_leaf` (1320);
  - `ltype_own_gcp` (ltype.v:1666) and `ltype_bown` (ltype.v:1796) send the three leaf
    constructors to the same leaf function (ltype.v:1669–1671, 1800–1802).
- In the leaf view of a uniq body (`leaf_owned` uniq_util.v:824, `leaf_root_b` 871), the
  fallback `_` case is an unblocked leaf.

**Refinements and patterns.**
- `lty_rfn (Blocked _ _) x ζm q = inl (PlaceGhost x (blk_lookup ζm q))` (lpath.v:131). The
  witness `x` is the spec value at the hole.
- `PlaceGhost` is defined at lstate.v:132, `lpat` at lstate.v:500, `pat_blk_lfts` at
  lstate.v:533 and `norm_pat` at lstate.v:553.
- `lty_nrc (Blocked) = S e`, and `lty_nrc (ShrBlocked) = 1` below a unique borrow
  (lpath.v:410–411): receipts prepaid for the unblockings.

**The rule to copy.**
- `type_borrow_place_instr` (place_puniq.v:1690) dispatches on four lemmas:
  - `type_borrow_vplace_owned` (639; sized, `Owned` hole);
  - `type_borrow_vplace_uniq` (1111) → `type_borrow_vplace_uniq_fat` (996; the whole
    referent of the innermost borrow, also unsized);
  - `type_borrow_vplace_fat_instr` (1469; an unsized leaf on a tail path).
- The program is `&ᵘ e = (Skip;; Skip);; e` (lang.v:1099), whose two steps give the credits
  and the receipts.
- In the `Owned` case, the new body is built **inside the continuation of the closer**
  (place_puniq.v:709–749), because the closer lends the token of the fresh variable. In the
  `Uniq` case, the reborrow happens before the closer (place_puniq.v:1059), and the closer
  only lends its token back (`proph_idx_bor_gen_tok_acc`, 1065).
- The closer continuation runs at the mask `E` of the access (`pctx_vcloser`,
  pctx_acc.v:1440–1451), and that mask is `⊤` in all four lemmas.

**Reads and shares.**
- `lty_rleaf` (place_res_ops.v:244) has the cases `OfTy`, `ShrBlocked β` (at `β`) and `OfRes`.
- `lty_rleaf_rfn` (place_res_ops.v:256) says that a readable leaf is refined by
  `PlaceIn x`. It is used three times: in `wp_vplace_racc_noshr` (place_read.v:431, `Hr` by `destruct Hl`) and in
  `wp_view_racc` (place_read.v:640, 656).
- `lty_sleaf` (place_share.v:57) has `lty_sleaf_shrblk` (re-share, unchanged).
- The projection rules `type_read_proj_shr_instr` and `type_share_proj_instr`
  (place_proj_rules.v:479, 413) are built on `pctx_sleaf`. So they extend with `lty_sleaf`.

**Lifetimes.**
- `type_newlft` gives `κ ⊑ₗ κl :: L` (programs.v:250). `type_endlft` ends the head of `L`
  through `resolve_unblock_tctx` and `unblock_tctx` (programs.v:260).
- `unblock_tctx` (type_context.v:378) gets `[†κ]` and one step.
- `unblock_tctx_vplace_shr_deep` (place_puniq.v:1863) unblocks a shared-blocked leaf at
  any `K`, in either mode. It needs `pctx_ulft K` alive.

## 2. The realization of the mechanism

The steps of the user's mechanism, with (R-b):

1. **`b1` and `i1`.** Exactly as `type_borrow_place_instr`:
   - an `Owned` hole: `proph_loan_intro` and `proph_loan_borrow_gen_pc` give `b1` at `κ`, with
     variable `ξ₁` constrained by `pc_cstr` at the current bytes; `i1` is the lender
     (`uniq_lender_unblock`), packed as `blocked_owned_b … κ (PlaceGhost x ξ₁) (PlaceGhostB x ξ₁)`;
   - a `Uniq` hole: `uniq_body_reborrow` of the enclosing body gives `b1`; `i1` is the
     restored body, packed as `blocked_uniq`.
2. **`b2` and `i2`.** `uniq_body_share b1 at κ'`, with the extension that it returns the token
   guard. This borrows `b1`'s token and the half ghost variable at `κ'`. The inheritance of
   that borrow is `i2 : [†κ'] ={lazyB}=∗ uniq_body ty x ξ₁ dh gh idx κ tid l`, which gives
   back `b1` at the **same** value, depths and index.
3. **Sharing `b2`.** In the same lemma, `proph_bor_tok_share_gen` gives a borrow of the
   payload at `κ' ⊓ κ` and the guard of `1:[ξ₁]`. The payload's bytes become a guard
   (`vbytes_shr κ'`) and its ownership is shared (`ty_shr κ'`).
4. **Distribution.**
   - The view `V := vbytes_shr κ' (gh+1) ty l x ∗ ty_shr κ' x dh gh ∗ ty_gho_pers x dh gh` is
     persistent.
   - The place gets `i1 ∗ V`. `reserved_uniq_ty` gets `i2 ∗ V ∗ (guard of 1:[ξ₁])`.
5. **When `κ'` dies.**
   - `reserved_uniq_ty` fires `i2` and gets `b1`, which is `&uniq{κ} ty` at the same value.
   - The place drops `V`: `RsvBlocked ty κ κ'` becomes `Blocked ty κ`.
6. **Refinement.** The place's refinement `(x₀, (pctx_vpath K, ξ₁) :: ζm)` is as after
   `type_borrow_place_instr`. `pctx_get K x₀` is the current value, readable through `V`;
   `ξ₁` is the final value.

In (R-b), `b2` is a borrow of `b1`'s token at `κ'`, not a `&uniq` with a variable of its own.
Since `b2` is shared at once, its variable would be resolved to the current value at once and
would appear in no spec (§7, D1).

## 3. Definitions

### 3.1 `reserved_uniq_ty` (new file `typing/reserved_uniq.v`)

```coq
(* The shared view of a reservation: b2 shared at κ', and the token of ξ guarded at κ'. *)
Definition rsv_view {𝔄} (κ': lft) (ty: type 𝔄) (l: thin_ptr) (x0: ~~𝔄) (ξi: positive)
    (d g: nat) (tid: thread_id) : iProp Σ :=
  vbytes_shr κ' (g+1) ty l x0 ∗ ty.(ty_shr) κ' x0 d g tid ∗ ty.(ty_gho_pers) x0 d g tid ∗
  (@[κ'] &&{↑NllftG; 1}&&> 1:[uniq_prvar x0 ξi]).

Program Definition reserved_uniq_ty {𝔄} (κ κ': lft) (ty: type 𝔄) : type (uniq_borₛ 𝔄) := {|
  ty_lfts := κ' :: κ :: ty.(ty_lfts);
  ty_E := ty.(ty_E) ++ ty_outlives_E ty κ ++ [κ' ⊑ₑ κ];   (* the order of ⊑ₑ: check ty_outlives_E, type.v:821 *)
  ty_gho_own '(l, x0, ξi, d', g', idx) d g tid :=
    κ ⊑ ty_lft ty ∗ κ' ⊑ κ ∗ ⌜ty_vvalid ty l x0⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
    rsv_view κ' ty l x0 ξi d' g' tid ∗
    ([†κ'] ={lazyB}=∗ uniq_body ty x0 ξi d' g' idx κ tid l);
  ty_gho_pers '(l, x0, ξi, d', g', idx) d g tid :=
    κ ⊑ ty_lft ty ∗ κ' ⊑ κ ∗ ⌜ty_vvalid ty l x0⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
    rsv_view κ' ty l x0 ξi d' g' tid;
  ty_gho_res := (* = ty_gho_own (ResOwn) *);
  ty_shr κ0 x d g tid := (* = ty_gho_pers x d g tid: everything is already shared *);
  ty_meta := syn_meta _; ty_val := syn_val; ty_fval := syn_fval; …
|}.
Notation "&rsv{ κ , κ' }" := (reserved_uniq_ty κ κ').
```

Notes:
- The refinement is that of `uniq_ty`. So the conversion at `κ'` is the identity on values,
  and the pointer bytes are the same (`syn_val`).
- `κ'` is in `ty_lfts`: the type can only be used while `κ'` is alive, which is what phase 1
  is.

The obligations, with how each is proved:
- *Depth monotonicity*: as for `uniq_ty`. The inner depths `d' g'` are fixed.
- *Persistence and `pers_impl`*: drop the inheritance.
- *`ty_share`*: the persistent predicate is a hypothesis, so return it (no steps used).
- *`ty_shr_lft_mono`, `ty_shr_depth_mono`*: by `ty_gho_pers_depth_mono` (the sharing
  predicate does not depend on `κ0`).
- *`ty_shr_guard_proph`*: from `κ0 ⊑ ty_lft = κ' ⊓ κ ⊓ ty_lft ty`, `R` guards `@[κ']` with
  `n` laters.
  - For `ξ = uniq_prvar x0 ξi`: the stored guard gives `n + 1 ≤ n + (d+1)*(g+1)` laters.
  - For `ξ ∈ ξl x0`: `ty_shr_guard_proph ty κ' x0 n d' g'`, with `d' < d` and `g' ≤ g`. This
    is the budget argument of `uniq_ty` (uniq_bor.v:120 onwards) without its two laters on
    `ty_gho_pers` *(expected)*.
- *`ty_gho_res_of_own`*: trivial.

Not provided at first: `Send`/`Sync`, subtyping, and `TypeNonExpansive` (a reservation never
occurs in a recursive type definition).

### 3.2 The place type `RsvBlocked` and the pattern `PatRsvBlocked`

```coq
| RsvBlocked {𝔄} (ty: type 𝔄) (κ κ': lft) : lty 𝔄        (* ltype.v:170, after ShrBlocked *)
| PatRsvBlocked (κ κ': lft)                               (* lstate.v:500 *)
```

The fixpoints and predicates:

| item | value | reason |
|---|---|---|
| `lty_core` | `OfTy ty` | as `Blocked` |
| `lty_pat` | `PatRsvBlocked κ κ'` | dispatches the leaves |
| `pat_blk_lfts` | `[κ]` | only `i1` needs a death; after the conversion to `PatBlocked κ`, `pat_ok` is unchanged (D4) |
| `lty_fold`, `lty_lfts` | `ty`, `ty_lfts ty` | as `Blocked` |
| `lty_rfn` | `λ x ζm q, inl (PlaceGhost x (blk_lookup ζm q))` | as `Blocked`: witness = current value, entry = final value |
| `lty_nrc … e mm` | `S e + (if e is 0 then 0 else 1)` | the receipts of `Blocked`, plus the one of `ShrBlocked` for the rebody at `κ'` (§4.5) |
| `lty_leafb`, `lty_blkleafb` | `true` | a reserved whole referent cannot be given up (`lty_nblkref`, ltype.v:4307) |
| `lty_nblkin` | `true` (default) | as `Blocked` |
| `lty_blk_plain` | `True` | as `Blocked`: the final value is `ξ₁`'s (lpath.v:1673) |
| `lty_uknode`, `lty_uok`, `lty_bok`, `lty_hok`, `lty_rok`, `lty_esized` | as `Blocked` | a leaf |
| `lty_wfg` | `wp_view s = false` | not in a view of a resolved referent or below `&shr`. The view leaf (`view_leaf`) then needs no case (D5) |

- `lty_ind'` (ltype.v:322) gets a hypothesis. Its 56 uses (`grep lty_ind\|induction lt`) get
  a case. In most of them the `Blocked` tactic is expected to close it.
- **The invariant that matters.** The witness `place_rfn_wit (lty_rfn (RsvBlocked …) x ζm q)`
  is `x`, the spec value at the hole. Nothing writes, moves out of or folds a reserved leaf, so
  this value stays the current value.
  - The operations on siblings and enclosing nodes change other components of the root value
    (`pctx_set` at other holes), or none.
  - One thing must be checked when implementing: the conversions that rebuild a refinement
    from a value (`lty_rfn` after `pctx_meq`, place_proj.v:987). They keep the hole's value.

### 3.3 Interpretation

Leaves in `Owned` mode (in `ltype.v`, next to `shr_blocked_owned_b`):

```coq
Definition rsv_blocked_owned_b {𝔄} m (ty: type 𝔄) κ κ' (lr: place_rfn 𝔄) bπ d g tid l :=
  blocked_owned_b m ty κ lr bπ tid l ∗
  vbytes_shr κ' (g+1) ty l (place_rfn_wit lr) ∗
  ty.(ty_shr) κ' (place_rfn_wit lr) d g tid ∗ ty.(ty_gho_pers) (place_rfn_wit lr) d g tid.
Definition rrsv_blk_owned_b … := rblk_owned_b m ty κ lr bπ tid l ∗ (the same view).  (* fat *)
Definition rsv_blocked_owned … := ∃ bπ, rsv_blocked_owned_b ….
```

Leaf in `Uniq` mode (the whole referent of a unique borrow):

```coq
Definition rsv_blocked_uniq {𝔄} κu ξi (ty: type 𝔄) κ κ' lr d g tid l :=
  blocked_uniq κu ξi ty κ lr tid l ∗ (the same view, at d g).
```

- `PatRsvBlocked κ κ'` cases are added to `leaf_uniq` (571), `leaf_owned_s` (652),
  `rleaf_owned_s` (707), `leaf_bown` (730) and `rleaf_bown` (742).
  - The core (`c = true`) is the unblocked leaf, as for `PatBlocked`.
- `view_leaf` (1320): no case; `lty_wfg` excludes it.
- In the uniq_util leaf views (`leaf_owned`, `leaf_owned_b/g`, `leaf_root_b`,
  `leaf_owned_lz`; uniq_util.v:824–960), `PatRsvBlocked κ _` is read as `PatBlocked κ`.
  - A body's pinned state has `PatRsvBlocked` only inside a structured refinement. There,
    `norm_pat` gives `PatBlocked κp`.
  - A reserved whole referent is in `Uniq` mode, outside the pinned state (as for
    `blocked_uniq`).
  - So the case is not reachable. Giving it the blocked meaning, rather than the fallback's
    unblocked one, keeps the lemmas that destruct patterns uniform.
- `shr_view` (place_pshr.v:77) is downstream of `ltype.v`, so the view is written out (as in
  `shr_blocked_uniq`). A lemma `rsv_view_shr_view` connects the two in `place_pshr.v`.

**The key lemmas** *(expected: short)*:
- `rsv_blocked_weaken`: `rsv_blocked_owned_b … ⊢ blocked_owned_b m ty κ lr bπ tid l`, and the
  same for the fat and `Uniq` versions.
  - Every existing proof that consumes a `PatBlocked` leaf (the lender fold-back
    `owned_bytes_unblock`, ltype.v:4796, and `ltype_owned_bytes_unblock`, 5739; the
    unblockings; `pat_ok_dead` uses; pre-resolution) gets its `PatRsvBlocked` case by
    weakening first.
  - The proofs that re-close a leaf at the same state re-frame the persistent view.
- `rsv_blocked_owned_b_depth_mono`: as `shr_blocked_owned_b_depth_mono` (ltype.v:2645).

### 3.4 Byte mode

- `ltype_bown` of `RsvBlocked` is `leaf_bown`/`rleaf_bown` at `PatRsvBlocked`.
  - The byte state is that of `i1`: `PlaceGhostB x ξ₁`, the **final** bytes of `b1`, not the
    frozen current bytes.
  - This is right: the enclosing body ends after `κ` (`pat_ok`), and at that point the
    region's bytes are `b1`'s final bytes.
- `ltype_own_bown` (ltype.v:2203): this case holds by definition.
- `ltype_bown_obs` (bown_obs.v:707) and `ltype_bown_dep` (bown_obs.v:866): from the
  `blocked_owned_b` component (`⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩`, `place_rfn_bdep`).
- `lty_bok`: as `Blocked`.

## 4. Rules

### 4.1 Creation

```coq
Lemma type_two_phase_borrow_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} κ κ' (ty: type 𝔅) :
  pctx_bok K →
  elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_incl E L κ (pctx_blft K) →
  lctx_lft_incl E L κ' κ →
  lctx_lft_alive E L (pctx_alv K (OfTy ty) ⊓ pctx_balv K κ ⊓ κ') →
  typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (&ᵘ (pctx_bexpr K p))
    (λ w, +[w ◁ᵥ &rsv{κ, κ'} ty; p ◁ₗ pctx_plug K (RsvBlocked ty κ κ')])
    (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
      uniq_bor_current m1 = pctx_get K x.1 →
      post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
```

- This is the statement of `type_borrow_place_instr` (place_puniq.v:1690) with three
  differences:
  - the extra premises `κ' ⊑ κ` and `κ'` alive;
  - the type `&rsv{κ,κ'}`;
  - the leaf `RsvBlocked`.
- It has the same program and **the same transformer**.

**Proof.** One lemma per case of `type_borrow_place_instr`, copied and changed:

- **`Owned`, sized** (from `type_borrow_vplace_owned`, place_puniq.v:639).
  - Two things go into the continuation of the closer: the second half `H2` of the guard of
    `L`, which guards `κ'`, and `£(dh+2)` split off `£`
    (`lc_weaken (pctx_vacc_cred K D + (D + 1) + (dh + 2))`; `advance_credits D` is quadratic
    in `D`, and `dh < D`).
  - Inside the continuation, after `proph_loan_borrow_gen_pc` (place_puniq.v:721):
    - assemble `b1 = uniq_body ty y ζi dh gh idx1 κ tid lK` from `Tok1`, `Bor1`, `Ghζ` and
      `⧗u` (moved into the continuation);
    - apply `uniq_body_share_tok` (§4.8) at `κ'`;
    - return `i2` and the view in `R`.
  - The leaf is `rsv_blocked_owned_b` = (the `blocked_owned_b` built at 731–748) ∗ (the view).
  - Outside, `w ◁ᵥ &rsv` is built from `R`, as `&uniq` was (place_puniq.v:751–760).
  - The closer premises are those of `Blocked`:
    - `prfn_rsv` (`place_ghost_rsv_elem`), `solve_pmeta`, `lia`;
    - `pat_ok_blft` for `PatRsvBlocked κ κ'` (the same `[κ]`);
    - `lty_hok`/`lty_rok` (the leaf cases).
- **`Uniq`, whole referent, sized or not** (from `type_borrow_vplace_uniq_fat`, 996).
  - After `uniq_body_reborrow` (1059), `b1 = Body'`.
  - The closer's continuation gets the token back first (`ζback`, 1079). Then
    `uniq_body_share_tok` runs on `b1` with `H2` (already passed in) and `£(dh+2)`.
  - The leaf is `rsv_blocked_uniq` = (the `blocked_uniq` built at 1079–1088) ∗ (the view).
  - This also covers unsized whole referents (`&mut [T]`): the view uses `vbytes_shr`,
    which depends on the value.
- **`Owned`, fat leaf on a tail path** (from `type_borrow_vplace_fat_instr`, 1469): as the
  `Owned` case, with `rrsv_blk_owned_b`.
- **Dispatcher**: as place_puniq.v:1700–1712.

The **mask** of the continuation is `⊤` (`vroot_acc K … ⊤`, place_puniq.v:676/1037).
`uniq_body_share` needs `lazyE ⊆ E` (place_shr.v:86), which holds.

**Steps.** `ty_share` takes `dh` steps, paid with `£dh` (as in `uniq_body_share`). The
program needs no extra `Skip` *(expected; if the budget is short, a third `Skip` is free:
the number of steps never matters)*.

### 4.2 Reads from the reserved-blocked place

- New case `lty_rleaf_rsvblk ty κ κ' : lty_rleaf (RsvBlocked ty κ κ') ty κ'`.
  - `type_read_place_instr` (place_read.v:993) is unchanged: its premise
    `lctx_lft_alive (pctx_alv K lt ⊓ κs)` becomes "`κ'` alive".
- `lty_rleaf_rfn` (place_res_ops.v:256) becomes
  `lty_rleaf lt ty κs → place_rfn_wit' (lty_rfn lt x ζm q) = x`: the witness, not `PlaceIn`.
  Its three uses do not need `PlaceIn`.
  - The reads re-close with the **unchanged** refinement.
  - At place_read.v:431 the rewrite `Hr` becomes a `destruct Hl` with the new case.
- **Proof.** Two new branches in `wp_vplace_racc_noshr` (place_read.v:397), each a copy of
  the shared-blocked branch next to it:
  - **`Owned` mode** (from the branch at 531–555): `shr_view κ' ty y dh D` comes from the
    leaf's view; then `shr_view_copy`. The close uses
    `"Cl" $! (RsvBlocked ty κ κ') (inl (PlaceGhost y ζ))`, the same refinement, with the leaf
    re-framed.
  - **`Uniq` mode** (from the M7 (b) branch at 443–465).
  - `wp_view_racc` (617): the new case is vacuous, by `lty_wfg`.

### 4.3 Shared borrows of the reserved-blocked place (e.g. `&*v` for `v.len()`)

- New case `lty_sleaf_rsvblk b ty κ κ' :`
  `lctx_lft_incl E L α κ' → lty_sleaf E L α b (RsvBlocked ty κ κ') ty (RsvBlocked ty κ κ')`.
  - This is `lty_sleaf_shrblk` (place_share.v:63) at `κ'`: the place does not change.
- `type_share_place_instr` (place_fat.v:625) keeps its statement.
- **Proof.** Copies of the shrblk lemmas, each building `&shr{α} ty` from the view at `κ'` by
  lifetime monotonicity:
  - `type_share_vplace_noshr_shrblk` (place_share.v:267) → `_rsvblk`;
  - `type_share_vplace_uend_shrblk` (438) → `_rsvblk`;
  - `type_share_vplace_fat_shrblk` (place_fat.v:155) → `_rsvblk`.
  - The proofs use `vbytes_grd_trans`, `ty_shr_lft_mono` and `shr_bor_own_intro`
    (place_shr.v:148).
- **Projections for free.** `type_read_proj_shr_instr` and `type_share_proj_instr`
  (place_proj_rules.v:479, 413) take `pctx_sleaf`. So `(*v).len` and `&(*v).data` inside a
  reserved leaf work without new rules *(expected; their proofs case on `lty_sleaf`, so they
  need the new branch, mechanically)*.

### 4.4 Reads from the reserved side

```coq
Lemma tctx_reserved_uniq_shr {𝔄} E L κ κ' (ty: type 𝔄) p :
  tctx_incl E L +[p ◁ᵥ &rsv{κ, κ'} ty] +[p ◁ᵥ &rsv{κ, κ'} ty; p ◁ᵥ &shr{κ'} ty]
    (λ post '-[a], post -[a; (uniq_bor_thin_ptr a, uniq_bor_current a)]).
```

- The two types have the same MiniRust value (syn_type.v:895–896), and `&shr`'s ownership is
  persistent and comes from `rsv_view` (`shr_bor_own_intro`; for an unsized `ty`, its
  value-dependent analogue in `shr_bor.v`).
- Reads then use `type_load_shr_ty_copy_instr` (shr_bor.v:173).
- Rust forbids using a reservation before activation. The rule is there because the user asked
  that "both can read", and it costs about 40 lines.

### 4.5 `κ'` ends: the place side

```coq
Lemma unblock_tctx_vplace_rsv_deep {𝔅 𝔄 𝔄l 𝔄l'} p κ κ' (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (ty: type 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  lctx_lft_alive E L (pctx_ulft K (OfTy ty)) → unblock_tctx E L κ' T T' f →
  unblock_tctx E L κ' (p ◁ₗ pctx_plug K (RsvBlocked ty κ κ') +:: T)
    (p ◁ₗ pctx_plug K (Blocked ty κ) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

- **Proof.** A copy of `unblock_tctx_vplace_shr_deep` (place_puniq.v:1863).
  - Open `K` with the access; at the hole, `rsv_blocked_weaken` (no use of `[†κ']`); close with
    `Blocked ty κ` and the **same** refinement (`PlaceGhost x ξ₁` both ways).
  - The rebody of the enclosing borrows (the pattern changes from `PatRsvBlocked κ κ'` to
    `PatBlocked κ`, with the same `pat_blk_lfts`) is paid with the extra receipt in `lty_nrc`
    (§3.2).
  - The `Uniq`-mode case: `rsv_blocked_uniq ⊢ blocked_uniq`.
- Since this is a weakening, an **instruction** form at any time is also cheap (D6): a
  `vplace_conv` instance (place_puniq.v:110) for `type_change_vplace_instr` (place_puniq.v:138).

### 4.6 `κ'` ends: the value side

```coq
Lemma unblock_tctx_reserved_uniq {𝔄 𝔄l 𝔄l'} E L κ κ' (ty: type 𝔄) p (T: tctx 𝔄l) (T': tctx 𝔄l') f :
  unblock_tctx E L κ' T T' f →
  unblock_tctx E L κ' (p ◁ᵥ &rsv{κ, κ'} ty +:: T) (p ◁ᵥ &uniq{κ} ty +:: T')
    (λ π '(a -:: xl), λ '(a' -:: xl'), a' = a ∧ f π xl xl').
```

- **Proof.** Fire `i2` with `[†κ']` at `lazyB ⊆ ⊤`. That gives `uniq_body ty x0 ξi d' g' idx κ`.
- The rest of `&uniq`'s ownership is in the reservation: `κ ⊑ ty_lft ty`, `ty_vvalid`, and
  the depths. The `val_own` bytes do not change.
- No step is used. About 40 lines.

The two lemmas compose with `unblock_tctx_cons_just` in the `unblock_tctx` premise of
`type_endlft` (programs.v:260) at `κ'`.

### 4.7 Resolve and drop

- **`reserved_uniq_resolve`**: `resolve E L (&rsv{κ,κ'} ty) (λ _ _, True)`
  (`resolve_just`-style). A reservation cannot be resolved to its current value:
  - the controller of `ξ₁` is inside the borrow shared at `κ'`;
  - `uniq_resolve_guarded` needs the controller, and the guard only gives the token.
  Resolve after `κ'`, as `&uniq` (`uniq_resolve`, uniq_bor.v:310). If a reservation is
  leaked, `ξ₁` is resolved by `b1`'s lender at `κ` (`uniq_lender_unblock`).
- **Places with `RsvBlocked` leaves** behave as with `Blocked` (the cases of §3.2 and
  `rsv_blocked_weaken`):
  - giveup (`type_giveup_vplace_uniq_instr`, place_res_rslv.v:700);
  - drop (`tctx_drop_vplace_uniq`, place_resolve.v:129);
  - resolution (`lty_res` keeps the leaf: the identity instance);
  - the lender fold-back;
  - closing an opened node with a reserved leaf inside (N5 (a), place_opened.v:361).

### 4.8 Infrastructure lemma

`uniq_body_share_tok` is `uniq_body_share` (place_shr.v:85) that also returns
`@[α] &&{↑NllftG; 1}&&> 1:[uniq_prvar x ξi]`.
- It comes from `proph_bor_tok_share_gen`'s guard at `α ⊓ κ` (place_shr.v:97–103), composed
  with `α ⊑ α ⊓ κ` (`Inclακ`, place_shr.v:109).
- `uniq_body_share` becomes a corollary. Its caller (place_share.v:404) is unchanged.

## 5. Interactions

**Byte prophecies (§10 of byte-prophecies.md).**
- **`b1`'s controller.** It is created exactly as in `type_borrow_place_instr`: `pc_cstr` at
  `uniq_cellπ y fbs dh gh γζ`, with the current bytes (place_puniq.v:721–724).
- **During phase 1.** `uniq_body_share` pins the controller to `(vπ x, fbs)`
  (place_shr.v:101) and does not change it. So there is **no `pc_upd`** to justify.
- **At `κ'`.** `i2` returns the body unchanged.
- **The place's byte state.** It is `i1`'s `PlaceGhostB x ξ₁` (§3.4).
  - `ltype_bown_obs` and `ltype_bown_dep` hold through the `blocked_owned_b` component.
  - The closers of the enclosing bodies (`pctx_vcloser`) need
    `⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩` and `pbrel` of the new hole.
    Both come from `ξ₁`'s constraint, as for `Blocked` (`uniq_constr_brel`,
    place_puniq.v:732; `Obsζ`, 1074).
- **`b2`'s controller.**
  - In (R-b) there is none.
  - In (R-a) there is a fresh `ζ₂`, with `pc_cstr` at creation (`uniq_body_reborrow`). It is
    resolved to `(x, fbs)` at the share (`pc_cstr_cellπ`), and `b1` is re-closed at `κ'` with
    `pc_upd` from the bytes (`uniq_restored_settle`).
- **A reservation stored in memory.** Inside a place, or behind `&mut`, it is an `OfTy` leaf
  with exact pointer bytes. `pbrel (uniq_borₛ 𝔄)` (pbrel.v:74) does not depend on the
  variable, so `pbrel_repr` covers it.

**Constrained prophecies.**
- `ξ₁`'s constraint is recorded at creation (`proph_loan_constr`, place_puniq.v:701; or by
  `uniq_body_reborrow`).
- Nothing in phase 1 changes or resolves `ξ₁`.
- The κ'-conversion keeps the variable. So `uniq_own_future_pmeta`/`_fbytes` hold of the
  activated `&uniq` as of any other.

**Place types and contexts.**
- Where a reserved-blocked place can be: every hole that `type_borrow_place_instr` borrows
  (`PctxNoShr`, `pctx_bok`):
  - below owned pointers (`POwn`: a box, `b.push(b.len())`), fields, enum payloads, union
    fields (`PUnion`, as `Blocked`), slice elements and parts;
  - below unique borrows (`PUniq`, in the referent region at `Owned 0`; nested `&mut &mut`
    included);
  - inside opened contents (`POpened`: blocked leaves are allowed there, opened-leaves.md §1);
  - as the whole referent of the innermost borrow (`Uniq` mode, also unsized).
- Where it cannot be:
  - below `&shr` or in a resolved referent (`PShr`/`PResUniq`: `PctxNoShr`; `lty_wfg`
    excludes views);
  - the whole referent of a body that is given up (`lty_blkleafb`).
- Not provided:
  - an `OpenedLty` node opened *at* a reserved leaf (opening needs `OfTy`);
  - a move out of it, a write to it, or a mutable borrow of it;
  - a two-phase borrow of a `ShrBlocked` or `RsvBlocked` leaf.

**Lifetime context.**
- `κ' ⊑ κ` is needed:
  - semantically, `uniq_body_share` shares `b1` (at `κ`) at `κ'` and needs `κ' ⊑ κ`
    (place_shr.v:86);
  - for the conversion, `b1` must outlive `b2`.
- In a program: `Newlft` for `κ ⊑ₗ [κo…]`, then `Newlft` for `κ' ⊑ₗ [κ]` (`type_newlft`,
  programs.v:250).
  - `type_endlft` ends the head of `L` (programs.v:260), so `κ'` ends before `κ`.
  - The shared borrows of phase 1 are at `α ⊑ₗ [κ']` and end before `κ'`.
- Other premises: `κ'` alive at creation; `κ' ⊓ pctx_alv K` alive for reads and shares;
  `pctx_ulft K` alive at the place conversion.

## 6. Examples (`typing/examples/two_phase.v`)

**1. `v.push(v.len())`, `v` a local box.** In VerusBelt terms, `v: Box<(usize, usize)>`,
`push = set_fst`, `len = snd`.

```
v ◁ₗown{n} OfTy (usize × usize)                                   refinement (l, (a, b)), ζm
Newlft κ ⊑ₗ [];  Newlft κ' ⊑ₗ [κ]
let r = &ᵘ v  (type_two_phase_borrow_place_instr, K = POwn n PHole)
  r ◁ᵥ &rsv{κ,κ'} (usize × usize)       m1, current (a, b), final (π ξ₁).1
  v ◁ₗown{n} RsvBlocked (usize × usize) κ κ'                       ((l, (a, b)), ([false], ξ₁) :: ζm)
Newlft α ⊑ₗ [κ']
let s = &ˢ v  (type_share_place_instr, lty_sleaf_rsvblk)  s ◁ᵥ &shr{α} …, the place unchanged
let k = snd(s)   (k = b)
Endlft α
Endlft κ'   (unblock: r ◁ᵥ &uniq{κ} …;  v ◁ₗown{n} Blocked … κ)
set_fst(r, k)    ((π ξ₁).1 = (b, b))
Endlft κ    (unblock_tctx_vplace_deep: v ◁ₗown{n} OfTy …, value (π ξ₁).1 = (b, b))
```

The spec is `post (b, b)` from `(a, b)`. This exercises the creation, the share, the two
`κ'` conversions and the final unblocking at the prophesied value.

**2. `v.push(v.len())`, `v: &mut (usize, usize)`.** The whole referent (`K = PUniq κv PHole`,
`Uniq` mode). The spec is `future(v) = (b, b)`. It also reads through the reserved place with
`type_read_place_instr` (`snd` inlined as a field read: `type_read_proj_shr_instr`).

**3. `s.swap(0, s.len() - 1)`, `s: &mut [i32]`.** An unsized whole referent:
- `len` is `(&*s).len()` from the reserved leaf (`type_share_place_instr`, `pctx_sok` of the
  whole referent);
- `swap` is a function taking `&mut [i32]`.
This is the common real-world two-phase pattern for slices.

**4. A field below `&mut`.** `p: &mut (u32, u32)`: `(*p).0` two-phase borrowed, `(*p).1`
written meanwhile (a sibling), `(*p).0` read meanwhile (`κ'` alive), then activation.

**5. The reserved side reads.** `tctx_reserved_uniq_shr`, then `type_load_shr_ty_copy_instr`
(§4.4).

## 7. Decisions for the user

**D1. How steps 2–3 are realized** (the internal mechanism; the rule statements are the same).

- **(R-a) Prophetic reborrow.**
  - `uniq_body_reborrow b1 κ'` gives `b2` with a fresh `ζ₂`, and `i2` is `uniq_restored`.
  - `b2` is shared by `resolve_uniq_body` (`ζ₂ := x`).
  - At `κ'`, `uniq_restored_settle` gives `b1` at an existential new current value `y` and
    `▷ ((π ζ₂).1 :== vπ y)`. With the resolution this gives only `⟨π, vπ y π = vπ x π⟩`, not
    `y = x` (uniq_util.v:2717–2725).
  - So one of two extra costs:
    - (i) a new `uniq_restored_settle_triv` that tracks the pinned state of `b2` through the
      reborrow's `R` (the ghost variable `γk`, uniq_util.v:2652–2654), proving `y = x`
      (about +120 lines, in the hardest file, uniq_util.v);
    - (ii) the value-side rule becomes `∀ a', vπ (uniq_bor_current a') = vπ (uniq_bor_current a) → …`,
      a weaker, user-visible spec.
  - Also one more prophecy variable, `⧗`, and the credits of a reborrow.
- **(R-b) Lifetime-logic reborrow.**
  - `b2` is the borrow of `b1`'s token at `κ'` (`uniq_body_share`, the M7 (b) mechanism of
    `shr_blocked_uniq`), and `i2` is its inheritance.
  - It reuses an existing, proven lemma (with the token guard returned, §4.8).
  - No new variable. `b1` comes back at the same value, depths and index.
- **Recommendation: (R-b).** It is the user's mechanism at the level of the lifetime logic:
  `b2` is a reborrow of `b1` at `κ'`, immediately shared. (R-a) differs only in that `b2`
  carries its own `&uniq` prophecy variable, which no spec can see (it is resolved at once).
  **This needs the user's confirmation**, because the specification says "reborrow `b1` to get
  `b2`".

**D2. The representation of the reserved-blocked place.**
- **(a) A new `lty` constructor `RsvBlocked ty κ κ'` and a pattern `PatRsvBlocked κ κ'`.**
  - Leaves are dispatched on the pattern (§1), so this is the uniform choice.
  - Cost: the 56 inductions, about 20 leaf dispatchers, and the fixpoints of §3.2.
- (b) `Blocked ty κ (o: option lft)`: one constructor, but all 133 `Blocked` occurrences
  change (27 in examples).
- (c) A new `lty` constructor with `lty_pat = PatBlocked κ`, the view attached by the place
  type.
  - No pattern change at `κ'`: no rebody, no extra receipt.
  - But the interpretation would depend on more than the core and the pattern, against the
    invariant stated at ltype.v:1661–1665 ("only the core of the place type matters").
- **Recommendation: (a).**

**D3. The refinement of `reserved_uniq_ty`.** (a) `uniq_borₛ 𝔄`, the refinement of `&uniq`,
with an identity conversion; or (b) a new syn type. **Recommendation: (a).** It is what "it
can become `uniq_ty κ ty`" suggests, and it needs no syn-type work.

**D4. `pat_blk_lfts (PatRsvBlocked κ κ') = [κ]`, or `[κ; κ']`.**
- `[κ]` keeps `pat_ok` unchanged at the conversion and suffices (only `i1` needs a death).
- `[κ; κ']` is harmless (`κ' ⊑ κ`), but the closers' `pat_ok` would then need `κ' ⊑ κp`,
  which is not stored.
- **Recommendation: `[κ]`.**

**D5. Scope of positions in the first implementation.**
- (a) Every position of `type_borrow_place_instr` (the four cases), excluding views.
- (b) Only sized holes; the unsized whole referent (`s.swap(0, s.len()-1)`) and box pointees
  later.
- **Recommendation: (a).** The unsized `Uniq` case comes free from
  `type_borrow_vplace_uniq_fat`, and the fat `Owned` case costs about 150 lines.

**D6. Extra rules beyond the specification** (none of them changes it):
- (i) the place conversion `RsvBlocked → Blocked` as an instruction at any time (§4.5,
  about 40 lines);
- (ii) `tctx_reserved_uniq_shr` (§4.4; recommended, since "both can read");
- (iii) `type_two_phase_borrow_proj_instr`, the projection form, analogue of
  `type_borrow_proj_instr` (place_proj_rules.v:358) (later);
- (iv) the κ'-conversion of a reservation stored in a place leaf
  (`OfTy (&rsv{…})` → `OfTy (&uniq{…})`; later, only if an example needs it).
- **Recommendation:** (ii) now; (i) if cheap; (iii) and (iv) on demand.

**D7. Names.** `reserved_uniq_ty` with notation `&rsv{κ, κ'}`, `RsvBlocked`, `PatRsvBlocked`,
`type_two_phase_borrow_place_instr`. To change if the user prefers others.

## 8. Staged implementation plan

Each stage ends with a clean `make -j8` and a commit pushed to `share`. The interface is
regenerated at stages 3 and 6.

| stage | content | files | lines (±) |
|---|---|---|---|
| 1 | `uniq_body_share_tok` (§4.8); `reserved_uniq_ty` and its obligations (§3.1); `unblock_tctx_reserved_uniq` (§4.6); `reserved_uniq_resolve`; `tctx_reserved_uniq_shr` (§4.4) | place_shr.v, new reserved_uniq.v | +300 |
| 2 | `RsvBlocked`/`PatRsvBlocked`: fixpoints (§3.2), leaves (§3.3), `rsv_blocked_weaken`, depth mono, byte mode (§3.4), wf, `lty_nrc`, `lty_res`/drop/giveup/fold-back cases, the 56 inductions | lstate.v, ltype.v, lpath.v, lty_wf.v, bown_obs.v, pctx_acc.v, uniq_util.v, place_res*.v, place_resolve.v, place_opened.v, … | +550/−60 |
| 3 | `type_two_phase_borrow_place_instr`: the three case lemmas and the dispatcher (§4.1); interface manifest entries | new place_two_phase.v (after place_puniq.v) | +500 |
| 4 | reads (`lty_rleaf_rsvblk`, `lty_rleaf_rfn` generalized, two branches) and shares (`lty_sleaf_rsvblk`, three `_rsvblk` lemmas; the projection rules' new branch) (§4.2, §4.3) | place_res_ops.v, place_read.v, place_share.v, place_fat.v, place_proj_rules.v | +300 |
| 5 | `unblock_tctx_vplace_rsv_deep` (§4.5); optional D6 (i) | place_puniq.v or place_two_phase.v | +180 |
| 6 | examples 1–5 (§6), interface.md, this doc's outcome section | examples/two_phase.v, tools/interface/manifest.txt | +350 |

- **Total:** about +2,200/−60 lines, 4–6 working days.
- **Order:** 1 is independent. 2 → 3 → 4/5 (in parallel) → 6.
- **Gate:** stage 2 must build cleanly before stage 3. It is the stage most likely to slip,
  through `lty_ind'` cases whose existing tactics do not close the new case. The OpenedLty
  constructor stage (f85e5ee), a compound node, was +1,027/−430. A leaf is expected to be
  about half that.
- **Build time:** the new leaf adds cases to `ltype.v`, `bown_obs.v` and `place_res_view.v`,
  the slowest files (byte-prophecies.md §10.6). Expect +3–5 % on the full build.

## 9. Risks and points to check when implementing

- **The witness invariant (§3.2).** Grep for operations that change the spec value at a
  blocked hole: `pctx_set` at that hole, `pctx_meq`, and the conversions of the enclosing
  nodes. For `Blocked` the witness is irrelevant, so nothing guarantees it today.
- **The continuation of the closer** in the `Owned` creation case has to build `b1` and share
  it (§4.1). The resources it needs (`Ghζ`, `⧗u`, `H2`, `£(dh+2)`) must be moved into the
  continuation. This is plain bookkeeping, but the `Owned` proof is already 125 lines long.
- **`ty_shr_guard_proph` of `reserved_uniq_ty`** (§3.1): the later budget for `ξl x0` at the
  inner depths, without the `▷▷` of `uniq_ty`. If it does not fit, put `ty_gho_pers x0` under
  `▷▷`, as `uniq_ty` does (uniq_bor.v:82).
- **`lty_rleaf_rfn` generalized (§4.2)**: its three uses must not depend on `PlaceIn`. The
  view use is vacuous for the new case.
- **`type_endlft` at `κ'`**: `resolve_unblock_tctx` must pass the reservation and the reserved
  place through unchanged (cons-just rules) before `unblock_tctx` converts them.

## 10. Outcome

Implemented on branch `two-phase` (stages 1–6), without new axioms and without `Admitted`.

| item | where |
|---|---|
| `uniq_body_share_tok` (§4.8); `uniq_body_share` its corollary | place_shr.v |
| `reserved_uniq_ty` (`&rsv{κ, κ'}`), `rsv_view`; `unblock_tctx_reserved_uniq`, `reserved_uniq_resolve` (= `resolve_just`), `tctx_reserved_uniq_shr` | reserved_uniq.v (new) |
| `RsvBlocked`, `PatRsvBlocked`, `rsv_lview`, the leaf cases; `lty_rfn`, `lty_nrc`, `lty_nblk`, `lty_blk_all`, `lty_blk_plain` | lstate.v, ltype.v, lpath.v, bown_obs.v, place_res_view.v, … |
| `type_two_phase_borrow_place_instr` and its three cases | place_two_phase.v (new) |
| reads: `lty_rleaf_rsvblk`; shares: `lty_sleaf_rsvblk`, `type_share_vplace_{noshr,uend,fat}_rsvblk` | place_res_ops.v, place_read.v, place_share.v, place_fat.v |
| `rsv_blocked_weaken_vown`, `unblock_tctx_vplace_rsv_deep`, `unblock_tctx_oplace_rsv_deep` | place_two_phase.v |
| examples `rsv_read`, `rsv_share_write`, `rsv_set_snd` | examples/two_phase.v (new) |

**Deviations from the plan.**
1. The leaf views of `uniq_util.v` are unchanged: `PatRsvBlocked` takes their fallback case (as
   `PatShrBlocked`). A reserved leaf is never in the pinned state of a body.
2. Views (of resolved referents): `view_leaf` reads `PatRsvBlocked α _` as `PatBlocked α` (the
   view drops the shared view, `share_view_frsvblk`), instead of excluding reserved leaves in
   `lty_wfg`. (`lty_wfg`'s view flag is only set below `&shr`, so it would not exclude the
   views of resolved referents anyway.) Consequently a reserved leaf is not readable in such a
   view: `pctx_rleaf (PResUniq _ K)` adds `lty_nrsv lt`, and `lty_rleaf_rfn`,
   `lty_rleaf_shared`, `wp_view_racc` take `lty_nrsv`. Two reads in examples/place_res.v prove
   the new conjunct (`split`).
3. `lty_rleaf_rfn` is not generalized to the witness (§4.2): the read of a reserved leaf is a
   separate branch of `wp_vplace_racc_noshr` (`lty_rleaf_rsv_or`), in both modes.
4. `unblock_tctx_vplace_rsv_deep` has the extra premise `lctx_lft_incl E L α (pctx_blft K)`
   (the premise of the creation rule): the closer of the access accepts a new pattern only with
   `pat_ok` of the new pattern for the enclosing borrows; the equality of `pat_blk_lfts` (§4.5)
   is not one of its options.
5. Not done (optional, D6): the conversion `RsvBlocked → Blocked` as an instruction (i), the
   projection form (iii), the conversion of a stored reservation (iv); the unsized example
   (`s.swap(0, s.len() - 1)`, §6 item 3) — the unsized cases of the creation and share rules
   are proved, but not exercised by an example.
6. The share and read rules of reserved leaves exist only in the owned part of the place
   (`lty_sleaf_rsvblk` at `b = true`), as planned (D5); the projection rules needed no change.
