# Resolving a unique borrow whose whole referent is shared-blocked or reserved-blocked

Status: design only (no `.v` file changed, nothing built). Checked against `memory-model` at
`a94588cd`. Paths are relative to `src/lambda_verus/`. Claims marked *(expected)* were not
checked in Coq.

Request (user): "make a plan to remove the ShrBlocked and RsvBlocked restrictions on
resolving as well". The mutable case (`UniqLty (UniqBlocked ty α) κ`, lifted by turning the
blocked whole referent into a one-node compound body whose outer variable is reserved on
`[ζ]`) is approved and queued separately. This document plans the other cases and depends on
that lift only where it says so.

## 0. Summary

There are three cases, not two. The current predicate `lty_blkleafb` (ltype.v:5071) also
rejects a *compound* shared-blocked whole referent, and that case needs almost nothing.

| case | interpretation today | conflict with resolving `w` | recommendation | depends on the mutable lift |
|---|---|---|---|---|
| (C) `UniqLty (ShrBlocked lt' β) κ`, `lt'` compound | already a compound body (`cpd_own_t`), with a `shrblk_bown` root node | **none.** `uniq_res_cpd` only needs `lty_is_cpd lt` and `lty_nblkin lt`, and the view exists (`share_view_shrblk_fcpd`) | relax the predicate (stage S0) | no |
| (S) `UniqLty (ShrBlocked (OfTy ty) β) κ` | `shr_blocked_uniq`: the whole body, observer and controller included, is lent to `β`; a **persistent** token guard `@[β] &&> 1:[ξ]` is kept (D13) | the token is frozen into a persistent guard, so no one can take it to resolve `ξ` while `β` lives | **(L)**: lift it to a one-node compound body like the mutable case (unreserved, `ζl = []`). The token guard is then made at the time of an outer share, as for (C) (§9.8 of shrblocked-lty.md). Fallback **(D)**: a revocable token borrow | (L) yes, (D) no |
| (R) `UniqLty (RsvBlocked ty α κ') κ` | `uniq_blocked_uniq ∗ rsv_lview`: exactly the mutable case plus a persistent view | **none of its own.** The guard held by `&rsv` is for the reservation's variable `ζ`, not for `ξ` | the mutable lift, applied to it as well. The node is a reserved-blocked byte leaf; `ξ` is reserved on `[ζ]` | yes |

Final values (no change to the statement shape):
- (S) and (C): `fin(w) = cur(w)`.
- (R): `fin(w) = fin(r)`, the reservation's final value `(π ζ).1`.

Both already come out of the give-up statement `uniq_bor_future x.1 π = prfn_den (lty_rfn lt
(uniq_bor_current x.1) x.2 []) π`.

After S0, the mutable lift, S2 and S3, `lty_blkleafb` is `false` everywhere. `lty_nblkin`
then excludes only opened nodes, so the planned rename to
`lty_no_blocked_referent`/`lty_not_blocked_referent` would be misleading (decision B3).

Cost *(expected)*:
- S0: 100–250 lines.
- S2 (R), on top of the lift: 250–500 lines.
- S3 (S) by (L): 600–1000 new lines and about 300–500 deleted.
- (D) instead of (L): 500–800 lines for the root borrow, plus 300–500 lines for nested borrows.

## 1. Grounding

### 1.1 The restriction

- `lty_blkleafb` (ltype.v:5071) is `true` for `UniqBlocked`, `RsvBlocked` and every
  `ShrBlocked _ _` (compound ones included).
- `lty_nblkin` (5074): every nested `UniqLty lt' _` has `negb (lty_blkleafb lt')`. Opened
  nodes are rejected (`OpenedLty => false`).
- `lty_nblkref lt := negb (lty_blkleafb lt) && lty_nblkin lt` (5086).

Users:
- Give-up rules with `lty_nblkref`: `giveup_vplace_uniq_ctask` (place_res_rslv.v:856),
  `type_giveup_vplace_uniq_instr` (905), `ghost_giveup_vplace_uniq` (925),
  `tctx_drop_vplace_uniq` (place_resolve.v:159), and the root projection forms
  `borrow_proj_root_wp` and its siblings (place_proj_rules.v:302, 360, 402, at
  `pctx_plug K' (UniqBlocked ty α)`).
- Rules with `lty_nblkin`: the compound resolutions `uniq_res_cpd` (place_res_rslv.v:379),
  `uniq_nval_res_cpd` (512), `lty_res_uniq_cpd` (592), `vroot_res_uniq_cpd` (683), and the
  view induction `lty_share_view_gen` (place_res_view.v:2104).
- In the view induction, the nested `UniqLty` case rejects `UniqBlocked` and `ShrBlocked`
  referents by `done` (place_res_view.v:2124–2129).
- Interface: `lty_nblkref`/`lty_nblkin` entries (design_docs/interface.md:5540, 5545).

### 1.2 What the prophecy layer allows

- Resolving `ξ` needs its observer `.VO` and controller `.PC` (or the token `1:[ξ]` that they
  hold together, `uniq_proph_tok`). The dependencies need only fractions, which may be
  guarded: `proph_resolve` (prophecy.v:1013), `uniq_resolve_guarded` (uniq_cmra.v:635).
- Reserving `ξ` on `ζl` (`proph_reserve`, prophecy.v:1095) uses `q:+[ζl]` only at that moment
  and gives the fractions back. Pre-resolving a reserved variable at a value that depends only
  on `ζl` needs no token (`proph_idx_bor_gen_preresolve_rsv`, util/proph_bor.v:712).
- A reserved variable cannot be guarded, because no resolution may depend on it
  (shrblocked-lty.md §7.6).

### 1.3 Case (S) in detail

- **Creation.** `type_share_vplace_uend` (place_share.v:619) calls `uniq_body_share_tok`
  (place_shr.v:84). That call borrows `proph_bor_tok ξ … ∗ ghost_var` at `β`, and
  `proph_bor_tok_share_gen` (util/proph_bor.v:876) does the rest:
  - the borrow is joined with the unnested index borrow;
  - it is split into `TokBor := &{β ⊓ κ}(∃ wπ, .VO[ξ] ∗ .PC[ξ] _ wπ ∗ Φ wπ)` and the
    payload;
  - `TokBor` is **frozen and turned into a persistent guard** `@[β ⊓ κ] &&> 1:[ξ]`.
- **The leaf.** `shr_blocked_uniq` (ltype.v:988) keeps that guard (`TokG`), the shared view,
  the persistent component, and the inheritance `[†β] ={lazyB}=∗ uniq_body …`.
- **Users of `TokG`:**
  - `uniq_leaf_share` (place_share_comp.v:573, the `ShrBlocked` branch at 627–661). It builds
    `ty_shr (&uniq{κ} ty)` when a place *containing* `w` is shared at `α ⊑ β`.
  - Pass-through only: the read at place_read.v:966, the re-share
    `type_share_vplace_uend_shrblk` (place_share.v:705), and the unblock
    `unblock_shr_blocked_kind` (place_puniq.v:2074, which drops it).
- **Where the conflict comes from.** The guard is needed only *during an outer share*, and
  while an outer share lives `w` is frozen and cannot be given up. It is the persistence of the
  guard, made at the inner share and valid for all of `β`, that rules out a resolution while
  `β` lives.

### 1.4 Case (C)

- `lty_is_cpd (ShrBlocked lt' _)` holds for a compound `lt'` (ltype.v:5046), so the referent
  is a `cpd_own_t` body (ltype.v:2153; token `cpd_rtok`, 2129, which is reserved, or
  unreserved at `[]`).
- `lty_nblkin (ShrBlocked lt' _) = lty_nblkin lt'`.
- The fat view of the root exists: `share_view_shrblk_fcpd` (place_res_view.v:1194).
- The resolution by sharing in `uniq_res_cpd` uses a guard of `κ ⊓ lty_sbl lt`, and
  `lty_sbl (ShrBlocked _ β) = β` (place_res_view.v:428).

So only the `negb (lty_blkleafb lt)` conjunct of `lty_nblkref` (and of `lty_nblkin` for
nested borrows) rejects it.

### 1.5 Case (R)

- In the whole-referent case, `type_two_phase_borrow_vplace_uniq_fat`
  (place_two_phase.v:189) does three things:
  - it reborrows `w`'s body into `b1` with a fresh `ζ` (`uniq_body_reborrow`, 261);
  - it takes `ζ`'s token (`proph_idx_bor_gen_tok_acc`, 267);
  - it then shares `b1` at `κ'` (`uniq_body_share_tok`, 287).
- The guard `TG` of `1:[ζ]` goes to `&rsv` (`rsv_view`).
- The hole is `uniq_blocked_uniq κ ξi ty α ∗ rsv_lview` (ltype.v:1018–1020). This is the
  mutable case's leaf plus a persistent view, and its refinement is `PlaceGhost y ζi`.
- `ξ` itself is in the reborrow structure exactly as for `UniqBlocked`. Nothing about `RsvBlocked`
  conflicts with resolving `ξ`. The earlier evaluation kept it excluded, but the only
  related decision is "no `RsvBlocked` in a *shared* place" (shrblocked-lty.md §7.7), which is
  about sharing, not resolving.

## 2. Final values

- **(S)/(C).** No write can happen while the referent is shared. After `w` is given up, nobody
  can write it once `β` ends. So `fin(w) = cur(w)`.
  - `lty_rfn (ShrBlocked (OfTy ty) β) x … = PlaceIn x`, whose denotation is `vπ x`.
  - For (C), the denotation is that of the frozen tree.
  - The give-up statements are unchanged in shape.
  - The dependencies of `vπ x` are guarded through `ty_shr β x` (`ty_shr_guard_proph`,
    `proph_grd` form), which is why the rules keep `lctx_lft_alive E L (lty_sbl lt)` (already a
    premise).
- **(R).** The activation of the reservation may write. So `fin(w) = fin(rsv) = (π ζ).1`, the
  denotation of `PlaceGhost y ζi`: the same as the mutable case's `fin(w) = fin(r)`. It is
  reached by pre-resolving `ξ` through its reservation on `[ζ]`.

## 3. Case (S): the options

| option | idea | `uniq_leaf_share` / D13 | two-phase (`reserved_uniq_ty`) | the mutable lift | verdict |
|---|---|---|---|---|---|
| (a) resolve at share time, keep only the observation (the `⟨(π ξ).1 = vπ x0⟩` disjunct of `uniq_ty`'s `ty_shr`, §7.2) | `ξ := cur` when `*w` is shared | fine (resolved disjunct) | unaffected | unaffected | **unsound for a kept borrow**: after `β` ends, `w` is `UniqLty (OfTy ty) κ` again and may be written, so `fin(w) ≠ cur` in general. It is sound only as a combined "share and give up" rule, which is the existing workaround (resolve first, then share) in another form. Mapping `ξ` to a fresh `ζ` first (`proph_idx_bor_gen_map`) only moves the same guard problem to `ζ`. Rejected |
| (b) reserve `ξ` at share time (on the variables of `x`) | pre-resolve at give-up | **breaks**: a reserved variable cannot be guarded (§1.2), and `ty_shr (&uniq)` needs a guard of the token or an observation | unaffected | similar in spirit | rejected as stated. (L) is (b) with an *empty* reservation, which does not break the guard |
| (D) revocable token | keep `TokBor` (§1.3) unfrozen in `shr_blocked_uniq` instead of the guard | `uniq_leaf_share` reborrows `TokBor` at `α ⊓ κ`, freezes it and guards it. Its inheritance gets `TokBor` back at `[†α]` from the reborrow | unchanged: `uniq_body_share_tok` stays, derived from a new `…_tbor` variant (old = new + freeze + guard) | independent | sound, local. Root give-up: open `TokBor` with a guard of `β ⊓ κ`, resolve `ξ` with guarded dependencies (as the second half of `proph_idx_bor_gen_resolve_share`), close. Nested borrows need a `&{κ}(&{β ⊓ κ'} …)` unnest and a view variant at `κ ⊓ κ' ⊓ β`; this does not fit `view_uniq`'s guard at `κ ⊓ κ'`, so it is extra work |
| (L) lift to a one-node compound body | `UniqLty (ShrBlocked (OfTy ty) β) κ` is interpreted like (C): a `cpd_own_t` body (token unreserved, `ζl = []`, since `PlaceIn x` is not prophetic), whose root node is the leaf in byte mode (`shr_blocked_owned_b`/`rshr_blocked_owned_b`, as for a shared-blocked leaf strictly inside a referent) | the `ShrBlocked` branch of `uniq_leaf_share` is deleted. The place goes through `uniq_cpd_share` (place_share_comp.v:686), which already makes the guard `@[α ⊓ κ] &&> 1:[ξ]` at outer-share time from the unreserved observer (§9.8 of shrblocked-lty.md): D13 is kept, made at the outer share and not stored | unchanged: `uniq_body_share_tok` keeps its two-phase use only | **shares its infrastructure**: the conversion between a leaf body and a one-node compound body, the dispatch predicate, and the conversion back at the unblock | sound. Root and nested borrows go through the existing compound resolution and views (`uniq_res_cpd`, `share_view_uniq_cpd`). `shr_blocked_uniq` is deleted. **Recommended** |

**(L) in more detail** *(expected)*:
- **The share** (`type_share_vplace_uend`, statement unchanged). Open the body of `w` at the
  hole, with the guard of `pctx_ulft K` that the rule already has. Convert the leaf body
  `ofty_uniq` into a one-node `cpd_own_t` with the mutable lift's conversion. Share the leaf
  node in byte mode, as the noshr leaf share does inside a body. Close the body.
- **Re-share and reads.** They become the existing in-body shared-blocked leaf cases.
- **The unblock** (`unblock_tctx_vplace_shr_deep[_ofty]`, place_share_comp.v:2783,
  place_puniq.v:2101).
  - The node's inheritance gives the leaf back. The one-node body is then converted back to
    `ofty_uniq`, the same conversion the mutable lift needs at the end of a reborrow.
  - The rule already has `lctx_lft_alive E L (pctx_alv K _)`, which covers `κ`. If the lift
    does this conversion lazily (a `guarded_upd` at `κ`), (L) uses the same mechanism.
- **The outer share.** `lty_uleaf` (lty_wf.v:107) loses its `ShrBlocked` case, and
  `lty_ucpd`/`lty_shrinb u (UniqLty …)` gains it. The referent `ShrBlocked (OfTy ty) β` is
  `lty_shrinb false` and sized. **Restriction:** today's leaf branch also allows an unsized
  `ty`, so the lifted form must also cover a fat root, or (L) loses the outer share of
  `&mut [T]` with a shared referent (decision B2).
- **The give-up.** `uniq_res_cpd` with the root node's view (`share_view_fshrblk`, already a
  fat leaf view) gives `⟨(π ξ).1 = vπ x⟩`.

## 4. Case (R): plan

This rides on the mutable lift.

1. **Creation** (`type_two_phase_borrow_vplace_uniq_fat`), in this order:
   - reborrow `w`'s body into `b1` (`ζ`), as today;
   - while `ζ`'s token is in hand (line 267), reserve `ξ` on `[ζ]`. This is the step the
     mutable lift adds to the reborrow at a whole referent, and it needs only `q:[ζ]` for a
     moment;
   - build the one-node body whose node is the reserved-blocked byte leaf (`leaf_bown` at
     `PatRsvBlocked`, which already exists for holes strictly inside a referent);
   - then share `b1` at `κ'`, which gives `TG`.

   The reservation must come before the share: after it, `ζ`'s token is inside the guard,
   from which a fraction could still be taken through the guard, but there is no reason to.
2. **The end of the first phase** (`unblock_tctx_vplace_rsv_deep`, place_two_phase.v:560): on
   the node, as for inner holes (`rsv_blocked_weaken_hbown`). The node becomes the lift's
   `UniqBlocked` node.
3. **The give-up.** The compound pre-resolution through the reservation (`tctx_drop_vplace_uniq`'s
   compound path, `uniq_res_cpd`) gives `(π ξ).1 = (π ζ).1`.
   - The log invariant holds: `ζ` is unresolved when `ξ` is reserved (`rsv_ok`), and the later
     resolution of `ζ` by the activated reservation does not depend on `ξ`.
   - `TG` and `reserved_uniq_ty` are untouched.
4. **Nested borrows.** A nested `UniqLty (RsvBlocked …) κ'` inside a resolved referent becomes
   a nested compound borrow (`share_view_uniq_cpd`) whose node view is `share_view_frsvblk`
   (which already reads `PatRsvBlocked` as `PatBlocked`).

## 5. Statement impact

**Only weaker premises; no shape change.**
- `lty_blkleafb` loses `ShrBlocked` (S0 and S3) and then `RsvBlocked` (S2). The mutable lift
  removes `UniqBlocked`. Every rule above with `lty_nblkref`/`lty_nblkin` gets a weaker premise.
- Conclusions are unchanged. For (C) and (S), `prfn_den` of `PlaceIn x`, or of the frozen
  tree, is the current value. For (R), it is that of `PlaceGhost y ζi`.
- `lty_sbl` is unchanged and already a premise.

**Internal shape changes** (none in interface statements):
- The interpretation of `UniqLty (ShrBlocked (OfTy ty) β) κ` and `UniqLty (RsvBlocked …) κ` in
  `Uniq` mode: the lift's dispatch, in `leaf_uniq` (ltype.v:1008) and `ltype_own_gcp`.
- `shr_blocked_uniq` is deleted (L).
- `lty_uleaf` shrinks and `lty_ucpd` grows (L).
- `uniq_leaf_share` loses a branch.
- With (D) instead: `shr_blocked_uniq` gets a non-persistent conjunct, and a new
  `proph_bor_tok_share_gen_bor`/`uniq_body_share_tbor` appears.

**Interface:** the definitions of `lty_nblkref`/`lty_nblkin` change; regenerate `interface.md`.

**Not covered:** in-place resolution (`lty_res` into `ResUniqLty`) of a borrow with a
shared-blocked *leaf* referent. `lty_ruleaf (ShrBlocked (OfTy _) _) = None` (ltype.v:621), so
`ResUniqLty (ShrBlocked (OfTy ty) β) κ` has no node. Under (L), `lty_res_uniq_cpd` would apply
if `lty_ruleaf` accepted the lifted form, which is optional (decision B4).

## 6. Staged plan

All stages on a dedicated branch, merged into `memory-model` once at the end.

- **S0 (independent, now): case (C).**
  - Change `lty_blkleafb (ShrBlocked lt' _)` to `lty_ofty lt'`.
  - In `lty_share_view_gen`, the nested `ShrBlocked` case becomes `by apply Hcpd`.
  - Re-check `giveup_vplace_uniq_ctask` (compound branch), `tctx_drop_vplace_uniq`
    (`lty_blk_plain` recurses into `ShrBlocked`) and the `lty_nblkin` lemmas.
  - Add an example: `*w` (a pair) shared whole at `β`, `w` given up, the shared reference
    returned.
  - 100–250 lines. Risk: low (the proofs are expected to go through as they are).
- **S1 = the mutable lift (queued separately).** The hooks this plan needs from it:
  - a dispatch predicate (for example `lty_rcpd lt := lty_is_cpd lt ∨ <blocked whole-referent
    leaf>`) that can be extended to `ShrBlocked (OfTy _) _` and `RsvBlocked`;
  - the conversions `ofty_uniq` ↔ one-node `cpd_own_t`, both reserved (`[ζ]`) and unreserved
    (`[]`), at fat roots too;
  - the conversion back at the end of a block.
- **S2: case (R)** (§4). 250–500 lines. Risk: low to medium (a byte-mode reserved leaf at a fat
  root, for an unsized `ty`).
- **S3: case (S) by (L)** (§3). 600–1000 new lines, 300–500 deleted (`shr_blocked_uniq`, the
  `ShrBlocked` branches of `uniq_leaf_share`, `type_share_vplace_uend_shrblk`, place_read.v:966,
  `unblock_shr_blocked_kind`'s `Uniq` case). Risk: medium (the share inside the body at the
  root; outer shares of unsized referents, B2).
- **S4: cleanup.** `lty_blkleafb` is `false` everywhere: delete it, and simplify
  `lty_nblkin`/`lty_nblkref` to "no opened node in a nested borrow" and rename them (B3).
  Update comments (ltype.v:5060–5070, lty_wf.v:105, place_shr.v:83, place_share.v:17/36/244).
  Regenerate the interface. Examples:
  - `fn f<'a>(w: &'a mut T) -> &'a T { &*w }`;
  - the two-phase `w.push(w.len())` with `w: &mut Vec<_>` given up after the call;
  - a nested one: `x.m: &mut i32` with `*x.m` shared, `x` resolved.

If S1 is delayed, S3 can be done by (D) without S1, and S2 waits.

## 7. Decisions

- **B1. The approach for case (S).**
  - (L) one-node compound body, after the mutable lift;
  - (D) revocable token borrow, standalone;
  - leave (S) excluded.

  **Recommendation: (L).** It covers root and nested borrows with the existing compound
  machinery, deletes the special D13 path, and shares its work with the lift. Choose (D) only
  if (S) is wanted before the lift lands.
- **B2. Outer shares of a borrow with an unsized shared-blocked referent** (allowed today by
  `uniq_leaf_share`).
  - (a) the lifted form covers fat roots;
  - (b) accept losing that case.

  **Recommendation: (a)** if the lift handles fat roots anyway; otherwise check whether any
  example uses it (none found by name) and accept (b).
- **B3. The rename.** Once S2 and S3 are done, the queued names `lty_no_blocked_referent`/`lty_not_blocked_referent`
  describe nothing.

  **Recommendation:** do S0 first, then rename to what is left at the end (for example
  `lty_nopened_borrow`), or drop the predicate if opened nodes are excluded elsewhere. Do not
  carry out the queued rename in between.
- **B4. In-place resolution into `ResUniqLty`** for the lifted referents. **Recommendation:**
  leave it out (not requested); revisit with `lty_ruleaf`.
- **B5. Ordering.** **Recommendation:** S0 now and independently; S2 and S3 right after S1.

## 8. Soundness flags

1. (a) is unsound for a borrow that is kept: the value can change after `β`.
2. (L): the outer variable must be *unreserved* (`ζl = []`) in the lifted shared form, because
   the outer share takes its guard from the observer. The refinement `PlaceIn x` is not
   prophetic, so `prfn_rsv r []` holds and the resolution by sharing
   (`proph_idx_bor_gen_resolve_share_rsv`) covers `vπ x` with guards at `κ ⊓ β`.
3. (R): reserve `ξ` on `[ζ]` **before** `b1` is shared (its token then goes into `TG`). The
   reservation needs only a fraction, and only at that moment.
4. (D): `TokBor` must be back (the outer share's inheritance has run) before a give-up. The
   type system ensures this, because `w` is inside a shared-blocked node while the outer share
   lives. The guard handed out is at `α ⊓ κ`, so it is dead once `α` ends.
5. (C): nothing new: the same resolution path as a compound referent with an inner
   shared-blocked node.

## 9. Deviations in the implementation (branch `whole-referent-resolve`)

- **The dispatch is by pattern, not by a new predicate.** In `Uniq` mode a leaf is interpreted at
  its pattern (`leaf_uniq`). The lift redefines the blocked case: `uniq_blocked_uniq` is the
  one-node compound body `cpd_own κ ξi ty (PatUniqBlocked α) (leaf_cnode ty) (inl lr)`
  (`leaf_cnode ty` is the `Owned 0` leaf at a fat position, the node `ltype_obown` of `OfTy ty`
  and `UniqBlocked ty α`), at a prophetic refinement. `lty_is_cpd`/`lty_cpdb` are unchanged, so
  no case analysis on compound places changes; no `lty_rcpd` was needed.
- **S1 and S2 are one change.** The reserved-blocked leaf in `Uniq` mode is the blocked leaf next
  to its shared view (`uniq_blocked_uniq … ∗ rsv_lview …`), as before; the end of the first phase
  (`rsv_blocked_weaken_vown`) drops the view, so both must have the same body. The node of a
  reserved-blocked whole referent is therefore the *blocked* leaf (`PatUniqBlocked α` in the
  state of the body), not a reserved-blocked byte leaf (§4.1): the shared view stays outside the
  body. The creation (`type_two_phase_borrow_vplace_uniq_fat`) reserves `ξ` on `[ζ]` in the
  closer, before `b1` is shared, as planned (soundness flag 3).
- **The creation** is `uniq_body_lift_reborrow`: the body is converted to a one-node body at the
  unblocked leaf (`ofty_uniq_cpd`), opened (`cpd_rebody_gen`), its leaf borrowed as an `Owned 0`
  leaf (as `borrow_wp_fat`), and closed at the blocked node with the token of the new variable
  (reserving `ξ` on it, and the enclosing bodies through the outer closer). The old reborrow of a
  whole body (`uniq_body_reborrow`, `uniq_restored`, `proph_idx_bor_gen_reborrow`) is deleted.
- **The unblock** is `uniq_blocked_uniq_unblock` (from `cpd_own_unblock_fold`), which takes a
  later credit; `leaf_uniq_unblock` now also takes `proph_ctx`, `uniq_ctx` and `£1` (internal).
- **The root give-up** pre-resolves through the reservation (`cpd_leaf_preresolve`, used by
  `tctx_drop_vplace_uniq` and `giveup_vplace_uniq_ctask`), as planned.
- **Views of nested borrows.** The flag of `view_uniq` (whether the view keeps a guard of the token
  of the nested borrow) is `lty_tokleafb`: no longer `true` at a blocked or reserved-blocked
  referent, whose body is compound. Consequence for the (internal) rule
  `unblock_tctx_oplace_res` (unblocking a blocked leaf inside the view of a resolved borrow): it
  gains the premise `pctx_uend K2 = None` (the leaf is not the whole referent of a unique borrow
  in the view), which held in every case that could be built before (such views could not be
  built, `lty_nblkin`); `view_pctx_acc` takes `pctx_uend K = None ∨ lty_tokleafb lt' = lty_tokleafb
  lt`. This rule is not in the interface report.
- **New share-view lemmas** `share_view_uniq_blk` and `share_view_uniq_rsvblk` (copies of
  `share_view_uniq_cpd` at the one-node body).
- **S3 by (L), as planned, with these details.** `shr_blocked_uniq` is the one-node body at
  `PatShrBlocked α PatLeaf` (node `leaf_cnode ty`: `rshr_blocked_owned_b`) next to the persistent
  shared view `rsv_lview α ty lr` (the bytes guard and the sharing predicate; reads and re-shares
  use it), at an unreserved or reserved observer; no token guard is stored. Created by
  `uniq_body_lift_share` (`rofty_owned_share_at`, moved from `place_root.v` to
  `place_share.v`). The outer share (`uniq_leaf_share`, its shared-blocked branch, which now
  takes `proph_ctx`/`uniq_ctx`) unreserves the observer and lends its token to `α`, as
  `uniq_cpd_share`.
- **The leaf view of a one-node body at a shared-blocked leaf.** The body of a compound place
  also has a leaf view (`cpd_contents` = node ∧ `leaf_contents`), which needs the bytes of an
  unblocked leaf. At a shared-blocked leaf refinement `norm_pat` now sees the leaf as blocked at
  `α` (`PatShrBlocked α _ ↦ PatUniqBlocked α`, `lstate.v`), so the leaf view is the inheritance
  of the node (`cpd_contents_shrblk_leaf`).
- **The unblock** keeps the exact value and depths (`shr_blocked_uniq_unblock`, from a
  generalization `cpd_own_unblock_fold_gen` of `cpd_own_unblock_fold` with a postcondition on
  the value and the depths). `unblock_shr_blocked_kind` is deleted; `unblock_shr_blocked_bkind`
  is the `Owned` case; `unblock_tctx_vplace_shr_deep_ofty` (statement unchanged) folds the
  `Uniq` case back with a guard and a credit.
- **The root give-up** of a shared-blocked leaf referent: `uniq_res_shrblk` (with a step: the
  current value's prophecy variables are guarded by the sharing at `κ ⊓ β`), and
  `cpd_leaf_preresolve` without a step for a prophecy-independent type (`tctx_drop_vplace_uniq`).
  Nested: `share_view_uniq_shrblk`; the view flag `lty_tokleafb` is now `lty_ofty`.
- **B2:** the shared and the mutable lifts work at fat roots (examples `reborrow_nested`,
  `share_give` at `[i32]`).
- **B3:** `lty_blkleafb` became `false` everywhere and is deleted; `lty_nblkin` was only "no opened
  node", renamed `lty_no_opened`; `lty_nblkref` (= `lty_no_opened` now) is deleted and its
  premises read `lty_no_opened lt = true` (equivalent to the old premise minus the excluded
  whole referents, i.e. weaker).
