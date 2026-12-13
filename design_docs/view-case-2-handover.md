# Case rules in resolved referents, second part: handover

Branch `view-case-2`, from `memory-model` 62258d19. Follow-up of
design_docs/view-case-handover.md (§7, the open points). Paths are relative to
`src/lambda_verus/typing/`.

## 1. Status

| item | status |
|---|---|
| 1. owned-root form, both rules | done (`type_case_oplace_res_view`, `type_case_oplace_res_view_sumany`) |
| 2a. `pctx_uend K2 = None` (OfTy rules) | done: premise dropped (internal weakening of the closers of `view_pctx_acc`) |
| 2b. `pctx_swf K2` (OfTy rules) | done: premise dropped (`pctx_rext`, given by the view case) |
| 2c. `pctx_unode K2 = false` (both) | done: premise dropped from all four rules (§2.4) |
| 2d. `∀ j, discr_rest …` → `sumany_discr` (SumAny rules) | done (branch `view-case-2d`, §6) |
| 3. examples | owned root: done; whole referent of a nested `&mut`: done; below an unfolded union: done (`res_union_case_type`) |
| 4. closing | see §5 |

## 2. Changes

### 2.1 Owned roots (place_res_case.v)

`type_case_oplace_res_view_gen` (the analogue of `type_case_vplace_res_view_gen`): the place
`p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 lt0) κ)` (`PctxOwnedPath K1`) is opened at
the resolved node (`vroot_bown_gplug_open`); the address `pctx_expr K2 (Load (pctx_vexpr (POwn n K1) p))`
is never a value, so the credits come from a time receipt at its first step; they open the node
(`pctx_mode K1 1` laters) and pay the view case (`view_case`, shared with the root rules); the
pointer is loaded through the frame (`wp_vroot_bframe_ptr`, `wp_ptr_bcellb_load`). After the
reads of the discriminator the node is closed at the new referent (`res_upers_hole_change`, the
fold unchanged), the frame changed at the same bytes (`vroot_bframe_change` with `ob = None`,
`hole_cond_nomask`), the root closed (`vroot_bown_gplug_close`, `vroot_own_own_intro`), the
receipts by `lty_vnrc_plug_le`. The value of the place does not change.

Public rules: see §3.

### 2.2 `pctx_uend` (place_res_ops.v)

`view_pctx_acc_gen` is the former `view_pctx_acc` with the premise of both closers
`pctx_uend K = None ∨ lty_tokleafb lt' = lty_tokleafb lt` weakened to
`pctx_uend K = None ∨ (lty_tokleafb lt' → lty_tokleafb lt)`: at the whole referent of a nested
unique borrow, a new hole with `lty_tokleafb = false` needs nothing of the token part of
`view_uniq`. `view_pctx_acc` (statement unchanged) is its corollary, so no caller changes.
`lty_tokleafb_plug_eq` is replaced by `lty_tokleafb_plug_imp`. `wp_view_case_ofty` uses
`view_pctx_acc_gen` (the sum place has `lty_tokleafb = false`) and lost `pctx_uend K = None`.

### 2.3 `pctx_swf` (place_res_case.v)

`pctx_rext K`: the denotation of `pctx_rfn K x ζm q r` depends only on the denotation, masks
and metadata of `r`. It holds for `pctx_swf K` (`pctx_rext_swf`, from `pctx_rfn_ext`) and below a
shared reference (`pctx_rext_shr`: `pctx_rfn (PShr _ _)` ignores its hole). `res_upers_false_change`
and `res_upers_hole_change` take `pctx_rext K` instead of `pctx_swf K`. The continuation of
`view_case` gets `⌜pctx_rext K⌝` (from `pctx_read_split`; for a nested resolved borrow on the
path the view is empty), so the generic root lemmas lost their premise
`lty_wf _ → pctx_swf K2`, and the public OfTy rules lost `pctx_swf K2`.

### 2.4 `pctx_unode` (place_res_ops.v, place_res_case.v)

`hole_vsame lt lt' r r'` (place_res_ops.v): the masks and the denotation of `r'` are those of
`r`, `lty_vknown lt' → lty_vknown lt`, `lty_excl lt ⊆ lty_excl lt'`, `lty_blft lt ⊆ lty_blft lt'`
(as sets of atoms: the new lifetime is shorter). The first closer of `view_pctx_acc_gen` and of
`view_pctx_acc` takes `pctx_unode K = false ∨ hole_vsame lt lt' r r'` instead of
`pctx_unode K = false ∨ lt' = lt ∧ p' = p ∧ r' = r` (weaker: `hole_vsame_refl`; the callers in
place_read.v and place_share.v now pass `hole_vsame_refl`). In the union branch the union keeps
its `X` and `fbs`: `union_vpin` by `prfn_uchunks_ext_i`, `union_msep` by `union_msep_ext_i` (the
masks of the field from `pctx_rfn_ext`, moved before `view_pctx_acc_gen`), `uplain_out` by
`upat_p_pset_some`, the condition of `nu` by `lty_vknown_plug_imp` and `pctx_excl_mono`, the guard
of the bytes by `lty_blft_plug_sub` and `lft_incl_subseteq`; the pattern of the field may change.
Both case kinds satisfy `hole_vsame` (`hole_vsame_nil`: same masks and denotation from
`hole_res_ok_ofty`/`hole_res_ok_sumany`, moved into Section view_case; `lty_vknown` of the sum
place false; no exclusive bytes and `lty_blft = static` for `OfTy` and `SumAnyLty`), and so does
the shared reference closed at the same refinement below a shared reference in the view. So
`wp_view_case_ofty`, `wp_view_case_sumany`, `view_case_ofty`, `view_case_sumany` and the four
public rules lost `pctx_unode K2 = false`; `pctx_unode_app` was deleted.

## 3. Public changes (statements)

Premise weakenings (premises removed):
- `type_case_vplace_res_view`: `pctx_swf K2 →`, `pctx_uend K2 = None →` and
  `pctx_unode K2 = false →` removed;
- `type_case_vplace_res_view_sumany`, `type_case_oplace_res_view`,
  `type_case_oplace_res_view_sumany`: `pctx_unode K2 = false →` removed.

Now:

```coq
Lemma type_case_vplace_res_view {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  lctx_lft_alive E L (pctx_alft (PResUniq κ K2)) → …
```

New rules:

```coq
Lemma type_case_oplace_res_view {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p n
    (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  lctx_lft_alive E L (pctx_alft (POwn n (pctx_app K1 (PResUniq κ K2)))) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ) +:: T)
    (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (POwn n (pctx_app K1 (PResUniq κ K2))) p))
      of el)
    (λ post '(x -:: cl),
      let 'xinj i _ := to_xsum (pctx_get (POwn n (pctx_app K1 (PResUniq κ K2))) x.1) in
      (trl -!! i) post (x -:: cl))%type.
(* type_case_oplace_res_view_sumany: the same with `PctxNoShr K2`, hole `SumAnyLty EL lts`,
   branches `SumLty EL (sumany_tyl lts) i (lts +!! i)`, premises IntoPlistc,
   `∀ j, discr_rest EL 𝔄l j`, the alive premise. *)
```

`type_case_vplace_res_view_sumany`: statement unchanged. No new axiom.

## 4. Open points and decisions

### 4.1 `pctx_unode K2 = false` (done, §2.4; the plan as it was)

The first closer of `view_pctx_acc_gen` closes a changed hole below an unfolded union only as it
was (`pctx_unode K = false ∨ lt' = lt ∧ p' = p ∧ r' = r`). Plan: a third disjunct
`hole_vsame lt lt' r r'` := equal masks and denotations of `r`, `r'`,
`lty_vknown lt' → lty_vknown lt`, `lty_excl lt ⊆ lty_excl lt'`. In the union branch of the
first closer, with `X`, `fbs` unchanged: `union_vpin` by `prfn_uchunks_ext_i`, `union_msep` by
`union_msep_ext_i` (pctx_tree.v; the masks of the field from `pctx_rfn_ext`), `uplain_out`
unchanged (`upat_p` of a `pset … (Some _)`), and the condition of `nu`: the new `nu` implies the
old one (needs `lty_vknown_plug_imp`, monotonicity of `lty_vknown` along `pctx_plug`) and the
exclusive bytes only grow (needs the monotonicity of `pctx_excl`/`union_excl`). Both case kinds
satisfy `hole_vsame` (`OfTy`: `vknown` true → false, `excl` [] → []; `SumAnyLty`: `vknown`
false → false, `excl` [] → anything), so the premise `pctx_unode K2 = false` can then be removed
from all four rules. Example then: a case below an unfolded union in a view.

### 4.2 `sumany_discr` instead of `∀ j, discr_rest` (skipped, decision)

At a variant with `lty_forget (lts +!! j)` but no `discr_rest`, the discriminator reads
overlap the payload, so its bytes are needed through a guard of the view. The view of a
forgettable payload gives guards of its leaves only (and of paddings), not one guard of the
payload's bytes; reading the discriminant would need a new lemma composing the guards of all
the leaves of the payload with `enum_rest_grd` into a frozen reader (`wp_discr_expr_frozen`).
Not a premise weakening of the existing machinery. Orchestrator decision: deferred as an
optional follow-up (only niche layouts with forgettable payloads in views benefit).

## 5. Closing state (2026-12-11, after 2c)

Branch `view-case-main` (from `origin/main`; the work of `view-case-2` plus 2c), pushed to
`origin`, not merged.

- Full `make clean && make -j16`: clean (exit 0, no `Admitted`). `make -j16 vos && make -j16 vok`
  afterwards: up to date (nothing rebuilt; the full `.vo` build checked all proofs). `make interface`:
  no warning. `make interface-axioms`: 233 checked theorems, accepted axioms only
  (`functional_extensionality_dep`, `Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`).
  `tools/unused_items.py`: 0 items. `tools/interface/closure_check.py`: 0 referenced definitions
  without an entry (at a fixpoint; the `print pctx_unode` entry was removed, as no statement of
  the report uses it any more).
- Statement-level diff of design_docs/interface.md vs `origin/main` (header, counts and locations
  aside):
  - `type_case_vplace_res_view`: premises `pctx_swf K2 →`, `pctx_unode K2 = false →` and
    `pctx_uend K2 = None →` removed (description updated);
  - `type_case_vplace_res_view_sumany`: premise `pctx_unode K2 = false →` removed;
  - new entries `type_case_oplace_res_view`, `type_case_oplace_res_view_sumany` (statements in §3);
  - entry `pctx_unode` (print) removed;
  - new `!assumptions` entries `res_view_case.res_own_case_type`, `res_view_case.res_uniq_case_type`,
    `res_view_case.res_union_case_type`.
  No other statement changed.
- Examples (examples/res_view_case.v): `res_own_case_type`, `res_uniq_case_type` (§1), and
  `res_union_case_type`: `r: &mut U`, `union U { a: Either<i32, i32>, b: i32 }` (c layout), the
  referent `UnionLty` unfolded at `a` (`K2 = PUnionF UL utyl +[None; None] 0 _ PHole`),
  `match (*r).a` with the reads of the payloads below the union in the view. The existing
  examples dropped one `done` each (the removed premise).
- Decision recorded: 2d deferred as an optional follow-up (§4.2).

## 6. 2d: `sumany_discr` in the view-level SumAny case rules

Branch `view-case-2d` (from `origin/main` 8e185e59).

- New file `view_discr.v`. `view_rd G n p sz l`: a guard at `G` of a proposition `P` at the
  locations of the `sz` bytes at `l` (`mfp`, so that it combines with guards of disjoint bytes,
  `guards_mfp_sep`), with bytes `pb` fixed outside the guard, valid at the reads of `p`
  (`pb_reads_ok`), and the bytes of each valid read of `p` from `P` (`prd_acc`).
  `lty_view_rd`: the view of a place that owns its bytes (`lty_forget`, a pattern without blocked
  leaves) gives `view_rd` of its type: the leaves of a sized type their frozen bytes
  (`view_leaf_rd`, `bytes_frz`), the pointers their pointer cells (`ptr_vgrd_rd`), the structs the
  combination of their fields (`view_rd_tuple`), and the types without valid reads (enums,
  unions, unsized types) nothing (`view_rdd_noread`). A read of a uniform discriminator that meets
  the payload of variant `j` is at a valid read of it (`discr_read_payload`, from
  `discr_uniform_pb_read`), so these bytes are all the discriminator reads in the payload.
  `wp_discr_expr_rest_view`: the guard of the rest and `view_rd` of the payload combine into one
  guard of frozen bytes, read by `wp_discr_expr_frozen`.
- `wp_view_case_sumany` (place_res_case.v): premise `discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j)`;
  in the second case the payload's `view_rd` comes from the view of the sum place
  (`view_sum_rd`). `view_case_sumany`, `type_case_vplace_res_view_sumany` and
  `type_case_oplace_res_view_sumany` take `sumany_discr EL lts`.
- Example (examples/res_view_case.v): `res_niche_case_type`, `r: &mut Option<bool>` at the niche
  layout `optb_layout` (examples/niche.v), the referent `SumAnyLty optb_layout +[OfTy (); OfTy bool]`,
  `match *r { None => false, Some(b) => b }`: the discriminator reads the byte of the payload of
  `Some` through its guard in the view. `res_sumany_case_type` uses `sumany_discr_tagged`.
- Interface statement diff vs `origin/main` (header, counts and locations aside):
  - `type_case_vplace_res_view_sumany`, `type_case_oplace_res_view_sumany`: premise
    `(∀ j, discr_rest EL 𝔄l j) →` replaced by the weaker `sumany_discr EL lts →` (description of the
    first updated);
  - new `!assumptions` entry `res_view_case.res_niche_case_type`.
  No other statement changed.
- Closing: `make clean && make -j16` clean (no `Admitted`); `make -j16 vos && make -j16 vok` clean;
  `make interface`: no warning; `make interface-axioms`: 248 checked theorems, accepted axioms only;
  `tools/unused_items.py`: 0 items; `tools/interface/closure_check.py`: 0 missing.
