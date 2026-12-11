# A runtime case on enums inside resolved referents: plan and handover

Branch `view-case` (worktree `~/verus-belt-union3`), from `memory-model`
5cb4b7b3. Background: design_docs/sumany-case-handover.md (§1, §7: the open decision),
design_docs/union-views.md and design_docs/union-d17-handover.md (the views, `view_pctx_acc`,
`wp_view_racc`). Paths are relative to `src/lambda_verus/typing/`.

## 1. Scope

A real `case: GetDiscr …` on an enum place inside the view of a resolved unique borrow
(`PResUniq κ K2` on the path; root `p ◁ₗ pctx_plug (PResUniq κ K2) _`, or an owned root
`p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 _) κ)` with `PctxOwnedPath K1`). Views own
nothing: the discriminant is read through guards of the view (as the reads in views), and the
view is closed at the new hole (the referent's value does not change).

Hole kinds:
- (H1) an `OfTy (enum_ty EL tyl)` leaf: unfolded to `SumLty EL tyl j (OfTy (tyl +!! j))` at the
  variant `j` of the value (as `type_case_vplace_deep`, `type_case_vplace_pshr`). The view of
  the leaf is a shared view of the enum (`view_leaf` = `shr_view`); the discriminant is read by
  `wp_get_discr_shr_view`; the view of the sum place is built from it (`bytes_grd_sum`:
  `enum_rest_grd` and the payload's bytes guard; `enum_shr_pinj`). Also below shared references
  inside the referent (`K2 = K2a ++ PShr κ' K2b`): the shared view is pushed through `K2b`
  (`shr_pctx_view`, as `wp_view_racc`'s second branch), and the hole of `K2a` (a `ShrLty`) is
  closed at the same `lty_fold` with the new `lty_vin` (`lty_vin_plug_change`).
- (H2) a `SumAnyLty EL lts` (well-formed in resolved referents, outside shared references):
  converted to `SumLty EL (sumany_tyl lts) j (lts +!! j)` (the views `view_sum_any` and
  `view_sum` at `j` coincide, at the same refinement: `lty_rfn_sumany_pinj`, `lty_rfn_sum_in`).
  The discriminant is read from `enum_rest_grd` of the view (a guarded, frozen read of the rest
  bytes; each read of the discriminator opens the guard anew with the credits of a time
  receipt, as `wp_discr_expr_frozen`).
- A case on a `SumLty` (variant known): not useful (one branch only); not done.

## 2. Rules (new; place_res_case.v)

```coq
(* H1, root form (K := PResUniq κ K2) and owned form (K := POwn n (K1 ++ PResUniq κ K2)) *)
Lemma type_case_vplace_res_view {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' → pctx_unode K2 = false → pctx_uend K2 = None →
  lctx_lft_alive E L (pctx_alv (PResUniq κ K2) (OfTy (enum_ty EL tyl))) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug (PResUniq κ K2) (SumLty EL tyl i (OfTy (tyl +!! i))) +:: T) (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C (p ◁ₗ pctx_plug (PResUniq κ K2) (OfTy (enum_ty EL tyl)) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
      (trl -!! i) post (x -:: cl)).
(* type_case_oplace_res_view: the same at p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 _) κ). *)
(* H2: type_case_vplace_res_view_sumany / type_case_oplace_res_view_sumany, hole SumAnyLty EL lts,
   branches SumLty EL (sumany_tyl lts) i (lts +!! i), premises IntoPlistc, PctxNoShr K2,
   pctx_unode K2 = false, (∀ j, discr_rest EL 𝔄l j), the same alive premise. *)
```

Premises, against those of the reads in views (`pctx_rleaf`, the alive premise
`pctx_alv K lt ⊓ κs`):
- The alive premise is that of the read (`κs = static`).
- `pctx_unode K2 = false` (no unfolded union on the path in the view, down to the first shared
  reference): `view_pctx_acc`'s first closer closes a *changed* hole only off unions (the
  union view ties the bytes to the fields' place types: `lty_vknown` is `true` for a sized
  `OfTy` and `false` for a sum place, and the bytes closer needs `lty_vknown lt' = lty_vknown
  lt`). Lifting it needs a closer that weakens `lty_vknown` (internal; not planned here).
- (H1) `pctx_uend K2 = None` (the hole is not the whole referent of a nested unique borrow in
  the view): the closer needs `lty_tokleafb lt' = lty_tokleafb lt` there (`true` for `OfTy`,
  `false` for a sum place). Lifting it: allow `lty_tokleafb lt' = false` in the closer
  (`view_uniq` with `b = false` asks for nothing more; internal).
- (H2) `∀ j, discr_rest EL 𝔄l j` instead of `sumany_discr EL lts`: in a view, the payload's
  bytes are guarded only for some place types (a blocked payload has a borrow, no guard), so the
  `lty_forget` alternative of `sumany_discr` does not give the payload's bytes. Tagged layouts
  have it (`discr_rest_tagged`).
- (H2) `PctxNoShr K2`: a `SumAnyLty` is not well-formed below a shared reference.

Proof: one core lemma per hole kind at the view level (`wp_view_case_ofty`,
`wp_view_case_sumany`: from the view of `K2[X]` at `κ`, the guard of `pctx_salv K2 κ`, credits and
a time receipt, `WP GetDiscr (pctx_expr K2 e)` returns `#j` with the view of `K2[X']`), by
`view_pctx_acc` (first closer, at the same depths) / `shr_pctx_view`; then the roots: open the
resolved node (`vplace_own_open` / `vroot_bown_gplug_open`), apply the core lemma, close the
node: `ty_vvalid`, `κ ⊑ ty_lft` unchanged (same fold), `res_upers` (for `K2 = PHole` in H1,
`lty_ruleaf` goes from `Some true` to `Some false`: the observation of the resolution gives that
of `Some false`, `prfn_den (prfn_sum j (inl (PlaceIn a))) = vπ (pinj j a)`; otherwise equal
kinds, the refinement's denotation unchanged, `pctx_rfn_den_change`), the frame
(`vroot_bframe_change`, as `unblock_tctx_oplace_res`), receipts (`lty_num_receipts` equal for H1,
`lty_num_receipts_sumany_ge` for H2), well-formedness (`lty_wf_plug_to`).

## 3. Public changes

New rules only (manifest: the case-analysis section). No existing statement changes; the
internal lemmas used (`view_pctx_acc`, `wp_get_discr_shr_view`, …) are unchanged. No new axiom.

## 4. Examples (examples/res_view_case.v)

- `r: &mut Option<(i32, i32)>` resolved (`ResUniqLty (OfTy …) κ` at the root), `match *r`
  (H1, `K2 = PHole`), reading `(*r as Some).0` in one branch and returning `0` in the other.
- the same below a shared reference inside the referent: `r: &mut &Option<(i32, i32)>`, `match **r`.
- H2: an `Either` referent at any variant (`ResUniqLty (SumAnyLty …) κ`), `match *r`, reading
  `Left.1` / `Right.0`.
- explicit types, `tyapply`/`tyexact`, one `!assumptions` line each.

## 5. Log

- Plan written (this file), commit 71a1d05d.
- place_res_case.v (new; commits 8a54e437, b67c8ede, 0dbf152a):
  - View conversions: `view_ofty_sum` (the view of an `OfTy` enum at variant `j` is its shared
    view and the view of `SumLty EL tyl j (OfTy (tyl +!! j))`), `view_sumany_sum`
    (`enum_rest_grd` and the view of the sum place at `j`, same refinement).
  - Reads through the view: `vcase_read EL 𝔄l j lh G V M` (the reads of the discriminator,
    each opening the guard with the credits of a time receipt, then `V`);
    `enum_rest_grd_ok` (the facts of the rest, `£k`), `wp_discr_expr_rest_grd` (the frozen reads
    of the rest under `discr_rest`, via `wp_discr_expr_frozen` with a reader undefined on the
    payload); the `OfTy` case uses `shr_view_enum_aligned` and `wp_discr_expr_shr_view`.
  - Core lemmas, in two phases (deviation from §2, needed by the masks: the reads of the
    discriminator need `advN`, which the time receipt of the address removes):
    `wp_view_case_ofty` / `wp_view_case_sumany`: from the view of `K2[X]`, the address of the
    hole is computed (`wp_pctx_sexpr`; below a shared reference `shr_pctx_view` first) and the
    continuation gets its alignment and `vcase_read … (view of K2[X'])`. `view_case`
    (Definition) is their common statement; `view_case_ofty`, `view_case_sumany` (the latter splits
    `K2` with `pctx_read_split`: a nested resolved borrow has an empty view).
  - Resolved node: `res_upers_false_change`, `res_upers_hole_change` (kinds equal, or a leaf
    becoming compound at the whole referent, `Some true` → `Some false`), `hole_res_ok` with
    `hole_res_ok_ofty`, `hole_res_ok_sumany`.
  - Root rule, generic: `type_case_vplace_res_view_gen` (as `type_case_vplace_pshr_root`: if the
    address is a value, the credits of the step of `GetDiscr`,
    `wp_pure_persistent_time_receipt_pre`; otherwise those of a time receipt at the address; the
    reads of the discriminator at `⊤`; the node closed with `res_upers_hole_change`, the fold
    unchanged, receipts `≤`, `lty_wf_plug_to`).
  - Public rules (root form only, `p ◁ₗ pctx_plug (PResUniq κ K2) _`):

```coq
Lemma type_case_vplace_res_view {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' → pctx_swf K2 → pctx_unode K2 = false → pctx_uend K2 = None →
  lctx_lft_alive E L (pctx_alv (PResUniq κ K2) (OfTy (enum_ty EL tyl))) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug (PResUniq κ K2) (SumLty EL tyl i (OfTy (tyl +!! i))) +:: T)
    (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C (p ◁ₗ pctx_plug (PResUniq κ K2) (OfTy (enum_ty EL tyl)) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
      (trl -!! i) post (x -:: cl))%type.

Lemma type_case_vplace_res_view_sumany {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ
    (K2: pctx (enumₛ EL 𝔄l) 𝔅) `{!PctxNoShr K2} (lts: hlist lty 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' → pctx_unode K2 = false → (∀ j, discr_rest EL 𝔄l j) →
  lctx_lft_alive E L (pctx_alv (PResUniq κ K2) (SumAnyLty EL lts)) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug (PResUniq κ K2) (SumLty EL (sumany_tyl lts) i (lts +!! i)) +:: T)
    (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C (p ◁ₗ pctx_plug (PResUniq κ K2) (SumAnyLty EL lts) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
      (trl -!! i) post (x -:: cl))%type.
```

  - Premises beyond §2: `pctx_swf K2` in the `OfTy` rule (the slice steps of the path in the view
    are well-formed; `pctx_rfn_den_change` needs it for the observation of the resolution, and
    below a shared reference it does not follow from the well-formedness lemmas at hand; for a
    concrete path it is `done`). For `SumAnyLty` it follows from `pctx_swf_res_of_wf`.
  - Not done: the owned-root form (`p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 _) κ)`,
    §2): it needs a second generic root lemma on `vroot_bown_gplug_open`/`_close` and
    `vroot_bframe_change` (as `unblock_tctx_oplace_res`); the core lemmas (`view_case`) are
    shared. A case on a `SumLty` (variant known): not done (one branch only).
- examples/res_view_case.v (commit 4602f345), tagged `Either<i32, i32>`, a program `res_case`
  reading the payload of each variant (`type_read_place_instr` in the view) and jumping to the
  return continuation:
  - `res_case_type`: `vr ◁ₗ ResUniqLty (OfTy et) κ`, `match *r` (`type_case_vplace_res_view`,
    `K2 = PHole`: the resolved node goes from `Some true` to `Some false`);
  - `res_shr_case_type`: `vr ◁ₗ ResUniqLty (ShrLty (OfTy et) κ') κ`, `match **r`, below the shared
    reference in the view;
  - `res_sumany_case_type`: `vr ◁ₗ ResUniqLty (SumAnyLty EL +[OfTy i32t; OfTy i32t]) κ` (as left by
    a join and `lty_res_uniq_cpd`), `type_case_vplace_res_view_sumany` with `discr_rest_tagged`.
  - Manifest: the two rules (case-analysis section) and three `!assumptions` lines.

## 6. Closing state (2026-12-09)

- Full `make clean && make -j16`: clean (exit 0, no `Admitted`). `make interface`: no warning.
  `make interface-axioms`: 215 checked theorems, accepted axioms only
  (`functional_extensionality_dep`, `Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`).
  `tools/unused_items.py`: only `pctx_wty_moved_strong` (kept).
- Statement-level diff of design_docs/interface.md vs memory-model 5cb4b7b3 (header and counts
  aside): two new entries `type_case_vplace_res_view`, `type_case_vplace_res_view_sumany`
  (case-analysis section; statements as in §5); three new `!assumptions` entries
  `res_view_case.res_case_type`, `res_shr_case_type`, `res_sumany_case_type`. No existing
  statement changed.
- Not merged (branch `view-case`, pushed to `share`).

## 7. Open points / decisions

- The owned-root form (`p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 _) κ)`) is not done
  (second generic root lemma; the view-level part is shared).
- Restrictions of the new rules: `pctx_unode K2 = false` (both), `pctx_uend K2 = None` and
  `pctx_swf K2` (OfTy), `∀ j, discr_rest` instead of `sumany_discr` (SumAnyLty). Lifting the
  first two needs internal closers of `view_pctx_acc` that weaken `lty_vknown` / `lty_tokleafb`.
