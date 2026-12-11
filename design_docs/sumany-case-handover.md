# A runtime case on `SumAnyLty` at any readable location: plan and handover

Branch `sumany-case` (worktree `~/verus-belt-union3`), from `memory-model`
decac5e6 (SumAnyLty below `&mut` merged). Background: design_docs/multi-variant-sum.md (§3.2,
the discriminant condition F1), design_docs/sumany-uniq-handover.md (§2.3: the deep runtime case
was "not planned"). Paths are relative to `src/lambda_verus/typing/`.

## 1. Where a `SumAnyLty` can be cased on

`lty_wfg (SumAnyLty _ _)` needs `wp_view s = false` (lty_wf.v): a `SumAnyLty` is well-formed at
owned positions, below unique borrows (`UIn`, `URoot`) and inside resolved referents
(`wpos_res` of a non-view position), never below a shared reference or in another view.

- **Owned places** (`p ◁ₗown{n} pctx_plug K _`, `PctxOwnedPath K`): `type_case_oplace_sumany`
  (place_sum_any.v) exists, with `sumany_discr EL lts` and
  `PctxNoExcl K (hcmap (λ _ lt, lty_excl lt) lts)` (decision 64). Unchanged.
- **Places rooted at a value with unique borrows on the path** (`p ◁ₗ pctx_plug K _`,
  `PctxNoShr K`, `PctxVRoot K`; this also covers owned roots `POwn n K`): **new rule**
  `type_case_vplace_sumany_deep` (§2).
- **Below shared references**: `SumAnyLty` is not well-formed there; no rule.
- **Inside resolved referents** (`PResUniq κ K2`, a read-only view): there is no case rule
  for any enum inside a resolved referent today, not even on an `OfTy` leaf (the case rules
  are `type_case_oplace`, `type_case_vplace_deep`, `type_case_oplace_res` (resolved *leaves*
  `OfRes`, a different thing) and the shared-view rules of place_pshr.v, which take `PShr`
  only). A case there would be a new rule family (an access to the view at the hole, a guarded
  read of the tag from `enum_rest_grd`, and a re-closing of the resolved place with the view at
  the variant). **Not part of this task; decision needed** if it is wanted (it would cover
  `OfTy` enums in resolved referents as well).

## 2. The new rule (place_sum_any_deep.v)

```coq
Lemma type_case_vplace_sumany_deep {EL 𝔄l 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (lts: hlist lty 𝔄l)
    `{!PctxNoExcl K (hcmap (λ _ lt, lty_excl lt) lts)} (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' → sumany_discr EL lts →
  lctx_lft_alive E L (pctx_alv K (SumAnyLty EL lts) ⊓ ty_lft (lty_fold (SumAnyLty EL lts))) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) i (lts +!! i)) +:: T) (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C (p ◁ₗ pctx_plug K (SumAnyLty EL lts) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr K p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1) in (trl -!! i) post (x -:: cl)).
```

Premises: those of `type_case_oplace_sumany` (`sumany_discr`, `PctxNoExcl`) and the alive
premise of `type_sumany_vplace_elim` (the borrows on the path are opened, and in `Uniq` mode
the body of the innermost borrow is run, which needs `ty_lft` of the folded type). The program
is the plain `case: GetDiscr …` (no `Seq Skip Skip`): the credits come from the first step, as
in `type_case_vplace_deep`.

Proof (one step, as `type_case_vplace_deep`):
1. `wp_persistent_time_receipt` on the `GetDiscr` gives `£(advance_credits D)`;
   `vroot_bacc` at the `SumAnyLty` hole; the address by `wp_pctx_vbptrs`.
2. A hole-level lemma `wp_get_discr_hole_sumany`: at the variant `j` of the value, the hole
   `SumAnyLty EL lts` becomes `SumLty EL (sumany_tyl lts) j (lts +!! j)` at the same byte tree
   and refinement (`sumany_sum_obown`, `lty_rfn_sumany_pinj`, `lty_rfn_sum_in`), and the
   discriminant `j` is read:
   - `Owned` mode (hole strictly inside a referent, or below owned pointers only): the node at
     the backend `bkh`; the read is that of `wp_get_discr_oplace_sum`, factored as
     `wp_get_discr_bown_sum` (any backend, `bk_wf bk`): under `discr_rest` from the rest of the
     bytes through the guard of the backend (`enum_rest_atb_grd`, `wp_get_discr_rest`), else
     with the bytes of the payload (`ltype_obownb_peek`, `wp_get_discr_bkfbytes`).
   - `Uniq` mode (the hole is the whole referent of the innermost borrow): the body switch of
     `vplace_conv_uniq_fhole_pre` (`cpd_rebody`, run the node with `£1`, convert, the lender
     view `cpd_contents_eager_fat`), with the read of the node (at backend `[]`, `bk_wf_nil`)
     between the run and the close of the body (the borrow stays open across the `GetDiscr`).
3. The closer of `vroot_bacc` at the new hole (pattern inclusion `sumany_sum_pat_sub`, the
   frame condition from `PctxNoExcl`), then `wp_case` into branch `j`.

`wp_get_discr_oplace_sum` and the owned rule are unchanged (place_sum_any.v is not edited);
the backend read is duplicated in the new lemma (a possible later refactoring).

## 3. Public changes

New rule `type_case_vplace_sumany_deep` only (manifest: the "Below unique borrows" paragraph of
the enums-at-any-variant section). No existing statement changes; no new axiom.

## 4. Examples

- examples/sum_any_uniq.v, `get_snd2_type`: `r: &mut Either<(i32, i32), (i32, i32)>`,
  `match *r { Left((ref mut x, _)) | Right((_, ref mut x)) => x }` joins (`ltsb α`, `Left.0` /
  `Right.1` blocked), then a real case on `*r` (the new rule, `Uniq` mode at the whole
  referent), reading `Left.1` in one branch and `Right.0` in the other (different code), the
  give-up of `r` at the `SumLty` referent, and `(x, y)` returned.
- An owned example: the same with an owned `e` (`vx ◁ₗown{n}`), the real case by
  `type_case_oplace_sumany`, reading `Left.1` / `Right.0`.
(Implemented as `get_other_type` and `own_other_type`, §5.)
- `!assumptions` lines for both.

## 5. Log

- Plan written (this file), commit 2175d2c7. No public change beyond the new rule was needed,
  so the implementation went ahead; the resolved-referent case (§1) is left as a decision.
- **Rule done** (commit e1edd4af), place_sum_any_deep.v (imports place_res_view, pctx_xacc,
  lty_forget in addition):
  - `wp_get_discr_bown_sum` (internal): the backend read of `wp_get_discr_oplace_sum`, for a
    `SumLty` node at any backend and any `o`/`iv`/mode (`c = v = false`).
  - `wp_get_discr_hole_sumany` (internal): the hole-level read and conversion, both modes, as
    planned in §2. In `Uniq` mode: `cpd_rebody` with the new node, run with `£1`,
    `sumany_sum_obown` on the node (unfattened, backend `[]`), the read, then
    `ltype_bown_obs_keep`, the close with `cpd_contents_eager_fat`, as in
    `vplace_conv_uniq_fhole_pre` (whose body is duplicated around the read; a refactoring into
    an open/close accessor of the body is possible later).
  - `type_case_vplace_sumany_deep` (public), the statement of §2 unchanged.
- **Examples done** (commit abdbb116), examples/sum_any_uniq.v:
  - `get_other_type`: `r: &mut Either<(i32, i32), (i32, i32)>`, reborrows of `Left.0` /
    `Right.1` at the lifetime of `r` join at `UniqLty (SumAnyLty EL (ltsb α)) α`; in the
    continuation, `type_case_vplace_sumany_deep` (`Uniq` mode) with `sumany_discr_tagged`,
    then `Left.1` read at `Left` and `Right.0` at `Right` (`type_read_place_instr`), the
    give-up of `r` at the sum place, `(x, y)` returned.
  - `own_other_type`: `vx ◁ₗown{n} OfTy et`, reborrows of `Left.0` / `Right.1` at a lifetime
    `α` of the caller join (`tctx_oplace_sum_sumany`); `type_case_oplace_sumany`, the reads of
    `Left.1` / `Right.0`, and a second join before returning `(x, y)` and the owned place.
  - Manifest: `type_case_vplace_sumany_deep` (case-analysis section), a sentence in the
    "Below unique borrows" paragraph, `!assumptions` lines for both examples.

## 6. Closing state (2026-12-08)

- Full `make clean && make -j16`: clean, no `Admitted`. `make interface`: no warning.
  `make interface-axioms`: 212 checked theorems, accepted axioms only
  (`functional_extensionality_dep`, `Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`).
  `tools/unused_items.py`: only `pctx_wty_moved_strong` (kept).
- Statement-level diff of design_docs/interface.md vs memory-model decac5e6 (header, counts and
  line numbers of the place_sum_any_deep.v entries aside):
  - New entry `type_case_vplace_sumany_deep` (case-analysis section; statement as in §2).
  - Prose: one sentence added to the "Below unique borrows" paragraph pointing to it.
  - New `!assumptions` entries `sum_any_uniq.get_other_type`, `sum_any_uniq.own_other_type`.
  - No existing statement changed.
- Not merged into memory-model (branch `sumany-case`, pushed to `share`).

## 7. Open decision

- A case on an enum inside a resolved referent (`PResUniq`, §1): no rule exists for any enum
  there (`OfTy` included); a new rule family if wanted.
