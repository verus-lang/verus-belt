# `SumAnyLty` below `&mut` (gap G3, stage S4 of multi-variant-sum.md): plan and handover

Branch `sumany-uniq` (worktree `~/verus-belt-union3`), from `memory-model`
0da96e86. Background: `design_docs/multi-variant-sum.md` (§2.3, §5 S4, §8 F4), its handover,
gaps-evaluation.md (branch `gaps-evaluation`) item M-a/G3, and union-counting-handover.md
(backends, `pctx_xseen`, `PctxNoExcl` on the SumAny rules, decisions 59/64). Paths are relative
to `src/lambda_verus/typing/`.

## 1. What prevents `SumAnyLty` below a unique borrow today

- **Well-formedness.** `lty_uknode k (SumAnyLty _ _)` is `False` for every `k ≠ UNone`
  (ltype.v, the `_ => False` cases). `lty_wfg` calls `lty_wknode` (= `lty_uknode (wp_uk s)`) at
  every node, so no `SumAnyLty` is well-formed below a `&uniq` (`wpos_uniq`, `URoot`), inside its
  referent (`UIn`) or in a resolved referent (`wpos_res`, also `URoot`). `lty_uok`/`lty_uniq_bor_ok`
  already recurse into the components (`uk_in k`).
- **`Uniq`-mode interpretation.** `ltype_own_ogcp … (SumAnyLty …) (Uniq κ ξi)` is `False`
  (ltype.v). This mode is the interpretation of the *whole referent* of a unique borrow
  (`UniqLty lt κ` with `lt` a compound place: `cpd_own` over the node of `lt`). A `SumAnyLty`
  strictly inside a referent (e.g. a field of a struct referent) is in the body, at
  `ltype_obownb`, which already has a `SumAnyLty` case for every mode (`sum_any_bnodeb`), so that
  case needs no new interpretation.
- **View.** `lty_view (SumAnyLty _ _)` is `False`. A view is needed by the give-up of a unique
  borrow with a compound referent (`uniq_res_cpd`, place_res_rslv.v, shares the referent into its
  view) and by resolved referents (`ResUniqLty lt κ`, `res_node` over `lty_view`).
- **Lender fold.** `ltype_owned_bytes_unblock_gen` (ltype.v) closes the `SumAnyLty` case as
  vacuous ("not below a unique borrow", from `lty_uknode`). It folds the byte tree of a body back
  to the bytes of the folded type when the borrow ends; for `SumAnyLty` it must case on the
  variant of the refinement and reuse the `SumLty` case.
- **Other inductions.** Every proof by `lty_ind'` whose `SumAnyLty` case is closed by
  `lty_uknode`/`lty_uok` at a kind other than `UNone` (flag F7 of multi-variant-sum.md §8; e.g.
  ltype.v:7774, the `Uniq` cases of the core/pattern lemmas, the give-up/unblock/view lemmas in
  place_res_view.v, place_res_ops.v, place_res_rslv.v, bown_obs.v) becomes a real case.
- **Rules.** All `SumAnyLty` rules (place_sum_any.v) are for owned paths (`PctxOwnedPath K`,
  `p ◁ₗown{n} …`). There is no deep join, case/elimination, fold or unblock below a `&uniq`.
  The generic deep conversion `type_change_vplace_instr` (place_puniq.v) needs
  `pat_blk_lfts (lty_pat lt') = []`, which fails for the join of example 2 (blocked leaves
  inside), but `vplace_ghost_change_pre` already admits `pat_blk_lfts lt' ⊆ pat_blk_lfts lt`.

## 2. Planned changes

### 2.1 Definitions (ltype.v)

- `lty_uknode`: `SumAnyLty _ _` is `True` at `UIn` and at `URoot` (as `SumLty`); still `False`
  at `UTail`/`UESl` (an enum is sized, never a tail or a slice part). **Printed definition;
  pure weakening** (`lty_uknode` is used only positively, in `lty_uok`, `lty_bknode`,
  `lty_wknode`, hence `lty_wfg`/`lty_wf`).
- `lty_wfg (SumAnyLty _ lts)` unchanged: `wp_view s = false` stays (no `SumAnyLty` below a
  shared reference; shared joins fold back, multi-variant-sum.md §3.9). The components stay at
  `wpos_child s (uk_in (wp_uk s))` with `lty_no_open`.
- `Uniq` mode (internal): as the `SumLty` case with the n-ary node,
  `cpd_own κ ξi (enum_ty EL (hmap lty_fold lts)) p (λ p', sum_any_bnode EL (hmap (λ _ lt q r tπ d g tid l, ⌜lty_otoks lt q = []⌝ ∗ ltype_obownb [] true false false true lt 0 q r tπ d g tid l) lts) (pat_sum p')) r d g tid l ∗ utok o (SumAnyLty EL lts) p`.
- View (internal): `view_sum_any κ EL cs p r d g tid l` (as `view_sum` at the variant `j` of `r`,
  with `enum_rest_grd`, child `cs +!! j` at `pat_nth p j`), and
  `lty_view (SumAnyLty EL lts) κ m p := view_sum_any κ EL (hmap (λ _ lt, lty_view lt κ m) lts) (pat_sum p)`.
- M1 in `Uniq` mode (internal): not an equivalence (the stored node of `cpd_own` differs). A
  body switch by `cpd_rebody` (κ alive, no step) between the `SumLty EL tyl j (lts +!! j)` node
  at pattern `PatSum p_j` and the `SumAnyLty EL lts` node at pattern `PatSum (PatStruct ps)` with
  `ps !! j = p_j`; the new `cpd_contents` from the lender fold of the components.
- `lty_view` is not printed; `ltype_own_ogcp`/`ltype_obownb` are not printed.

### 2.2 Proofs to extend (no statement change)

`ltype_owned_bytes_unblock_gen` (case on the variant, `sumany_sum_obown`, the `SumLty` case at
`tyl := F lts`, `hlist_set_hlookup`); the `lty_ind'` lemmas of ltype.v, bown_obs.v, pctx_acc.v,
pctx_xacc.v, place_res_view.v, place_res_ops.v, place_res_rslv.v (`uniq_res_cpd`: the share into
the view), place_resolve.v, and whatever else the build finds. In each, the `SumAnyLty` case is
`sumany_case` then the `SumLty` case (as in S1).

### 2.3 New rules (new file place_sum_any_deep.v, after place_sum_any.v and place_deep.v)

`F lts := hmap (λ _ lt, lty_fold lt) lts`. All at `p ◁ₗ pctx_plug K _` with
`` `{!PctxNoShr K} `{!PctxVRoot K} `` (as `type_fold_vplace_sum_deep_instr`), program `Seq Skip Skip`
(the deep conversions open the borrows on the path: two steps), and, as decision 59 (S1),
`` `{!PctxNoExcl K (hcmap (λ _ lt, lty_excl lt) lts)} `` (the frame below an unfolded union sees
the hole).

1. Join: `vplace_conv_sum_sumany` and `type_sum_sumany_vplace_instr`:
   `SumLty EL tyl i (lts +!! i)` ⇒ `SumAnyLty EL lts`, premises `F lts = hlist_set tyl i (lty_fold (lts +!! i))`,
   `lty_wf_to (pctx_pos K) …`, `lty_num_receipts (SumAnyLty EL lts) = lty_num_receipts (lts +!! i)`,
   `pat_blk_lfts (lty_pat (SumAnyLty EL lts)) ⊆ pat_blk_lfts (lty_pat (lts +!! i))` (flag F4:
   the other variants block only lifetimes that variant `i` blocks; true at a join, by
   computation), the alive premise of `type_change_vplace_instr`. Proof: `vplace_ghost_change_pre`;
   `Uniq` mode by the body switch; `Owned` mode by `sumany_sum_obown` at the backend `bkh`.
2. Fold: `type_fold_vplace_sumany_instr`: `SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)` ⇒
   `OfTy (enum_ty EL tyl)` (`Uniq`: `cpd_fold_uniq` with the node cased on the variant; `Owned`:
   `sumany_sum_obown` then the `SumLty` fold).
3. Elimination (ghost case in a step): `type_sumany_vplace_elim`:
   `(∀ j, typed_body E L I C (p ◁ₗ pctx_plug K (SumLty EL (F lts) j (lts +!! j)) +:: T) e (tr j)) -∗ typed_body E L I C (p ◁ₗ pctx_plug K (SumAnyLty EL lts) +:: T) (Seq Skip Skip;; e) (λ post '(x -:: xl), let 'xinj j _ := to_xsum (pctx_get K x.1) in tr j post (x -:: xl))`
   (the variant is that of the current value; no discriminant read, so no `sumany_discr`).
4. Unblock meta-rule below unique borrows: `unblock_tctx_vplace_sumany` (as
   `unblock_tctx_oplace_sumany`, with the per-variant deep unblocks, e.g.
   `unblock_tctx_vplace_deep` at `pctx_app K (PSum …)`), the conversions inside the steps of
   `unblock_tctx`.

A runtime case on the discriminant of a deep `SumAnyLty` (`type_case_vplace_sumany_deep`) is not
planned: the drop elaboration of a `&mut` referent does not run, and (3) covers the uses.

### 2.4 Printed statements that change

- `lty_uknode` (printed): two cases weaker (`SumAnyLty` at `UIn`, `URoot`). Pure weakening of
  `lty_uok`, `lty_wfg`, `lty_wf` (and so of every `lty_wf_to` premise whose source is
  well-formed today; `lty_wf_to` premises with a `SumAnyLty` source below a `&uniq` were vacuous
  before, as for every earlier weakening of `lty_wfg`).
- Manifest prose of `lty` ("owned positions only") and the description of `lty_uknode`.
- No rule statement changes. New entries: the rules of §2.3, the examples.

No public change that is not a pure weakening is needed, so the implementation proceeds.

## 3. Stages and estimate

| stage | content | estimate |
|---|---|---|
| U1 | ltype.v: `lty_uknode`, `Uniq` interpretation, `view_sum_any`/`lty_view`, lender fold, the ltype.v inductions, `Uniq` body-switch lemma | 1.5–2 d |
| U2 | downstream inductions (bown_obs.v, pctx_*.v, place_res_*.v, …) until `make vos && make vok` is clean | 1.5–2 d |
| U3 | place_sum_any_deep.v: rules 1–4 | 1–1.5 d |
| U4 | examples (§4), manifest, interface, axioms, unused items, interface diff | 0.5–1 d |

## 4. Examples (examples/sum_any_uniq.v)

`Either<(i32, i32), (i32, i32)>` at a tagged layout (as examples/sum_any.v, with explicit
types; `remember (syn_mty (enumₛ EL El))`).

1. `get`, MIR form: `match *r { Left((ref mut x, _)) => x, Right((_, ref mut x)) => x }` with
   `r: &mut Either<…>`: deep case (`type_case_vplace_deep`), deep struct unfold, reborrow of the
   field, join (rule 1) at `UniqLty (SumAnyLty lts) κ` with `lts := +[StructLty L0 +[UniqBlocked i32 α; OfTy i32]; StructLty L1 +[OfTy i32; UniqBlocked i32 α]]`,
   then the give-up of `r` (`type_giveup_vplace_uniq_instr`, `lty_no_opened`): the referent is
   shared into its view (`uniq_res_cpd`), and `x` is returned.
2. Example 2 below `&mut`: the same arms, join, `*x := 5`, `endlft α`, unblock (rule 4), fold
   (rule 2), give-up of `r`: `r` resolves to the variant with the payload part set to 5.
3. Payload parts below `&mut` after a join: elimination (rule 3) then a move-free use (a read of
   `Left.1`/`Right.0` in each branch).

`!assumptions` lines for each.

## 5. Log

- **U1 done** (commit 58074677): ltype.v — `lty_uknode` (`SumAnyLty` `True` at `UIn`/`URoot`),
  `lty_cpdb`/`lty_is_cpd` (`SumAnyLty` is a compound place: its whole referent is a `cpd_own`
  body), the `Uniq`-mode node (§2.1), `view_sum_any` and the `lty_view` case; the lender fold
  (`sum_owned_bytes_unblock`, factored out of the `SumLty` case of
  `ltype_owned_bytes_unblock_gen`, and the `SumAnyLty` case through `sumany_sum_obown`);
  `ltype_uniq_unblock_fold` (case list). lpath.v: `lty_uniq_bor_ok_unone`, `lty_uok_unone`.
  bown_obs.v: the `SumAnyLty` cases of `ltype_bown_obs_gen`, `ltype_bown_pin_gen`.
- **U2 done** (commit 20dba436; gate `make -k -j16 vos && make -k -j16 vok` clean, no
  `Admitted`): place_res_view.v — `lty_view_depth_mono`, `lty_view_guard_proph`,
  `share_view_sumany` and the case of `lty_share_view_gen` (so `uniq_res_cpd` and the give-up
  `type_giveup_vplace_uniq_instr` cover `SumAnyLty` referents unchanged), `lty_sbl_sumany`;
  place_sum_any.v — `lty_wfg_sumany_inv` gives `wp_uk s ∈ {UNone, UIn, URoot}` (internal).
  Everything else built unchanged.

### Statement changes so far (vs memory-model 0da96e86)

- `lty_uknode` (printed): `| SumAnyLty _ _ => True` added at `UIn` and at `URoot`. Pure weakening.
- `lty_sbl` (printed, place_res_view.v): `SumAnyLty _ lts` joins the `GStructLty` case
  (`lft_intersect_list (hcmap (λ _ lt, lty_sbl lt) lts)`; before: `static` by the `_` case).
  `lty_sbl` is only used at referents of unique borrows (`lctx_lft_alive E L (lty_sbl lt)` in the
  give-ups `type_giveup_vplace_uniq_instr`, `giveup_vplace_uniq_ctask`, `ghost_giveup_*`,
  `borrow_proj_root_*` (place_proj_rules.v)). Every position that `lty_sbl` recurses into from
  such a referent is below the `&uniq` (`wp_uk ≠ UNone`), where a `SumAnyLty` was not
  well-formed before, so the premise changes only for elements that could not exist before. It
  is needed: a `ShrBlocked` leaf in a component must be alive for the view guard
  (`lty_view_guard_proph`). **Flag for the coordinator** (same kind as `lty_wf_to` premises with a
  `SumAnyLty` source, §2.4): not monotone on its own, vacuous on every previously typable element.
- Manifest prose of `lty`: "owned positions only" → "not below shared references".
- Internal: `lty_cpdb`, `lty_is_cpd`, `ltype_own_ogcp` (`Uniq`), `lty_view`, `view_sum_any`,
  `lty_wfg_sumany_inv`, `sum_owned_bytes_unblock` (new), `share_view_sumany` (new),
  `lty_sbl_sumany` (new).

- **User decision (2026-12-08):** the `lty_sbl` `SumAnyLty` case (the intersection of the
  components' `lty_sbl`, commit 20dba436) is accepted.
- **U3 done** (commits 3211cef5, d51332e0):
  - place_fat.v: `fhole_vconv al P lt lt'` (a fat-hole conversion at the values satisfying `P`,
    the reservation implication obtained from the old node), `fhole_conv_vconv`,
    `vplace_uconv_of_conv` (converse of `vplace_conv_of_uniq`), `vplace_conv_uniq_fhole_pre`
    (the whole-referent body switch, now with `pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts
    (lty_pat lt)` and a precondition, giving `vplace_conv_pre`); `vplace_conv_uniq_fhole`
    (statement unchanged) is its corollary.
  - place_puniq.v: `vplace_ghost_change_pre_gen` (receipts `∀ e mm, lty_num_receipts lt' e mm ≤
    lty_num_receipts lt e mm`; the conversion may assume `lty_wf_at (pctx_pos K) lt'`);
    `vplace_ghost_change_pre` (statement unchanged) is its corollary.
  - place_sum_any.v: `lty_wf_to_sum_sumany_uk` (`wp_uk s ∈ {UNone, UIn, URoot}`);
    `lty_wf_to_sum_sumany` (statement unchanged) is its corollary.
  - place_sum_any_deep.v (new, after place_fat.v): `vplace_conv_node_same` (a sized compound
    hole converted at the same tree and refinement, both modes), `sumany_sum_pat_sub`,
    `vplace_conv_sum_sumany`, `vplace_conv_sumany_sum` (precondition `∃ a, y = pinj j a`),
    `vplace_conv_sumany_fold`, and the rules `type_sum_sumany_vplace_instr`,
    `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`, `type_fold_vplace_sumany_instr`.
  - Deviations from §2.3: the join needs only `PctxNoExcl K [lty_excl (lts +!! i)]` (as the
    owned join of S1), and has the extra premise `pat_okeys (lty_pat (SumAnyLty EL lts)) ⊆
    pat_okeys (lty_pat (lts +!! i))` (asked by `vplace_ghost_change_pre`; `[] ⊆ []` on
    components without opened nodes, by computation). The elimination is a typed_body rule
    over the new `type_sumany_sum_vplace_instr` (`type_let'`).
  - **Not done: `unblock_tctx_vplace_sumany` (§2.3 (4)).** A conversion SumAny → SumLty j
    below a unique borrow opens the borrows on the path, which needs later credits
    (`pctx_vacc_cred K D`); `unblock_tctx` gives none (the deep unblocks pay theirs with a
    receipt of the unblocked leaf), and the conversion there and back would need two more
    receipts. The uses are covered by `type_sumany_vplace_elim` before `Endlft`, then
    `unblock_tctx_vplace_deep` at the payload (example below). **Decision needed** if the
    meta-rule is still wanted (e.g. extra receipts in `lty_num_receipts (SumAnyLty _ _)` below
    unique borrows).
- **U4 (partly)** (commit f9febf14): examples/sum_any_uniq.v, `join_uniq_type` (example 2 of
  §4 at `b: &mut Either<(i32, i32), (i32, i32)>`: deep case, struct unfold, reborrow of `Left.0`
  / `Right.1` at a local `κ`, join at `UniqLty (SumAnyLty (ltsb κ)) α` (`Uniq` mode), the
  continuation: resolve `x`, `type_sumany_vplace_elim`, per variant `Endlft` with
  `unblock_tctx_vplace_deep`, struct and sum folds, `b` returned). Examples 1 (give-up of a
  joined referent) and 3 of §4 are not written. Manifest entries added (places section,
  `!assumptions`, `!require-only`).
- **Orchestrator decision (2026-12-08):** the unblock meta-rule `unblock_tctx_vplace_sumany`
  (§2.3 (4)) is not added: the elimination `type_sumany_vplace_elim` before `Endlft` suffices,
  and the meta-rule would need a public change of the receipts of `SumAnyLty`.
- **U4 done** (examples 1 and 3 of §4, examples/sum_any_uniq.v):
  - `get_type` (example 1): `get`, the MIR form of `match *r { Left((ref mut x, _)) |
    Right((_, ref mut x)) => x }`: deep case, struct unfold, reborrow of `Left.0` / `Right.1` at
    the lifetime `α` of `r`, join at `UniqLty (SumAnyLty EL (ltsb α)) α`, then
    `type_giveup_vplace_uniq_instr` at the joined referent (`lty_no_opened`, `lty_sbl`; the
    referent is shared into its view, `view_sum_any`), `x` returned.
  - `get_snd_type` (example 3): reborrows of `Left.0` / `Right.0` (`ltsc α`), join, then in the
    continuation `type_sumany_vplace_elim` and, at each variant, a read of the second payload
    field (`type_read_place_instr`), the give-up of `r` at the `SumLty` referent, and `(x, y)`
    returned. Deviation from §4 (3): the elimination is ghost, so the code after it is the same
    at both variants; the read is of a field at the same address in both (`Left.1`/`Right.1`,
    the payloads of the tagged layout are at the same offset, `enum_offset_eq`), not
    `Left.1`/`Right.0` (different addresses, which would need a runtime case on the deep
    `SumAnyLty`, not planned, §2.3).
  - Manifest: `!assumptions` lines for both. No rule changed.

### Statement changes (vs memory-model 0da96e86), cumulative

- `lty_uknode`, `lty_sbl`, manifest prose of `lty`: as above (U1, U2).
- No existing rule statement changed; new public entries: `lty_wf_to_sum_sumany_uk`,
  `type_sum_sumany_vplace_instr`, `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`,
  `type_fold_vplace_sumany_instr`, examples `join_uniq_type`, `get_type`, `get_snd_type`.

## 6. Next steps

1. Closing of the stage: full `make clean && make -j16`, `make interface`,
   `make interface-axioms`, `tools/unused_items.py`, interface diff (§7) — see §7 for the
   outcome.
2. Examples 1 and 3 of §4: done (§5, U4). The unblock meta-rule: not added (orchestrator
   decision, §5).
3. Before the merge into memory-model: full `make clean && make -j16` (the examples of U4 were
   checked with `make -j16 vos && make -j16 vok` and a `.vo` build of sum_any_uniq.v).

## 7. Closing state (2026-12-08)

- Full `make clean && make -j16`: clean (no `Admitted`). `make interface`: no warning.
  `make interface-axioms`: 208 checked theorems, accepted axioms only
  (`functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`).
  `tools/unused_items.py`: only `pctx_wty_moved_strong` (kept).
- Statement-level diff of design_docs/interface.md vs memory-model 0da96e86 (line numbers
  and the header aside):
  - `lty_uknode`: `| SumAnyLty _ _ => True` at `UIn` and at `URoot`; its comment
    "(Not below a unique borrow, [lty_uknode].)" (in the `SumAnyLty` case of `lty`) removed.
  - `lty_sbl`: `| GStructLty _ _ lts | SumAnyLty _ lts => lft_intersect_list (hcmap (λ _ lt,
    lty_sbl lt) lts)` (user-accepted, §5).
  - Prose: `lty` ("not below shared references"), the enums-at-any-variant paragraph (points
    to place_sum_any_deep.v).
  - New entries: `lty_wf_to_sum_sumany_uk`; the paragraph "Below unique borrows" with
    `type_sum_sumany_vplace_instr`, `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`,
    `type_fold_vplace_sumany_instr`; `!assumptions` of `sum_any_uniq.join_uniq_type`.
  - No other statement changed.
- After examples 1 and 3 (U4): `make -j16 vos && make -j16 vok` clean; `make interface`: no
  warning; `make interface-axioms`: 210 checked theorems, accepted axioms only;
  `tools/unused_items.py`: only `pctx_wty_moved_strong`. design_docs/interface.md vs c36fc50d:
  only the status header (HEAD, source counts, 210 checked theorems); the new `!assumptions`
  entries `sum_any_uniq.get_type` and `sum_any_uniq.get_snd_type` are counted in the axiom
  check. No printed statement changed.
