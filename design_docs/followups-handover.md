# Follow-ups of exact bytes: handover (branch `exact-followups`)

Worktree: `~/verus-belt-followups`, branch `exact-followups`, from
`memory-model` at `18e0d7b0` (the merge of exact bytes). Coordinator: the agent that created
this file; it delegates one phase at a time and keeps this file current.

## Rules (all phases)

- Read `verus-belt-tools/AGENT-WORKFLOW.md` (in the main checkout,
  `~/verus-belt/verus-belt-tools/AGENT-WORKFLOW.md`) and follow it: `eval
  $(opam env --switch=verusbelt --set-switch)`; `coq-goals` (§1) and `.vos` builds while
  iterating; §10 never edit `.v` files while `make` runs; §11 comments describe the code as it
  is (no "stage/gap/plan/was … now" references in `.v` files); §12 the interface manifest lists
  typing rules, types, semantics and user-facing laws only.
- Work only in this worktree. One `make` target at a time. Never kill make/coqc/coqtop you did
  not start; no `pkill -f` with a pattern contained in your own command line.
- Accepted axioms only: `eq_rect_eq`, `funext`, `Classical_Prop.classic`. No `Admitted`/`admit`.
- Existing statements may only get weaker premises or more precise posts. Any other change of
  a public statement (a manifest item of `tools/interface/manifest.txt`): stop on that point
  and report options with a recommendation. If a statement turns out unprovable: stop and
  report; do not weaken silently. Delete superseded code eagerly.
- Examples use `tyapply`/`tyexact`. Number of Skip steps never matters. Slices need Sized
  elements.
- Commits: never `git add -A`/`git add .`; never commit build artefacts; do not touch the
  untracked user files (`prophecy_plan.md`, `verus-belt-improvements.md`,
  `proposed-abstraction-guarded-mutable-borrows.md`, `gmb_model_proposal.md`,
  `20??-??-??-*.txt`, swap files). After a phase: clean full `make -j8` (exit 0, no admits),
  commit, `git push share exact-followups` (never `origin`).
- Implementation notes and deviations go to `design_docs/exact-bytes.md` §9 (new section
  "Follow-ups", one subsection per phase); this file gets a short UPDATE per phase.

## Phases (user-approved items; 4a is moved forward and split, see below)

Dependency: `lty_shrinb false` (the exact shares, through `lty_rfn_sval_exact`) can admit boxes
and unions only once `prfn_sval` is an equation there; items 2 and 3 need that. For a box this
is cheap: neither the sharing predicate of `own_ty` nor `bytes_frz` of a box depends on the box
bytes `x.1.2`, so the box case of `shrin_share` can take the shared value `((l', bs0), y')`
(the bytes of the refinement) instead of `((l', fb), y')` with `fb` extracted from the guard of
the pointee. For a union the chunks are in the frozen bytes of the shared view, so the field's
guard must be exact (the bytes of its tree): exact guards in the compound share.

- **P1 = 4a-box**: `prfn_sval` box case `y.1 = (l', bs) ∧ prfn_sval r' y.2` (exact-bytes.md
  §5.1, approved); `prfn_nu` true at boxes (`prfn_nu r'`); `lty_shrinb false` admits
  `OwnPtrLty` with a sized pointee; `lty_rfn_sval_exact`, `lty_rfn_nu`, `lty_rfn_shrin_rsv`
  extended; examples adapted (spec changes recorded old/new).
- **P2 = item 1**: boxes with unsized pointees inside shared places (shrblocked-lty.md §9.10,
  §10).
- **P3 = 4a-union**: exact guards in the compound share; `prfn_sval` union case
  `y = (rc, ponly i (Some z)) ∧ prfn_sval r' z`; `prfn_sden` deleted; `lty_shrinb false` admits
  `UnionFieldLty`. Budget: if much larger than ~2 days, stop and report the estimate.
- **P4 = item 2**: boxes and unions inside a live `&uniq`'s compound referent (`lty_ucpd`,
  shrblocked-lty.md §9.8, exact-bytes.md §5.2).
- **P5 = item 3**: views through boxes and unions; wider resolved `&uniq` referents
  (`lty_vcleaf`, `lty_vcl`, shrblocked-lty.md §9.6/§9.9, exact-bytes.md §5.2).
- **P6 = 4b**: exact corollaries of `type_share_place_ucomp_instr`,
  `type_read_proj_ushrblk_instr`, `type_share_proj_ushrblk_instr` for `prfn_nu` places.
- **P7 = item 5** (partial S7): drop the box kids from `prfn_den_bt`/`prfn_bexact` if a clear
  simplification without public statement change; if cheap, `unblock_tctx_oplace_res` writes
  the final bytes so that `res_upers` drops `prfn_bfree`.

## Status

(UPDATEs below, newest last.)

## UPDATE 0 (coordinator)
- Worktree created; initial clean build started.

## UPDATE 1 (P1)
- Done: `prfn_sval` at a box is `y.1 = (l', bs) ∧ prfn_sval r' y.2`; `prfn_nu` is `prfn_nu r'` at
  a box; `lty_shrinb false` admits `OwnPtrLty` with a sized pointee; `lty_rfn_wit`,
  `lty_rfn_nu`, `lty_rfn_shrin_rsv` extended; the box case of `shrin_share` takes the bytes of
  the refinement (no guard extraction); `prfn_nu_bfree` deleted (`lty_vcl_rfn` gives
  `prfn_bfree`). No rule statement changes; `lty_scnt` unchanged. Details: exact-bytes.md §9.1.
- Example spec change: `share_whole_box` (exact post). New example
  `share_whole_box_field_exact` (exact rule through an unfolded box).
- For P3: `grd_extract_frz` and `node_zgrd` are still used by the union case of `shrin_share`;
  `prfn_sden` only restores union chunks now.
- Build: full `make -j8` exit 0 (incremental after the targeted builds: 616 s), no admits;
  `make interface` clean (interface-axioms not run).

## UPDATE 1b (coordinator)
- P1 (e41d61be) builds (incremental make no-op, exit 0) and is pushed to `share`.
- P2 agent was lost to a credential error before committing anything; P2 relaunched from e41d61be.

## UPDATE 2 (coordinator, P2 in progress)
- The second P2 agent ended without a report. Its uncommitted work is committed as WIP: `lty_shrinb`
  `OwnPtrLty` case `(syn_sized 𝔅 ∨ lty_sshape lt' ∧ lty_enozcell lt') ∧ lty_shrinb u lt'`
  (lty_wf.v builds: `lty_box_shrin_enozcell`, `lty_box_shrin_ssized`, `lty_bok_sshape_uroot`,
  `lty_shrin_bok`, `lty_rfn_sval_exact` box case), manifest description of `lty_shrinb`, and a
  partial box case of `shrin_share` for slice pointees in place_share_comp.v, which does NOT build
  yet ("No applicable tactic", see `make src/lambda_verus/typing/place_share_comp.vo`).
- Decisions (coordinator): phase order P1–P7 accepted; `share_whole_box` spec change accepted
  (record in exact-bytes.md §9.1); examples should use `tyapply`/`tyexact` where feasible
  (rewrite `share_whole_box_field_exact`), else say why.

## UPDATE 2 (P2)
- Done: `lty_shrinb (OwnPtrLty n lt')` is `(syn_sized 𝔅 ∨ lty_sshape lt' ∧ lty_enozcell lt') ∧
  lty_shrinb u lt'` (weaker; both `lty_shrin` and `lty_ushrin`); `lty_rfn_wit`, `lty_shrin_bok`
  extended; the box case of `shrin_share` is generic in the pointee (`node_view_box_pointee`:
  the shared view of a slice pointee from its node view, aligned by `oroot_ok` of the box). No
  rule statement changes; no new guards. Details: exact-bytes.md §9.2.
- New examples `share_whole_box_field_slice` (exact rule) / `unblock_whole_box_field_slice`
  (examples/compound_fat.v), by `tyexact`; `share_whole_box_field_exact` rewritten with
  `tyexact` (the other single-rule examples of compound_box_union.v keep `apply`). No example
  spec change; the `share_whole_box` spec change of P1 is recorded old/new in exact-bytes.md §9.1.
- Not done: structs with an unsized tail as box pointee (`tstruct_shrin_share` is proven from
  `shrin_share`; would need a joint induction); `lty_cunblk` box case for slice pointees.
- Build: full `make -j8` exit 0, no admits; `make interface` clean (interface-axioms not run).

## UPDATE 3 (P3)
- Skipped at the budget gate (no code changes). Estimate: about 3.5–4.5 days, with several
  near-full rebuilds from ltype.v. The exact union value needs the field's guard at the bytes of
  its tree (then `ufield_ok` + `prfn_sval_bmask` give `y.1 = rc`), so every case of
  `shrin_share` must return an exact guard, including the stored guards of shared-blocked
  leaves (`shr_blocked_owned_b`/`rshr_blocked_owned_b`: `bytes_grd`, an existential) and
  compounds (`shrblk_bown`/`shr_zsview`), i.e. a change of the ShrBlocked interpretation in
  ltype.v with consumers in ~10 files. `share_whole_union` (a shared-blocked field) needs exactly
  that case. Plan in 4 steps, files, risks: exact-bytes.md §9.3.
- Decision needed: approve P3 at the larger budget (plan of §9.3), or drop it (then
  `prfn_sden`, `grd_extract_frz` stay, and unions stay out of `lty_shrinb false`, P4's union
  part and P5's union views).

## UPDATE 4 (P4)
- Done (box part): boxes inside a live `&uniq`'s shared-blocked compound referent were already
  covered by P1/P2 (`lty_ucpd`: `lty_shrinb false`, `lty_uok UIn`, `lty_is_cpd` all admit
  `OwnPtrLty`; `lty_rfn_shrin_rsv` has the box case; `uniq_cpd_share` does not look inside the
  referent). No code, statement or definition change. Details: exact-bytes.md §9.4.
- New example `share_whole_uniq_cpd_box_field` (examples/compound_share.v, by `tyexact`;
  `!assumptions` line; `Print Assumptions`: funext only). No example spec change. Manifest
  description of `lty_shrinb` completed (compound referents of `&uniq`/resolved `&uniq`).
- Unions inside the referent: out of scope (need P3).
- For P5: `lty_vcl` has no box; widening it needs a box case of `lty_vcleaf`/`vcleaf_view_gen`
  and the resolution observation without `prfn_bfree` (`res_upers`, cf. P7). exact-bytes.md §9.4.
- Build: full `make -j8` exit 0 (incremental, only compound_share.v: 7 s), no admits;
  `make interface` clean (interface-axioms not run).

## UPDATE 5 (P5)
- Partial (box part, views): `view_own` (ltype.v) keeps `oroot_ok` of the pointee;
  `lty_vcleaf` gets `vcleaf_box` (unfolded boxes with sized pointees; `vcleaf_view_gen` box
  case, generalized over `m`); `lty_rlft` goes through boxes. So compound places with unfolded
  boxes are shared as a whole in a view (`pctx_vcsleaf`). Manifest definitions changed:
  `lty_vcleaf` (weaker), `lty_rlft` (box case; no change for the places admitted before). No
  rule statement change. Details: exact-bytes.md §9.5.
- New example `share_view_whole_box` (examples/compound_view.v, `tyexact`; `!assumptions` line;
  funext only). No example spec change.
- Not done: `lty_vcl` with boxes and `res_upers` without `prfn_bfree` (P7's second half): needs
  `unblock_tctx_oplace_res` to write the final bytes (approved shape #3), with a denotation
  lemma through `prfn_bmask_plug`/`pctx_hfits`, facts from the view, and the view invariance
  under `pctx_bset`; estimate ~2–2.5 days, plan in exact-bytes.md §9.5. Slice pointees in views:
  need `view_own`'s pointer guard at `prfn_pmeta` (~0.5 day). Unions: need P3.
- Decision needed (optional): do the `res_upers` part (as planned for P7, ~2–2.5 days), or the
  cheaper restriction of `unblock_tctx_oplace_res` to contexts without box/union in the hole's
  region (stronger premise of an existing rule, ~0.5 day), or leave it.
- Build: full `make -j8` exit 0 (incremental after the targeted builds from ltype.v: 9:09), no
  admits; `make interface` clean (interface-axioms not run).

## UPDATE 6 (P6)
- The planned `prfn_nu` corollaries are redundant: `prfn_nu` fails at every unique borrow and
  owned union node, so `lty_ushrin` + `prfn_nu` is `lty_shrin`, for which the exact rules exist
  (`type_share_place_instr`/`lty_sleaf_comp`; `type_read_proj_instr`/`type_share_proj_instr`
  with `lty_sleaf_shrblk`). No corollary of `type_share_place_ucomp_instr` is added.
- Done instead (non-redundant): exactness along the projection. New `pctx_agree`, `lty_sagree lt
  K'` (every shared value agrees with the value along `K'`), `lty_sagree_shrin`, and the rules
  `type_read_proj_ushrblk_exact_instr`, `type_share_proj_ushrblk_exact_instr` (place_proj_rules.v,
  thin, from the relational rules): reads/shares beside or through an unfolded `&uniq` get the
  exact value/reference. Manifest updated. No existing statement changes. Details:
  exact-bytes.md §9.6.
- Example spec change: `share_shared_box_field` (the location of the reference is exact; old/new
  in §9.6). New examples `share_shared_uniq_field`, `read_shared_uniq_deref`
  (shrblk_relational.v; funext + eq_rect_eq). `eapply` + `typed_instr_tr_eq`, not `tyexact`
  (transformer not convertible to the `'-[x]` spec).
- Build: full `make -j8` exit 0 (incremental, place_proj_rules.v and 7 examples: 84 s), no
  admits; `make interface` clean (interface-axioms not run).

## UPDATE 7 (P7, first half)
- Skipped (no code change): dropping the box kids from `prfn_den_bt`/`prfn_bexact` is not a
  simplification. Those definitions are not manifest items, so there is no public change. But
  the box conjunct of `prfn_bexact` carries the exactness of a region's tree to the pointees of
  its boxes, and the box case of the owned unblock in ltype.v (`prfn_beqz` from the pointee's
  `fat_bytes_unblock_fold_m`) needs it. Without the kids, `own_bnode` would need an exactness
  conjunct, as `uniq_node` has, proved at about ten producers (pctx_acc.v, pctx_tree.v, …, with
  `ltype_bown_exact`, which is downstream of ltype.v). Estimate about 1–1.5 days. It does not
  help the `res_upers` half. Details: exact-bytes.md §9.7.
- Second half (`res_upers` without `prfn_bfree`) not in scope; plan in exact-bytes.md §9.5.
- Build: full `make -j8` exit 0 (no-op, 1 s; no `.v` change), no admits; `make interface`
  clean (only the HEAD line of the report changes).

## UPDATE 8 (coordinator, final steps)
- memory-model has not moved since `18e0d7b0`: no merge-in needed.
- `tools/unused_items.py`: 0 orphans.
- No `Admitted`/`admit` in src.
- `make clean && make -j8` from scratch: exit 0, 2805 s (46:45).
- `make interface-axioms`: exit 0, 146 `Print Assumptions` checks (3878 s), only the accepted
  axioms; the report is regenerated with the axiom status.
- Open decisions (not implemented): P3 at the larger budget (exact-bytes.md §9.3, about
  3.5–4.5 days), which unions in P4/P5 depend on; the `res_upers` half of P7 (§9.5, about
  2–2.5 days, option (a) recommended), which the `lty_vcl` box case depends on; a syntactic
  sufficient condition for `lty_sagree` (§9.6, about 0.5–1 day).
- Merged into memory-model with `--no-ff`.
