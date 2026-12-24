# Redundancy survey of the typing rules and their proofs

Survey only (2026-11-21, branch `redundancy-survey` from `memory-model` at `49f533b`). No `.v`
file was changed and nothing was built. All paths are relative to `src/lambda_verus/typing/`.

How the claims were checked:
- Statements and proofs were read.
- Proof bodies were compared with a line diff (whitespace stripped). "common a/b" means `a`
  identical lines out of `b`.
- Uses were counted with `grep -w` over `typing/*.v` and `typing/examples/*.v`. Mentions in
  comments are counted unless the item says "real".
- **(uncertain)** marks a claim that needs Coq to confirm: a generalization proof, or a premise
  believed derivable.

Already queued, so not repeated below except as context: `type_move_vplace_opened_instr`
(place_opened.v:457) generalizes `type_move_place_instr` (place_own.v:436), and the memcpy pair
is the same (common 47/58). Two notes on that queue item:
- `wp_vplace_macc` (place_own.v:375) is **not** a special case of `wp_vplace_macc_uniq`
  (place_opened.v:404). It needs no lifetime contexts and no guard of `pctx_ulft`, it takes `£D`
  rather than `£(3D+5)`, and its closer is pure.
- On an owned path, `pctx_alv K (OfTy ty)` is not `static` (`PConcatR`, `PAsSlice`, `POpened`
  add `ty_lft (lty_fold …)`; pctx_acc.v:81-91). So merging the move rules adds the premise
  `lctx_lft_alive E L (pctx_alv K (OfTy ty))` to the owned-path uses. On a sized-leaf owned
  path with no slice step that premise is trivial, but examples such as box_slice.v pass
  through `PConcatR`. The same obstacle recurs in B1, B3 and C11 below (one decision, D1).

Totals (rough):

| group | lines removable | proof work |
|---|---|---|
| A: safe mechanical | about 650, of which about 300 is dead code | none |
| B: needs a generalization proof | about 1100 | yes |
| C: needs a design decision | about 400 plus the unused public rules | decision first |

---

## A. Safe mechanical (no new statement to prove, low risk)

Ordered by payoff.

### A1. Unused internal code: about 3000 lines, about 440 items (whole list reproducible)

These items are not reachable from any public item (any identifier in interface.md), any
`Instance`, any example or `*_tests.v` file, or any `Hint`/`Ltac`/`Notation` line. The
closure is transitive. Excluding the generic library files (protocol, ra, gsp, atomic/local
inv, minirust_ops, uniq_cmra, fixpoint, type.v, ghost.v; see C6) leaves **443 items, about
2940 lines**. They are mostly small helper lemmas.

The largest in the place-typing files:

| item | file:line | lines |
|---|---|---|
| `pctx_rfn_rsv` | lpath.v:1833 | 37 |
| `uniq_body_transform_lazy` | uniq_util.v:2702 | 36 |
| `ltype_own_gcp_bown_core` (+ `_gcp_core`, `bown_core`, `cp_core`, `gcp_true_owned_pat`, `cp_true_owned_pat`, `core_idemp`, `uniq_core`) | ltype.v:2792-2900 | about 85 |
| `fslice_tstruct_fill` (a near-copy of the used `tslice_tstruct_fill`, common 22/24) | pbrel_nodes.v:738 | 34 |
| `lty_blk_all` + `lty_blk_all_dep` + `lty_blk_all_plain` (superseded by `lty_blk_plain`) | lpath.v:450, 469, 1674 | 41 |
| `uniq_body_acc_static_tid` | uniq_util.v:2301 | 26 |
| `uniq_body_mono_upd` | uniq_util.v:1886 | 25 |
| `pctx_rfn_den` | lpath.v:3302 | 25 |
| `pctx_own_set`, `pctx_thin_ptr_set`, `pctx_in_set`, `pctx_own_blk_cons(_below)` | lpath.v:2468-2538, 1579 | 90 |
| `frepr_seq_tuple(_cons)` | bytes_layout.v:612-660 | 39 |
| `uniq_body_acc_drop` | uniq_util.v:1819 | 21 |
| `resolve_tctx_cons_val` | value_ctx.v:595 | 20 |
| `pctx_hξi` + `pctx_hξi_set`, `pctx_kind_set`, `pctx_ulft_incl` | pctx_acc.v:209-340 | 64 |
| `wp_pctx_ptrs`, `wp_pctx_ptr` (callers use `pctx_ptrs_pe_wp`/`wp_pctx_vptrs`) | pctx_acc.v:597-622 | 26 |
| `fields_res_unfold`, `res_leaf_own_unfold1` | place_res.v:57, 104 | 33 |
| `unblock_blocked_owned`, `_uniq`, `_vown` | ltype.v:3081, 3110, 3417 | 42 |
| `lty_resolve_sum`, `lty_resolve_impl` | place_resolve.v:830, 731 | 30 |
| `leaf_owned_iff`, `leaf_contents_iff`, `blocked_owned_iff`, `rblocked_owned_iff` | uniq_util.v:2196-2250 | 56 |
| `pctx_core`, `lty_view_core` | lpath.v:1266, ltype.v:2773 | 34 |
| `llftl_bor_guarded_upd_step` | place_res_view.v:647 | 17 |
| `wp_load_ptr_guarded` | place_pshr.v:131 | 14 |
| `syn_esized` (same meaning as `lty_esized`) | lpath.v:767 | 1 |
| `lty_sleaf` of ltype.v (see A2) | ltype.v:5613 | 2 |

**Proposal:** delete them, in rounds. Deleting one item can leave its own helpers unused, so
rerun the reachability check after each round.

**Interface:** unchanged.

**Risk:** very low. Each round is a build-only check. The script took names as tokens, so a
name used only through a notation or as an `Ltac` string counts as used; that errs on the safe
side. The script (now `tools/unused_items.py`):
- index every `Lemma`/`Definition`/`Fixpoint`/… with its extent;
- take as roots every identifier in interface.md, the instances, the examples, `*_tests.v`, and
  the lines outside items;
- compute the transitive closure over the identifiers in the bodies.

### A2. The two `lty_sleaf`s

| | `ltype.v:5613` | `place_share.v:120` |
|---|---|---|
| definition | `lty_leafb lt = true ∧ lty_esized lt` | the share relation |
| uses | none (dead) | about 30 in examples, `pctx_sleaf`/`pctx_vsleaf`; place_fat.v:777,843 must write `place_share.lty_sleaf` because of the clash |
| interface.md | listed ("(a different relation)", interface.md about line 4921) | listed |

**Proposal:**
- delete the ltype.v definition;
- delete `print ltype.lty_sleaf` from `tools/interface/manifest.txt:752`;
- drop the `place_share.` qualifiers in place_fat.v.

**Interface:** one entry removed. Effort: 10 minutes.

### A3. `wp_vplace_wacc_moved` = `wp_vplace_wacc_res` (place_write.v:208 / 261)

- After replacing `Moved` by `OfRes`, the proofs differ in 2 lines (common 41/43). Each lemma
  has one use, in `wp_vplace_wacc`.
- Their helpers are duplicated too, with identical proofs:
  - `lty_wfg_moved_ofty` / `lty_wfg_res_ofty` (place_write.v:192/253);
  - `pctx_uend_moved` / `pctx_uend_res` (place_write.v:198 / vplace.v:353).
- Branches 3 and 5 of `wp_vplace_wacc` (about 25 lines each) are the same up to the
  constructor.

**Proposal:** one `wp_vplace_wacc_dead`, taking `lt` with `lt = Moved ty ∨ lt = OfRes ty` (or a
small predicate `lty_dead lt ty`). The one differing step becomes a two-case lemma.

**Payoff:** about 75 lines. Internal only. Risk: low.

### A4. Plain oplace drop/resolve vs `_deep`, where the `_deep` form is strictly more general

| plain (place_resolve.v) | `_deep` (place_puniq.v) | common |
|---|---|---|
| `type_drop_oplace_instr` (1514) | `type_drop_oplace_deep_instr` (2300) | 42/45 |
| `resolve_tctx_cons_oplace` (1488) | `resolve_tctx_cons_oplace_deep` (2280) | 15/19 |
| `oplace_resolve_steps` (1471) | `oplace_rslv_steps` (2265) | 11/14 |

- The only difference is `lty_resolve E L lt Φ` against `lty_rslv E L lt Φ` (and `Φ x.1.2 π`
  against `Φ x.1.2 x.2 [] π`).
- `lty_rslv_of` (place_puniq.v:1917) gives `lty_resolve Φ → lty_rslv (λ x _ _, Φ x)`, so the
  `_deep` rule implies the plain one.
- The obstacle is import order: place_puniq imports place_resolve.

**Proposal:**
- Move `lty_srslv`, `lty_frslv`, `lty_rslv`, `lty_rslv_of`, `lty_rslv_intro`,
  `oplace_rslv_steps`, `resolve_tctx_cons_oplace_deep` and `type_drop_oplace_deep_instr` into
  place_resolve.v. Their proofs use only place_resolve material (`wp_drop_boxes`,
  `lty_omem_*`).
- Delete `resolve_tctx_cons_oplace` (0 real uses) and `oplace_resolve_steps`.
- Keep `type_drop_oplace_instr` (public; about 45 example calls) as a 3-line corollary of the
  deep rule.

**Follow-up (B-grade):**
- Define `lty_resolve E L lt Φ := lty_rslv E L lt (λ x _ _, Φ x)`. Then `lty_resolve_intro`
  becomes an instance and `lty_resolve_impl` (dead) goes, about 40 lines.
- **(uncertain)** the proofs that `split` through `lty_resolve` should survive the β-unfolding.
- `type_uninit_oplace_instr` (49 lines; common 32 with drop) uses only `proj1` of its
  resolution premise. So it can take `lty_rslv` for free, and a shared "resolve, then forget
  the memory" prefix saves about 25 lines more.

**Payoff:** about 70 lines (+40, +25). **Interface:** unchanged (the public name keeps its
statement). Risk: low (moving code).

### A5. Rules that are instances of a more general rule but are re-proved in full

Each keeps its name, now as a corollary.

| rule | instance of | how | lines saved | uses |
|---|---|---|---|---|
| `type_borrow_vplace_uniq` (place_puniq.v:1163) | `type_borrow_vplace_uniq_fat` (1049) | already a 2-line corollary; delete it and call `_uniq_fat` in the dispatcher, as `type_two_phase_borrow_place_instr` does | 15 | 1 |
| `unblock_tctx_oplace_shr` (place_shr.v:181, 28 lines) | `unblock_tctx_oplace_comp` (place_share_comp.v:827) at `cunblk_shr α ty` | identical premises and post; corollary in place_share_comp.v | 26 | 12 (examples) |
| `tctx_own_to_oplace` (place_own.v:51) | `tctx_own_to_oplace_gen` (place_root.v:35), premise `syn_sized 𝔄 ∨ syn_kind 𝔄 = MKLen` | `left`; move `_gen` into place_own.v (its helpers are in ltype.v/bytes_layout.v, already imported) | 16 | 81 |
| `tctx_oplace_change_hole` (place_own.v:95) | `tctx_oplace_change_hole_rel` (127) at `f := (=)` | `pctx_set_get` | 22 | 12 |
| `type_change_vplace_shr_instr` (place_pshr.v:1148) | `type_change_vplace_shr_gen_instr` (slice_uniq_place.v:422) at `P := λ _, True` | `tr_impl` | 35 for the chain | 11 |
| `type_change_vplace_shr_gen_instr` | `type_change_vplace_shr_ctx_instr` (place_proj_cases.v:720) at `T = T' = +[]`, `Q = True`, `R = True` | same chain; `vplace_conv_gen_shr` (slice_uniq_place.v:409) becomes an instance of `vplace_conv_gen_shr_ctx`, `vplace_conv_shr` (place_pshr.v:1068) unused | (in the 35) | 5 |
| `tctx_change_vplace_shr` (place_pshr.v:1048) | `tctx_vplace_shr_change_gen` (place_slice.v:305) at `T = T' = +[]`, `P = Q = R = True` | `tctx_incl_impl` | 10 | 18 |

- The borrow dispatchers also branch on `pctx_uend` inside each sized/unsized branch. Hoisting
  that split saves 3-5 lines in each of the three dispatchers.
- The shr chain and the `tctx_change_vplace_shr` corollary need the corollaries to move after
  place_proj_cases.v / place_slice.v (file order).

**Payoff:** about 130 lines. **Interface:** unchanged. Risk: low.

### A6. `pctx_dlev K = pctx_mode K 0` for every `K`

`pctx_dlev` (pctx_acc.v:170, 101 uses) and `pctx_mode` (lpath.v:904, 53 uses, public) count
the same steps (`POwn`/`PUniq`/`PShr`/`PResUniq`). Also, `pctx_depth K d` (lpath.v:913) is
`d - pctx_mode K 0` (`pctx_depth_sub`).

**Proposal:**
- **Minimal:** prove the equation, and drop the unneeded `PctxOwnedPath` premise of
  `pctx_dlev_owned` (3 uses).
- **Full:** define `pctx_dlev` (and `pctx_depth`) from `pctx_mode`. This deletes two fixpoints
  and `pctx_depth_mono`/`_sub`/`_retype`, about 35 lines.
  **(uncertain)** `simpl; lia` steps over `pctx_dlev` in 15 files may need `pctx_mode_add`.

**Interface:** unchanged.

### A7. Small items

- **`proph_eqz_obs_by_share`** (vplace.v:396) is `proph_eqz_obs_by_share_b`
  (place_res_ops.v:454) at `B := unit` (common 23/24). Derive it; about 20 lines.
  **(uncertain)** only that the product projection simplifies.
- **`uniq_restored_settle`** (uniq_util.v:2853) vs `uniq_restored_settle'`
  (place_puniq.v:998; common 25/31):
  - The primed form takes a guard of `ty_lft ty` instead of `κ ⊑ ty_lft ty`, and also returns
    `syn_pmeta x = syn_pmeta x₀`.
  - The unprimed form follows from it (`guards_transitive`, then drop the conjunct). About 25
    lines, but the primed form must move to uniq_util.v.
- **`type_share_proj_instr` / `type_read_proj_shr_instr`** (place_proj_rules.v:375/439; common
  27/33) share the "share, view, change along `pjs`" block. Factor it into one lemma; about 20
  lines.
- **The `lty_res_uniq_{leaf,shr,cpd_b}` and `vroot_res_uniq_*` wrappers** (place_res_rslv.v:535-720)
  are the same 9-line (5-line) `uniq_nval`/`ctask_mono` wrapper. A generic `…_of_nval` saves
  about 40 lines.
- **`wp_vplace_racc_pshr` / `_pshr_root`** (place_read.v:894/1174) have the same last 14
  lines: a "read a Copy leaf from its node view" helper, about 15 lines.
- **`pctx_vptrs_uend_valid` / `_uend_vsized`** are always used as a pair (place_puniq,
  place_share, place_two_phase). One conjunction, about 8 lines.
- **The comparison let-wrappers** `type_lt`/`type_le`/`type_gt`/`type_ge`/`type_int_eq`/`type_int_ne`
  (minirust_ops.v:1265-1378) are six copies of a 10-line proof. One `type_int_cmp` over the
  operator saves about 45 lines; `type_le`/`type_ge`/`type_int_eq`/`type_int_ne` have no uses.

---

## B. Needs a generalization proof

Each item has a new core statement to prove. Ordered by payoff.

### B1. One borrow core for `&uniq` and two-phase `&rsv`: about 250-300 lines (+15 in the dispatchers)

| borrow (place_puniq.v) | two-phase (place_two_phase.v) | proof lines | common |
|---|---|---|---|
| `type_borrow_vplace_owned` 691 | `type_two_phase_borrow_vplace_owned` 33 | 120 / 139 | 101 |
| `type_borrow_vplace_uniq_fat` 1049 | `…_uniq_fat` 186 | 102 / 123 | 85 |
| `type_borrow_vplace_fat_instr` 1378 | `…_fat_instr` 322 | 134 / 152 | 115 |

- Program and post are the same. The two-phase premises are the borrow premises plus
  `lctx_lft_incl E L κ' α`, with `⊓ κ'` added to the alive condition.
- The output changes `&uniq{α}` to `&rsv{α,κ'}` and `Blocked` to `RsvBlocked … κ'`.
- The diffs are the same insertions in all three pairs:
  - the guard of `κ'`;
  - `(D+2)` extra credits;
  - an extra receipt;
  - a different closer payload (`rsv_view ∗ ([†κ'] ={lazyB}=∗ uniq_body …)` instead of
    `proph_bor_tok …`);
  - a final `uniq_body_share_tok`.
- The plain borrow cannot be derived from the two-phase one at `κ' := α`. The `_owned` rule
  does not require `α` alive, and there is no `&rsv → &uniq` coercion (only the unblock after
  `κ'` ends).

**Proposal:** one core per position, `type_borrow_vplace_{owned,uniq_fat,fat}_gen (rsv: option
lft)`, which picks the leaf, the value type and the closer payload from `rsv`. Then:
- the six rules become thin wrappers;
- the two dispatchers (`type_borrow_place_instr`, `type_two_phase_borrow_place_instr`) can
  share one body.

**Interface:** unchanged (the internal rules are not public).

**Risk:** medium. The `rsv` case splits occur at 5-6 points in each proof, so helper lemmas are
needed to keep it readable. **(uncertain)**

**Second step (medium-high risk, about 60 lines per family):** within each family, `_owned`
and `_fat_instr` share 89/120 (borrow) and 108/139 (two-phase) lines. They differ in:
- `vroot_acc` vs `vroot_acc_gen`;
- `pctx_vcloser` vs `pctx_vfcloser`;
- `cbytes` vs `rbytes`;
- a fat-only metadata block.

They could be merged under `Sized 𝔅 ∨ (syn_kind 𝔅 = MKLen ∧ pctx_ltail K)`.

### B2. The share grid: merge ShrBlocked and RsvBlocked leaves, about 130 lines

The nine leaf rules are used only by `type_share_place_instr` (public), about 695 lines in all:

| position | `OfTy` | `ShrBlocked` | `RsvBlocked` |
|---|---|---|---|
| noshr (Owned mode, sized, `pctx_vexpr`) | place_share.v:310 | place_share.v:404 | place_fat.v:535 |
| uend (Uniq mode, `pctx_uend K = Some κ`) | place_share.v:481 | place_share.v:575 | place_fat.v:602 |
| fat (Owned mode, `pctx_ltail`, `MKLen`) | place_fat.v:54 | place_fat.v:153 | place_fat.v:672 |

- No rule is subsumed: the leaf kinds and positions are disjoint.
- In each row, the ShrBlocked and RsvBlocked rules share 41-49 of 61-66 lines. They differ in:
  - the leaf (4 statement lines);
  - the destructuring of the leaf (2-4 lines);
  - the closer and refold (3-6 lines).

**Proposal:**
- One `type_share_vplace_{noshr,uend,fat}_blk` per row, over a "reshareable blocked leaf"
  predicate: a persistent `vbytes_grd`/`ty_shr` at `β`, from one helper per mode (Owned, Uniq).
- Separately, the dispatcher repeats the same uend-inversion block twice (place_fat.v:783-786,
  846-849).

**Interface:** unchanged. Risk: low-medium **(uncertain)**.

Merging rows (positions) is less attractive. noshr and fat share 33-50 lines per column, with
the same access-lemma split as in B1, for about 60-90 lines at medium-high risk.

### B3. One core for the three change rules, about 130 lines

| rule | lines | extra parameters |
|---|---|---|
| `type_change_vplace_pre_instr` (place_puniq.v:161) | 57 | a precondition on the hole and a value relation `f` |
| `type_change_vplace_gen_instr` (place_slice_uniq.v:77) | 59 | consumed/produced contexts `T`/`T'`, facts `Q`/`R`, the `lty_hok` hypothesis; no value change |
| `type_change_vplace_ctx_instr` (place_opened.v:53, public) | 69 | resources `Rin`/`Rout`, `L → L1 → L'`, a `Forall`-incl blocked-lifetimes premise instead of `= []`, and `typed_ctx_instr` |

- They share 32-42 lines pairwise (from `wp_bind Skip` through `vroot_acc_gen` to
  `vplace_own_close`). None subsumes another.
- The conversion predicates `vplace_conv_pre`, `vplace_conv_gen` and `vplace_conv_r` are
  about 20-line near-copies of `vplace_conv`.

**Proposal:**
- one semantic WP/fupd core with every parameter;
- the three rules as 10-15-line wrappers;
- one conversion definition, keeping the old names as abbreviations.

**Side effects:**
- `type_change_opened_vplace_instr` uses the ctx rule only for its `Forall`-incl premise; it
  could become a plain `typed_instr` rule.
- `type_unfold_vplace_union_instr` uses `gen` only as a precondition rule.

**Interface:** unchanged, if the wrappers keep their statements. Risk: medium (the mask
handling of `typed_ctx_instr` in the core) **(uncertain)**.

### B4. `asslice` vs `slice` index rules (place_proj_cases.v), about 100 lines

- The six rules `type_vplace_asslice_{split,join}_{path,const}`, `_subslice_to_array` and
  `_array_to_subslice` (167-355, 9-12 uses each) mirror the six `type_vplace_slice_*`
  (386-570, 30-49 uses each).
- Each pair (28-36 lines) differs in 6-8 lines:
  - `K : pctx (arrayₛ n 𝔄)` with an `AsSliceLty` hole and `ty_lft (array_ty n ty)`, against
    `pctx_hnsl K`, `Sized 𝔄` and `ty_lft (lty_fold lt)`;
  - `vhole_conv_asslice` against `vhole_conv_concats`;
  - `lty_nrc_asslice_concats` against `lty_nrc_concats`.
- The asslice rule is **not** the slice rule at `K ∘ PAsSlice`: `pctx_hnsl` fails there
  (lty_wf.v:327), and asslice needs no `Sized`.

**Proposal:** one lemma per operation, abstract over the wrapper and its `vhole_conv` lemma,
plus 12 thin instances.

**Interface:** unchanged. Risk: medium-high **(uncertain)**.

**Variant:**
- Generalize `pctx_hnsl` to accept a slice step directly at an `AsSlice` hole. Then the asslice
  forms become instances, and 6 public rules go.
- That changes the meaning of a public side condition, so it is a design decision.

### B5. Runtime-index vs constant-index variants, about 150 lines

`proj_tindex_*` and `proj_tcindex_*` (place_proj.v):

| pair | lines | common |
|---|---|---|
| `_own_unfold` (641/729) | 28 | 22 |
| `_own_fold` (686/771) | 27 | 22 |
| `_uniq_unfold` (846/946) | 32 | 25 |
| `_uniq_fold` (896/993) | 33 | 28 |

- They differ only in the length (`VariableLength pi` with a consumed `pi ◁ᵥ usize`, against
  `ConstLength k`) and in the post.
- The projection layer already has `idx_tctx`/`idx_vals` for exactly this: the index elements
  of a `plen`.

**Proposal:** one lemma per operation over `px: plen`, with context `+[…] h++ idx_tctx px`.

The same pattern also appears in:
- the `_split/_join_{path,const}` pairs in place_slice.v and place_proj_cases.v;
- `type_unsize_{own,shr}_gen_instr` against `…_path_gen_instr` (unsize.v:177/203; common
  15/17). There a literal could be a path. **(uncertain)** whether `MLit` paths type as
  `int_ty usize` without a step.

**Interface:** unchanged for place_proj.v. Making the public split/join pairs generic would
change public statements (decision).

**Risk:** medium **(uncertain)**.

### B6. Unblock skeletons, about 90 lines (+40, +40)

- **Value-preserving unblock rules:** `unblock_tctx_vplace_shr_deep` (place_puniq.v:1735),
  `unblock_tctx_vplace_pad` (1809) and `unblock_tctx_vplace_rsv_deep` (place_two_phase.v:537)
  share about 30 of 56-61 lines. They differ in:
  - the leaf update (`unblock_shr_blocked_kind`, `unblock_struct_pad_vown`,
    `rsv_blocked_weaken_vown`);
  - the refinement passed to the closer;
  - one pattern side goal.

  **Proposal:** one `unblock_tctx_vplace_keep` over a leaf update.
- **`unblock_tctx_vplace_deep` vs `_uniq`** (851/1592): common 58 of 98/109. A shared opener
  and closer saves about 40 lines, at high effort.
- **`unblock_tctx_oplace_res` vs `_res_shr`** (place_res_ops.v:531/703; 165/107 lines):
  common 53, mostly the view opening. About 40 lines, at high effort.

### B7. `wp_vplace_racc_ores` subsumed by `wp_vplace_racc_noshr`, about 60 lines

- `_ores` (place_read.v:1215) is used once.
- The `OfRes` case of `_noshr` (861-888) uses only:
  - `pctx_uend K = None`, which holds on an owned path (`pctx_uend_res`);
  - `lty_hok`;
  - `ResOwn`.

**Proposal:** delete `_ores` and the `destruct (pctx_owned K)` split at 1377-1384.

The same applies to the `pctx_owned` split of `wp_vplace_wacc`'s same-type branches. Then
`pctx_wown_same` goes, and `pctx_wown` (place_write.v:306, public) collapses to `pctx_nosum`.
That is about 20 lines; `pctx_wown` leaves the interface (decision-light).

**(uncertain)** whether `wp_vplace_racc` has the guard that `_noshr` needs on every owned-path
call (the `PUniq` branch already does this).

### B8. Smaller generalizations

- **`lty_bfree` / `lty_nounion`** (ltype.v:4721/4759; both public):
  - They are identical except at `OwnPtrLty` (`False` against recursion).
  - Proposal: one fixpoint `lty_nfold (boxes: bool)`, with both names as `Definition`s.
  - About 30 lines. The interface shows the new definitions.
- **`pctx_acc_uniq_cpd` / `vroot_acc_uniq_cpd`** (pctx_acc.v:1062/1573): common 41/89. A core
  lemma over the opened uniq body saves about 35 lines.
- **`type_case_oplace` / `type_case_oplace_res`** (place_sum.v:80 / place_res.v:446; common
  42/58): the only difference is `OfTy` against `OfRes`.
  - `_res` has 0 uses but is public.
  - Delete it (C2), or use a leaf-parametric core for about 40 lines.
- **`tctx_oplace_change_fhole` / `tctx_oplace_change_hole`** (place_fat.v:1178 /
  place_own.v:95; common 18/31):
  - The fhole proof shows that the `lty_fold lt' = lty_fold lt` premise of `_hole`/`_rel` is
    not needed under `PctxOwnedPath`.
  - Proposal: one rule with `_hole`'s hnsl premise, no fold premise, and the `pm_valid`
    hypothesis of fhole.
  - About 30 lines.
  - About 20 callers shift positional arguments, and the public `tctx_oplace_change_fhole`
    changes. **(uncertain)**
- **`wp_view_racc` / `wp_view_sacc`** (place_read.v:954 / place_share.v:749): common 46/103.
  - Read = share + `shr_view_copy` would need one view-leaf predicate covering both
    `pctx_rleaf` and `pctx_vsleaf`.
  - About 50 lines, at high risk.
- **`pctx_ne` / `pctx_nmm`** (lpath.v:1247/1256) are two projections of one traversal, with
  paired lemmas. A pair-valued fixpoint saves about 10 lines; low priority.

---

## C. Needs a design decision

### C1. Owned-path rules vs their opened/deep generalizations: the `pctx_ulft` liveness premise

This one question decides several items:
- the queued move/memcpy merge;
- `unblock_tctx_oplace` (place_own.v:295, 71 lines, 13 uses) vs `unblock_tctx_oplace_deep`
  (place_puniq.v:950). They have the same conclusion, and the proofs are independent (common
  22).
- `type_case_oplace` vs `type_case_oplace_deep` (place_deep.v:297, 0 uses);
- the `_shr`/`_pad` unblock pairs (B-items above).

In each pair the general rule needs `lctx_lft_alive E L (pctx_ulft K (OfTy ty) …)` (or
`pctx_alv`). Below no `&uniq`, that is not `static` through `PConcatR`/`PAsSlice`/`POpened`,
and the examples use the plain rules exactly there (box_slice.v:210, tstruct_fat.v:166).

Options:
- **(a)** Keep both forms of each pair. This is the status quo.
- **(b)** Weaken the general rules: no `pctx_ulft` guard when the path has no `&uniq`
  (`pctx_vne K = 0`). This needs `vroot_acc_gen` to work without the guard there
  **(uncertain)**. Then every owned-path rule is a corollary, saving about 250 lines over
  move/memcpy, unblock, unblock_shr/pad and case.
- **(c)** Merge, and accept the extra liveness premise in the examples. `lctx_lft_alive` of a
  type's lifetime is usually discharged by `solve_typing`, but changes the public statements of
  `type_move_place_instr`, `type_memcpy_move_place_instr` and `unblock_tctx_oplace`.

**Recommendation:** first try (b), in a spike on `vroot_acc_gen`; fall back to (c) for
move/memcpy only.

### C2. Unused public rules (in interface.md, no use anywhere)

`grep` finds no use of these public rules:

| area | rules |
|---|---|
| place typing | `tctx_vplace_unfold_own`, `tctx_vplace_fold_own` (vplace.v:173/196, about 44 lines; they keep ζm, so are not derivable from `tctx_vplace_to_ty` + `tctx_own_to_oplace`) |
| | `type_case_oplace_res` (58) |
| | `tctx_drop_vplace_uniq_beq` |
| | `type_drop_oplace_fat_res_instr` |
| | `lty_resolve_asslice` |
| | `tctx_vplace_shr_array_to_slice`, `tctx_vplace_shr_slice_to_array` |
| | `type_change_oplace_own_fat_instr` |
| | `unblock_tctx_vplace_pad` (the whole pad family is unused: also `unblock_tctx_oplace_pad`, `_pad_deep`) |
| | `pctx_owned_movable` |
| | `reserved_uniq_resolve` |
| MiniRust operators | about 40 one-operator rules (`type_sub_instr`, `type_shl_instr`, `type_ptr_gt_instr`, …) |
| other | `type_pcell_load_sc_instr`/`store_sc`/`mcas` (about 200 lines), the RA/protocol/GSP/invariant rules (about 1700 lines, C6) |

**Decision:** whether to delete untested public rules, or keep them as API (and add an example
each).

**Recommendation:**
- Keep the operator and PCell/protocol rules: they are language coverage.
- Delete the place-typing ones that a general rule covers, about 250 lines.

### C3. Non-public owned-rooted wrappers

There are 17 one-line wrappers `type_*_oplace_*` (`p ◁ₗown{n} pctx_plug K lt`, an instance of
the vplace rule at `POwn n K`), about 134 lines in total. 9 have no use:
- `type_fold_oplace_sum_deep_instr`
- `type_{un,}fold_oplace_asslice_instr`
- `type_{un,}fold_oplace_array_instr`
- `tctx_unfold_oplace_res_*`
- `unblock_tctx_oplace_{shr,pad}_deep`
- `unblock_tctx_oplace_uniq`
- `type_unfold_oplace_own_instr` (37 lines, not a one-liner)
- `type_case_oplace_deep`

**Decision:** whether the `◁ₗown{n}` wrappers are part of the user API.
- Option 1: delete the unused ones only (about 120 lines).
- Option 2: delete all of them, and give the examples `POwn n K` directly. For that, a tactic
  or `Hint Extern` has to match `◁ₗown{n} pctx_plug K` as `pctx_plug (POwn n K)`, which is a
  syntactic identity, and the post must be stated with `pctx_get (POwn n K)`.

**Recommendation:** option 1.

### C4. `pctx_ulft` vs `pctx_alv` in public statements

- `pctx_ulft` and `pctx_alv` differ only at `PShr`/`PResUniq`, so they are equal under
  `pctx_noshr`. Only `⊑` is proved (`pctx_alv_noshr`, 27 uses).
- The public `PctxNoShr` rules state `lctx_lft_alive (pctx_ulft K …)`, about 40 rules; the read
  and share rules use `pctx_alv`.
- Proving the equality and stating everything with `pctx_alv` removes one public notion from
  the rule statements. It is cosmetic, and it touches about 40 public statements.
- `pctx_ulft` itself stays: `lctx_lft_alive_pctx_ulft_app` is stated for any `K`.

### C5. Points-to borrows: sized vs slice

`typed_pptr_borrow(_mut)` (pptr.v:143/181) against `…_slice` (rptr.v:173/215): common 15/25
and 31/47. One rule over `rptr_ty (syn_kind 𝔄)` with the metadata equation would save about 50
lines, but it changes 4 public statements (sized pointer type `ptr_ty` against
`rptr_ty MKLen`).

### C6. Generic library (outside place typing)

About 1760 lines in about 126 items are unused and not public:
- the RA/protocol/GSP families (`typed_ra_join_shared_to_target` 92 lines,
  `gsp_exchange_with_extra_reg_guard_general_with_later` 133, `typed_sp_validate_with_shr`, …);
- `fixpoint.v` (`fix_type_ne`, `fix_type_contractive`, `fix_eqtype_subtype`);
- type.v defaults (`type_ne_default`, `type_contractive_default`, `subtype_*_type`).

There are also near-duplicates:
- `gsp_exchange_with_extra_guard_general_with_later` / `…_reg_guard_…` (common 54/84);
- three `…_nondeterministic_with_later` copies (common 18/19);
- `gcont_c_tuple` / `gcont_tuple` (bytes_exact.v:261 / own.v:139, common 57/67).

Whether these are API to keep is a decision for the library owner. They are not typing-rule
redundancy.

---

## Checked and not redundant (keep)

- **`pctx_owned` → `pctx_noshr`:** already an instance (`pctx_owned_noshr`).
- **`PctxMovable`:** computed, and characterized by `pctx_movable_equiv` and
  `pctx_owned_movable`.
- **The class wrappers** (`PctxNoShr`, `PctxOwnedPath`, `PctxSwf`, `PctxVRoot`, …): needed for
  instance search.
- **A generic `pctx_all`/`pctx_fold`:** the dependent indices of `pctx` make it awkward, for
  about 30 lines. Not recommended.
- **Root vs non-root share rules** (`_pshr_root`/`_pshr`, `_res_root`/`_res`): `PHole` is not
  `PctxVRoot`, so neither form is an instance of the other.
- **`type_share_vplace_noshr_comp`:** its `lty_csleaf` and `skips` program are substantive.
- **The struct rules:** `tctx_unfold_oplace_struct` (owned, no step) and
  `type_unfold_oplace_struct_instr` (`PctxNoShr`, a step) cover different cases.
- **The tstruct vplace/oplace rules:** Uniq mode against Owned mode; `vplace_conv_uniq_fhole`
  needs `lty_is_cpd`, which is false at `OfTy`.
- **The `_b`/plain/`_beq` triples** (`tctx_drop_vplace_uniq*`, `type_giveup_vplace_uniq*`,
  `lty_res_uniq_cpd*`): plain and `_beq` are already 10-line corollaries of `_b`. Only the
  unused `_beq`s (about 30 lines) can go.
- **`tctx_drop_vplace_uniq_b` vs `type_giveup_vplace_uniq_b_instr`:** the premise sets are
  incomparable and the judgments differ.
- **`type_resolve_place_instr`:** keeps the place, unlike giveup.
- **`type_drop_oplace_fat(_deep)_instr`:** already instances of `type_drop_oplace_fat_gen`.
- **`type_case_vplace_pshr_root` vs `_pshr`:** different mechanism.
- **The root slice conversions** (`type_uniq_slice_to_vplace_instr`, …): not compositions of
  other rules (fewer steps, fewer premises).
- **Access lemmas:** `vroot_acc`, `wp_pctx_vfptrs`, `wp_pctx_vlfptrs` and `wp_pshr_open` are
  already corollaries of one general lemma each.

## Suggested order

1. **A1, A2, A3, A5, A4, A6, A7** (a single branch): about 650 lines and no statement change
   except A2's interface entry. A build after each item suffices.
2. **The C1 spike** (on `vroot_acc_gen`), since it decides the queued move/memcpy merge and
   B-items worth about 250 lines.
3. **B1, B2, B3:** about 500 lines, internal statements only.
4. **B5, B4, B7, B8,** then the C2/C3 deletions once decided.

---

## Outcome: the redundancy round (branch `redundancy`, 2026-11-23)

Decided by the user: A1–A6, C2 (delete the unused public place rules a general rule covers),
C3 (delete the unused `◁ₗown{n}` wrappers only), C4. Not done (by decision): C1, C5, C6,
B1–B8. Every claim was re-checked against the code of `memory-model` after Q1 stage 3.

- **A1 (unused internal items).** `tools/unused_items.py` (reachability from the interface report, the instances, the
  examples and `*_tests.v` files, the `Hint`/`Ltac`/`Notation` lines and every file outside
  `typing/` (the generic library files of C6 excluded)): 483 items, about 3750 lines, deleted in
  one round (with `--delete`); the re-check after the build finds none, after the item that a derived corollary left unused (`lty_nrc_plug_shr_owned`). Comments that named a deleted item were
  rewritten. The unused `◁ₗown{n}` wrappers of C3 are among them (and the unused
  `unblock_tctx_oplace_res_shr`, `lty_rslv_uniq_blk`, `uniq_restored_settle`, …).
- **A2.** `ltype.lty_sleaf` deleted (and its manifest entry); `place_share.lty_sleaf` is
  `lty_sleaf` again.
- **A3.** `wp_vplace_wacc_moved` and `wp_vplace_wacc_res` are one lemma `wp_vplace_wacc_dead`
  over a dead leaf (`lty_dead lt ty`: `Moved ty` or `OfRes ty`), with `lty_wfg_dead_ofty` and
  `pctx_uend_dead` (vplace.v, for `pctx_uend_moved`/`pctx_uend_res`).
- **A4.** The resolution of places with nested unique borrows (`lty_srslv`, `lty_frslv`,
  `lty_rslv` and their rules, `type_drop_oplace_deep_instr`, `type_drop_oplace_fat_deep_instr`)
  moved from `place_puniq.v` to the end of `place_resolve.v` (their proofs need nothing of
  `place_puniq.v`); `type_drop_oplace_instr` is now its instance (`lty_rslv_of`).
  `resolve_tctx_cons_oplace`, `oplace_resolve_steps` and their deep forms were unused and went
  with A1.
- **A5.** Derived: `tctx_own_to_oplace` (from `tctx_own_to_oplace_gen`, moved into
  `place_own.v`), `unblock_tctx_oplace_shr` (from `unblock_tctx_oplace_comp`, moved into
  `place_share_comp.v`), `type_borrow_vplace_uniq` (deleted in Q1 stage 3). Not applicable:
  `tctx_oplace_change_hole` is not the `f := (=)` instance of `tctx_oplace_change_hole_rel` (the
  post of `_rel` is at `pctx_set K x (pctx_get K x)`, equal to `x` only under `pctx_in K x`,
  which the plain rule's post cannot assume); the `type_change_vplace_shr_instr` chain and
  `tctx_change_vplace_shr` (the general rules are in later files, `slice_uniq_place.v`,
  `place_proj_cases.v`, `place_slice.v`, and `tstruct.v`, `place_slice.v`, `slice_uniq_place.v`
  use the special forms).
- **A6.** `pctx_dlev_mode`: `pctx_dlev K = pctx_mode K 0` for every `K` (instead of
  `pctx_dlev_owned` under `PctxOwnedPath`). `pctx_dlev` is not redefined.
- **C2.** Deleted (no use; covered): `tctx_drop_vplace_uniq_beq` (by `tctx_drop_vplace_uniq_b`),
  `type_drop_oplace_fat_res_instr` (by `type_drop_oplace_fat_deep_instr`),
  `tctx_vplace_shr_array_to_slice`/`_slice_to_array` (by `tctx_change_vplace_shr`),
  `type_change_oplace_own_fat_instr` (by `type_change_vplace_own_fat_instr` at `POwn`),
  `reserved_uniq_resolve` (by `resolve_just`), `lty_resolve_asslice` (by `lty_rslv_asslice`,
  `lty_resolve_of_rslv`). Kept: `tctx_vplace_unfold_own`/`_fold_own` (they keep `ζm`; not
  derivable), `type_case_oplace_res` (no general rule for a resolved sum), the padding rules
  (`unblock_tctx_vplace_comp_deep` needs a sized hole), `pctx_owned_movable` (a characterization,
  not a rule); the operator and PCell/protocol rules.
- **C4.** `pctx_alv_ulft_noshr`/`pctx_alv_ulft` (`pctx_acc.v`): `pctx_alv K lt = pctx_ulft K lt`
  below no shared reference and no resolved unique borrow. The public rules with `PctxNoShr K`
  (or `PctxOwnedPath K`) state their liveness premise with `pctx_alv` (42 rules, and the own-rooted
  wrappers of them); `pctx_ulft` remains in internal lemmas and is no longer in the interface
  report.
- **Statement changes** (public): the liveness premises `pctx_ulft K …` → `pctx_alv K …` (C4,
  equal under the premise `PctxNoShr K`, so no rule gets a stronger premise); deleted:
  `ltype.lty_sleaf` (A2) and the seven rules of C2. Moved: the `lty_rslv` rules,
  `type_drop_oplace_deep_instr`, `type_drop_oplace_fat_deep_instr`, `lty_resolve_*` of the
  nested-borrow resolution (to `place_resolve.v`), `tctx_own_to_oplace_gen` (to `place_own.v`).
