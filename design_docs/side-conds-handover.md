# Side conditions of the public rules: implementation handover

Branch `side-conds` (from `memory-model` at 44e1c2d6). Source of the items:
`side-conditions-survey.md` on branch `share/side-conditions-survey` (§4 priorities, §5
decisions). The user approved (2026-12-04), in this order: P1, P4, P5, P6, P3, P7, P9, then P2,
P2′, P10, and one general share rule replacing `type_share_place_ucomp_instr`,
`type_share_place_fcomp_instr`, `type_share_place_tcomp_instr`. P8 is not to be done.

Every item must be a pure weakening of rule premises, an approved shape change (P1: the
conversion guard gets a lifetime parameter), or a merge/derivation where the deleted rules are
derivable from the kept one (examples then switch to the kept rule). Anything else is recorded
under "Decisions" and the item is skipped.

Each item is checked with `make -j16 vos && make -j16 vok`.

## Status at a glance

| item | status |
|---|---|
| P1 | done (f5192627; `make -j16 vos && make -j16 vok` clean) |
| P4 | done (46cc109e; vos+vok clean) |
| P5 | done (822dd29f; vos+vok clean) |
| P6 | done (1fa22d0d; vos+vok clean) |
| P3 | done (vos+vok clean) |
| P7 | done (vos+vok clean) |
| P9 | done (vos+vok clean) |
| P2 | done: P2a, then P2b (`pctx_alft K`, see below) |
| P2′ | done for the two owned case rules (vos+vok clean) |
| P10 | done: open/close merge and the compound unblock merge (vos+vok clean) |
| share merge | done (vos+vok clean) |

## P1: drop the add-on `⊓ ty_lft (lty_fold lt)` from the liveness premises

**Still applicable.** 47 public rules carry it (recount over the interface on 44e1c2d6):
`type_change_opened_vplace_instr`, `type_change_vplace_shr_gen_instr`, `_shr_ctx_`,
`type_change_vplace_own_fat_instr`, `type_open_vplace_instr`, `type_close_vplace_instr`,
`type_open_vplace_uniq_instr`, `type_close_vplace_uniq_instr`, `type_(un)fold_vplace_struct_instr`,
`_uniq_`, `_own_any_`, `_shr_`, `_array_`, `type_fold_vplace_sum_deep_instr`,
`type_shrblk_(un)fold_struct/array_instr`, `type_unfold_vplace_uniq_slice_instr`,
`type_(un)fold_vplace_tstruct_instr`, `type_uniq_tstruct_tail_to_slice_instr`, `_slice_to_tail_`,
`type_(un)fold_vplace_union_instr`, `type_union_invalidate_vplace_instr`, `_leaf_`, `_node_`,
`type_write_union_empty_instr`, `type_(un)fold_vplace_shr_union_instr`,
`type_sum_sumany_vplace_instr`, `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`,
`type_fold_vplace_sumany_instr`, `type_(un)fold_vplace_asslice_instr`,
`type_vplace_asslice_split_path_instr`, `_subslice_to_asarray_`, `_asarray_to_subslice_`,
`type_vplace_slice_split_path_instr`, `type_case_vplace_sumany_deep`; and the generic rules not
in the manifest (`type_change_vplace_instr`, `_gen_`, `_ctx_`, `type_change_vplace_shr_instr`).

**Done** (commit f5192627).
- `vplace_usconv`, `vplace_uconv`, `vplace_conv_pre`, `vplace_conv`, `vplace_sconv` take a
  lifetime `κx` after `K`; their guard is `@[pctx_ulft K lt ⊓ κx]` (was
  `@[pctx_ulft K lt ⊓ ty_lft (lty_fold lt)]`). `vplace_conv_r` and `vplace_conv_gen` have the
  guard `@[pctx_ulft K lt]` (no parameter: none of their conversions needs more). The helper
  guards of `hole_union_fold` and `wp_get_discr_hole_sumany` take a `κx` in the same way.
- New lemmas: `pctx_ulft_uend_fold`, `pctx_ulft_uend_fold_l` (pctx_acc.v: at the whole referent
  of a unique borrow, `pctx_ulft K lt ⊑ ty_lft (lty_fold lt)`, no `pctx_no_shr` needed);
  `lctx_lft_alive_static_r` (place_puniq.v). Deleted: `lctx_lft_alive_tstruct_tail`
  (place_proj.v, unused).
- Every conversion lemma is stated for any `κx`, except the unique-borrow unfold
  (`vplace_conv_uniq_unfold(_own/_uniq)`: `κx = κ'`). The generic rules
  `type_change_vplace_instr`, `vplace_ghost_change(_pre)(_gen)` take `κx` and the premise
  `pctx_alv/ulft K lt ⊓ κx`; the fixed-shape rules use `κx = static` internally.

**Statement changes** (public rules; each premise
`lctx_lft_alive E L (pctx_alv K lt ⊓ ty_lft X)` became `lctx_lft_alive E L (pctx_alv K lt)`):
`type_(un)fold_vplace_struct/own_any/shr/array/asslice/union/shr_union/tstruct_instr`,
`type_fold_vplace_sum_deep_instr`, `type_fold_vplace_uniq_instr` (also no `⊓ κ'`),
`type_unfold_vplace_uniq_instr` (now `pctx_alv K (OfTy (&uniq{κ'} ty)) ⊓ κ'`),
`type_unfold_vplace_uniq_slice_instr`, `type_uniq_tstruct_tail_to_slice_instr`,
`_slice_to_tail_`, `type_shrblk_(un)fold_struct/array_instr`, `type_open/close_vplace(_uniq)_instr`,
`type_change_opened_vplace_instr`, `type_change_vplace_shr_gen_instr`, `_shr_ctx_`,
`type_change_vplace_own_fat_instr`, `type_vplace_asslice_split_path_instr`,
`_subslice_to_asarray_`, `_asarray_to_subslice_` (still `pctx_ulft`, see P5),
`type_vplace_slice_split_path_instr`, `type_union_invalidate(_leaf/_node)_vplace_instr`,
`type_write_union_empty_instr`, `type_sum_sumany_vplace_instr`, `type_sumany_sum_vplace_instr`,
`type_sumany_vplace_elim`, `type_fold_vplace_sumany_instr`, `type_case_vplace_sumany_deep`
(47 rules), the corresponding `_oplace_` forms, and the constructors of `proj_unf`
(`pu_own`, `pu_shr`, `pu_uniq` (`⊓ κ` kept, for the unfold), the index/subslice/hfield/tindex
constructors; `pu_tindex_own`, `pu_tcindex_own` lost their premise
`lctx_lft_alive E L (ty_lft (tstruct_ty …))`). All are weakenings, except the conversion
definitions (approved shape change).

**Kept (needed):** `unblock_tctx_vplace_deep`/`unblock_tctx_oplace_deep` keep
`⊓ ty_lft ty`: the unblocked referent is run by a guarded update at `ty_lft ty` in `Owned`
mode (`guarded_upd_run`), which no conversion provides.

## P4: `Closed [] p` of the projection rules

**Done** (46cc109e). New lemma `typed_instr_path_closed` (place_proj_base.v): the path of the
first context element evaluates, so it is closed. Every projection rule starts with
`apply typed_instr_path_closed=> ?`; `type_write_proj_instr` gets `Closed [] pb` from
`tctx_elt_val_own_at` (`eval_path_closed`). The examples lost the matching `apply _` bullet.
**Statement changes** (premise deleted): `type_read_proj_instr`, `type_write_proj_instr`
(`Closed [] p`, `Closed [] pb`), `type_share_proj_instr`, `type_borrow_proj_instr`,
`type_borrow_proj_root_instr` (`Closed [] w`), `type_share_proj_unfolded_instr`,
`type_borrow_proj_unfolded_instr`, `type_read_proj_ushrblk_instr`,
`type_share_proj_ushrblk_instr`, `type_read_proj_ushrblk_exact_instr`,
`type_share_proj_ushrblk_exact_instr` (and the internal `read_proj_unf_instr`,
`read_proj_shr_instr`).
**Kept:** `type_sumany_vplace_elim`'s `Closed [] e` is the continuation (N).

## P5: small removals

**Done** (822dd29f). **Statement changes:**
- `type_open_vplace_uniq_instr`: premise `lctx_lft_incl E L' κo κ` deleted (from
  `κo ⊑ pctx_blft K` and `pctx_blft_incl` with `pctx_uend_ulfts`);
- `unblock_tctx_vplace_comp_deep`: `syn_sized 𝔅 ∨ pctx_hnsl K ∧ lty_pmok lt` became
  `syn_sized 𝔅 ∨ pctx_hnsl K` (`lty_pmok_of_wf`);
- `type_vplace_slice_to_uniq_instr`: premise `lctx_lft_alive E L (ty_lft ty)` deleted (the
  root node's `κ ⊑ ty_lft`, `#Incl`, with `κ` alive);
- `lctx_lft_alive E L (pctx_ulft K lt)` became `lctx_lft_alive E L (pctx_alv K lt)` (equal
  under `PctxNoShr K`) in all 12 `typed_instr` rules of place_proj_cases.v:
  `type_vplace_asslice_split_const/join_path/join_const/subslice_to_array/array_to_subslice/
  subslice_to_asarray/asarray_to_subslice_instr` and
  `type_vplace_slice_split_const/join_path/join_const/subslice_to_array/array_to_subslice_instr`.

## P6: receipt equalities → pointwise `≤`

**Done.** New lemmas (lpath.v): `lty_num_receipts_plug_le`, `lty_vnrc_plug_le` (the plugged
place has at most the receipts when the hole has), `lty_num_receipts_le_of_eq` (callers that
prove an equality wrap it). The proofs drop the extra receipts with
`cumulative_time_receipt_mono`. **Statement changes** (each premise
`lty_num_receipts lt' = lty_num_receipts lt` became
`∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm`):
`type_change_opened_vplace_instr`, `type_change_vplace_shr_gen_instr`,
`type_change_vplace_shr_ctx_instr`, `type_change_vplace_own_fat_instr`,
`tctx_oplace_change_fhole`, `tctx_vplace_shr_change_gen`, the generic (non-manifest)
`type_change_vplace_instr`, `type_change_vplace_gen_instr`, `type_change_vplace_ctx_instr`,
`type_change_vplace_shr_instr`, `type_change_oplace_shr_instr`, `tctx_change_vplace_shr`,
`tctx_oplace_change_bhole(_rel)`, and the internal `vplace_ghost_change(_pre/_gen/_hole)`,
`ghost_change_vplace_shr_ctx`, `vplace_ghost_oplace_fhole`, `oplace_change_bhole_res`,
`vplace_at_change_hole`. `tctx_shr_to_view`: `lty_num_receipts lt = lty_num_receipts (OfTy
(lty_fold lt))` became `∀ e mm, lty_num_receipts lt e mm ≤ lty_num_receipts (OfTy (lty_fold lt))
e mm`. The views needed no special treatment (the count of a `ShrLty` is that of its contents,
`lty_num_receipts_plug_le` applies).

## P3: one blocked-lifetime predicate `lty_blk_ok`

**Done.** New (place_puniq.v): `lty_blk_ok E L K lt lt' := Forall (λ α, (α ∈ pat_blk_lfts
(lty_pat lt) ∧ (α ∈ pat_okeys (lty_pat lt') → α ∈ pat_okeys (lty_pat lt))) ∨ lctx_lft_incl E L α
(pctx_blft K)) (pat_blk_lfts (lty_pat lt'))`; `lty_blk_ok_nil` (`= [] →`), `lty_blk_ok_same`
(`⊆` of both lists →), `lty_blk_ok_incl` (the old `Forall` →), `lty_blk_ok_plug_nil` (a frame `Ks`
below no shared reference, a new hole without blocked lifetimes), `pat_mix_of_blk_ok` (the
closer's `pat_mix` from `llctx_interp L`/`elctx_interp E`, built before `"L"` is made guarded).
Hints: `lty_blk_ok_nil; done` as `Hint Extern 0` in `core` (so positional `done` bullets still
work) and `lrust_typing`.
**Statement changes:**
- `pat_blk_lfts (lty_pat lt') = []` became `lty_blk_ok E L K lt lt'`: `type_change_vplace_instr`,
  `type_change_vplace_gen_instr` (and the internal `vplace_ghost_change`, `vplace_ghost_change_gen`,
  `vplace_ghost_change_hole`); the disjunction `= [] ∨ ⊆ ∧ ⊆` of `vplace_ghost_change_pre(_gen)`
  became `lty_blk_ok E L K lt lt'`;
- `Forall (λ α, lctx_lft_incl E L α (pctx_blft K)) (pat_blk_lfts (lty_pat lt'))` became
  `lty_blk_ok E L1 K lt lt'` (`type_change_vplace_ctx_instr`) and `lty_blk_ok E L K (OpenedLty lt
  ty κo κl) (OpenedLty lt' ty κo κl)` (`type_change_opened_vplace_instr`);
- premise deleted: `lctx_lft_incl E L α (pctx_blft K)` of `type_shrblk_fold/unfold_struct/array_instr`
  (the leaf `ShrBlocked … α` is kept); the `Forall` of `type_close_vplace_instr` (every blocked
  lifetime of `lt` is one of `OpenedLty lt …`); `pat_blk_lfts (lty_pat lt) = []` of
  `type_open_vplace_instr` (the new lifetime `κo` is included by `κo ⊑ pctx_blft K`, the others
  are kept: the opened contents may now have blocked leaves; the conversion `vplace_conv_open` does
  not look at them, the proof is checked); `pat_blk_lfts (lty_pat lt') = []` of the 14
  asslice/slice rules of place_proj_cases.v (`type_vplace_asslice_split_path/split_const/join_path/
  join_const/subslice_to_array/array_to_subslice/subslice_to_asarray/asarray_to_subslice_instr`,
  `type_vplace_slice_split_path/split_const/join_path/join_const/subslice_to_array/
  array_to_subslice_instr`, and their `ghost_` forms): the changed hole has no blocked lifetimes
  and the frame `Ks` keeps its own (`lty_blk_ok_plug_nil`), so blocked siblings are now allowed.
**Not changed:** `type_change_vplace_own_fat_instr` keeps `pat_blk_lfts (lty_pat (pctx_plug K2
lt')) = []`: its conversion `vplace_conv_own_fat` uses it in `Uniq` mode
(`vplace_conv_uniq_fhole` needs `⊆` of the new pointee's blocked lifetimes); weakening it would
mean changing that conversion too (not done). `unblock_tctx_vplace_rsv_deep`'s `α ⊑ pctx_blft K`
was not in the plan (survey: R, verify). `type_sum_sumany_vplace_instr` keeps its two `⊆`
premises (could become `lty_blk_ok`, not in the plan).
Examples: the bullets of the deleted premises are dropped (`~/vb-scratch/p3_drop.py`);
`examples/opened.v` `retype_moved` proves `lty_blk_ok` by `lty_blk_ok_same`.

## P7: `solve_lty_wf_to`

**Done** (no statement change). lty_wf.v: `Ltac solve_lty_wf_to := unfold lty_wf_to; intros _;
solve_lty_wf`, registered as `Hint Extern 10 (lty_wf_to _ _ _) => solve [solve_lty_wf_to] :
lrust_typing` (so `solve_typing` closes the computable cases). The examples use it (53
`intros _. solve_lty_wf.` bullets and the two hand proofs of examples/maybe_moved.v). The shape
lemmas (`lty_wf_to_all`, `lty_wf_to_slice_(un)fold`, `lty_wf_to_sum_sumany`) stay explicit where
the new place type's well-formedness needs the old one.
**Not done:** `lty_wf_to_close` (making the premise of the close rules removable): the contents of
an opened node are checked at `wpos_open s` (`wp_op = true`, where `lty_wknode` needs only the
byte observation); after the close they are at `s` (`wp_op = false`), which needs more, so the
premise is not derivable from the old place (N).

## P9: projection borrow/share rules

**Done** (weakening; `make -j16 vos && make -k -j16 vok` clean). New lemmas (place_proj_rules.v):
`lty_sbl_ofty_fields`, `lty_no_opened_ofty_fields`, `proj_unf_sbl_no_opened` (the siblings made
by `proj_unf` are folded leaves, slice places and views: `pctx_plug K' X` has no shared-blocked
leaf and no opened node if `X` has none), `lctx_lft_alive_outlives` (a type outliving a live
lifetime is alive), `pctx_ulfts_app`, `proj_unf_ulft_start`, `proj_unf_ulft_alive` (below a
unique borrow, `pctx_ulft` of the hole reached by `proj_unf` is alive from that of the start and
`ty_lft` of the hole, using the liveness premises the `proj_unf` steps already carry),
`proj_unf_borrow_alive`.
**Statement changes** (premises deleted):
- `type_borrow_proj_root_instr` (and the internal `borrow_proj_root_wp`):
  `lctx_lft_alive E L (pctx_alv (PUniq α K') (OfTy ty) ⊓ pctx_balv (PUniq α K') α)` (from
  `lctx_lft_alive E L α` and `elctx_sat E L (ty_outlives_E ty α)`),
  `lctx_lft_alive E L (lty_sbl (pctx_plug K' (UniqBlocked ty α)))` and
  `lty_no_opened (pctx_plug K' (UniqBlocked ty α)) = true`;
- `type_borrow_proj_instr`: the same three premises (at `PUniq α K'`).
Examples: the three bullets dropped (`~/vb-scratch/p9_drop.py`).
**Not changed (N):** `lctx_lft_incl E L α (pctx_blft (PUniq α K'))` and
`elctx_sat E L (ty_outlives_E ty α)` of the borrow rules, and `lctx_lft_incl E L α (pctx_blft
(PShr α K'))`, `lctx_lft_alive E L (pctx_alv (PShr α K') (OfTy ty))` of `type_share_proj_instr`:
not derivable from `elctx_sat E L (ty_outlives_E T α)`, because an index of an array of length
`0` (`pu_index_uarr`, `pj_index_array`: `ty_lft (array_ty 0 ty) = static`) hides the lifetimes
of the element type (e.g. `&uniq{κ}` derefs after the index); the root form has no outlives
premise on `T` at all. `PctxNoShr (PUniq α K')`: N (`pu_shr`).

## P2: access lifetimes without type lifetimes

**Done (as P2a, a strict sub-step of the survey's P2; weakening).** The definitions of
`pctx_ulft` and `pctx_alv` (pctx_acc.v) changed; the rule statements keep their text
(`lctx_lft_alive E L (pctx_alv K lt …)`), so every rule whose premise mentions `pctx_alv` or
`pctx_ulft` (the ~62 rules of the survey, the `proj_unf` constructors, the conversions'
guards) gets a weaker premise without an edit:
- `pctx_ulft K lt` (below no view) / `pctx_alv K lt` (with `pctx_salv K' κ` at the first view,
  unchanged): at each `PUniq κ K'` only `(match pctx_fopen K' with Some _ => static | None => κ
  end) ⊓ (if pctx_vstart K' then ty_lft (lty_fold (pctx_plug K' lt)) else static)`; all other
  steps (fields, boxes, sums, unions, slice steps, `POpened`, `PAsArray`) add nothing. Before:
  every `PUniq κ K'` added `ty_lft (lty_fold (UniqLty (pctx_plug K' lt) κ))` (κ and all type
  lifetimes of the referent), and `PConcatR`, `PAsSlice`, `POpened`, `PAsArray` added
  `ty_lft (lty_fold (pctx_plug K' lt))`. New `pctx_vstart K := match K with PHole | PShr _ _ |
  PResUniq _ _ => true | _ => false end` (the referent of the borrow is run in `Uniq` mode by
  the access: the hole itself, or a view loaded from it, `wp_pshr_open`).
- So the premise is `static` on owned paths and below opened nodes (as `pctx_olft K false`),
  the intersection of the enclosing `&uniq` lifetimes above the first opened node elsewhere,
  plus `ty_lft (lty_fold lt)` only at the whole referent of a unique borrow (`pctx_uend`).
  Each old premise implies the new one (`ty_lft (uniq_ty κ T) = κ ⊓ ty_lft T`).
- Lemmas: new `pctx_vstart`, `pctx_ulft_uend_subseteq`, `pctx_ulft_olft` (replaces
  `pctx_ulft_blft`: the accesses `vroot_bacc_gen_m`/`vroot_bacc_m` go through `_olft_m`),
  `pctx_fopen_app_none`, `pctx_fopen_app_vstart`, `pctx_vstart_app`; `pctx_ulft_uend` moved to
  pctx_acc.v (replaces `pctx_ulft_ulfts` at its 20 uses, which all were at `pctx_uend`, and the
  duplicate `pctx_ulft_uend_incl` of slice_uniq_place.v); `pctx_ulft_uend_fold` replaces
  `pctx_ulft_fold` (deleted with `pctx_ulft_hole`); `pctx_alv_app` (place_read.v) takes
  `pctx_vstart K2` (its uses are at `PShr`/`PResUniq`); `lctx_lft_alive_pctx_ulft_app`
  reproved. No rule proof needed more than the new lifetimes.
**P2b (done; orchestrator decision: part of the approved P2).** The survey's final form.
- New (pctx_acc.v) `pctx_alft K : lft` (no place type): `static` at `PHole`; every step passes
  through, except `PUniq κ K' ↦ (match pctx_fopen K' with Some _ => static | None => κ end) ⊓
  pctx_alft K'` and `PShr κ K' | PResUniq κ K' ↦ pctx_salv K' κ`. It replaces `pctx_alv K lt`
  (deleted) in every statement, and `pctx_ulft K lt` in every liveness premise
  (`lctx_lft_alive E L (pctx_ulft K lt …)` → `lctx_lft_alive E L (pctx_alft K …)`).
- `pctx_ulft K lt` is now a `Definition`: `pctx_alft K ⊓ match pctx_uend K with Some _ => ty_lft
  (lty_fold lt) | None => static end`; it is left only in the guards of the conversion
  definitions (`vplace_usconv`, `vplace_uconv`, `vplace_conv_pre`, `vplace_conv`,
  `vplace_sconv`, `vplace_conv_r`, `vplace_conv_gen`, the helpers of `hole_union_fold`,
  `wp_get_discr_hole_sumany`; text unchanged). Below no shared reference it equals the P2a
  `pctx_ulft` (the `pctx_vstart` term at a `PUniq` is only the `PHole` = `pctx_uend` case), so the
  conversion definitions mean the same in the rules (all have `PctxNoShr K`).
- New `pctx_uincl K lt := match pctx_uend K with Some κ => κ ⊑ ty_lft (lty_fold lt) | None => True
  end` (persistent). The access results `pctx_gacc_res`, `pctx_uacc_res`, `pctx_vbacc_res_gen`
  (and the results of `vroot_bacc_cpd_fat`/`vroot_bacc_cpd`, place_read.v) carry it before the
  closer (the 63 destructuring patterns: `… & P & #UI & Cl)`). It comes from the node of the
  borrow: `Incl` in `pctx_acc_uniq_hole`/`vroot_bacc_uniq_hole`, through `pctx_acc_ubody`
  (`pctx_uincl_uniq`), `pctx_uincl_none` in the regions; every other step passes it on. The
  callback of `vplace_at_change_hole` (place_union.v) gets it too.
- Lemmas: `pctx_salv_uend_subseteq`, `pctx_alft_uend_subseteq`, `pctx_alft_uend`,
  `pctx_ulft_alft`, `pctx_alft_olft`, `pctx_uincl_none`, `pctx_ulft_uincl(_l)`,
  `pctx_uincl_uniq`, `guards_ulft_uincl` (a guard of `pctx_alft K ⊓ κx` and `pctx_uincl K lt`
  give one of `pctx_ulft K lt ⊓ κx`), `pctx_alft_uincl_fold`; `pctx_ulft_uend(_fold(_l))` kept
  (conversion proofs). The accesses `vroot_bacc*`, `vroot_xbacc*` take a
  guard of `pctx_alft K`. place_read.v: `pctx_alft_app`, `pctx_alft_app_shr` (no `lt`; `⊑
  pctx_alft K1 ⊓ …`). place_proj.v: `lctx_lft_alive_pctx_alft_app` (now with `pctx_no_shr K1`),
  `lctx_lft_alive_pctx_alft_fat`, `pctx_fopen_app_none` (moved from pctx_acc.v). place_own.v:
  `lctx_lft_alive_alv_owned` → `lctx_lft_alive_alft_owned` (no `lt`). Deleted: `pctx_alv`,
  `pctx_alv_ulft(_noshr)`, `pctx_alv_noshr`, `pctx_ulft_uend_subseteq`, `pctx_vstart_app`,
  `pctx_ulft_eq`, `pctx_ulft_olft` (unused).
- Proofs: a rule's guard is `@[pctx_alft K …]`; after the access, the conversion guard is
  `guards_ulft_uincl` with `"UI"`, and the type lifetime at the whole referent of a unique
  borrow is `pctx_alft_uincl_fold … with "UI"` (place_puniq.v, place_deep.v, place_pshr.v,
  place_write.v, place_read.v, place_slice_uniq.v, place_opened.v, place_union.v,
  place_sum_any_deep.v). No rule needed a stronger premise.
- Weakening: `pctx_alft K ⊆ pctx_alv K lt` as sets of atoms (each `PUniq` drops its type term;
  views the same), and, below no shared reference (every rule with a `pctx_ulft` premise has
  `PctxNoShr K`, checked over the statements of 79c7202c), `pctx_alft K ⊆ pctx_ulft K lt` (P2a);
  so each new premise follows from the old one.
  Scripts: `~/vb-scratch/p2b/` (`rewrite.py`: `pctx_alv K lt` → `pctx_alft K`, alive
  premises; `rewrite2.py`, `rewrite3.py`: guards; `fixlines.py`, `autofix.py`: the uend lemmas
  after an access).

## P2′: owned-path rules derived from the general ones

**Done (derivable deletion).** `type_case_oplace` (place_sum.v) and `type_case_oplace_sumany`
(place_sum_any.v) are deleted: each is `type_case_vplace_deep` / `type_case_vplace_sumany_deep` at
`POwn n K` (the program `pctx_vexpr (POwn n K) p = pctx_expr K (shr_root_expr 𝔄 p)`, equal to
`pctx_expr K p` at a sized `𝔄`, `pctx_vexpr_own`, `shr_root_expr_sized`; the side goal
`lctx_lft_alive E L (pctx_alv (POwn n K) _)` by the new `lctx_lft_alive_alv_owned` (place_own.v,
`pctx_owned K →`), or `simpl; solve_typing` at a concrete `K`). Users switched: elaborated_drop.v
(both), examples fn_ptr.v, maybe_moved.v, niche.v (3), niche_moved.v, pcell_parts.v, sum_any.v (2),
sum_any_uniq.v (2) (`~/vb-scratch/p2p_examples.py`: `type_case_oplace … n PHole` →
`type_case_vplace_deep … (POwn n PHole)` and `; [simpl; solve_typing|]`; these examples import
place_deep). Manifest entries removed, the `type_case_vplace(_sumany)_deep` comments say owned too.
**Kept:** the ghost `tctx_incl` forms (`tctx_*oplace*`); `type_case_oplace_res` (no general
counterpart at `OfRes` leaves); `type_case_oplace_pshr` and the `type_(un)fold_oplace_*_instr`,
`type_change_oplace_shr_instr`, `type_union_invalidate*_oplace_instr` (not owned-path rules: they
are the `POwn n K` instances of the vplace rules, any `K`, same liveness premise; not in the
manifest; deleting them would only move ~60 example call sites, not done).

## P10: merge the open/close rules with their `_uniq` forms

**Done** (approved shape change). `type_open_vplace_instr` and `type_close_vplace_instr` take
`match pctx_uend K with Some _ => lty_ofty lt = true | None => True end` instead of `pctx_uend K =
None`; at the whole referent of the innermost unique borrow `lt` is a leaf `OfTy ty` (proof: case
on `pctx_uend K`, `lty_ofty_case`; the two old proofs are its branches). **Deleted:**
`type_open_vplace_uniq_instr`, `type_close_vplace_uniq_instr` (their instances: `lt := OfTy ty`;
for the close also `lty_fold (OfTy ty) = ty`, proved by `done`). The examples (opened.v,
resolve_opened.v, union_counting_cells.v) switch with `~/vb-scratch/p10_examples.py`;
the side condition is proved by `done` in both modes. The manifest entries are merged.
**Compound unblock merge (done, derivable merge).** New `unblock_tctx_vplace_comp` (place_share_comp.v)
for `p ◁ₗ pctx_plug K lt` (`PctxNoShr K`, `PctxVRoot K`), premises `lty_cunblk α 𝔅 lt lt'`,
`pctx_owned K ∨ (pctx_ulfts K ≠ [] ∧ (syn_sized 𝔅 ∨ pctx_hnsl K) ∧ (lty_is_cpd lt ∧ lty_is_cpd lt')
∧ lty_num_receipts lt' 1 0 < lty_num_receipts lt 1 0 ∧ lctx_lft_alive E L (pctx_alv K lt))` and the
unblocking of `T`. `unblock_tctx_oplace_comp` (its `p ◁ₗown{n} pctx_plug K …` is `p ◁ₗ pctx_plug
(POwn n K) …`, left disjunct) and `unblock_tctx_vplace_comp_deep` (right disjunct) are derivable
from it; they stay as `Local Lemma`s (the two halves of its proof; `unblock_tctx_oplace_shr` and
`unblock_tctx_vplace_shr_deep` use them). A disjunction rather than `pctx_ulfts K ≠ [] → …`: the
case `pctx_ulfts K = []` with an opened node (not an owned path) is covered by neither old rule.
Examples (compound_slice.v, pcell_compound.v, shrblk_relational.v, union_exact_share.v (3)) apply
it at `POwn n K` with the extra bullet `by left`. Manifest: one entry for the merged rule.
**Not done:** the borrow liveness as `α` alive (decision 5 of the survey recommends no: stronger
at inner positions).

## Share merge

**Done** (derivable merge; vos+vok clean). place_share_comp.v: new `shr_comp_val r x y` (`match
syn_kind 𝔅 with MKThin => prfn_sval r y | _ => y = x end`: a shared value at a thin place, the
value at a fat place), new inductive `lty_scomp E L α K lt` with the three old premise sets as
constructors (`scomp_sized`: `Sized 𝔅`, `lty_leafb lt = false`, `lty_is_cpd lt`, `lty_ushrin lt`,
`lty_shr_bor_ok E L α lt`; `scomp_slice`: `pctx_falign K`, `pctx_hnsl K`, `lty_sshape lt`,
`syn_nozcell 𝔅`, `lty_shrok E L α lt`; `scomp_tstruct`: `pctx_falign K`, `pctx_hnsl K`,
`lty_shrok E L α (GStructLty SL true (lb h++ +[lt]))`), and the rule
`type_share_place_comp_instr` (premises `lty_scomp E L α K lt`, `α ⊑ pctx_blft K`,
`lctx_lft_alive E L (pctx_alv K lt ⊓ α)`; program `skips (lty_scnt lt) (&ˢ (pctx_vptr K p))`;
post `∀ y, shr_comp_val (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) (pctx_get K x.1) y →
post -[(pctx_vloc K (lty_size lt) x.1, y); x]`). **Deleted:** `type_share_place_ucomp_instr`,
`type_share_place_fcomp_instr`, `type_share_place_tcomp_instr`. Each is derivable: its premises
give the constructor, and the merged post is the old one (thin: `prfn_sval`, the same; fat:
`y = x`, the exact post, by `typed_instr_tr_impl`). The post is split by `syn_kind` rather than
a uniform `prfn_sval` because `prfn_sval r x` need not hold at a fat place (prophetic leaves:
`prfn_sval (inl (PlaceProph …)) y` is false), so the exact fat rules would not follow from a
`prfn_sval` post. Manifest: `print lty_scomp`, `print shr_comp_val` in "Side conditions",
`check type_share_place_comp_instr` in "Share and borrow"; the `!assumptions` comments name the
new rule. Examples: compound_box_union.v, compound_share.v, union_pool.v (`[apply (@scomp_sized _ _ _ _ _ _ _ HS);
…]`, and `rewrite /shr_comp_val (syn_kind_sized _ HS) in Hy` in the post proofs), compound_fat.v (`typed_instr_tr_impl` and `scomp_slice`/`scomp_tstruct`;
the example statements are unchanged).

## Decisions

- No item was skipped as a non-weakening. Order: the share merge was done before P2 (it is
  independent of P2 and leaves P2 one share rule to restate instead of three).
- **P2b (orchestrator decision, 2026-12-09):** part of the user-approved P2; done (P2
  section): the access results export `pctx_uincl K lt`, the statements use `pctx_alft K` in
  place of `pctx_alv K lt` (and of `pctx_ulft K lt` in liveness premises). Every premise change
  is a weakening; no rule kept an old premise.
- **P2′ scope (orchestrator decision, 2026-12-09):** only `type_case_oplace` and
  `type_case_oplace_sumany` were owned-path rules with a general counterpart; deleted. The `POwn
  n K` instance rules (`type_(un)fold_oplace_*`, `type_change_oplace_shr_instr`,
  `type_union_invalidate*_oplace_instr`, `type_case_oplace_pshr`) are KEPT.
- **Compound unblock merge:** the owned/deep condition is a disjunction (`pctx_owned K ∨ …`),
  not `pctx_ulfts K ≠ [] → …` (see the P10 section).
- P9: the borrow/share projection premises listed as "Not changed (N)" in its section stay
  (counterexample: an index of an array of length 0).

## Statement changes (interface.md, vs memory-model 44e1c2d6)

Regenerated after the full `.vo` build of 6c093be8 (statement-level comparison of the ```coq```
blocks: `~/vb-scratch/iface_stmt_diff.py OLD.md NEW.md`). The exact premise changes
are listed in the item sections above.
- **Removed (5):** `type_open_vplace_uniq_instr`, `type_close_vplace_uniq_instr` (P10, merged into
  `type_open/close_vplace_instr`); `type_share_place_ucomp_instr`, `type_share_place_fcomp_instr`,
  `type_share_place_tcomp_instr` (share merge).
- **Added (4):** `lty_blk_ok` (P3); `lty_scomp`, `shr_comp_val`, `type_share_place_comp_instr`
  (share merge).
- **Changed (60):**
  - P1 (`⊓ ty_lft (lty_fold …)` dropped from the liveness premise): `proj_unf` (constructors),
    `type_(un)fold_vplace_struct/array/asslice/own_any/shr/shr_union/tstruct/union_instr`,
    `type_fold_vplace_sum_deep_instr`, `type_fold_vplace_sumany_instr`,
    `type_(un)fold_vplace_uniq_instr`, `type_unfold_vplace_uniq_slice_instr`,
    `type_uniq_tstruct_tail_to_slice_instr`, `type_uniq_tstruct_slice_to_tail_instr`,
    `type_union_invalidate(_leaf/_node)_vplace_instr`, `type_write_union_empty_instr`,
    `type_sum_sumany_vplace_instr`, `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`,
    `type_case_vplace_sumany_deep`, `type_vplace_asslice_split_path_instr`,
    `type_vplace_asslice_subslice_to_asarray_instr`, `type_vplace_asslice_asarray_to_subslice_instr`
    (also P5: `pctx_ulft` → `pctx_alv`), `type_vplace_slice_split_path_instr` (also P3);
  - P1 + P3 + P6: `type_change_opened_vplace_instr`; P1 + P6: `type_change_vplace_shr_gen_instr`,
    `type_change_vplace_shr_ctx_instr`, `type_change_vplace_own_fat_instr`;
  - P1 + P3 + P10: `type_open_vplace_instr`, `type_close_vplace_instr`;
  - P1 + P3: `type_shrblk_(un)fold_struct/array_instr`;
  - P4 (`Closed []` dropped): `type_read_proj_instr`, `type_write_proj_instr`,
    `type_share_proj_instr`, `type_read/share_proj_ushrblk(_exact)_instr`;
    P4 + P9: `type_borrow_proj_instr`, `type_borrow_proj_root_instr`;
  - P5: `type_vplace_slice_to_uniq_instr`, `unblock_tctx_vplace_comp_deep`;
  - P6 (receipt `=` → `≤`): `tctx_oplace_change_fhole`, `tctx_shr_to_view`,
    `tctx_vplace_shr_change_gen`.
All changes are weakenings of premises, except the approved shape changes (P1: the conversion
definitions; P10: the open/close side condition) and the share merge (derivable).


**This session (after 6c093be8, regenerated after the full build of the final HEAD):**
- **Removed (4):** `type_case_oplace`, `type_case_oplace_sumany` (P2′, derived from
  `type_case_vplace_deep`/`type_case_vplace_sumany_deep` at `POwn n K`);
  `unblock_tctx_oplace_comp`, `unblock_tctx_vplace_comp_deep` (P10, merged; `Local Lemma`s now).
- **Added (3):** `unblock_tctx_vplace_comp` (P10); `pctx_fopen`, `pctx_vstart` (printed in
  "Side conditions", used by `pctx_alv`).
- **Changed (1):** `pctx_alv` (P2): at `PUniq κ K` now `(match pctx_fopen K with Some _ => static |
  None => κ end) ⊓ (if pctx_vstart K then ty_lft (lty_fold (pctx_plug K lt)) else static) ⊓
  pctx_alv K lt` (was `ty_lft (lty_fold (UniqLty (pctx_plug K lt) κ)) ⊓ pctx_alv K lt`), and
  `PConcatR`, `PAsSlice`, `POpened`, `PAsArray` pass through (were `ty_lft (lty_fold (pctx_plug K
  lt)) ⊓ pctx_alv K lt`). Every rule with a `pctx_alv` premise (unchanged text) is weakened by it:
  the fold/unfold/change/open/close/slice/union/sum rules, read/write/share/borrow, the case rules,
  `proj_unf`, the unblock rules (`pctx_ulft`, internal, the same at no view).

**P2b (after 79c7202c; regenerated after the full `.vo` build of the final HEAD; vs memory-model
44e1c2d6 in total: 10 removed, 7 added, 74 changed):**
- **Removed (2):** `pctx_alv` (replaced by `pctx_alft`), `pctx_vstart` (no longer printed: not
  part of `pctx_alft`; still a helper in pctx_acc.v).
- **Added (1):** `pctx_alft`.
- **Changed (70):** every statement with a liveness premise on the access lifetime:
  `lctx_lft_alive E L (pctx_alv K lt …)` became `lctx_lft_alive E L (pctx_alft K …)` (and
  `pctx_ulft K lt` → `pctx_alft K` in `proj_unf`, `proj_rd`): `proj_rd`, `proj_unf`,
  `type_borrow_place_instr`, `type_borrow_proj_instr`, `type_case_vplace_deep`,
  `type_case_vplace_pshr`, `type_case_vplace_res_view(_sumany)`, `type_case_vplace_sumany_deep`,
  `type_change_opened_vplace_instr`, `type_change_vplace_own_fat_instr`,
  `type_change_vplace_shr_ctx/gen_instr`, `type_open/close_vplace_instr`,
  `type_(un)fold_vplace_array/asslice/own_any/shr/shr_union/struct/tstruct/union/uniq_instr`,
  `type_fold_vplace_sum_deep_instr`, `type_fold_vplace_sumany_instr`,
  `type_unfold_vplace_uniq_slice_instr`, `type_memcpy_copy/move_place_instr`,
  `type_read_place_instr`, `type_read/share_proj_ushrblk(_exact)_instr`,
  `type_share_place_comp_instr`, `type_share_place_instr`, `type_share_proj_instr`,
  `type_shrblk_(un)fold_array/struct_instr`, `type_sum_sumany_vplace_instr`,
  `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`, `type_two_phase_borrow_place_instr`,
  `type_union_invalidate(_leaf/_node)_vplace_instr`, `type_uniq_tstruct_slice_to_tail_instr`,
  `type_uniq_tstruct_tail_to_slice_instr`, `type_vplace_asslice_asarray_to_subslice_instr`,
  `type_vplace_asslice_split_path_instr`, `type_vplace_asslice_subslice_to_asarray_instr`,
  `type_vplace_slice_split_path_instr`, `type_write_place_instr`, `type_write_proj_instr`,
  `type_write_union_empty_instr`, `type_write_union_field_instr`, `unblock_tctx_vplace_comp`,
  `unblock_tctx_vplace_rsv_deep`, `unblock_tctx_vplace_shr_deep`. All weakenings (P2 section).


## Next steps

State: HEAD on `side-conds` (pushed to `share`; not merged). Done: P1–P7, P9, P10 (both merges),
P2′ (two case rules), the share merge, P2 (P2a and P2b). P2b checked with `make -j16 vos && make
-k -j16 vok`, then the unused items (`pctx_ulft_eq`, `pctx_ulft_olft`, `pctx_uincl_eq`,
`pctx_alft_uincl_fold_l`) deleted and the full `make clean && make -j16` clean (no `Admitted`);
`make interface`, `make interface-axioms` (accepted axioms only: `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`) regenerated; `tools/unused_items.py`:
only `pctx_wty_moved_strong` (kept).
1. Merge into memory-model (one merge, after review).
2. Tooling in ~/vb-scratch: `drop_bullets.py` (removes positional bullets of named
   lemmas; `p3_drop.py`, `p9_drop.py` are tables for it), `p10_examples.py`, `wrap_nrc.py`/
   `iter_nrc.sh` (P6), `iface_stmt_diff.py` (statement diff of two interface.md files), `p2b/`.
3. Builds: a vok round after a change in place_puniq.v takes about 25 min; a full build about
   1h45 at -j16. `make src/…/FILE.vok` (one target) checks one file. For goals without `.vo`
   files: a copy of `coq-goals` with `coqc -vos` (`/tmp/coq-goals-vos`, `REPO=` the worktree)
   loads the `.vos` files; proofs ending in `Qed` are skipped there, so test with `Defined`.
