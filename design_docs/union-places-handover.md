# Union places (UnionLty) implementation: handover

Branch `union-places` (worktree `~/verus-belt-union3`), from `memory-model`
at `f3733d84`. Plan: `design_docs/union-places.md` (revision 2, from `union-places-design`
`9ec47bd7`). Workflow: `verus-belt-tools/AGENT-WORKFLOW.md`. Stage gate: `make -j16 vos && make -j16 vok`.

## Status

| stage | state |
|---|---|
| S1 definitions | lstate, byte layer, ltype.v, lpath.v done (no holes) |
| S2 laws | bown_obs.v, bmask_plug.v, pctx_tree.v, pctx_retype.v, lty_wf.v, pctx_acc.v, vplace.v, place_ghost.v, place_own.v, place_shr.v, reserved_uniq.v, place_resolve.v, place_puniq.v, place_two_phase.v, place_sum.v, lty_forget.v, place_sum_any.v, place_deep.v, place_write.v, place_pshr.v, place_res.v, place_res_view.v, place_res_rslv.v, place_forget.v, place_res_ops.v, place_read.v, drop_flag.v, maybe_moved.v, place_memcpy.v, place_share.v, place_slice.v, place_slice_uniq.v, slice_uniq_place.v, slice_own_place.v, tstruct_place.v, place_root.v, place_share_comp.v, place_fat.v, place_opened.v, place_shrblk_conv.v, place_proj_base.v, place_proj_cases.v, place_proj.v, then tstruct_fields.v … soundness.v (all library files after place_union.v except place_proj_rules.v) build without holes (`.vo`, one file at a time); place_proj_rules.v done (decision 41); next: S5a, then S4 examples / manifest, full `vos`+`vok` gate |
| S3 rules | place_union.v done (decisions 37, 39): U, F, U-6, view unfold/fold, (I), (IL), (W0); (V) not done (recorded in 39) |
| S5a pool mode (owned) | pool node and its ripple done (decision 42); rules done in the new file place_union_pool.v (decisions 43-44); D14 skipped (decision 45) |
| S4 examples, manifest | examples ported and new examples added (decisions 46-48); manifest union section rewritten; unused items deleted (decision 49); gate, full build, interface, axioms green (decision 50); open: decision 48 (a) analysed in decision 51 (sound; needs a user decision, not implemented) |
| S5b pool below &uniq | deferrable |

S1 alone cannot pass `vok` (the laws of S2 break with the new node); the first green point is
S1+S2. Commits before it are marked WIP.

S1 status (items 1-3 of the work plan): `lstate.v`, the byte layer (`bytes_layout.v`,
`pbrel_nodes.v`, `union.v`; `bytes_exact.v`, `bytes_comb.v`, `union_val.v` needed no change)
and `ltype.v` build, `ltype.v` without `Admitted`/`admit` (the last hole, decision 14, is
closed). Files after `ltype.v` (`lpath.v`, …) are broken (expected).

S1 status (item 4): `lpath.v` builds without `Admitted`/`admit` (`place_expr.v` needed no
change; `union.v`: comment of `union_get` only). Files after `lpath.v` (`bown_obs.v`, …) are
broken (expected).

S2 status (work-plan item 5): `bown_obs.v`, `bmask_plug.v`, `pctx_tree.v` and `pctx_retype.v`
build without `Admitted`/`admit` (`pctx_retype.v`: induction patterns only; its contexts have no
unions, `pctx_no_sum`). `lty_wf.v` and `pctx_acc.v` build without `Admitted`/`admit` (decisions
21-22). Next: the place files in `_CoqProject` order (place_own.v, …; `place_union.v` rewritten in
S3), see the notes of decision 22.

## Implementation decisions (refinements of the design doc)

Recorded here as they are taken; the final list goes into the deviations section of the
design doc.

1. **Syntax.** `UnionLty UL tyl (ushr: bool) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)`;
   `PUnionF UL tyl (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) i w K`, plugging
   `UnionLty UL tyl false (hlist_set (hmap (λ _, option_map OfTy) os) i (Some (pctx_plug K lt)))`.
2. **Folded type.** `uftys tyl fos := hzip_with (λ _ o ty, default ty o) fos (hlist_to_plist tyl)`;
   `lty_fold (UnionLty UL tyl b lts) = union_ty UL (uftys tyl (option_map lty_fold <$> lts))`.
3. **Pattern.** `PatSum (PatStruct ps)` with `ps !! j = lty_pat lt_j` (`PatLeaf` for `None`),
   as `SumAnyLty`.
4. **Refinement.** `unionₛ _ 𝔅l => list (list fbyte) * plist (λ 𝔅, option (prfn 𝔅)) 𝔅l`.
   `lty_rfn (UnionLty …) x` is `inr (x.1, entries)` when the pattern of `x.2` (`Some`/`None`)
   is that of `lts` (child `j` at path `fcode j ++ q`), else `prfn_dummy x`.
   `prfn_uchunks`: the chunks overlaid with the masks of all `Some` children in order
   (`uover` with an all-`None` mask is the identity); `prfn_bmask`: the children's masks merged
   "`Some` wins" (`bmask_merge`), equal to `bmask_at` of the one child when the others have
   all-`None` masks.
5. **Roles of the children** (node interpretation): a `Some` child is *passive* iff it is an
   `OfTy ty` leaf at pattern `PatLeaf`; any other `Some` child is a *byte owner*. The node is
   `False` with two byte owners; with none it is the leaf of the folded union type at the value
   `(rc, entries)` (all entries `PlaceIn`) — so (U)/(F) are identities; with one byte owner `i`
   it is the old focus node at `i` (rest, field pins, child) and the passive children
   (`uent_ok rc j y ∗ ▷^m ty_gho_own y`).
6. **`uent_ok rc j y := is_Some (syn_fval (rc, ponly j (Some y)))`** (single-entry validity).
   Passive siblings of a byte owner are allowed only for cell-free unions (see 7), where union
   validity is the conjunction of the single-entry validities and the fancy value is
   `FVUnion rc []` whatever the entries.
7. **Cells and passive siblings.** A context step `PUnionF … os i …` with a `Some` sibling
   requires `NoCellL 𝔄l` (in `pctx_swf`; class instances). Without siblings it is today's step
   (cells allowed in the field). Pool mode handles cells.
8. **Views.** Same three cases as the owned node: no byte owner → the view of the folded leaf;
   one byte owner `i` → rest guard, view of `i`, views of the other `Some` children (their
   `OfTy` views at their offsets); two → `False`. (The design doc's "no focus restriction in
   views" is not needed by any planned rule; the multi-field view unfold produces leaves.)
9. **Closers with passive siblings.** The accessor's closer at a `PUnionF` step with passive
   siblings needs `ob = None ∧ hole_same` (same bytes and masks); with no siblings it is today's
   closer. Writes/&mut/memcpy get this through `PctxUExcl K`.
10. **Pool mode** (`ushr = true`): interpreted as `False` until S5a. It is not a compound place
    for now: `lty_cpdb (UnionLty _ _ b _) = negb b`, `lty_is_cpd … = (b = false)` (otherwise
    `ltype_own_uniq_cpd` fails, `False` vs a `cpd_own` body); revisit in S5a.
11. **Byte layer (S1 item 2).** Offset maps on `plist`s of options in `bytes_layout.v`:
    `popt_map_offset` (`Some a ↦ Some (f o a)`), `popt_all_offset` (conjunction over the `Some`
    entries), `popt_zip_offset` (`Some a, v ↦ f o a <$> v`; `None, v ↦ v`). The chunks of
    `prfn_den_bt`/`prfn_bt_val`/`prfn_bexact` at an unfolded union are
    `union_bchunks UL rc rs bs` (`popt_fold_offset` of `union_merge_at` of each valid field's slice
    of `bs`, from `rc`; `union_bchunks_ponly`). `prfn_sval` at a union: same chunks, every
    entry both `None` or both `Some` and related. `prfn_bexact_union_fill`'s statement now has
    `ponly i (Some r)` for `pinj i r`; the other `prfn_union` lemmas kept their statements.
    Deleted: `psum_ponly_offset`, `psum_osz`, `psum_ponly_zip_offset` (+ lemmas), `prfn_rsv_union'`
    (union.v; its only user, lpath.v, should use `prfn_rsv_union`, now an `↔`).
12. **ltype.v syntax.** `UnionLty UL tyl ushr lts` at the position of `UnionFieldLty` (the case
    numbers of `lty_ind'` are unchanged; the case is `HForall (λ _ ol, ∀ lt, ol = Some lt → P _ lt)
    lts`). `lty_core` sets `ushr := false`; `lty_rshape = RSAny`; `lty_otoks` = keys of the
    `Some` children at `pat_nth (pat_sum p) j` (`ultys_otoks`, `lty_otoks_union`);
    `lty_feq`/`lty_no_opened`/`lty_uok`/`lty_uniq_bor_ok`: conjunction over the `Some` children
    (at `uk_in k` for the last two); `lty_uknode UIn/URoot = True`; `lty_vin`: same `Some`
    pattern as `lts`, `lty_vin` of each child at its entry. `uftys` is defined before
    `Section lty` (`uftys_hlookup`).
13. **Nodes.** As drafted (`uent_ok` = the entry is cell-free and `(rc, ponly j (Some y))` has a
    fancy value): `uchild`, `urole`, `lty_pgho m lt` (the passive ghost part, `Some` only for
    `OfTy`), `upassive`, `union_focus`, `union_lbnode`, `union_lnode := ∃ tπ, union_lbnode`. The
    leaf is `bleaf (leaf_bown false m (lty_fold (UnionLty …)) PatLeaf)` (`m = 0` in `Uniq`).
    Views: `view_union κ UL leaf cs p` with children `option (bool * view)` (the flag is
    `lty_ofty lt`, roles `uvrole`, children `uvchild`), leaf `view_leaf κ m (lty_fold …) PatLeaf`;
    all `Some` children (passive ones included) have their views at their offsets in the focus
    case. Generic lemmas: `upat_p_eq`, `uchild_le` + `union_lbnode_mono` (+ `uchildren_le`,
    `uchild_le_pgho`, `upassive_mono`), `union_lbnode_otoks` (the outer tokens are those of
    the byte owner), `ultys_otoks_zero`/`_only`, `union_bchunks_self`, `ponly_of_nosibs`.
    Deleted: `union_node`, `union_bnode`, old `view_union`, `ufield_ok`, `ufield_ok_union`,
    `union_node_bown`, `union_bnode_union`, `union_bnode_inv` (replaced by
    `union_lbnode_inv`). Kept: `ufield_pin`, `umark_ok`, `urest_ok`, `union_rest*`.
14. **Unblocking a byte owner with passive siblings** (`owned_bytes_unblock`, union case,
    `usibs rs i`). Problem: after unblocking the byte owner, its frozen bytes `fp` are known
    outside the guarded update, but `union_merge rc i fp = rc` (needed for the validity of the
    passive entries at the chunks `union_fchunks (b1 ++ fp ++ b2)`) only follows from the
    child's equalizer (`▷ prfn_beqz`, inside the update). Options considered: (a)/(d) a pure
    clause in the unblock lemma "all-`None` mask ⇒ the unblocked bytes are the constant tree
    bytes" — **false** at a `UniqBlocked`/`RsvBlocked` leaf with a `PlaceIn` refinement (mask
    all `None`, byte state constant by `place_rfn_bdep`, but the inheritance relates its bytes
    `fbs` to the byte state only by `▷ (bπ :== λ _, fbs)` inside the update); (b) forbid passive
    siblings in `lty_uok`; (c) change the folded value. **Resolution** (no statement change of
    the unblock lemmas): a classical case split on `union_merge rc i fp = rc` before the update.
    If it holds, the folded value is `(rc, pset xs i (Some y'))` (the passive entries `xs` read
    from `rs` by `prfn_in_val`), valid by `syn_fval_union_nocell` (a union whose `Some` entries
    are cell-free has a fancy value iff each entry alone has one), ghost part by
    `union_ty_own_laterN_pset`, equalizer from that of the byte owner (`union_bchunks_self`).
    If it does not, the value keeps only the byte owner (`(cs, ponly i (Some y'))`) and the
    equalizer is vacuous: under the child's equalization `bt_bytes (tπ' π) = fp`, and
    `union_merge rc i (bt_bytes (tπ' π)) = prfn_uchunks rc rs π = rc` (all masks `None`). This
    needs the byte owner cell-free: `union_focus`'s sibling clause is now
    `usibs rs i → syn_nocell (𝔅l !!ₗ i) ∧ ∀ π, prfn_bmask r' … π = replicate … None`
    (producers have `NoCellL 𝔄l` from `pctx_swf`, decision 7). New lemmas in `ltype.v` (before
    `ltype_owned_bytes_unblock_gen`): `plist_eq_lookup`, `pset_lookup_ne`,
    `popt_map_offset_lookup`, `popt_fold_offset_fin_ind'`, `ucell_go_nocell`,
    `union_fval_nocell_entries`, `syn_fval_union_nocell`, `union_ty_own_laterN_all`,
    `union_ty_own_laterN_pset`, `oprop_laterN_mono`, `prfn_in_val`, `lty_pgho_Some`,
    `prfn_den_bt_union_inr`.

15. **lpath.v (work-plan item 4).** Helpers (before `Inductive pctx`):
    `uofty os := hmap (λ _ o, match o with Some ty => Some (OfTy ty) | None => None end) os`
    (the plug is `UnionLty UL tyl false (hlist_set (uofty os) i (Some (pctx_plug K lt)))`;
    the `match` spelling is that of `ltype.v`'s `hmap`s), `uf_pat os i := <[i:=true]>
    (hcmap (λ _ o, bool_decide (is_Some o)) os)` (the pattern of a value at the step;
    `uf_pat_plug`, `uf_pat_spec`, `uf_pat_lookup`, `uf_pat_nosibs`), `unosibs os i: bool`
    (no valid sibling, by computation; `unosibs_spec`), `uf_swf os i := (∀ j, j ≠ i → os +!! j
    = None) ∨ NoCellL 𝔄l`. Generic: `hcmap_hlist_set`, `hmap_hlist_set`,
    `hlookup_hlist_set_ne`, `uftys_hlist_set`, `foldr_and_hlist_set`, `uchildren_impl`,
    `upat_p_ext`, `upat_p_union_put`, `pset_pset`, `uin_entries_lookup`, `uin_entries_pset`,
    `prfn_rsv_union_all` (↔ over the `Some` entries), `popt_fold_offset_ext`,
    `prfn_den_union_dep`.
    - `lty_rfn (UnionLty _ _ _ lts) x ζm q = if decide (upat_p x.2 = hcmap (λ _ ol, bool_decide
      (is_Some ol)) lts) then inr (x.1, uentries_rfn lts ζm q x.2) else prfn_dummy x`
      (`lty_rfn_union`; `uentries_rfn_lookup`: entry `j` is `lty_rfn lt y ζm (fcode j ++ q)`
      when child and entry are `Some`, else `None`; built by `urfn_entries` over `hmap` of
      the children for the guard checker).
    - `pctx_path (PUnionF … i …) q = pctx_path K (fcode i ++ q)`; `pctx_pat = PatSum (PatStruct
      (<[i:=pctx_pat K p]> (replicate (length 𝔄l) PatLeaf)))`.
    - `pctx_rfn (PUnionF … os i w K) x ζm q r = if decide (upat_p x.2 = uf_pat os i) then inr
      (x.1, pset (uin_entries x.2) i (Some (pctx_rfn K (union_get i x w) ζm (fcode i ++ q) r)))
      else prfn_dummy x` (`union_get` instead of a match on `x.2 -!! i`; `pctx_rfn_union`
      rewrites it given `x.2 -!! i = Some y`).
    - `pctx_in`: `upat_p x.2 = uf_pat os i ∧ uf_swf os i ∧ match x.2 -!! i with Some y =>
      pctx_in K y | None => False end`. **`uf_swf` is in `pctx_in`** (as `pctx_sstep`/
      `lty_pshape` are for `PConcatL`), so that `pctx_in_swf` holds; `pctx_swf`: `uf_swf os i ∧
      pctx_swf K` (decision 7). `PctxSwf` instances `pctx_swf_union_nosibs` (premise `unosibs
      os i = true`, solved by `Hint Extern … reflexivity`) and `pctx_swf_union_nocell`
      (`NoCellL 𝔄l`); the lemma `pctx_swf_union` takes `uf_swf`.
    - Frame: `pctx_ogown … (PUnionF UL tyl os i w K) x ζm q d g tid l = ⌜upat_p x.2 = uf_pat
      os i ∧ uf_swf os i⌝ ∗ ([∗ list] j ∈ fin_enum (length 𝔄l), ufpassive UL os i m x d g tid
      j) ∗ union_rest UL 𝔄l i x.1 l ∗ pctx_ogown o false false K n pm m (union_get i x w) ζm
      (fcode i ++ q) d g tid (l +ₗ union_offset UL 𝔄l i)`, with `ufpassive … j := if decide (j =
      i) then True else match os +!! j with Some u => ∃ y, ⌜x.2 -!! j = Some y⌝ ∗ ⌜uent_ok UL
      𝔄l x.1 j y⌝ ∗ ▷^m ty_gho_own u y d g tid | None => True end` (mirrors `upassive` with
      `lty_pgho m (OfTy u)`, `rs -!! j = Some (inl (PlaceIn y))` ↔ `x.2 -!! j = Some y` under
      `lty_rfn`). `uf_swf` is in the frame for `pctx_own_in`; the split law's direction
      node → frame needs it from `PctxSwf`.
    - `pctx_bset`/`pctx_get`/`pctx_set`/`pctx_hole_offset`/`pctx_thin_ptr`/`pctx_place`/… unchanged;
      `pctx_hinv` already `false`; `pctx_nrc` passes through; `lty_num_receipts (UnionLty …)`
      = `hsum` over the `Some` children (`uofty_receipts`); `lty_blk_plain (UnionLty …)` = all
      `Some` children.
    - `pctx_uexcl`/`PctxUExcl` (design §3.3, after `pctx_app`): `PUnionF _ _ os i _ K ↦
      (pctx_hasptr K || unosibs os i) && pctx_uexcl K`, other steps pass through; `Hint Extern
      0 (PctxUExcl _) => exact I`. Lemmas: `pctx_uexcl_hole` (instance), `pctx_hasptr_app`,
      `pctx_uexcl_app` (`= (pctx_hasptr K2 || pctx_uexcl K1) && pctx_uexcl K2`),
      `pctx_uexcl_app_intro`, `pctx_uexcl_app_ptr`, `pctx_uexcl_app_l/_r`, `pctx_uexcl_union`
      (↔), `pctx_uexcl_union_nosibs`. L4 bytes law: `pctx_bset_union_nosibs` (no siblings and
      the pattern ⇒ `pctx_bset (PUnionF …) (pctx_set … x y) o fb = (merged chunks, ponly i
      (Some …))`).
    - `lpath.v` now imports `stdpp.finite` (`fin_enum`).

    **Statement changes for downstream** (all internal): `lty_rfn_union` (new form);
    `pctx_swf_union` is a lemma with a `uf_swf` premise (the instances are the two above);
    `pctx_in`/`pctx_ogown` at the union step have the extra conjuncts (destruct patterns
    `(Hp & Hw & Hin)` and `"([%Hp %Hw] & P & R & A)"`); `pctx_expr_union` and the `PctxNoShr`/
    `PctxOwnedPath`/`PctxSized` instances take `os`.

    **Notes for the next steps.** Proofs that destructed `x.2 -!! i` in goals produced by
    `urfn_entries_lookup`/`uin_entries_lookup` can fail to abstract all occurrences (two
    convertible but syntactically different plist families); `rewrite Hy` with `Hy: x.2 -!! i =
    Some y` (from `uf_pat_lookup`) rewrites all of them, `case_match` works on the goal.
    `apply upat_p_eq in H` fails (unification); use `proj1 (upat_p_eq _ _) H`. The split law
    (`pctx_tree.v`/`pctx_acc.v`) will need: `upat_p_eq` with `uofty`, `hlookup_hlist_set(_ne)`,
    `uofty_hlookup`, `uf_pat_spec`, `pset_lookup(_ne)`, `uin_entries_lookup`, and the
    `fin_enum` big-sep of `ufpassive` vs `upassive` over `hmap (… lty_pgho m …) (hlist_set
    (uofty os) i (Some lt))` (equal pointwise for `j ≠ i`; `True` at `i` when the hole is not
    `OfTy`, `upassive i` when it is — the `OfTy` hole case of §2.4).

16. **`lty_rok` at `UnionLty`** (bown_obs.v): `∀ j`, a `Some lt` child with a `Some r'` entry
    has `lty_rok lt (pat_nth (pat_sum p) j) r'` (`lty_rok_union`, an `↔`); built through `hmap`
    of the children for the guard checker. `lty_rok_rfn`/`lty_rok_plug` (siblings are `OfTy`
    leaves at `inl (PlaceIn _)`, `lty_rok_in`).
17. **Byte laws at the node** (bown_obs.v). `union_lbnode_cases` (generic in the children
    `F`): `r = inr (rc, rs)` and either the leaf (`rs = uin_entries xs`, leaf at `(rc, xs)`) or
    the byte owner `i` (child `lt`, `r'`, `b1 b2 tπ'`, all pins of `union_focus` as one pure
    conjunction, and the passive facts `∀ j ≠ i, rs -!! j = Some rj → ∃ y, rj = inl (PlaceIn
    y) ∧ uent_ok rc j y`; the ghost parts are dropped). With passive siblings the chunks are
    those of the bytes: `prfn_uchunks rc rs = rc` (`union_focus_uchunks`), so `rc =
    union_fchunks bs` by `urest_ok`; a passive entry is related to its field's bytes by
    `uent_ok_pbrel` (plain bytes: `frepr` of `FVUnion _ []`, then `pbrel_repr`). Without
    siblings `rs = ponly i (Some r')` and the old proofs apply. Helpers: `prfn_uchunks_uin`,
    `prfn_den_bt_union_uin`, `fbs_plain_mid`, `popt_all_offset_intro`.
18. **Masks** (bmask_plug.v): `prfn_bmask_union` keeps its statement (`bmask_merge_none`:
    merging into an all-`None` mask is inserting); `prfn_bmask_unionp` is the mask of
    `inr (rc, pset (uin_entries xs) i (Some r))` (the refinement of `pctx_rfn (PUnionF …)`),
    by `popt_fold_offset_only`/`popt_fold_offset_id` (passive entries merge all-`None` masks,
    `bmask_merge_nones`). `pctx_hfits` at `PUnionF` uses the path `fcode i ++ q`.

19. **Frame at byte trees** (`pctx_obgown`, pctx_tree.v) at `PUnionF UL tyl os i w K`:
    `⌜upat_p x.2 = uf_pat os i ∧ uf_swf os i⌝ ∗ ([∗ list] j ∈ fin_enum _, ufpassive UL os i m x
    d g tid j) ∗ match x.2 -!! i with Some y => ∃ b1 b2 tπ', (tree, `urest_ok`, `ufield_pin` at
    `pctx_rfn K y ζm (fcode i ++ q) r`, `umark_ok`, length, `pctx_mplug`, and `unosibs os i =
    false → syn_nocell (𝔄l !!ₗ i) ∧ ∀ π, prfn_bmask (pctx_rfn K y …) _ π = replicate _ None`) ∗
    union_rest_at ∗ pctx_obgown K … | None => False end` (destruct pattern `"([%Hp %Hw] & P &
    Fr)"`, then `"(%b1 & %b2 & %tπ' & %Htπ & %Hu & %Hpin & %Hmk & %Hlf & %Hmp & %Hsib & Rest &
    Fr)"`). The split law is factored into two K-free lemmas, `union_fstep_close` and
    `union_fstep_open` (child `C`, pattern `P`, refinement `r'`, generic): the role of the child
    decides the case. A byte-owner child is the `union_focus` case (pin by
    `prfn_uchunks_unionp`: the chunks of `pset (uin_entries xs) i (Some r)` are `uover … (prfn_bmask
    r …)`); a passive child (`lty_pgho m C = Some _` and `P = PatLeaf`, so `C = OfTy u` and, by
    `prfn_lshape`, `r' = inl (PlaceIn y')`) is the leaf of the folded union: close by
    `bytes_frz_union_fold_exact` + `syn_fval_union_nocell` (value `(x.1, pset x.2 i (Some y'))`,
    chunks `x.1` by `urest_ok` and the pin) + `union_ty_own_laterN_pset`; open by
    `bytes_frz_union_split_exact'` + `syn_fval_union_nocell_uent` (new: the entries of a valid
    union of cell-free entries are valid alone, from `union_fval_nocell_single`) +
    `union_ty_own_laterN_split` (new). No `K = PHole` case analysis is needed: the main
    inductions apply the step lemmas to `C = pctx_plug K lt`. New helpers in pctx_tree.v:
    `nocelll_lookup`, `ucell_go_some`, `union_fval_nocell_single`, `syn_fval_union_nocell_uent`,
    `prfn_uchunks_unionp`, `pctx_in_region_hasptr`, `union_ty_own_laterN_split`,
    `bytes_frz_fval_eq`, `ufpassive_change`, `ufpassive_depth_mono`, `pat_nth_ufield`,
    `upat_p_ufield`, `upat_p_ufield_children`, `usibs_ufield`. Deleted: the old `PUnion`
    cases (`union_bnode_union` uses).
20. **Statement changes in pctx_tree.v (internal).** `pctx_obgown_ochange` takes `PctxUExcl K`
    (first premise): at a union step in the region a byte change keeps no passive field valid;
    below a pointer (`pctx_hasptr K`) the chunks and masks are unchanged (`pctx_in_region_hasptr`,
    `prfn_bmask_noreg`). `pctx_obgown_change` takes a new premise `hole_ucond K ob r r' tπh tπh'
    := PctxUExcl K ∨ ob = None ∧ hole_same r r' tπh tπh'` (after `hole_cond`; `hole_ucond_same`
    for the trivial change). `pctx_obgown_change_same` needs no new premise (same masks:
    `pctx_mplug_same`). All other statements are unchanged. **Callers to update** (next steps):
    `pctx_gclose_frame` and `vroot_bframe_change` (pctx_acc.v) take `hole_ucond` too; their
    callers are the closers (`pctx_gcloser`, `hole_ok` at `Owned`) and the place files
    (place_own.v, place_fat.v, place_union.v, place_sum*.v, place_res*.v, uniq_drop.v). Plan
    (decision 9): writes/memcpy/`&mut` supply `left` from `PctxUExcl K` (their premise), reads,
    moves and shares supply `right` (same bytes, same masks: `hole_ucond_same` when `r' = r`);
    for the generic closer, add `hole_ucond K ob r r' tπh tπh'` to the closer's premises in
    `Owned` mode (next to `hole_ok`).

21. **lty_wf.v.** `lty_wfg (UnionLty …)`: `((ults_nsome lts <=? 1) = true ∨ NoCellL 𝔅l) ∧`
    the conjunction over the `Some` children at `wpos_child s (uk_in (wp_uk s))` (`ults_nsome`:
    number of `Some` children; the first conjunct gives `uf_swf` for `pctx_swf_of_wfg`, decision 7;
    `solve_lty_wf` proves it by computation or by `NoCellL` instances). `lty_shrinb u (UnionLty …)`
    = `u = true ∧` every `Some` child `j` has `syn_nozcell` and `lty_shrinb u` (still not exact,
    `u = false` is S4); `lty_nouq`: all `Some` children. `lty_wfg_unfold_union` is restated for
    `UnionLty UL tyl b lts` with leaf children (premises: the `ults_nsome`/`NoCellL` disjunction and
    `HForall (λ _ ol, ∀ lt, ol = Some lt → lty_ileafb lt = true) lts`); its callers are in
    place_union.v (S3). New helpers: `foldr_and_hlist_set_at`, `ults_nsome`, `ults_nsome_set_pos`,
    `ults_nsome_set_some`, `ults_nsome_zero`, `ults_nsome_set_le`, `ults_nsome_plug`.
22. **pctx_acc.v (internal statement changes).**
    - `hole_ok` takes the context: `hole_ok K k ob r r' tπh tπh' := match k with Owned _ =>
      hole_cond ob r r' tπh tπh' ∧ hole_ucond K ob r r' tπh tπh' | Uniq _ _ => True end` (the
      `hole_ucond` of decision 20 is folded into `hole_ok`, so the positional premises of the
      closers do not move). The closers (`pctx_gcloser`, `pctx_uacc_res`, `pctx_vbcloser_gen`)
      state `⌜hole_ok K (pctx_kind K (Owned _) x) ob r r' tπh tπh'⌝`. For the steps other than
      `PUnionF`, `hole_ok (S K)` and `hole_ok K` are convertible (`pctx_uexcl` passes through), so
      `[//]` still works; at `PUnionF`, `hole_ok_step` (with `uexcl_step`) weakens it. New:
      `hole_ok_same K k r tπ : hole_ok K k None r r tπ tπ` (**place_puniq.v has its own
      `hole_ok_same` with the old statement: delete it there**).
    - `pctx_gclose_frame` and `vroot_bframe_change`: new premise `hole_ucond K ob r r' tπh tπh'`
      right after `hole_cond`.
    - `pctx_acc_union` (non-region step) takes `uf_swf os i → pctx_swf K → …`; it opens and closes
      the step with `union_fstep_open`/`union_fstep_close` (the child is a byte owner; the passive
      siblings are kept by `ufpassive_change` since `x.1` and the other entries are unchanged, and
      by `ufpassive_depth_mono`). `xset_union` now states `pctx_xset (PUnionF …) x ob = union_put
      i x (pctx_xset K y ob)` (below a pointer). `union_fstep_close` (pctx_tree.v) lost its unused
      premise on the length of the child's bytes.
    - **Notes for the place files.** Callers of the closers must supply `hole_ok K …` for the
      whole context: writes, memcpy and `&mut` give `left` of `hole_ucond` from their
      `PctxUExcl K` premise (`split; [hole_cond…|by left]`); reads, moves, shares and every closer
      with `ob = None` and the same bytes and masks give `right` (`hole_ucond_same` when `r' = r`
      and `tπh' = tπh`; `hole_ok_same K` for the whole condition). The same for the new premise of
      `vroot_bframe_change` (place_own.v, place_fat.v, place_union.v, place_sum*.v, place_res*.v,
      uniq_drop.v, slice_own_place.v) and of `pctx_gclose_frame`. The statements that mention
      `hole_ok (pctx_kind …)` (place_read.v, place_puniq.v, place_opened.v, …) need the extra `K`.
23. **place_own.v.** `vplace.v`, `place_ghost.v`: no change. In place_own.v:
    - `hole_keep r r' tπ tπ' := hole_same r r' tπ tπ' ∧ hole_rpin None r tπ tπ'` (same bytes and
      masks, with the marks condition), with `hole_keep_cond` (→ `hole_cond None`),
      `hole_keep_ucond K` (→ `hole_ucond K None`), `hole_keep_ok K k` (→ `hole_ok K k None`) and
      `hole_keep_bytes` (the premises of `hole_cond_same_bytes`, kept for its other users).
      **`hole_bconv`/`hole_bconv_res` now state `hole_keep`** instead of `hole_cond None` (a
      mask-changing `hole_ocond None` change is not allowed below a union with passive siblings);
      every existing conversion keeps the bytes and masks: **downstream bconv proofs**
      (maybe_moved.v, slice_own_place.v, place_sum.v, place_sum_any.v, place_res.v, …) replace
      `apply hole_cond_same_bytes` by `apply hole_keep_bytes` (and `hole_cond_same` by
      `hole_keep_bytes`/`split; [split|apply hole_rpin_same]`).
    - **`unblock_tctx_oplace` takes `PctxUExcl K`** (instance argument after `PctxOwnedPath K`):
      unblocking writes the final bytes of the borrow (`ob = Some fbs`, bytes known only under the
      observation, so not `hole_same`). Not a manifest item; solved by instance resolution in the
      examples. Callers passing `K` explicitly may need `_` for the new instance.
    - `pctx_in_bset`/`pctx_bset_set`: the `PUnionF` cases with the new `pctx_in` conjuncts; the
      local copy of `pset_pset` is deleted (lpath.v's). `wp_vplace_macc` (move) closes with
      `hole_ok_same`.
    - `place_shr.v`, `reserved_uniq.v`: no change. `place_resolve.v`: `UnionLty` in
      `lty_mfreeb` (`false`) and `lty_omem_gen` (`True`); `prfn_den_bt_den_eq` at the option
      entries; `tctx_drop_vplace_uniq`: a union in pool mode is not compound (`lty_is_cpd`,
      decision 10) and its `Uniq` interpretation is `False`, a new case of the leaf branch.
    - `place_puniq.v`: its `hole_ok_same` is deleted (pctx_acc.v's). `vplace_conv_pre` and
      `vplace_sconv` state `hole_ok K (pctx_kind K (Owned 0) x) None …` (the context added); the
      conversions in place_puniq.v close it with `hole_keep_ok, hole_keep_bytes` (`cbn [hole_bown]`
      only, `hole_ok` left folded in the `Owned` branch). **Downstream producers of
      `vplace_conv(_pre)`/`vplace_sconv`** (place_deep.v, place_fat.v, place_opened.v,
      place_pshr.v, place_slice_uniq.v, place_union.v) do the same (or supply `hole_ucond K`).
    - `pctx_uniq_bor_ok K := (…) && pctx_uexcl K` (design §3.3; `pctx_uniq_bor_ok_spec` unchanged,
      new `pctx_uniq_bor_ok_uexcl`). `borrow_wp_owned`, `borrow_wp_fat` take `PctxUExcl K`
      (supplied in `borrow_place_wp` from `pctx_uniq_bor_ok`). **Note:** `pctx_shr_bor_ok`
      (place_share.v) uses `pctx_uniq_bor_ok`, so it now also requires `pctx_uexcl K` in that
      disjunct; shares need no exclusivity (§3.5) — revisit with D14 in place_share.v (S3), e.g. use
      the first conjunct of `pctx_uniq_bor_ok` there.
    - **`unblock_tctx_vplace_deep` and `unblock_tctx_oplace_deep` take `PctxUExcl K`** (as
      `unblock_tctx_oplace`, decision 23: unblocking writes the final bytes). Not manifest items;
      the examples (union_box.v, tstruct_uniq_fat.v, pcell_borrows.v, slice_borrow.v) solve the
      instance by computation (`Hint Extern … exact I`). For a variable context below a step, the
      instance of the step is convertible (`have ? : PctxUExcl (POwn n K) by exact H`).
24. **place_two_phase.v … place_write.v.**
    - `place_two_phase.v`: `type_two_phase_borrow_vplace_owned` and
      `type_two_phase_borrow_vplace_fat_instr` take `PctxUExcl K` (internal; the closer writes the
      reservation's leaf, `hole_kcond_proph`); `type_two_phase_borrow_place_instr` (manifest) gets it
      from `pctx_uniq_bor_ok` (`pctx_uniq_bor_ok_uexcl`), statement unchanged.
      `unblock_tctx_vplace_rsv_deep` (manifest) needs no new premise: the blocked leaf keeps the
      bytes and masks (`right` of `hole_ucond`).
    - `place_sum.v`, `place_sum_any.v`, `place_deep.v`: conversions and closers that keep bytes and
      masks give `hole_keep_bytes` (+ `hole_keep_ok`/`_cond`/`_ucond`). `place_sum_any.v`:
      `oplace_elt_change_bhole(_rc)` (internal) state `hole_keep` instead of `hole_cond None`;
      `ltype_obown_peek` has the `UnionLty` case (leaf: new local `leaf_bown_peek`; byte owner: the
      old proof on the raw `union_lbnode`, the passive fields kept untouched).
    - `lty_forget.v`: **`lty_forget (UnionLty _ _ b lts) = b = false ∧` every `Some` child is sized
      and forgettable** (manifest-printed definition; `b = false` added since a pool-mode union has
      its bytes shared out, S5a). New: `lty_forget_union` (↔), `pat_nth_union`,
      `prfn_bmask_union_none`. The forget proofs use `union_lbnode_cases` (leaf case: the leaf of
      the folded union, as `OfTy`; byte-owner case: the old proof; the witness value is the union
      with only the byte owner's entry).
    - `place_deep.v`: **`vplace_leaf_acc` takes `PctxUExcl K`** (internal; its closer writes any new
      bytes; its only user is `wp_vplace_wacc_same`).
    - `place_write.v`: `pctx_wty_keep` takes `PctxUExcl K` (first premise; design §6.2),
      `pctx_wty_same`/`_moved`/`_res` take an instance `PctxUExcl K`; `wp_vplace_wacc_same` and
      `wp_vplace_wacc_owned` (internal) take `PctxUExcl K`; `wp_vplace_wacc_uniq`: a union in pool
      mode is excluded by `lty_forget`. `pctx_wty_retype` unchanged.
    - `place_pshr.v`: `pctx_vin (PUnionF _ _ os i _ K) y := upat_p y.2 = uf_pat os i ∧` (entry `i`
      valid and `pctx_vin K` of it), as `lty_vin` of the plug (new `lty_vin_union`, ↔ with the
      pattern and the `Some` children); `pctx_vin_union_inv` takes `os`; the view lemma reads the
      field type through `uftys_hlookup`; the `OfTy` view closer uses `hole_ok_same`.

25. **place_res.v … place_memcpy.v.**
    - `place_res.v`: conversions give `hole_keep_bytes` (`tctx_oplace_res_to_ofty`); the
      `vroot_bframe_change` call of the sum unfold gives `hole_keep_cond`/`hole_keep_ucond` of
      the same `hole_keep`. No statement change.
    - `place_res_view.v`: `lty_sbl (UnionLty …)` = the intersection over the `Some` children
      (`static` for `None`; manifest-printed definition, restated as §3.7 lists); new
      `lty_lft_union`, `lty_sbl_union`, `view_pgrd_uentries`, `view_pgrd_union` (the guarded
      prophecy of `inr (rc, rs)` from those of the valid entries; the chunks depend on the masks
      only), `prfn_den_union_uin`. `lty_view_depth_mono` and `lty_view_guard_proph` have their
      `UnionLty` cases (leaf: `view_leaf_unblocked_pgrd` of the folded union; byte owner: the IH
      at every `Some` child, passive ones included). The `share_view_union` gap (sharing an owned
      node with a byte owner **and** passive siblings: the passive views need the bytes of their
      fields, which overlap the byte owner's, held in its subtree) is closed by decision 25 (A)
      below. `share_view_union` (statement: `HForall (… share_view_stmt) lts →` the new
      `lty_no_opened` union conjunct `→ share_view_stmt (UnionLty UL tyl b lts)`): pool mode is
      `False`; no byte owner (every `Some` child `OfTy`, decided without classical logic): the
      node is the leaf of the folded union, shared by `share_view_ofty` at `(rc, xs)`; a byte
      owner `i` (then its only valid field): the old proof (rest guard, IH at `i`), the view's
      big-sep over the fields by `big_sepL_delete`. New: `foldr_andb_hcmap_true`,
      `ults_nsome_le1`, `share_view_uniq_upool` and `share_view_fupool` (a pool-mode union under a
      nested `&uniq` / an owned pointer: `False`).

26. **Decision 25 resolved (user, option (A)): no give-up/resolution of a union with a byte owner
    next to passive fields.** `lty_no_opened (UnionLty _ _ _ lts)` (manifest-printed) is now
    `((ults_nsome lts <=? 1) || foldr andb true (hcmap (λ _ ol, match ol with Some lt =>
    lty_ofty lt | None => true end) lts)) && (the old conjunction over the Some children)`: at
    most one valid field, or only `OfTy` fields (no byte owner; the node is the folded leaf). The
    give-up and resolution rules (`type_giveup_vplace_uniq_instr`, `tctx_drop_vplace_uniq`,
    `uniq_res_cpd`, …) keep their statements and get this stronger premise; users fold the byte
    owner back or invalidate the passive siblings first. `ults_nsome` moved from lty_wf.v to
    ltype.v (before `lty_no_opened`; the lemmas about it stay in lty_wf.v). Other users of
    `lty_no_opened`: place_resolve.v (premise only, unchanged), place_res_rslv.v (premises only),
    place_proj_rules.v (`lty_no_opened (pctx_plug K' (UniqBlocked ty α)) = true` premises, S3:
    below a union step with passive siblings the plug is now excluded).
27. **place_res_rslv.v.** No statement change. The closer of the give-up access keeps the
    bytes and masks (`hole_keep_ok, hole_keep_bytes`); the leaf case of
    `giveup_vplace_uniq_ctask` has the pool-mode union (`False` in `Uniq` mode).
28. **place_forget.v.** No statement change: forgetting keeps the bytes and the (all-`None`,
    `ltype_obown_fgw`) masks, so its closer gives `hole_keep_ok, hole_keep_bytes` (no
    `PctxUExcl K` needed).
29. **place_res_ops.v (internal statement changes).**
    - `view_pctx_acc`: the closer has a new last pure premise `pctx_uhole K = false ∨ lt' = lt ∧
      p' = p ∧ r' = r` (new `pctx_is_hole`, `pctx_uhole K`: the hole is a field of an unfolded
      union). Reason: with the roles of decision 5, the view of a union whose field `i` is an `OfTy`
      hole at `PatLeaf` (passive) is the leaf of the folded union: the access gives the field's
      view from it (`bytes_grd_union`, `union_ty_shr_lookup`), and the closer can only give the
      leaf back unchanged; a byte-owner field closes with any hole of the same role (a hole below
      the union step is never `OfTy`, `pctx_plug_ofty_hole`). The closer calls pass one more
      `[//]`/`[%]` (`by right` for the same hole). **Callers to update:** place_share.v
      (`wp_view_sacc`: 4 closer calls with the same hole, add `[%]` … `by right` or `[//]`),
      place_read.v (done in its port).
    - `unblock_tctx_oplace_res` (not in the manifest) takes `pctx_uhole K2 = false` (second
      premise): unblocking a leaf of a view changes `UniqBlocked` (a byte owner) into `OfTy` (a
      passive field), which changes the view of a union directly above. examples/place_res.v
      updated (`[done|done|…]`, not rebuilt yet).
    - The union case of `view_pctx_acc` (leaf / byte owner, as above); `pctx_no_ptr` and
      `pctx_no_ptr_valid`, `pctx_rfn_den_change` (`uf_swf` in `pctx_swf`) at `PUnionF`; the
      `vroot_bframe_change` call of the unblock gives `hole_ucond` by `right` (same tree, no
      masks). New helpers: `uvchild_view_depth_mono`, `upat_p_pset_some`.
30. **place_read.v (internal).** `pctx_read (PUnionF _ _ os i _ K) := uf_swf os i ∧ pctx_read K`
    (so that `pctx_read_split` gives `pctx_swf`; `pctx_read_of_wfg` gets `uf_swf` from the union's
    `lty_wfg` as `pctx_swf_of_wfg`); `pctx_vbccloser` states `hole_ok K …`; the read closers keep
    the hole (`hole_ok_same`, or `hole_cond_same` + `hole_ucond_same`); the two `view_pctx_acc`
    closers pass the same hole (`by right; split_and!`).
31. **drop_flag.v, maybe_moved.v.** No statement change: `by apply pctx_wty_same` (its
    `PctxUExcl` instance), and the maybe-moved conversions give `hole_keep_bytes`.
32. **place_memcpy.v.** No change: the memcpy-into rules get `PctxUExcl K` through `pctx_wty`
    (`pctx_wty_keep`), as the design's migration list allows; the move source keeps its bytes.

33. **place_share.v.** No statement change. `lty_shr_bor_ok`, `lty_cfacts` (`UnionLty`: the
    conjunction / separating conjunction over the `Some` children; new instance
    `ultys_cfacts_persistent`) and `lty_scnt` (`UnionLty`: one plus the sum over the `Some`
    children) have their `UnionLty` cases; the leaf-share closers give `hole_cond_same` +
    `hole_ucond_same`; the five `view_pctx_acc` closer calls of `wp_view_sacc` pass the same
    hole (`by right; split_and!`). `pctx_shr_bor_ok` is in place_fat.v (D14 there or later).

34. **place_slice.v, slice_uniq_place.v, tstruct_place.v, place_root.v**: no change.
    `place_slice_uniq.v`: the conversions give `hole_keep_ok, hole_keep_bytes` (no statement
    change). `slice_own_place.v` (internal): **`fhole_conv` and `ownptr_fat_hole_cond` state
    `hole_keep`** instead of `hole_cond None` (as `hole_bconv`, decision 23; the box node's
    closer `pctx_gclose_frame` needs `hole_ucond`); producers give `hole_keep_bytes`
    (place_fat.v's `fhole_conv_tstruct_*`/`fhole_conv_tail_to_slice` to update).

35. **place_share_comp.v.** No statement change. The union case of `shrin_share` (the compound
    share, `lty_ushrin`): pool mode is `False`; no byte owner: the leaf of the folded union
    shared by `leaf_bown_share_gen` (a leaf share whose ghost part is shared by a given
    process), its ghost part split into its entries (`union_ty_own_laterN_split`), each valid
    entry shared in parallel (`uentries_share`, from `gho_share`) — the lifetime conditions are
    those of the `Some` children (`lty_cfacts`), so the `None` fields need not outlive `α` —
    and reassembled (`union_ty_shr_all`); a byte owner `i`: the old proof for the field (rest
    lent to `α`, IH at `i`) plus the passive siblings' ghost parts shared by `uentries_share`,
    one credit (the node's) for the later of their inheritance; the shared value is the place
    value with the field's shared value, `(rc, pset ys i (Some y'))` (`prfn_sval_union_lookup`),
    and the guard of the union's bytes at it is converted from the one-field guard
    (`bytes_xgrd_union_entries`: same fancy value for cell-free valid siblings). So passive
    siblings need no new restriction (unlike `share_view_union`, decision 26). `lty_shrinb false`
    still excludes unions (`u = true` kept; admitting them needs `lty_rfn_sval_exact` and
    `lty_vcl` at unions, S3/S4). New helpers (all in place_share_comp.v): `leaf_bown_share_gen`,
    `gho_share`, `uentries_share`, `union_ty_shr_all`, `prfn_sval_union_lookup`,
    `ultys_cfacts_lookup`, `ultys_scnt_lookup`, `lty_pgho_ofty`, `bytes_xgrd_union_entries`.
    `ltype_bown_cpd_inr` has the union case; the closer of the leaf share gives `hole_cond_same`
    + `hole_ucond_same`.

36. **place_fat.v.** `pctx_shr_bor_ok` (manifest-printed definition) no longer goes through
    `pctx_uniq_bor_ok`: it inlines its first conjunct, `syn_sized 𝔅 || pctx_no_shr K &&
    ((pctx_uend K is Some) || MKLen && pctx_ltail K) || MKLen && pctx_stail K` (a share freezes
    the bytes, so no `pctx_uexcl K`; same holes as before the redesign). D14 (excluding a direct
    union field leaf) is not done yet (S5a). **`tctx_oplace_change_fhole` (manifest item) and
    `vplace_ghost_oplace_fhole` (internal) take a conversion stating `hole_keep`** instead of
    `hole_cond None` (as `hole_bconv`/`fhole_conv`, decisions 23/34; their closer
    `vroot_bframe_change` needs `hole_ucond K`; every user in place_fat.v gives `hole_keep`, via
    `fhole_conv`). The alternative, keeping `hole_cond None` and adding `PctxUExcl K`, also changes
    the statement and is weaker for its users. Elsewhere: `PUnionF` patterns, the union case of
    `pctx_own_hfat_pm` (frame `"(_ & _ & _ & A)"`), the leaf-share closers give `hole_cond_same`
    + `hole_ucond_same`, the `fhole_conv_*` producers `hole_keep_bytes`, the fat box conversion
    `hole_keep_cond`/`_ucond` of `ownptr_fat_hole_cond`. Manifest descriptions of both items
    updated.

37. **place_union.v (S3), first part.** R1/R4 and their helpers (`hole_wconv`,
    `hole_wconv_union_*`, `tctx_oplace_change_whole`, `tctx_vplace_change_whole`,
    `typed_instr_skip2_incl`, `union_ofty_*_bown(_m)`, `union_moved_fold_bown`,
    `lty_wfg_unfold_union_moved`, `lty_fold_union_ofty/_moved`) are deleted. New: `usel tyl vm`
    (the folded types of the fields valid in `vm: list bool`), `uleaves tyl vm := uofty (usel tyl
    vm)`, and the key law `union_uofty_obown`: at a byte tree, `UnionLty UL tyl false (uofty os)`
    at `lty_rfn … y` is ⊣⊢ the pattern `upat_p y.2 = hcmap is_Some os` ∗ the leaf of `union_ty UL
    (uftys tyl os)` at `y` (so U/F are identities in `Owned` mode and pure body switches in
    `Uniq` mode, `cpd_unfold_uniq_gen`/`cpd_fold_uniq`). Rules (statements):
    - (U) `type_unfold_{v,o}place_union_instr … (tyl) (vm: list bool)`: premises
      `(ults_nsome (uleaves tyl vm) <=? 1) = true ∨ NoCellL 𝔄l` (**the wf condition of decision 7/21**:
      several valid fields need a cell-free union; solved by computation or a `NoCellL` instance)
      and the alive condition; `OfTy (union_ty UL tyl) ⇝ UnionLty UL tyl false (uleaves tyl vm)`;
      spec `upat_p (pctx_get K x.1).2 = vm ∧ post -[x]` (exact pattern, value unchanged).
    - (F) `type_fold_{v,o}place_union_instr … (tyl) (os: hlist (option type))`:
      `UnionLty UL tyl false (uofty os) ⇝ OfTy (union_ty UL (uftys tyl os))`, spec `post -[x]`
      (value unchanged; the leaf children are given as `uofty os`).
    - U-6 `type_write_union_field_instr`: **one new instance argument `PctxUExcl K`** (after
      `PctxVRoot K`): its closer (`wp_vplace_wacc_same`, decision 24) writes new bytes, which a
      union step above with passive siblings does not allow (as `pctx_wty_keep`, the approved
      write premise of §3.3); solved by computation in the examples. Otherwise unchanged.
    - Views: `tctx_unfold_vplace_shr_union`/`type_unfold_vplace_shr_union_instr` take `vm` and
      the wf disjunction, result `UnionLty UL tyl false (uleaves tyl vm)`, spec `upat_p … = vm`
      (**exact pattern, not a subset as in design §3.6**: `lty_vin (UnionLty …)` requires the
      pattern of the children, decision 24); new folds `tctx_fold_vplace_shr_union`,
      `type_fold_vplace_shr_union_instr` (`uofty os ⇝ OfTy (union_ty UL (uftys tyl os))`).
    Manifest: the union rule entries replaced (R1/R4 removed, `uleaves`, U, F, U-6, view
    unfold/fold); the section's introductory text (still `UnionFieldLty`) is left to S4.

38. **Remaining S3 rules of place_union.v (not done yet), with the plan found.**
    - (I) invalidate a field: state it on `uleaves` (`UnionLty UL tyl false (uleaves tyl vm) ⇝
      … (uleaves tyl (<[j:=false]> vm))`, value `(y.1, pset y.2 j None)`), so that the folded
      type stays `union_ty UL tyl` (a `None` field folds to `tyl +!! j`; with a child of another
      type `u_j` the folded type would change, which `type_change_vplace_instr` and the `Uniq`
      body do not allow). `Owned`: by `union_uofty_obown` it is a leaf conversion; the ghost
      part by `union_ty_own_laterN_split`/`_all`; the bytes by `bytes_frz_fval_eq` with
      `syn_fval (rc, xs) = syn_fval (rc, pset xs j None)` — from `syn_fval_union_nocell` (+
      `syn_fval_union_nocell_uent`) when another entry stays valid, but a **new lemma for the
      all-`None` result** (`syn_fval (rc, pnone)` vs `(rc, ponly j (Some y))`) is needed, and
      both need the entries cell-free (premise `NoCellL 𝔄l`, or `syn_nocell (𝔄l !!ₗ j)` plus the
      others cell-free; design: `syn_nocell (𝔄l !!ₗ j) ∨ uall_nocell`). `Uniq`: `cpd_fold_uniq_gen`
      (node → payload at the new value) then `cpd_unfold_uniq_gen` as in (U) (factor the `Uniq`
      branches of `vplace_conv_union_unfold`/`_fold` into two lemmas). Node form with a byte-owner
      child (`lty_forget`): not planned yet.
    - (IL) on the leaf: one conversion `OfTy (union_ty UL tyl)` at `y` ⇝ at `(y.1, xs')` with
      entries dropped, by the same two lemmas.
    - (W0) below `&uniq`: a new access proof (the hole is `UnionLty`, not `OfTy`, so
      `wp_vplace_wacc_same` does not apply directly); in `Owned` mode the hole is the leaf
      (`union_uofty_obown`), so a variant of `wp_vplace_wacc_same` generic in a hole whose
      interpretation is a leaf would give it.
    - (V) validate-by-transmute: not started (needs a `GhoFree` class).

39. **User decisions (accepted, 2026-12-04)** on the S3 statements of decision 37: (1) U-6
    `type_write_union_field_instr` takes the instance argument `PctxUExcl K`; (2) the conversion
    premise of `tctx_oplace_change_fhole` states `hole_keep` (was `hole_cond None`); (3) the view
    unfold takes the exact pattern `vm`, and U and the view unfold take the wf disjunction
    `(ults_nsome (uleaves tyl vm) <=? 1) = true ∨ NoCellL 𝔄l`. Standing: shares need no
    `pctx_uexcl`; `lty_forget` has `b = false`; internal `PctxUExcl` on the unblock rules;
    decision 29.

    **place_union.v, rest of S3** (new rules, manifest entries added):
    - (I) `type_union_invalidate_{v,o}place_instr K tyl vm j`: premise `NoCell (𝔄l !!ₗ j)`
      (only field `j` cell-free: dropping a cell-free entry of a valid union keeps its fancy
      value, `union_fval_insert_none`/`syn_fval_union_pset_none`; the other entries may have
      cells, weaker than decision 38's premise) and the alive condition `pctx_alv K (UnionLty …
      (uleaves tyl vm)) ⊓ ty_lft (union_ty UL tyl)`; `UnionLty UL tyl false (uleaves tyl vm) ⇝
      UnionLty UL tyl false (uleaves tyl (<[fin_to_nat j:=false]> vm))`; spec `post -[(pctx_set K
      x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j None), x.2)]`. `Owned`: a leaf
      conversion (`union_leaf_drop`: bytes by `bytes_frz_union_drop`, ghost part by
      `union_ty_own_laterN_drop`); `Uniq`: `union_uofty_fold_uniq_gen` (node → leaf at the new
      value, from `cpd_fold_uniq_gen`) then `union_leaves_unfold_uniq` (from
      `cpd_unfold_uniq_gen`; both factored out of U/F). Node form with a byte-owner child: not
      done (as planned).
    - (IL) `type_union_invalidate_leaf_{v,o}place_instr K tyl j`: the same on `OfTy (union_ty UL
      tyl)` (one entry; repeat for a set). `Uniq`: unfold at the value's own pattern, then the
      fold conversion.
    - (W0) `type_write_union_empty_instr K tyl vm i` (`PctxNoShr`, `PctxVRoot`, `PctxUExcl K`):
      **stated for any `vm`, not only the all-invalid union** (premises and spec of U-6, the
      alive condition at the union place with `ty_lft`); the program is the write itself; result
      `UnionLty UL tyl false (uleaves tyl (<[fin_to_nat i:=true]> (replicate (length 𝔄l)
      false)))`. Proof: F, then U-6's proof, then U, all in the instruction: the two hole changes
      are paid with credits of its first step (`vplace_at_change_hole`: access + a hole-level
      conversion + closer, value kept; the hole-level conversions `hole_union_fold`/
      `hole_union_unfold` are also used by U/F). No new access lemma was needed.
    - (V) validate-by-transmute: **not done.** Plan: a class `GhoFree ty` (`ty_gho_own ⊣⊢ True`,
      instances for the integer/bool types), premise `NoCellL 𝔄l`, spec `∃ z, uent_ok rc j z`,
      post `∀ z, uent_ok rc j z → post (… (rc, pset os j (Some z)))`; `Owned`: leaf conversion
      (fancy value kept: `syn_fval_union_nocell` + `syn_fval_union_nocell_uent` when another
      entry is valid, `uent_ok` when none); `Uniq`: the fold/unfold pair as in (I).
    New helpers (all in place_union.v): `ucell_go_insert_none`, `forallb_zip_insert`,
    `union_fval_insert_none`, `plist_to_list_pmap_pset`, `syn_fval_union_pset_none`,
    `bytes_frz_union_drop`, `union_ty_own_laterN_drop`, `union_leaf_drop`, `upat_p_pset_none`,
    `hcmap_usel_insert_false`, `ults_nsome_uleaves_insert_false`, `union_leaves_unfold_uniq`,
    `union_uofty_fold_uniq_gen`, `hole_union_unfold`, `hole_union_fold`,
    `vplace_conv_union_drop`, `vplace_conv_union_leaf_drop`, `upat_p_pnone`, `upat_p_ponly`,
    `ults_nsome_uleaves_none`, `ults_nsome_uleaves_only`, `vplace_at_change_hole`.

40. **S2 after place_union.v.** `place_opened.v`: `vplace_conv_r` states `hole_ok K …` (the
    context added); the opened conversions keep the hole (`hole_cond_same` + `hole_ucond_same`).
    `place_shrblk_conv.v`: the leaf conversions give `hole_keep_ok, hole_keep_bytes`.
    `place_proj_base.v`: no change. `place_proj_cases.v`: the hole change closes with
    `hole_cond_same` + `hole_ucond_same`. `place_proj.v`: `PUnionF` in `pctx_meq`. No statement
    changes.
    - **`place_proj_rules.v` (open, needs a user decision).** `type_write_proj_instr` (manifest
      item) writes through `pctx_wty_same (pctx_app K K')`, which now needs `PctxUExcl (pctx_app K
      K')`. The contexts `K'` of `proj_unf` have no union step, so `PctxUExcl K` suffices
      (`pctx_uexcl_app_intro` + a small lemma `pctx_uexcl K' = true` by induction on `proj_unf`).
      Recommendation: add the instance argument `` `{!PctxUExcl K} `` to `type_write_proj_instr`
      (as U-6, decision 39 (1); solved by computation in the examples). It is not in the approved
      list of design §6.2, so it is left undone; the rest of the file elaborates (checked with the
      write closed by `admit` in a copy). No later library file depends on `place_proj_rules.v`
      (only examples), so S2 continues with the files after it.
    - `uniq_drop.v`: the `vroot_bframe_change` call gives the new `hole_ucond` premise by
      `hole_keep_ucond, hole_keep_bytes`. All other library files after it (`place_forget_gen.v`,
      `drop_box.v`, `elaborated_drop.v`, …, `soundness.v`) build unchanged.

41. **User decision (accepted, 2026-12-05) on decision 40: `type_write_proj_instr` takes the
    instance argument `` `{!PctxUExcl K} ``** (after `PctxVRoot K`; manifest item, statement
    change approved). Its write is `pctx_wty_same (pctx_app K K')`, whose `PctxUExcl` comes from
    `pctx_uexcl_app_intro` and the new `proj_unf_uexcl` (the context `K'` of a projection has no
    union step; by induction on `proj_unf`, with `proj_ctx_uexcl` for the `pu_shr` case).
    `place_proj_rules.v` builds; S2 is complete (examples still to port, S4).

42. **S5a, part 1: the pool node (ltype.v) and its ripple through the library.**
    - Definitions (ltype.v, before the slice nodes): `upool_child lt` (`OfTy ty ↦ Some (ty,
      None)`, `ShrBlocked (OfTy ty) α ↦ Some (ty, Some α)`, else `None`), `upool_pat lts`
      (the shared fields), `upool_sum ps qs q₀` (q₀ plus the fractions of the shared fields;
      Qp only, no zero), `bytes_frz_pure` (the pure part of `bytes_frz`), `upooled γ q m ty α y
      fbs d g tid l := bytes_xgrd (llft_alive α) (↑NllftG) 1 ty l y fbs ∗ ty_shr α y ∗ ([†α]
      ={lazyB}=∗ own_frac γ q ∗ ▷^m ty_gho_own y)` (the guard of a shared-blocked leaf; the
      inheritance returns the fraction), `upool_field` (per field: `None` ↦ `True`; a valid
      field: the entry and `▷^m` its ghost part; a shared field: the entry and `upooled` at its
      slice of `fbs`, fraction `qs !! j`; any other child `False`), and `union_pbnode UL U m lts
      r tπ` (`r = inr (rc, uin_entries xs)`, the children's pattern, `tπ = λ _, bt_leaf fbs`,
      `length qs = length 𝔅l`, `upool_sum (upool_pat lts) qs q₀ = 1`, `bytes_frz_pure U l (rc,
      xs) fbs`; the two consequences of `frac_alloc2` for `Pu := bytes_frz U l (rc, xs) fbs`
      (`∀ q, own_frac γ q &&{↑NllftG}&&> ▷ Pu` and `□ (own_frac γ 1 ={↑NllftG}=∗ ▷ Pu)`);
      `own_frac γ q₀`; the fields). **`Pu` is the frozen bytes of the union at its current
      value** (so the field guards come from `bytes_frz_union_field`); this works because no
      planned pool rule changes the value; the optional move-out (RP variant) would need `Pu` at
      the deposit-time value and is not planned.
    - Interpretation: pool mode is `∃ tπ, union_pbnode …` in `Owned m` and `union_pbnode …` in
      byte-tree mode, both outside the core interpretation (`c = false`; `c = true`: `False`) and
      at any `o`; `False` in `Uniq` mode and in views (S5b). `ltype_own_bown` and
      `ltype_obown_split` hold (`union_pbnode_otoks`: pool children have no outer tokens).
    - **Pool mode is excluded below unique borrows by `lty_uknode`** (manifest-printed): its
      `UIn`/`URoot` union case is now `b = false` (was `True`). This excludes it from `lty_uok`,
      `lty_uniq_bor_ok` (k ≠ UNone) and `lty_wfg` at positions below `&uniq`; so
      `owned_bytes_unblock` and the bown_obs lemmas with an `lty_uniq_bor_ok` premise exclude
      it; `ltype_bown_dep_gen` and `ltype_bown_len_gen` have real pool cases.
      **`lty_shrinb` (manifest-printed) union case is now `u = true ∧ b = false ∧ …`.** No rule
      statement changed. Internal statement changes: `lty_wfg_unfold_union` is stated at
      `false`; `share_view_union` takes `b = false` (from the node check of `lty_wfg`);
      `share_view_fupool` deleted. New lemmas: `upooled_depth_mono`, `union_pbnode_depth_mono`,
      `upool_child_otoks`, `union_pbnode_children`, `union_pbnode_otoks`.
    - Status: every library file through `soundness.v` builds (`.vo`; examples not rebuilt, S4).
    - **Remaining for S5a** (not started): the rules in `place_union.v` (or a new file
      `place_union_pool.v`): `union_frz_field_grd` (guard chain `@[α] ⇒ own_frac γ q ⇒ ▷Pu ⇒
      field bytes`, from `llftl_borrow`/`llftl_sep_split`/`llftl_bor_guard` as in
      `ofty_owned_share_at` (place_shr.v), `guards_remove_later_rhs` (guard.v; F12 needs no new
      lemma) and `bytes_frz_union_field`); `upool_sum` lemmas (insert true at a halved q₀,
      insert false adding `qs !! j`, all false ⇒ `q₀`); the hole-level conversions focus-leaf
      node ↔ pool node (same tree `bt_leaf fbs`, all masks `None`, so the closers get
      `hole_keep`); then `type_share_union_field_instr`, `type_reshare_union_field_instr`,
      `unblock_tctx_vplace_union_pool`, `type_union_pool_close_instr`,
      `type_read_union_field_pool_instr`; D14 in `pctx_shr_bor_ok`; manifest entries; examples
      (S4); the stage gate `make -j16 vos && make -j16 vok`.

43. **Orchestrator decisions (accepted, 2026-12-05) on decision 42.** (1) The `b = false`
    (not pool mode) conjuncts in the manifest-printed `lty_uknode` (its `UIn`/`URoot` union case)
    and `lty_shrinb` (union case) are accepted: they only concern the new pool mode and are
    consistent with deferring S5b. (2) The optional move-out variant of the pool read (RP with
    `ptr::read`) is dropped: `Pu` stays the frozen bytes at the current value of the union.

44. **S5a, part 2: the pool rules (new file `place_union_pool.v`, after `place_union.v` in
    `_CoqProject`).** No existing statement changed.
    - Pure lemmas: `upool_sum_add`, `upool_sum_insert_true` (a field shared with `q` at a pattern
      `false`: `q + upool_sum …`), `upool_sum_insert_false` (a shared field gives back `qs !! j`),
      `upool_sum_nofalse` (no shared field: `q₀`); `ults_ofty lts: bool` (the children are leaves
      or `None`; `ults_ofty_uofty`: then `lts = uofty (uofty_of lts)`), `upool_kids lts` (every
      child is a pool child, `upool_child`), `upool_child_rfn`, `lty_rfn_union_pool` (pool children
      at their pattern: `inr (y.1, uin_entries y.2)`), `lty_rfn_union_pool_eq` (the refinement does
      not depend on the flag nor on `OfTy`/`ShrBlocked (OfTy _)` children), `hcmap_is_Some_set`,
      `upool_pat_set`/`_lookup`/`_uofty`, `lty_fold_union_set`, `lty_num_receipts_union_set`,
      `ults_nsome_set`, `hsum_hlist_set`, `concat_fmap_insert_subseteq` (patterns of unblocks).
    - Field guards: `union_frz_field_frac_grd` (`own_frac γ q &&> ▷ Pu` gives `own_frac γ q &&>`
      the frozen bytes of a valid field, by `guards_remove_later_rhs` and `bytes_frz_union_field`)
      and `union_frz_field_grd` (`@[α] &&{1}&&> own_frac γ q` composed with it).
    - Node lemmas: `union_obown_pool_open` (`uofty os`, focus → pool: `frac_alloc2 NllftG` of the
      leaf's frozen bytes, `q₀ = 1`, the ghost parts split per field;
      `union_obown_pool_open_ofty` for `ults_ofty lts = true`), `union_obown_pool_close` (pool →
      focus: `q₀ = 1` by `upool_sum_nofalse`, `frac_withdraw` through the `□` of the node),
      `union_pbnode_share` (halve `q₀`, `llftl_borrow` of one half and the field's ghost part,
      `llftl_bor_guard` of the half, `ty_share`; the field becomes `upooled` with `qs !! i := q₀/2`),
      `union_pbnode_shr_field` (the guard and sharing of a shared field, persistent),
      `union_pbnode_unblock` (the inheritance gives the fraction and the ghost part, `q₀ := qs !! j +
      q₀`), `union_pbnode_read` (the guard of the field's bytes by `own_frac γ q₀`). Helper
      `big_sepL_fin_enum_acc`.
    - Well-formedness/positions: `lty_wfg_union_unpool` (pool → focus is always well-formed),
      `lty_wfg_union_share` (at `wp_uk s = UNone`), `lty_wfg_union_unblock`, `pctx_ukpos_ulfts`
      (below no unique borrow `pctx_ulfts K = []`, so the pattern condition of the closer is
      trivial), `pctx_ulfts_uend`, `pctx_pos_ukpos`.
    - Rules (manifest entries added, union section). The hole conversions are done inside one
      access (`vroot_bacc`, the closer with the same tree and refinement: `hole_cond_same` +
      `hole_ucond_same`, i.e. the bytes and masks are kept); pool mode in `Uniq` mode is `False`,
      so only the share needs a position premise.
      - `type_share_union_field_instr K tyl b lts i ty α`: premises `lts +!! i = Some (OfTy ty)`,
        `(b || ults_ofty lts) = true` (in focus mode the children must be leaves; solved by
        computation), `pctx_ukpos K = UNone` (below no unique borrow; solved by computation),
        `elctx_sat E L (ty_outlives_E ty α)`, `lctx_lft_alive E L (pctx_alv K (UnionLty UL tyl b
        lts) ⊓ α)`; program `&ˢ (pctx_vexpr K p +ₗ #(union_offset UL 𝔄l i))`; result `v ◁ᵥ &shr{α}
        ty; p ◁ₗ pctx_plug K (UnionLty UL tyl true (hlist_set lts i (Some (ShrBlocked (OfTy ty)
        α))))`; spec `∀ y, (pctx_get K x.1).2 -!! i = Some y → post -[(pctx_vloc K (syn_bsize
        (unionₛ UL 𝔄l)) x.1 +ₗ union_offset UL 𝔄l i, y); x]`. **No `α ⊑ pctx_blft K` premise** (it is
        vacuous below no unique borrow) and no premise relating `α` to other shares.
      - `type_reshare_union_field_instr K tyl lts i ty β α`: `lts +!! i = Some (ShrBlocked (OfTy
        ty) β)`, `lctx_lft_incl E L α β`, the alive condition; same program and spec; place
        unchanged.
      - `unblock_tctx_vplace_union_pool p α K tyl lts j ty T T' E L f`: `lts +!! j = Some
        (ShrBlocked (OfTy ty) α)`, the alive condition, `unblock_tctx E L α T T' f`; the child
        becomes `OfTy ty` (the flag stays `true`); the receipt of the shared-blocked child pays for
        the access (as `unblock_tctx_vplace_shr_owned`).
      - `type_union_pool_close_instr K tyl os` (+ `_oplace_`): `UnionLty UL tyl true (uofty os) ⇝
        UnionLty UL tyl false (uofty os)`, alive condition with `ty_lft (union_ty UL (uftys tyl
        os))`, spec `post -[x]` (by `type_change_vplace_instr`).
      - `type_read_union_field_pool_instr K tyl lts j ty`: `lts +!! j = Some (OfTy ty)`, `Copy ty`,
        the alive condition; program `!ᶜ{ty_mty ty} (pctx_vexpr K p +ₗ #(union_offset UL 𝔄l j))`;
        spec `∀ y, (pctx_get K x.1).2 -!! j = Some y → post -[y; x]`; place unchanged (guarded
        load `wp_load_na_guarded_gen` by `own_frac γ q₀`).
    - **D14 not done (needs a user decision).** Excluding the generic share at a direct union
      field leaf through `pctx_shr_bor_ok` changes no rule statement, but it removes a capability
      that manifest examples use: `compound_box_union.share_whole_union`, `share_whole_union_field`
      (a field of an owned union shared, then the union shared as a whole: `lty_shrinb` admits a
      shared-blocked field only in focus mode, and pool mode has no whole share) and
      `share_whole_uniq_cpd_union_field` (below `&uniq`, where pool mode does not exist yet, so the
      field could not be shared at all; the same holds for every field share below `&uniq` until
      S5b). Soundness does not need D14 (focus-mode shares with passive siblings keep the bytes,
      decision 36). Options: (a) skip D14 (two routes for owned field shares; recommended);
      (b) D14 restricted to `pctx_ukpos K = UNone` (keeps shares below `&uniq` and in views) and
      drop/rework the two owned examples (or add a whole share of a pool-mode union: its view and
      `lty_shrinb` with `b = true`); (c) D14 as designed after S5b and a pool-mode whole share.
    - Not yet done for S5a: examples of the pool rules (S4), `make interface` (needs the examples),
      the stage gate.

45. **D14 skipped (user decision, option (a), 2026-12-05).** The generic share of a direct union
    field leaf stays allowed; owned field shares have two routes (the generic share at the hole of
    `PUnionF`, and the pool share `type_share_union_field_instr`). `share_whole_union`,
    `share_whole_union_field` and `share_whole_uniq_cpd_union_field` (compound_box_union.v) are
    kept.

46. **S4: porting the union examples.** `apply pctx_wty_same` (instance argument `PctxUExcl K`,
    not resolved by `apply`) is `by apply pctx_wty_same` in the examples (31 files, `sed`). The
    old (R2) at field `i` ("`i` valid, others any") is (IL) at the other fields, then (U) at the
    exact pattern; the old (R3) is (F) with `os` the valid leaves; (R1)+write+(R3) is the leaf
    write `type_write_union_field_instr` (no junk value); (R4) after a move out is
    `type_forget_place_instr` of the whole union (a `Moved` child is forgettable, `lty_forget`),
    then the box is freed at `Moved (union_ty …)`. **Statement changes of existing examples**
    (to be confirmed by the user):
    - programs gain one ghost step `(Skip;; Skip)` for (IL) where the old spec allowed other valid
      fields: union.v `take_a`, `reborrow_a`, `set_a_mut`, `set_su_a_mut`, `get_a_mut`,
      `get_su_a_mut`; union_tail.v `set_tu_a_mut`; union_box.v `f`, `g`. `write_read` and `set_b`
      lose the junk-value step (design §6.2); `write_read` writes first and then unfolds (U).
      Specs unchanged (the old `uothers_nocell` side condition is gone).
    - **stronger premises** (consequence of the exact pattern of the view unfold, decision 39
      (3); views cannot invalidate fields): union.v `get_a` and union_cells.v `shr_cell` now
      require the other field invalid (`u.2 -!! 1%fin = None`).
    - **union_cells.v `cell_union` and `maybe_uninit`: programs changed.** A field write of a cell
      into a union has no rule any more (U-6 and (W0) require `NoCell (𝔄l !!ₗ i)`; the old route
      was (R1)+generic write+(R3)). Both now build the union value with `MkUnion`
      (`type_mk_union_cell_instr`) and store the whole union (`*u = CU { a: *c }`;
      `m.write(take(c))` is `MaybeUninit::write`, a whole store in Rust too); specs unchanged.
      The faithful field-write version needs U-6/(W0) for cell fields (a library extension:
      writing a cell value into the frozen bytes of a union leaf), not planned.
    - compound_box_union.v: the three statements use `UnionLty … false +[Some …; None]` for
      `UnionFieldLty … 0 …` (same meaning, posts unchanged); opened.v: `PUnionF … +[None; None]`
      for `PUnion`.

47. **S4: new examples** (examples/union_pool.v, manifest `!assumptions`): `share_xy`/`share_yx`
    (`&u.x`, `&u.y` at independent lifetimes, ended in both orders, pool closed, (F));
    `read_y_shared_x` (a read in pool mode while `x` is shared); `reset_x` ((IL) twice, (U) with no
    valid field, (W0), (F)); `share_whole_xy` (a union with two valid leaves shared as a whole at the
    exact value of the place, `type_share_place_ucomp_instr`). opened.v: `reinit_union_field` (the
    moved-out field below `&mut` re-initialized inside the opened node).

48. **S4: new examples not done (need library work / decisions).**
    - "A cell field shared next to a valid field": impossible as implemented: `lty_wfg` requires
      `ults_nsome lts <= 1 ∨ NoCellL 𝔄l` in **both** modes (decision 21; the pool node did not
      relax it), so a union with a cell field never has two `Some` children. Options: (a) relax the
      wf condition in pool mode (shared children are frozen, so cells could be allowed; needs the
      pool node lemmas re-checked for cell entries); (b) drop the example.
    - "A move out below `&mut`" in the sense of F9 (the moved-out field becomes `None` and the lender
      folds it): needs (I) on a `Moved` child (node form with a byte owner; decision 38/39: not
      done). What exists: the move inside an opened node below `&mut` and its re-initialization
      (opened.v `move_union_field`, `reinit_union_field`), and owned moves followed by a forget.

49. **S4: unused items deleted** (`tools/unused_items.py`, kept the manifest rules and what they
    use): `unosibs_swf`, `pctx_uexcl_app_ptr`, `pctx_uexcl_app_l`, `pctx_uexcl_app_r`,
    `pctx_uexcl_union`, `pctx_uexcl_union_nosibs`, `pctx_bset_union_nosibs` (lpath.v);
    `ultys_otoks_nil`, `upassive_true`, `ubytes_fchunks`, `union_ty_own_ponly_set` (ltype.v);
    `prfn_bmask_union` (bmask_plug.v), `prfn_den_b_union` (bytes_layout.v), `prfn_rsv_union`
    (lstate.v), `prfn_bpins_t_union_fill` (pbrel_nodes.v), `vroot_bframe_agree` (pctx_acc.v),
    `union_ty_shr_ponly`, `union_ty_own_lookup` (union.v). Kept although unused by examples: the
    `_oplace_` forms `type_union_invalidate_oplace_instr`, `type_union_pool_close_oplace_instr`
    (companions of manifest rules); `pctx_wty_moved_strong` (place_write.v, unused already on
    memory-model, not union code).

50. **S4 gate and interface.** `make -j16 vos && make -j16 vok`: green (858 s). `make clean &&
    make -j16`: green (3031 s). `make interface`: 813 items, no warning. Statement-level diff of
    design_docs/interface.md against memory-model (`f3733d84`), source locations ignored:
    - added (12): `uleaves`, `ults_ofty`, `type_union_invalidate_vplace_instr`,
      `type_union_invalidate_leaf_vplace_instr`, `type_write_union_empty_instr`,
      `tctx_fold_vplace_shr_union`, `type_fold_vplace_shr_union_instr`,
      `type_share_union_field_instr`, `type_reshare_union_field_instr`,
      `unblock_tctx_vplace_union_pool`, `type_union_pool_close_instr`,
      `type_read_union_field_pool_instr`;
    - removed (2): `type_unfold_vplace_union_moved_instr`, `type_fold_vplace_union_moved_instr`
      (R1/R4);
    - changed (53): the definitions with a union case (`lty`, `pctx`, `pctx_plug`, `pctx_get`,
      `pctx_bset`, `pctx_place`, … and `lty_*` fixpoints: `UnionFieldLty`/`PUnion` replaced by
      `UnionLty`/`PUnionF`, the union cases over the optional children); `prfn_sval` (union case
      over all entries); `lty_shrinb` and `lty_uknode` (pool mode excluded, decisions 42/43);
      `pctx_uniq_bor_ok` (`&& pctx_uexcl K`, design §6.2); `pctx_shr_bor_ok` (inlined without
      `pctx_uexcl`, decision 36); `pctx_wty` (`pctx_wty_keep` takes `PctxUExcl K`, design §6.2);
      `fhole_conv`/`tctx_oplace_change_fhole` (`hole_keep`, decision 39 (2)); U/F, the view
      unfold and `type_write_union_field_instr`, `type_write_proj_instr` (decisions 37, 39, 41).
      No other statement changed.
    `make interface-axioms`: the 180 `!assumptions` theorems use only `functional_extensionality_dep`,
    `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`. Merge into memory-model: left to the
    coordinator (memory-model is checked out in the main worktree).

51. **Decision 48 (a): a cell field shared next to a valid field in pool mode (analysis; not
    implemented, needs a user decision).**
    - **Why the condition exists in focus mode.** `(ults_nsome lts <=? 1) = true ∨ NoCellL 𝔅l`
      (lty_wfg, decision 21) is the only source of `uf_swf` for a `PUnionF` step
      (`pctx_swf_of_wfg`, `pctx_read_of_wfg`: the plug of `PUnionF` is a focus-mode node). A
      step into field `i` with valid siblings needs them cell-free: the split law
      (`union_fstep_open`) turns the folded leaf at `(rc, xs)` into `union_rest_at` (the bytes
      outside field `i` as **plain** bytes, `bytes_frz_union_split_exact'`, needs
      `uothers_nocell`: a valid cell sibling has its labels/`gcells` outside field `i`) plus the
      passive facts `uent_ok` (cell-free entry, valid alone at the chunks,
      `syn_fval_union_nocell_uent`); the closer re-validates the union from the new entry `i`
      and the siblings by `syn_fval_union_nocell`; and `union_focus` requires the byte owner
      cell-free when it has siblings (decision 14). So in focus mode the condition is needed.
    - **Pool mode does not use it.** No context step plugs a pool node (`PUnionF` plugs
      `ushr = false`), so `uf_swf` is never derived from a pool node. `union_pbnode` holds
      `Pu = bytes_frz U l (rc, xs) fbs`, the frozen bytes of the whole union at its value, cells
      included (`gcells` of the cell entries); `bytes_frz_pure`/`frac_alloc2` are generic. A
      valid field holds only its ghost part (no `uent_ok`). A shared field's guard comes from
      `bytes_frz_union_field`, which supports cell entries (`gcells_union_field`); `upooled` is
      generic in the field type, so a `pcell_ty` field is shared by its `ty_share` (a simple
      type, `ty_of_st`: its sharing is `default_shr` of its ghost part `gcell_pers` and `▷` of
      it; it needs nothing from the bytes beyond the guard). Hence: `union_obown_pool_open` (via `union_uofty_obown`, the folded leaf),
      `union_pbnode_share`/`_shr_field`/`_unblock`/`_read`, `union_obown_pool_close` (gives the
      folded leaf at `(rc, xs)`, valid with cells) need no cell condition. No pool rule changes
      the value (F11), so `Pu` stays correct. Views: pool mode is `False` there; `lty_shrinb`
      excludes `b = true`; below `&uniq` pool mode is excluded by `lty_uknode` (`b = false` at
      `UIn`/`URoot`), so the lender's fold never meets it. Writes, (W0), (V), memcpy, `&mut`
      all need a focus/`PctxUExcl` and never touch a pool node. So relaxing the wf disjunct to
      `ushr = true ∨ (ults_nsome lts <=? 1) = true ∨ NoCellL 𝔅l` is **sound**. Its proof ripple:
      the `PUnionF` plug cases (lty_wf.v `pctx_swf_of_wfg`, place_read.v `pctx_read_of_wfg`,
      the plug-change lemmas: the new disjunct is `false = true`), `lty_wfg_unfold_union`
      (`right`), `lty_wfg_union_share` (result `true`: `left`), `lty_wfg_union_unblock`
      (unchanged), `solve_lty_wf`.
    - **The obstacle: leaving pool mode.** `type_union_pool_close_instr` (manifest) goes to
      `UnionLty UL tyl false (uofty os)`, a focus node; its result must be well-formed
      (`lty_wfg_union_unpool`). With the relaxation, a pool node with a valid cell field and
      another valid field closes into a focus node with two `Some` children and a cell, which is
      not well-formed (and must not be: a `PUnionF` step into it would be justified). So the
      close rule **needs a new premise** `(ults_nsome (uofty os) <=? 1) = true ∨ NoCellL 𝔄l`
      (the premise of (U)); any weaker relaxation that keeps the close rule as is (e.g. only
      pool nodes with a shared field) moves the same premise to
      `unblock_tctx_vplace_union_pool` (unblocking the last shared field). A strengthened
      premise of an existing manifest rule is outside the allowed changes.
    - **Entering pool mode.** Focus mode cannot hold the two valid leaves (same condition), so
      (U) cannot be used: a direct entry rule is needed, `type_unfold_vplace_union_pool_instr K
      tyl vm` (+ `_oplace_`): `OfTy (union_ty UL tyl) ⇝ UnionLty UL tyl true (uleaves tyl vm)`,
      premises `pctx_ukpos K = UNone` and the alive condition, spec `upat_p (pctx_get K x.1).2 =
      vm ∧ post -[x]` (proof: `union_uofty_obown` backwards, then `union_obown_pool_open`; wf by
      a position lemma as `lty_wfg_union_share`). And a direct exit rule
      `type_fold_vplace_union_pool_instr K tyl os` (+ `_oplace_`): `UnionLty UL tyl true (uofty
      os) ⇝ OfTy (union_ty UL (uftys tyl os))`, alive condition, spec `post -[x]`, no cell
      condition (`union_obown_pool_close` then the leaf; `Uniq` mode is `False`).
    - **The value level restricts the example.** `union_fok` (syn_type.v) requires every
      cell-free valid entry to lie apart from the fields of the cell entries (`fields_apart`).
      With the `repr(C)` layout (all offsets 0) `{ a: PCell<i32>, b: u32 }` never has both
      entries valid. The example needs a MiniRust layout with disjoint fields, e.g. `UnionL
      [0; 4] [(0, 8)] 8 4` (`union_lay` keeps it when `ul_wf` holds; decidable), or a
      zero-sized cell.
    - **Options.** (A, recommended) relax the wf disjunct as above; add the premise
      `(ults_nsome (uofty os) <=? 1) = true ∨ NoCellL 𝔄l` to `type_union_pool_close_instr` and
      `type_union_pool_close_oplace_instr` (the three users in union_pool.v solve it by `right;
      apply _`); add the two direct rules (pool unfold from the folded union, pool fold to the
      folded union); example in union_pool.v at the disjoint layout: unfold into pool mode at
      `a, b`, share `&u.a` (cell) at `α` and `&u.b` at `β` (or read `b` in pool mode first),
      end in both orders, pool fold. (A') as (A), but replace the close rule by the pool fold
      (statement deleted; users do pool fold instead of close + (F)). (B) drop the example.

## Work plan for S1+S2 (in dependency order)

1. `lstate.v`: union refinement `rc * plist (option prfn)`; `popt_fold_offset` (offset fold over
   the `Some` entries, in `offset_folds`); `bmask_merge`; `prfn_bmask`/`prfn_uchunks`/`prfn_den`/
   `prfn_rsv`/`prfn_wit` union cases; `prfn_union i rc r := inr (rc, ponly i (Some r))` (the
   one-field refinement; its lemmas keep their statements, `prfn_rsv_union` is now an `↔`);
   `psum_ponly` deleted. (done, in the worktree)
2. Byte layer before `ltype.v` (`bytes_layout.v`, `pbrel_nodes.v`, `bytes_exact.v`, `union.v`):
   `popt_map_offset`/`popt_all_offset`/`popt_zip_offset`; the union cases of `prfn_den_bt` (chunks:
   `popt_fold_offset` of `union_merge_at` of each valid field's slice of the tree, from `rc`),
   `prfn_bexact`, `prfn_bt_val`, `prfn_bpins_t`, `prfn_sval` (every entry: both `None`, or
   both `Some` and related); the `prfn_union` lemmas keep their statements; lemmas for the
   focus refinement with passive entries (`prfn_unionp i rc ys r := inr (rc, pset (pmap
   (option_map (inl ∘ PlaceIn)) ys) i (Some r))`) as needed by S2.
3. `ltype.v`: constructor, structural fixpoints, `lty_ind'`, nodes `union_lbnode`/`union_lnode`,
   interpretations (Owned, Uniq via `cpd_own`, byte trees, views), the `ltype.v` lemmas.
4. `lpath.v`: `PUnionF`, all `pctx_*` cases, `lty_rfn`, frames.
5. Laws: `bown_obs.v`, `bmask_plug.v`, `pctx_tree.v`, `lty_wf.v`, `pctx_acc.v`, then the place
   files in `_CoqProject` order (`place_union.v` rewritten in S3).
