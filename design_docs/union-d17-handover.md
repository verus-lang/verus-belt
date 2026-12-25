# D17 (`union-d17`): handover

Branch `union-d17` (worktree `~/verus-belt-union3`), on top of memory-model
`88dafd7e` (the union counting merge). Task: D17 of `design_docs/union-counting.md` (§5.9 N9.3,
§9): copy reads and exact shares of a whole union, or of a compound place containing an unfolded
union, while inner fields are shared (`let c = u.a;` with `V: Copy`, or `&u.a`, while
`x0 = &u.a.x.0` is alive). Rust allows both. Workflow: `verus-belt-tools/AGENT-WORKFLOW.md`;
stage gate `make -j16 vos && make -j16 vok`; no merge.

## Plan

Two independent parts.

### Stage S: exact shares (`lty_shrinb false` admits unfolded unions)

- `lty_shrinb` (lty_wf.v, printed): the `UnionLty` case loses the conjunct `u = true`
  (a pure weakening: `lty_shrin` admits unfolded unions whose valid fields have no zero-sized
  cells and are exactly shareable; `lty_ushrin` unchanged).
- Exactness (UP §4 L5): the shared value of an unfolded union refined at `lty_rfn` is its value
  (the refinement exists only when the pattern of the value is that of the children, so the
  entries `None` of the place are the `None` entries of the value). `prfn_nu` (bytes_layout.v,
  internal) admits unfolded unions whose valid entries are `prfn_nu`; `prfn_sval_nu`,
  `lty_rfn_nu`, `lty_rfn_wit` get a union case; so `lty_rfn_sval_exact` holds at unions.
- The share proof itself (`shrin_share`, place_share_comp.v) is already stated for
  `lty_ushrin` and has the union case on `union_cnode`; the exact rules
  (`type_share_place_instr` via `lty_sleaf_comp`/`lty_shrok`, `type_share_place_fcomp_instr`,
  …) use `lty_rfn_sval_exact`, so nothing else changes. Downstream: union cases of proofs that
  destruct `lty_shrinb` (one conjunct less).
- Effects through `lty_shrin` (all weakenings): `lty_sleaf_shrblk`, `lty_rleaf_shrblk`
  (a shared-blocked unfolded union is read and shared again from its shared view),
  `crleaf_shrblk`, `vcleaf_shrblk`, `lty_sagree_shrin`, array/slice elements and `ConcatLty`
  parts (`lty_shrinb false`).
- Expected public changes: the text of `lty_shrinb` only (and its manifest comment).

### Stage R: copy reads (needs a decision, see "Open decisions")

A copy read of a compound hole is `lty_rleaf_comp` (`lty_compb lt = true`, `lty_crleaf`, at
`lty_rlft lt`). Admitting unfolded unions needs:
- `lty_crleaf` (and `lty_vcleaf`, since `lty_crleaf_vcleaf` feeds the view read): a union
  constructor over the optional children (a new mutual `ultys_crleaf`/`ultys_vcleaf`), fields
  without zero-sized cells, valid children readable; the union cases of `crleaf_bread_gen`
  (place_read.v, on `union_cnode`: the children's taken-out resources and the slots of the
  storage, the bytes byte by byte as in the union case of `shrin_share`, the cells by
  `bytes_frz_g_union_fold_all`) and of `vcleaf_view_gen` (place_res_ops.v, on `view_union`:
  leaf form, or focus form with `union_rest_grd` and the views of the valid fields);
  `crleaf_copy_gen` (`union_ty` is `Copy` when its fields are).
- `lty_compb (UnionLty …) = true` and a `UnionLty` case of `lty_rlft` (the intersection of the
  lifetimes of the valid children). These are not pure weakenings of the printed definitions
  that use them (see decision 1).

`lty_vcl` is not changed: a resolved unique borrow with a compound referent needs `prfn_bfree`
(no unfolded union, `res_upers`, exact-bytes.md §9.5).

## User decisions

- 2026-12-07 (approved by the user directly): carry out design_docs/vrleaf-removal.md as D17's
  stage R0 before the union copy reads: (1) the internal `view_uniq` validity conjunct; (2) include
  the share part (V4), deleting `pctx_no_ptr`; (3) rename the one-argument `lty_vrleaf` to
  `lty_not_rsv`; (4) decision 1 below → option (a) without its `lty_vrleaf` part, accepting the
  `lty_rlft` union case.
- 2026-12-07 (approved by the user directly): design_docs/union-views.md — (1) adopt the
  single-form union view in place of V-a/V-b; (2) do the stale-chunk fix (U3); (3) whole-union
  view reads/shares restricted to cell-free valid fields for now; (4) delete UP-d26's disjunct
  from `lty_no_opened` on this branch (R2b).

## Open decisions

1. **Stage R changes definitions that are not pure weakenings on their own (STOP).**
   With `lty_compb (UnionLty …) = true` and a union case of `lty_rlft`:
   - `lty_vrleaf K lt := if lty_compb lt then pctx_no_ptr K else lty_no_reserved lt`
     (place_res_ops.v, conjoined with `pctx_rleaf K lt …` in the `PResUniq` case of
     `pctx_rleaf`) changes at unions from `True` to `pctx_no_ptr K`. Below a shared reference
     inside a resolved referent (`PResUniq κ (… PShr κ' K')`), `pctx_rleaf` accepts any place
     at its folded type, so a view-unfolded union there, readable today, would be rejected.
   - `lty_rlft` gains a union case: `lty_shr_bor_ok`/`lty_cfacts` at `ResUniqLty lt' κ` with a
     union referent (`lty_ruleaf lt' = Some false`) change from `α ⊑ static` to `α ⊑` the
     children's lifetimes (unreachable in every rule: `lty_shrinb` rejects such a referent,
     `lty_vcl` excludes unions); `lty_vslft`/`pctx_vcsleaf` at unions (only reachable where
     unions were not shareable before).
   Options:
   (a) as above, and `lty_vrleaf K lt := if lty_compb lt then pctx_no_ptr K ∨ ¬ pctx_no_shr K
       else lty_no_reserved lt` (the read proof's branches below a shared reference do not use
       `lty_vrleaf`); then `pctx_rleaf` (the premise of `type_read_place_instr`) is a pure
       weakening, while `lty_vrleaf`, `lty_rlft`, `lty_compb`, `lty_shr_bor_ok`, `lty_cfacts`
       change text (each change at unions only, and implied in every rule);
   (b) a new rule `type_read_place_ucomp_instr` for compound reads containing unions, in
       `Owned` mode only (no `PResUniq` in `K`), with a new predicate (crleaf plus unions) and
       its own lifetime function: no existing statement changes, but a parallel copy of
       `lty_crleaf`/`lty_rlft`/`lty_rleaf_comp`;
   (c) drop the copy-read part of D17 (exact shares only; a whole-union read is possible after
       an exact share, `lty_rleaf_shrblk`).
   Recommendation: (a).
   Update: `design_docs/vrleaf-removal.md` plans to remove the `pctx_no_ptr` condition entirely
   (stage R0, before the union work). After R0, `lty_vrleaf lt` is "not reserved-blocked" and
   does not depend on `lty_compb`. Only the `lty_rlft` union case of this decision remains.

## Stage S as implemented

- bytes_layout.v: `prfn_nu` admits unfolded unions (valid entries `prfn_nu`); `prfn_sval_nu`
  has the union case (the shared value of a union refinement has its chunks and, entrywise,
  shared values of the same valid entries); new `prfn_nu_union`.
- lty_wf.v: `lty_shrinb`'s `UnionLty` case is `foldr and True (hcmap (… syn_nozcell 𝔅 ∧
  lty_shrinb u lt' …) lts)` (no `u = true`); `lty_shrin_ushrin`, `lty_rfn_nu`, `lty_rfn_wit`
  have union cases (`lty_rfn_wit`: the pattern of the value is that of the children,
  `upat_p_eq`); `lty_shrin_otoks`, `lty_shrin_okeys`, `lty_shrin_bok`, `lty_rfn_ushrin_rsv`
  lost the destruct of the deleted conjunct.
- place_share_comp.v: the same in `lty_shrinb_excl` and the union case of `shrin_share`.
- Nothing else needed a change: the exact share rules use `lty_rfn_sval_exact`, which now holds
  at unions.
- Examples (new file `examples/union_exact_share.v`, `V { x: (u16, u16), y: u32 }`,
  `U { a: V, b: u32 }`): `share_v_type` (`x0 = &v.x.0; r = &*v; end r; end x0`, one level) and
  `share_u_type` (`x0 = &u.a.x.0; r = &u.a; end r; r2 = &*u; end r2; end x0`, two levels: the
  inner union below the outer node, then the outer union containing the unfolded inner one),
  both with `type_share_place_instr`/`lty_sleaf_comp` (exact post), wrapped in
  `typed_instr_tr_impl` (the spec mentions the place types with body lifetimes otherwise).
  Manifest: two `!assumptions` lines, the `lty_shrinb` description.

## Stage R0 as implemented (commit 85063b5d)

Plan: `design_docs/vrleaf-removal.md` (V1–V5), as approved.
- V1, ltype.v: `view_uniq` (case `inr (l', r', ξi)`) has the new first conjunct
  `⌜ty_vvalid ty l' (prfn_wit r')⌝`. Producers `share_view_uniq_{leaf,shr,cpd,blk,rsvblk,shrblk}`
  frame it (`done`); `view_pctx_acc`'s closer re-proves it with `ty_vvalid_pmeta` and
  `pctx_rfn_pmeta_change`; `lty_view_depth_mono` and `lty_view_pgrd` carry it.
- V2, place_res_ops.v (section `view_acc`): `view_pctx_valid_pure` (the view entails
  `⌜pctx_in K x → ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)⌝`, by induction
  on `K`: `POwn` from `oroot_ok` and `pctx_rpmeta_get`, `PUniq` from the new conjunct, `PAsArray`
  from `pctx_in`, the union case from the view of the field in both forms of `view_union`)
  and `view_pctx_valid` (the same, keeping the view, `bi.persistent_entails_r`). The section
  `pctx_no_ptr` (`pctx_no_ptr`, `pctx_no_ptr_no_shr`, `pctx_no_ptr_app`, `pctx_no_ptr_valid`)
  is deleted.
- V3: `lty_vrleaf K lt` → `lty_not_rsv lt := if lt is RsvBlocked _ _ _ then False else True`;
  `pctx_rleaf`'s `PResUniq` case is `pctx_rleaf K lt ty κs ∧ lty_not_rsv lt`. `wp_view_racc`
  (branch 1) gets `Sized ℭ` from `Copy ty`, calls `view_pctx_valid` before `view_pctx_acc`, and
  gets `lty_no_reserved lt` from `lty_compb lt = false` and `lty_not_rsv lt`.
  `wp_vplace_racc_res(_root)` and `pctx_rleaf_ofty` did not need a change.
- V4, place_share.v: `pctx_vcsleaf` is `lty_compb lt = true ∧ lty_vcleaf 𝔅 lt ∧
  lctx_lft_incl E L α (lty_rlft lt) ∧ ty = lty_fold lt` (it keeps its `K` argument, now
  unused, so that `pctx_rsleaf` and the printed signatures do not change). New
  `pctx_vsleaf_app_r` (the converse of `pctx_vsleaf_app`). `wp_view_sacc` first splits the
  compound case on `pctx_read_split` (below a shared reference it becomes `pctx_vsleaf`;
  below a nested `PResUniq` the view is empty); `pctx_vslft_incl` by induction on `K`.
- V5: examples in `examples/compound_view.v` (the two `share_view_whole*` examples lost one
  conjunct): `read_view_box`, `share_view_box` (E1: `*(*p).b`, `&*(*p).b` for `p: &mut S`,
  `S { b: Box<(i32, i32)>, n: i32 }`, the pointee's first field shared at `β`),
  `read_view_uniq` (E2: `**p`, `p: &mut &mut (i32, i32)`), `read_view_shr` (E3: `**p`,
  `p: &mut &(i32, i32)` with the shared referent unfolded). Manifest: `lty_no_reserved`,
  `lty_vrleaf`, `pctx_no_ptr` out, `lty_not_rsv` in; descriptions of `pctx_vcsleaf`,
  `type_read_place_instr`, `type_share_place_instr`; four `!assumptions` lines.
  compound-read-share.md §5.11 has an update note.
- Gate: `make -j16 vos && make -j16 vok` clean, no `Admitted`.

## Status

- Stage S done (see above).
- Stage R0 done (commit 85063b5d). Gate after R0: full `make clean && make -j16` clean (exit 0,
  0 `Admitted`); `make interface-axioms`: accepted axioms only (196 theorems, the 4 new
  examples included); `tools/unused_items.py`: only `pctx_wty_moved_strong` (place_write.v:92,
  pre-existing, unused at memory-model `88dafd7e` too).
- Statement-level diff of design_docs/interface.md vs memory-model `88dafd7e` (after S and R0;
  besides line numbers, the header and the example entries):
  - `lty_shrinb`, case `UnionLty`: `u = true ∧ foldr and True (…)` → `foldr and True (…)`
    (stage S; a weakening) and its description.
  - `pctx_rleaf`, case `PResUniq`: `pctx_rleaf K lt ty κs ∧ lty_vrleaf K lt` →
    `pctx_rleaf K lt ty κs ∧ lty_not_rsv lt` (R0, user decisions (1)–(3); a weakening: old
    `lty_vrleaf K lt` implies `lty_not_rsv lt`, since `lty_compb (RsvBlocked …) = false` and
    `lty_no_reserved` excludes `RsvBlocked`).
  - `pctx_vcsleaf`: the conjunct `pctx_no_ptr K ∧` is gone (R0, user decision (2); a
    weakening).
  - Entries `lty_no_reserved`, `lty_vrleaf`, `pctx_no_ptr` removed; `lty_not_rsv` added (R0,
    decision (3); `lty_no_reserved` is no longer in a printed premise and stays internal).
  - Descriptions of `pctx_vcsleaf`, `type_read_place_instr`, `type_share_place_instr`.
- Stage R (union copy reads, decision 1 (a) with the `lty_rlft` union case) not started: blocked,
  see "Stage R: blockers found" (decision V-a/V-b needed).

## Stage R: blockers found before any change (2026-12-07)

Nothing of stage R is implemented (no `.v` file changed). Two findings:

1. **Views (decision needed).** The union case of `vcleaf_view_gen` (a compound read or share
   of a union in the view of a resolved referent, `PResUniq`) is not provable. In the focus
   form of `view_union` (ltype.v; a valid field that is not an `OfTy` leaf at `PatLeaf`, e.g. a
   field with a shared-blocked subfield), nothing ties the chunks `rc` of the refinement
   `inr (rc, rs)` to memory: there is only `union_rest_grd` (the rest at some bytes `b1`, `b2`)
   and the views of the fields. But `shr_view (lty_fold U) y` needs
   `y.1 = union_fchunks UL 𝔄l fbs` (`bytes_frz_union_chunks`), and `wp_view_racc` reads the
   value `pctx_get K z` exactly. (The leaf form, all valid fields `OfTy`, is fine.) Options:
   (V-a) do not read unions as compound places in views: `pctx_rleaf`, case `PResUniq`, gets the
       conjunct `pctx_no_shr K → lty_compb lt = true → lty_vcleaf ℭ lt`. `lty_vcleaf` has no
       union case. `crleaf_vcleaf_gen`/`lty_crleaf_vcleaf` are deleted, and `wp_view_racc` uses
       the new conjunct. This is a pure weakening of `pctx_rleaf` against 88dafd7e and against
       R0: old readable compound holes are union-free, so their `lty_crleaf` is in
       `lty_vcleaf`; below a shared reference the conjunct is vacuous. But it is new printed
       text. The examples E1–E3 (compound_view.v) get one more obligation. E4/E5 are not
       affected (Owned/Uniq mode, no `PResUniq`).
   (V-b) change `view_union` (internal) so that its focus form records the rest bytes and the
       chunks of the union, and make `vcleaf_view_gen` give the bytes of the fields (as in
       point 2). This is larger, and it also touches every producer of a focus-form union view
       (`share_view_union`, `view_pctx_acc` closers).
   Recommendation: (V-a).
2. **Owned/Uniq reads (no decision; effort).** For the union case of `crleaf_bread_gen`, the
   guards of the fields must be at the bytes of their byte trees. The union value has the
   chunks of the tree bytes (`union_cpins` + `prfn_uchunks_sval`), and overlapping valid
   fields must agree byte by byte (as in the union case of `shrin_share`, which has
   `bt_bytes (tπs j π)` from `node_xsview`). Today the IH gives
   `bytes_grd G2 … (lty_fold lt) l y`, whose bytes are hidden (`∃ fbs`, own.v:666). So every
   case of `crleaf_bread_gen` must be strengthened to
   `G2 &&{↑NllftG; g+1}&&> bytes_frz (lty_fold lt) l y (bt_bytes (tπ inhabitant))` (with
   `∀ π, bt_bytes (tπ π) = bt_bytes (tπ inhabitant)`). This covers the leaves, the
   shared-blocked places, the struct (fill_fields of the field bytes plus the padding), and the
   array, slice and concat nodes. `bk` and `iv` must also move inside the conjuncts, because
   union fields are at `γ :: bk` with `iv = false`. The helpers `guards_big_sepL_mfp`, `mfp_gfb`,
   `mfp_bytes_frz_g_syn`, `union_excl_nil` and `prfn_uchunks_sval` move from
   place_share_comp.v to place_read.v, and a new lemma says that `lty_crleaf` places have no
   exclusive bytes. Estimate: 1–2 days, about +350 lines.
   Planned definitions (unchanged by the options): `lty_compb (UnionLty …) = true`;
   `lty_rlft (UnionLty _ _ lts)` = `foldr (⊓) static` over `lty_rlft` of the `Some` entries;
   `crleaf_union UL tyl lts : ListCopy tyl → ultys_crleaf 𝔄l lts → lty_crleaf _ (UnionLty UL tyl lts)`
   with `ultys_crleaf` (nil; `None`; `Some lt` with `syn_nozcell 𝔄` and `lty_crleaf 𝔄 lt`).

## Stage U (union-views.md): U0 done, blocker in U2 (2026-12-07)

U0 (no `.v` change needed):
- Stale chunks confirmed. `unblock_tctx_oplace_res` (place_res_ops.v:1165) relates
  `x'.1.2 = pctx_set K x.1.2 (uniq_bor_set_current y (pctx_set K2 … (pctx_get K2 …)))`, and
  `pctx_set` at `PUnionF` is `union_put` (union.v:278), which keeps `x.1`. `K2 = PUnionF i
  (GPField … PHole)` passes `pctx_uhole K2 = false`. The owned and `Uniq` unblocks
  (`unblock_tctx_oplace`, place_own.v:784; `unblock_tctx_vplace_deep`, place_puniq.v:1229)
  use `pctx_wset` (= `pctx_bset K (pctx_set K x y) 0 fb`, lpath.v:1439). Nothing else updates
  the chunks, so U3 is needed as designed.
- Masks: `prfn_bmask` is `replicate n None` at `inl (PlaceIn _)` and at every `inr` of a
  non-aggregate syntactic type (boxes included, lstate.v:439); `lty_rfn (ShrBlocked lt _) =
  lty_rfn lt`; unions merge the field masks. So vcleaf places (no `UniqBlocked` leaf) have
  `None` masks; the lemma is by induction as planned.
- Heap agreement holds: the byte component of `memUR` is `gmap_view thin_ptr (agree bval)` with
  `DfracOwn 1` fragments (bytes_comb.v:120). Done in bytes_comb.v (commit below):
  `mel_byte_included_agree` (two `MByte k _` included in a valid element agree),
  `mapsto1_and_agree : l ↦b [b] ∧ l ↦b [b'] ⊢ ⌜b = b'⌝` (`and_own_discrete_ucmra` +
  `own_valid`), and `gfbytes_and_agree l o fbs fbs' : gfbytes l fbs ∧ gfbytes (l +ₗ o) fbs' ⊢
  ⌜∀ k b b', fbs !! (o + k) = Some (inr b) → fbs' !! k = Some (inr b') → b = b'⌝`.

U1 was written and `ltype.vo` builds with it (new `uvchild`, `union_vpin`, `uplain_out`,
`ubytes_out`, `view_union` as in union-views.md §1, the `lty_view` case, `uvrole`,
`union_rest_grd` and `union_rest_grd_later_mono` deleted, `lty_no_opened` without UP-d26's
disjunct and its comment shortened). It is **not committed** (it breaks place_res_ops.v and
place_res_view.v until U2/U3), because of the blocker below. The one definition not spelled out
in union-views.md:

```coq
Definition uplain_out (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) (X: list nat)
    (fbs: list fbyte) : Prop :=
  ∀ k fb, fbs !! k = Some fb → k ∉ X →
    (∀ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true → ¬ syn_nocell (𝔅l !!ₗ j) →
      ¬ (union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))%nat) →
    is_plain fb.
```

**Blocker (U2, decision needed).** The producer `share_view_union` cannot prove the pin
`union_vpin UL rc rs X fbs` (nor `uplain_out`, nor the guard of `ubytes_out l X fbs`) as
union-views.md §2.1 plans ("`bπ := λ π, bt_bytes (tπ π)` from `union_cpins` and
`union_tpin`"). `union_tpin` ties the tree bytes to the storage bytes `fbs` only at `ufree`
bytes (no valid field covers them); inside the range of a valid field the tree bytes are the
field's tree bytes `bt_bytes (tπs j π)`, and nothing in `union_cnode` relates them to `fbs`
(`union_frest`, `union_cpins`, `union_tdep`, `union_msep`, `uxnd` do not either). The relation
is held only by the fields' resources: the tokens `bkfb (γ :: bk)` of their leaves agree with
the slots (`bkslots_agree`). Today's leaf branch does this for `OfTy` fields only (the `FA`
fact, place_res_view.v:2085). The IH (`share_view_stmt`) returns only the field's view, which
hides its bytes, so the guard of the field's bytes is not available either. This is the same
gap as in the focus form, moved to the producer. Options:
- (C, recommended) Strengthen the internal `share_view_stmt` (place_res_view.v:1301): besides
  the view, it returns the bytes of the place outside its exclusive bytes, as `shrin_share`
  returns `node_xsview`: `∃ fbs, ⌜∀ π k, k ∉ lty_excl lt → bt_bytes (bπ π) !! k = fbs !! k⌝ ∗
  ⌜length fbs = …⌝ ∗ ⌜syn_nocell 𝔄 → plain outside lty_excl lt⌝ ∗
  @[κ] &&{↑NllftG; g'+1}&&> ubytes_out l (lty_excl lt) fbs`. Every case of the producer
  proves it from its own resources (leaf: the frozen `fbs` and `bkfrz_lend`; blocked leaves:
  everything is exclusive; box/uniq: the pointer cell; struct/sum/array/slice/concat: the
  children and the padding/rest guards; union: per byte, from the first covering valid field
  (whose relative position is not exclusive since `k ∉ X`) or from the slots, exactly as the
  union case of `shrin_share`, place_share_comp.v:1567–1600). The union view's `fbs` is then the
  tree bytes, and the pin follows from `union_cpins`. Internal only; nothing printed changes.
  Extra effort: about 1.5–2 days (every case of `share_view_*`, plus `share_view_fstmt` if
  fat positions can hold a union field).
- (A) A new internal lemma by induction on `ltype_obownb` at the backend `γ :: bk` ("outside
  its exclusive bytes, the tree bytes of a place are referenced at the backend"), used inside
  the borrow as today's `FA` (`llftl_bor_iff` with a pure conjunct). Risks: nested unions (the
  inner storage holds its deposited bytes inside `vc_sto`, which is not opened by a pure
  entailment) and compound shared-blocked nodes (`shrblk_bown`). About 1–1.5 days if it works.
- (V-a′) Give up whole-union view reads/shares with non-`OfTy` fields (keep the single form
  with the pin only for `OfTy` fields, or keep today's two forms): E4/E5 in views (a field
  with a shared-blocked subfield) are then not provable; R2b is still possible.

**Orchestrator decision on the U2 blocker (2026-12-07): option (C).** Strengthen the internal
`share_view_stmt` (place_res_view.v) to also return the place's bytes outside its exclusive
bytes (constant in the prophecy, plain when cell-free, guarded by
`@[κ] &&{↑NllftG; g'+1}&&> ubytes_out l (lty_excl lt) fbs`), every producer case proving it
from its own resources, the union case building its guard byte by byte (first covering field
or slots, as place_share_comp.v's union case); the view's bytes are the tree bytes and the pin
follows from `union_cpins`. Nothing printed may change from this.

## Stage U: second blocker, in (C) (2026-12-07, STOP; decision needed)

No `.v` change is committed. U1 is unchanged and saved as `~/vb-scratch/ltype-U1.patch`
(it applies cleanly to HEAD and `ltype.vo` builds with it; the worktree was reset to HEAD).

**Finding.** The guard of (C) and of `view_union` (union-views.md §1) is at `@[κ]`, the
lifetime of the view. It cannot cover the bytes of a **shared-blocked** node inside a valid
field, and those bytes are not exclusive (`lty_excl (ShrBlocked lt α) = lty_excl lt`, `[]` for
a leaf). In the borrow `&{κ}` of a shared-blocked leaf, the bytes are only guarded at the
share lifetime α (`bytes_xgrd (llft_alive α) …`, `share_view_shrblk`, place_res_view.v:1532),
the rest is the inheritance `[†α] ={lazyB}=∗ ofty_owned_atb …`; a compound shared-blocked node
has `shr_zsview α …` (`share_view_shrblk_cpd`). Its view is accordingly at `κ ⊓ α`. Nothing
relates α and κ (in E4/E5, `x0 = &(*p).a.x.0` is shared at a β shorter than the view's κ).
So `@[κ] &&> ubytes_out l X fbs` is not provable for a union with a shared-blocked subfield,
which is exactly the case of E4/E5 in views (D17's goal). The consumer (§2.4, step 4) does
not need `@[κ]`: it weakens every guard to `@[κ ⊓ lty_rlft U]` anyway.

Options (all internal; nothing printed changes):
- **(C1, recommended)** The same as (C), with the guards at `κ ⊓ lty_blft lt`, where the new
  internal `Fixpoint lty_blft` (ltype.v, before `lty_view`) is the intersection of the share
  lifetimes of the shared-blocked nodes of the bytes of a place, without crossing pointers:
  `ShrBlocked _ α => α`; struct/sum/array/concat/as-slice/as-array: `⊓` of the children;
  union: `⊓` of the valid children; pointers (`OwnPtrLty`, `UniqLty`, `ShrLty`) and the other
  leaves: `static`. `view_union` gets the lifetime of its fields' bytes from `lty_view` (as
  it gets `Xs`): `@[κ ⊓ foldr (⊓) static (lty_blft of the valid fields)] &&{↑NllftG; g+1}&&>
  ubytes_out l X fbs`. The consumer needs `lty_rlft lt ⊑ lty_blft lt` on vcleaf places, a
  small lemma by induction (no sums in `lty_vcleaf`; at a box `lty_blft = static`). Extra
  effort: about 0.25 d over (C).
- (C2) Per-byte lifetimes in the strengthened statement (each byte guard at its own
  lifetime): no advantage over (C1), more bookkeeping.
- (C3) Keep (C) at `@[κ]` and restrict whole-union view reads/shares to unions without
  shared-blocked bytes: E4/E5 in views are then not provable (D17's goal in views is lost; R2b
  remains possible).

**Implementation plan for (C), worked out before the blocker (valid for (C1) with the lifetime
changed).** To keep the ~21 producer cases cheap, the extra conclusion is stated per byte, so
compound cases only shift indices and never combine guards (only the union combines them, once,
into `ubytes_out`, by `guards_big_sepL_mfp` + `mfp_gfb`, place_share_comp.v:1018/1035 — move
them to place_res_view.v or a shared file):
```coq
Definition sv_bytes (κ: lft) (X: list nat) (nc: Prop) (tπ: proph btree) (n g: nat) (l: thin_ptr) : iProp Σ :=
  ∃ fbs, ⌜length fbs = n ∧ (∀ π, length (bt_bytes (tπ π)) = n) ∧
           (∀ π k, k ∉ X → bt_bytes (tπ π) !! k = fbs !! k) ∧
           (nc → ∀ k fb, k ∉ X → fbs !! k = Some fb → is_plain fb)⌝ ∗
    □ ∀ k fb, ⌜k ∉ X⌝ → ⌜fbs !! k = Some fb⌝ → @[κ] &&{↑NllftG; g}&&> gfb (l +ₗ k) fb.
(* share_view_stmt: … G ∗ lty_view … ∗ sv_bytes (κ (⊓ lty_blft lt)) (lty_excl lt) (syn_nocell 𝔄)
   bπ (syn_vbsize x) (g'+1) l *)
```
- Helpers: exclusive places (`∀ k < n, k ∈ X`: UniqBlocked, RsvBlocked; `guards_true`);
  leaves from a guard of `bkfrz` (`guards_bytes_frz_b` with `bk_wf`, `bytes_frz_g_split`,
  `bytes_frz_g_nocell_plain`, bytes_backend.v:227; lengths from `ltype_bown_len`,
  bown_obs.v:1952); pointer cells (`ptr_bcell_view` + `ptr_vcell_atb_grd`); composition
  lemmas over `bt_mid` (sum, `enum_rest_atb_grd`), `bt_app` (concat), `elems_tree` (array,
  slice), `bt_fill` (struct, `struct_vpad_atb_grd` for the padding; `bt_slice_fill_zip`,
  bytes_layout.v:1385), each a list-index lemma plus a reindexing of the per-byte guards.
- `share_view_fstmt` is unchanged: union fields are sized, so they are never at a fat
  position; `share_view_fstmt_sized` (UniqBlocked, RsvBlocked) adds the exclusive helper, and
  `share_view_fstmt_nonleaf` drops the extra conclusion.
- The union case: `fbs' := bt_bytes (bπ inhabitant)` (constant outside `X` by `union_tpin`:
  free bytes are the storage bytes, bytes in a valid field `j` are field `j`'s, and
  `k ∉ X → k - offset j ∉ lty_excl lt_j` by `elem_of_union_excl`); `union_vpin` with
  `bπ := λ π, bt_bytes (tπ π)` from `union_cpins`; `uplain_out` from `union_frest` (free bytes)
  and the fields' `nc` facts; the guard per byte from the first covering valid field, or from
  the slots (`bkslots_grd_gfbytes` at `k = 1`) at free bytes; the union's own `sv_bytes`
  is the same data.

## Stage U as implemented (commit 87fe1664; orchestrator decision C1)

Orchestrator decision (record): C1 — (C) with the guards at `κ ⊓ lty_blft lt`, internal only.

- ltype.v (U1, from `ltype-U1.patch`, plus C1):
  - `lty_blft` (Fixpoint): `ShrBlocked _ α => α`; struct, union (valid fields): `⊓` of the
    children; sum, array, as-slice, as-array: the child; concat: `⊓`; others (pointers,
    leaves): `static`. `ults_blft lts` (the union case), `lty_blft_union`.
  - `lty_vknown` (Fixpoint, internal): the places whose bytes outside their exclusive bytes are
    tied to their byte tree in the view: sized `OfTy`/`UniqBlocked`/`RsvBlocked`/`ShrBlocked`
    nodes, boxes, sized structs of such places, unions of such places; `false` for everything
    else (sums, unique borrows, shared references, slice places, `AsSliceLty`, …).
    `ults_vknown`, `lty_vknown_union`.
  - `view_union κ β UL Xs nu cs p r d g tid l` (the single form of union-views.md §1, with two
    changes): the set of bytes outside which the bytes are tied is an existential `X` with
    `nu → ∀ k, k ∈ X → k ∈ union_excl UL 𝔅l Xs` (so a union whose fields are all known has
    `X ⊆` its exclusive bytes, and `X = []` for vcleaf fields once `lty_vcleaf_excl` is
    proved); the guard is `@[κ ⊓ β] &&{↑NllftG; g+1}&&> ubytes_out l X fbs`. `lty_view`
    passes `β := ults_blft lts`, `Xs := ults_excl lts`, `nu := ults_vknown lts`.
  - `uvrole`, `union_rest_grd`(`_later_mono`) deleted; `lty_no_opened` without UP-d26's
    disjunct (R2b).
- place_res_view.v (U2):
  - `sv_bytes_at κ X nc bπ n g l` (the bytes `bπ` of size `n` constant outside `X`, plain
    there if `nc`, each guarded at `κ`, at the values `bπ inhabitant`), `sv_bytes κ Xe nu …`
    (`∃ X`, `nu → X ⊆ Xe` below `n`), `lty_sv κ g lt x bπ l` (`sv_bytes (κ ⊓ lty_blft lt)
    (lty_excl lt) (lty_vknown lt) (syn_nocell 𝔄) …` and the length of the byte state for a
    sized place). Helpers: `sv_bytes_excl`, `sv_bytes_unknown`, `sv_bytes(_at)_mono`,
    `sv_bytes_at_proph`, `bytes_frz_sv`, `gfbytes_grd_gfb`, `bytes_frz_grd_gfb`, `xins`,
    `sv_bytes_at_insert` (a field inserted into the bytes of a node), `pad_sv`,
    `fields_sv`/`fields_sv_fill` (the bytes of a struct), `lty_vknown_sized`,
    `ults_blft_incl`, `union_vx`, `elem_of_union_vx`, `elem_of_union_excl_2`,
    `bor_big_sepL_share`. `guards_big_sepL_mfp`, `mfp_gfb` moved here from
    place_share_comp.v.
  - `share_view_bstmt lt` = `share_view_stmt lt` with `∗ lty_sv κ (g'+1) lt x bπ l` in the
    conclusion (`share_view_bstmt0`: the same with the length of the byte state as a
    hypothesis, given by `share_view_bstmt_len` from `ltype_bown_len`);
    `share_view_bstmt_stmt` (drop), `share_view_stmt_bstmt` (unknown or all-exclusive places).
  - Producers proved directly: `share_view_ofty` (`leaf_share_view_atb` now also returns the
    guard of the frozen bytes), `share_view_shrblk` (leaf; plainness from the byte
    observation, `proph_obs_sat` + `pbrel_nocell_plain`), `share_view_shrblk_cpd` (sized:
    from `shr_zsview`; unsized: unknown), `share_view_own` (the pointer cell),
    `share_view_struct` (`fields_bshare_view`, padding + fields by `fields_sv_fill`),
    `share_view_union` (all valid fields shared in parallel; the union's bytes per byte:
    the first covering valid field, or the slots; the view's pin from `union_cpins`).
    Exclusive leaves: `share_view_uniq_blocked`, `share_view_rsvblk` via
    `share_view_stmt_bstmt`. The other cases keep `share_view_stmt` and are lifted with
    `share_view_stmt_bstmt` (unknown) in `lty_share_view_gen`, whose first component is now
    `share_view_bstmt`. The old `share_view_gstruct` is gone (only u = false is needed).
  - `lty_view_depth_mono`, `lty_view_guard_proph`: the union case of the single form.
- place_res_ops.v (U3, restricted):
  - `pctx_uhole` replaced by `pctx_unode K` (a step into a union field anywhere on the path).
    `view_pctx_acc`'s closer premise is `pctx_unode K = false ∨ lt' = lt ∧ p' = p ∧ r' = r`:
    below a union step the hole is closed only as it was (reads and shares in views always
    close it so). The union case has one branch (the view of field `i` among the views of
    the valid fields; the closer keeps `X`, `fbs`, the guard).
  - `unblock_tctx_oplace_res` (internal; only examples/place_res.v uses it, with no union on
    the path) requires `pctx_unode K2 = false` instead of `pctx_uhole K2 = false`. This is an
    internal restriction (no unblock below a union inside a resolved view, also not below a
    box below a union), to be lifted by U3 proper (union-views.md §3).
  - `view_pctx_valid_pure`: one branch.
- Gate after this commit: `make -j16 vos && make -j16 vok` clean, no `Admitted`.
- Printed changes so far: `lty_no_opened` (R2b, a weakening). Nothing else printed changed.

## Stage U3 proper as implemented (2026-12-08)

Orchestrator decision on the AsSlice point (record): option (a), make slice places known in the
producer (`share_view_array`, `share_view_concat`, `share_view_asslice` gain `sv_bytes`;
internal), so that `vcleaf_union` needs no AsSlice exclusion. Not done yet (U4).

- ltype.v (internal): `view_union` also records `union_msep UL rs` (the masks of the valid
  fields are separate, as in `union_cnode`); `union_vpin` also fixes the length of the bytes
  (`∀ π, length (bπ π) = union_size`). `share_view_union` provides both (from `union_cnode` and
  the length of the byte state).
- place_res_view.v: `leaf_share_vview_at` also returns the guard
  `@[κ] &&{↑NllftG; 1}&&> vbytes_frz ty l x fbs` (internal; its other caller drops it).
- place_res_ops.v:
  - `view_pctx_acc` has two closers, as a conjunction: the old one (unchanged, `pctx_unode`
    premise for a changed hole below a union), and a bytes-updating closer: a new hole `lt'`
    with new bytes `fb` (premises `hole_bok lt lt' r' (syn_vbsize (pctx_get K x)) fb`,
    `prfn_pmeta r = syn_pmeta (pctx_get K x)`, the validity of the root, and a guard
    `@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> gfbytes (hole location) fb`) closes the view at
    `pctx_rfn K (pctx_bset K x 0 fb) ζm q r'`. At a union step in the region of the hole the
    bytes `fb` replace the hole's range of the union's bytes, the range leaves `X` (or, if the
    fields are not known, joins `X`), the pin is re-proved (`union_vpin_bset`: masks of the
    other fields are `None` there by `union_msep`, the new hole has no mask,
    `prfn_bmask_plug`), plainness from the hole's (`lty_vknown_plug_region`); below a pointer
    the union is unchanged (`prfn_bmask_noreg`). Callers in place_read.v/place_share.v take
    the first closer (`[Cl _]`).
  - New helpers: `hole_bok`, `lty_blft_plug_eq`, `lty_vknown_plug_eq`,
    `lty_vknown_plug_region`, `pctx_slft_region`, `pctx_hfits_ufit`, `ubytes_out_grd_gfb`,
    `union_vpin_bset`, `view_pctx_umsep(_pure)` (the views give `pctx_umsep`),
    `pctx_bset_bfree` (a box/union-free refinement records no bytes: `pctx_bset` is the
    identity), local list/fold lemmas.
  - `unblock_tctx_oplace_res` (internal): the premise `pctx_unode K2 = false` is **dropped**
    (no union premise at all; at memory-model 88dafd7e it had `pctx_uhole K2 = false`, so the
    lemma is now weaker than there). Its relation's third conjunct is
    `∃ fb, x'.1.2 = pctx_set K x.1.2 (uniq_bor_set_current y (pctx_bset K2 (pctx_set K2
    (uniq_bor_current y) (pctx_get K2 (uniq_bor_current y'))) 0 fb))` (the final bytes written
    into the unions of the region of the leaf). The proof uses the bytes closer with the bytes
    of the inheritance; the resolution observation (`res_upers`) uses `pctx_bset_bfree`.
    examples/place_res.v: one premise fewer.
- Gate after U3: `make -j16 vos && make -j16 vok` clean, no `Admitted`. Printed changes from U3:
  none (`view_union`, `union_vpin`, `view_pctx_acc`, `unblock_tctx_oplace_res`,
  `leaf_share_vview_at` are internal).

## Stage U4 (view part) as implemented (2026-12-08)

Decision (a) (slice places known) and the view part of U4. `crleaf_union` is **not** added yet:
`lty_crleaf` is one mutual inductive with one combined scheme, so a union constructor forces the
union case of `crleaf_bread_gen` (Owned reads, blocker 2) in the same step; it moves to stage R
(below). Without it, whole unions are shared in views (`pctx_vcsleaf`), but not read
(`lty_rleaf_comp` needs `lty_crleaf`).

- ltype.v (internal): `lty_vknown` is true for `ArrayLty n lt'` (sized element type, known
  element), `ConcatLty` (both parts known), `AsSliceLty` (known slice place); a known struct
  also needs sized fields (`syn_sized 𝔅 && lty_vknown lt` per field: a non-tail struct may
  syntactically have a slice field). `SliceLty`, `AsArrayLty` stay unknown (not needed:
  `slty_vcleaf` has only arrays and split slices).
- place_res_view.v (internal):
  - `syn_nocellv` (the values embed no cells; for a slice, its elements), `syn_nocellv_of`,
    `syn_nocellv_sized`. `lty_sv`'s plainness flag is `syn_nocellv 𝔅`, its length conjunct
    holds for `syn_sized 𝔅 ∨ lty_vknown lt`.
  - `share_view_bstmt_len` has the premise `lty_vknown lt → syn_sized 𝔄`;
    `share_view_stmt_bstmt`'s second disjunct carries it.
  - `share_view_array`, `share_view_concat`, `share_view_asslice` are `share_view_bstmt`
    (`sv_bytes_at_app`, `sv_bytes_app`, `sv_bytes_elems`, `sv_bytes_excl_mono`,
    `sv_bytes_nc_mono`, `sv_bytes_proph`, `elem_of_arr_excl`, `length_concat_const`);
    `bor_big_sepL2_share`'s conclusion depends on the element trees. `lty_share_view_gen`
    uses them directly. `lty_vknown_sized` deleted; `foldr_inter_incl` no longer `Local`.
- place_res_ops.v:
  - `hole_bok`'s plainness is for `syn_nocellv 𝔅`; `lty_vknown_plug_region` takes `pctx_in K x`
    and concludes `syn_nocellv 𝔄 → syn_nocellv 𝔅` (through an `AsSliceLty n` step the hole is in
    a nonempty slice, `pctx_sstep_vlen`, so `n ≠ 0`); `syn_vlen`.
  - Printed: `lty_compb (UnionLty …) = true`; `lty_rlft (UnionLty _ _ lts)` = `foldr (⊓) static`
    over the valid fields' `lty_rlft`; `lty_vcleaf` has `vcleaf_union UL tyl lts :
    ultys_vcleaf 𝔄l lts → lty_vcleaf _ (UnionLty UL tyl lts)` with the fourth mutual
    `ultys_vcleaf` (nil; `None`; `Some lt` with `syn_nocell 𝔄` and `lty_vcleaf 𝔄 lt`).
  - Internal: `vcleaf_facts_gen` (no exclusive bytes, `lty_vknown` if sized,
    `lty_rlft lt ⊑ lty_blft lt`); `vcleaf_view_gen` (statement `vcleaf_vstmt`) also gives the
    masks of the refinement (`None`; `rfn_snone` for slice places), and its union case
    (§2.4 of union-views.md: `X` empty, chunks of the view's bytes, field guards combined with
    the union guard by `guards_and_pure_list` + `gfbytes_and_agree`, fold by
    `bytes_frz_g_union_fold_all`, `union_ty_shr_all`); `guards_and_pure_list`, `smask_none`.
    `union_excl_nil`, `lty_shrinb_excl`, `union_ty_shr_all` moved here from
    place_share_comp.v. New imports: `lty_forget` (`prfn_bmask_union_none`), `factoring_props`.
- place_share_comp.v: the caller of `vcleaf_view_gen` drops the masks.
- Manifest: descriptions of `lty_rlft`, `lty_vcleaf`.

## Stage R (owned part) as implemented (2026-12-08)

- place_res_ops.v (printed): `lty_crleaf` has `crleaf_union UL tyl lts : ListCopy tyl →
  ultys_crleaf 𝔄l lts → lty_crleaf _ (UnionLty UL tyl lts)` with the fourth mutual
  `ultys_crleaf` (nil; `None`; `Some lt` with `syn_nozcell 𝔄` and `lty_crleaf 𝔄 lt`), as
  planned; four-way `Scheme`/`Combined Scheme`. `crleaf_vcleaf_gen` has a fourth conjunct
  `ultys_crleaf 𝔄l lts → forallb syn_nocell 𝔄l → ultys_vcleaf 𝔄l lts` (the union case gets
  `forallb syn_nocell` from `list_copy_nocell`).
- place_read.v (internal):
  - `crleaf_copy_gen`: fourth conjunct `HForall (λ 𝔅 ol, ∀ lt, ol = Some lt → Copy (lty_fold lt))`;
    the union case by `union_copy` and the new `TCHForall_of_lookup` (`uftys_hlookup`).
  - `crleaf_bread_gen` is restated with `crleaf_bstmt lt` (new Definition): `bk` and `iv` are
    quantified in each conjunct; the conclusion starts with the mask of the refinement
    (`⌜∀ n π, prfn_bmask (lty_rfn lt y ζm q) n π = replicate n None⌝`; for fields `pforall`,
    for slice nodes `rfn_snone`), and the bytes guard is `bytes_xgrd … (bt_bytes (tπ inhabitant))`
    (fields: `fields_frz_xgrd … ((λ tπ, bt_bytes (tπ inhabitant)) <$> tπs)`; `slice_rgrd` takes
    the tree and gives `∃ fbss` with `bt_bytes (tπ inhabitant) = concat fbss`, element lengths,
    and per-element `bytes_xgrd`). Struct by `bytes_xgrd_struct_r`, array place by
    `bytes_xgrd_array_r`, split slices by `big_sepL2_app`. The union case (on `union_cnode`):
    the valid fields read in parallel at `γ :: bk` (new `big_sepL_cread`), `R` = their `R`s and
    the slots; the chunks from `union_cpins` with the masks; the guard of the bytes byte by byte
    (first covering field, or the slots) and the cells by `bytes_frz_g_union_fold_all` (as in
    `shrin_share`); ghost ownership by `union_gho_own_fin`. `big_sepL2_cread` also returns a pure
    fact per element and its outputs depend on the trees. `crleaf_bown_read` keeps its
    statement (derived). `mfp_bytes_frz_g_syn` moved here from place_share_comp.v; new
    `foldr_inter_incl_1`. New imports: `finite`, `bmask_plug`, `bytes_exact`, `lty_forget`.
- Examples (new file `examples/union_copy_read.v`, `V`, `U` as in union_exact_share.v,
  `u.a.x.0` shared at `α`), instruction level (`type_read_place_instr` with `lty_rleaf_comp`,
  `type_share_place_instr` with `pctx_vcsleaf`): `read_ua_own`, `read_u_own` (E4 owned, one and
  two levels), `read_ua_uniq` (`p: &mut U`), `read_ua_uniq_box`, `read_u_uniq_box`
  (`p: &mut Box<U>`), `share_u_view`, `read_u_view`, `share_ua_view`, `read_ua_view` (in the view
  of a resolved `&mut U`). Manifest: nine `!assumptions` lines, the `lty_crleaf` description.

## Closing state (2026-12-08, after the U5 examples)

- Full `make clean && make -j16` at `df3b8481`: clean (exit 0, no `Admitted`). After the U5
  examples: `make -j16 vos && make -j16 vok` clean, `examples/union_res_view.vo` built;
  `make interface-axioms`: accepted axioms only (207 theorems, the two union_res_view examples
  included).
- `tools/unused_items.py`: newly unused items deleted (`ults_nsome`, `ults_nsome_set_pos`,
  `ults_nsome_zero`, `ults_nsome_set_le` after R2b; `lty_blft_union`, `lty_vknown_union`;
  `bytes_grd_same` after the `crleaf_bread_gen` rewrite; `pctx_is_hole`, `pctx_plug_ofty_hole`);
  only `pctx_wty_moved_strong` remains (pre-existing).
- Statement-level diff of design_docs/interface.md vs memory-model `88dafd7e` (besides line
  numbers, the header, descriptions and the example entries):
  - `lty_shrinb`, `UnionLty`: `u = true ∧` dropped (stage S; weakening).
  - `pctx_rleaf`, `PResUniq`: `lty_vrleaf K lt` → `lty_not_rsv lt` (R0, decisions (1)–(3);
    weakening); `pctx_vcsleaf`: `pctx_no_ptr K ∧` dropped (R0 (2); weakening); entries
    `lty_no_reserved`, `lty_vrleaf`, `pctx_no_ptr` removed, `lty_not_rsv` added (R0 (3)).
  - `lty_compb`: `UnionLty _ _ _ => true`; `lty_rlft`: the `UnionLty` case (intersection of the
    valid fields' `lty_rlft`) (decision 1 (a), approved 2026-12-07 (4)).
  - `lty_vcleaf`: `vcleaf_union` and the mutual `ultys_vcleaf` (union-views.md decisions,
    U4; weakening of the readable/shareable places).
  - `lty_crleaf`: `crleaf_union` and the mutual `ultys_crleaf` (stage R, the planned
    definitions; weakening).
  - `lty_no_opened`, union case: UP-d26's disjunct `(ults_nsome lts <=? 1) || all OfTy` dropped
    (R2b, union-views decision (4); weakening).
- U5 examples (new file `examples/union_res_view.v`, `typed_body` level, explicit types,
  `tyapply`/`tyexact`; `U { a: (u32, u32), b: u32 }`, `W { a: (u32, u32), b: (u16, u16) }`):
  - `unblock_read_type` (`x: Box<&mut U>`, `a` valid): (IL) of `b`, (U) at `a`,
    `r = &mut (*x).a.0`, resolve `x` (`lty_res_uniq_cpd`), `*r = 5`, `end r` with
    `unblock_tctx_oplace_res` at `K2 = PUnionF … (PField …)` (below the union), then
    `let c = *x` (`type_read_place_instr`, `lty_rleaf_comp`, `crleaf_union`) and the drop of
    `x`. The spec gives `c.a = Some (5, (*x).a.1)` and `c.b = None` (from the unblock relation,
    `pctx_bset`, and the resolution of `r`); the chunks of `c` are those of the unblock relation
    (`∃ fb`, not stated in the spec).
  - `giveup_two_type` (`w: &mut W`, both fields valid): (U), both fields unfolded as structs,
    `&(*w).a.0` at `β`, `&(*w).b.0` at `δ`, then `type_giveup_vplace_uniq_instr` with two
    non-`OfTy` valid fields (R2b), `end δ`, `end β`.
  - `tools/unused_items.py`: only `pctx_wty_moved_strong` (pre-existing). The interface diff is
    unchanged (only the generated header: HEAD, file counts, 207 checked theorems).
- All U5 examples of union-views.md §6 are done; D17 is ready for the closing full build and the
  single merge (not done: no merge on this branch until approved).

## Next steps (from U4)

1. Stage R, owned part (blocker 2, "Stage R: blockers found" point 2) together with
   `crleaf_union`: `lty_crleaf` gets `crleaf_union UL tyl lts : ListCopy tyl →
   ultys_crleaf 𝔄l lts → lty_crleaf _ (UnionLty UL tyl lts)` with a fourth mutual
   `ultys_crleaf` (nil; `None`; `Some lt` with `syn_nozcell 𝔄` and `lty_crleaf 𝔄 lt`), the
   schemes (place_res_ops.v), `crleaf_vcleaf_gen` (the valid fields are `NoCell` by
   `list_copy_nocell`: state the `ultys` part as `forallb syn_nocell 𝔄l → ultys_vcleaf`),
   `crleaf_copy_gen` (place_read.v:368: `union_ty` is `Copy` from `ListCopy`), and the union
   case of `crleaf_bread_gen` (place_read.v:463; strengthen every case to give the guard of
   `bytes_frz (lty_fold lt) l y (bt_bytes (tπ inhabitant))`, as planned in point 2).
2. U5 examples: E4/E5 in views (shares of a union in a resolved `&mut U` view while a field
   below is shared; reads once step 1 is done), unblock-then-read, R2b give-up with two
   non-`OfTy` valid fields; `!assumptions` lines.
3. E4–E5 owned / `&mut U` / `&mut Box<U>` (stage R examples).
4. Closing: `make clean && make -j16`, `make interface`, `make interface-axioms`,
   `tools/unused_items.py`, the statement-level interface diff vs 88dafd7e. Push; no merge.

## Next steps (stage R, before stage U)

1. Stage R (decision 1 (a) without its `lty_vrleaf` part, as approved), on `union-d17`:
   - place_res_ops.v: `lty_compb (UnionLty …) = true`; `lty_rlft (UnionLty _ _ lts)` = the
     intersection of `lty_rlft` over the `Some` entries of `lts`; `lty_crleaf` with a union
     constructor over a new mutual `ultys_crleaf` (fields without zero-sized cells, valid
     children `lty_crleaf`), likewise `lty_vcleaf`/`ultys_vcleaf`; update the `Scheme`s and
     `crleaf_vcleaf_gen`; the union case of `vcleaf_view_gen` (leaf form: `view_leaf` of the
     folded union gives `shr_view`; focus form: `union_rest_grd`, the IH at
     `l +ₗ union_offset` with validity from `union_offset_bound`, and the multi-entry fold
     `bytes_frz_g_union_fold_all` with footprints / `guards_big_sepL_mfp`, as in the union
     case of `shrin_share`, place_share_comp.v:1462–1676). `lty_no_reserved` (internal) is
     `False` at unions after the `lty_compb` change; check `lty_rleaf_rfn`/`lty_rleaf_shared`.
   - place_read.v: `crleaf_copy_gen` (`union_ty` is `Copy` when its fields are) and the union
     case of `crleaf_bread_gen` on `union_cnode` (the children's taken-out resources `R`, the
     slots of the storage, the bytes byte by byte and the cells, modelled on the union case
     of `shrin_share`).
   - Fallout of `lty_compb`/`lty_rlft` in place_share.v (`lty_vslft`, `pctx_rsleaf`) and
     place_read.v (`lty_rleaf_comp_inv`, `lty_compb_shrblk`).
   - Examples E4–E5 (vrleaf-removal.md §4) in examples/union_exact_share.v or a new file:
     `let c = u.a` while `x0 = &u.a.x.0` lives (one and two levels, `Owned`), the same inside
     `p: &mut U`, and `p: &mut Box<U>` reads (`let c = (**p).a`, `let c = **p`); explicit
     types, `tyapply`/`tyexact`; one `!assumptions` line each.
2. Closing for D17: `make clean && make -j16`, `make interface`, `make interface-axioms`,
   `tools/unused_items.py`, the statement-level interface diff above extended with stage R.
3. Not merged; branch `union-d17` pushed to `share`.
