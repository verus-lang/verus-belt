# Union counting (`union-counting`): handover

Branch `union-counting` (worktree `~/verus-belt-union3`), on top of
`union-places` (`a3cf0296`) and the design docs (`27b7a08e`). Plan: `design_docs/union-counting.md`
(revision 3, §8.3 stages). Background decisions: `design_docs/union-places-handover.md`
(decisions 1–51, "UP-dN"). Workflow: `verus-belt-tools/AGENT-WORKFLOW.md`. Stage gate:
`make -j16 vos && make -j16 vok`; one merge into memory-model at the end (full `make clean &&
make -j16` before it).

## Status

| stage | state |
|---|---|
| P1 (D10) | done (decisions 1–3; gate `make -j16 vos && make -j16 vok` clean); spec change of decision 2 accepted |
| P2 (D8) | **skipped for now** (decision 6): (I)/(IL) keep `NoCell (𝔄l !!ₗ j)`; cells revisited after the counting change |
| P3 (D9) | done (decision 7; gate `make -j16 vos && make -j16 vok` clean); `get_a`, `shr_cell` specs restored |
| C0 | done (decisions 8–9; `make -j16 vos && make -j16 vok` clean): `guarding/lib/vcounting.v`, `typing/bytes_backend.v`; nothing uses them yet |
| C1 | done as far as the dependency order allows (decisions 10–12): `typeG`/adequacy Σ, `bytes_backend.v` leftovers; ltype.v (`ltype.vo` built); place_union_pool.v deleted; lpath.v (`lpath.vo` built); lty_wf.v (flag removed, broken at one case until C2); downstream renames. Next: C2 ("C1 end state and next steps" below) |
| C2 | done (decisions 13–39): steps 1–5, the exclusive access through the whole context (decision 37) and the "already exclusive" variant X1 (decision 39) |
| C3 | **done** (decisions 40–65; gate `make -k -j16 vos && make -k -j16 vok` at `d2a97b84`: only place_union.v (C4) and the examples compound_box_union.v, opened.v (C5) fail, and the union examples that import place_union.v are not checked; see "C3 done; C4 plan") |
| C4 | **done** (decisions 66, 67; 67 needs approval; `make -k -j16 vos && make -k -j16 vok` clean except the examples compound_box_union.v (:142), opened.v (:247), union_pool.v (imports the deleted place_union_pool), union_tail.v (:53) (vos and vok), union.v (:145), union_box.v (:98), union_cells.v (:104) (vok: the old (U) premise); all C5; see "C4 done; C5 plan") |
| C5 | done (decisions 68–73; see "C5 status and next steps"): all old union examples ported (union_cells.v by decision 71), node (I), examples/union_counting.v, union_counting_nested.v, union_counting_cells.v done; full rebuild, interface, axioms, unused items, interface diff done; ready to merge |

## User decisions

- D1 (a): the counting design (approved 2026-12-05).
- D2–D13 as recommended in `union-counting.md` §9 (approved 2026-12-05), in particular D8 (A):
  invalidating a field with cells forgets its cells; the spec quantifies over the new plain bytes
  at the label positions (`ufield_forget`).
- The constructor shape changes are approved: `UnionLty` loses `ushr`; `PUnionF`'s siblings
  become `hlist (option lty)`.
- D10: approved direction is premise weakening only (delete `NoCell (𝔄l !!ₗ i)` of U-6/(W0)).
- D11: one branch, one merge into memory-model at the end.
- D14: no (keep whole-range apartness in `union_fok`).
- D15: later (`PctxUExclB` on demand).
- D16 (a): exclusive holes containing unfolded unions are converted (`lty_tokconv := lty_forget`).
- D17: queued after the merge.
- Decision 59 (approved by the user directly, 2026-12-07): decision 54 confirmed (`lty_res` at
  the hole's backend, with `lty_res_excl`); decision 55 → (F1): `type_forget_place_instr` gains
  `` `{!PctxMoveNoCell K} ``; decision 57 → (S1): a computed premise, roughly
  `pctx_xseen K → ∀ j, lty_excl (lts +!! j) = []` (trivially true without an unfolded union
  above the hole), on `tctx_oplace_sum_sumany`, `tctx_oplace_sumany_sum`, `tctx_oplace_sumany_map`,
  `tctx_incl_oplace_sumany_elim`, `tctx_fold_oplace_sumany`, `unblock_tctx_oplace_sumany`.
- Decision 64 (approved by the user directly, 2026-12-07): decision 61 confirmed
  (`tctx_oplace_change_fhole` and `vplace_ghost_oplace_fhole` gain `pctx_xseen K = false`);
  decision 62 → (D1′): `type_borrow_droppable_place_instr` and `type_borrow_droppable_box_instr`
  gain `` `{!PctxUExcl K} ``; decision 63 (1): `type_case_oplace_sumany` gains the
  `PctxNoExcl K (hcmap … lts)` premise (a seventh S1 rule). Decision 63 (2) (coordinator,
  internal): (P2), a read-only guard-based peek at any backend.

## Implementation decisions

1. **P1: the split for a field write (`bytes_frz_union_forget_split`, place_union.v).** A
   cell-aware join was not needed: `bytes_frz_union_fold_exact` (bytes_exact.v) already folds a
   field with cells (`union_frepr_ponly`, the cell entry `ucell_of i fvy`). What U-6/(W0) needed
   is the split of the old union bytes when the old entry `i` may hold cells: with
   `uothers_nocell i x` (the spec conjunct, unchanged), the old entry `i`, if valid, is split off
   exactly (`bytes_frz_union_split_exact'`) and its cells are moved out (`bytes_own_forget`, the
   registry `gcells_ctx` from the invariant context and one more credit of the first step); if
   `i` is not valid, all valid entries are cell-free and `bytes_frz_union_nocell_split` applies.
   The old frozen bytes of the field are returned as `fp` (`B = inr <$> b1 ++ fp ++ inr <$> b2`),
   which is all the record update (`pctx_bset`) and the chunks (`union_merge_fchunks`) need.
   No byte-layer lemma outside place_union.v changed.
2. **P1: the MiniRust-value hypothesis of the spec (public change, needs approval).** The spec of
   U-6/(W0) gives the post the fact `is_Some (syn_val (union_merge … i fb, ponly i (Some b)))`.
   For a field type with cells this is false (`syn_val` of a cell is `None`, and the chunks hold
   labels), so the rule cannot be proved for cell fields with this spec. The hypothesis is now
   `syn_nocell (𝔄l !!ₗ i) → is_Some (syn_val …)`. With the deleted premise `NoCell (𝔄l !!ₗ i)`
   the new rule implies the old one; for cell-free fields (all previous uses) the spec is
   equivalent (the examples, which ignore the hypothesis, needed no spec change). Alternatives:
   (b) `is_Some (syn_fval …)` (valid for cells too, but cell-free users must convert with
   `union_val_of_fval`), (c) both hypotheses. Recommendation: the conditional form (as done).
3. **P1: the spec conjunct `uothers_nocell i` of (W0).** Still needed in general: a valid cell
   entry `j ≠ i` has labels outside field `i`, which would stay in the rest of the new union (the
   chunks `union_merge (x.1) i fb` assume a plain rest; forgetting them changes the bytes, as in
   D8 (A)). It is redundant only when `vm` has no valid cell field other than `i` (e.g. the
   all-invalid union): there the place's pattern (`upat_p = vm`, from (U)) gives it. A pure
   weakening would be `uothers_nocell i x ∨ (∀ j ≠ i, vm !! j = Some true → syn_nocell (𝔄l !!ₗ j))`
   (computable). Not done (report only).
   **Orchestrator decision (2026-12-05):** the conditional hypothesis of decision 2 is accepted
   (the new rule implies the old one); the optional weakening of decision 3 is not done.
4. **P2: the approved spec of (I)/(IL) at cell fields is not provable in `Owned` mode (stopped,
   needs a decision).** Forgetting the cells of field `j` changes the frozen bytes of the union
   at the label positions (labels become the plain bytes `fb`; a union leaf's tree has exactly
   its frozen bytes, `leaf_bown`/`union_leaf_intro`). In `Owned` mode the hole's byte tree is
   recorded above it: a box node ties its tree to its recorded bytes
   (`bt_bytes = prfn_breg … x.1.2`, pctx_tree.v `pctx_obgown`, `POwn` case), and the chunks of
   the unions on the path record it too. A conversion of the hole with the approved value
   `pctx_set K x.1 (union_merge … j fb, pset … j None)` keeps the record (`vplace_conv`, i.e.
   `hole_ok K _ None`, allows only the same tree bytes, `hole_same`, or the prophecy overlay
   `hole_ocond None`), so the place at that value is false as soon as `fb` differs from the old
   labels: e.g. the requested example (a local `u`, `K = POwn n PHole`). Changing the record is
   the closer at `ob = Some fb`, whose value is `pctx_bset K … (union_offset j) fb` and whose
   condition `hole_ucond K (Some fb)` requires `PctxUExcl K` (as U-6/(W0)). In `Uniq` mode
   (`pctx_uend K = Some κ`, the hole is the whole referent) the approved shape is fine
   (`cpd_fold_uniq_gen` takes new frozen bytes). Options:
   (a) **recommended:** keep (I)/(IL) as they are (cell-free fields, any `K`, today's spec) and
   add companion rules for any field, with `PctxUExcl K`, spec
   `∀ fb, ufield_forget UL 𝔄l j rc fb → post (pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l rc
   j fb, pset os j None)) (union_offset UL 𝔄l j) fb, x.2)` (the shape of U-6); no existing statement
   changes; (b) one rule per form with `PctxUExcl K` and that spec (all current uses satisfy
   `PctxUExcl`, but their specs see `pctx_bset … (old slice)`, and (I) below a union field with
   valid siblings, e.g. inner fields of nested unions, is lost); (c) one rule with the premise
   `syn_nocell (𝔄l !!ₗ j) ∨ PctxUExcl K` and a spec split on `syn_nocell` (today's value if
   cell-free, the `pctx_bset` value otherwise); (d) a byte-level `hole_ucond` (changes only at
   label positions of cell entries of the path's unions, D15-like): no `PctxUExcl` needed, but a
   change of pctx_tree.v. No code of P2 was written.
5. **P2: keeping the labels of an invalidated cell field (user question, evaluated; not
   implemented).** Idea: (I) at a cell field keeps its bytes (labels `inl g` stay in `rc`), so
   the tree, the box record and the union chunks do not change (`hole_same`), no `PctxUExcl`,
   spec `post (pctx_set K x.1 (rc, pset os j None), x.2)`. What it needs and what breaks:
   - *The move rights of the orphaned cells must be kept, not leaked.* The frozen bytes of the
     union are `gfbytes` (labels: `True`) ∗ `frepr` ∗ `gcells` of `FVUnion cs ces`
     (gcont.v `gcells`, the `FVUnion` case follows `ces`). Leaking the move rights would make
     every later typed move, copy, forget or drop of the whole union unprovable (`gcont_open`,
     `gcont_forget` need the `gcells` of every label), and `frepr_union` (fvalue.v) requires
     the bytes outside the cell entries' fields to be plain. So an orphan must stay a cell
     entry `(j, fv_j)` of `ces` although `os -!! j = None`.
   - *`ces` is computed from the entries* (`union_fval … := ces ← ucell_entries ovs; …`,
     syn_type.v:993–1035), and the union's state `(rc, os)` has no room for `fv_j`. Either the
     state of `unionₛ` gets an orphan component (changes the syn type of every union: all union
     specs), or `union_fval` decodes the orphans from the chunks: a new fancy decoder
     `syn_fdecode 𝔄 fbs` by recursion on the syn type (the mty alone is ambiguous: labels over
     `MTuple [f]` are `FVCell g` or `FVTuple [FVCell g]` depending on the registry), with
     nested unions having their own orphans, and its agreement with `syn_fval`/`frepr`. Then
     `union_fok`/`uentry_okb` check the cell-free valid entries apart from the orphans too;
     `fv_cells` of the union includes them. This redoes the union part of the value layer:
     `union_fval`, `ucell_entries`, `union_fok` and their lemmas (syn_type.v:1758–1914,
     3173–3400), `syn_fval_union*`, bytes_exact.v's union cases, union_val.v, union.v
     (`union_ty`'s `ty_fval`), P1's split/join lemmas in place_union.v.
   - *U-6/(W0) as approved in P1 become unprovable* (public statements): with an orphan apart
     from the written field `i` (e.g. `a: struct { x: u32, c: PCell<u32> }` at `[0,8)`, the cell
     at `[4,8)`, `b: u32` at `[0,4)`; invalidate `a`, write `b`), the new union still has labels,
     so the accepted hypothesis `syn_nocell (𝔄l !!ₗ i) → is_Some (syn_val …)` is false; with an
     orphan partly overlapping `i` (`c: u32` at `[2,6)`), the write must forget the whole cell,
     which changes bytes outside field `i` (`[6,8)`), so the value `union_merge rc i fb` and the
     record update `pctx_bset … (union_offset i) fb` are wrong, and `uothers_nocell i` (about
     entries) does not exclude it. U-6/(W0) would need a new spec precondition (the chunks
     outside field `i` are plain, or no orphan meets `i`) and a weaker hypothesis.
   - Other effects: a union with orphans has no MiniRust value (`syn_val` maps chunks with
     `fb_plain`), so transmutes and value reads of the whole union lose it; reads of a field
     over orphan labels are excluded (the field is invalid, valid fields are apart); (U)/(V) at
     another field must check apartness from the orphans; the counting design is unaffected
     (labels have no tokens).
   Size: a value-layer and cell-layer change of about 4–7 days, high risk, and it changes the
   public specs of U-6/(W0) — so it does not meet "no statement change beyond deleting
   `NoCell (𝔄l !!ₗ j)`". Options: (a) companion rules with `PctxUExcl K` and `pctx_bset`
   (decision 4 (a)), 1–2 days, no existing statement changes; (e) orphaned labels as above.
   **Recommendation: (a).** Not implemented; no `.v` file changed.

6. **User decision (2026-12-05): P2 is skipped for now.** (I)/(IL) keep `NoCell (𝔄l !!ₗ j)`
   (the simplest option); invalidating fields with cells (decisions 4–5, options (a)/(e)) is
   revisited after the counting change.

7. **P3: the subset view unfold needs only the variants (`lty_vin`), not the refinement.** Below a
   shared reference the referent's place type is interpreted by its folded type and `lty_vin`
   (`ShrLty`'s case of `ltype_own`/`lty_view`); `lty_view`/`lty_rfn` of an unfolded union are not
   used there. So, unlike the plan (§5.5, §8.3: `lty_rfn` keeping unowned entries, the owned node
   checking the exact pattern), only the view predicates change:
   - `lty_vin (UnionLty …)` (ltype.v): `None, _ => True` (a field with no child may be valid or
     not); `lty_vin_union` (place_pshr.v) becomes "every child has a valid entry, at which the
     value is in its place type";
   - `pctx_vin (PUnionF … os i …)` (place_pshr.v): the siblings `os` valid ⇒ valid entries
     (instead of `upat_p y.2 = uf_pat os i`); `lty_vin_plug` re-proved;
   - `tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr`: spec precondition
     weakened from `upat_p … = vm` to `∀ j, vm !! j = Some true → is_Some (… -!! j)` (implied by
     the old one; premises unchanged). `lty_rfn`, the owned nodes and every other statement are
     unchanged; all users of `lty_vin`/`pctx_vin` of unions (place_res_view.v, place_share*.v,
     place_read.v, …) built without change.
   Examples: `get_a` (union.v) and `shr_cell` (union_cells.v) have their memory-model (f3733d84)
   specs again (no `u.2 -!! 1%fin = None`); the spec proofs show the subset precondition by
   `inv_fin`. No other example spec was strengthened for this reason (union_pool.v's
   `upat_p … = [true; true]` is the owned (U), not a view).

68. **Orchestrator decision on decision 67: option 1** ((U) takes `uapart UL 𝔄l vm`). Option 2
   (apartness only for the entries that actually contain cells) is a post-merge follow-up.

69. **C5 union_cells.v: the cell moves out of a union field are rejected by `PctxMoveNoCell`
   (open, needs a decision).** `cell_union`, `mk_cell_union` and `maybe_uninit` move the cell out
   of the unfolded union (`type_move_place_instr` at `POwn 4 (PUnionF … PHole)`); since decision 45
   the move takes `PctxMoveNoCell K` (`implb (pctx_xseen K) (syn_nocell 𝔅)`), false for a cell
   below a union field. `shr_cell` is unaffected. The (U) premises are ported (`uapart_one`; draft
   in `design_docs/union-counting-c5-drafts/union_cells.v.txt`, which checks up to that move).
   Options: (a) lift `PctxMoveNoCell` when every union step above the hole has no valid sibling
   (`PctxUExcl K`: the field's count is 1, so its cells can leave with the bytes, as in the
   exclusive accessor; a new premise form `PctxMoveNoCell K ∨ PctxUExcl K` on
   `type_move_place_instr`, a weakening); (b) change the three examples (move the whole union
   leaf instead of the field, or forget it: changes their programs and specs); (c) drop them.
   Recommendation (a).

70. **C5 new examples: (I) on a node with non-leaf siblings is missing (open; implementation
   drafted, not built).** The user's pattern (§5.1 step 6a, §5.9 N9.1 steps 9a/9b) invalidates
   `b` while `a` is an unfolded struct with a shared-blocked leaf. (I) as implemented
   (`type_union_invalidate_vplace_instr`) is stated on `uleaves tyl vm` (a union of leaves: fold,
   drop, unfold), so it does not apply. Two pieces are needed:
   - a node lemma (`union_node_drop_ofty_b`: child `j = OfTy (tyl +!! j)`, cell-free; its
     tokens are retired by `bkslots_issue` backwards with `ucover_insert_false`; the tree, the
     storage bytes and the chunks stay; `union_frest` is re-established with
     `list_inserts (union_offset j) fbj B` and `fchunks_ext`, the chunk bytes in field `j` from
     `union_cpins` + `union_msep` + `popt_fold_uf_at_none`), its `vplace_conv`
     (`pctx_uend K = None`, `hole_keep_bytes`, `prfn_bmask_union_pset_none`), and the rules
     `type_union_invalidate_node_{v,o}place_instr` (premises `pctx_uend K = None`,
     `lts +!! j = Some (OfTy (tyl +!! j))`, `NoCell (𝔄l !!ₗ j)`, alive); all drafted in
     `design_docs/union-counting-c5-drafts/drop_node.v.txt` (to go into place_union.v after
     `uapart_insert_false`; not yet compiled);
   - `vplace_ghost_change_pre` (place_puniq.v) requires `pat_blk_lfts (lty_pat lt') = []`, false
     with a shared sibling. Its closer (`pctx_vbcloser_gen`) already accepts
     `pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧ pat_okeys … ⊆ …`; the premise
     can be weakened to `… = [] ∨ (… ⊆ … ∧ … ⊆ …)` (only caller: `vplace_ghost_change`, pass
     `left`; proof: `destruct` and `iLeft` in the second case). The node (I) has
     `lty_pat lt' = lty_pat lt` (`lty_pat_union_drop`).
   Statement-level effect: two new public rules (a generalization of (I) as approved in §7.1:
   "(I) stated on any `lts` with a token-complete child"); no existing statement changes.
   Typed-instruction specs whose `K` mentions a lifetime introduced in the body (a shared
   sibling) cannot be the outer evar: wrap the rule in `typed_instr_tr_impl` with the spec at the
   sibling-free context (`pctx_vloc`/`pctx_get`/`pctx_vpath` ignore the siblings), as done in
   union_pool.v.

71. **Orchestrator decisions on 69 and 70 (2026-12-07).** 69 → (a). `type_move_place_instr`
   (place_own.v) takes `` `{!PctxMoveOk K} `` with
   `Class PctxMoveOk K : Prop := pctx_move_ok : PctxMoveNoCell K ∨ PctxUExcl K` and the hint
   `Hint Extern 0 (PctxMoveOk _) => first [exact (or_introl I) | exact (or_intror I)]` (each
   disjunct is computed). `wp_vplace_macc` takes the exclusive access when
   `negb (pctx_xseen K) || pctx_uexcl K`, so the hole is at `[]` under `PctxUExcl K` and the
   cells are moved out with the value; its continuation gets
   `bkh ≠ [] → pctx_xseen K ∧ ¬ pctx_uexcl K` (internal; `type_memcpy_move_place_instr` keeps
   `PctxMoveNoCell`). 70 → as proposed: `vplace_ghost_change_pre`'s premise is
   `pat_blk_lfts (lty_pat lt') = [] ∨ (pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧
   pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt))` (internal); new rules
   `type_union_invalidate_node_{v,o}place_instr` (place_union.v, the draft of decision 70); a
   `Moved` case of the node lemma for the move out below `&mut` (see decision 72).

72. **C5: the `Moved` case of the node (I) is not provable at the approved spec (open, needs a
   decision).** After a move out of field `j` of an unfolded union, the child is `Moved ty`
   (`moved_bleafb` at `γ :: bk`): its byte state is the leaf of the witness bytes `fbs`
   (`moved_wit`), while the storage holds the plain bytes `bs` of the moved value; nothing
   relates the two (with cells they differ: the cells left with the value). Invalidating `j`
   frees its region: `union_tpin` then needs the union's byte state there to be the storage
   bytes, and `union_frest` needs the chunks `rc` to agree with the storage there, but `rc`
   agrees with the old byte state (`union_cpins`), and (I)'s spec keeps `rc`
   (`y' = (y.1, pset y.2 j None)`). Options: (a) a separate rule for a `Moved` child whose spec
   quantifies over the new chunks (`∀ rc', … (rc', pset y.2 j None)`, as D8 (A) for cells) and
   changes the byte state of the union (the frame must accept the byte change: `PctxUExcl K`);
   about 1 day; (b) record at `Moved` leaves below a union node that the byte state is the
   stored plain bytes (`moved_bleafb` at `γ :: bk`), which changes ltype.v and the rules that
   create `Moved` at a node (move, forget, drop unblock); 1–2 days; `rc` would still be the old
   chunks, so the spec still changes when the moved value had cells; (c) the R9 example
   re-initializes the moved-out field (write under `PctxUExcl`, then (F)) instead of
   invalidating it; no new rule. Recommendation: (c) now, (a) as a follow-up if an example
   needs the invalidation. Not implemented: the node (I) has only the `OfTy` case.

73. **Orchestrator decision on decision 72 (2026-12-07): option (c).** The move-out-below-`&mut`
   example writes the field back (open `*u`, (U), move out, write back, (F), close); no `Moved`
   case of the node (I). Invalidating a moved field below `&mut` (option (a)) stays an optional
   post-merge follow-up.

## P1 notes

- Statements: U-6 `type_write_union_field_instr` and (W0) `type_write_union_empty_instr` lose
  the premise `NoCell (𝔄l !!ₗ i)`; their spec hypothesis changes as in decision 2.
- Examples: union.v (3 uses) and union_pool.v (1 use) drop the `done` for the deleted premise.
  union_cells.v: `cell_union` writes `u.a = w` (U-6 on the leaf `OfTy CUt`) and `maybe_uninit`
  writes `m.value = w` (U-6 on the leaf `OfTy MUt`), as the field writes of memory-model
  (`f3733d84`); no `MkUnion`. The ghost steps differ from memory-model's (no (R1)/(R3) steps:
  U-6 writes the leaf directly; `maybe_uninit` keeps one `(Skip;; Skip)` for (U) at `value`,
  both keep the forget step). Specs unchanged; the spec proofs show `uothers_nocell` by
  computation on the field index.

8. **C0: the RA has exclusive, possibly empty counters (design §2.1 corrected).** The deposit of
   §2.1 (`vc_sto γ R ⊢ R k v ={{[γ]}}=∗ vc_counter γ k v 0`) is unprovable with value agreement
   and one counter per key: a storage-protocol deposit must be valid next to any frame, and the
   frame may hold a counter of `k` or a reference at another value. `vcounting.v` therefore has
   `vc_empty γ k` (the counter storing nothing): `vc_alloc` takes a `NoDup` list of keys and
   gives their empty counters; `vc_deposit : vc_empty γ k ∗ R k v ={{[γ]}}=∗ vc_counter γ k v 0`;
   `vc_withdraw`, `vc_exchange` (count 1 + its reference) and `vc_fold` (count `n` + `vc_refn
   … n`) give `vc_empty γ k ∗ ▷ R k v`; `vc_return : vc_empty γ k ∗ R k v ={{[γ]}}=∗ vc_counter
   γ k v 1 ∗ vc_ref γ k v`; `vc_issue`, `vc_issue_n`; `vc_agree`, `vc_ref_agree`, `vc_ref_pos`,
   `vc_counter_excl`, `vc_empty_excl`, `vc_empty_counter`, `vc_empty_ref`. The element is
   `vco V := VUnit | VRefs n v | VCnt z o | VBot` per key (refs agree among themselves and with
   the stored `Some v`; refs next to an empty counter are `VBot`); storage multisets of `(k, v)`;
   `V` needs `Countable` (`AbstractByte_countable` is in `bytes_backend.v`). Effect on C1 (local):
   the union node holds `vc_empty γ (l +ₗ k)` at exclusive bytes and labels instead of `True`
   (`bkcnt`, `bkempties` in `bytes_backend.v`); the instance is allocated with an empty counter
   per byte (`bk_alloc`). The later stages' approach is unchanged.
9. **C0: other implementation choices.**
   - Batches are lists of distinct keys, not maps: `vc_refs_guard (kvs: list (K * V))`,
     `vc_counters_guard (kvns: list (K * V * nat))` (premise `NoDup` keys), and the batched
     updates `vc_deposit_l`, `vc_withdraw_l`, `vc_exchange_l`, `vc_return_l`, `vc_fold_l`. The
     plain bytes of fancy bytes as such a list: `fbs_kvs l fbs` (`bkfbytes_kvs`, `fbs_kvs_nodup`).
   - `bytes_backend.v` (after own.v): `bkend`, `bkN := NllftG .@ "bkend"`, `bkb`, `bk_wf` (with
     `⌜γ ∈ ↑bkN⌝`), `bkfb`, `bkfbytes`, `bytes_frz_b`; `bkfbytes_nil`, `bytes_frz_b_nil`
     (the backend `[]` is `gfbytes`/`bytes_frz`); `bkfbytes_cons/app/shift/slice/bytes/cells`,
     `bytes_frz_b_length/aligned/iff/same`, timeless/persistent instances; the guard chain
     `bkfbytes_guard_step` and `bkfbytes_guard : ↑bkN ⊆ E → bk_wf bk ⊢ bkfbytes bk l fbs
     &&{E}&&> gfbytes l fbs`; the node-level `bkcnt`, `bkcnts`, `bkempties`, `bk_alloc`,
     `bkfbytes_exchange` (counters at 1 + references ⇒ empties + bytes below) and
     `bkfbytes_return` (back, at any bytes).
   - `vcounting_logicG thin_ptr abyte Σ` is a section assumption of `bytes_backend.v`; it is not yet
     part of `typeG` (C1 adds it there and to the adequacy Σ).
   - No guard `bytes_frz_b bk … &&> bytes_frz …` (it would frame the `gcells` part, which
     Leaf guards do not allow); C1's shared leaves combine `bkfbytes_guard` with their cells.
   - Not done in C0 (C1 needs them when the node is defined): per-byte counts other than 1 in
     the node-level laws (`ucover`), and `bytes_frz_b` counterparts of `bytes_frz_sub`/
     `bytes_frz_plain` (done in C1 step 1, decision 10).
   **Orchestrator decision (2026-12-05):** decision 8 (`vc_empty` at exclusive bytes and labels,
   the deposit from an empty counter) is accepted.

10. **C1 step 1 (upstream of ltype.v).**
   - `typeG` (type.v) has `type_vcounting_logicG :: vcounting_logicG thin_ptr AbstractByte Σ`; the
     instance `AbstractByte_countable` moved from `bytes_backend.v` to type.v (it is needed by
     the class); type.v exports `guarding.lib.vcounting`. Adequacy (soundness.v): `typePreG`
     has `type_preG_vcounting_logicG`, `typeΣ` has `vcounting_logicΣ thin_ptr AbstractByte`.
     `bytes_backend.v`'s section no longer assumes `vcounting_logicG`.
   - `bytes_backend.v`: `bytes_frz_b_plain`, `bytes_frz_b_sub` (as `bytes_frz_plain`/
     `bytes_frz_sub`, plain bytes as `bkfbytes bk l (inr <$> …)`); `bkbytes bk l bs`
     (`bkbytes_nil : bkbytes [] l bs ⊣⊢ l ↦b bs`, `bkbytes_app`).
   - Node-level counts other than 1: the node's part of a region is
     `bkslots γ l fbs (f: nat → option nat)`, one `bkslot` per byte (`None`: exclusive byte,
     `vc_empty`; `Some n`: stored, `bkcnt … n`, i.e. `vc_counter … n` or `vc_empty` at a
     label). The union node will use `f k := if k ∈ X then None else Some (ucover cs k)`. Laws
     over a range `[o, o + n)` (`in_range o n i`): `bkslots_issue` (issue/retire one reference
     per byte of the range, counts `+1`), `bkslots_exchange` (count 1 + references → bytes
     below, slots `None`), `bkslots_return` (bytes below at any new bytes `fbs'` → slots at 1 +
     references; the node's bytes become `take o fbs ++ fbs' ++ drop …`), `bkslots_deposit`/
     `bkslots_withdraw` (at count 0), `bkslots_agree` (a reference agrees with the stored byte,
     whose count is ≥ 1), `bkslots_none_bytes`, `bkslots_ext`, `bkslots_none`, `bkslots_const`,
     `bkfbytes_range`.

11. **C1 step 2 (ltype.v).**
   - **Only the byte-tree interpretation takes the backend** (deviation from the C1 plan, internal):
     `ltype_obownb (bk: bkend) (o c v iv: bool) lt …` with `Notation ltype_obown := (ltype_obownb [])`;
     `ltype_own_ogcp` keeps its signature and is at the backend `[]` (below a union the fields are
     in byte-tree form, `union_cnode`; pointees start regions of their own). So `ltype_own_bown`,
     `ltype_own_iv_false`, `ltype_own_owned_split`, `ltype_own_gcp_nonleaf`, `ltype_own_gcp_sized`
     keep their statements. If C2/C3 need a non-tree interpretation at a backend, it is
     `∃ tπ, ltype_obownb bk …` (equal to `ltype_own_ogcp` at `[]` by `ltype_own_bown`).
   - **Byte owners.** Bottom-level predicates match on the backend and reduce at `[]` (one iota
     step) to the memory predicates, so the `[]` instances are the old ones up to conversion:
     `bkfrz bk` (`bytes_frz` / `bytes_frz_b bk`), `bkmt bk` (`↦b` / `bkbytes bk`),
     `ptr_vcell_atb bk`, `struct_vpad_atb bk` (with `pad_own_atb bk`), `enum_rest_atb bk`
     (laws: `bkfrz_b`, `bkmt_b`, `bkmt_app`, `ptr_vcell_atb_eq`, timeless instances). The
     middle-level helpers have a `b` suffix and take `bk` first, with the old names as notations
     at `[]`: `ofty_owned_atb`, `ofty_rel_bb`, `shr_blocked_owned_bb`, `leaf_bownb`, `res_bleafb`,
     `moved_bleafb`, `ptr_bcellb`, `uniq_bnodeb`, `own_bnodeb`, `res_bnodeb`, `struct_bnodeb`,
     `sum_bnodeb`, `sum_any_bnodeb`. The non-tree helpers (`leaf_owned_s`, `moved_leaf`, `res_leaf`,
     `own_node`, `uniq_node`, `struct_node`, `sum_node`, …) are unchanged. Not at a backend:
     `rleaf_bown` (fat positions), `drop_blocked_bleaf`, `rsv_bleaf` (no bytes of its own), the
     (reserved-)blocked cases of `leaf_bownb` (exclusive: memory bytes, also in the core
     interpretation `c = true`). The shared-blocked leaf lends `ofty_owned_atb bk`; its guard stays
     `bytes_xgrd` of the memory bytes (design §3.1).
     Downstream renames (mechanical): `rewrite /X` → `rewrite /Xb` for the notations above,
     `cbn [… ltype_obown …]` → `cbn [… ltype_obownb …]`, applied to every downstream file in C1 (they cannot be checked before C2).
   - **The node** (ltype.v, "Unfolded unions"): `union_cnode UL bk cs Xs p r tπ d g tid l` with
     `cs: hlist (λ 𝔅, option (ucfun 𝔅))` (`ucfun 𝔅 := bkend → lpat → prfn 𝔅 → proph btree → …`,
     the field at a backend), `Xs = ults_excl lts` (the exclusive bytes per field, `lty_excl`),
     `X = union_excl UL 𝔅l Xs` (at the field offsets): `⌜upat_p rs = vm⌝ ∗ ⌜uapart UL 𝔅l vm⌝ ∗
     ∃ γ fbs tπs, ⌜length fbs = union_size ∧ tπ = union_ctree UL 𝔅l fbs Xs vm tπs ∧ union_cpins UL
     rc rs tπ⌝ ∗ ⌜γ ∈ ↑bkN⌝ ∗ vc_sto γ (bkb bk) ∗ bkslots γ l fbs (uslots UL 𝔅l vm X) ∗ [∗ j]
     uchild (cs +!! j) (γ :: bk) (pat_nth p j) (rs -!! j) (tπs j) d g tid (l +ₗ union_offset j)`;
     `uslots … k = if k ∈ X then None else Some (ucover UL 𝔅l vm k)`; `uchild` is `False` at a
     mismatch of child and entry. `union_onode := ∃ tπ, union_cnode …` (Owned mode of
     `ltype_own_ogcp`, at `[]`); `Uniq κ ξi`: `cpd_own … (λ p', union_cnode UL [] (fields at
     Owned 0) (ults_excl lts) (pat_sum p'))`.
     - `union_ctree UL 𝔅l fbs Xs vm tπs π` = `bt_leaf fbs` overlaid, for each valid field `j`
       (`foldr` over `fin_enum`), at the bytes `union_offset j + k` with `k ∈ Xs !! j` by the tree of
       field `j` (`ucmerge`: bytes and marks there; the in-kids of the field shifted, appended).
     - `union_cpins UL rc rs tπ := (∀ π, union_fchunks UL 𝔅l (bt_bytes (tπ π)) = prfn_uchunks rc rs π)
       ∧ (∀ π, uover (union_chs UL 𝔅l) rc 0 (bt_marks (tπ π)) = rc)` (the analogue of
       `ufield_pin`/`umark_ok` for the whole tree). **To be validated in C2** against the union
       cases of bown_obs.v/pctx_tree.v/bmask_plug.v; C2 may change it (internal).
     - `uapart UL 𝔅l vm`: a valid field that may embed cells (`¬ syn_nocell`) is apart (field
       ranges) from every other valid field (the pure fact the fold (F) needs, design §3.2).
     - `lty_excl`: (reserved-, drop-)blocked leaves: `seq 0 (syn_bsize 𝔅)`; through shared-blocked,
       opened, as-slice, as-array, struct (field offsets), sum (payload offset), array (stride),
       concat, union (`union_excl`); everything else (also `SumAnyLty`) `[]`. An exclusive leaf
       outside `X` makes the node unsatisfiable (its memory byte would be stored twice), never
       unsound.
     - Laws: `ucs_pat_ext`, `uchild_mono`, `union_cnode_mono`, `union_cnode_inv`,
       `ultys_otoks_big(_nth)`, `union_cnode_otoks`, `lty_excl_union`.
   - Other union cases: `lty_cpdb`/`lty_is_cpd` (a union is always compound), `lty_uknode`
     (`True` at `UIn`/`URoot`, the `b = false` conjuncts deleted), `lty_view` (the pool branch
     deleted; `view_union` itself unchanged), **temporary `lty_uok` union case (C2 restores
     it): `False` below a unique borrow (`k ≠ UNone`), the conjunction over the fields at
     `UNone`** (weaker than the accepted `False` everywhere: at `UNone` it is the old case, so the
     `lty_uok UNone` lemmas of lpath.v, `lty_uok_unone`, `lty_uniq_bor_ok_uok_unone`, keep their
     statements); the union case of `ltype_owned_bytes_unblock_gen` is vacuous.
   - Generalized to any `bk` (no `bk_wf` was needed): `ltype_bown_owned_depth_mono`,
     `ltype_bown_iv_false`, `ltype_bown_nonleaf`, `ltype_obown_split` (+ `fields_bnode_split`),
     `ltype_bown_shrblk_sized(_nf)`, `ltype_bown_shrblk_facts`, `ltype_obown_sumany_pinj`,
     `ltype_obown_sum_pinj`, `sumany_sum_obown`, `sum_any_bnode_pinj`, `leaf_bown_depth_mono`,
     `shr_blocked_owned_b_depth_mono`, `uniq_bnode_otoks/_split`, `ptr_bcell_kid` (all with `bk`
     implicit, so the `[]` callers are unchanged).
   - Deleted: `union_lbnode`, `union_lnode`, `union_focus`, `upassive`, `urole`, the old `uchild`
     type, `uchild_fn`, `uchild_le*`, `uchildren_le`, `lty_pgho(_Some)`, `union_pbnode`,
     `upool_child/_pat/_sum/_field`, `upooled`, `bytes_frz_pure` and their lemmas;
     `ty_fval_union_chunks`, `oprop_laterN_mono`, `prfn_in_val` (unused). Kept (used downstream,
     C2 decides): `uent_ok`, `urest_ok`, `ufield_pin`, `umark_ok(_none)`, `union_rest(_at)`, the
     popt/ponly/`syn_fval_union_nocell`/`union_ty_own_laterN_*`/`prfn_den_bt_union_inr` lemmas.

12. **C1 steps 3–5.**
   - place_union_pool.v, its `_CoqProject` line, the pool block of the manifest (`ults_ofty` and
     the 6 pool rules) and `ushr` in the manifest's union prose are deleted. Kept until C5: the
     `!assumptions` lines of examples/union_pool.v (the example imports place_union_pool and is
     rewritten in C5); the rest of the manifest's union prose still describes focus mode (C2/C5).
   - lpath.v builds: `UnionLty` without the flag (`pctx_plug` of `PUnionF`, `lty_rfn_union` lost
     its `b` argument), the union cases of `lty_uok_unone` and `lty_gok_plug_change`/`lty_uok_feq`
     at the temporary `lty_uok` case. Its union frames (`ufpassive`, `uf_swf`, the `PUnionF` cases
     of `pctx_ogown` …) are still the focus-mode ones: C2.
   - lty_wf.v (depends only on lpath.v): the flag is removed and the `b = false` conjunct of
     `lty_shrinb` (printed; approved weakening, §7.1) deleted. **It does not build**: the union
     case of `lty_wfg_gok` (`lty_wfg s lt → lty_gok (wp_op s) (wp_uk s) lt`) needs `lty_uok` of a
     union below a unique borrow, which is the temporary `False`; with that case admitted (only in
     a /tmp copy) the rest of the file is checked. C2 restores it with `lty_uok`. The wf disjunct
     `(ults_nsome lts <=? 1) = true ∨ NoCellL 𝔅l` of `lty_wfg` is kept in C1: it gives `uf_swf`
     of lpath.v's focus frames (`ults_nsome_plug`), which C2 deletes with them.
   - Downstream renames applied (all .v files using the notations of decision 11): `rewrite /X`
     → `rewrite /Xb`, `cbn [… ltype_obown …]` → `cbn [… ltype_obownb …]`. They cannot be checked
     before C2; other `UnionLty … false …`/`ub` occurrences downstream are left to C2–C4.

13. **C2 step 1: the lender fold of a union recurses at the backend of its storage.** The
   children of an unfolded union are at `γ :: bk`, so the union case of
   `ltype_owned_bytes_unblock_gen` needs the unblock lemma of every place at any backend (the
   C1 plan expected only the node itself to be backend-specific; that holds for observations,
   which own nothing, not for the unblock, which produces the bytes). After unblocking, a place
   at `bk` owns its plain bytes partly in memory (exclusive leaves, whose inheritance gives the
   real bytes) and partly at `bk`; and the children of a union overlap, so their frozen bytes
   cannot be folded with the byte owners attached (two fields would both need the same bytes).
   Hence the generalized conclusion separates the bytes from the rest:
   - `bytes_frz_g ty l x fbs` (bytes_backend.v): `bytes_frz` without `gfbytes`
     (`bytes_frz_g_split`, `bytes_frz_b_g`, `fbytes_g_at`, `fbytes_at_g`, `bytes_frz_g_plain`);
   - `bkfbytes_r bk rf l fbs`: byte `i` in memory if `rf i`, at `bk` otherwise
     (`bkfbytes_r_nil` = `gfbytes`, `_false` = `bkfbytes bk`, `_app`, `_range`);
   - byte-free folds (bytes_exact.v, parts ⊢ whole only): `gcont_g`, `gconts_g_union`,
     `gcont_g_tuple_fold`, `fields_bytes_frz_g`, `bytes_frz_g_struct`, `bytes_frz_g_sum`; to do:
     arrays/slices (for `AsSliceLty` and the `UESl` part), and the union join (decision 15);
   - `leaf_bownb_bytes_unblock` (ltype.v): a leaf at `bk` gives
     `bkfbytes (if pat_xleaf p then [] else bk)` (the real bytes are decided by the *pattern*,
     `leaf_bownb`, not by the constructor) ∗ `fbytes_g_at`; `leaf_bown_bytes_unblock` is now
     derived from it.
   Planned statement (internal): `owned_bytes_unblock_b lt κ tid := ∀ bk iv m p r bπ d g l, ⊢
   llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ pat_ok κ p -∗ [†κ] -∗ ⧖(…) -∗
   ltype_obownb bk true false false iv lt m p r bπ d g tid l ={lazyB}=∗ ∃ fv fbs rf,
   bkfbytes_r bk rf l fbs ∗ fbytes_g_at (lty_fold lt) l fv fbs ∗ guarded_upd lazyE @[…] (… as
   elem_bytes_unblock …)`, with **no constraint on `rf`** (decision 14); `owned_bytes_unblock`
   is its instance at `[]` (`bkfbytes_r_nil`, `fbytes_at_g`). The `UESl` part
   (`slice_bytes_unblock`) needs the same generalization for `AsSliceLty` fields.

14. **C2 step 1: the per-byte fold of the node, and what the node must record.** Per byte `k`
   of the union, with the slot `s` of the node and the bytes of the valid fields covering `k`
   after their unblock (real, token of `γ`, or label):
   - `s = None` (`k ∈ X`, `vc_empty`): a token is impossible (`vc_empty_ref`), two real bytes
     are impossible (points-to), a real byte next to a label is impossible (`uapart`: a field
     with a label may hold cells, so it is apart from the other valid fields); the output is the
     real byte or the label. **Every `k ∈ X` must be covered by a valid field**: `lty_excl`
     is not provably within the size of its type (slices), so `union_excl` must keep only the
     in-range positions of each field (`filter (λ k, k < syn_bsize (𝔅l !!ₗ j))`; internal
     change of ltype.v, not done yet).
   - `s = Some n` at a plain byte `b` (counter at `ucover k = n`): a real byte is impossible
     (the counter guards `▷ bkb bk (l+k) b` (`vc_counters_guard`), which guards the points-to
     (`bkfbytes_guard`), so a second points-to gives `False`); the tokens agree with `b`; if all
     covering fields hold tokens, `vc_fold` gives `bkb bk (l+k) b`; otherwise one covering field
     has a label there (then by `uapart` it is the only covering field) and the output is the
     label (the counter is dropped).
   - at a label slot (`bkcnt … (inl _)` = `vc_empty`): tokens impossible; output the field's
     byte (real or label), or the label if no field covers `k`.
   - uncovered bytes (`ucover k = 0`): `vc_withdraw`, output `bkb bk` of the node's byte.
   So no "real bytes ⊆ X" invariant is needed, but the node must record (new pure facts of
   `union_cnode`, internal): **(P1)** the node's bytes outside the valid fields are plain
   (`pbrel_union`/`frepr_union` require it; true at (U), kept by writes, by D8 at (I)); and
   **(P2) a relational tree pin instead of `union_ctree`**: `∀ π j, valid j →
   bt_norm (tslice (union_offset j) (𝔅l !!ₗ j) (tπ π)) = bt_norm (tπs j π)` and the bytes of
   `tπ π` outside the valid fields are the node's bytes. With `union_ctree` as defined in C1
   (bytes of the node at non-exclusive positions, the fields' trees only at `X`), the slice of
   a field differs from the field's tree at its labels (the node's byte there is not pinned:
   `vc_agree` says nothing about labels) and the kids of overlapping fields mix (`bt_kid`
   takes the first kid at an offset). With (P2) the denotation of each field is read from its
   own tree (`prfn_den_bt_norm`), and `union_cpins`'s chunk clause gives
   `union_bchunks rc rs (bt_bytes (tπ π)) = union_fchunks (bt_bytes (tπ π))` (outside the valid
   fields `rc` is the chunks of the bytes). The burden moves to the frame of `PUnionF`
   (pctx_tree.v, step 4): a change of a field's tree must keep the slices of the other valid
   fields (exclusive closers: no other valid field, `PctxUExcl`; shared accesses: same tree).

15. **C2 step 1: the union join (open, needs a decision).** The value of the union after the
   fold is `(union_fchunks fbs_u, entries)` with every valid entry; its `syn_fval` needs
   `union_fok` for several entries. With cell-free valid fields it reduces to single entries
   (`syn_fval_union_nocell`, the old passive-sibling route) and the bytes are plain
   (`bytes_frz_g_plain`); with one valid field it is `union_frepr_ponly`. Several valid
   fields of which one embeds cells (allowed by `uapart`) need a new multi-entry
   `frepr`/`union_fok` lemma (prophecy/syn_type.v level, design R6: "the join over several
   apart entries is new"; (F) in C4 needs it too). Options: (a) write it (1–2 days);
   (b) temporarily restrict `lty_uok`'s union case to "every child `lty_uok` and (at most one
   valid field or every valid field cell-free)" (a printed definition, weaker than the approved
   conjunction, much stronger than the temporary `False`), and do (a) with (F) in C4.
   Recommendation: (b) now, (a) in C4.
   **Orchestrator decision (2026-12-05): (b).** `lty_uok`'s union case is "every field
   `lty_uok`, and (at most one valid field or every valid field cell-free)"; the multi-entry
   cell join (a) is deferred (to (F) in C4 if needed there, otherwise to the later cells
   revisit). Decision 14's internal node changes (filtered `union_excl`, P1, P2) are accepted.

16. **C2 step 1: no `Admitted` in ltype.v meanwhile.** The new pieces are standalone lemmas;
   the generalized `ltype_owned_bytes_unblock_gen` replaces the old one only when every case
   is proved.

17. **C2 step 1: bytes in memory or at a backend, per byte (`bkfbytes_x`).** Instead of
   `∃ rf, bkfbytes_r bk rf l fbs` (decision 13), the bytes of an unblocked place at `bk` are
   `bkfbytes_x bk l fbs := [∗ list] i ↦ fb ∈ fbs, bkfbx bk (l +ₗ i) fb` with
   `bkfbx bk l fb := bkfb [] l fb ∨ bkfb bk l fb` (bytes_backend.v; `bkfbytes_r` deleted). The
   same content, but the folds of structs (`bkfbytes_x_tuple_fold`, bytes_exact.v, via
   `big_sepL_fields`), enums and arrays (`bkfbytes_x_app`, `bkfbytes_x_concat`) need no
   combined selector function. Other new byte-free folds: `bytes_frz_g_array_elems`,
   `fields_array_bytes_frz_g`, `bytes_frz_g_uniq_bor_gen`, `bytes_frz_g_box_gen` (internal).

18. **C2 step 1: the generalized unblock and the node invariants (as implemented).**
   - `owned_bytes_unblock lt κ tid` and `slice_bytes_unblock lt κ tid` are now stated at any
     backend: `∀ bk …, llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ pat_ok κ p -∗ … -∗
     ltype_obownb bk … ={lazyB}=∗ elem_bytes_unblock bk …` (resp. `slice_elems_unblock bk …`);
     `elem_bytes_unblock bk m ty r bπ tid l := ∃ fv fbs, bkfbytes_x bk l fbs ∗ fbytes_g_at ty
     l fv fbs ∗ guarded_upd …` and `slice_elems_unblock bk …` (bytes `bkfbytes_x bk l (concat
     fbss)`, elements `bytes_frz_g`). `bk_wf bk` is needed only by the union case (a byte in
     memory next to a stored byte is impossible: `vc_counter_mem_excl`). The `[]` instances
     are recovered by `elem_bytes_unblock_nil`, `fields_bytes_unblock_nil`, `bk_wf_nil`; the
     fat-position lemmas (`fat_bytes_unblock`, `fat_bytes_unblock_owned/_slice/_tstruct`,
     `ltype_fat_bytes_unblock`) stay at `[]`. New helpers (internal): `sum_bnodeb_sum`,
     `sum_bnodeb_inv`, `enum_rest_atb_eq`, `struct_vpad_atb_pad`, `bkfbytes_x_if`,
     `fields_bytes_frz_g_join`, `bytes_frz_g_same` (bytes_backend.v),
     `gcont_g_tuple_split`, `bytes_frz_g_struct_split`, `bytes_frz_g_array_split`,
     `fields_bytes_frz_g_of_gcont_g`, `bkfbytes_x_tuple_fold` (bytes_exact.v).
   - **The node (decision 14, accepted).** `union_excl` keeps only the in-range positions of
     each field (`filter (λ k, k < syn_bsize (𝔅l !! j))`). `union_ctree`/`ucmerge` are
     deleted; the node records instead (with `vm` = the valid fields):
     `union_tpin UL 𝔅l fbs vm tπs tπ` (P2: `∀ π`, the length of the tree bytes is that of
     `fbs`; for each valid field `j`, `bt_norm (tslice (union_offset j) (𝔅l !!ₗ j) (tπ π)) =
     bt_norm (tπs j π)`; at each byte `k` covered by no valid field (`ufree UL 𝔅l vm k`),
     `bt_bytes (tπ π) !! k = fbs !! k`) and `union_frest UL rc rs vm fbs` (P1: the bytes of
     `fbs` covered by no valid field are plain, and `union_bchunks UL rc rs fbs =
     union_fchunks UL 𝔅l fbs`, i.e. `rc` agrees with `fbs` outside the valid fields).
     `union_cpins` is kept unchanged (to be validated in C2 step 4). The second clause of P1
     is what the union join needs: the value of the folded union is `(union_bchunks rc rs
     fbs_u, entries)`, and with `fbs_u = fbs` outside the valid fields it is
     `union_fchunks fbs_u` (needs a small lemma: `union_bchunks` only reads the valid fields'
     slices).
   - `ults_jok lts := ults_nsome lts ≤ 1 ∨ ∀ j, is_Some (lts +!! j) → syn_nocell (𝔄l !!ₗ j)`
     (ltype.v, after `ults_nsome`): the side condition of the restored `lty_uok` union case
     (decision 15 (b)), planned as `foldr and True (children at uk_in k) ∧ match k with UNone
     => True | _ => ults_jok lts end` (at `UNone` no lender fold happens, and
     `lty_uniq_bor_ok_uok_unone` (lpath.v) has no `ults_jok` to give).
   - `ubyte_fold` (bytes_backend.v): one byte `lk` of the node, its slot `bkslot γ lk fb s`
     and the bytes `cov` of the valid fields covering it (`[∗ list] c ∈ cov, bkfbx (γ :: bk)
     lk c`), under `s = None → cov ≠ []`, `s = Some n → n = length cov`, `length cov ≤ 1 ∨
     Forall is_plain cov`, `bk_wf bk`, `vc_sto γ (bkb bk)`, give `|={E}=> ∃ fbu, ⌜Forall (=
     fbu) cov ∧ (cov = [] → fbu = fb)⌝ ∗ bkfbx bk lk fbu` (no field: withdraw at count 0; one
     field: its byte, retiring its token with the stored byte by `vc_fold`; several plain
     fields: all are tokens of the stored byte, `vc_fold`).

19. **Orchestrator decisions (2026-12-05) on the two open points of decision 18.**
   (1) `ults_jok` is required only at `k ≠ UNone` in `lty_uok`'s union case;
   `lty_uniq_bor_ok_uok_unone` keeps its statement. (2) After C2 step 2 deletes the wf
   disjunct, `ults_jok` comes from a `lty_wfg` conjunct at positions below a unique borrow
   (`k ≠ UNone`): a well-formedness restriction "below `&mut`, an unfolded union has at most one
   valid field or only cell-free valid fields" (the user has been told of this restriction).

20. **C2 step 1 items 4–5 (as implemented).**
   - `lty_uok`'s union case (ltype.v, printed): `foldr and True (children at uk_in k) ∧ match k
     with UNone => True | _ => ults_jok lts end` (decision 18's form; replaces the temporary
     `False` below a unique borrow). lpath.v: the union cases of `lty_uniq_bor_ok_uok_unone`,
     `lty_uok_unone`, `lty_gok_plug_change` (the jok part of a changed hole by `ults_jok_ext`,
     `hlist_set_some_is_Some`, `ults_nsome_ext`, new) and `lty_uok_feq`; no statement changed.
     lty_wf.v: `lty_wfg_gok`'s union case gives `ults_jok` from the wf disjunct
     (`nocelll_lookup`, new); lty_wf.v builds again.
   - **Node changes (internal, ltype.v).** `union_cnode` records `thin_ptr_aligned l (syn_align
     (unionₛ UL 𝔅l))` (in the pure conjunct, after the length; the folded union's frozen bytes
     need it, and no field gives it). `union_frest UL 𝔅l rc vm fbs` (no `rs` argument): the
     bytes of `fbs` covered by no valid field are plain, and **`∃ B, length B = length fbs ∧ rc
     = union_fchunks UL 𝔅l B ∧ ∀ k, ufree … vm k → B !! k = fbs !! k`** (the chunks are those
     of some bytes that agree with the storage outside the valid fields; replaces the clause
     `union_bchunks rc rs fbs = union_fchunks fbs` of decision 18, which it implies, because
     the fold needs the chunks at the *new* bytes: `union_bchunks_fchunks`, by flat list
     reasoning only; it is kept by field writes, `union_merge (union_fchunks B) i fb =
     union_fchunks (list_inserts …)`). `ucover` counts over `fin_enum` (as `ufree`/`uapart`).
   - **The union case** is `union_owned_bytes_unblock` (ltype.v, Local, before
     `ltype_owned_bytes_unblock_gen`): `(∀ j lt, ults +!! j = Some lt → owned_bytes_unblock lt κ
     tid) → ults_jok ults → owned_bytes_unblock (UnionLty UL tyl ults) κ tid`. Proof: unblock
     the valid children at `γ :: bk`, choose their values (`big_sepL_plist_choice`), spread
     their bytes over the positions of the union (`bkfbytes_x_spread`, bytes_backend.v) and
     commute (`big_sepL_sepL`), `ubyte_fold` per byte, choose the folded bytes
     (`big_sepL_exist_list`); the slice of a valid field of the folded bytes is the field's
     bytes, the free bytes are the storage's. Frozen bytes of the folded union (value
     `(union_fchunks fbs_u, entries)`): no valid field → plain bytes, `union_bytes_pnone` and
     `bytes_frz_g_plain`; one valid field → `bytes_frz_g_union_fold` (bytes_exact.v, new: the
     byte-free `bytes_frz_union_fold_exact`); several cell-free fields →
     `syn_fval_union_nocell` (each entry `uent_ok` by `union_frepr_ponly` at the plain bytes),
     `bytes_frz_g_fval_eq` (bytes_backend.v, new) and the one-field fold. The update: the
     children's guarded updates combined (`guarded_upd_big_sepL`), their values and depths
     chosen (`big_sepL_plist_choice_dg`), their equalizers combined over `fin` functions
     (`proph_eqz_fin`) and mapped to the union's (`proph_eqz_combine1`): bytes of the tree by
     `union_tpin`, chunks by `union_frest`/`union_bchunks_fchunks`, entries by `union_tpin` and
     `prfn_den_bt_norm`; ghost part `union_ty_own_laterN_all`. `uapart` is not needed by this
     proof (`ults_jok` gives the condition of `ubyte_fold`). Other new helpers (ltype.v, Local):
     `length_omap_filter`, `length_omap_le1`, `popt_fold_merge_fchunks`,
     `popt_fold_inserts_in/out`, `elem_of_fin_enum`, `NoDup_fin_enum`, `big_sepL_fin_pure`,
     `syn_fval_union_entries`, `llookup_lookup`, `hcmap_lookup_inv`, `ults_nsome_pos/unique`,
     `list_slice_eq_lookup`; bytes_backend.v: `bytes_frz_g_nocell_plain`.

21. **Orchestrator decision (2026-12-06): the byte-tree frame moves to lpath.v; C2 step 2 (as
   implemented).**
   - `PUnionF UL tyl (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) i w K` (siblings are place types);
     `pctx_plug … := UnionLty UL tyl (hlist_set os i (Some (pctx_plug K lt)))`. `uf_pat`,
     `unosibs` (and `unosibs_spec`, `uf_pat_spec/lookup/plug`, `uf_pat_nosibs`) are generic in
     the family of the siblings. `pctx_rfn`'s union case has the siblings' refinements
     (`pset (uentries_rfn os ζm q x.2) i (Some …)`); `pctx_pat`'s has their patterns
     (`usib_pats os`, new); `pctx_nrc`, `pctx_otoks`, `pctx_okeys` count the siblings
     (`hlist_set os i None` / `<[i := PatLeaf]> (usib_pats os)`). `pctx_swf`/`pctx_in` lost
     `uf_swf`; `pctx_swf_union` is one instance without premise (`pctx_swf_union_nosibs/_nocell`
     deleted). Deleted: `uf_swf`, `ufpassive`, `uofty_receipts`, `pat_okeys_insert_leaf`,
     `pat_blk_lfts_insert_leaf`, `pat_blk_lfts_ufield`. Kept (used downstream): `uofty` and
     its lookup/pat lemmas, `uin_entries*`.
   - **The byte-tree frame is defined in lpath.v** (it was in pctx_tree.v): `pctx_obgownb bk o v
     iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l` with the backend `bk` of the root, the hole's
     exclusive bytes `Xh` and the hole's backend `bkh` (output; `PHole: ⌜tπ = tπh ∧ bkh = bk⌝`),
     `Notation pctx_obgown := (pctx_obgownb [])`. Its non-union cases are the old ones at `bk`
     (`fields_obownb bk`, `fields_ogbownb bk`, `struct_vpad_atb bk`, `ptr_bcellb bk`,
     `enum_rest_atb bk`; the pointee of `POwn` at `[]`); `fields_obown(b)`, `fields_ogbown(b)`,
     `bt_before_disj`, `pctx_mplug` moved to lpath.v with it. The `PUnionF` case is
     `union_cnode` without the field `i`: the pattern and `uapart` at `uf_pat os i`, `γ fbs
     tπs` with the pure facts of the node (`union_tpin`, `union_frest`, `union_cpins` at the
     plugged refinement), `vc_sto`, `bkslots` at the exclusive bytes `union_excl … (<[i :=
     pctx_excl K Xh]> (ults_excl os))`, the siblings `uchild (ults_bcs o false m os +!! j)` at
     `γ :: bk` (`j ≠ i`), and the frame of `K` at `γ :: bk` with tree `tπs i`. New:
     `pctx_excl K Xh` with `lty_excl_plug : lty_excl (pctx_plug K lt) = pctx_excl K (lty_excl
     lt)`; `ults_bcs o c m os` (the children of `union_cnode`). No extra pure facts for the
     change lemmas are recorded yet in the union case (step 4 adds them if needed).
   - **`pctx_ogown` is no longer a fixpoint**: `pctx_ogown o v iv K n pm m x ζm q d g tid l :=
     ∃ r tπh Xh bkh tπ, pctx_obgownb [] …` (it is only used for pure facts). Its lemmas keep their
     statements (`pctx_own_in`, `pctx_own_valid_gen`, `pctx_own_mode_le`,
     `pctx_own_hfat_kind`), derived from new ones at any backend (`pctx_obgownb_in/_valid_gen/
     _mode_le/_hfat_kind`). The inductions over `pctx_gown` in place_forget_gen.v
     (`pctx_own_hfat_okm`) and place_fat.v (`pctx_own_hfat_pm`) must become inductions over
     `pctx_obgownb` (C3).
   - lty_wf.v: `lty_wfg`'s union case is `(match wp_uk s with UNone => True | _ => ults_jok lts
     end) ∧ …` (decision 19); `lty_wfg_gok`'s union case takes `ults_jok` from it;
     `lty_wfg_unfold_union` takes that conjunct instead of the disjunct (the (U) rules, C4).
     Deleted: `ults_nsome_plug`, `ults_nsome_set_some`, lty_wf.v's copy of `nocelll_lookup`.
     Kept: `ults_nsome_set_pos/_zero/_set_le` (place_res_view.v uses `ults_nsome_set_le`).

22. **C2 step 4: the tree of the node depends on those of its valid fields (`union_tdep`).**
   `union_tpin` only relates the normalized slices of the valid fields and the free bytes, so
   it does not give the byte dependency of the union's tree (`prfn_bdep`, bown_obs.v's
   `ltype_bown_dep_gen`). `union_cnode` (ltype.v) and the `PUnionF` frame (lpath.v) record one
   more pure fact, `union_tdep 𝔅l vm tπs tπ := ∀ ζl, (∀ j, vm !! j = Some true → tπs j ./ ζl)
   → tπ ./ ζl` (internal; at (U) the tree is constant, at a change of the hole the new tree is
   built from the field trees: shared accesses keep it, exclusive changes have no other valid
   field). `union_cpins`' first clause (`union_fchunks (bt_bytes (tπ π)) = prfn_uchunks rc rs
   π`) is what the exactness of the node needs (with `union_frest` and
   `union_bchunks_fchunks`); its second clause (marks) is not used by bown_obs.v. ltype.v:
   `union_bchunks_fchunks`, `elem_of_fin_enum`, `NoDup_fin_enum`, `big_sepL_fin_pure`,
   `hcmap_lookup_inv` are no longer `Local`.
23. **C2 step 4, bown_obs.v: the five byte-tree inductions are at any backend.**
   `bown_obs_stmt`, `bown_dep_stmt`, `bown_pin_stmt`, `bown_len_stmt`, `bown_exact_stmt` quantify
   over the backend `bk` (`ltype_obownb bk`); `fields_bown_*`, `ltype_bown_uin_sized(_node)`,
   `leaf_bown_obs`, `rsv_leaf_bown_obs` take `{bk}` (the `[]` callers are unchanged). New
   helpers (bown_obs.v): `bkfrz_sized`, `bkfrz_pbrel`, `bkfrz_slength`, `struct_vpad_atb_ok`,
   `ofty_rel_bb_obs`, `shr_blocked_owned_bb_obs`, `big_sepL_laterN_obs`, `big_sepL_pure_ok`,
   `upat_vm`, `union_node_pbrel` (the pbrel of a node from its pure facts and its fields), and
   `union_cnode_cases` (replaces `union_lbnode_cases`: the pure facts and the valid children at
   `γ :: bk`). The union cases use the children at `γ :: bk` and the slices of the tree
   (`prfn_den_bt_norm`, `prfn_bpins_t_norm`, `prfn_bexact_norm`).

24. **Orchestrator decision (2026-12-06) on the bmask_plug.v open point: accepted.** Record in
   `union_cnode` and the `PUnionF` frame the pure invariant "each valid field's exclusive bytes
   are covered by no other valid field" (design §3.2/R5); prove that the mask of `lty_rfn lt …`
   is `None` outside `lty_excl lt`; give `prfn_bmask_plug` a hypothesis on the region's
   `PUnionF` steps. **Not implemented: see decision 25.**
25. **The mask lemma of decision 24 is false; the approach needs a decision (open, stopped
   before any `.v` change).** `prfn_bmask_plug`'s union case needs: at each `PUnionF` step of
   the region, the masks of the siblings' refinements (`uentries_rfn os ζm q x.2 -!! j`) are
   `None` on the range of the hole's field `i`. The planned route (siblings' exclusive bytes
   `lty_excl lt_j` outside field `i` + "the mask of `lty_rfn lt y ζm q` is `None` outside
   `lty_excl lt`") fails:
   - *Dummy refinements.* `lty_rfn (SumLty EL tyl i lt) x` at a value of another variant, and
     `lty_rfn (UnionLty …) x` at a pattern mismatch, are `prfn_dummy x = inl (PlaceProph x _
     (λ _, []))`, whose mask is `Some` everywhere (`fit n []`), while `lty_excl` is `[]` (for
     `SumLty i (OfTy _)`). The siblings' values `x.2 -!! j` are not constrained by `pctx_in`
     (it covers the path only); their ownership would be `False` (sum/union nodes at `inl`),
     but `prfn_bmask_plug` is pure.
   - *`SumAnyLty`*: `lty_excl` is `[]`, but a payload may hold `UniqBlocked` leaves
     (multi-variant-sum.md, example 2), whose masks are `Some`.
   - *Unsized/irregular parts*: a struct with a tail (`u = true`) has field slots `fslot` =
     value size, so an unsized head field's mask goes beyond `syn_bsize` of the field; inside
     `AsSliceLty`, a root-blocked slice part of a `ConcatLty` has `prfn_list … = []`, which
     shifts the elements after it (statically unknown positions).
   - *Ownership does not help either*: exclusiveness of a leaf is decided by its pattern
     (`leaf_bownb`), and an `OfTy` leaf accepts `PlaceProph` refinements (mask `Some`,
     `lty_excl = []`), so an observation "ownership ⇒ mask ⊆ `lty_excl`" is false too.
   - *Closers*: the change lemmas allow the hole's mask to grow at `ob = None`
     (`hole_ocond`'s `bmask_incl (mask r) (mask r')`); re-forming the node needs the new hole's
     mask to avoid the valid siblings' ranges, which `Xh` (static) does not give.
   Options:
   (A) **recommended: a mask-level invariant.** `union_cnode` records `union_msep UL rs`: for
     valid `i ≠ j`, `∀ π`, the mask of `rs -!! j` (at `syn_bsize`) is `None` (`mjoin`) at the
     positions inside field `i`'s range. The frame records it at the plugged refinement.
     `prfn_bmask_plug` takes `pctx_umsep K x ζm q` (the siblings' masks are `None` on the hole
     field's range at every `PUnionF` step; a pure fixpoint in bmask_plug.v), given by the frame
     (observation `pctx_obgownb … ⊢ ⌜pctx_umsep …⌝`). At (U) all masks are `None`. Re-forming the
     node after a change of the hole needs the hole field's new mask to avoid the siblings'
     ranges: immediate under `PctxUExcl K` (no valid sibling) or when the hole's mask does not
     grow, so the union-step condition of the change lemmas becomes mask-only,
     `PctxUExcl K ∨ ∀ π, mask r' = mask r` (a weaker `hole_ucond` without the byte part; the
     design's "`hole_ucond` deleted" (§3.4) becomes "reduced to masks"). Masks grow only at new
     prophetic leaves (borrows, two-phase, droppable borrows), which are exclusive accesses
     (`PctxUExcl`), so no rule should lose generality (to be confirmed in C3). `lty_excl` and
     the static `X` stay as they are (they are about bytes/slots, not masks). Cost: small
     (pure facts in ltype.v/lpath.v, the destructs in bown_obs.v, about 150 lines in
     bmask_plug.v).
   (B) the approved static route, repaired: redefine `lty_excl` (`SumAnyLty`: all variants;
     tail structs with unsized fields and irregular `AsSliceLty`: the whole range, with a
     `pctx_sstep`-premise on `lty_excl_plug`), add a value condition on the siblings (a new
     observation induction in bown_obs.v: ownership at `lty_rfn` ⇒ no dummy refinement in the
     region), and a premise "the new hole's mask ⊆ `Xh`" at the closers (not derivable from
     ownership, see above). Cost: about 2 days, several over-approximations that make some
     nodes unsatisfiable.
   (C) hybrid: (B)'s static `uxsep` plus a recorded "the mask of each valid field is inside its
     `Xs`" in the node; same closer premise as (B).

   **Orchestrator decision (2026-12-06): option (A).** The mask-level invariant `union_msep` in
   `union_cnode` and the `PUnionF` frame; `prfn_bmask_plug` takes `pctx_umsep K x ζm q`; at
   union steps `hole_ucond` shrinks to `PctxUExcl K ∨ ∀ π, mask r' = mask r` (internal; C3
   confirms that no rule loses generality, and reports if one does).
26. **(A) as implemented (ltype.v, lpath.v, bown_obs.v, bmask_plug.v).**
   - `union_msep UL rs` (ltype.v): `∀ i j rj, i ≠ j → is_Some (rs -!! i) → rs -!! j = Some rj →
     ∀ π k, union_offset i ≤ union_offset j + k < union_offset i + syn_bsize (𝔅l !!ₗ i) → mjoin
     (prfn_bmask rj (syn_bsize (𝔅l !!ₗ j)) π !! k) = None` (stated on the entries, not on the
     pattern). It is the last conjunct of the pure part of `union_cnode` and of the `PUnionF`
     frame (lpath.v, at the plugged refinement `pset (uentries_rfn os ζm q x.2) i (Some
     (pctx_rfn K y …))`); `union_cnode_cases` (bown_obs.v) gives it.
   - bmask_plug.v: `popt_fold_offset_ext_l`, `bmask_merge_inserts_comm`, `bmask_merge_replace`,
     `bmask_merge_none_in`, `popt_fold_offset_bmask_none`, `popt_fold_offset_bmask_replace` (generic
     in the family), `prfn_bmask_union_replace` (the mask of a union with the field `i`
     replaced, if the other entries' masks are `None` on its range; no pointwise "first `Some`"
     lemma was needed); `pctx_umsep K x ζm q` (fixpoint along the region; at `PUnionF`: the
     siblings' refinements `uentries_rfn os ζm q x.2 -!! j`, `j ≠ i`, have `None` masks on the
     range of field `i`; `True` at pointer steps); `pctx_obgownb_umsep : pctx_obgownb … ⊢
     ⌜pctx_umsep K x ζm q⌝` (any backend). `prfn_bmask_plug` has the new last premise
     `pctx_umsep K x ζm q`. Deleted: `prfn_bmask_unionp` (bmask_plug.v), `prfn_uchunks_uin`
     (bown_obs.v; its users place_res_view.v:523 and place_union.v:288 are C3/C4 files).

27. **The kids of the field trees at a change of the hole with valid siblings (open, stopped
   before pctx_tree.v; needs a decision).** `union_tpin` pins, for every valid field `j`,
   `bt_norm (tslice (union_offset j) _ (tπ π)) = bt_norm (tπs j π)`, which includes the in-kids
   (pointee trees at pointer offsets). Overlapping valid fields therefore must have the same kids
   on their overlap. The union cases of the change lemmas (`pctx_obgown_ochange`,
   `_change_same`, `pctx_obgown_change`) must rebuild the union tree after the field `i`'s tree
   changes, with the other valid fields' pins unchanged. This fails in two cases that the
   current conditions allow:
   - *Below a pointer with siblings* (`PctxUExcl` holds at a `PUnionF` step through `pctx_hasptr
     K`, without `unosibs`): e.g. `union { a: Box<T>, b: usize }`, both valid, `a` unfolded
     (`OwnPtrLty`), a change at `*u.a`. The kid of `a` at offset 0 changes, but `b`'s range
     covers offset 0 and `b`'s pin keeps the old kid. (Such a state is already unsatisfiable when
     `b` is an `OfTy` leaf, since a leaf tree has no kids, but the frame's pure facts do not show
     that.)
   - *The mask-only disjunct of decision 25 (A)* (`∀ π, mask r' = mask r`, siblings valid): it
     allows the hole's tree to gain or change kids (e.g. unfolding an `OfTy` box at the hole into
     `OwnPtrLty`: `bt_leaf` → `bt_ptr` with a kid) inside an overlapping sibling's range. It also
     needs **`ob = None`**: a write (`ob = Some fb`) with valid overlapping siblings changes their
     bytes, so their pins break. The disjunct must be `ob = None ∧ ∀ π, mask r' = mask r`.
   Options:
   (K1) **recommended: kid separation, as `union_msep` for masks.** `union_ksep UL 𝔅l vm tπs`:
     for valid `i ≠ j`, `∀ π`, the offsets of `bt_inkids (tπs j π)` are outside field `i`'s
     range. Record it in `union_cnode` and the `PUnionF` frame. The change lemmas then keep the
     offsets of the kids: below a pointer they are fixed (a new conclusion like `pctx_rmarks`:
     the in-kid offsets of the root tree are unchanged outside the region). The non-exclusive
     disjunct of `hole_ucond` becomes `ob = None ∧ (∀ π, mask r' = mask r) ∧ (∀ π, offsets of
     bt_inkids (tπh' π) ⊆ offsets of bt_inkids (tπh π))`. The new union tree is the old one with
     field `i`'s bytes, kids and marks spliced in (a new `bt_splice`). (U) gets it for free (leaf
     children have no kids). Lost generality, which should be confirmed in C3: a pointer field of
     a union cannot be unfolded (`OwnPtrLty`/`UniqLty` at the field) while an overlapping
     sibling is valid. Union-places' passive siblings allowed this. No example does it, as far
     as I have checked (union_box.v has the box above the union). Cost: about 1 day more in
     ltype.v/lpath.v/bown_obs.v/pctx_tree.v.
   (K2) A weaker pin: equal bytes, and the kids of `tπs j` contained in those of the slice, plus
     a new lemma family "`prfn_den_bt r t` reads the kids only at the pointer nodes of `r`"
     (lstate.v/bown_obs.v), together with a separation of the kid offsets of *different* fields.
     This keeps the box unfold with `OfTy` siblings, but it redoes the union cases of bown_obs.v
     (`prfn_den_bt_norm`, exactness, pins). Cost: about 2–3 days, high risk.
   (K3) Require `unosibs` at every `PUnionF` step for every change of the hole (drop the
     `pctx_hasptr` exemption and the mask-only disjunct). This is simple but loses shared-access
     conversions next to valid siblings. Not recommended.

28. **User decision (2026-12-06): option (D) of `btree-removal.md`; K1 is not implemented
   (decision 27 closed).** The byte state has no kids, and every unblock equalizer, observation and
   body equation is stated at `prfn_den r`. Done as a C2 sub-stage before pctx_tree.v (as
   implemented, all internal; no manifest item changed):
   - lstate.v: `Record btree := BT { bt_bytes; bt_rmk }`, `bt_leaf bs := BT bs (replicate …)`.
   - bytes_layout.v: `bt_norm t := bt_leaf (bt_bytes t)`, `bt_slice o n t := bt_leaf (list_slice o
     n (bt_bytes t))`; `bt_fill`/`bt_mid`/`bt_app`/`bt_concat` without kids; deleted `bt_sel`,
     `bt_shift`, `bt_inkids`, `bt_kid`, `bt_ptr`, `bt_ckids` and their laws, `prfn_den_bt`,
     `prfn_den_b`, `prfn_bexact` (+ `_inl`, `_norm`, `_fields_in`), `prfn_den_bt_exact`,
     `prfn_bt_val`, `prfn_den_bt_val`, `prfn_den_bt_norm/_inl/_union/_fields_in`,
     `prfn_den_b_inl/_in/_agree/_fields_in`, `sem_pmeta_prfn_den_bt/_b`, `fslice_t`,
     `union_bchunks(_ponly)`, `list_slice_mid`. `prfn_bpins_t` has no box case (a region ends at
     a pointer). `prfn_bok r tπ := prfn_bdep r tπ ∧ ∀ π, prfn_bpins_t r (tπ π) π`;
     `prfn_den_ok r vπ := ∀ π, vπ π = prfn_den r π` (no bytes argument); `bt_agree tπ tπ' :=
     ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)` (no refinement argument); `prfn_place_b r` (no
     byte-state argument).
   - pbrel_nodes.v: the `prfn_den_bt_*` and `prfn_bexact_*` node laws deleted, with the helpers
     used only by them (`pmap_list(_fmap/_snoc)`, `pmap_offset_list/_snoc`, `fslice_mid`,
     `tslice_tstruct_fill(_tail)`, `pall_list_impl/_vblen/_snoc`, `pall_offset_snoc`,
     `mty_tuple_field_valid`, `struct_field_valid`, `tstruct_field_valid`, `pall_offset_valid_sized`).
     The `prfn_bpins_t_*` laws stay.
   - uniq_util.v: `uniq_gbody` at `prfn_den_ok r (λ π, (wπ π).1)`; `cpd_contents` at `prfn_den r`;
     `cpd_body` states `(wπ π).1 = prfn_den r π`; `uniq_pc_upd_rfn` at `prfn_den`.
   - ltype.v: `ptr_bcellb bk l l' pm tπ := ∃ bs, ⌜∀ π, tπ π = bt_leaf (inr <$> bs)⌝ ∗ …`
     (`ptr_bcell_kid` deleted); `uniq_node`/`uniq_bnodeb` keep `∃ tπ'` (the child at the pinned
     byte state, until stage L) but lose `prfn_bdep r' tπ'` and `prfn_bexact`; `own_bnodeb`
     unchanged except `ptr_bcellb`; `res_bnodeb` without the dummy kid; `shrblk_facts` without
     the exactness conjunct; `cpd_state γ p r tπ := ghost_var … ∗ ⌜prfn_bdep r tπ⌝`
     (`cpd_own_t_exact`, `ltype_uown_t_exact` deleted, `cpd_state_const` has no premise);
     `prfn_beqz r tπ x fbs := (λ π, (prfn_den r π, bt_bytes (tπ π))) :== …`;
     **`union_tpin`'s field clause is `fslice (union_offset j) (𝔅l !!ₗ j) (bt_bytes (tπ π)) =
     bt_bytes (tπs j π)`** (bytes only); the equalizers of structs, sums, slices, arrays,
     as-slice, tail structs, boxes and nested `&uniq` are at `prfn_den` (`fields_bytes_unblock`'s
     equalizer is `pmap (λ _ r, prfn_den r π) rs`; `elems_bytes_list`'s is `(λ e, prfn_den e π)
     <$> es`); the union equalizer's chunks come from `union_cpins`' first clause (no
     `union_frest`/`union_bchunks_fchunks` needed there); the box equalizer uses `own_bnode`'s
     `prfn_breg` pin. New: `prfn_den_arr_split` (replaces `prfn_den_bt_arr_split`). Deleted:
     `prfn_den_bt_union_inr`, `popt_map_offset_uin`, `union_bchunks_fchunks`, `union_bchunks_self`,
     `popt_fold_offset_fin_ind`. `cpd_unfold_uniq(_gen)` lost the exactness premise and state the
     denotation premise at `prfn_den r`; `prfn_mobs_vπ_b`, `uniq_pc_upd_rfn_upd`,
     `ptr_vcell_bown` lost their byte-state arguments.
   - lpath.v: the `POwn` frame at `ptr_bcellb bk l x.1.1 _ tπ` (the pointee keeps its own `tπ'`).
   - bown_obs.v: the exactness section (`bown_exact_stmt`, `ltype_bown_exact(_gen)`,
     `fields_bown_exact`, `shrblk_facts_exact`, `elems_exact`, `gstruct_fields_valid`,
     `prfn_bexact_tstruct_fill_all`, `lty_esized_vsized`, `ltys_last_vsized`,
     `prfn_bexact_arr_split`, `prfn_den_bt_union_uin`) deleted. `ltype_bown_obs` gives
     `pbrel (prfn_den r π) (bt_bytes (tπ π))`; `union_node_pbrel` takes `union_cpins` (its first
     clause gives the chunks); `pbrel_tstruct_fill_den` is `pbrel_gstruct_fill_sized` at the
     denotation (its metadata premise is gone); the box and nested `&uniq` cases of
     `ltype_bown_dep` are `ptr_bcell_dep` (constant); `ltype_bown_pin_gen`'s box case is the
     pointer only.
   - bmask_plug.v: no change.
   Findings: no place relied on a non-exact tree (risk 4 of btree-removal.md §3.4 did not
   occur in these files); no `prfn_den` slice/concat law was needed beyond `prfn_den_arr_split`
   (the slice cases are `fmap`/`fmap_app` after `cbn [prfn_den]`). **Downstream files** (C3)
   use the deleted names: `ltype_bown_exact` (pctx_acc.v, place_share_comp.v),
   `prfn_den_b`/`prfn_den_bt*` (about 60 sites), `bt_ptr`/`bt_marks_ptr` (pctx_tree.v,
   pctx_acc.v, pctx_retype.v, place_own.v, place_res_rslv.v), `bt_kid_ptr` (place_proj_cases.v),
   `prfn_bexact_*` (place_fat.v, place_slice_uniq.v, place_shrblk_conv.v, place_puniq.v),
   `prfn_den_bt_union_uin`/`popt_all_offset_intro`/`union_bchunks_self` (place_union.v),
   `bt_agree r …` with three arguments, `prfn_den_ok … bπ` with three, `ptr_vcell_bown _ _ _ tπ'`
   (pctx_tree.v:2307), and the destruct patterns of `uniq_bnode` (two fewer pure conjuncts) and
   `shrblk_facts` (one fewer).
   **Open for pctx_tree.v (decision 27's remainder):** the mask-only disjunct of `hole_ucond` at
   union steps is `ob = None ∧ ∀ π, mask r' = mask r`. Whether the marks need `∀ π, marks' =
   marks` there depends on `union_cpins`' second clause (decision 22: possibly unneeded), which
   bown_obs.v and bmask_plug.v do not read; `union_tpin` no longer relates the marks of the
   union to those of its fields. Decide in pctx_tree.v (preferably delete the clause if no
   consumer appears).

29. **C2 step 3–4, pctx_tree.v (as implemented; orchestrator's marks question settled).**
   - **Marks (decided here).** `union_cpins`' second clause (`uover … rc 0 (bt_marks tπ) = rc`)
     had no consumer (bown_obs.v, bmask_plug.v, the unblock in ltype.v read only the first; in
     memory-model `umark_ok` was also only maintained, never read; `bmark_ok` of boxes is
     likewise only maintained). It is **replaced** (ltype.v, internal) by "the byte state of the
     node has no marks": `∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None`. This
     minimal form is kept because the box above a union needs *some* fact on the marks of the
     union's byte state (`pctx_obgown_mself`/`bpins_change` re-establish the box's `bmark_ok`
     after a write below the union): the marks of the hole are seen from the root through
     `pctx_rmk K mk` (the marks of the hole, or `None`s below a `PUnionF` step), which
     `pctx_rmarks`, `pctx_obgown_mself` and `bpins_change` now use (`pctx_rmk_rpin`,
     `length_pctx_rmk`). Consequence: the current bytes of reserved leaves inside union fields
     are recorded neither by the union chunks nor by an enclosing box (nothing reads them).
     **No marks condition** is needed in `hole_ucond`.
   - **`hole_ucond` keeps its statement** `PctxUExcl K ∨ ob = None ∧ hole_same r r' tπh tπh'`
     (same bytes *and* same masks), **not** the mask-only form of decisions 25/27/28. Reason:
     with mask-only, a shared change could rewrite bytes at prophetic positions of the field
     overlapped by valid siblings; `hole_same` makes the union step trivial (field bytes and
     masks unchanged) and is what union-places' rules already provided, so no rule loses
     generality relative to union-places. (Deviation from the orchestrator's (A); internal; if a
     C3 rule needs the mask-only form, it needs the bytes-at-prophetic-positions pin as an extra
     frame fact.)
   - **lpath.v**: the `PUnionF` frame records one more pure conjunct (last),
     `pctx_mplug K y ζm (fcode i ++ q) r pm (syn_bsize (𝔄l !!ₗ i)) tπh` (the mask plug law of the
     field; needed by the shared change and `pctx_obgown_agree`); bmask_plug.v's destruct adapted.
   - **The split law** `ltype_obown_union_field` (`union_cnode` at a plugged field ⊣⊢ frame
     pieces ∗ field at `γ :: bk`), with `big_sepL_fin_enum_split`, `ults_bcs_vm`,
     `upat_p_uentries`. `ltype_obown_gplug_open/close` are at any backend `bk`, with the hole at
     `bkh` and `Xh := lty_excl lt` (`∃ tπh bkh` in open); `pctx_mplug` at `POwn`/`PUnionF` steps
     from `prfn_bmask_plug` with `pctx_obgownb_umsep` of the inner frame.
   - **Change lemmas** (`pctx_obgown_self/_mself/_agree/_ochange/_change_same/_change`,
     `_depth_mono`) at any `bk`, `Xh`, `bkh` (unchanged by the change). Pointer steps keep the
     parent byte state (`ptr_bcell_nomarks/_change` deleted). Union step: the new byte state is
     **built from the field states** (`union_tbuild`, `ufirst`, `union_tbuild_agree/_tdep`,
     `union_tpin_tbuild`, `union_tpin_field`, `fin_upd`), so `union_tdep` holds; chunk pins by
     `union_fchunks_write/_keep` (exclusive, in region: only field `i` valid,
     `prfn_uchunks_only`, `uf_pat_nosibs_only`) or `prfn_uchunks_ext_i`/`union_msep_ext_i`
     (below a pointer, or same masks); agree by `union_merge_at_self`/`prfn_uchunks_map`/
     `popt_fold_uf_at_none` (masks of all entries `None` at the hole: `pctx_mplug` + `union_msep`).
   - **Statement changes (internal):** `ltype_own_gplug_pmeta` takes `pctx_nounion K` (new
     fixpoint; the pmeta of a hole at `bkh ≠ []` would need a byte-level `ltype_own_grfn_pmeta`;
     `ltype_obown_plug_hole` returns `⌜pctx_nounion K → bk = [] → bkh = []⌝`);
     `pctx_obgown_pe_wp` is at any `bk` with premises `bk = [] ∨ pctx_hasptr K = false` and
     `pctx_uptrfree K` (no owned pointer below an unfolded union: loading a pointer whose cell is
     at a backend needs the guarded load, R13, C3); `pctx_obgownx` takes `Xh bkh`;
     `wp_ptr_bcell_load`, `wp_ptr_load_bexpr` lose `tπ'`; `ltype_obown_gstruct_field`,
     `fields_obown_len`, `fields_*_depth_mono` take `bk`. Deleted: pctx_tree.v's copies of
     `fields_obown/_ogbown`, `bt_before_disj`, `pctx_mplug`, `pctx_obgown`, `pctx_obgown_in`;
     `prfn_uchunks_unionp`, `ufpassive_*`, `pat_nth_ufield`, `upat_p_ufield*`,
     `union_fstep_open/close`, `usibs_ufield`, `ufield_pin_len`, `urest_ok_merge`, `uagree`,
     `fields_obown_oown`, `fields_ogbown_ogown`. Kept (value level, used by C3/C4 files):
     `ucell_go_some`, `union_fval_nocell_single`, `syn_fval_union_nocell_uent`,
     `union_ty_own_laterN_split`, `bytes_frz_fval_eq`.

30. **Orchestrator decisions (2026-12-06) on decision 29.** (1) `hole_ucond` keeps `PctxUExcl K ∨
   (ob = None ∧ hole_same …)` (as union-places); C3 checks whether any rule needs the mask-only
   form. (2) The new side conditions — `pctx_nounion K` on `ltype_own_gplug_pmeta`; `bk = [] ∨
   pctx_hasptr K = false` and `pctx_uptrfree K` on `pctx_obgown_pe_wp` — are accepted as
   **temporary gaps that must be lifted in C3 before the merge** (byte-level
   `ltype_own_grfn_pmeta`; the guarded pointer load, R13). They are on the C3 list below.

31. **C2 step 5: the shared accessor at the new frame (pctx_retype.v, pctx_acc.v; as implemented,
   all internal).**
   - pctx_retype.v: `pctx_obgown_len_in_region`, `pctx_obgown_slot`, `pctx_obgown_retype_gen` at
     the frame `pctx_obgown … Xh bkh` (root at `[]`: `pctx_no_sum` excludes unions, so the frame
     never changes backend); the retyped frame is at any `Xh'` (nothing reads `Xh` without a
     union); `bpins_retype` takes the marks of the hole through `pctx_rmk` (`pctx_rmk_no_sum`:
     `pctx_rmk K mk = mk` without unions); pointer steps keep the parent byte state.
   - **The hole of an access is at a backend `bkh`.** `hole_bown bk …` (backend first;
     `Owned`: `ltype_obownb bk`, `Uniq`: unchanged). `pctx_gacc_res`, `pctx_uacc_res`,
     `pctx_vbacc_res_gen` give `∃ … tπh bkh bss` with `hole_bk vh bkh := ⌜vh → bkh = []⌝ ∗
     bk_wf bkh` (`vh` the fat flag of the hole; persistent), and their closers
     (`pctx_gcloser … tπh bkh tπ …`, `pctx_vbcloser_gen … tπh bkh …`) take the new hole at the
     same `bkh`. New frame observations (pctx_acc.v): `pctx_obgownb_bkwf` (`□ (bk_wf bk -∗ bk_wf
     bkh)`), `pctx_obgownb_hfat` (`pctx_hfat K v → bkh = [] ∨ (bkh = bk ∧ v = true)`: union
     fields are not at fat positions; so `hole_bown_sized`, which is false at a backend because
     fat leaves own memory bytes, is used at `[]` only, `pctx_vbacc_res_sized`).
   - **Exclusive bytes of the new hole.** The closers have the new premise `⌜hole_xok K lt lt'⌝`
     (after `hole_ok`): `pctx_xseen K → lty_excl lt' = lty_excl lt`, where `pctx_xseen K` (new
     fixpoint) holds iff some `PUnionF` step of `K` has the hole in its region (the only place
     the frame reads `Xh`, via `pctx_excl`). Otherwise the frame is at any `Xh`
     (`pctx_obgownb_xh`, with `pctx_excl_noreg`). So a shared closer below an unfolded union
     cannot change the exclusive bytes of the hole (e.g. a borrow or a write turning an `OfTy`
     leaf into `UniqBlocked`): such changes go through `pctx_xacc` (C3), as planned (§3.4).
   - **`pctx_uptrfree K` on the accessor (temporary gap, with those of decision 30 (2)).**
     `pctx_gacc_gen`, `pctx_gacc`, `vroot_bacc_own/_uniq_cpd/_uniq/_gen_olft/_gen_blft/_gen/
     _olft/_blft`, `vroot_bacc` and `wp_vroot_bframe_expr` take `pctx_uptrfree K` (no owned
     pointer below an unfolded union). Reason: the accessor hands out the pointer cells of the
     path in memory (`pctx_bptrs`, `ptr_vcell_at`), and below a union a pointer cell is at the
     backend (`ptr_vcell_atb (γ :: bk)`); with `pctx_uptrfree`, every `PUnionF` step of an
     accessed path has the hole in its region, so the accessor through a union is the region
     case (`pctx_gacc_reg`, the frame at any backend), and the root of every non-region step is
     at `[]`. `pctx_acc_union` (the step outside the region) is **deleted** (vacuous). Lifting
     the gap (C3, with the guarded pointer load R13): `pctx_bptrs` with cells at their backend,
     the union step outside the region re-proved with the inner access at `γ :: bk`
     (`pctx_gacc_stmt` at any root backend), and the loads through the read bank.
   - `vroot_bown_gplug_pmeta`, `vroot_bown_gplug_open_rfn` take `pctx_nounion K` (from
     `ltype_own_gplug_pmeta`, decision 30 (2)). `vroot_bframe K … r tπh Xh bkh bs …`;
     `vroot_bown_gplug_open(_rfn)` return `∃ tπh bkh` (frame at `lty_excl lt`);
     `vroot_bown_gplug_close(_retype)`, `vroot_bframe_change` at `bkh`.
   - `ltype_bown_obs_keep` lost its `ptr_valid_range` premise (exactness deleted);
     `own_uown_t` lost the exactness conjunct; `cpd_rebody_gen` at `bt_agree tπ tπ'` and
     `prfn_den`; `pctx_gclose_frame` at any root backend, with `hole_xok`.
   - **R3 checked (no change needed).** `cpd_unfold_uniq_gen`/`cpd_fold_uniq_gen` (ltype.v)
     already take the node conversion as an update (`⊢ |={lazyE}=> …`), run inside the borrow's
     accessor, and `cpd_rebody(_gen)`'s closer takes `={E}=∗` contents: (U)/(F)/(I) at the whole
     referent of a unique borrow can allocate/withdraw the storage of the node (`vc_alloc` is a
     basic update). No fallback needed.

32. **Orchestrator decision (2026-12-06) on decision 31: the deviations are accepted.**
   `pctx_uptrfree K` on the accessor family (`pctx_gacc(_gen)`, `vroot_bacc*`,
   `wp_vroot_bframe_expr`) and `pctx_nounion K` on `vroot_bown_gplug_pmeta`/`_open_rfn` are
   temporary gaps that **must be lifted in C3 before the merge** (on the C3 list). `hole_xok` is
   accepted: changes of the exclusive bytes of a hole below an unfolded union go through
   `pctx_xacc`.

33. **`pctx_xacc`: the conversion lemma is unprovable at label bytes (open, stopped before any
   `.v` change; needs a decision).** The exchange of a hole at `γ :: bk` (design §3.4) turns, per
   byte of the hole's range, the frame's slot `Some 1` (`bkcnt γ (l+k) fb 1`, `fb` the byte
   stored by the node) and the hole's token into `vc_empty γ (l+k)` and the byte at `bk`
   (`vc_exchange`). At a byte where the hole holds a **label** (`inl g`, a cell byte of a field
   whose type has cells) the hole holds no token (`bkfb (γ :: bk) _ (inl _) = True`, decision 8).
   This is fine if the node stores the same label there (`bkcnt … (inl _) _ = vc_empty`), but
   **nothing records that it does**: `union_tpin`/`union_frest` relate the storage bytes `fbs` to
   the trees only at free bytes (`ufree`), and `vc_agree` says nothing about labels. A state in
   which the node stores a plain `b` at count 1 (`vc_counter γ (l+k) b 1`) and the hole's leaf
   has a label there is consistent with every recorded fact (the reference can have been
   dropped). There the exchange cannot produce `vc_empty` (it needs the reference), and the
   closer cannot return the new bytes (`vc_return`/`vc_deposit` need `vc_empty`): neither the
   accessor nor its closer is provable. Such states are unreachable by the rules (labels below a
   union come from (U), which stores the union's own labels, or from writes through `pctx_xacc`,
   whose return law stores the new labels), but a pure invariant cannot be kept: under
   `PctxUExcl` a shared closer may change the hole's bytes at prophetic positions
   (`hole_ocond None`) or write them (`ob = Some fb`), and the frame does not see the leaves'
   frozen bytes.
   A second, smaller point (only for the "already exclusive" variant *without* `PctxUExcl`, design
   §3.4 last bullet): when an exclusive leaf at a union field is unblocked, its bytes leave `X`,
   and their slots must become `Some (ucover k)` with `ucover k = 1`, i.e. no other valid field
   covers them. This "single coverage of `X`" (design §3.2) is not recorded (decision 24 was
   superseded by 25/26, which record only `union_msep`), and resources do not give it: a
   shared-blocked sibling over the byte has lent its token, so `vc_empty_ref` cannot be applied.
   Options for the first point:
   (A) **recommended: labels have tokens.** The counting instance stores fancy bytes:
     `vcounting_logicG thin_ptr fbyte` in `typeG`/adequacy (`fbyte = positive + abyte`, countable);
     `bkb bk l (fb: fbyte) := match bk with [] => gfb l fb | γ :: _ => vc_ref γ l fb end`,
     `bkfb := bkb`, `bkcnt γ l fb n := vc_counter γ l fb n` (no label case); at `[]` nothing
     changes (`gfb (inl _) = True`, so `bkfbytes_nil`, the guard `bkfbytes_guard` and every `[]`
     statement are unchanged). Then every byte of a token-backed field, label or plain, holds a
     token that agrees with the stored byte, the exchange and the return are uniform per byte
     (and a position in the hole's range with slot `None` is excluded by `vc_empty_ref`), and the
     conversion lemma is as in the design. Changes: type.v and soundness.v (the instance),
     bytes_backend.v (the label cases of the counter laws disappear; `bkfbytes_cells`,
     `bkfbytes_x_cells` hold only at `[]`; `ubyte_fold` re-proved, its statement can stay, so
     ltype.v's `union_owned_bytes_unblock` should not change); every file depends on type.v, so a
     full rebuild (`make -j16 vos && make -j16 vok`). (U) (C4) issues label tokens too. No
     public statement changes. Cost: about 1 day including the rebuild.
   (B) A pure invariant "the storage holds the tree's labels at non-exclusive bytes" in
     `union_cnode` and the `PUnionF` frame, kept by restricting the union step of `hole_ucond`
     to `ob = None ∧ hole_same` (no byte changes below an unfolded union except through
     `pctx_xacc`), and a tree-bytes = frozen-bytes fact per leaf in the conversion lemma's
     induction. Changes ltype.v, lpath.v, bown_obs.v, pctx_tree.v, pctx_acc.v; about 2–3 days;
     not recommended.
   (C) Restrict the exchange to holes without labels (the hole's type cell-free, `syn_nocell 𝔅`,
     when the hole is in the region of a `PUnionF` step). Cheapest, but writes, borrows and
     memcpy of cell-holding places below an unfolded union field (e.g. a `PCell` field written
     while the union is unfolded, N9.7) would need a new premise or a fold first: a restriction
     of the approved `lty_tokconv := lty_forget` (D16).
   For the second point: (X1) **recommended for now:** the "already exclusive" variant takes
   `PctxUExcl K` (the unblock rules keep union-places' premise, UP-d23; no public change against
   union-places); (X2) record the static fact "the exclusive bytes `Xs !! i` of a valid field
   are covered by no other valid field" (computable from `vm`, `Xs`, the layout) in
   `union_cnode` and the frame (at `pctx_excl K Xh`), which lets the unblock rules drop the
   premise as the design planned (internal; ltype.v, lpath.v and the destructs downstream).

34. **Orchestrator decision (2026-12-06) on decision 33: (A) and (X1); (A) as implemented.**
   Labels get tokens; the "already exclusive" variant keeps `PctxUExcl K` (as union-places).
   - type.v/soundness.v: `vcounting_logicG thin_ptr fbyte` (`fbyte = positive + abyte`; countable from
     `AbstractByte_countable`).
   - bytes_backend.v: `bkb bk l (fb: fbyte)` is `gfb l fb` at `[]` and `vc_ref γ l fb` at `γ :: bk`;
     `Notation bkfb := bkb`; `fbs_kvs` lists every byte (labels too); `bkcnt γ l fb n :=
     vc_counter γ l fb n`; `bkfbytes_cells` holds at `[]` only; the counter laws (`bkfbytes_exchange/
     _return`, `bkslots_issue/_exchange/_return/_deposit/_withdraw`) lost their label cases;
     `bkslots_agree` is stated at any byte (`fbs' !! j = Some fb'`); `vc_counter_mem_excl` at a plain
     stored byte `inr b`; `ubyte_fold` re-proved with the same statement (the several-fields case
     gets the stored byte from the first token, or excludes a byte in memory). `bkfbytes_nil`,
     `bkfbytes_guard` and every `[]` statement are unchanged; ltype.v and later files needed no
     change.
   - Gate after (A): `make -k -j16 vos && make -k -j16 vok` clean for every file up to and
     including pctx_acc.v (and vplace.v, place_ghost.v). Failing, expected: place_own.v and the
     files importing it (C3). Also failing, independently of (A): gmb_uniq.v, gsp_uniq.v (they use
     `prfn_den_ok` with three arguments, decision 28; C3 list).

35. **C2 step 5, pctx_xacc.v (as implemented; all internal).** New file after pctx_acc.v
   (`_CoqProject`).
   - **Moved upstream** (names and statements kept, the union case without the flag):
     `lty_forget`, `ltys_forget`, `lty_forget_struct`, `lty_forget_union` (from lty_forget.v,
     which now `Require Export`s pctx_xacc) and `lty_sized` (from place_resolve.v, which now
     `Require Export`s pctx_xacc). New: `lty_forget_sumany`, `lty_excl_forget` (`lty_forget lt →
     lty_excl lt = []`), `pat_tok p` (patterns without blocked leaves; `pat_tok_struct/_nth/_sum`).
   - **The conversion lemma** `ltype_obownb_xr : lty_xr_stmt lt` (by `lty_ind'`): for `lty_forget lt`,
     `pat_tok p`, `c = false`, `v = false`: `bk_wf bk -∗ ltype_obownb bk … ={E}=∗ bk_xr E (λ bk',
     ltype_obownb bk' …) l (syn_bsize 𝔄) bk`, where `bk_xr E P l n bk := ∃ fbs, ⌜length fbs = n⌝ ∗
     bkfbytes bk l fbs ∗ ∀ bk', bk_wf bk' -∗ bkfbytes bk' l fbs ={E}=∗ P bk'` (the bytes of the
     whole range at the backend, and the rebuild at any backend). So the exchange of a hole needs
     no per-leaf reasoning, and the closer converts back with the same lemma. Union case (D16,
     `union_xr`): every field's references retired against the storage (`uchildren_retire`, by
     agreement: the field bytes are the stored slices), the storage withdrawn at count 0
     (`bkslots_withdraw`), the union's bytes `fbs` (= the stored bytes) handed out; the rebuild
     allocates a new storage at the new backend (`bk_alloc`), deposits, issues the fields' references
     (`uchildren_issue`) and rebuilds the fields; the pure facts of the node are unchanged (same
     bytes, trees, refinement). Helpers: `jcnt` (= `ucover` at `fin_enum`), `uvm`, `uslice`,
     `bkfbytes_tuple` (a tuple's bytes ⊣⊢ its fields' and padding's), `struct_vpad_atb_eq`,
     `struct_bytes_xr`, `fields_xr`, `enum_bytes_eq`, `enum_rest_xr`, `ptr_bcell_xr`, `ptr_xr`,
     `bleaf_leaf_xr`, `moved_xr`, `res_xr`, `bkfrz_xr`, `leaf_bownb_tok`.
   - **Slot exchange** `bkslots_xexch` (the generalization of `bkslots_exchange` planned in the
     notes: any references `fbs'` of a range whose slots are `Some 1` or `None`; it returns that
     they are the stored slice and that every slot of the range was `Some 1`).
   - **Frame exchange and return.** `pctx_hoffset K` (the static offset of the hole;
     `pctx_hole_offset_hoffset`, `pctx_thin_ptr_hoffset` in a region); `pctx_xfree K n` (at each union step of
     the region: the hole's `n` bytes fit in the field and are not exclusive bytes of the context
     of the field, `pctx_excl K' []`), `pctx_ufit` (the fits); `elem_of_pctx_excl` (`k ∈ pctx_excl K
     X ↔ k ∈ pctx_excl K [] ∨ ∃ j ∈ X, k = pctx_hoffset K + j`, given the fits). `pctx_obgownb_xexch`:
     in a region with `PctxUExcl K`, frame at `Xh = []` ∗ hole bytes at `bkh` ={E}=∗ `⌜pctx_xfree K
     n⌝` ∗ frame at `Xh = seq 0 n` ∗ bytes at the root's backend (level by level from the hole;
     the disjointness of `pctx_xfree` is learnt from the slots: a reference at an empty counter is
     impossible). `pctx_obgownb_xret`: the converse (`bkslots_return` per level; the storages get the
     new bytes, `union_tpin_storage`, `union_frest_storage`: only non-free bytes change), given
     `pctx_xfree`. `ucover_nosibs`, `union_excl_nosibs`.
   - **The exclusive access in a region.** `ltype_obown_xopen` (premises `PctxNoRef K`, `PctxSwf K`,
     `PctxUExcl K`, `pctx_in_region K`, `lty_forget lt`, `lty_sized lt`, `pat_tok p`, `pctx_hfat K v
     = false`): the plugged place at `bk` ={E}=∗ the hole at **`bk`** (the root's backend; `[]` for a
     root in memory), the frame at `seq 0 (syn_bsize 𝔅)`, `pctx_xfree`. `ltype_obown_xclose`: frame
     (any `hole_cond ob`, `hole_ucond` by `PctxUExcl`) ∗ new hole at `bk`, either `lty_forget lt' ∧
     pat_tok p'` (its bytes returned, frame at `[] = lty_excl lt'`) or an exclusive leaf `lty_xleaf
     lt' p'` (`UniqBlocked`/`RsvBlocked` at their patterns, `DropBlocked`: `ltype_obownb_xleaf`, the
     frame stays at `seq 0 (syn_bsize 𝔅) = lty_excl lt'`) ={E}=∗ the plugged place
     (`pctx_rbytes` as `pctx_gclose_frame`).
   - **Deviation (internal):** the hole flag is `pctx_hfat K v = false` (union fields are never at
     fat positions; a region without unions uses the shared accessor, whose hole is then already
     at the root's backend).
   - **Not done (C2 remainder):** (1) the access through the whole context: thread an exclusive
     mode through `pctx_gacc_stmt`/`pctx_gcloser`/`pctx_gacc_res` (a flag `xb` with `⌜xb → bkh =
     []⌝` in `hole_bk` and the closer condition `lty_forget lt' ∧ pat_tok p' ∨ lty_xleaf lt' p'`),
     with `pctx_gacc_gen` taking the region lemmas (`pctx_gacc_reg`, `pctx_gacc_own_reg`) as
     hypotheses, so that pctx_xacc.v supplies their exclusive versions from `ltype_obown_xopen/
     _xclose`; the step lemmas only forward the new premise; then the `vroot_bacc*` family. (2) The
     "already exclusive" variant (X1): opening an exclusive leaf needs no exchange
     (`ltype_obownb_xleaf`), but its closer must return the bytes of the unblocked leaf, which needs
     `pctx_xfree K n` (the disjointness from the exclusive bytes of the field's context): it is not
     learnt from the slots there (they are `None` already). Options: (a) prove from the layout that
     `lty_excl` of a sibling lies in its range (false for slices; true for sized places without
     slice parts); (b) record `pctx_xfree`'s disjointness as a pure fact of the `PUnionF` frame
     (decision 33's (X2), at `pctx_excl K' []`); (c) unblock through a fold of the field. Needs a
     decision.

36. **Orchestrator decision (2026-12-06) on decision 35 (2): option (b).** Record the
   disjointness (the hole's bytes are not exclusive bytes of the field's context, `pctx_excl K'
   []`) as a pure fact of the `PUnionF` frame, maintained by every rule; the "already exclusive"
   variant keeps `PctxUExcl` (decision 34). Not implemented: see decision 38.

37. **C2 step 5 remainder (1): the exclusive access through the whole context (as implemented,
   all internal).**
   - **Modes** (pctx_acc.v): `pctx_gacc_stmt xb`, `pctx_gcloser xb`, `pctx_gacc_res xb`,
     `pctx_uacc_res xb`, `pctx_vbcloser(_gen) xb`, `pctx_vbacc_res(_gen) xb` (the flag first).
     `hole_bk xb vh bkh := ⌜vh → bkh = []⌝ ∗ ⌜xb → bkh = []⌝ ∗ bk_wf bkh`. The statement has the
     new last premise `hole_xpre xb K lt p := xb → pctx_xseen K → PctxUExcl K ∧ lty_sized lt ∧
     lty_forget lt ∧ pat_tok p` (only when the frame sees the exclusive bytes of the hole: an
     exclusive access to a hole whose region has no union step is the shared one, so writes may
     use `xb = true` everywhere); the closers' premise `hole_xok K lt lt'` is now `hole_xcond xb K
     lt lt' p' := if xb then (pctx_xseen K → lty_forget lt' ∧ pat_tok p' ∨ lty_xleaf lt' p') else
     hole_xok K lt lt'`. Both are convertible across non-union steps, so the step lemmas only
     forward them (`[done]`).
   - **Deviation in form (internal): one hook instead of the region lemmas as hypotheses.** The
     region cases (`pctx_gacc_reg`, `pctx_gacc_own_reg`, the region case of `vroot_bacc_own`) are
     written once, generic in `xb`, given `hole_xhook xb`: in a region rooted at `[]`, (frame at
     `lty_excl lt`, hole at `bkh`) ={E}=∗ (frame at some `Xh`, hole at `bkh'` with `xb → bkh' =
     []`, and back: frame at `Xh` and a new hole satisfying `hole_xcond` ={E}=∗ frame at `Xh'`
     with `pctx_xseen K → lty_excl lt' = Xh'`, new hole at `bkh`). `pctx_gclose_frame` is at any
     `Xh` with that premise. `hole_xhook_shared` (pctx_acc.v, identity) and `hole_xhook_excl`
     (pctx_xacc.v: without a union step the hole is at `[]` already, `pctx_obgownb_xunseen`;
     otherwise the conversion `ltype_obownb_xr` and `pctx_obgownb_xexch`, back
     `pctx_obgownb_xret` or `ltype_obownb_xleaf`). This replaces `ltype_obown_xopen/_xclose`
     (deleted) and avoids three copies of the region proofs. `pctx_gacc_gen xb` takes
     `hole_xhook xb`.
   - **Lemmas.** Generic: `pctx_gacc_m`, `vroot_bacc_own/_uniq_hole/_uniq_cpd/_uniq` (now with
     `xb`, the hook and `hole_xpre`), `vroot_bacc_gen_olft_m/_gen_blft_m/_gen_m/_olft_m/_blft_m/_m`.
     Shared (statements as before, results at `false`): `pctx_gacc`, `vroot_bacc_gen_olft`,
     `vroot_bacc_gen`, `vroot_bacc_olft`, `vroot_bacc` (`vroot_bacc_gen_blft`/`_blft` only as `_m`;
     no downstream use). Exclusive (pctx_xacc.v): `pctx_xgacc`, `vroot_xbacc_gen`, `vroot_xbacc`.
   - Moved to pctx_acc.v (from pctx_xacc.v, unchanged): `lty_sized`, `lty_forget`,
     `ltys_forget`, `lty_forget_struct/_union/_sumany`, `lty_excl_forget`, `pat_tok` and its
     lemmas, `lty_xleaf`, `ltype_obownb_xleaf`, `lty_excl_xleaf`. New: `pctx_obgownb_xunseen`,
     `pctx_hfat_region_false`, `pctx_xseen_hfat`.
   - Downstream (C3): the closers' destructs keep their arity; `hole_bk` has one more pure
     conjunct (`[%Hvf #Wf]` patterns become `(%Hvf & %Hxb & #Wf)`); results mention `false`;
     uses of `vroot_bacc_gen_olft/_olft` are unchanged (shared wrappers kept).

38. **X1 with decision 36 does not work as stated (open, stopped before any `.v` change; needs a
   decision).** The `PUnionF` frame is created only by `ltype_obown_gplug_open` (the split law
   `ltype_obown_union_field` from `union_cnode`), for any hole. To record `∀ j < n, pctx_hoffset K' + j
   ∉ pctx_excl K' []` (or the weaker `∀ j ∈ Xh, …`) there, the opening must prove it, and nothing
   in `union_cnode` or in the resources gives it: `union_excl` is a set (two exclusive leaves of
   the field over the same byte give one `None` slot), exclusive leaves hold no per-byte resource
   (`uniq_blocked_owned_b` lends its bytes; `drop_blocked_bleaf` holds `drop_lender`), and the
   non-exclusive bytes of the hole are only seen through its tokens after a conversion (which
   needs `lty_forget`). The fact holds for well-formed place types (struct fields are apart;
   below `PctxUExcl` the nested unions in the region have no valid siblings; `union_excl` filters
   to the field ranges), but fails for malformed slice places (`ConcatLty l r px` with `l` longer
   than `px`), which is why it is not a layout fact (decision 35 (a)). Since the frame is closed
   back into `union_cnode` between the borrow (which learns the disjointness from the slots,
   `pctx_obgownb_xexch`) and the unblock, the fact has to persist in `union_cnode` or be static.
   Options:
   (b1) **recommended:** `union_cnode` records, per valid field, `NoDup (Xs !! j)` (the exclusive
     bytes of the field have no repetitions; `Xs = ults_excl` is static). With the segment
     structure of `pctx_excl K X` (`elem_of_pctx_excl`, and NoDup of concatenations), NoDup of
     `pctx_excl K (seq 0 n)` with the fits gives exactly the X1 disjointness; the frame records
     it (decision 36) or derives it at the unblock. Maintained: the shared closers keep `lty_excl`
     (`hole_xok`); the exclusive closer keeps it (`[]`: sublist; `lty_xleaf`: from `pctx_xfree`,
     learnt by `pctx_obgownb_xexch`); (U) creates `OfTy` fields (`[]`); the unblock in ltype.v
     removes elements (sublist). Changes ltype.v (`union_cnode`, the union unblock, the split law
     in pctx_tree.v), lpath.v (frame), the destructs in bown_obs.v/bmask_plug.v/pctx_tree.v/
     pctx_acc.v/pctx_xacc.v; full rebuild. About 1–2 days.
   (b2) a static, computed premise on the X1 rules (`NoDup (lty_excl (pctx_plug K lt))` of the
     field, or of the whole place), used at the unblock with the same NoDup lemma; no node change,
     but a new premise on `unblock_tctx_oplace`/`_vplace_deep`/`_oplace_deep` (computed, holds for
     every concrete place). About 0.5 day.
   (c) unblock below an unfolded union through a fold of the field (decision 35 (c)).
   Until decided, `hole_xpre` requires `lty_forget lt` for an exclusive access that sees the
   exclusive bytes; unblocking an exclusive leaf below an unfolded union has no accessor
   (the shared closer's `hole_xok` forbids it).

39. **Orchestrator decision (2026-12-06) on decision 38: (b1); as implemented (all internal).**
   (b2) is rejected (it would add a premise to public unblock rules).
   - ltype.v: `uxnd vm Xs := ∀ j ks, vm !! j = Some true → Xs !! j = Some ks → NoDup ks`;
     `union_cnode` records `uxnd (valid fields) Xs` (last conjunct of the pure part, after
     `union_msep`). No proof in ltype.v changed (nothing there builds a node with other `Xs`).
   - lpath.v: the `PUnionF` frame records `uxnd (uf_pat os i) (<[i := pctx_excl K Xh]> (ults_excl
     os))` (last conjunct, after `pctx_mplug`). The split law `ltype_obown_union_field`
     (pctx_tree.v) has it at `lty_excl C`; the change lemmas keep `Xh`, so they keep it.
     bown_obs.v (`union_cnode_cases`), pctx_tree.v: destruct patterns only.
   - pctx_xacc.v: `pctx_excl_perm` (in a region, with the fits `pctx_ufit K n` and `X ⊆ [0, n)`:
     `pctx_excl K X ≡ₚ pctx_excl K [] ++ ((pctx_hoffset K +) <$> X)`), `pctx_excl_nodup` (NoDup of
     `pctx_excl K X` ⟺ NoDup of `pctx_excl K []`, of `X`, and `X` at the hole's offset apart from
     `pctx_excl K []`), `uxnd_insert`; local list helpers (`imap_insert'`, `concat_insert_perm`,
     `concat_zip_mid_perm`, `filter_all_id`, `fmap_add_add`, `fmap_add_0`,
     `union_excl_insert_perm`). Maintained: `pctx_obgownb_xexch` (frame `[]` → `seq 0 n`: NoDup from
     the disjointness learnt from the slots), `pctx_obgownb_xret` (`seq 0 n` → `[]`: sublist);
     shared closers keep `lty_excl` (`hole_xok`); `union_xr` keeps the pure facts; (U) (C4)
     creates `OfTy` fields (`[]`).
   - **X1 (as implemented):** `pctx_obgownb_xfree` (frame in a region at `Xh = seq 0 n0`, hole of
     `n0` bytes ⊢ `⌜pctx_xfree K n0⌝`: the fits from `union_tpin`/`pctx_obgown_self`, the
     disjointness from `uxnd` and `pctx_excl_nodup`). `hole_xpre xb K lt p := xb → pctx_xseen K →
     PctxUExcl K ∧ lty_sized lt ∧ (lty_forget lt ∧ pat_tok p ∨ lty_xleaf lt p)`. `hole_xhook_excl`:
     an exclusive leaf hole is converted to `[]` as it is (`ltype_obownb_xleaf`), the frame stays at
     `lty_excl lt = seq 0 (syn_bsize 𝔅)`, and `pctx_obgownb_xfree` gives the `pctx_xfree` that
     the return of new bytes (`pctx_obgownb_xret`) needs; the closer is shared by both cases. So
     `pctx_xgacc`, `vroot_xbacc(_gen)` are also the "already exclusive" accessors (no new lemma
     names; `PctxUExcl K` is required, decision 34).

40. **C3: the gaps of decision 30 (2) lifted (as implemented, all internal).**
   - `pctx_nounion` (pctx_tree.v) is deleted. New (pctx_tree.v): `ltype_obownb_rfn_pmeta`
     (`ltype_obownb bk o false v iv lt m p (lty_rfn lt x ζm q) tπ … ⊢ ⌜prfn_pmeta (lty_rfn lt x ζm q)
     = syn_pmeta x⌝`, at any backend; the proof of `ltype_own_grfn_pmeta` at byte trees) with the
     local `ltype_obownb_part_gen` (as lpath.v's `ltype_own_part_gen`). `ltype_own_gplug_pmeta`,
     `vroot_bown_gplug_pmeta`, `vroot_bown_gplug_open_rfn` lost the premise `pctx_nounion K`;
     `ltype_obown_plug_hole` lost its conjunct `⌜pctx_nounion K → bk = [] → bkh = []⌝`.
   - The guarded pointer load (R13, for the evaluation of places): `wp_ptr_bcellb_load` (pctx_tree.v:
     `↑naN ⊆ E → pm_kind pm = k → bk_wf bk -∗ ptr_bcellb bk l l' pm tπ -∗ WP Load … {{ … ∗
     ptr_bcellb bk l l' pm tπ }}`, through `bkfbytes_guard` at `↑naN = ↑NllftG`, no later, `£ 0`).
     `pctx_obgown_pe_wp` takes `↑naN ⊆ E` and `bk_wf bk` instead of `bk = [] ∨ pctx_hasptr K =
     false` and `pctx_uptrfree K` (the pointer cells at any backend; the union step passes `bk_wf
     (γ :: bk)` from its storage). `wp_vroot_bframe_expr` takes `↑naN ⊆ E` instead of
     `pctx_uptrfree K`. R13's budget check: the pointer loads need no credit and no time receipt
     (`d = 0`).
   - Remaining gap: `pctx_uptrfree K` on the accessor family (decision 31), next step of C3.

41. **C3: the `pctx_uptrfree` gap of the accessor lifted (as implemented, all internal).**
   - `pctx_bptrs K n x l bss` takes `bss: list (bkend * list abyte)` (one pair per pointer step):
     a cell is `bk_wf bkp ∗ ptr_vcell_atb bkp l …` at the backend `bkp` of the node that holds it
     (the storage of an unfolded union above it, `[]` otherwise); `pctx_vbptrs` and the closers'
     `bss` likewise. `pctx_ptrs`' cells are `ptr_bkcell l l' pm := ∃ bk bs, bk_wf bk ∗
     ptr_vcell_atb bk l l' pm bs` (`ptr_bkcell_valid`, `wp_ptr_bkcell_load`).
   - The loads are guarded: `wp_ptr_vcell_atb_load` (pctx_tree.v; `wp_ptr_bcellb_load` is derived
     from it); `pctx_ptrs_pe_wp`, `pctx_bptrs_pe_wp`, `pctx_vbptrs_pe_wp`, `wp_pctx_vbptrs`,
     `wp_pctx_vbptr`, `wp_pctx_vfbptrs`, `wp_pctx_vbb` take `↑naN ⊆ E` (first premise).
     `wp_ptr_cell_at_load` deleted.
   - `pctx_gacc_stmt xb K o v lt` quantifies over the root backend `bk` (first), with the premise
     `pctx_in_region K → bk = []` (a region below an unfolded union is reached through the union's
     frame, so the region lemmas and `hole_xhook` stay rooted at `[]`) and the resource `bk_wf bk`
     (after `uniq_ctx`); the root is `ltype_obownb bk`. `pctx_gcloser xb K bk …`,
     `pctx_gacc_res xb K bk …` (the backend after `K`) close the root at `bk`. Step lemmas at any
     `bk`: pointer cells at `bk` (`pctx_gacc_own_reg`, `pctx_acc_own`, `pctx_acc_uniq_hole/_cpd`),
     pointees and bodies at `[]` (`bk_wf_nil`); `ltype_obown_concat_l/_r` at `{bk}`.
   - **`pctx_acc_union`** (re-added): the union step outside the region. The split law
     `ltype_obown_union_field` gives the field at `γ :: bk` (`bk_wf (γ :: bk)` from the storage),
     the inner access runs there; at closing, the field's bytes and marks are unchanged
     (`pctx_rbytes_noreg`) and its masks too (`xset_masks`, `prfn_bmask_noreg`), so the node is
     rebuilt from the same storage with the byte state `union_tbuild … (fin_upd tπs i tπi')` (as the
     union case of `pctx_obgown_change_same`); `lty_excl` of the field is unchanged
     (`pctx_excl_noreg`). `pctx_gacc_gen` has the union case through it.
   - Deleted: `pctx_uptrfree` (pctx_tree.v) and its premise on `pctx_gacc_gen`, `pctx_gacc_m`,
     `pctx_gacc`, `vroot_bacc_own/_uniq_cpd/_uniq/_gen_olft_m/_gen_blft_m/_gen_m/_olft_m/_blft_m/_m`,
     `vroot_bacc_gen_olft/_gen/_olft/_bacc`, `pctx_xgacc`, `vroot_xbacc_gen/_xbacc`. The wrappers
     (`pctx_gacc_m`, `pctx_gacc`, `pctx_xgacc`) are at the root `[]` (`pctx_gacc_res … K [] …`).
   - Downstream (C3): destructs of the cells in `bss` (`[bs]` → `[(bk, bs)]`, cell patterns get
     `W &` first); callers of the wp lemmas above get `↑naN ⊆ E` (`naN = NllftG`, from `lazyE ⊆ E`
     by `lazyE_NllftG`); `pctx_ptrs` cells are `ptr_bkcell` (`ptr_vcell_valid` → `ptr_bkcell_valid`);
     `list (list abyte)` → `list (bkend * list abyte)` in place_deep.v:43, place_read.v:716.

42. **C3 place files: conversions of a hole at a backend (open, needs a decision; analysed before
   any place-file change).** After decisions 31/41 the hole of every access and of
   `vroot_bown_gplug_open(_rfn)` is at a backend `bkh` (`hole_bown bkh …`, `ltype_obownb bkh …`);
   `bkh ≠ []` exactly when a field step of an unfolded union has the hole in its region. Every
   hole conversion stated at `[]` must then be stated at `bkh`, and closing the frame needs
   `lty_excl lt' = lty_excl lt` when the frame sees the exclusive bytes (`pctx_xseen K`: the frame is
   opened at `Xh = lty_excl lt`, `vroot_bown_gplug_close` closes at `lty_excl lt'`). Affected:
   - internal: `hole_bconv`, `hole_bconv_res` (place_own.v: `tctx_oplace_change_bhole(_rel)`,
     `oplace_change_bhole_res`, used by the manifest rules `tctx_unfold_oplace_own`/
     `tctx_fold_oplace_own` and the struct unfold/fold), `vplace_sconv`, `vhole_conv`
     (place_proj_cases.v), the `hole_bconv` users in slice_own_place.v. Fix: quantify them over the
     backend `bk` with `bk_wf bk`, re-prove the library instances at any `bk` (box unfold/fold with
     the cell at `bk`: `ptr_bcellb bk`, `bytes_frz_box_gen` at `bkfrz bk`; struct ↔ fields; …), and
     require `lty_excl` preservation (every current instance has `[]` on both sides). No public
     statement changes.
   - **printed decls** (manifest): `vplace_conv_pre`/`vplace_conv`, `vplace_conv_r`,
     `vplace_conv_gen` (place_puniq.v, place_slice_uniq.v; the premises of
     `type_change_vplace_instr`, `type_change_vplace_gen_instr`, `type_change_vplace_ctx_instr`),
     `opened_conv` (an `Owned`-mode entailment at `[]`). (`fhole_conv` is at a fat position, where
     `bkh = []` by `hole_bk`: no change.) Options:
     (V1) **recommended:** the decls quantify over the hole's backend (`∀ bkh, bk_wf bkh → …
     hole_bown bkh …`, with `lty_excl lt' = lty_excl lt` (or `hole_xok K lt lt'`) in the closer
     part). Formally a stronger premise of these rules; in practice every instance is a library
     lemma (the examples use only `vplace_conv_gen_shr_ctx`, `opened_conv_moved`, …), re-proved at
     any backend (design §4, row "conversions at a hole below `PUnionF`: generic at any bk").
     (V2) keep the decls at `[]` and give the rules a computed premise "no union step in the region
     of the hole" (then `bkh = []`, `pctx_obgownb_xunseen`): stronger premises of public rules, and
     conversions below unfolded unions are lost. (V3) both variants (the `[]` decls with the
     computed premise, new `_b` decls without): no existing statement changes, but every
     conversion rule and instance is duplicated.
   - `unblock_tctx_oplace`/`_drop` (manifest; keep `PctxUExcl K`, decision 34): the unblocked leaf's
     real bytes must go back to the storage when `bkh ≠ []`. They open the frame directly
     (`vroot_bown_gplug_open_rfn`), not through an accessor. Plan (internal, statements unchanged):
     a frame-level exclusive exchange for owned paths (`vroot_bframe` down to the region of the last
     pointer step, then `hole_xhook_excl`: the exclusive leaf as it is, the frame at `seq 0 n`, the new
     `OfTy` leaf's bytes returned by `pctx_obgownb_xret`), or rewrite the rules over `vroot_xbacc`.
   - `hole_ucond` mask-only check (decision 30 (1)): nothing in place_own.v needs it (its changes
     are `hole_keep`, i.e. same bytes and masks, or exclusive under `PctxUExcl`); the other files
     are not checked yet.

43. **User decisions (2026-12-06) on decision 42.** (1) Option (V1): `vplace_conv_pre`/`vplace_conv`,
   `vplace_conv_r`, `vplace_conv_gen`, `opened_conv` (and the internal `hole_bconv(_res)`,
   `vplace_sconv`, `vhole_conv`) quantify over the hole's backend `bkh` with `bk_wf bkh` and require
   `lty_excl lt' = lty_excl lt`; every library instance is re-proved at any backend. (2)
   `type_change_vplace_instr`, `type_change_vplace_gen_instr`, `type_change_vplace_ctx_instr` are
   removed from the manifest (they stay as internal lemmas), with the decls `vplace_conv`,
   `vplace_conv_gen`, `vplace_conv_r` (only their premises; `opened_conv` stays: it is the premise of
   `type_change_opened_vplace_instr`). Examples use only manifest items: examples/shr_fat.v
   (`box_shr_tail_split`, the only direct use of the three rules in the examples) now uses the
   manifest rule `type_change_vplace_shr_ctx_instr` at `K2 := PHole` (it is exactly the derived
   rule needed: the view change below a shared reference with a consumed context; so no new rule
   was added). Not yet checked (shr_fat.v is downstream of the C3 files).

44. **C3 place_own.v: conversions at a backend done; two rules need a decision (open, stopped).**
   - **Done (internal, as decision 43 (1)).** `hole_bconv`/`hole_bconv_res` quantify over the hole's
     backend `bk` with `(v → bk = [])` (a fat position is at `[]`, `hole_bk`) and `bk_wf bk`;
     `oplace_change_bhole_res`, `tctx_oplace_change_bhole(_rel)` take the new premise `lty_excl lt' =
     lty_excl lt` (the frame is opened at `lty_excl lt` and closed at `lty_excl lt'`) and get `bk_wf bkh`
     and `pctx_hfat K true → bkh = []` from the frame (`vroot_bframe_hole_bk`: `pctx_obgownb_bkwf`,
     `pctx_obgownb_hfat`). New section `bkfrz` (place_own.v): `bkfrz_g` (`bkfrz bk ⊣⊢ bkfbytes bk ∗
     bytes_frz_g`), `bkfrz_box_gen` (a box at `bk`: its pointer cell `ptr_vcell_atb bk`),
     `fields_bkfrz` (+ `fields_bkfrz_g`), `bkfrz_struct` (from `bytes_frz_g_struct(_split)` and
     `struct_bytes_xr`/`struct_vpad_atb_eq`), `fields_ofty_bownb(_const)` (as `fields_ofty_bown` at `bk`),
     `ltype_obownb_unfat` (a sized place at `bk` with `v → bk = []` is at `v = false`). Re-proved at any
     backend: `struct_ofty_frz_bown`, `struct_bown_ofty_frz` (implicit `bk`), `struct_ofty_bconv`,
     `struct_bconv_ofty` (with `lty_excl_struct_ofty`), `ownptr_ofty_unfold_bown1` (explicit `bk`),
     `ownptr_ofty_fold_bown_m` (implicit `bk`; both keep the tree of the box, which is the pointer's
     leaf since decision 28; `hole_rpin_ptr` deleted), `tctx_unfold_oplace_own`,
     `tctx_fold_oplace_own`, `tctx_unfold_oplace_struct`, `tctx_fold_oplace_struct` (statements
     unchanged). place_own.v elaborates up to `unblock_tctx_oplace`.
   - **Still to do in place_own.v, no decision needed:** `unblock_tctx_oplace` (has `PctxUExcl K`):
     the hole is opened at `bkh`; when `pctx_xseen K` the unblocked leaf's bytes must go back to the
     storages (X1). Plan: rewrite the proof over the exclusive accessor `vroot_xbacc(_gen)` at
     `POwn n K` (`vplace_own_open`; the hole is then at `[]`, the closer takes the new `OfTy` hole by
     `hole_xcond` (`lty_forget (OfTy ty) ∧ pat_tok PatLeaf`), `ob = Some fbs` with `hole_ucond` by
     `PctxUExcl`; `pctx_vacc_cred` is `0` on an owned path), or a frame-level induction over owned
     paths down to the last pointer step followed by `hole_xhook_excl`. Open sub-point: `hole_xpre`
     needs `lty_sized (UniqBlocked ty α)` when `pctx_xseen K` (the field of a union is sized; a lemma
     `pctx_xseen K → syn_sized 𝔅` is needed, e.g. from the frame's lengths or the union layout).
   - **(a) `unblock_tctx_oplace_drop` (manifest) has no `PctxUExcl K`.** At `bkh ≠ []` the new
     `Moved ty` leaf must hold the bytes at `bkh` (`moved_bleafb bkh`: tokens), but the lender gives
     back memory (`mem_cellv`), so the bytes must be returned to the storages: the frame goes from
     `Xh = seq 0 n` to `[]` (`pctx_obgownb_xret`), which needs every slot of the range to become
     `Some 1`, i.e. single coverage of the exclusive bytes (decision 33's second point; decision 34
     chose (X1): the "already exclusive" access takes `PctxUExcl K`). Options: (D1) **recommended:**
     add `PctxUExcl K` to `unblock_tctx_oplace_drop` (as `unblock_tctx_oplace`; a typeclass premise,
     solved automatically on paths without unfolded unions, so every current use should still
     resolve it; a stronger premise of a public rule relative to union-places); (D2) decision 33's
     (X2): record single coverage of the exclusive bytes in `union_cnode` and the `PUnionF` frame
     (ltype.v, lpath.v, destructs downstream, full rebuild; about 1–2 days), then neither unblock
     needs `PctxUExcl`.
   - **(b) The move out of a leaf at a backend (`wp_vplace_macc`, hence `type_move_place_instr`,
     manifest).** The access is shared (`vroot_bacc_olft`), so the hole is at `bkh`; its bytes are
     tokens (`bkfrz bkh`), and the load needs a guarded read (R13) instead of `wp_bytes_own_move`.
     For a cell-free value this works: the `Moved` leaf keeps the plain tokens (`moved_bleafb bkh`
     holds `bkmt bkh l bs`). For a value with cells it does not: with decision 34 the label bytes
     have tokens (`vc_ref γ _ (inl g)`) that agree with the storage, while the `Moved` leaf needs plain
     tokens, and the memory under the labels (inside the leaf's `gcells`, the cells' contents) is
     handed out by the move. Options: (M1) **recommended:** `moved_bleafb (γ :: bk)` keeps the
     label tokens and owns the memory of the label positions (at `[]` it is today's `l ↦b bs`: the
     label tokens are `True`); `moved_xr` (pctx_xacc.v) rebuilds the `[]` form from both; plus a guarded
     move-load at a backend (ltype.v, pctx_xacc.v; full rebuild); (M2) a relabelling exchange through
     the frame (a cell-carrying valid field is apart from every other valid entry, `union_fok`, so
     its bytes have count 1 at every union step; a new accessor mode that exchanges only the label
     positions); (M3) restrict the move below an unfolded union to cell-free values (a new premise
     of a public rule; not recommended).
   - `hole_ucond` mask-only check (decision 30 (1)): place_own.v needs no mask-only form (its
     changes are `hole_keep` or `PctxUExcl`).

45. **User decisions (2026-12-06) on decision 44, as implemented (place_own.v).**
   (a) D1: `unblock_tctx_oplace_drop` gains `` `{!PctxUExcl K} `` (as `unblock_tctx_oplace`;
   user-approved public premise). (b) No M1/M2: "when a cell is moved, the tokens of the cell
   must be taken (a cell is in one place at a time) and raw bytes are left behind; moving from a
   union field is a move of the whole union in Rust anyway". The move out of a leaf whose hole is
   below an unfolded union (`pctx_xseen K`) is restricted to cell-free values; a value with
   cells is moved by moving the whole union.
   - **New public premise of `type_move_place_instr`:** `` `{!PctxMoveNoCell K} `` with
     `Class PctxMoveNoCell K : Prop := implb (pctx_xseen K) (syn_nocell 𝔅)` (place_own.v,
     section `move_nocell`; `Hint Extern 0 (PctxMoveNoCell _) => exact I`), i.e. exactly
     `pctx_xseen K → syn_nocell 𝔅` (`pctx_move_nocell_xseen`), solved by computation; on a path
     without a union field step that has the hole in its region it is `True` (all existing
     uses). Manifest: `print PctxMoveNoCell`, `print pctx_xseen`.
     `type_memcpy_move_place_instr` (place_memcpy.v, the other user of `wp_vplace_macc`) gets
     the same premise when it is ported (C3).
   - `wp_vplace_macc` (internal): the access is exclusive (`xb = negb (pctx_xseen K)`,
     `hole_xhook_excl`; `hole_xpre` is vacuous since the frame does not see the hole) unless
     the frame sees the hole, then shared; the continuation gets the bytes at the hole's backend
     `bkh` (`bkfrz bkh`, `bk_wf bkh`, `bkh ≠ [] → pctx_xseen K`) and the closer takes the plain
     bytes at `bkh` (`bkmt bkh l bs`). `type_move_place_instr`: at `bkh = []` the owned move as
     before (`wp_bytes_own_move`, cells moved with the value); at `γ :: bk` the cell-free guarded
     load `wp_bkfrz_load_nocell` (new, place_own.v: the frozen bytes are plain,
     `bytes_frz_g_plain`, read through `bkfbytes_guard` with `wp_load_na_guarded`, no later, no
     credit), the `Moved` leaf keeps the plain tokens at `bkh`.
   - `unblock_tctx_oplace`, `unblock_tctx_oplace_drop`: proved over the exclusive access
     `vroot_bacc_gen_olft_m true (POwn n K)` with `hole_xhook_excl` (the hole at `[]`; the new
     `OfTy`/`Moved` leaf owns its bytes, `hole_xcond`, and returns them to the storages). Their
     `hole_xpre` needs `lty_sized` when `pctx_xseen K`: from the leaf itself, before the access
     (`vroot_own_peek`, a pure fact of the opened root box; `vroot_bown_uniq_blocked_xseen`: a
     blocked leaf whose exclusive bytes the frame sees is not at a fat position,
     `pctx_xseen_hfat_gen`, hence sized; `vroot_bown_drop_blocked_sized`: a drop-blocked leaf is
     sized). Statements of `unblock_tctx_oplace` unchanged.
   - Moved/added internal lemmas: `pctx_owned_movable` moved from place_res_rslv.v to
     place_own.v (same statement, still in the manifest); `pctx_gmovable_uend` moved up;
     `pctx_ulfts_owned`, `pctx_vacc_cred_own`, `pctx_hmode_owned`, `pctx_xseen_hfat_gen`,
     `bkfrz_pbrel`, `bkfrz_aligned`.
   - `hole_ucond` mask-only check (decision 30 (1)): place_own.v needs none (unblocks: `PctxUExcl`;
     moves: `hole_ok_same`).

46. **C3: `hole_xpre` without `lty_sized` for exclusive leaves (as implemented, all internal).**
   The deep unblock `unblock_tctx_vplace_deep` (place_puniq.v) has a value root (possibly a
   unique borrow), so the peek of decision 45 is not available. Instead, `hole_xpre xb K lt p :=
   xb → pctx_xseen K → PctxUExcl K ∧ (lty_sized lt ∧ lty_forget lt ∧ pat_tok p ∨ lty_xleaf lt p)`
   (pctx_acc.v; weaker than before): an exclusive leaf that is not at a fat position is sized by
   its own resource (`ltype_obownb_xleaf_sized`, pctx_acc.v), and `hole_xhook_excl`
   (pctx_xacc.v) derives the sizedness from the hole in that case. The peeks of decision 45
   (`vroot_own_peek`, `vroot_bown_uniq_blocked_xseen`, `vroot_bown_drop_blocked_sized`) are
   deleted from place_own.v; `pctx_xseen_hfat_gen` moved to place_puniq.v (with
   `pctx_ltail_xseen`).

47. **C3 place files (as implemented).**
   - **V1 (decision 43) as implemented:** `vplace_conv_pre K lt lt' P f := hole_xok K lt lt' ∧ ∀ x
     … tπh bkh G E, … → (pctx_vfat K → bkh = []) → … ⊢ … -∗ bk_wf bkh -∗ … hole_bown bkh …` (the
     exclusive-bytes requirement is the weaker `hole_xok K lt lt'`, i.e. only when the frame sees
     the hole; `vplace_conv_of_uniq` proves it from `pctx_uend_xseen`). `vplace_sconv` has the
     backend too (no `hole_xok`); `vplace_conv_sized` and `vplace_conv_same` take `hole_xok K lt
     lt'` as a new first premise; `hole_bown_unfat` (a sized hole at `bk` with `v → bk = []`).
     All library instances in place_puniq.v, place_deep.v, place_pshr.v are at any backend
     (`bkfrz_uniq_bor_gen`, `bkfrz_box_gen`, `bkfrz_at_thin_ptr_gen`, `bkfrz_sum`; the trees of
     box/uniq nodes are those of their pointer cells, btree removal).
   - **Borrows and unblocks of leaves (place_puniq.v, place_deep.v):** `borrow_wp_owned`,
     `unblock_tctx_vplace_deep`, `vplace_leaf_acc` use the exclusive access (`vroot_xbacc(_gen)`;
     the hole at `[]`); `borrow_wp_fat`, `borrow_wp_uniq`, `unblock_tctx_vplace_uniq`, the shared
     unblock and the reads stay shared (`hole_xok` from `pctx_ltail_xseen` / `pctx_uend_xseen` /
     `lty_excl` both `[]`).
   - **Discriminant reads at a backend (no public premise):** `wp_get_discr_bkfbytes`
     (place_sum.v; through `bkfbytes_guard`, no later, no credit) and `wp_get_discr_frz` at
     `bkfrz bk` with `bk_wf bk`; used by `type_case_oplace`, `type_case_vplace_deep`,
     `type_case_oplace_res`. Statements unchanged.
   - Internal signature changes: `pctx_beval` and `wp_pctx_bptrs`/`wp_pctx_bptr`,
     `wp_pctx_vlfbptrs` take `↑naN ⊆ E` (callers in place_proj_rules.v, place_two_phase.v to
     adapt); `pctx_vin` of `PUnionF` (place_pshr.v): the valid siblings are valid entries *at
     which the value is in their place types* (siblings are any `option lty` now).
   - `hole_ucond` mask-only check (decision 30 (1)): none needed in place_puniq.v, place_sum.v,
     place_deep.v, place_pshr.v, place_res.v (conversions keep bytes and masks, `hole_keep`;
     writes go through the exclusive access with `PctxUExcl`).

48. **C3 lty_forget.v (as implemented, all internal; `lty_forget.vo` built, `4faadd8e`).**
   Orchestrator decision (2026-12-06): `lty_forget (UnionLty …)` keeps its general form (every
   valid field sized and forgettable, no cell-free restriction).
   - `ltype_own_fg_open`, union case (Owned mode, node at `[]`, fields at `[γ]`): the cell-free
     valid fields are retired with plain bytes (`uchildren_nb`, from the new `ltype_obownb_nb`:
     a cell-free place that owns its bytes has plain bytes at any backend, an induction like
     `ltype_obownb_xr_gen`); a valid field that may embed cells is apart from the other valid
     fields (`uapart`), so its range is at count 1: its references are exchanged for the memory
     (`bkslots_xexch`), its xr writer rebuilds it at `[]` and the IH forgets its cells
     (`uchildren_fg`); the remaining slots are at count 0 and withdrawn (`bkslots_withdraw_any`;
     plain: `union_frest` or the cell-free fields); the memory is assembled byte by byte
     (`mapsto_range_pos`, `big_sepL_exist_list`). Byte witness: `(union_fchunks (inr <$> bs),
     pnone)` (plain bytes, no entries). New helpers: `lty_pat_tok` (`lty_forget lt → pat_tok
     (lty_pat lt)`), `ucvm`/`ucb` (valid fields that may embed cells), `jcnt_cons_b`, `fg_stmt`,
     `bkN_lazyE`.
   - **Internal statement change:** `fgw_stmt` (hence `ltype_obown_fgw`) quantifies over the
     backend `bk` (first argument): `ltype_obownb bk o false false iv lt m (lty_pat lt) r tπ …`.
     Its caller place_forget.v:97 gets `[]` as the new first argument. Union case: constant tree
     bytes by `union_tpin` and the IH at `γ :: bk`, the value `(union_fchunks T, ys)` with one
     entry per valid field (`plist_choice`, `union_tree_pbrel`), masks by
     `prfn_bmask_union_none`.
   - `hole_ucond` mask-only check (decision 30 (1)): lty_forget.v has no hole conversion.

49. **C3 place_res_view.v: R2 analysis (open, needs a decision; no `.v` change).**
   - `lty_view (UnionLty …)` is still `view_union` (ltype.v:2678, unchanged by the counting
     change): either the leaf of the folded union (no valid field with a non-`OfTy` place type,
     `uvrole ≠ Some false`) or a single focus `i` (the only non-`OfTy` valid field) with
     `union_rest_grd` for the bytes outside field `i` and the views of all valid fields. A view
     of a union with two valid non-`OfTy` fields does not exist. So deleting UP-d26's disjunct of
     `lty_no_opened` (`ults_nsome ≤ 1 ∨ all OfTy`, manifest-printed) needs, besides the share
     proof, a new `view_union` with several focused fields (the bytes outside all of them
     guarded from the storage's counters, `vc_counters_guard`): an ltype.v change (full rebuild;
     every user of `view_union`: place_res_view.v, place_pshr.v, place_share*.v, place_read.v).
   - Independently of that, `share_view_stmt`/`share_view_fstmt` are stated at
     `ltype_obown` (`[]`), while the fields of `union_cnode` are at `[γ]`: the share of a field
     (its view) needs the share-view lemmas at any backend (premise `bk_wf bk`; at the leaves the
     guard of the references composed with `bkfbytes_guard`, no later). This generalization is
     needed in both options below (about 40 lemmas in place_res_view.v, place_share_comp.v).
   - Options: (R2a) generalize the share views to any backend and restate `share_view_union` on
     `union_cnode` with UP-d26's restriction kept (leaf case: the folded union's share from the
     counters' guard of the stored bytes and the `OfTy` fields' references; focus case:
     `union_rest_grd` from the counters at count 0 outside field `i`, the field's view from the
     IH at `[γ]`); no public change (the restriction stays as in union-places); about 1.5–2 days.
     (R2b) R2 proper: (R2a) plus a multi-focus `view_union` (ltype.v) and deleting the
     restriction from `lty_no_opened` (a weaker public premise of the give-up rules); about
     3–4 days, touching every view user. Recommendation: (R2a) now, (R2b) queued.

50. **Orchestrator decision (2026-12-06) on decision 49: (R2a).** Generalize the share-view
   lemmas (`share_view_stmt`/`share_view_fstmt`, the ~40 lemmas of place_res_view.v and
   place_share_comp.v) to any backend (leaves: the guard of the references composed with
   `bkfbytes_guard`), restate `share_view_union` on `union_cnode`, keep UP-d26's restriction in
   `lty_no_opened`. (R2b), a multi-focus `view_union`, is an optional follow-up after the merge.

51. **C3 place_res_view.v: two obstacles of (R2a) at `bk ≠ []` (open, needs a decision; no `.v`
   change).** Found when starting the port (the file still fails at :313, flag removal).
   - **(1) Shared-blocked leaves (blocks (R2a) as decided).** `view_leaf` (ltype.v:2563), case
     `PatShrBlocked α _`, keeps the inheritance in a borrow at memory bytes:
     `∃ d' g' fbs, ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ &{κ} ([†α] ={lazyB}=∗ rofty_owned_at m ty x fbs d' g' tid l)`.
     A shared-blocked leaf at `bk ≠ []` (`shr_blocked_owned_bb bk`, design §3.1: it lends
     `bytes_frz_b bk …`; the C3 share rules at token holes create such leaves, e.g. `&x.f` of a
     field `f` of an unfolded union below `&uniq`) has its inheritance at `bk`
     (`ofty_owned_atb bk`, tokens of the storage). The view needs it at `[]`: impossible
     (the references cannot be exchanged for the memory: the count need not be 1, and inside a
     borrow the exchange's mask `{[γ]} ⊆ ↑bkN` is not available to the closer, which runs at
     `↑NllftUsr ∪ ↑NllftUsr2`). In union-places the focused field owned memory bytes, so the
     case did not arise. Nothing consumes this inheritance of a view (grep: `rofty_owned_at`
     occurs outside ltype.v only where views are built, place_res_view.v:1224; place_share.v
     :1096–1110 only repacks it).
     Options: **(V2, recommended)** delete the inheritance from `view_leaf`'s
     `PatShrBlocked` case (a weaker view; ltype.v change, full rebuild from ltype.v; the users
     that repack it, place_share.v:1096–1110 and the builders in place_res_view.v, get
     simpler; no rule statement changes textually: the views only occur inside `ResUniqLty`'s
     interpretation and the view rules); (V3) keep it at any backend
     (`∃ bk, bk_wf bk ∗ &{κ} ([†α] ={lazyB}=∗ ofty_owned_atb bk …)`, also an ltype.v change,
     more work for no consumer); (V4) a premise excluding shared-blocked leaves below unfolded
     unions in the give-up rules (stronger public premise: not allowed).
   - **(2) Leaves with cells (no decision needed; more work than decision 49 assumed).** The
     view of an unblocked leaf needs `@[κ] &&> bytes_frz ty l x fbs` (plain bytes and the move
     rights of the cells, `gcells`); at `bk` the borrow gives `bytes_frz_b bk … = bkfbytes bk l
     fbs ∗ bytes_frz_g …`, and `bkfbytes_guard` only guards `gfbytes l fbs`. Leaf guards do
     not frame (`fguards_sep_disjoint` is false in Leaf), so the two guards (of `gfbytes` from
     `bkfbytes_guard`, of `bytes_frz_g` from the borrow) are combined with `guards_and_point`
     (bytes_comb.v, `mfp`). `mown_and` asks for disjoint locations, which fails for a cell of
     size zero at a plain byte's location; the plain bytes are only `MByte` elements and the
     cells only `MCell` elements (the two components of `memUR`), so a variant by component
     (`(a, ε)` and `(ε, b)` included in a valid element: so is `(a, b)`) needs no `NoZCell`.
     Plan: that variant and `mfp`-style footprints by component (in bytes_comb.v together with
     the ltype.v change of (1), or self-contained in place_res_view.v), then a lemma
     `bk_wf bk ⊢ (G &&{F; n}&&> bytes_frz_b bk ty l x fbs) -∗ G &&{F; n}&&> bytes_frz ty l x fbs`
     (`↑bkN ⊆ F`).
   - The other share views at `bk` look as planned: pointer cells (`ptr_bcellb bk`, plain
     bytes: `bkfbytes_guard` then `ptr_vgrd`), struct padding and enum rests (plain bytes),
     exclusive leaves (ignore `bk`), compound shared-blocked places (`view_shrblk` keeps no
     inheritance; `shr_zsview` is backend-free), `ShrLty` nodes (pointer bytes, no cells).

52. **Orchestrator decision (2026-12-06) on decision 51: (V2), as implemented.**
   - (1) ltype.v `view_leaf`, case `PatShrBlocked α _`: the conjunct `∃ d' g' fbs, ⌜d' ≤ d ∧
     g' ≤ g⌝ ∗ &{κ} ([†α] ={lazyB}=∗ rofty_owned_at m ty x fbs d' g' tid l)` is deleted (the
     view keeps no inheritance; nothing unblocks a view). `view_leaf` is not printed in the
     manifest; no printed definition text changed. Users simplified: place_res_view.v
     (`view_leaf_depth_mono`, `view_leaf_shrblk_pgrd`, `share_view_fshrblk`); place_share.v
     :1096–1110 still repacks it (to be simplified when ported).
   - (2) bytes_comb.v (imports bytes_backend.v now): `mel_isb` (the component of an element);
     `mel_op_incl`/`mown_and` take the weaker premise "elements of the same component are at
     different locations" (internal); new `mfpk P b` (an element of one component, with
     persistent facts), `mfpk_proper/_pers/_sep/_big_sepL/_point/_and`, `guards_mfpk_sep`,
     `mfpk_gfbytes` (bytes), `mfpk_gcells`, `mfpk_bytes_frz_g` (cells), and
     `guards_bytes_frz_b : ↑bkN ⊆ F → bk_wf bk ⊢ (G &&{F; n}&&> bytes_frz_b bk ty l x fbs) -∗
     G &&{F; n}&&> bytes_frz ty l x fbs` (no `NoZCell`).

53. **C3 place_res_view.v (as implemented, all internal; `place_res_view.vo` built).**
   - `share_view_stmt lt` quantifies over the backend `bk` (first) and takes `▷ bk_wf bk`
     (after `uniq_ctx`): the storage of an enclosing unfolded union is in the borrow, so its
     `vc_sto` is known one step later; the step budget `m + 2*d + 3` is unchanged (every case
     takes at least one step before it needs `bk_wf`, `step_fupdN_later_wand`).
     `share_view_fstmt` stays at `[]` (fat positions are at `[]`), so `lty_share_view` (used by
     place_res_rslv.v) is unchanged.
   - Leaves at `bk`: `share_view_ofty` (`leaf_share_view_atb`: the guard of `bkfrz bk` from the
     borrow, converted after a step by `guards_bytes_frz_b`, `bkfrz_grd_shr`),
     `share_view_shrblk` (its guard is of the bytes in memory; the inheritance at `bk` is
     dropped), `share_view_shr`; exclusive leaves through `share_view_fstmt_sized`, whose
     premise is now `ltype_obown … v=true … (lty_pat lt) ⊣⊢ ltype_obownb bk … v=false …`.
     Nodes at `bk`: pointer cells (`ptr_bcell_view` gives the guard at `bk`,
     `ptr_vcell_grd_view`/`ptr_vcell_atb_grd` convert), struct padding (`struct_vpad_atb_grd`,
     via `pad_grd_gen`), enum rests (`enum_rest_atb_grd`, `bkbytes2_grd`), `ltype_obownb_asarray`
     (a local copy of vplace.v's lemma at `bk`), `share_view_sshape_nil` at `bk`.
   - `share_view_union` (decision 50 (R2a), UP-d26's restriction kept): the node is lent; with
     a valid field `i` that is not `OfTy` (then the only valid field), the rest of the bytes is
     guarded from the slots of the storage (`bkslots_grd_gfbytes`: issuing references is an
     equivalence, `bkslots_issue`, then `bkfbytes_guard`; the slots outside field `i` hold the
     bytes, `elem_of_union_excl`), and the field is shared by the IH at `γ :: bk`. Otherwise
     (all valid fields `OfTy`) the folded union is shared as a leaf: plain bytes from the slots
     (all stored), the move rights of the cells from the fields' `bytes_frz_g` (one guard of
     their big separating conjunction), combined by component (`guards_mfpk_sep`) and folded
     by the new multi-entry fold `bytes_frz_g_union_fold_all` (pure part `union_frepr_fold`:
     bytes representing each valid entry at its field, plain elsewhere, cell fields apart ⇒
     the union value of the entries at the chunks; registries merged by `gcont_g_merge`); the
     facts (pins of the leaves, slices = stored bytes by `bkslots_agree`, fancy values) are
     taken out of the borrow first; `union_gho_own_fin` for the ownership predicate. These
     fold lemmas (place_res_view.v, before `lty_share_view2`) are what the fold (F) of C4
     needs (R6, "the join over several apart entries"); move them up then.
   - btree removal in the uniq share views (`prfn_den`, `bt_agree tπ tπ'`, `cpd_state` without
     `prfn_bexact`, `ltype_bown_obs_keep`'s new premises); `share_view_uniq_upool` deleted;
     `uniq_bnode_sep_pure` at `bk`; flag removal (`lty_sbl`, `lty_lft_union`,
     `lty_sbl_union`, `lty_view_depth_mono`, `lty_view_guard_proph`); `prfn_uchunks_uin`
     re-added (local to place_res_view.v). Deleted: `leaf_share_view_at` (memory version).
   - `hole_ucond` mask-only check (decision 30 (1)): place_res_view.v has no hole conversion.

54. **C3 place_res_rslv.v (as implemented; `place_res_rslv.vo` built, `42a90aa1`).**
   - btree removal in the uniq give-ups (`uniq_res_shrblk`, `uniq_res_cpd`): the property of the
     resolved controller is `(∀ π, (uπ π).1 = prfn_den r' π) ∧ (λ π, (uπ π).2) ./ ζl`; the new
     controller is the view's denotation (`lty_view_guard_proph` gives `prfn_den r'` directly).
     `lty_res_uniq_*`: the `uniq_nval` at a constant byte state (`prfn_bdep_const`; the child is
     at the existential form), the resolved node keeps the tree `tπ` and the pointer cell. The
     pool-mode case of `giveup_vplace_uniq_ctask` is deleted.
   - **`lty_res` (manifest `decl`, premise of `type_resolve_place_instr`) at any backend:**
     `lty_res_upd` quantifies over the hole's backend `bk` with `(v → bk = [])` (the shared
     access gives the hole at `bkh`), and a new field `lty_res_excl : lty_excl lt' = lty_excl lt`
     gives the closer's `hole_xok`. As decision 43 (V1) for `vplace_conv`: formally a stronger
     semantic premise of the rule; every instance is a library lemma (`lty_res_ofty`,
     `lty_res_struct`, `lty_res_uniq_leaf/_shr/_cpd`), re-proved without change of statement;
     the examples (place_res.v, untested_paths.v) only use these. **Needs confirmation** (same
     pattern as the approved V1).
   - `hole_ucond` mask-only check: none needed (the resolution keeps bytes and marks).

55. **C3 place_forget.v: `type_forget_place_instr` below an unfolded union (open, needs a
   decision; the rest of place_forget.v is ported).** The rule (manifest) forgets an
   `lty_forget` place at a movable hole into `Moved (lty_fold lt)`. The access is shared, so
   when the frame sees the hole (`pctx_xseen K`, the hole in the region of a union field step)
   the hole is at `bkh = γ :: bk` and its bytes are references of the storage; the new `Moved`
   leaf at `bkh` needs plain references (`moved_bleafb bkh`: `bkbytes bkh l bs`). For a value
   with cells the label references (`vc_ref γ _ (inl g)`) cannot become plain ones without the
   count 1 (decision 44 (b), the same obstacle as the move). When the frame does not see the
   hole, the exclusive access applies (`xb := negb (pctx_xseen K)`, as `type_move_place_instr`)
   and the proof at `[]` is unchanged. Options:
   (F1) **recommended:** `` `{!PctxMoveNoCell K} `` on `type_forget_place_instr` (as
   `type_move_place_instr`, decision 45: a value with cells below a union field is forgotten by
   forgetting the whole union; `True` by computation on every path whose frame does not see the
   hole, so every current use, all of which forget a whole place, resolves it). Proof at
   `γ :: bk`: a cell-free forget at a backend (`ltype_obownb_nb` extended with the alignment and
   `moved_rd`, the value witness from `ltype_obown_fgw`). `type_forget_oplace_uninit_instr`
   (`pctx_no_sum K`, no union step) and the other callers prove the premise internally.
   (F2) `` `{!PctxUExcl K} ``: the exclusive access always (`hole_xpre` from `lty_forget`,
   `lty_pat_tok`); simplest proof, but excludes cell-free fields with valid siblings.
   (F3) no new premise: an exclusive exchange of the hole's range through the frame (a
   cell-carrying field is apart from the other valid fields, `uapart`, so its range is at
   count 1 at every union step; a new accessor mode, as M2 of decision 44, which the user
   declined for moves).
   Done in place_forget.v meanwhile: `pctx_obgownb_nosum_bk` (a frame without sums or union
   fields is at the backend of its region or at `[]`), `tctx_oplace_moved_uninit` at the new
   `vroot_bown_gplug_open`/`_close_retype` (the hole at `[]` by `pctx_no_sum`). The file
   elaborates up to `type_forget_place_instr` (checked with that proof admitted in a /tmp copy).
   Downstream of place_forget.v: place_forget_gen.v, uniq_drop.v, drop_box.v,
   elaborated_drop.v (wait for the decision); the other C3 files do not depend on it.

56. **C3 place_res_ops.v … place_share.v (as implemented, all internal unless noted).**
   - place_res_ops.v: `view_pctx_acc`, union case: the siblings are any place types now, so
     the field `i` of the hole is either the focused field or a sibling of the focused field
     `i'` (then an `OfTy` hole at `PatLeaf`, `K = PHole`, closed as it was by `pctx_uhole`); its
     view is taken out of the views of the valid fields in both cases. Shared-blocked views have
     no inheritance (decision 52). `unblock_tctx_oplace_res`: the resolved leaf's pointer cell
     at the hole's backend. `pctx_rfn_den_change`, `pctx_no_ptr_valid`: no `uf_swf`.
   - place_read.v: `pctx_read` (internal) has no `uf_swf` conjunct at `PUnionF` (weaker).
     `vroot_bacc_cpd_fat`/`vroot_bacc_cpd` give the hole at its backend `bkh` (`hole_bk`, `[]`
     at the whole referent of a unique borrow) and their closer (`pctx_vbccloser`, with `bkh`)
     takes `hole_xok K lt lt'`; `crleaf_bread_gen`/`crleaf_bown_read` at any backend (`bk_wf bk`;
     leaves: `guards_bytes_frz_b`; padding: `struct_vpad_atb_grd`; `big_sepL2_cread` takes its
     premise as a persistent hypothesis); leaf reads at `bkh` (`bkfrz_val`, a guard of `bkfrz`
     converted by `guards_bytes_frz_b`); `wp_vplace_racc_ores` takes `↑naN ⊆ E`; the resolved
     root's pointer cell is loaded guarded (`wp_ptr_bcellb_load`). place_slice.v:
     `ltype_obown_asslice_sshape` at any backend (implicit `bk`).
   - place_write.v: `wp_vplace_wacc_owned` (has `PctxUExcl K`) uses the exclusive access
     `vroot_xbacc` (`hole_xpre` from `lty_forget`, `lty_pat_tok`); `wp_vplace_wacc_own`
     (`pctx_no_sum K`: no union step, the hole at `[]` by `pctx_obgownb_nosum_bk`, moved here
     from place_forget.v, which now imports place_write) takes `↑naN ⊆ E`.
   - drop_flag.v, maybe_moved.v build unchanged.
   - place_share.v: flag removal; `ofty_owned_share_atb` (the share of a leaf at a backend: the
     borrow of `bytes_frz_b bk`, its guard converted by `guards_bytes_frz_b`, the inheritance at
     `bk`) used by `type_share_vplace_noshr_ofty` at `bkh`; `wp_ptr_load_bexprb` (guarded
     pointer load) for the resolved root of `type_share_vplace_res`; "Inh" repacking deleted.
   - **Statement changes:** none of manifest rules. Internal: `lty_res` (decision 54).
   - `hole_ucond` mask-only check: none needed in these files (reads/shares keep bytes and
     masks, `hole_ok_same`/`hole_cond_same`; writes are exclusive with `PctxUExcl`).

57. **C3 place_sum_any.v: the join `SumLty` ↔ `SumAnyLty` below an unfolded union (open, needs a
   decision; no `.v` change).** `oplace_elt_change_bhole_rc` (internal; used by
   `tctx_oplace_sum_sumany`, `tctx_oplace_sumany_sum`, `tctx_oplace_sumany_map`,
   `tctx_incl_oplace_sumany_elim`, `tctx_fold_oplace_sumany`, `unblock_tctx_oplace_sumany`, all in the
   manifest) opens the frame at `Xh = lty_excl lt` and must close it at `lty_excl lt'`
   (`vroot_bown_gplug_close`), and its conversion must hold at the hole's backend `bkh`
   (`vroot_bown_gplug_open_rfn` gives `bkh`). `lty_excl (SumAnyLty EL lts) = []` (the `_` case of
   `lty_excl`, ltype.v), while `lty_excl (SumLty EL tyl i lt) = (enum_offset … i +) <$> lty_excl lt`. So
   when the frame sees the hole (`pctx_xseen K`: the enum is in the region of a union field step)
   and the payload has exclusive bytes (a blocked, reserved-blocked or drop-blocked leaf inside),
   the join changes the exclusive bytes of the hole; the frame would have to take the payload's
   memory bytes back into the storage while the blocked leaf still owns them: unprovable.
   (Below an unfolded union such a `SumAnyLty` cannot even be interpreted: its exclusive leaf
   owns memory bytes that the storage also holds.) Options:
   (S1) **recommended:** a computed premise `hole_xok K lt lt'`-like on the six rules, as a
   typeclass solved by computation (`` `{!PctxSumAnyOk K lts} ``, i.e. `pctx_xseen K → ∀ j,
   lty_excl (lts +!! j) = []`, `True` on every path whose frame does not see the hole, i.e. all
   existing uses): stronger premises of public rules; joins of enums with blocked payloads stay
   available outside union field regions. (S2) define `lty_excl (SumAnyLty EL lts)` as the
   exclusive bytes of every component at its offset and make the `SumAnyLty` interpretation own
   the memory of the positions that the current variant's payload does not cover (ltype.v
   change, full rebuild; value-dependent ownership of the frame's excluded bytes; about 1–2 days).
   (S3) a well-formedness condition on `SumAnyLty` below union field regions (a new flag in the
   position `wpos`; stronger `lty_wf_to`, also a public change). Everything else in
   place_sum_any.v is mechanical: the conversions of `oplace_elt_change_bhole_rc` at `bkh` (as
   `hole_bconv`: `∀ bk, (v → bk = []) → bk_wf bk -∗ ltype_obownb bk …`, `sumany_sum_obown` is
   already at any backend), `vroot_bown_gplug_open_rfn` with `(tπh bkh)`, `vroot_bframe_hole_bk`.
   Nothing else in C3 imports place_sum_any.v.

58. **C3 after decision 56: the non-blocked place files (as implemented).**
   - place_slice_uniq.v: `bkfrz_array_elems` (the frozen bytes of an array at `bk`: those of its
     elements, from `bytes_frz_g_array_split/_elems` and the local `bkfbytes_concat`);
     `ofty_array_frz_bown`, `asslice_bown_ofty_array_frz` at any backend (implicit `bk`; callers
     at `[]` unchanged); `cpd_unfold_uniq` without the `prfn_bexact` bullet; the owned branches
     through `vplace_conv_sized` (`hole_xok` by computation).
   - place_slice.v: the sub-slice conversions (`concats_bconv`, `slice_split/join_bconv`,
     `slice_to/array_to_slice_bconv`, `asslice_concats_bconv`, `slice_to/asarray_to_slice_bconv`,
     `ltype_obown_concat_sshape`, `ltype_obown_slice`, `ltype_obown_array_ofty`) at any backend
     (implicit `bk`; leaves `leaf_bownb bk`); a local copy `ltype_obownb_asarray` (as in
     place_res_view.v).
   - `vplace_conv_gen` instances at the hole's backend (V1): `vplace_conv_gen_uniq_hole`,
     `vplace_conv_gen_shr` (slice_uniq_place.v), `vplace_conv_gen_hole`, `vplace_conv_gen_shr_ctx`
     (place_proj_cases.v). `vhole_conv` (internal): the owned branch quantifies over the backend
     and requires `lty_excl lt' = lty_excl lt`; `vhole_conv_asslice/_concats` take
     `lty_excl X' = lty_excl X` (new lemmas `lty_excl_plug_concats`, `lty_excl_array_ofty`).
     place_proj_cases.v: btree removal in `vplace_conv_own_unfold_uniq` (the tree of the box is its
     pointer leaf, `bt_leaf fbs`).
   - slice_own_place.v: `ownptr_fat_conv` at any backend (explicit `bk`: the box's cell at `bk`,
     the fat hole at `[]` by `pctx_obgownb_hfat`; `pctx_umsep` from `pctx_obgownb_umsep`);
     `ownptr_bown_nomarks` at any backend; the box/slice `hole_bconv` instances at any backend;
     `tctx_oplace_change_bhole`'s `lty_excl` premise by `done`.
   - place_memcpy.v: **`type_memcpy_move_place_instr` takes `` `{!PctxMoveNoCell Ks} ``** (approved,
     decision 45); at `bkh = []` the copy with the cells as before, at `γ :: bk` the cell-free
     guarded copy `wp_bkfrz_memcopy_nocell` (new: `wp_memcopy_guarded` through `bkfbytes_guard`, no
     later, no credit; the source keeps the plain tokens).
   - place_opened.v: `vplace_conv_r` is V1 (`hole_xok K lt lt' ∧ ∀ … bkh …, (pctx_vfat K → bkh =
     []) → … bk_wf bkh -∗ … hole_bown bkh …`); **`opened_conv` (printed decl) quantifies over the
     backend** (`∀ bk (v iv: bool) …, (v → bk = []) → bk_wf bk -∗ ltype_obownb bk … -∗ |={lazyE}=>
     ltype_obownb bk …`) and has the new conjunct `lty_excl lt' = lty_excl lt` (decision 43 (1));
     `opened_conv_moved` re-proved; btree removal in `cpd_open_uniq` (`prfn_den_in`,
     `cpd_state_const` without premise).
   - place_shrblk_conv.v: `prfn_lconv` without `prfn_bexact` and with `prfn_den`;
     `shrblk_leaf_unfold/_fold` at any backend (implicit `bk`, `bkfrz bk`);
     `vplace_conv_shrblk_unfold/_fold` (internal) at V1 with the new premise `lty_excl lt = []`
     (`lty_excl_struct_ofty`, or by computation for arrays).
   - place_two_phase.v: the owned two-phase borrow over the exclusive access `vroot_xbacc` (the
     rule has `PctxUExcl K`; the hole at `[]`); the closers take `hole_xcond` (`hole_xok` from
     `pctx_uend_xseen` / `pctx_ltail_xseen` / equal `lty_excl`); `wp_pctx_vbptrs`,
     `wp_pctx_vfbptrs`, `wp_pctx_vlfbptrs` with `↑naN ⊆ E`; the reserved leaf's tree
     `BT bytes (Some <$> fbs)` (record with marks); `rsv_blocked_weaken_hbown` at any backend.
   - gmb_uniq.v, gsp_uniq.v: `prfn_place_v_ok` with two arguments. place_root.v, tstruct_place.v,
     pcell_slice.v, slice_subtype.v, slice_uniq.v, tstruct.v, unsize.v, unsize_uniq.v build
     unchanged.
   - **Statement changes of manifest items:** `type_memcpy_move_place_instr` (+`PctxMoveNoCell Ks`,
     approved); `opened_conv` (printed decl; V1, approved by decision 43). No others.
   - `hole_ucond` mask-only check (decision 30 (1)): none needed in these files (the conversions
     keep bytes and masks: `hole_keep`, `hole_cond_same`, `hole_kcond_proph`; the writes and
     exclusive borrows go through the exclusive access with `PctxUExcl`).
   - place_union.v (only examples import it) needs the union rules on `union_cnode` (C4); it was not
     touched.

60. **C3 place_share_comp.v (as implemented, all internal).**
   - `shrin_share_stmt` quantifies over the backend `bk` (first) and takes `bk_wf bk` (not under a
     later: the share owns the node). Leaves at `bk`: `bkfrz_lend` (the borrow of `bkfrz bk`, its
     guard converted by `guards_bytes_frz_b`, the inheritance at `bk`); pointer cells
     `ptr_vcell_lend` (`ptr_vcell_atb_grd`); struct padding `struct_vpad_atb_grd`; enum rests
     `enum_rest_atb_grd`. `leaf_bown_share(_l)`, `res_bleaf_share`, `res_bnode_share`,
     `res_bnode_cpd_share`, `uniq_leaf_share`, `uniq_cpd_share`, `fields_shrin_share`,
     `ltype_bown_asslice_sshape` at any backend; box pointees and `tstruct_shrin_share` at `[]`.
   - The union case on `union_cnode`: the slots are lent to `α`; every valid field is shared by
     the IH at `γ :: bk` in parallel (`big_sepL_shr_proc`; credits split by `lc_ultys`); the shared
     values are collected by `big_sepL_plist_choice` (ltype.v, no longer `Local`); the shared value
     of the union is `(rc, ys')` (`prfn_sval_union_entries`; `rc` is the chunks of the tree bytes,
     `prfn_uchunks_sval`); the tree bytes are constant (`union_tpin`). The guard of the frozen
     bytes: the plain bytes byte by byte (`guards_big_sepL_mfp`, `mfp_gfb`; at a byte of a valid
     field from the guard of the first covering field, `ufirst`, elsewhere from the slots,
     `bkslots_grd_gfbytes`), the move rights of the cells of the fields by footprints
     (`mfp_bytes_frz_g_syn`: the cells of a field without zero-sized cells are in its range, there
     are none in a cell-free field; cell fields are apart, `uapart`), combined by
     `guards_mfpk_sep` and folded by `bytes_frz_g_union_fold_all`. Shareable places have no
     exclusive bytes (`lty_shrinb_excl`, `union_excl_nil`). Deleted: `gho_share`,
     `uentries_share`, `leaf_bown_share_gen`, `lty_pgho_ofty`, `bytes_xgrd_union_entries`.
   - Moved upstream: the multi-entry fold family (`ucell_go_is_Some`, `omap_Forall2_is_Some`,
     `union_frepr_fold`, `gcont_g_merge`, `union_gho_own_fin`, `bytes_frz_g_union_fold_all`) from
     place_res_view.v to the end of bytes_exact.v; `ltype_obownb_asarray` (any backend, explicit
     `bk`) replaces vplace.v's `ltype_obown_asarray` (no other users); the local copies in
     place_res_view.v and place_slice.v are deleted.
   - Rules: `vroot_bacc_cpd(_fat)` give `bkh` (`hole_bk`; at a fat position `bkh = []`, from
     `pctx_falign_cfat`); the closers take `hole_xok` (`[//]`: `ShrBlocked lt α` has the exclusive
     bytes of `lt`); `wp_pctx_vbptrs`/`wp_pctx_vbb` with `↑naN ⊆ E`; btree removal
     (`ltype_bown_exact` gone, `prfn_den` in the observation, `shrblk_facts` with three pure
     conjuncts, `cpd_state` with one, `bt_agree tπ tπ'`); `ltype_bown_cpd_inr` at any backend.
     Unblocks: `unblock_shr_blocked_bown`, `cunblk_bown(_gen)` at any backend with `(v → bk = [])`
     (fat positions are at `[]`: `hole_bk`, `vroot_bframe_hole_bk`); `lty_cunblk_excl` (the frame
     of `unblock_tctx_oplace_comp` is closed at the exclusive bytes of the unblocked place, which
     are those of the place).
   - **Statement changes of manifest items:** none.
   - `hole_ucond` mask-only check: none needed (the closers keep bytes and masks,
     `hole_ok_same`).

61. **C3 place_fat.v … place_forget_gen.v (as implemented; `9940f3e6`, `9de56d86` and the
   place_forget_gen.v commit).**
   - place_fat.v: the accessors give `bkh` (`hole_bk`; `bkh = []` at the fat positions of the
     share rules, `Hvf`); closers `hole_ok_same` and `hole_xok` (`by intros _`);
     `wp_pctx_vbb`/`wp_pctx_vbptrs` with `↑naN ⊆ E`; the internal `wp_shr_vptr_fat`,
     `wp_shr_vb_fat`, `wp_shr_b_fat` take `↑naN ⊆ E` (for `pctx_ptrs_pe_wp`); `pctx_own_hfat_pm`
     over `pctx_obgownb` at any backend (decision 21 follow-up); new `pctx_obgownb_xunseen_bk`
     (a frame that does not see the hole has it at the backend of the root in its region, at
     `[]` below a pointer step), `vroot_bframe_xunseen`, `vroot_bframe_xh`, `pctx_hfat_xseen`;
     btree removal (`tstruct_fplace_bexact` deleted; `cpd_unfold_uniq`, `ltype_bown_obs_keep`
     with their new premise lists); `vplace_conv_own_fat` through `vplace_conv_sized` (`hole_xok`
     by computation) and `ownptr_fat_conv bkh`.
   - **Statement change (manifest `check`), needs confirmation:** `tctx_oplace_change_fhole`
     (and the internal `vplace_ghost_oplace_fhole`) gain the premise `pctx_xseen K = false`
     (second, after `syn_nslice 𝔅`). Its conversion premise is a conversion at `[]` (unchanged);
     the hole of a frame that sees it is at `γ :: bk`. Every caller (the six fat-hole rules of
     place_fat.v) has `pctx_hfat K true = true`, which implies it (`pctx_hfat_xseen`).
     Alternatives: (b) the V1 form of decision 43 (the conversion premise quantifies over the
     backend with `(pctx_hfat K true → bk = []) ∧ bk_wf bk`, plus `hole_xok`); (c)
     `pctx_hfat K true = true` (stronger than the chosen premise). Recommendation: as done.
   - place_proj.v, place_proj_rules.v build unchanged.
   - place_forget.v: decision 59 (F1) as approved: `type_forget_place_instr` takes
     `` `{!PctxMoveNoCell K} `` (manifest description updated); access mode `xb := negb
     (pctx_xseen K)` (`vroot_bacc_olft_m`); at `[]` the proof as before; at `γ :: bk` the cell-free
     forget through `ltype_obownb_nb` (lty_forget.v), whose internal statement `nb_stmt` now also
     gives `moved_rd iv 𝔄 bs` and the alignment (`bkfrz_nb`, `ptr_bcell_nb` with the read facts of
     the pointer bytes, new `moved_rd_fill_fields` for structs). `type_forget_oplace_uninit_instr`
     proves the instance (`pctx_no_sum_xseen`).
   - place_forget_gen.v: `pctx_own_hfat_okm(_root)`, `vroot_bframe_hfat_okm_root` over
     `pctx_obgownb`; the hole of a path without sums at `[]` (`pctx_obgownb_nosum_bk`; imports
     place_write).
   - `hole_ucond` mask-only check: none needed (closers `hole_ok_same`/`hole_keep_ok`).

62. **C3 uniq_drop.v: the droppable borrows below an unfolded union (open, needs a decision; no
   `.v` change).** `type_borrow_droppable_place_instr` and `type_borrow_droppable_box_instr`
   (manifest) take an owned path `K`, which may have union field steps. The lender gets the exact
   memory of the hole (the borrow of `udrop_body`; for the box, the memory of its pointer cell).
   When the frame sees the hole (`pctx_xseen K`) the hole is at `γ :: bk` and its bytes are
   references of the storage (counts ≥ 1): the memory needs the exclusive access (count 1, X1:
   `PctxUExcl K`). Options: (D1') **recommended:** `` `{!PctxUExcl K} `` on both rules (as
   `unblock_tctx_oplace_drop`, D1, which a `DropBlocked` leaf below such a union needs anyway);
   the proof through the exclusive accessor at `POwn n K` (the hole at `[]`, the new hole
   `DropBlocked ty α` an exclusive leaf, `hole_xcond` by `lty_xleaf`). `PctxUExcl K` holds on
   every path whose frame does not see the hole (a union step followed by a pointer step is
   ignored by `pctx_uexcl`, and `pctx_hasptr K = negb (pctx_in_region K)`), so it is the weakest
   computable form (lemma not written). (D2') decision 33's (X2): record single coverage in
   `union_cnode` (ltype.v, full rebuild), then no premise. The rest of uniq_drop.v builds
   (checked in a /tmp copy with the two proofs admitted). drop_box.v and elaborated_drop.v import
   uniq_drop.v and wait.

63. **C3 place_sum_any.v: decision 59 (S1) in part (WIP commit, does not build; open points
   need a decision).**
   - Done: the class `PctxNoExcl K Xs := implb (pctx_xseen K) (forallb (λ X, bool_decide (X = []))
     Xs)` (solved by computation, `Hint Extern … exact I`; `pctx_noexcl_elem/_hcmap/_one`);
     `elt_bconv` (the conversion of the element at the hole's backend, as `hole_bconv`);
     `oplace_elt_change_bhole(_rc)` take `hole_xok K lt lt'` and `elt_bconv` (the frame is closed at
     `lty_excl lt'`: by `hole_xok`, or by `pctx_obgownb_xh` when the frame does not see the hole);
     the element conversions take `pctx_xseen K → lty_excl (lts +!! i) = []`.
   - **New premises (exact), the weakest computable form of (S1):** `tctx_oplace_sum_sumany` and
     `tctx_oplace_sumany_sum`: `` `{!PctxNoExcl K ([lty_excl (lts +!! i)])} `` (only the
     component of the variant); `tctx_incl_oplace_sumany_elim`:
     `` `{!PctxNoExcl K (hcmap (λ _ lt, lty_excl lt) lts)} ``; `tctx_oplace_sumany_map`,
     `unblock_tctx_oplace_sumany` (and the internal `unblock_tctx_oplace_sumany1`): the same for
     `lts` and for `lts'`. `tctx_fold_oplace_sumany` and `tctx_oplace_ofty_sumany` need none (the
     components are leaves; the fold proves the instance of the elimination). The file elaborates
     up to `Section peek`. Manifest descriptions not yet updated.
   - **Open (1): `type_case_oplace_sumany` (manifest; not in decision 59's list)** converts the
     enum to the sum place at the variant of the value, as the elimination: it needs
     `` `{!PctxNoExcl K (hcmap (λ _ lt, lty_excl lt) lts)} `` too (same reason as decision 57).
   - **Open (2): the discriminant read at a backend** (`wp_get_discr_oplace_sum`, internal, used
     only by `type_case_oplace_sumany`). The hole is at `bkh`. The `discr_rest` alternative of
     `sumany_discr`: a guarded read of the rest bytes (as `wp_get_discr_bkfbytes`, place_sum.v; no
     decision needed). The `lty_forget` alternative reads the payload's bytes through
     `ltype_obown_peek`, which is stated at `[]`, fails at its `UniqLty` case already (shapes
     changed) and has its union case written for the deleted union node: it must be redone at any
     backend, and its `UnionLty` case on `union_cnode` needs the bytes of the union, which the
     storage holds. Options: (P2) **recommended:** a read-only peek: the guard of the bytes of
     the place at its backend (`bkfbytes_guard` for leaves; for `union_cnode` the guard of the
     slots' bytes and of the fields', as in place_share_comp.v, `bkslots_grd_gfbytes`), with the
     discriminant read by guarded loads (`wp_get_discr_gen`, as `wp_get_discr_bkfbytes`); no
     statement change; about 1 day. (P3) a non-destructive peek of the union (retire the
     children's references, withdraw, read, deposit, re-issue; `bkslots_withdraw`/`_issue`):
     about 1 day, no statement change. (P1) restrict the `lty_forget` alternative of
     `sumany_discr` (printed in the manifest) to payloads without unfolded unions (a stronger
     premise of `type_case_oplace_sumany`).

65. **C3 uniq_drop.v, drop_box.v, place_sum_any.v, elaborated_drop.v (as implemented; `fbc14ddf`,
   `73e5e5bf`, `d2a97b84`).**
   - uniq_drop.v, decision 64 (D1′): `type_borrow_droppable_place_instr` and
     `type_borrow_droppable_box_instr` take `` `{!PctxUExcl K} `` (after `PctxOwnedPath K`); the
     proofs go through the exclusive access `vroot_bacc_olft_m true` at `POwn n K` (`hole_xhook_excl`;
     `hole_xpre` by `lty_forget`/`pat_tok` of `OfTy`/`OwnPtrLty _ (Moved _)`; the hole at `[]`, the
     address by `wp_pctx_vbptrs`; the new hole `DropBlocked` is an exclusive leaf, `hole_xcond` by
     `right`; closers `hole_ok_same` (place) and `hole_cond_same_bytes` + `hole_keep_ucond` (box, the
     tree of the pointer bytes)); the place is opened/closed by `vplace_own_open/close (POwn n K)`.
     Manifest descriptions updated. drop_box.v builds unchanged.
   - place_sum_any.v, decision 64 (63 (1)): `type_case_oplace_sumany` takes
     `` `{!PctxNoExcl K (hcmap (λ _ lt, lty_excl lt) lts)} `` (after `lts`; the elimination
     `oplace_elt_sumany_sum` gets its premise by `pctx_noexcl_hcmap`).
   - **The peek (63 (2), deviation in the mechanism, internal):** not a guard of the place, but the
     bytes of the conversion at the backend: `ltype_obownb_peek : peek_stmt lt`, `peek_stmt lt := ∀ E
     bk o iv m p r tπ d g tid l, ↑bkN ⊆ E → lty_forget lt → pat_tok p → bk_wf bk -∗ ltype_obownb bk …
     ={E}=∗ bk_xrd iv 𝔄 E (λ bk', ltype_obownb bk' …) l bk`, where `bk_xrd` is `bk_xr` (pctx_xacc.v)
     with the fact `moved_rd iv 𝔄 (fb_erase <$> fbs)` (the induction of `ltype_obownb_xr_gen` with the
     facts of the old peek; the unfolded union by `ltype_obownb_xr` itself, which exchanges the bytes
     with its storage and back; every byte list is valid at the reads of a union). Reason: a guard
     out of the place would need guards out of its existentials; the bytes at `bk` are read with
     the guard of the storages (`wp_get_discr_bkfbytes`, place_sum.v), so the read itself is
     guard-based and the place is rebuilt at the same bytes. `wp_get_discr_rest` now reads through
     a guard `G &&{↑naN}&&> l ↦b b1 ∗ l2 ↦b b2` (the rest at `bkh` by `enum_rest_atb_grd`);
     `wp_get_discr_oplace_sum` opens the hole at `bkh` (`vroot_bframe_hole_bk`). place_sum_any.v
     imports place_res_view.v (for `enum_rest_atb_grd`) and guarding. Deleted: `gfbytes_fields_pad`,
     `leaf_bown_peek`, `fields_bown_peek`, `big_sepL2_fmap_diag`, `enum_rest_gfbytes`.
   - Manifest: descriptions of the `PctxNoExcl` rules (`tctx_oplace_sum_sumany`,
     `tctx_incl_oplace_sumany_elim`, `tctx_oplace_sumany_map`, `tctx_oplace_sumany_sum`,
     `unblock_tctx_oplace_sumany`, `type_case_oplace_sumany`; `tctx_fold_oplace_sumany` needs none)
     and the section prose; `tctx_oplace_change_fhole` already describes `pctx_xseen K = false`
     (decision 61, confirmed).
   - elaborated_drop.v (internal only): `edrop_stmt`/`edrop_fields_stmt` quantify over paths with
     `pctx_xseen K = false` (the drop of a subtree never steps into a union field; preserved by the
     struct, sum and box steps, `pctx_xseen_app`, `pctx_xseen_rew`; at the root `eq_refl`). From it:
     `PctxUExcl K` (`pctx_xseen_uexcl`: every union step is above a pointer step), `PctxMoveNoCell
     (POwn n K)` (the dead-part forget, decision 59 (F1)) and `PctxNoExcl` (the case of
     `edrop_enum_any_stmt`). `edrop_call_type` takes `` `{!PctxUExcl K} `` (for
     `unblock_tctx_oplace_drop`); `edrop_sum_norm_type` takes `` `{!PctxMoveNoCell (POwn n K)} ``.
     `type_elaborated_drop(_flags)` unchanged.
   - **Statement changes of manifest items:** exactly the approved ones of decision 64 (the two
     droppable borrows, `type_case_oplace_sumany`). None else.
   - `hole_ucond` mask-only check: none needed (closers `hole_ok_same`, `hole_keep_ucond`; the
     exclusive accesses have `PctxUExcl` anyway).

66. **C4 (as implemented).**
   - **Task 2, the `ults_jok` restriction lifted (pure weakening of public definitions).** The
     lender fold's union case (`union_owned_bytes_unblock`, ltype.v) no longer takes `ults_jok`:
     the side condition of `ubyte_fold` (`length cov ≤ 1 ∨ Forall is_plain cov`) follows from the
     node's `uapart` (a field that may embed cells and covers a byte is the only valid field
     there; otherwise every covering field is cell-free, so its bytes are plain), and the frozen
     bytes of the folded union are joined by `bytes_frz_g_union_fold_all` (one case instead of
     three). Then `lty_uok`'s union case is the conjunction over the children only, and
     `lty_wfg`'s union case lost the conjunct `match wp_uk s with UNone => True | _ => ults_jok
     lts end`; `lty_wfg_unfold_union` lost the premise. Deleted: `ults_jok`, `ults_jok_ext`,
     `ults_nsome_ext` (lpath.v), `ults_nsome_pos/unique` (ltype.v). No statement other than these
     definitions changed (the manifest prints `lty_uok`; `lty_wfg` is internal).
   - **Dead code deleted** (only the old union proofs used it): `uent_ok`, `syn_fval_union_nocell`,
     `union_fval_nocell_entries`, `ucell_go_nocell`, `ponly_of_nosibs`, `popt_map_offset_lookup`,
     `union_ty_own_laterN_pset` (ltype.v), `union_fval_nocell_single`,
     `syn_fval_union_nocell_uent` (pctx_tree.v), `bytes_frz_g_union_fold` (bytes_exact.v).
   - **New file `typing/place_union_node.v`** (before place_union.v): `bkslots_issue_all` and
     `bkslots_agree_all` (the tokens of several ranges, `rcount`), `bytes_frz_g_union_split_all`
     (the frozen bytes of a union split into those of all its valid entries: their cells by
     `gcells_union`, a sub-multiset of the cell entries), the union-of-leaves helpers moved from
     place_union.v (`usel`, `uleaves`, `uftys_usel`, `lty_fold_union_uofty`,
     `lty_rfn_union_uofty`, `pat_nth_uofty`, …, flag removed), `uapart_mono`, `uapart_one`,
     `union_msep_uin`, `ults_excl_uofty`, `lty_excl_union_uofty`, and the two node lemmas at any
     backend `bk` (`bk_wf bk`, mask `↑bkN`):
     `union_uofty_unfold_b` (the leaf `OfTy (union_ty UL (uftys tyl os))` at `bk` ⇒ the node
     `UnionLty UL tyl (uofty os)` at the same tree: `bk_alloc`, `bkslots_deposit` of all bytes,
     `bkslots_issue_all` for the valid fields; needs `uapart`) and `union_uofty_fold_b` (back, at
     a new tree `λ _, bt_leaf fbs` with the bytes of the old one and no marks; gives the pattern
     and `uapart`: `bkslots_agree_all`, the tokens retired by `bkslots_issue_all`, the storage
     withdrawn, `bytes_frz_g_union_fold_all`).
   - **place_union.v on `union_cnode`.** (U)/(F) in [Owned] mode by the two node lemmas at the
     hole's backend `bkh` (`hole_union_unfold`/`hole_union_fold`, V1 conversions
     `vplace_conv_union_unfold`/`_fold`: `hole_xok` first, both sides have no exclusive bytes); in
     [Uniq] mode by `cpd_unfold_uniq_gen`/`cpd_fold_uniq_gen` with the node lemmas at `[]`
     (`prfn_den_union_uin`; no `prfn_bexact`). (I): fold, `union_leaf_drop_b`, unfold at the
     smaller pattern (`uapart_insert_false`); `NoCell (𝔄l !!ₗ j)` kept (decision 6). (IL) in
     [Uniq] mode: the value of the body changed in place (`uniq_body_acc_lazy`, the payload at
     the new value by `bytes_frz_union_drop`) — the old unfold/fold round trip would need
     `uapart` of the value's pattern. U-6 unchanged (the generic write accessor is exclusive,
     `PctxUExcl K`). (W0): `vplace_at_change_hole` at `bkh` (callback with `bk_wf bkh`,
     `hole_xok` premise), the unfold after the write at a single valid field (`uapart_only`).
     Shared-view rules: P3 form, flag removed. Deleted: `union_uofty_obown`,
     `prfn_bexact_uin`, `union_leaf_drop` (at `[]`, replaced by `union_leaf_drop_b`),
     `ults_nsome_uleaves_*`, the old `vplace_at_change_hole`.
   - **Statement changes (public, manifest):** (a) approved shapes: `UnionLty UL tyl lts` (no
     flag) in every union rule; (b) §7 weakenings: `tctx_unfold_vplace_shr_union`,
     `type_unfold_vplace_shr_union_instr` lost the premise `(ults_nsome (uleaves tyl vm) <=? 1) =
     true ∨ NoCellL 𝔄l`; (c) **needs approval (decision 67 below):**
     `type_unfold_vplace_union_instr` / `type_unfold_oplace_union_instr` take `uapart UL 𝔄l vm`
     instead of that premise (a weakening of it, not the deletion of §7). Nothing else changed:
     (F), (I), (IL), U-6, (W0), the view folds have their statements of `a6077019` minus the flag.
   - Also fixed for task 2: the `lty_uok`/`lty_wfg` union destructs in lpath.v, lty_wf.v,
     place_read.v, place_res_view.v (one conjunct less).
   - Task 3 (optional (V), `PctxUExclB`): not done (not cheap: (V) needs a validation rule at a
     node with the token issue of a new field and its apartness; `PctxUExclB` a byte-level
     `hole_ucond`; both stay as in D12/D15).

67. **(U) needs `uapart` (open, needs approval).** §7 says the wf disjunct of (U) is deleted. It
   cannot be: the node records `uapart UL 𝔄l vm` (type-level: a valid field whose *type* may
   embed cells is apart from the other valid fields), and a union value may have two
   overlapping valid entries of which one has a cell type but no cells (e.g. `a: Option<PCell<u8>>
   = None` and `b: u8` at the same bytes); the value's own apartness (`union_fok`) only covers
   entries with actual cells. Options: (1) **as implemented:** (U) takes `uapart UL 𝔄l vm`
   (computed, implied by the old disjunct, so a weakening; trivially true for at most one valid
   field or cell-free fields); (2) relax the node to value-level apartness (an ltype.v change:
   `uapart` kept true by writes needs `PctxUExcl`, already there, but the node's pure facts and
   all union cases of the byte layer change). Recommendation (1).

## C1 end state and next steps

- Built: `bytes_backend.vo`, `ltype.vo`, `lpath.vo` (and their dependencies). Broken until C2:
  lty_wf.v (decision 12), bown_obs.v (focus-mode union cases: `union_lbnode_cases`,
  `union_focus_uchunks`) and every file that imports bown_obs.v, i.e. bmask_plug.v, pctx_tree.v,
  pctx_retype.v, pctx_acc.v and all place files and examples. Until C3/C4/C5: the place rules,
  place_union.v, the union examples, union_pool.v (imports the deleted place_union_pool.v).
- C2, in this order: (1) restore the union case of `lty_uok` (and `lty_wfg_gok`, lty_wf.v) together
  with the new union case of `ltype_owned_bytes_unblock_gen` (children unblock, the real bytes of
  ended exclusive leaves kept, tokens retired, the bytes withdrawn, the leaf rebuilt); (2) lpath.v:
  `PUnionF` with `hlist (option lty)` siblings, frames with backend output (design §3.3), delete
  `uf_swf`/`ufpassive`/the wf disjunct; (3) the split law `ltype_obownb bk (pctx_plug K lt) ⊣⊢ ∃ bkh,
  pctx_obgown K bk … bkh ∗ ltype_obownb bkh lt …`; (4) bown_obs.v, bmask_plug.v, pctx_tree.v union
  cases on `union_cnode`, validating `union_cpins`/`union_ctree` (decision 11; change them if the
  observations need it); (5) the shared accessor and `pctx_xacc`.

## C1 plan (stage C1; written before step 2)

### Interface of the backend parameter (implementation choice, internal)

- The fixpoints become `ltype_own_ogcpb (bk: bkend) (o c v iv: bool) lt …` and
  `ltype_obownb (bk: bkend) (o c v iv: bool) lt m …`, **with `bk` first**, and
  `Notation ltype_own_ogcp := (ltype_own_ogcpb [])`, `Notation ltype_obown := (ltype_obownb [])`.
  With `bk` first the existing derived notations (`ltype_own_gcp := ltype_own_ogcp false`,
  `ltype_bown`, `ltype_own_cp c`) and every partial application keep working, every existing
  statement means the `[]` instance, and printing is unchanged. Only reduction lists change:
  `cbn [ltype_own_ogcp ltype_obown …]` → `cbn [ltype_own_ogcpb ltype_obownb …]` (about 25
  occurrences in ltype.v, lty_forget.v, place_forget*.v, place_resolve.v; mechanical).
- The same pattern for every byte-owning helper that gets a backend: `leaf_bownb bk …` with
  `Notation leaf_bown := (leaf_bownb [])`, and likewise `ofty_owned_atb`, `ofty_rel_bb`,
  `shr_blocked_owned_bb` (only its inheritance changes: it gives `ofty_owned_atb bk`; the guard
  stays `bytes_xgrd` of the real bytes, design §3.1), `leaf_owned_sb`, `leaf_ownb`,
  `res_bleafb`, `moved_bleafb`/`moved_leafb` (`bkbytes bk l bs` instead of `l ↦b bs`),
  `enum_restb`, `pad_cellb`/struct padding, `ptr_bcellb` and the pointer nodes' own cells,
  `res_nodeb`/`res_bnodeb` (pointer cell). The `[]` instance is definitionally the old
  definition after `bkbytes_nil`/`bytes_frz_b_nil` (lemmas `…_nil`), so existing lemmas about the
  helpers keep their statements.
- Ignoring `bk` (design §3.1): exclusive leaves (`UniqBlocked`, `RsvBlocked`, `DropBlocked`:
  `uniq_blocked_owned_b`, `uniq_blocked_fat_owned_b`, `drop_blocked_bleaf`), fat-position leaves
  (`v = true`: `rleaf_bown`, `rofty_*`; never at `bk ≠ []`), views (`lty_view`). Pointer steps
  pass `[]` to the pointee (`OwnPtrLty`, `UniqLty`, `ResUniqLty`), and every `Uniq κ ξi` body
  (`cpd_own`) is at `[]`.
- Generic constructors (struct, sum, sum-any, array, concat, as-slice, as-array, opened,
  shared-blocked compound, maybe-moved) pass `bk` unchanged (D5 generic; no fallback needed so
  far, since passing `bk` costs nothing in the definition).

### The union node

- `UnionLty UL tyl lts` (no flag). Owned and byte-tree mode: `union_cnode UL U bk cs p r tπ d g
  tid l` of design §3.2, with `bkslots γ l fbs (λ k, if k ∈ X then None else Some (ucover cs
  k))`, `vc_sto γ (bkb bk)`, `⌜γ ∈ ↑bkN⌝`, and the children at `γ :: bk`. `X = lty_excl` of
  the children at their offsets, `ucover cs k` = number of `Some` children whose field range
  contains `k`. The pure part `union_cpins` (chunks `rc` = `fbs` overlaid by the masks of the
  exclusive children's trees, `tπ = union_ctree fbs X tπs`) is to be fixed when the node is
  written, as the analogue of today's `ufield_pin`/`umark_ok` restricted to `X`, and checked
  against the `prfn_uchunks`/`bmask_merge` lemmas that C2 needs (bown_obs.v, pctx_tree.v).
- `Uniq κ ξi`: `cpd_own … (λ p', union_cnode … [] (children at Owned 0) p')`.
- Deleted: `union_lbnode`, `union_lnode`, `union_focus`, `upassive`, `urole`, `uchild`,
  `uchild_fn`, `uchild_le*`, `lty_pgho`, `uent_ok` (if unused after C1; place_union.v uses it
  until C4), `union_pbnode`, `upool_*`, `upooled`, `bytes_frz_pure` (if unused), and their
  lemmas (`union_lbnode_mono/inv/otoks`, `upassive_mono`, `urole_otoks`, `upool_child_otoks`,
  `union_pbnode_children/otoks/depth_mono`, `upooled_depth_mono`, `lty_pgho_Some`).

### File order and expected breakage

1. step 1 (done): type.v, soundness.v, bytes_backend.v.
2. ltype.v: constructor change (`UnionLty` without flag); every `lty_*` fixpoint's union case
   (`b = false` conjuncts deleted from `lty_uknode`/`lty_shrinb`/`lty_forget`-style
   predicates that live here, wf disjunct deleted); the backend parameter; `union_cnode`,
   `lty_excl`, `ucover`; the generalization to any `bk` (with `bk_wf bk` where needed) of the
   inductive lemmas whose union case recurses: `ltype_own_bown`, `ltype_bown_owned_depth_mono`,
   `ltype_bown_iv_false`/`ltype_own_iv_false`, `ltype_obown_split`/`ltype_own_owned_split`,
   `ltype_bown_nonleaf`, `ltype_own_gcp_nonleaf`, `ltype_own_gcp_sized`, the otoks lemmas, and
   whatever else goes through `UnionLty`. The union case of `ltype_owned_bytes_unblock`
   (`owned_bytes_unblock`, ltype.v:7189–7765, design: C2) cannot be re-proved in C1: in C1,
   `lty_uok k (UnionLty …)` is temporarily `False` (so the union case is vacuous) and C2
   restores it with the new proof. `lty_uok` is printed in the interface report, so this is a
   temporary public change (never merged; to be reported to the orchestrator when done). ltype.v must build at the end of step 2.
3. lpath.v: `PUnionF` with `hlist (option lty)` siblings is **C2**; in C1 only what ltype.v's
   constructor change forces (the flag argument of `UnionLty` in `pctx_plug` and friends). If
   lpath.v cannot build without the C2 frame, C1 ends at ltype.v and lpath.v starts C2.
4. Deleted in C1: place_union_pool.v (and its `_CoqProject` line); the pool rules of the
   manifest (tools/interface/manifest.txt) are removed with it.
5. Broken by design after C1 until C2/C3/C4: everything downstream of ltype.v that mentions the
   union node or `UnionLty`'s flag (lpath.v, bown_obs.v, bmask_plug.v, pctx_tree.v, pctx_acc.v,
   lty_forget.v, place_res_view.v, place_share_comp.v, place_union.v, the union examples);
   other downstream files only need the `cbn` list renames, which are done in C1 when they are
   needed for those files to elaborate (they cannot be checked while lpath.v is broken).

## C3 status and next steps

- C2 is done (decision 39). Gate after decision 39 (`make -k -j16 vos && make -k -j16 vok`, at
  `bb31863c`): clean for every file up to and including pctx_xacc.v (and vplace.v, place_ghost.v).
  Failing, expected (C3): place_own.v (`bt_ptr` not found; `vos` and `vok`) and the files importing
  it; gmb_uniq.v:167, gsp_uniq.v:575 (`prfn_den_ok` with three arguments, decision 28).
- **C3 done so far (decisions 40, 41):** the `pctx_nounion` gap (decision 30 (2)) is lifted; the
  `bk = [] ∨ pctx_hasptr K = false` and `pctx_uptrfree K` premises of `pctx_obgown_pe_wp` and the
  `pctx_uptrfree K` premise of `wp_vroot_bframe_expr` are lifted (the guarded pointer load); the
  `pctx_uptrfree K` gap of the accessor family is lifted and `pctx_uptrfree` deleted (decision 41,
  `06104587`; pctx_tree.vo, pctx_acc.vo, pctx_xacc.vo, vplace.vo, place_ghost.vo built).
- **C3 after decision 44 (`ccd69099` + the place_own.v WIP commit):** decision 42 taken (43: V1, manifest
  removals, shr_fat.v uses `type_change_vplace_shr_ctx_instr`); place_own.v ported up to
  `unblock_tctx_oplace` (decision 44), still failing there (expected); decision 44 (a), (b) open.
- **C3 after decision 45:** place_own.v done (`place_own.vo` built): unblocks over the exclusive
  access, D1, the cell-free move below unfolded unions (`PctxMoveNoCell`); `pctx_owned_movable`
  moved from place_res_rslv.v to place_own.v. Next: the downstream files (step 0 below); in
  place_memcpy.v, `type_memcpy_move_place_instr` takes `PctxMoveNoCell K` (decision 45) and its
  source at `bkh ≠ []` is read by a guarded copy (`wp_memcopy_guarded_gen`).
- **place_resolve.v done** (`place_resolve.vo` built): `prfn_den_bt_den_eq`/`prfn_den_b_dep`
  deleted (btree-removal.md §3.4), the give-up controllers at `prfn_den r` (the dependency from
  `prfn_den r ./ ζl` directly), the pool-mode union case of `tctx_drop_vplace_uniq` deleted (no
  flag), `UnionLty` with three arguments, `prfn_den_ok` with two. maybe_moved.v ported
  (`hole_bconv_res` at any `bk`, `ltype_obownb_maybe_moved`, the `lty_excl` premise of
  `oplace_change_bhole_res`) but not built: it is downstream of drop_flag.v (place_read.v,
  place_write.v, minirust_ops.v).
- **Dependency order of the files still to port** (typing/, downstream of place_own.v; computed
  from the `Require`s): place_puniq (needs place_resolve, place_shr: both built), place_sum,
  place_deep, place_pshr, place_res, array, slice, rptr, minirust_ops, fn_ptr, lty_forget,
  place_proj_base, place_res_view, place_res_rslv, place_forget, place_forget_gen, uniq_drop,
  drop_box, place_res_ops, place_slice, place_read, place_write, drop_flag, maybe_moved,
  place_share, slice_own_place, place_root, place_slice_uniq, slice_uniq_place,
  place_share_comp, tstruct_place, place_fat, place_proj_cases, place_proj, place_sum_any,
  elaborated_drop, pcell_slice, place_memcpy, place_opened, place_proj_rules,
  place_shrblk_conv, place_two_phase, place_union, slice_subtype, slice_uniq, tstruct, unsize,
  unsize_uniq; then gmb_uniq.v/gsp_uniq.v and the examples.
- **Done after decision 45 (decisions 46, 47):** place_puniq.v, place_sum.v (the guarded
  discriminant read needed no public premise), place_deep.v, place_pshr.v, place_res.v; array.v,
  slice.v, rptr.v, minirust_ops.v, fn_ptr.v, place_proj_base.v build unchanged.
- **lty_forget.v done** (decision 48; `lty_forget.vo` built). place_res_view.v: R2 analysis
  (decision 49) needs a decision before the port.
- **(Older survey of the next two files, before decisions 48–49):**
  - **lty_forget.v** (fails at :43, `UnionLty` with three arguments). Mechanical: delete the
    flag `b` (`pat_nth_union`, the `lty_ind'` patterns `𝔄l UL tyl ub ults IH` → three
    arguments, `lty_rok_union` uses). Real work, two union cases on `union_cnode` (the old proofs
    used `union_lbnode_cases`, deleted):
    1. `ltype_obown_fgw` (pure: constant tree bytes, a value in `pbrel`, empty masks): the tree
       bytes are constant by `union_tpin` (valid field `j`: slice = child's constant bytes, IH;
       `ufree` positions: the stored `fbs`); value `(union_fchunks F, entries y_j)` with
       `pbrel_union` (non-field bytes plain from `union_frest`, `uentries` from the IH and the
       slices); masks by `prfn_bmask_union_none` and the IH. About 0.5 day.
    2. `ltype_own_fg_open` (plain bytes with the cells forgotten, Owned mode at `[]`): the valid
       children are at `γ :: []` (tokens), so the IH (stated at `[]`) does not apply directly,
       and `ltype_obownb_xr` alone gives `gfbytes l fbs` but keeps the cells (`gcells` stay in
       the children, inside the writers). Plan: a cell-carrying valid field is apart from the
       other valid fields (`uapart`), so its range has count 1: exchange its tokens for the
       bytes at `[]` (`bkslots_xexch`, then the child's writer at `[]`), apply the IH there
       (plain bytes, cells forgotten); retire the cell-free children's tokens by their `xr`
       (`uchildren_retire`-style), withdraw the rest of the storage (`bkslots_withdraw`, which
       then needs a form with `None` slots in the exchanged ranges, or re-deposit the plain
       bytes first); assemble `mem_rd` (unions: `pb_reads_ok_union`), alignment
       (`union_cnode`), and the value witness from (1). About 1–1.5 days. Alternative (public
       change, needs a decision): restrict `lty_forget (UnionLty …)` to cell-free valid fields.
  - **place_res_view.v** (fails at :313, 2862 lines): flag removal (`lty_sbl` lemmas :438–470,
    :790–815, :2738–2825), btree removal in the uniq share views (:1949, :2087, :2208, :2331:
    `prfn_bexact`/`prfn_den_b` → `prfn_den`, as place_puniq.v), delete
    `share_view_uniq_upool` (:2005, pool mode); `share_view_union` (:1629) must be restated on
    `union_cnode` per design §6 R2 (lend the node; the view of child `j` from its tokens,
    `guards_weaken_rhs_sep_*`; the union's own guard from `vc_counters_guard`); fallback of R2:
    keep UP-d26's restriction (`ults_nsome … <=? 1` or `OfTy` fields) in `lty_no_opened`.
  Then continue with place_res_rslv, place_forget, … in the dependency order below.
- **Decision 50 taken ((R2a)); decision 51 open** (shared-blocked leaves at `bk ≠ []` in views,
  ltype.v `view_leaf`; recommendation (V2)). After decision 51: with (V2)/(V3), edit ltype.v
  (and, if chosen there, bytes_comb.v for the by-component `mown_and`, decision 51 (2)) first,
  rebuild up to place_res.vo, then the port of place_res_view.v below.
- **C5 closing: statement-level diff of design_docs/interface.md vs memory-model (`f3733d84`)**
  (806 items vs 803; source locations, descriptions and prose ignored; computed item by item
  on the code blocks). Approvals: UP-dN = union-places-handover.md decision N (user/orchestrator
  approved there), N = decision N of this file, D-n = the user decisions above.
  - **Added (11):** `uleaves` (UP-d37/39: the children of (U)), `uapart` (67, 68),
    `type_union_invalidate_vplace_instr` (I) and `type_union_invalidate_leaf_vplace_instr` (IL)
    (UP-d39, `NoCell (𝔄l !!ₗ j)` kept by 6), `type_union_invalidate_node_vplace_instr` (node (I),
    70, 71), `type_write_union_empty_instr` (W0) (UP-d39; `NoCell` deleted and the conditional
    MiniRust-value hypothesis, 2, D10), `tctx_fold_vplace_shr_union`,
    `type_fold_vplace_shr_union_instr` (view folds, UP-d37/39), `PctxMoveNoCell`, `pctx_xseen`
    (45), `PctxMoveOk` (69, 71).
  - **Removed (8):** `type_unfold_vplace_union_moved_instr`, `type_fold_vplace_union_moved_instr`
    (R1/R4, superseded by (U)/(F) with any pattern; UP-d37, UP-d50);
    `type_change_vplace_instr`, `type_change_vplace_gen_instr`, `type_change_vplace_ctx_instr`
    and the decls `vplace_conv`, `vplace_conv_gen`, `vplace_conv_r` (out of the manifest, still
    internal lemmas; 43 (2)).
  - **Changed, constructor shapes (D1; the shape approval "UnionLty loses ushr; PUnionF's
    siblings become hlist (option lty)"):** `lty` (`UnionFieldLty UL tyl i lt` → `UnionLty UL tyl
    lts`), `pctx` (`PUnion UL tyl i w K` → `PUnionF UL tyl os i w K`), `pctx_plug` (plugs
    `hlist_set os i (Some …)`).
  - **Changed, the constructor rename only** (`PUnion` → `PUnionF` in a match arm, same
    meaning; D1): `pctx_stail`, `pctx_get`, `pctx_in_region`, `pctx_hole_offset`, `pctx_bset`,
    `pctx_bget`, `pctx_place`, `pctx_alv`, `pctx_blft`, `pctx_slft`, `pctx_salv`, `pctx_rleaf`,
    `pctx_hnsl`, `pctx_no_sum`, `pctx_no_shr`, `pctx_owned`, `pctx_vsleaf`, `pctx_sleaf`,
    `pctx_no_ptr`, `pctx_hfat`, `pctx_hinv`, `pctx_ltail`, `pctx_gmovable`, `pctx_feq`,
    `pctx_meq`, `lty_mfreeb`, `lty_uknode` (the union case `True` as before).
  - **Changed, the union case over the optional children** (the conjunction/sum/intersection over
    the `Some` children, the old single-field case for one child; D1, UP-d50): `lty_wfg`,
    `lty_uok` (and its `lty_uniq_bor_ok` part), `lty_nouq`, `lty_shr_bor_ok`, `lty_scnt`,
    `lty_blk_plain`, `lty_sbl`, `lty_forget` (no `b = false` conjunct, §7.1), `lty_shrinb` (every
    valid field without zero-sized cells; §7.1), `prfn_sval` (all entries; UP-d50),
    `lty_no_opened` (with UP-d26's restriction `ults_nsome lts <=? 1 || all OfTy`, kept by 50),
    `lty_vin` (a `None` child: any entry; 7, D9).
  - **Changed, rule premises and specs:**
    - (U) `type_unfold_vplace_union_instr`: at a pattern `vm` (result `UnionLty UL tyl (uleaves
      tyl vm)`, spec `upat_p … = vm`, UP-d37/39), premise `uapart UL 𝔄l vm` (67, 68); the
      premise `uothers_nocell` of memory-model's (R2) is gone.
    - (F) `type_fold_vplace_union_instr`: from `UnionLty UL tyl (uofty os)` at any pattern,
      spec `post -[x]` (the value is kept; UP-d37/39).
    - `type_write_union_field_instr` (U-6): `` `{!PctxUExcl K} `` (UP-d39 (1)), `NoCell (𝔄l !!ₗ
      i)` deleted and the hypothesis `syn_nocell (𝔄l !!ₗ i) → is_Some (syn_val …)` (2, D10).
    - `tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr`: at a pattern `vm`
      (UP-d39 (3)), spec precondition the subset form `∀ j, vm !! j = Some true → is_Some …`
      (7, D9; the exact pattern and the wf disjunct of UP-d39 (3) are gone).
    - `pctx_wty` (`pctx_wty_keep` takes `PctxUExcl K`), `pctx_uniq_bor_ok` (`&& pctx_uexcl K`):
      union-places design §6.2 (UP-d50; kept by union-counting.md §7.1); `pctx_shr_bor_ok`
      (inlined without `pctx_uexcl`, UP-d36); `type_write_proj_instr` (`PctxUExcl K`, UP-d41).
    - `fhole_conv`, `tctx_oplace_change_fhole`: `hole_keep` instead of `hole_cond None`
      (UP-d39 (2)); `tctx_oplace_change_fhole` also `pctx_xseen K = false` (61, 64).
    - `type_move_place_instr`: `` `{!PctxMoveOk K} `` (45, 69, 71);
      `type_memcpy_move_place_instr`: `` `{!PctxMoveNoCell Ks} `` (45);
      `type_forget_place_instr`: `` `{!PctxMoveNoCell K} `` (55, 59 (F1)).
    - `unblock_tctx_oplace_drop`: `` `{!PctxUExcl K} `` (44, 45 (a), D1 of decision 44).
    - `tctx_oplace_sum_sumany`, `tctx_oplace_sumany_sum`, `tctx_oplace_sumany_map`,
      `tctx_incl_oplace_sumany_elim`, `unblock_tctx_oplace_sumany`: the `PctxNoExcl` premises
      (57, 59 (S1)); `type_case_oplace_sumany`: `PctxNoExcl K (hcmap … lts)` (63 (1), 64).
    - `type_borrow_droppable_place_instr`, `type_borrow_droppable_box_instr`:
      `` `{!PctxUExcl K} `` (62, 64 (D1′)).
  - No other statement changed; no example statement changed (the examples' `!assumptions`
    theorems are not printed; their specs are as on memory-model, decision 7 for `get_a` and
    `shr_cell`). `make interface-axioms`: the 190 `!assumptions` theorems use only
    `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`.
- **C5 status and next steps (current, after decision 73).** All C5 examples are done; no
  example statement and no rule statement changed. New files (registered in `_CoqProject` and
  the manifest, `!require-only` and `!assumptions` lines):
  - examples/union_counting_nested.v (44 s): `nest` (N9.1 two levels: (U) outer and inner,
    struct unfold, `x0 = &u.a.x.0` at `α`, `y = &u.b` at `β`, `w = &u.a.y` at `δ`, ends of `β`
    and `δ`, node (I) of the outer `b` and of the inner `y`, `z = &mut u.a.x.1` at `γ`, ends of
    `α` and `γ`, folds; creation order `γ, α, δ, β`), `write_inner` (N9.4: (U), leaf (I) of `b`,
    U-6 at `POwn 4 (PUnionF a … PHole)` of the inner union leaf, (F)). The final spec proofs
    need `cbn - [… union_offset struct_offset]`: without them `cbn` computes the layouts of the two
    levels for more than 15 minutes.
  - examples/union_counting_cells.v (20 s): `cell_next` (`UnionL [0; 4] [(0, 8)] 8 4`: (U) at
    both fields, the cell field shared, `u.k` read next to it, (F)), `cell_nested`
    (`UnionL [0; 8] [(0, 12)] 12 4`, `s: S { c: PCell<i32>, k: u32 }`: the ex_xz pattern with
    the cell part shared and the plain part `s.k` borrowed after the node (I) of `b`), and the
    instruction-level lemmas `open_cu`, `unfold_cu`, `move_cu` (`PctxMoveOk` by `PctxUExcl`),
    `reinit_cu`, `fold_cu`, `close_cu` (decision 73: the moved cell is written back, no (I) of
    a `Moved` child).
  **Closing done:** full `make clean && make -j16` at `fc455117`: green, 3168 s, no `Admitted`;
  `make interface` (806 items, no warning) and `make interface-axioms` (190 theorems, accepted
  axioms only). Unused items (`tools/unused_items.py`, roots: the regenerated interface): 76
  items, of which `pctx_wty_moved_strong` (place_write.v) was already unused on memory-model and
  is kept; the other 75 (about 880 lines) are deleted, in one round (a second run finds none):
  bmask_plug.v `chunks_map_inv`, `upin_write`, `upin_keep`, `umark_change`; bown_obs.v
  `bytes_frz_slength`; bytes_backend.v `bkfbytes_bytes`, `bkfbytes_cells`, `bkfbytes_shift`,
  `bkfbytes_slice`, `bytes_frz_b_iff`, `bytes_frz_b_same`, `bytes_frz_b_plain`,
  `bytes_frz_b_sub`, `bkfbytes_x_cells`, `bkfbytes_x_range`, `bkcnts`, `bkfbytes_exchange`,
  `bkfbytes_return`, `bkslots_const`; bytes_layout.v `psum_map_offset`, `popt_map_offset`,
  `pmap_offset`, `psum_map_offset_pinj`, `popt_all_offset_pnone`, `popt_all_offset_ponly`,
  `popt_map_offset_pnone`, `popt_map_offset_ponly`, `psum_zip_offset`, `popt_zip_offset`, `pzip_offset`,
  `list_inserts_slice_id`, `union_merge_fchunks_self`, `bt_slice_norm`, `tslice_norm`,
  `bt_app_assoc`, `union_merge_unfold`; lpath.v `hlist_set_some_is_Some`, `uin_entries_pset`,
  `wp_ptr_cell_load`, `uf_pat_nosibs`; lstate.v `usibs`; ltype.v `ultys_otoks_only`,
  `bkmt_app`, `urest_ok`, `urest_ok_fchunks`, `union_rest`, `ufield_pin`, `umark_ok`,
  `umark_ok_none`, `ofty_rel_b_obs`, `shr_blocked_owned_b_obs`, `sum_bnode_sum`,
  `sum_bnode_inv`, `bleaf_mono`, `ty_fval_union_ponly_eq`, `ofty_rel_b_bytes`,
  `leaf_bown_bytes_unblock`, `uniq_noncpd_inl`, `ponly_plookup`, `popt_fold_merge_fchunks`,
  `popt_fold_inserts_out`, `popt_fold_inserts_in`; pbrel_nodes.v `pbrel_union_fill` (and its
  now empty section header); pctx_acc.v `syn_pmeta_xset`, `pctx_gacc`, `vroot_bacc_olft`;
  pctx_tree.v `wp_ptr_bcell_load`, `wp_ptr_load_bexpr`; pctx_xacc.v `pctx_xgacc`;
  place_pshr.v `bytes_frz_at_thin_ptr_gen`; place_res_ops.v `bytes_xgrd_union_r`;
  place_share_comp.v `ultys_scnt_lookup`; place_shr.v `ofty_owned_share_at`; union.v
  `pmap_ponly`; uniq_util.v `ptr_vcell_valid`. Rebuild of the affected files (`make -j16`,
  215 files): green, 2762 s; `make interface-axioms` rerun (statements unchanged, locations
  updated). The branch is ready for the merge into memory-model (not done: D11, the
  coordinator merges).
- **C5 status and next steps (previous, after decisions 71–72).** Done since the previous
  status: decision 69 (a) (`PctxMoveOk`, decision 71; place_own.v, place_memcpy.v); union_cells.v
  ported (specs unchanged); place_puniq.v (`vplace_ghost_change_pre`'s weakened pattern
  premise); the node (I) in place_union.v (`OfTy` case only, decision 72 open for `Moved`);
  examples/union_counting.v (`ex_xz`, `ex_zx`, registered in `_CoqProject` and the manifest;
  `ex_xz` creates `γ` before `α` because lifetimes end in reverse creation order; `ex_zx` ends `γ`
  by `unblock_tctx_impl` at the trivial relation, since the relation of
  `unblock_tctx_oplace_deep` mentions the sibling lifetime `α`, which the outer spec evar cannot
  contain, and the spec forgets the final value anyway); manifest entries (`PctxMoveOk`, the node
  (I), the union intro text, the two examples); the `prfn_den_bt` comments reworded (union_box.v,
  union_nested.v, union_tail.v; union_nested.v was already ported). Built: everything up to
  place_union.vo, union_cells.vo, union_counting.vo (no full `make clean && make` yet; at `18e1823a` the gate `make -k -j16 vos && make -k -j16 vok` is clean:
  no errors, no `Admitted`). Exact next steps:
  1. New examples, each in examples/union_counting.v (or a new registered file if slow), one at
     a time (check with `coqc` and the `-Q` arguments of `_CoqProject` under `ulimit -v`, then
     `make` the target): the two-level
     N9.1 (`U { a: V, b: u32 }`, `V { x: (u16,u16), y: u32 }`: inner (U) at `POwn 4 (PUnionF a …)`,
     inner (I) of `y` and outer (I) of `b` by the node rule); the cell field next to a valid
     field (`UnionL [0; 4] [(0, 8)] 8 4`); the nested cell (`UnionL [0; 8] [(0, 12)] 12 4`,
     `s: { c: PCell<i32>, k: u32 }`); the write into an inner union (U-6 at `PUnionF a` with `b`
     invalid); the move out below `&mut` per decision 72 (c) (open `*u`, (U) at one field, move
     it out (`PctxMoveOk` by `PctxUExcl`), write it back, (F), close; instruction-level lemmas as
     in examples/opened.v). Pitfalls met: a rule whose spec mentions a sibling lifetime needs
     `typed_instr_tr_impl`/`unblock_tctx_impl` with a sibling-free target; `type_endlft` ends
     only the head lifetime of `L`; the final spec proofs: `repeat (intros ? || case_match);
     apply Hp`.
  2. `!assumptions` lines for each new example; `make interface`, `make interface-axioms`.
  3. Closing: `make clean && make -j16`, unused items, and the statement-level diff of
     design_docs/interface.md vs memory-model f3733d84 recorded here.
- **C5 status (previous).** Done: union.v, union_box.v, union_tail.v (`uapart` by a
  local `solve_uapart` tactic, cell-free fields; view unfolds without the premise; `PUnionF`
  siblings `hlist (option lty)`); compound_box_union.v, opened.v (flag and sibling type only);
  union_pool.v rewritten with the generic rules (`type_share_place_instr`/`type_read_place_instr`
  at `PUnionF` with the shared field as sibling, `unblock_tctx_oplace_shr`; the pool-close step
  deleted from the programs; specs unchanged; manifest descriptions updated). No example
  statement changed. Exact next steps:
  1. Decision 69 (union_cells.v); with (a): `type_move_place_instr` (place_own.v) and its users.
  2. Decision 70: weaken `vplace_ghost_change_pre`'s pattern premise (place_puniq.v), add the
     drafted node (I) to place_union.v, rebuild (`make src/lambda_verus/typing/place_union.vo`),
     then examples/union_counting.v (draft: `ex_xz`, `ex_zx`; add it to `_CoqProject`); then the
     two-level N9.1 example (`U { a: V, b: u32 }`, `V { x: (u16,u16), y: u32 }`: inner (U) at
     `POwn 4 (PUnionF a …)`, inner (I) of `y` and outer (I) of `b` by the node rule), the cell
     field next to a valid field (`UnionL [0; 4] [(0, 8)] 8 4`), the nested cell
     (`UnionL [0; 8] [(0, 12)] 12 4`, `s: { c: PCell<i32>, k: u32 }`), the write into an inner
     union (U-6 at `PUnionF a` with `b` invalid), the move out below `&mut` (open `*u`, (U), move,
     (I) at the `Moved` child — the node rule needs a `Moved` case — (F) with no valid field,
     close).
  3. Manifest `!assumptions` for the new examples; `prfn_den_bt` comments in union_box.v,
     union_nested.v, union_tail.v; `make clean && make -j16`, `make interface`,
     `make interface-axioms`, unused items; interface.md diff vs memory-model in this file.
- **C4 done; C5 plan.** C4 is complete (decisions 66, 67; 67 needs approval). Gate: `make -k -j16 vos && make -k -j16 vok` clean except the examples compound_box_union.v (:142), opened.v (:247), union_pool.v (imports the deleted place_union_pool), union_tail.v (:53) (vos and vok), union.v (:145), union_box.v (:98), union_cells.v (:104) (vok: the old (U) premise); all C5. **C5, in this order** (one example file at a time, `make` one target
  each; `make interface` after the manifest changes; `make interface-axioms` at the end; full
  `make clean && make -j16` before the merge):
  1. Port the union examples to the new statements: union.v, union_cells.v, union_box.v,
     union_tail.v, union_nested.v (if present), compound_box_union.v (:142, old `UnionLty`
     shapes), opened.v (:247): `UnionLty UL tyl lts` without the flag; (U) gets `uapart UL 𝔄l vm`
     (prove by `intros i j ? Hi Hj ?; inv_fin i; inv_fin j; …` or `uapart_one` for one valid
     field, `uapart_mono`); the view unfolds lost the disjunct premise; `get_a`/`shr_cell` specs
     as in P3.
  2. union_pool.v rewritten with the generic rules (no pool rules, no `place_union_pool`
     import): `share_xy`, `share_yx` (`&u.x`, `&u.y` overlapping, independent lifetimes, any end
     order; the union folded after both end), `read_y_shared_x`, `reset_x` ((IL) twice, (U) with
     no valid field, (W0), (F)), `share_whole_xy`; manifest `!assumptions` lines and
     descriptions (drop "pool mode").
  3. New examples (design §5.1, §5.3, §5.8, §5.9, R9): (a) the user's nested pattern
     `x = &u.a.0; y = &u.b; expire y; z = &mut u.a.1; expire x; expire z` one level and two levels
     deep (a union inside a union field), in all expiry orders that type; (b) a cell field shared
     next to a valid cell-free field (§5.3); (c) nested cells (§5.8); (d) a write into an inner
     union (N9.4, `PctxUExcl` through the outer field); (e) a move out below `&mut` (R9).
  4. Manifest: the union section (C4 descriptions are in place; add the new examples'
     `!assumptions` lines; `uapart` is printed); reword the `prfn_den_bt` comments (C3 note) where
     they still mention the btree; `make interface`, `make interface-axioms`; mark UP §2.6 and
     UP-d42–d51 superseded in union-places-handover.md.
  5. Full `make clean && make -j16`, then the merge into memory-model (decision D11).
- **C3 done; C4 plan (done, decision 66).** C3 is complete (decision 65). Gate `make -k -j16 vos && make -k
  -j16 vok` at `d2a97b84`: fails only at place_union.v (`UnionLty` with the old flag argument, :90;
  C4) and at examples/compound_box_union.v (:142) and examples/opened.v (:247), both on the old
  `UnionLty` shapes (C5); the examples importing place_union.v (union.v, union_cells.v, union_box.v,
  union_pool.v, union_tail.v, union_nested.v) are not checked. No `Admitted`. **C4, in this order:**
  1. place_union.v on `union_cnode` (design §8.3 C4): delete the flag (`UnionLty UL tyl lts`,
     `uofty`/`uleaves` without `b`), btree removal (`prfn_bexact_uin`, `prfn_bpins_t_uin` → the
     `prfn_den` forms, as place_resolve.v); the unfold (U)/fold (F) between the leaf
     `OfTy (union_ty …)` and the node: the node's storage allocated with an empty counter per byte
     (`bk_alloc`), the valid fields' tokens issued (`bkslots_issue`), the frozen bytes split by the
     multi-entry fold family (already in bytes_exact.v: `bytes_frz_g_union_fold_all`,
     `union_frepr_fold`, `gcont_g_merge`); the fold back by `ltype_owned_bytes_unblock_gen`'s union
     case (`union_owned_bytes_unblock`) or a direct retire/withdraw; (I)/(IL) invalidation
     (retire the field's tokens, `bkslots_issue` backwards, `NoCell (𝔄l !!ₗ j)` kept, decision 6);
     (W0)/U-6 writes over the exclusive access (`vroot_xbacc`, `PctxUExcl K`, P1's split lemmas
     `bytes_frz_union_forget_split`/`_nocell_split`); the shared-view rules (P3's form, decision 7)
     over `lty_vin`; `vplace_conv_union_*` with the V1 conversion (`hole_xok` first, then at `bkh`,
     as place_slice_uniq.v); downstream `vplace_conv_gen` instance at :582. Keep the statements
     (premise weakening only); record anything else as a decision.
  2. Evaluate lifting the `ults_jok` restriction below `&mut` (decision 19): with `uapart` recorded
     in the node, a byte covered by several valid fields is covered only by cell-free fields, so
     `ubyte_fold`'s side condition `length cov ≤ 1 ∨ Forall is_plain cov` follows from `uapart`
     instead of `ults_jok`, and the folded frozen bytes come from `bytes_frz_g_union_fold_all`
     (several entries, one of them with cells); then `lty_uok`'s union case and the `lty_wfg`
     conjunct could drop `ults_jok` (a weakening of the wf restriction; check `uapart` is available
     at every lender fold: `union_owned_bytes_unblock`).
  3. Optional: (V) validate by transmute (D12), `PctxUExclB` (D15).
  Then C5 (examples, manifest, `make interface(-axioms)`, full `make clean && make -j16`, the merge).
- **C3 after decision 63.** Built: everything in C3 except uniq_drop.v, drop_box.v,
  elaborated_drop.v, place_sum_any.v (place_union.v and the examples are C4/C5). **Exact next
  steps:** (1) decisions 61 (confirm the `tctx_oplace_change_fhole` premise), 62 (D1'/D2'), 63
  (1) and (2). (2) With D1': uniq_drop.v, `type_borrow_droppable_place_instr` and
  `type_borrow_droppable_box_instr` over the exclusive accessor at `POwn n K` (`vroot_xbacc`, as
  `unblock_tctx_oplace` in place_own.v and the owned two-phase borrow in place_two_phase.v; the
  new hole `DropBlocked` is an exclusive leaf, `hole_xcond` by `lty_xleaf`); then drop_box.v,
  elaborated_drop.v (`make` one target each). (3) place_sum_any.v from `Section peek`: the peek
  at any backend per decision 63 (2), `wp_get_discr_oplace_sum` at `bkh` (`vroot_bown_gplug_open_rfn`
  gives `(tπh bkh)`; `vroot_bframe_change` has two more arguments, `Xh bkh`;
  `wp_vroot_bframe_expr` takes `↑naN ⊆ E`), `type_case_oplace_sumany` with the premise of 63 (1);
  update the manifest descriptions of the seven rules. (4) The gate `make -j16 vos && make -j16
  vok` (record what fails: place_union.v and the examples are C4/C5), then mark C3 done here with
  the C4 plan.
- **C3 after decision 60.** place_share_comp.vo built (decision 60; the chain from
  bytes_exact.v rebuilt by `make src/lambda_verus/typing/place_share_comp.vo`; files outside that
  chain are not rebuilt yet, none uses the moved or renamed lemmas). **Exact next steps:**
  (1) place_fat.v: `vroot_bacc(_gen)`/`vroot_bacc_cpd(_fat)` destructs get `bkh` and `hole_bk`
  (`(%Hvf & _ & #Wf)`); closers: `hole_ok_same` instead of `split; [hole_cond_same|hole_ucond_same]`
  and one more pure premise (`hole_xcond`/`hole_xok`, `by intros _` or `[//]`);
  `wp_pctx_vbb`/`wp_pctx_vbptrs` take `↑naN ⊆ E` (`solve_ndisj`); btree removal
  (`tstruct_fplace_bexact`/`prfn_bexact` at :1234, `ltype_obown_split` at :1924); `pctx_own_hfat_pm`
  over `pctx_obgownb` (decision 21 follow-up). (2) place_proj.v, place_proj_rules.v (the `↑naN ⊆ E`
  callers of `pctx_beval`/`wp_pctx_bptrs`/`wp_pctx_vlfbptrs`). (3) Then place_forget.v, place_forget_gen.v,
  uniq_drop.v, drop_box.v, elaborated_drop.v and place_sum_any.v, with (F1)/(S1) as approved in
  decision 59 (User decisions).
- **C3 after decision 58.** Built: everything in C3 except the files below (decision
  58). **Exact next steps:**
  1. place_share_comp.v (no decision needed; large, about 1.5–2 days, as place_res_view.v in
     decision 53): `shrin_share_stmt` quantifies over the backend `bk` (first) with `bk_wf bk` (the
     hole of `vroot_bacc_cpd(_fat)` is at `bkh`; the fields of `union_cnode` are at `γ :: bk`).
     Leaves at `bk`: lend `bkfrz bk` to `α`, the guard of `bytes_frz` by `guards_bytes_frz_b`
     (`↑bkN ⊆ ↑NllftG`), the inheritance gives `bkfrz bk` back; box cells `ptr_vcell_atb bk`
     (`ptr_vcell_atb_grd`), struct padding (`struct_vpad_atb_grd`), enum rests
     (`enum_rest_atb_grd`) as in place_res_view.v. The union case (:1439–1610) is written for the
     deleted `union_lbnode` (`lty_pgho`, byte owner, passive siblings) and must be rewritten on
     `union_cnode`: `lty_ushrin` allows several non-`OfTy` valid fields, so share every valid field
     by the IH at `γ :: bk` in parallel (`shr_proc_sep`), lend the storage/slot resources of the node
     to `α` (back by the inheritance at the same tree), guard the rest of the bytes from the slots
     (`bkslots_grd_gfbytes`), and fold the guard of the union's frozen bytes at the shared value
     `(rc, entries y'_j)` from the fields' `node_xgrd` by component (`guards_mfpk_sep`) and the
     multi-entry fold `bytes_frz_g_union_fold_all` (place_res_view.v, before `lty_share_view2`; move
     it up). The rules (`type_share_vplace_noshr_ucomp` & co.): destruct the new `bkh`/`hole_bk` of
     `vroot_bacc_cpd(_fat)`, closers get `hole_xok` (`[//]` when the exclusive bytes are kept).
  2. Then place_fat.v, place_proj.v, place_proj_rules.v (the `↑naN ⊆ E` callers of `pctx_beval`,
     `wp_pctx_bptrs`, `wp_pctx_vlfbptrs` are there).
  3. place_sum_any.v after decision 57; place_forget.v, place_forget_gen.v, uniq_drop.v,
     drop_box.v, elaborated_drop.v after decision 55; place_union.v in C4.
- **C3 after decision 56.** Done: place_res_rslv.v (decision 54, `lty_res` at any
  backend needs confirmation), place_res_ops.v, place_slice.v, place_read.v, place_write.v,
  drop_flag.v, maybe_moved.v, place_share.v (decision 56). Open: place_forget.v
  (`type_forget_place_instr`, decision 55: F1/F2/F3), and so place_forget_gen.v, uniq_drop.v,
  drop_box.v, elaborated_drop.v wait. **Exact next steps:**
  1. place_slice_uniq.v (WIP, committed, does not build): `vplace_conv_gen` is restated as V1
     (`hole_xok K lt lt' ∧ (lty_hok K lt' → ∀ … bkh …, (pctx_vfat K → bkh = []) → … bk_wf bkh -∗
     … hole_bown bkh …)`, as `vplace_conv_pre`) and `vplace_ghost_change_gen` is ported (builds
     up to :210). Next, `vplace_conv_asslice_unfold`/`_fold` (:209–:268): (a) the uniq branch:
     `cpd_unfold_uniq` lost the `prfn_bexact` premise (bullets: rsv, bpins, den, conv, mask,
     guard; pattern `[done|done|done|by eexists| | | |done|done| | |]`); (b) the owned branch:
     `vplace_conv_sized` takes `hole_xok` first (`by intros _`), `vplace_sconv` has `bkh` and
     `bk_wf bkh` (intro pattern `(x ζm dh gh D tid lh tπh bkh G E …) "_ _ _ _ #Wf _ G _ _ _ H"`),
     and the array ↔ slice-place conversion is needed at a backend: `ofty_array_frz_bown` and
     `asslice_bown_ofty_array_frz` at `bkfrz bk` (as `bkfrz_struct` in place_own.v: `bkfrz_g`,
     a `bytes_frz_g` split of the array into its elements, `bkfbytes_app`). Then the rest of the
     file (other users of `vplace_conv_gen`, if any) and its downstream instances:
     `vplace_conv_gen_hole`/`vplace_conv_gen_shr_ctx` (place_proj_cases.v),
     `vplace_conv_gen_uniq_hole`/`vplace_conv_gen_shr` (slice_uniq_place.v), place_union.v:582
     (the first conjunct `hole_xok`, the second at `bkh`).
  2. Then, in order: place_share_comp.v (uses `vroot_bacc_cpd(_fat)`: destruct the new `bkh`
     and `hole_bk`, closers get `hole_xok`; `crleaf`-like share lemmas at `bkh` as in place_read.v),
     slice_own_place, place_root, slice_uniq_place, tstruct_place, place_fat, place_proj_cases,
     place_proj, place_sum_any, pcell_slice, place_memcpy (approved `PctxMoveNoCell` on
     `type_memcpy_move_place_instr`), place_opened, place_proj_rules, place_shrblk_conv,
     place_two_phase, place_union, slice_subtype, slice_uniq, tstruct, unsize, unsize_uniq;
     gmb_uniq.v/gsp_uniq.v (`prfn_den_ok` with two arguments); the `↑naN ⊆ E` callers of
     `pctx_beval`/`wp_pctx_bptrs`/`wp_pctx_vlfbptrs` in place_proj_rules.v and place_two_phase.v.
     Recurring patterns: `vroot_bacc*`/`vroot_bown_gplug_open` give `bkh` (and `hole_bk`);
     shared closers take one more pure premise `hole_xok` (`[//]` when the hole keeps its
     exclusive bytes); `wp_pctx_vbptrs`/`wp_pctx_vbb`/`wp_vroot_bframe_expr` take `↑naN ⊆ E`
     (`solve_ndisj` from `lazyE ⊆ E` needs `etrans; [|exact HE]; apply lazyE_NllftG`);
     `ptr_bcell l l' pm tπ (kid)` → `ptr_bcellb bkh l l' pm tπ` with a guarded load; leaves at
     `bkh` are read through `guards_bytes_frz_b`.
  3. After decision 55: place_forget.v, place_forget_gen.v, uniq_drop.v, drop_box.v,
     elaborated_drop.v.
- **C3 after decision 53 (place_res_view.v done, `place_res_view.vo` built).** Exact next steps,
  in this order: (a) place_res_rslv.v: btree removal as in place_resolve.v/place_res_view.v
  (`prfn_bexact`/`prfn_den_b`/`prfn_den_bt_val`/`prfn_den_bt_exact` at :412–594 → `prfn_den r`,
  `cpd_state` without `prfn_bexact`, `bt_agree tπ tπ'`, `ltype_bown_obs_keep` with its new
  premises `[done|by apply lty_uok_bok|apply lty_rok_rfn|]`), the call of `lty_share_view`
  (:570, unchanged statement), the flag `?b` in the `UnionLty` match at :967; (b) place_forget.v
  (`ltype_obown_fgw` gets `[]` first, :97); (c) place_forget_gen, uniq_drop, drop_box,
  place_res_ops (`leaf_share_vview_at` is unchanged), place_slice, place_read, place_write,
  drop_flag, maybe_moved (build), place_share (`view_leaf`'s shared-blocked case has no
  inheritance now: drop "Inh" at :1096–1110), place_share_comp (uses only `share_view_leaf_sized`, kept
  at `[]`),
  slice_own_place, …, place_memcpy (approved `PctxMoveNoCell`), …, place_shrblk_conv;
  gmb_uniq.v/gsp_uniq.v; the `↑naN ⊆ E` callers in place_proj_rules.v and place_two_phase.v.
  Keep checking the mask-only `hole_ucond` question.
- **Exact next steps (C3, after decision 49):** (a) decide decision 49 (R2a/R2b) (done: decision 50); (b) port
  place_res_view.v: flag removal (`lty_sbl`/`lty_lft_union` lemmas with `b`), btree removal
  in the uniq share views (as place_puniq.v), delete `share_view_uniq_upool`, the share views
  at any backend, `share_view_union` on `union_cnode`; (c) then place_res_rslv, place_forget
  (`ltype_obown_fgw` gets `[]` first, :97), place_forget_gen, uniq_drop, drop_box,
  place_res_ops, place_slice, place_read, place_write, drop_flag, maybe_moved (build),
  place_share, slice_own_place, …, place_memcpy (`PctxMoveNoCell` on
  `type_memcpy_move_place_instr`, approved), …, place_shrblk_conv; gmb_uniq.v/gsp_uniq.v
  (`prfn_den_ok` with two arguments); callers of `↑naN ⊆ E` (place_proj_rules.v,
  place_two_phase.v).
- **Exact next steps (C3, in this order; older list):**
  0. ~~place_own.v~~ (done, decision 45; place_own.vo built). Downstream of the new `hole_bconv`: maybe_moved.v
     (`hole_bconv_maybe_moved_intro/_elim` at any `bk`), slice_own_place.v (the box/slice
     `hole_bconv` instances), place_res.v, place_sum.v, slice_own_place.v (`tctx_oplace_change_bhole`
     gets the `lty_excl` premise), place_puniq.v, place_shrblk_conv.v (struct conversions at `bk`).
  1. Decision 42 (done, decision 43), then the place files.
  2. `hole_ucond` mask-only form check (decision 30 (1)) while porting the place files.
  3. The place files at the new accessor, starting with place_own.v: `bt_ptr` (deleted in
     decision 28) → the pointer cells are `ptr_bcellb`; the destructs of `hole_bk` (`(%Hvf & %Hxb &
     #Wf)`), `bkh`, `hole_xok`/`hole_xcond`; writes/borrows via `pctx_xgacc`/`vroot_xbacc(_gen)`
     (new hole `lty_forget` + `pat_tok` or `lty_xleaf`; unblocks of exclusive leaves below unions
     through the same accessors, decision 39); `hole_bconv`/`hole_bconv_res` at any backend and the frame-level exclusive exchange
     for `unblock_tctx_oplace(_drop)` (decision 42); the accessor's downstream changes of decision
     41; callers of `wp_vroot_bframe_expr` get the premise
     `↑naN ⊆ E` (from `lazyE ⊆ E`: `lazyE_NllftG`, `naN = NllftG`) instead of `pctx_uptrfree`
     (place_read.v, place_res.v, place_share.v, place_sum.v, place_sum_any.v, place_write.v,
     uniq_drop.v); callers of `vroot_bown_gplug_pmeta/_open_rfn` drop the `pctx_nounion` argument.
  4. gmb_uniq.v, gsp_uniq.v (`prfn_den_ok` with two arguments, decision 28).
  5. The rest of the C3 list below, file by file.
- **C3 list (must be done before the merge):** decision 42; `hole_ucond` mask-only form check (decision 30
  (1)); the C3 follow-ups of decision 21 (place_forget_gen.v `pctx_own_hfat_okm`, place_fat.v
  `pctx_own_hfat_pm`: inductions over `pctx_obgownb`); the place files at the new accessor
  (`bkh`, `hole_bk`, `hole_xok`); writes/borrows via `pctx_xacc` (`pctx_wty`'s accessor,
  `borrow_wp_owned/_fat`, memcpy, two-phase and droppable borrows: the new hole is `lty_forget` +
  `pat_tok` or `lty_xleaf`); gmb_uniq.v, gsp_uniq.v (`prfn_den_ok` with two arguments, decision
  28); lty_forget.v's remaining lemmas at the new `UnionLty` (`pat_nth_union` etc.; the moved
  definitions are in pctx_acc.v). slice_own_place.v:155 (`prfn_bmask_plug` needs `pctx_umsep`,
  from `pctx_obgownb_umsep`).

- (Older notes of the C2 plan.)
  1. `pctx_xacc` (exclusive accessor, design §3.4) with `lty_tokconv := lty_forget` and the
     conversion lemma (by induction on `lt`, at an unfolded inner union: retire its tokens,
     withdraw, convert, re-allocate, D16): `bk_wf (γ :: bk) ⊢ ltype_obownb (γ :: bk) lt … ∗
     (counters at 1 for the range of lt) ={{[γ]}}=∗ ltype_obownb bk lt …` and back; the accessor
     takes `PctxUExcl K`, exchanges the counters level by level up to the first pointer step and
     gives the hole at `[]`; its closer converts back (return law). Plus the "already exclusive"
     variant for unblocking exclusive leaves. Probably a new file `pctx_xacc.v` after
     pctx_acc.v (it needs `bkslots_exchange/_return`, bytes_backend.v).
     **Blocked on decision 33** (labels; with (A) do the bytes_backend.v/type.v change and a
     full `vos`/`vok` rebuild first). Notes for the implementation, from the analysis of
     decision 33:
     - `lty_forget` is defined in lty_forget.v, which is downstream of the place files (C3) and
       still has the old `UnionLty` flag; pctx_xacc.v needs the fixpoint upstream (move
       `lty_forget`, `ltys_forget`, `lty_forget_struct/_union` into pctx_xacc.v, or a small file
       before it, and let lty_forget.v import it). For `lty_forget lt`, `lty_excl lt = []`.
     - The exclusive frame is the existing frame at another `Xh`: `pctx_obgownb … Xh bkh` with
       `Xh` the whole range of the hole (`seq 0 (lty_size lt)`) has the slots of the hole's range
       `None` at every `PUnionF` step in the region (`pctx_excl`), while the hole is held at `[]`
       instead of `bkh`. Under `PctxUExcl` the hole's field is the only valid one at each such
       step, so `ucover = 1` on its range. The exchange per step is `bkslots_exchange`
       (generalized to allow `None` slots in the range, excluded by `vc_empty_ref` once labels
       have tokens); the closer re-forms the frame at `Xh := lty_excl lt'` with
       `bkslots_return` (positions of `lty_excl lt'` stay `None`).
  2. Then C2 is complete; C3 starts with the place files. slice_own_place.v:155
     (`prfn_bmask_plug` needs `pctx_umsep`, from `pctx_obgownb_umsep`) imports place_own.v, so it
     is a C3 file.
