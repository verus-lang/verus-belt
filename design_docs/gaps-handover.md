# Open gaps: implementation handover

Branch `gaps` (from `memory-model` at 4bd035e5). Source of the items: `gaps-evaluation.md` on
branch `share/gaps-evaluation` (written against a94588cd, before the union counting redesign,
D17, `SumAnyLty` below `&mut`, the case rules and the side-condition work). The user approved
(2026-12-04), in this order:

1. G1 clean-ups: E7 (delete `pctx_wty_moved_strong`), a `PCell` drop example (D-b), the
   Skip-receipt join of `SumAnyLty` (M-b), optionally `tctx_maybe_moved_forget` (D-c);
2. G4: subslice stage C with D4 (b) (E2);
3. G2: `res_upers` option (a) (U-c), `lty_vcl` widened (U-b), slice pointees in views (S-h),
   union cases (E5; on the counting design);
4. G7: union reinterpret reads (E8; on the counting design);
5. redundancy B7 and B2 only (E10).

Not to be done: E1 (folds under `ShrBlocked`), E3 (`&mut` slice patterns), E9 (W6), E11
(unsized drops), the adequacy fork, ADTs with `Drop` impls, vtables, function pointers.

Allowed changes: new rules and definitions, pure weakenings of premises, merges or deletions of
rules derivable from a kept one (examples then switch). Anything else is recorded under
"Decisions" and the item is skipped. Each item is checked with `make -j16 vos && make -j16 vok`.

## Status at a glance

| item | status |
|---|---|
| E7 `pctx_wty_moved_strong` | done (cd5e0620; vos+vok clean) |
| D-b `PCell` drop example | done (cd5e0620; vos+vok clean) |
| M-b Skip-receipt join (owned) | done (cd5e0620; vos+vok clean) |
| M-b' Skip-receipt join (deep) | done (vos+vok clean) |
| D-c `tctx_maybe_moved_forget` | skipped (optional; see §G1) |
| G4 | done: steps (1)–(5) and closing (§G4 steps (4), (5): tenth run; §G4 closing) |
| G2 U-c `res_upers` without premise | done (vos+vok clean) |
| G2 U-b (boxes, enums) | done (vos+vok clean) |
| G2 S-h | done (part 1: `view_own` at `prfn_pmeta r'`; part 2: `vcleaf_sbox`) |
| G2 union cases | done (`lty_vcl` union case) |
| G7 | done: (V) `type_union_validate_leaf_vplace_instr` (a transmute; reads by (U) + the generic read) |
| B7 | done (vos+vok clean) |
| B2 | done (six rules merged into three; internal) |

## G1

### E7: delete `pctx_wty_moved_strong`

**Still applicable.** `pctx_wty_moved_strong` (place_write.v) had no use and was not in the
manifest. Deleted; the header comment of place_write.v no longer lists it. No public change.

### D-b: an elaborated drop with a cell

**Changed.** `type_udrop_move_instr` is no longer unused (the drop functions of drop_box.v use
it), so the example is coverage of the drop of a cell through `DropBlocked` (the stored credit,
D10 (a) of elaborated-drop.md), not of the move. New file `examples/elaborated_drop_cell.v`:
- `drop_cell_fn`, the drop glue of `PCell<i32>`, does nothing: the droppable borrow is given
  up (`tctx_incl_resolve_head`); `drop_cell_fn_type : typed_val drop_cell_fn (drop_fn_ty cellt) _`;
- `drop_C_type`: the elaborated drop of a local `struct C { c: PCell<i32>, b: Box<i32> }` along
  `EOpenStruct +[EStatic true drop_cell_fn; EOpenBox (drop_box_fn _) EDead]` (elaborated-drop.md
  §5.2). Manifest: `!assumptions` line, `!require-only` entry.

### M-b: the join with receipts paid by steps

**Still applicable, extended.** The owned join `tctx_oplace_sum_sumany` needs
`∀ j e mm, lty_num_receipts (lts +!! j) e mm ≤ lty_num_receipts (lts +!! i) e mm`, and the deep
join `type_sum_sumany_vplace_instr` (added later) needs equal receipts and
`pat_blk_lfts`/`pat_okeys` of the joined place within those of the payload. So a join of a path
that borrowed a part of the enum with a path that did not fails on the second path.

New rule (place_sum_any.v), the owned join with `k` steps that pay the missing receipts:

```coq
Lemma type_sum_sumany_oplace_instr {EL 𝔄l 𝔄} E L I p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxOwnedPath K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) k
    `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! i)])} :
  sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
  lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  lty_num_receipts (pctx_plug K (SumAnyLty EL lts)) 0 0 ≤
    lty_num_receipts (pctx_plug K (SumLty EL tyl i (lts +!! i))) 0 0 + k →
  typed_instr E L I +[p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))] (skips k Skip)
    (const +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]) (λ post '-[x], post -[x]).
```

The receipt premise is at the place's own counts (`0 0` at the root, as in the owned place
element), not `∀ e mm`: the receipt of a `UniqBlocked` leaf grows with the number of levels
`e`, so no constant `k` would satisfy a `∀ e mm` premise. Example `borrow_skip_join_type`
(examples/sum_any.v): `match e { Left((ref mut x, _)) => …, Right(_) => {} }`, the `Right` path
joins with one step (`k = 1`), then `κ` ends, the field is unblocked
(`unblock_tctx_oplace_sumany`, `unblock_tctx_just` at the variant with nothing blocked) and the
enum folded back. Manifest: `check` line after `tctx_oplace_sum_sumany`, `!assumptions` line.

**M-b' (deep variant): done.** New rule (place_sum_any_deep.v):

```coq
Lemma type_sum_sumany_vplace_skips_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) k
    `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! i)])} :
  lctx_lft_alive E L (pctx_alft K) →
  sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
  lty_wf_to (pctx_pos K) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  lty_vnrc (pctx_plug K (SumAnyLty EL lts)) ≤ lty_vnrc (pctx_plug K (SumLty EL tyl i (lts +!! i))) + k →
  lty_blk_ok E L K (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  typed_instr E L I +[p ◁ₗ pctx_plug K (SumLty EL tyl i (lts +!! i))] (skips k (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SumAnyLty EL lts)]) (λ post '-[x], post -[x]).
```

`type_sum_sumany_vplace_instr` (statement unchanged) is now its instance at `k = 0`
(`lty_vnrc_plug_eq`, `lty_blk_ok_same`); its conversion `vplace_conv_sum_sumany` lost the
inclusion of the blocked lifetimes. Internals:
- `pat_bmix κs p p'` (lpath.v): the blocked-lifetime half of `pat_mix`; `pat_bmix_of_mix`,
  `pat_bmix_of_sub`, `pat_ok_bmix` (a new pattern is ok at `κp` from the old one, `κ ⊑ κp` and
  `κ ∈ κs`).
- `vplace_conv_bmix` (place_puniq.v): `vplace_conv_pre` given `pat_bmix (pctx_ulfts K) …`;
  `vplace_conv_bmix_of_pre`, `vplace_conv_pre_of_bmix` (under the inclusion of the blocked
  lifetimes).
- `vplace_ghost_change_bmix_gen` (place_puniq.v): the old `vplace_ghost_change_pre_gen` with a
  `vplace_conv_bmix` conversion and `k` more packages (`k + 2`), paying
  `lty_vnrc (pctx_plug K lt') ≤ lty_vnrc (pctx_plug K lt) + k`; `vplace_ghost_change_pre_gen`
  is its instance at `k = 0`.
- `typed_instr_of_ghost_skips` (place_ghost.v): a ghost change of `k + 2` packages as
  `skips k (Seq Skip Skip)`.
- `vplace_conv_uniq_fhole_bmix` (place_fat.v): the body of `vplace_conv_uniq_fhole_pre`
  without the inclusion of the blocked lifetimes; the new pattern is ok at the prophecy
  lifetime of the borrow by `pat_ok_bmix` at the innermost borrow (`pctx_uend_ulfts`). So at
  the whole referent (`Uniq` mode) a new blocked lifetime included in `pctx_blft K` is
  admitted. `vplace_conv_uniq_fhole_pre` is its corollary; likewise
  `vplace_conv_node_same_bmix` / `vplace_conv_node_same` (place_sum_any_deep.v).

Example `join_skip_uniq_type` (examples/sum_any_uniq.v): `b: &mut Either<(i32, i32), (i32,
i32)>`, `match *b { Left((ref mut x, _)) => …, Right(_) => {} }`: the `Left` path joins with
`type_sum_sumany_vplace_instr`; the `Right` path with the new rule at `k = 2` (the
`UniqBlocked` leaf one level below the borrow has two receipts) and `lty_blk_ok_incl`
(`κ ⊑ α ⊓ static`); after the join a case on the discriminant ends `κ` in each variant,
unblocks `Left.0`, folds `*b` and returns `b`. Manifest: `check` and `print lty_vnrc` lines,
`!assumptions` line.

### D-c: `tctx_maybe_moved_forget` (optional)

Skipped (optional; the queue's larger items first). Note: `lty_forget` already admits
`MaybeMoved` (pctx_acc.v), so `type_forget_place_instr` forgets a maybe-moved leaf into
`Moved ty`; only the unlinking of the flag is missing (the half token stays in the forgotten
leaf). Plan: `f ◁ᵇ{φ, true} o` and `p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)` give
`f ◁ᵇ{φ, false} o` and `Moved ty`, by `oplace_change_bhole_res` with the leaf's half token,
at the value `b` of the flag (the two halves agree), then the forget of `OfTy ty` (b = true) as
a hole change. Needs the owned forget of a leaf as an element-level hole change (there is only
the instruction `type_forget_place_instr`).

## G4: subslice stage C with D4 (b)

**Still applicable** (`to = 0` only: `pj_subslice_slice`, place_proj_base.v). Plan (subslice.md
§3.3 C, D4 (b)): the elaborator passes a `usize` path `q` whose value is `len − from − to`
(MIR's `Len(*s)` local); the projection elaborates as the middle part: the right part of the
split at `ConstLength from` (as `pj_subslice_slice`), split again at `VariableLength q`, its
left part (the `q` elements after the first `from`), with a new `proj_ctx` case
(value `take q (drop from xs)`, bound `from + q ≤ length xs`, `q` in `proj_paths`) and its
cases in the `proj_ctx` lemmas and in `solve_proj_ctx`.

Two findings change the estimate and need decisions (G4-1, G4-2 below), so G4 is skipped:
- `PjSubslice from to fe` has constant bounds only; D4 (b) needs the path `q` in the projection,
  i.e. a new constructor of the printed inductive `proj` (e.g. `PjSubsliceLen (from: nat)
  (q: path)`), which changes the printed statement of `proj` (G4-1).
- The middle part is a **left** part of a split (`PConcatL`) below the right part. The only
  part holes that the share and read rules support below a shared reference are chains of
  right parts (`pctx_rtail`, place_fat.v, the view split `vbytes_frz_slice_drop` /
  `shr_view_slice_drop`); holes at parts outside views are the deferred rest of B2
  (subslice.md §7.5). So G4 needs a left-part analogue (`pctx_rtail` with `PConcatL` steps
  whose length is a path, `vbytes_frz_slice_take`, the pointer `(l + from·sz, q)` from `q`'s
  value in `pe_wp`), not only a reuse of the split rules: more than the 200–400 lines of the
  evaluation (G4-2).

### G4 implementation analysis (user decisions: `proj` unchanged, `plen` gains `EndLength`, D4 (a))

Not started in code; this run did B2 and the analysis below (against 6a29ca60 + B2). The
evaluation's 4–6 days for D4 (a) stand; the survey finds three internal pieces beyond the
mechanical `px_len` change, and one point that needs a user decision (G4-3).

**Planned shape.**
- `plen := ConstLength n | VariableLength p | EndLength (k: nat)` (ltype.v, printed);
  `px_len (px: plen) (n: nat) : nat` with `px_len (EndLength k) n = n - k` (the other kinds
  ignore `n`); `px_ok (EndLength _) = True`. `n` is the length of the split list: every use has
  the list at hand (`take (px_len px (length xs)) xs`). 390 uses outside the examples:
  lpath.v 52, bmask_plug.v 42, pctx_acc.v 36, place_expr.v 32, place_proj.v 31,
  pctx_tree.v 26, place_res_ops.v 26, bown_obs.v 22, place_slice.v 21, place_resolve.v 19,
  place_res_view.v 17, ltype.v 16, place_proj_cases.v 16, place_pshr.v 12, the rest ≤ 6; and
  about 120 in the examples. Mostly mechanical; the lemmas that rewrite with
  `length (take (px_len px) xs) = px_len px` need `px_len px (length xs) ≤ length xs`, which
  holds for `EndLength` always (`n - k ≤ n`) and for the others from `px_ok`/the interpretation
  (`concat_node`) as today.
- Programs (place_expr.v, lpath.v): `px_cnt`/`px_expr` of `EndLength k` read the parent's
  metadata. `pe_addr (PESubR (EndLength k) sz q) = Proj 0 (pe_ptr q) +ₗ (Proj 1 (pe_ptr q) - #k) * #sz`
  (via a `Let`), `pe_ptr (PESubL (EndLength k) q) = (Proj 0 f, Proj 1 f - #k)` of `f := pe_ptr q`;
  `pe_wp` evaluates `q` with `m = true` at an `EndLength` step and gets the length from
  `pm = PMLen n`. `pctx_actx`/`pctx_pctx` (the evaluation contexts of the root) and
  `pctx_mflag` get the `EndLength` cases (the parent's pointer is evaluated, not its address);
  `pctx_actx_eq`, `pctx_pctx_eq`, `pe_wp_rtail` and the address lemmas of the split rules get
  the case. The pointer metadata is `n - from - to` (`[a, rest @ .., b]`: `PConcatR … (PConcatL
  K _ (EndLength to)) (ConstLength from)`, inner length `(n - from) - to`), rustc's
  `len - (from + to)`.
- **G4-3 (decision needed): static byte offsets.** `lty_excl` (ltype.v, used by the frames
  `vroot_bframe`, `pctx_obgown`, the union masks) and `pctx_excl` give the exclusive bytes of a
  place as a list of constant offsets; at `ConcatLty l r px` the offsets of `r` are shifted by
  `px_len px * sz`. For `EndLength` the shift depends on the runtime length, which `lty_excl`
  (a function of the place type only) does not have. Options: (a) `lty_excl`/`pctx_excl` take
  the refinement (value) of the place, i.e. a change of the frame machinery and of the printed
  `lty_excl` (large); (b) restrict: an `EndLength` split admits no exclusive leaves in its right
  part (an `lty_wfg` condition `lty_excl r = []` at `ConcatLty _ r (EndLength _)`, and
  `lty_excl` of such a node is `lty_excl l`), so suffix elements can be read, copied and shared,
  not mutably borrowed or moved out (mutable slice patterns are out of scope, E3); (c) admit
  `EndLength` splits only in views (below shared references, where `lty_excl` is not used),
  with reads of owned/`&mut` slices by sharing the whole leaf first (as `share_box_rest`).
  Recommendation: (b) (covers the requested examples on owned, `&mut` and `&` slices by reads
  and shares; (c) would lose the owned/`&mut` element reads).
- The left-part analogue below shared references (the middle part of `[a, rest @ .., b]`):
  `pctx_rtail` extended to `PConcatL` steps (a chain of parts), the view split
  `vbytes_frz_slice_take`/`shr_view_slice_take` (as `_drop`), the pointer `(l + from·sz,
  (n - from) - to)` from the root's metadata in `pe_wp_rtail`.
- Elaboration (place_proj_base.v, place_proj.v): `pj_subslice_slice` generalised to `to > 0`
  (`PConcatL _ _ (EndLength to)` below the right part, bound `from + to ≤ length xs`).
- **G4-4 (decision needed): `PjConstIndex` from the end with `proj` unchanged.** VerusBelt's
  `PjConstIndex (k: nat)` has no `from_end` flag (rustc's `ConstantIndex { offset, min_length,
  from_end }` has one). With `proj` unchanged, a from-end index can only be a second
  `proj_ctx`/`proj_unf` case for the same `PjConstIndex k` (context `Kidx ty (EndLength k) …`,
  element `len - k`), chosen by the elaborator, so one `proj` list elaborates to two different
  places. Options: (a) accept the two elaborations of `PjConstIndex k` (the typing derivation
  fixes the meaning; the program differs, so the meaning is not determined by the projection
  alone); (b) a `from_end` flag on `PjConstIndex` (as rustc; a change of `proj`, against the
  decision). Recommendation: (b), since it is what "matches Rust's projection kinds" means for
  `ConstantIndex`; else (a).
- Examples: `[first, .., last]`, `[.., last]`, `[a, rest @ .., b]` on `&[T]`, `Box<[T]>`,
  `&mut [T]` (reads/shares), explicit types, `tyapply`/`tyexact`, `!assumptions` lines.

### G4-3 (d): the check of the claim (2026-12-10)

Claim: every consumer of `lty_excl`/`pctx_excl` only looks at places inside the region of an
unfolded union (no pointer step), where any slice place comes from `AsSliceLty n` of an array of
static length. Survey of the consumers (against 02129d18):
- **union nodes** (`union_cnode`/`bkslots`/`uslots` of `union_excl (ults_excl lts)`, ltype.v;
  `view_union` of the views): the fields of a union are sized, and `lty_excl` is `[]` at every
  pointer node (`OwnPtrLty`, `UniqLty`, `ShrLty`, `ResUniqLty`, `_`), so a slice place reached
  by `lty_excl` from a field is below an `AsSliceLty n` of that field. **Holds.**
- **frames** (`pctx_obgownb`, `vroot_bframe`, pctx_tree.v): the exclusive bytes `Xh` of the
  hole are only used at a `PUnionF` step, as `pctx_excl K Xh` of the field's context `K`,
  i.e. inside the region of the union (`pctx_excl_noreg` when the hole is not in it). **Holds.**
- **`pctx_xseen`, `hole_xok`, `PctxNoExclBlockedUnderUnion`**: conditions under `pctx_xseen K` (the hole in the
  region of a union field); `PctxNoExclBlockedUnderUnion` only asks for emptiness, which does not depend on the
  offsets. **Holds.**
- **exclusive accessor** (pctx_xacc.v: `pctx_hoffset`, `pctx_xfree`, `pctx_ufit`,
  `elem_of_pctx_excl`, `pctx_excl_perm/nodup`): only at `PUnionF` steps in the region.
  **Holds**, but `pctx_hoffset` (the static hole offset) is also used through
  `pctx_hole_offset_hoffset` (`pctx_hole_offset K x = pctx_hoffset K`, place_res_ops.v) for any `K`
  in the region of a union; there the static lengths are the lengths of the values (an
  `AsSliceLty n` holds a list of length `n`), so the lemma gets that premise.
- **preservation conditions** (`vhole_conv`, place_own.v/place_opened.v/place_res_rslv.v/
  place_share_comp.v: `lty_excl lt' = lty_excl lt`, `lty_excl_plug`): no consumer of the
  offsets themselves; they keep the frames' facts. They are stated for every hole, so they take
  the static length of the hole (as the frames do).
- **views** (place_res_view.v: `sv_bytes`, `lty_sv`, `share_view_bstmt`, `hole_bok` in
  place_res_ops.v): **does not hold as stated.** The byte facts of a view use
  `lty_excl lt` (together with `lty_vknown lt`) for every place shared into a view, by
  induction over the place type (`share_view_concat` for any `ConcatLty`), also for slices
  behind pointers (`Box<[T]>`, the referent of a `&mut [T]`) whose length is not static. They
  are only *consumed* at union fields (`view_union`), where the claim holds. So (d) is sound
  if `lty_vknown` takes the same static length and is `false` at an `EndLength` split with no
  static length (the byte facts are then vacuous, `sv_bytes_unknown`), and `true`-able only
  below an `AsSliceLty n`, where the offsets are exact.

Result: (d) holds with that amendment (new cases only: the `EndLength` cases of `lty_excl`,
`pctx_excl`, `lty_vknown`). Design: `lty_excl` and `lty_vknown` get the static length of the
slice node as an internal parameter (`AsSliceLty n` passes `Some n` down; a split passes the
lengths of its parts; `EndLength k` gives its right part `Some k`, its left part `n - k` when `n`
is known; an `EndLength` shift with no known length is `px_len (EndLength k) 0`); the printed
names keep their arity (`lty_excl lt` is the version at no static length), so the printed
statements that mention `lty_excl` (`PctxNoExclBlockedUnderUnion` premises) do not change.

Order of work (each a building state): (1) `px_len` with the length, no new constructor
(mechanical, whole tree); (2) `EndLength` in `plen` with its cases (definitions, programs,
`pe_wp`), the G4-3 choice; (3) elaboration cases, from-end indices; (4) left-part view split
below shared references; (5) examples, manifest, interface.

### G4 progress (2026-12-10)

**Step (1), `px_len` with the length: done** (whole tree builds, `make -k -j16`; `make clean` + full build and `vos`/`vok` still to run at closing).
- `px_len (px: plen) (n: nat) : nat` (ltype.v); every use passes the length of the split list:
  `take (px_len px (length xs)) xs`, `px_len px (length xs) ≤ length xs` in `pctx_get`,
  `pctx_set`, `pctx_in`, `pctx_thin_ptr`, `pctx_rfn`, `pctx_hole_offset`, `pctx_bset`, `pctx_bget`,
  `pctx_reset`, `pctx_obgownb`, `lty_rfn`, `lty_vin`, `concat_node`/`concat_bnode`,
  `lty_omem_gen` (`px_len px (pm_slen pm)`); `pe_wp` (place_expr.v) passes the parent's metadata
  (`PESubL`: `px_len px (pm length)`; `PESubR`: `n := pm length`). The static uses (`lty_excl`,
  `pctx_excl`, `pctx_hoffset`) pass `0` until step (2) gives them the static length.
- **Printed statement changes (part of the approved D4 (a)):** the definitions above as printed
  (`px_len px` → `px_len px (length xs)`); the rules with a path length state
  `px_len (VariableLength pi) 0` (any length gives the same value, `px_len_var`):
  `tctx_vplace_shr_split_path`, `type_vplace_slice_split_path_instr` and the other
  `…_split_path`/`…_join_path`/index rules of place_slice.v, place_proj_cases.v, place_proj.v,
  and `idx_models`/`proj_idx_ok` (place_proj_base.v).
- Proof tactics (ltype.v, lpath.v): `px_len_norm x` (lengths of lists built from `x` as
  `length x` in `px_len` arguments, hint db `plen_len`), `len_unify` (`@length A x` at the
  element type of `x`, for `lia` after a `change` of the type of `x`: `lia` treats
  `@length A x` and `@length B x` as different atoms), `px_len_fix` (lengths after a set or a
  byte write in a part: `length_set_take_drop`, `length_take_set_drop`, `length_bset_take_drop`,
  `length_take_bset_drop`), `px_len_var`, `px_len_var0` (place_proj_base.v: the path lengths
  of the goal at `0`).

**Step (2) design notes (from the survey; not started):**
- Programs: an `EndLength k` step reads the parent's metadata: `pe_addr (PESubR (EndLength k) sz q)`
  and `pe_ptr (PESubL (EndLength k) q)` evaluate `pe_ptr q` (a `Let "f"`); the `Const`/`Var`
  programs stay as they are (examples unchanged). `pe_wp` evaluates `q` at `m || px_end px`.
  `pctx_mflag (PConcatL K _ px) b` becomes `px_end px` (true at `EndLength`), and
  `pctx_actx`/`pctx_pctx` get `EndLength` cases.
- `pctx_ptrs_pe_wp`/`pctx_bptrs_pe_wp` (pctx_acc.v): the flag `c` ("the metadata of the root is
  that of its value") must be kept through `PConcatL`/`PConcatR` (the part's metadata is its
  length, from `px_len px n ≤ n`) and set by `PAsSlice n` (`PMLen n`, `length_array_to_list`);
  an `EndLength` step needs `c` at its parent. The only way to reach a slice node with `c =
  false` is an unsized root with an unknown metadata (fields of unsized type are tails, enum
  payloads, union fields and elements are sized), so the lemmas get the premise
  `syn_sized 𝔄 ∨ c` at the root; the callers have a sized root (`pctx_beval`, thin `#l`) or
  `c = true` (place_fat.v, pctx_acc.v 3325/3332). `pctx_ptail` stays as it is (monotone in `c`).
- `drop_boxes` (place_resolve.v, `drop_ev_px`): the program offsets a right part by
  `px_expr px sz` without the metadata; its flag (`Hf`) is made `false` at an `EndLength` split
  (join before dropping), a new case only.
- `lty_excl`/`pctx_excl`/`pctx_hoffset`/`lty_vknown` with the static length (§G4-3 (d)).

### G4 step (2): work in progress (2026-12-10, second run)

**State.** Not committed (the tree does not build until step (2) is done everywhere). The
patch `~/vb-scratch/g4-step2-wip-endlength-programs.patch` (against ac0f3cf4;
`git apply` it) has ltype.v and place_expr.v; with it `ltype.vo` and `place_expr.vo` build,
lpath.v and everything after it do not yet.

**In the patch:**
- ltype.v: `plen := ConstLength n | VariableLength p | EndLength (k: nat)`;
  `px_len (EndLength k) n = if bool_decide (k ≤ n) then n - k else S n`, i.e. a list of fewer
  than `k` elements has no such split. This differs from the planned `n - k`: the existing
  in-range bound `px_len px (length xs) ≤ length xs` of `concat_node`/`lty_vin`/`pctx_ptrs` then
  gives `k ≤ length xs`, which the program needs (it computes `len - k` in `usize`, which wraps
  for `k > len`). It is a new case only; no other definition changes. `px_ok (EndLength _) = True`;
  new `px_end px` (true at `EndLength`); lemmas `px_len_nend`, `px_len_end`, `px_len_end_le`
  (`px_len (EndLength k) n ≤ n → k ≤ n`). `px_len_var` stays.
- place_expr.v: `px_cnt (EndLength k) = Proj 1 "f" - #k` and
  `px_expr (EndLength k) sz = (Proj 1 "f" - #k) * #sz` (in `usize`), where `"f"` is the pointer
  to the split slice, bound by the programs; `pe_addr`/`pe_ptr` are one mutual `Fixpoint … with`
  (the `Const`/`Var` programs are unchanged):
  `pe_addr (PESubR px sz q) = if px_end px then (let: "f" := pe_ptr q in Proj 0 "f" +ₗ px_expr px sz) else …`,
  `pe_ptr (PESubL px q) = if px_end px then (let: "f" := pe_ptr q in MkTuple [Proj 0 "f"; px_cnt px]) else …`;
  `sub_ptr` unchanged (its body now binds the `"f"` of an `EndLength`).
  `pe_wp`: `PESubL px q` evaluates `q` at `m && px_end px` with the new conjunct
  `⌜m && px_end px → ∃ n', pm = PMLen n' ∧ px_len px n' ≤ n' ∧ int_in_range usize n'⌝` after
  `⌜m → px_ok px⌝`; `PESubR px sz q` evaluates `q` at `m || px_end px` (also in its guard).
  `px_expr_closed`/`px_cnt_closed` take `px_end px = false`; new `px_expr_closed_f`,
  `px_cnt_closed_f` (`Closed ["f"]`), `pe_progs_closed`; `wp_px_expr`/`wp_px_cnt` take
  `px_end px = false`; `wp_pe` has the three `EndLength` cases. (`print pe_addr`/`pe_ptr` in
  the manifest: check that the generator quotes a mutual fixpoint.)

**Findings for the rest of step (2)** (beyond the notes in §G4 progress):
- `pctx_mflag` (the flag at the root for the flag `b` at the hole; the outermost constructor is
  the root step): `PConcatL K _ px => pctx_mflag K b && px_end px`,
  `PConcatR _ K px => pctx_mflag K (b || px_end px)` (both reduce to the old cases without
  `EndLength`).
- The address of a hole can now need the pointer of the root. Plan: one context
  `pctx_ctx K b` (`pctx_actx K := pctx_ctx K false`, `pctx_pctx K := pctx_ctx K true`) with
  `(if b then pe_ptr else pe_addr) (pctx_place K r) = fill (pctx_ctx K b) ((if pctx_mflag K b then pe_ptr else pe_addr) r)`;
  item of `PConcatR _ K px`: `if pctx_mflag K b then LetCtx "f" (sub_ptr_body px sz) else if px_end px then LetCtx "f" (Proj 0 "f" +ₗ px_expr px sz) else BinOpLCtx OffsetOp (px_expr px sz)`;
  of `PConcatL K _ px`: `if pctx_mflag K b then [if px_end px then LetCtx "f" (MkTuple [Proj 0 "f"; px_cnt px]) else MkTupleCtx [] [px_cnt px]] else []`.
  `pctx_actx_eq` changes accordingly (internal).
- The syntactic lemmas that compute the address of a hole from the *address* of an
  intermediate hole are false when the lower context has an `EndLength` step not below a
  pointer step (`pctx_mflag K2 false = true`): `pctx_place_addr_cong`, `pe_addr_rebase`,
  `pctx_expr_rebase`, the `pctx_expr_*` step lemmas (lpath.v 3278–3323), `pctx_vexpr_app`,
  `pctx_expr_app`, `proj_place_actx`, `pctx_vexpr_shr_actx`, `pctx_expr_actx`. They get the
  premise `pctx_mflag K2 false = false` or a pointer form; their users (place_fat.v,
  place_read.v, place_share.v, place_res_case.v, place_proj_rules.v) take the pointer of the
  intermediate hole when the flag is set, as the projection share/borrow rules already do for
  `pctx_pctx`.
- `pctx_ptrs_pe_wp`/`pctx_bptrs_pe_wp`/`pctx_vbptrs_pe_wp`/`pctx_obgown_pe_wp`: an `EndLength`
  step needs the metadata of its parent and its range: the root hypothesis becomes
  `c → pm0 = syn_pmeta x ∧ pm_valid pm0` (the range from `ptr_bkcell_valid` at the pointer
  steps); `c` is kept by `PConcatL`/`PConcatR` (the part's length from the in-range bound) and
  set by `PAsSlice n`. See G4-5 for the positions where `c` is false.
- `lty_vknown`: the simplest sound case is `ConcatLty l r px => negb (px_end px) && …` (no
  known bytes at an `EndLength` split; `uvcleafs_some` then excludes such union fields).
- `lty_excl`/`pctx_excl`/`pctx_hoffset` with the static length (§G4-3 (d)): only four static
  sites (`px_len px 0`: ltype.v `lty_excl`, lpath.v `pctx_excl` ×2, pctx_xacc.v `pctx_hoffset`);
  `pctx_hole_offset_hoffset` and `pctx_thin_ptr … = l +ₗ pctx_hoffset K` (pctx_xacc.v 832) are proved by
  conversion today and get the premise that the static lengths are those of the values.

**G4-5 (decision needed): `EndLength` splits at positions without metadata.** A slice place can
sit where the program has no metadata: the payload of an enum, a union field, a slice element,
an array element seen as a part, or a non-tail struct field, of an unsized (slice) type. Such
syntactic types exist (`enum_ty`, `union_ty`, … take any `typel`; syn_type.v l. 795: unsized
components are not excluded) and their places are ownable (`sum_node`, `elems_node` do not
exclude them); they have no Rust counterpart. There `pe_wp` gives `PMThin` (or a wrong
length below a constant split of such a slice), so the program of an `EndLength` split there
is stuck (`Proj 1` of a thin pointer) and a generic place rule (read, write, share, borrow, …,
for any `K`) would be false for a `K` with such a split. The claim of the previous run ("enum
payloads, union fields and elements are sized") holds for Rust types, not for VerusBelt's
syntactic types. Options:
- (a) a class premise `PctxMetaOk K` ("every `EndLength` step of `K` has the metadata of its
  parent", a boolean fixpoint, `Hint Extern 0 (PctxMetaOk _) => exact I` / `vm_compute`, true
  for every context without `EndLength`) on the generic place rules that evaluate a place:
  cheap, discharged automatically in every existing use, but a new premise of existing printed
  statements;
- (b) a metadata flag in the interpretation (`ltype_own_ogcp` gets a fifth flag, false at
  the five positions above; the interpretation of an `EndLength` split is `False` without it):
  internal (no statement changes), but every use of `ltype_own_ogcp`/`ltype_obownb` changes
  (hundreds; several days);
- (c) sized components in the type constructors (`enum_ty`, `union_ty`, `struct_ty`
  non-tail fields, slice elements require `Sized`): changes printed type definitions and
  their users.
Recommendation: (a), the cost of (b) is out of proportion with an unreachable case.

### G4 step (2): third run (2026-12-10): the (d) check, lpath.v to bown_obs.v

**State.** Not committed (the tree does not build past bown_obs.v). The patch
`~/vb-scratch/g4-step2-wip3.patch` (against 65d5425b, which has only this
handover in addition; `git apply` it) contains the second run's patch and this run's work;
it is also applied, uncommitted, in the worktree `verus-belt-union3`. With it ltype.v,
place_expr.v, lpath.v, lty_wf.v and bown_obs.v build (`make
src/lambda_verus/typing/bown_obs.vo`); bmask_plug.v and everything after it are not started.

**G4-5 (d): the check (holds).** The stuck case (a split at `EndLength` where the program has
no metadata of the split slice) is excluded wherever `lty_wf` is available, which is every
place a rule evaluates:
- every printed place rule gets its places from `p ◁ₗ lt` (`vplace_own` carries `lty_wf lt`;
  `oplace_own` is its `OwnPtrLty` case), or from a view inside such a place (`ShrLty lt' κ`:
  `lt'` well-formed at `wpos_shr`); the intermediate roots of `place_fat.v`/`pctx_acc.v` are
  holes of such places;
- the program has the metadata of a node exactly at the referent of a pointer step and, from
  there, along struct tails, slice parts, opened nodes, and at the slice place of an array
  (`PEUnsize n` sets it); not at the root (a value or a thin location), an enum payload, a
  union field, a non-tail field, an element (sized);
- encoding: `wpos` gets a field `wp_meta: bool` (true at `wpos_own`, `wpos_uniq`, `wpos_shr`,
  `wpos_res`; inherited by `wpos_slice`, `wpos_open`, the unsized tail field and the new
  `wpos_blk` (the contents of a shared-blocked node, which used `wpos_child`); false at
  `wpos_top`, `wpos_child`, the other fields); `lty_wknode s (ConcatLty l r px)` gets the
  conjunct `px_end px = true → wp_meta s = true` (a node condition, so that no destruct of the
  `ConcatLty` case of `lty_wfg` changes; `lty_wknode_gknode` drops it);
- `pctx_mok K c` (lpath.v): every `EndLength` step of `K` is at a step where the evaluation has
  the metadata (`c` at the root; set by pointer steps and `PAsSlice`, kept by tails, slice
  parts, opened nodes, lost by the other steps); `pctx_mok_of_wfg` (lty_wf.v):
  `lty_wfg s (pctx_plug K lt) → (wp_meta s = true → c = true) → pctx_mok K c`, and
  `pctx_mok_of_wf` (root, any `c`); `pctx_mok_mflag`: `pctx_mok K false → pctx_mflag K false =
  false` (the address-only lemmas apply);
- `lty_excl`/`pctx_excl`/`pctx_hoffset` keep `px_len px 0` (no static-length parameter, simpler
  than §G4-3 (d)'s plan): their offsets are only consumed in the region of a union field (no
  pointer step below the union), where every position has `wp_meta = false`, so a well-formed
  place has no `EndLength` split there (the internal lemmas that need it get `pctx_mok`-style
  premises from `lty_wf`). `lty_vknown` is false at an `EndLength` split (ltype.v), so the
  byte facts of views are vacuous there.
Result: no premise of an existing rule changes. **Printed changes beyond "the new
constructor's case in `lty_wfg`" (to be confirmed by the user):** the record `wpos` (new field
`wp_meta`) and the printed position functions (`wpos_top`, `wpos_child`, `wpos_slice`,
`wpos_shr`, `wpos_res`, `wpos_uniq`, `wpos_open` get the field; `wpos_own`, `wpos_field` are
written out instead of through `wpos_child`; new `wpos_blk`); the `ShrBlocked` case of
`lty_wfg` uses `wpos_blk` instead of `wpos_child` (same position but for `wp_meta`); the
`ConcatLty` case of `lty_wknode`; the `ConcatLty` case of `lty_vknown`. All are pure
extensions for places without `EndLength` (every existing well-formed place stays
well-formed; `lty_vknown` and `lty_wknode` are unchanged on them).

**Done in lpath.v (internal statement changes):**
- `pctx_mflag`: `PConcatL K _ px => pctx_mflag K b && px_end px`, `PConcatR _ K px =>
  pctx_mflag K b || px_end px` (the handover's earlier `pctx_mflag K (b || px_end px)` was
  wrong: the outer constructor is the root step); moved before the congruence lemmas.
- `pctx_mok`, `pctx_mok_mono`, `pctx_mok_true`, `pctx_mok_mflag`, `pctx_ptail_mono`.
- `pctx_place_gcong` (address or pointer of the hole from the address of the root, and its
  pointer when `pctx_mflag K b`); `pctx_place_addr_cong`, `pe_addr_rebase`,
  `pctx_expr_rebase`, the `pctx_expr_*` step lemmas, `pctx_vexpr_own/shr/res(_sized)`,
  `pctx_expr_app`, `pctx_vexpr_app` get `pctx_mflag K false = false` (`concat_r` also
  `px_end px = false`); `pe_ptr_rebase` and `pctx_vptr_app` take `pctx_mflag K true = false`
  instead of `pctx_hasptr K`.
- One context `pctx_ctx K b` (`Notation pctx_actx K := pctx_ctx K false`, `pctx_pctx K :=
  pctx_ctx K true`), `pctx_ctx_eq`; `pctx_actx_eq_gen` (around the pointer of the root if
  `pctx_mflag K false`), `pctx_actx_eq` (premise); `proj_place_actx` and
  `pctx_vexpr_shr_actx` state `fill (pctx_actx K') (if pctx_mflag K' false then … ptr … else
  … addr …)`; `pctx_expr_actx`/`pctx_ptr_pctx` unchanged (the root `PEAt e` has address and
  pointer `e`). Closed instances `end_ptr_body_closed`, `end_addr_body_closed`.
- `pctx_get_set`, `pctx_rfn_set`: the lengths after a set (`length_set_take_drop`).
- pctx_acc.v (not built): `pctx_ptrs`/`pctx_bptrs` at `PConcatL` also hold `px_ok px` (the
  left part's metadata is evaluated when its parent's is, `pe_wp`'s `⌜m → px_ok px⌝`).

**Next (findings):**
- Done after lpath.v: lty_wf.v (`lty_wfg_shrin_child`/`lty_wfg_ushape_child` state the
  contents position `wpos_blk`; the record patterns `destruct s as [...]` have the 7th field,
  also in maybe_moved.v, place_forget.v, place_proj_cases.v, place_slice.v, not yet built);
  bown_obs.v (`px_len_app H1 H2 x`, a local tactic with `length_app_min_sub`: the length of a
  rejoined split list in a `px_len` argument; `lia` fails there because one side's `~~𝔄` is
  unfolded, so the tactic uses the lemma); ltype.v's `px_len_norm` asserts `length L =
  length x` at the element type of `x` (it failed for lists of another element type, e.g.
  `prfn_list`). `px_len_app` may move to ltype.v next to `px_len_norm` at the next rebuild.
- bmask_plug.v (42 `px_len`), pctx_tree.v, pctx_retype.v: the `px_len px (length …)` sites
  that relied on conversion (`px_len_fix`, `length_set_take_drop`, `px_len_app`).
- `pctx_ptrs_pe_wp`/`pctx_bptrs_pe_wp` (pctx_acc.v): new premise `pctx_mok K c`; root
  postcondition `c → pm0 = syn_pmeta x ∧ pm_valid pm0`; `PConcatL`/`PConcatR` keep `c` (part
  metadata `PMLen (px_len …)`/`PMLen (n - px_len …)`, valid by `≤`); `PAsSlice n` sets it
  (`ArrayLen n`); pointer steps set it with `ptr_bkcell_valid`; `(b → pctx_ptail K c)` at the
  parts by `pctx_ptail_mono`; the callers (place_fat.v 216/239, place_puniq.v 1111/1124,
  pctx_acc.v 3325/3332) get `pctx_mok` from `pctx_mok_of_wfg` and `pm_valid` of the root.
- `pctx_obgown_pe_wp` (pctx_tree.v) evaluates at flag `false` from the address of the root:
  it needs the same generalization (the metadata of the pointer cells, `ptr_bcellb`), since a
  pointer step followed by an `EndLength` step (`[.., last]` on `Box<[T]>`) needs the loaded
  pointer.
- `wp_pctx_sexpr` (place_pshr.v, the address along shared guards) is by induction with
  `autorewrite with pctx_expr`, whose lemmas are now conditional: it needs a pointer form
  (an `EndLength` step right below `PShr`, `[.., last]` on `&[T]`), as `pe_wp`; its users and
  the users of `pctx_vexpr_app`/`pctx_expr_app` (place_fat.v, place_read.v, place_share.v,
  place_res_case.v) supply `pctx_mflag K false = false` or take the pointer of the
  intermediate hole.
- Then the rest of step (2) (the 390 `px_len` sites, `drop_boxes`), steps (3)–(5), closing.

### G4 step (2): fourth run (2026-12-10): bmask_plug.v to pctx_acc.v

**State.** Committed as labelled WIP commits on `gaps` (pushed to `share`; the tree does not
build past the last file listed as building). bmask_plug.v, pctx_tree.v, pctx_retype.v build;
pctx_acc.v: see "Build state" below.

**Done:**
- bmask_plug.v, pctx_retype.v: build unchanged.
- pctx_tree.v: the `Ex1 Ex2 Ex3` rewrites of the slice cases of the frame lemmas rewrite the
  length (`Ex3`) first (the `px_len` argument is the length of the split list).
  New `pctx_rpmeta_nfat` (`pctx_fat K true = false → pctx_rpmeta K x pm = syn_pmeta x`),
  `pctx_mflag_nfat`, `pm_valid_len_le`, `pm_valid_array_len`. `pctx_obgown_pe_wp_gen`: the
  evaluation at flag `false` of `K` from the root `r` evaluated at flag
  `pctx_mflag K false && c`, with the root post `l0 = l ∧ (c → pctx_fat K true = false →
  pm0 = syn_pmeta x ∧ pm_valid pm0)` and the premise `pctx_mok K c` (the pointer steps give
  `c` from the cell's metadata `pctx_rpmeta K x.2 pm`, equal to `syn_pmeta x.2` off a tail
  path, valid by `oroot_okm`; `PAsSlice n` gives it by `ArrayLen n`; slice parts keep it);
  `pctx_obgown_pe_wp` is its `c = false` case with the new premise `pctx_mok K false`.
- pctx_acc.v: `pctx_ptrs_pe_wp`/`pctx_bptrs_pe_wp` get the premise `pctx_mok K c` and the root
  post `c → pm0 = syn_pmeta x ∧ (pctx_fat K true = false → pm_valid pm0)` (validity is not
  needed on a tail path, so `place_fat.v`'s callers with a tail path `K2` need none; they get
  `pctx_mok` from the new `pctx_fat_mok`); `c` is kept through `PConcatL`/`PConcatR` and set by
  `PAsSlice` (`pctx_ptail_mono` for the `b → pctx_ptail K c` premise).
  New `ptr_vcell_atb_valid`, `oroot_ok_pm_valid`, `ty_vvalid_pm_valid`.
  `pctx_vbptrs` (POwn, PUniq roots) holds `pm_valid` of the root pointer's metadata (from
  `oroot_ok`/`ty_vvalid` in the accessors `vroot_bacc_own`, `vroot_bacc_uniq_hole`,
  `vroot_bacc_uniq_cpd`); `pctx_vbptrs_vptrs` drops it.
  New premise `pctx_mok K false` on `pctx_vbptrs_pe_wp`, `wp_pctx_vbptrs`, `wp_pctx_vbptr`,
  `wp_pctx_vfbptrs`, `wp_pctx_vbb`, `wp_vroot_bframe_expr` (pctx_acc.v) and `wp_pctx_bptrs`,
  `wp_pctx_bptr` (place_puniq.v; edited, not yet built). Their callers (about 40 sites:
  wp_pctx_vbptrs 19, wp_pctx_vbb 8, wp_vroot_bframe_expr 4, wp_pctx_vbptr 3, wp_pctx_bptrs 2,
  wp_pctx_bptr 1, wp_pctx_vfbptrs 1, in place_*.v, uniq_drop.v) supply it with
  `pctx_mok_of_wf` from the `lty_wf (pctx_plug K lt)` of `vplace_own` (or `pctx_mok_of_wfg`
  for places inside views).
- Tactic note: `naive_solver` on the flag side goals is very slow with the induction
  hypothesis in the context (minutes): use `clear IH; …`. The `R` of the induction hypotheses
  must be given explicitly when the post is closed by `iFrame "R"` (an evar cannot be framed).
  Pure flags are `Is_true` (stdpp), so `andb_prop` does not apply to them; destruct the
  booleans instead.
- Scratch harness (not in the repo): `/tmp/vbt/mk.sh` extracts a lemma range of a file with
  its header into a test file with admitted prerequisites; `/tmp/vbt/bisect.py` splits a
  proof by its top-level bullets (each other bullet `admit`), for parallel checks in /tmp.

**Build state.** `make -k -j16` at the last WIP commit: everything up to pctx_acc.v builds
(also vplace.v, tyapply.v, place_ghost.v and the examples that do not use places); the first
failure is **pctx_xacc.v l. 541**, `pctx_hole_offset_hoffset` (`pctx_hole_offset K x =
pctx_hoffset K`, by conversion), which is false at an `EndLength` split (`pctx_hoffset` uses
`px_len px 0`); every place file after it waits on pctx_xacc.v.

**Next (findings):**
- pctx_xacc.v: `pctx_hole_offset_hoffset`, `pctx_thin_ptr_hoffset` (l. 831) and the other `pctx_hoffset`
  users (40 in pctx_xacc.v, 4 elsewhere) need the premise that `K` has no `EndLength` split
  above its first pointer step (a new boolean fixpoint, e.g. `pctx_nend K`: `px_end px =
  false` at the slice steps, `true` at the pointer steps). Note that `pctx_mok K false` does
  not give it (`PAsSlice` sets the flag, so `pctx_mok` admits an `EndLength` split below an
  array seen as a slice in the static part); it follows from `lty_wfg` in the region of a
  union field, where every position has `wp_meta = false` (§G4 step (2): third run). A lemma
  `pctx_nend_of_wfg` (lty_wf.v, as `pctx_mok_of_wfg`) and `pctx_in_region K → …` uses.
- Then the callers of the evaluation lemmas listed above (`pctx_mok K false` from
  `pctx_mok_of_wf`), `wp_pctx_sexpr` (place_pshr.v) pointer form, the users of
  `pctx_vexpr_app`/`pctx_expr_app` (`pctx_mflag K false = false` from `pctx_mok_mflag`), the
  remaining `px_len` sites (`Ex3`-first rewrites, `px_len_fix`), `drop_boxes`; then steps
  (3)–(5) and the closing, as in §G4 step (2): third run.

### G4 step (2): fifth run (2026-12-10): pctx_xacc.v, callers of the evaluation lemmas

**State.** WIP commits on `gaps` (pushed to `share`; last a0491ee9 + this handover).
`make -k -j16`: pctx_xacc.v, place_own.v, place_shr.v, place_resolve.v, place_sum.v,
place_puniq.v, place_deep.v, place_two_phase.v, lty_forget.v build (and the examples that only
need those); the first failures are **place_pshr.v l. 661** (`wp_pctx_sexpr`, see below) and
**place_write.v l. 505** (see below); every other place file waits on them.

**Done:**
- lpath.v: new `pctx_nend K` (no split at `EndLength` above the first pointer step of `K`).
  `pctx_tpmok`'s `PUnionF` case is `pctx_nend K ∧ pctx_tpmok K` (the context of a union field
  has no `EndLength` split in the region of the union, where the program has no metadata);
  so `PctxSwf` carries it and no premise is added to the access lemmas. The instance
  `pctx_swf_union` takes `pctx_nend K`. (`pctx_swf` is unchanged: `pctx_in_swf` derives it from
  `pctx_in`.)
- lty_wf.v: `pctx_nend_of_wfg` (`lty_wfg s (pctx_plug K lt) → wp_meta s = false → pctx_nend K`;
  a union field is at `wpos_child`, `wp_meta = false`); `pctx_swf_of_wfg` gives the new conjunct.
- pctx_xacc.v: `pctx_hole_offset_hoffset`, `pctx_thin_ptr_hoffset` take `pctx_nend K`;
  `pctx_obgownb_xexch`, `pctx_obgownb_xret`, `pctx_obgownb_xfree` take `pctx_tpmok K`
  (`hole_xhook_excl` gets it from `PctxSwf K`). place_res_ops.v: `pctx_hfits_ufit` takes
  `pctx_tpmok K`; `view_pctx_acc`'s union case uses the `pctx_nend` of its `PctxSwf`.
- The induction proofs that `simpl` a `pctx_tpmok` hypothesis split the union conjunct
  (`try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end)`).
- Callers of `wp_pctx_vbptrs`/`wp_pctx_vbb`/`wp_vroot_bframe_expr`/`wp_pctx_vbptr`/
  `wp_pctx_vfbptrs` (place_*.v, uniq_drop.v; edited, not yet built past place_own.v): the new
  side goal `by eapply pctx_mok_of_wf` (the `lty_wf` of the place is in the context).
- place_puniq.v (edited, not built): `pctx_beval K p b e` has the hypothesis
  `pctx_mok K false` inside its `∀` (so `pctx_beval_vb`/`_vexpr`/`_vptr`/`_sized` are unchanged;
  `borrow_place_wp` and the other users supply it from the `Hwf` of `vplace_at`);
  `pctx_beval_uaddr` takes `pctx_mok K' false` (it evaluates the context below a unique
  borrow from the thin address of its referent).

**Findings / next:**
- **`pctx_mok` is stronger than the address evaluation needs.** A left part at `EndLength`
  whose hole needs no metadata (e.g. `PConcatL (PElem w PHole) _ (EndLength 1)`: the address of
  the element is the address of the slice) fails `pctx_mok K false`, although `pe_wp` evaluates
  the parent at flag `pctx_mflag K b && px_end px = false`. This breaks
  `pctx_beval_uniq_root` (place_proj_rules.v l. 391/392: the branch `pctx_mflag K' true = false`
  evaluates `K'` from the thin address `#l`, and its callers only have `pctx_mok K' true` from
  `lty_wfg (wpos_uniq _)`). Plan: a flag-aware condition (`pctx_mok K c` only at the
  `EndLength` steps whose evaluation flag is set, i.e. `PConcatL` with `pctx_mflag K b`, every
  `PConcatR`), proved for `pctx_ptrs_pe_wp`/`pctx_bptrs_pe_wp`/`pctx_obgown_pe_wp_gen` in the
  same way (their `c = false` `PConcatL` case then uses the flag instead of `He`); then
  `pctx_mflag K' true = false → pctx_mokb K' true false` closes the uaddr branch. Alternatively
  root the uaddr branch at the pointer `ptr_value l pm` (G4 step 4).
- **`wp_pctx_sexpr` (place_pshr.v) needs a pointer form** (as `pctx_ptrs_pe_wp`, at hole flag
  `false`): `pe_wp (pctx_mflag K false && c) E r (λ l0 pm0, ⌜l0 = l ∧ (c → pm0 = syn_pmeta y ∧
  pm_valid pm0)⌝ ∗ pctx_sguards K n k G y l ∗ £ ∗ G ∗ R) -∗ … -∗ pe_wp false E (pctx_place K r) Φ`
  with `pctx_mok K c`, and `wp_pctx_sexpr` its `c = false`, `r = PEAt e` case. Its `PConcatR`
  case must handle `EndLength` (today it destructs `px` into two cases). The loads at the
  pointer steps need the metadata of the loaded pointer: `pctx_sguards`' pointer cases state
  `∃ pm, ⌜pm_kind pm = syn_kind 𝔄'⌝ ∗ ptr_vgrd …`; strengthen to `pm = syn_pmeta y.2 ∧ pm_valid
  pm` (the producers: `shr_pctx_view` gives `syn_pmeta z` and `pm_valid` (`Hpv`,
  `ty_vvalid_pm_valid`); `view_pctx_acc`'s `POwn` case gives `prfn_pmeta r'` of `view_own`
  (equal to `syn_pmeta` of the value by `lty_rfn_pmeta`/`prfn_pmeta` facts); **its `PUniq`
  case has an unconstrained `pm` from `view_uniq`** (ltype.v l. 2632, internal), so an
  `EndLength` split right below a unique borrow inside a view needs `view_uniq` to fix `pm =
  syn_pmeta (prfn_wit r')` (an interpretation change, internal) or that case to be excluded).
  The callers of `wp_pctx_sexpr` in place_read.v/place_res_case.v evaluate views from a thin
  root `#l` (the referent of a resolved borrow): they need `pctx_mok K false` (from
  `pctx_mok_of_wfg` only when the view root has no metadata, `wp_meta = false`; at `wpos_res`/
  `wpos_shr` it is `true`), or the pointer of the root.
- place_resolve.v: `drop_boxes` and `lty_mfreeb` get their `EndLength` cases (a split at
  `EndLength` is not freed: `drop_boxes` is `#☠` there and `lty_mfreeb` is `negb (px_end px)
  && …`, so the slice is joined first). **Both are printed definitions** (only the case of the new
  length kind changes; every existing place type keeps its value) — to be confirmed with the
  user together with the other new-constructor cases.
- place_puniq.v: `wp_pctx_vlfbptrs` takes `pctx_mok K false` (its caller in
  place_two_phase.v has the `lty_wf`).
- **place_write.v l. 505 (`wp_vplace_wacc_own`)** evaluates the context `K` below the box root
  `POwn n K` from the thin address of the pointee (`wp_vroot_bframe_expr`), so it needs
  `pctx_mok K false`, but the `lty_wf (pctx_plug (POwn n K) lt)` only gives `pctx_mok K true`
  (`[.., last]` on `Box<[T]>` has its split right below the box). Same pattern as
  `pctx_beval_uaddr`: evaluate from the pointer of the box (`pctx_mflag K false` set) or use the
  flag-aware condition above. Note that `wp_vroot_bframe_expr`/`vroot_bframe` are the frame of
  a root box; the fix is a pointer form of `wp_vroot_bframe_expr` (as `pctx_obgown_pe_wp_gen`,
  which already takes the pointer cells' metadata).
- Then as before: the users of `pctx_vexpr_app`/`pctx_expr_app`, the remaining `px_len` sites,
  steps (3)–(5), closing.

### G4 step (2): sixth run (2026-12-10): place_pshr.v pointer forms

**Orchestrator decisions (2026-12-10, recorded here):**
- (O1) The `EndLength` cases of `lty_mfreeb` and `drop_boxes` (place_resolve.v, printed) are
  accepted as new-constructor cases.
- (O2) Design finding 1 (fifth run): take whichever of "flag-aware `pctx_mok`" / "pointer root"
  is less intrusive (internal only).
- (O3) Design finding 2 (`view_uniq` leaves `pm` unconstrained): prefer an internal
  interpretation change to `view_uniq` if it is local; otherwise exclude an `EndLength` split
  directly below a `&mut` inside a view by the wf condition. **Chosen: the interpretation
  change** (local): `view_uniq` (ltype.v) guards the pointer cell at `prfn_pmeta r'` (as
  `view_own`), instead of `∃ pm, ⌜pm_kind pm = syn_kind 𝔅⌝ ∗ …`; its five producers
  (`share_view_uniq_*`, place_res_view.v) and the consumers in place_res_ops.v/place_res_view.v
  follow.

**Done (this run):**
- place_pshr.v: `ptr_sgrd b G k l l' z` (the guard of a pointer cell of metadata `syn_pmeta z`,
  valid, off a tail path `b = pctx_fat K true`) in the pointer cases of `pctx_sguards`;
  `pctx_sguards` at `PConcatL` also holds `px_ok px`. New `wp_ptr_vload_guarded` (a guarded
  load of a pointer value), `pctx_mok_nfat`, `pctx_sguards_pe_wp` (the `pe_wp` evaluation along
  shared guards from a root `r` with flag `c`, as `pctx_ptrs_pe_wp`), `wp_pctx_sexpr` (its
  address form, with the new premise `pctx_mok K false`), `wp_pctx_sptr` (pointer form, root
  `PEDeref (syn_kind 𝔄') (PELocal e)`, `pctx_mok K true`). Notation `ptr_root_place 𝔄 e`.
  `wp_pshr_hole` takes the root `PEDeref k (PELocal e)` and the flag `c`;
  `wp_pshr_open_root_gen` (root value, kind `k`, flag `c`) with the corollaries
  `wp_pshr_open_root_at` (address form, `pctx_mok K2 false`), `wp_pshr_open_root` (pointer
  form `pe_addr (pctx_place K2 (ptr_root_place 𝔄' e))`, `pctx_mok K2 true`),
  `wp_pshr_open_root_thin` (sized referent; `pctx_mok K2 true`). `wp_pshr_open` concludes
  `WP pe_addr (pctx_place K2 (ptr_root_place 𝔄' (Load … (pctx_vexpr K1 e))))`. New
  `pctx_expr_thin_root`, `pctx_mok_shr_of_wf`.
- **Restriction of the new constructor (to be confirmed with the user):** `wpos_res` (lty_wf.v,
  printed) has `wp_meta = false`: an `EndLength` split directly at the referent of a resolved
  unique borrow (down to its next pointer step) is not well-formed. Reason: the view-based
  accesses (`wp_view_racc`, `wp_view_case_*`, `wp_view_sacc`) evaluate the referent of a
  resolved borrow from its thin address; lifting this needs pointer forms of those lemmas and
  of their callers (the metadata of the resolved borrow's pointer cell). Every existing place
  type keeps its well-formedness (only the `EndLength` case of `lty_wknode` reads `wp_meta`).

**Also done (this run, after c471096e):**
- lpath.v: `pctx_mok_sized` (below a sized root `pctx_mok K c → pctx_mok K false`),
  `pctx_mflag_sized` (`syn_sized 𝔄 → pctx_mflag K false = false`), `pctx_mok_app_l/_r`.
- lty_wf.v: `pctx_mok_res_of_wfg`; place_read.v: `pctx_mok_res_of_wf`, `pctx_nend_app_l`.
- place_pshr.v: `pctx_expr_ptr_root` (the address of the referent of a pointer loaded from
  `e`, `PEDeref k (PEAt e)`, is that of `PEDeref k (PELocal (Load … e))`); `pctx_expr_val`
  proved by induction on the root place (no `autorewrite`).
- place_write.v builds (`wp_vplace_wacc_own`: the root of the box is sized, so
  `pctx_mok_sized`/`pctx_mflag_sized` give the address form).
- place_res.v, place_slice.v (`lty_wfg_slice_split` takes `px_end px = false`; the record
  pattern has 7 fields), place_res_view.v (the `ConcatLty` case of the byte facts:
  `lty_vknown` gives `px_end px = false`, `px_len_nend` for the static offsets of
  `lty_excl`), place_res_ops.v, place_forget_gen.v (the `negb (px_end px)` conjunct of
  `lty_vknown`/`lty_mfreeb`), place_proj_cases.v: build or check with `coq-goals`.
- **Restriction of the new constructor (to be confirmed with the user):** the printed
  `slty_crleaf` constructor `scrleaf_concat` (a split slice read as a whole) takes
  `px_end px = false` (last premise): the byte facts of a compound read leaf need the static
  offsets (`crleaf_vknown_gen`). Every existing instance keeps it (examples/compound_slice.v:
  one `done` more per use).
- Internal premise additions: `pctx_mok K false` on `wp_view_racc` (place_read.v),
  `wp_view_sacc` (place_share.v), `wp_view_case_ofty`/`_sumany` and the definition
  `view_case` (place_res_case.v; a weaker predicate) — their callers get it from the wf of the
  resolved borrow (`pctx_mok_res_of_wf`); `pctx_mok K2 false` on
  `type_read_vplace_pshr_root_addr_instr` (place_read.v, not printed; its caller
  `type_read_shr_root_ctx_instr` in place_proj_rules.v must supply it, see below).
  `wp_vplace_racc_pshr_root_at` takes the root kind `k`, the flag `c` and concludes
  `WP pe_addr (pctx_place K2 (PEDeref k (PELocal ea)))`. `pctx_read` (internal) holds
  `pctx_nend K` at `PUnionF` (from `pctx_nend_of_wfg` in `pctx_read_of_wfg`).

**Build state (WIP commit, this run).** Everything through place_res_ops.v, place_write.v,
place_slice.v, place_forget_gen.v builds (`make -k -j16`). place_read.v fails at l. 1670
(`wp_vplace_racc_res`): `rewrite pctx_vexpr_own` needs `pctx_mflag (pctx_app K1 (PResUniq κ K2))
false = false`, which is false for a box pointee with an `EndLength` split above the resolved
borrow (`Box<[&mut T]>` with `[.., last]`). place_share.v (`type_share_vplace_res`, l. 1122,
same pattern), place_res_case.v (edited, not checked) and everything after wait on it.

**Next (findings):**
- **The pointer form of `wp_vroot_bframe_expr`** (pctx_acc.v): evaluate `K` below the box
  root from the pointer of the box (`pctx_obgown_pe_wp_gen`, pctx_tree.v, already takes the
  metadata of the pointer cells; the box's own cell is `Fr`/`oroot_ok`), concluding
  `WP pe_addr (pctx_place K (PEDeref (syn_kind 𝔄) (PELocal p)))` (= `pctx_vexpr (POwn n K) p`
  by definition) for `pctx_mok K true`. Then `wp_vplace_racc_res` (place_read.v l. 1670),
  `type_share_vplace_res` (place_share.v l. 1122) and the other users of
  `pctx_vexpr_own`/`wp_vroot_bframe_expr` with an unsized box root use it instead of the
  address form (the address form stays for sized roots, `pctx_mok_sized`).
- place_proj_rules.v: `type_read_shr_root_ctx_instr`/`type_share_shr_root_ctx_instr` and
  `pctx_beval_uniq_root` evaluate `K'` from the thin address `#l` when `pctx_mflag K' _ =
  false`; that does not give `pctx_mok K' false` (finding 1 of the fifth run: a left part at
  `EndLength` whose hole needs no metadata). Decision (O2) open between: (i) root those
  branches at the pointer `ptr_value l pm` (programs `fill (pctx_actx K') (if pctx_mflag K'
  false then v else #l)`: the `if` already selects the pointer when it is needed, so only the
  proofs change, by `pctx_sguards_pe_wp`/`pctx_ptrs_pe_wp` with `c = negb (pctx_fat K' true)`
  and the pointer root — the addresses agree by `pctx_place_gcong` when `pctx_mflag K' false =
  false`); (ii) a flag-aware `pctx_mok` (only the `PConcatL` steps whose evaluation flag is set
  need `c`): checked this run that the `PConcatL` case of `pctx_sguards_pe_wp` needs
  `pctx_mflag K false && px_end px → c` only, but deriving it below metadata-losing steps
  (`PElem`, `PSum`, …) needs the wf again. (i) looks less intrusive.
- Then as before: the remaining `px_len` sites, steps (3)–(5), closing.

### G4 step (2): seventh run (2026-12-11): place_read.v to the end; step (2) builds

**Orchestrator decisions (2026-12-10, recorded here):**
- (O4) `wpos_res` with `wp_meta = false` (no `EndLength` split at the top region of a resolved
  `&mut` referent) and (O5) the premise `px_end px = false` of `scrleaf_concat` are accepted as
  restrictions of the new constructor only (existing places unaffected). Lifting them (pointer
  forms of the view reads below a resolved borrow, the byte facts of a split read leaf with a
  runtime offset) is a queued post-merge follow-up.
- (O6) O2 → option (i), the pointer root (as implemented below; internal only).

**Done (this run, 4369c6b0):**
- pctx_acc.v: `wp_vroot_bframe_ptr` (the pointer form of `wp_vroot_bframe_expr`: `K` below the
  root box evaluated from the pointer `ptr_value l (syn_pmeta x)`, `pctx_mok K true`,
  `pm_valid (syn_pmeta x)`; concluding `WP pe_addr (pctx_place K (PEDeref (syn_kind 𝔄) (PELocal e)))`).
  `wp_vplace_racc_res` (place_read.v) and `type_share_vplace_res` (place_share.v) use it, with
  `pctx_vexpr_app (POwn n K1) (PResUniq κ K2)` instead of `pctx_vexpr_own` (so `pctx_mflag K1
  false` may be true: `Box<[&mut T]>` with `[.., last]`).
- **O2 (i), the address forms below `&`/`&mut` (internal).** The address evaluation from a thin
  root needs `pctx_mok K false`, which does not follow from the wf (`pctx_mok K true`) when `K`
  has a left part at `EndLength` (the part `rest` of `[a, rest @ .., b]`) or a left part whose
  hole address needs the part's metadata (an `EndLength` right part inside a `ConstLength`
  left part: the evaluation lemmas keep the root's knowledge only). New in lpath.v:
  `pctx_lnend K` (no left part at `EndLength`, and `pctx_mflag K' false = false` below every
  left part), `pctx_mok_lnend` (`pctx_mok K c → pctx_mflag K false = false → pctx_lnend K →
  pctx_mok K false`), `pctx_mflag_kind`, `pctx_mflag_false_of_true`, `pctx_mflag_app`,
  `pctx_lnend_app`; `proj_ctx_lnend` (place_proj_base.v), `proj_unf_lnend` (place_proj.v): the
  contexts of the projections satisfy it (today trivially; step (3) must keep it, e.g. the
  `to > 0` subslice case only at the end of the projection list or with an unsized hole, see
  "Next").
  - `type_read_vplace_pshr_root_addr_instr` (place_read.v), `type_share_vplace_pshr_root_addr_instr`
    (place_share.v), `pctx_beval_uaddr` (place_puniq.v) take `pctx_mflag K false = false` and
    `pctx_lnend K` instead of `pctx_mok K false` (derived inside from the wf).
  - place_proj_rules.v: `type_read_shr_root_ctx_instr` has the program
    `!ᶜ (fill (pctx_actx K') (if pctx_mflag K' false then ptr_value l pm else #l))` (the pointer
    branch by `type_read_place_instr`) and the premise `pctx_lnend K'`; `read_proj_shr_instr`
    passes the flag `pctx_mflag K' false` to `type_share_ctx_instr` (the printed program
    `pe_addr (proj_place K K' p)` is unchanged: `proj_place_actx`). New
    `type_read_shr_root_ctx_sized_instr` (sized root; used by `type_read_proj_ushrblk_instr`,
    which rewrites `proj_place_actx` with `pctx_mflag_sized` first: without that the `eapply`
    unification of the unreduced `if` ran past the 45 min timeout). `type_share_shr_root_ctx_instr`
    and `pctx_beval_uniq_root` take `pctx_lnend K'` (from `proj_ctx_lnend`/`proj_unf_lnend`).
  - `share_vplace_pshr_root_at` (place_share.v) is generalised over the root kind `k` and flag
    `c` (as `wp_vplace_racc_pshr_root_at`, by `wp_pshr_open_root_gen`); `type_share_vplace_pshr_root`
    uses the pointer root (`c = negb (pctx_fat K2 true)`), not `pctx_vexpr_shr`.
- place_fat.v: `pe_wp_rtail` evaluates the root at `pctx_mflag K b` with the root's metadata
  (an `EndLength` right part needs it); `pctx_rtail_mflag` is `pctx_mflag K true = true`;
  `pctx_expr_shr_load` by `pctx_place_gcong`; `lty_wf_to_unone` takes the position from the goal
  (`wpos_own` sets `wp_meta`).
- lpath.v: the notations `pctx_actx`/`pctx_pctx` are also declared after `End pctx` (they were
  section-local, so place_proj_rules.v did not see them).
- Side goals: `pctx_vexpr_res_sized` has two (`pctx_mflag_sized`); `pctx_vexpr_app //`.

**Build state:** `make -k -j16` of the whole tree (library and examples) succeeds at 4369c6b0
(no `Admitted`). `make clean`, `vos`/`vok`, interface still to run at closing.

**Next (step 3 onward):**
- The "remaining `px_len` sites": the static offsets (`lty_excl`, `pctx_excl`, `pctx_hoffset`)
  still use `px_len px 0`. They are only consumed in the region of a union field, where
  `pctx_nend` (fifth run) excludes `EndLength` splits, so no static-length parameter is needed
  (the (d) amendment of §G4-3 (d) is subsumed by `pctx_nend`); check this again when the
  examples on `Box<[T]>`/`&mut [T]` are typed.
- Step (3): `pj_subslice_slice` for `to > 0` (`PConcatR … (PConcatL K _ (EndLength to))
  (ConstLength from)`), the from-end `PjConstIndex k` case (`Kidx ty (EndLength k) …`, G4-4 (a))
  in `proj_ctx`/`proj_unf`, their `proj_ctx_*` lemmas and `solve_proj_ctx`; keep
  `proj_ctx_lnend`/`proj_unf_lnend` true (restrict the `to > 0` case to `pjs = []`, or give the
  lemmas the premise `syn_sized 𝔅 ∨ pctx_ptail K' false`, the cases where the address forms
  are used).
- Steps (4), (5) and closing as in "Next steps".

### G4 step (3): eighth run (2026-12-11): `pctx_lnend` kept true; G4-6 (decision needed)

**Orchestrator decision (2026-12-11, recorded):** keep `proj_ctx_lnend`/`proj_unf_lnend` true
with the premise `syn_sized 𝔅 ∨ pctx_ptail K' false` (internal), not by restricting the
`to > 0` subslice to the end of the projection list.

**Implemented (internal; deviation in where the premise sits):** that premise alone does not
make `pctx_lnend` (old definition) true: `rest[i]` (the projections `[PjSubslice 1 1 true;
PjIndex i]`) has a sized hole and a left part at `EndLength`. The real obstacle was
`pctx_mok`, which asked for the metadata at every `EndLength` step, also at a left part whose
hole needs no metadata (`pe_wp` evaluates its parent at `pctx_mflag K b && px_end px`). So:
- lpath.v: `pctx_mok` gets the flag of the hole: `pctx_mokb K c b` (`Notation pctx_mok K c :=
  (pctx_mokb K c true)`, so every existing statement keeps its meaning) whose `PConcatL K _ px`
  case is `(pctx_mflag K b && px_end px = true → c = true) ∧ pctx_mokb K c b` (a weaker
  predicate; the `PConcatR` case is unchanged); `pctx_mokb_flag` (`pctx_mok K c → pctx_mokb K
  c b`), `pctx_mflag_mono`; `pctx_mok_mono`/`_true`/`_mflag`/`_sized`, `pctx_fat_mok` are
  stated at any `b`; `pctx_mok_app_l : pctx_mokb (pctx_app K1 K2) c b → pctx_mokb K1 c
  (pctx_mflag K2 b)` (the old statement is false with the weaker case), `pctx_mok_app_r` at
  any `b`; `pctx_sguards_pe_wp` and `wp_pctx_sexpr` (place_pshr.v; address of the hole) take
  `pctx_mokb K c false` (callers: `pctx_mokb_flag`);
  `pctx_lnend`'s `PConcatL` case is `(px_end px = false → pctx_mflag K false = false) ∧
  pctx_lnend K` (weaker: a left part at `EndLength` is allowed); new `pctx_mflag_path` (along
  metadata-keeping steps from a fat root to a hole whose pointer needs it, the hole is fat and
  `pctx_ptail K false = false`); `pctx_mok_lnend K c c0 : pctx_mok K c → pctx_mflag K false =
  false → pctx_lnend K → syn_sized 𝔅 = true ∨ pctx_ptail K c0 → pctx_mok K false` (the
  orchestrator's premise, here instead of on `proj_ctx_lnend`).
- `proj_ctx_lnend`/`proj_unf_lnend` stay unconditional (the to>0 and from-end contexts satisfy
  the new `pctx_lnend`).
- Callers: `type_read_vplace_pshr_root_addr_instr` (place_read.v),
  `type_share_vplace_pshr_root_addr_instr` (place_share.v) give `or_introl` of their `Sized`
  hole; `pctx_beval_uaddr` (place_puniq.v) gets the premise `syn_sized 𝔅 = true ∨
  pctx_ptail K' false` (from `pctx_uniq_bor_ok_uaddr` in `pctx_beval_uniq_root`).

**New rules (place_slice.v, printed, in the manifest):** `tctx_vplace_shr_split_end` (a viewed
slice at a chain of parts `K` of the root of the view, `pctx_concats K`, split at `EndLength
k`; precondition `k ≤ length`), `tctx_vplace_shr_join_end`; with `lty_wfg_slice_split_end`
(`wp_meta s = true` premise) and `pctx_concats_meta`.

**Build state:** `make -k -j16` of the whole tree succeeds at 9c1b150e (no `Admitted`); the new
rules build (`place_slice.vo`).

**Next (after G4-6):** the two `proj_ctx` constructors (shapes above; values
`xs !!! (length xs - k)`, bound `0 < k ≤ length xs`; `take (length xs - from - to) (drop from
xs)`, bound `from + to ≤ length xs`, `0 < to`), their cases in `proj_ctx_get`/`_set`/`_fold`/
`_nrc`/`_feq`/`_pctx_vin`/`_vin`/`_vin_pxok`, `lty_wfg_proj_view` (needs the metadata
condition of G4-6), `solve_proj_ctx`; `pu_cindex_uslice` at `EndLength` with
`proj_cindex_uslice_end_unfold/_fold` (an owned/unique split at `EndLength`:
`ghost_vplace_slice_split_end` in place_proj_cases.v, `lty_wf_to` at `pctx_pos K` with
`wp_meta = true` from `pctx_uend K = Some κ`); then steps (4), (5), closing.

**G4-6 (decision needed; blocks the `proj_ctx` cases of step 3).** The new `proj_ctx` cases
(`PjConstIndex k` from the end: `Kidx ty (EndLength k) inhabitant K`; `PjSubslice from to true`
with `to > 0`: `PConcatR (SliceLty ty) (PConcatL K (SliceLty ty) (EndLength to)) (ConstLength
from)`) put an `EndLength` split at the root of their sub-derivation. `proj_ctx` (printed)
reaches a sub-derivation root without metadata through `pj_field` at a non-tail field (or a
struct without unsized tail), whose type may be a slice in VerusBelt's syntactic types (not in
Rust, G4-5). There the place `pctx_plug K' (OfTy ty)` is not well-formed (`lty_wknode`:
`px_end px = true → wp_meta s = true`; `wpos_field` has `wp_meta = false` off the tail), so
`lty_wfg_proj_view` (the wf premise of `tctx_vplace_shr_change_gen` in every rule using
`proj_ctx`: `type_share_proj_instr`, `read_proj_shr_instr`, `type_read_proj_ushrblk_instr`,
`type_share_proj_ushrblk_instr`, and `proj_shr_unfold` via `pu_shr`) becomes false, and with
it those printed rules. Every other `proj_ctx` sub-derivation root has the metadata (the view
root is the referent of a shared reference; `pj_own`/`pj_uniq`/`pj_shr` are pointer steps;
elements and sub-arrays are sized). No local premise of the new constructors can exclude it.
Options:
- (R1) a metadata index: `Inductive proj_ctx_m : bool → list proj → …` with `Notation
  proj_ctx := (proj_ctx_m true)`; `pj_field` passes `u && hnilb tya && m`, the pointer steps
  `true`, the element/sub-array steps `false`, the two new constructors require `m = true`.
  The rule statements are textually unchanged; the printed inductive gets the index.
- (R2) a premise `pctx_mok K' true` (closed by `done`) on the printed rules that take a
  `proj_ctx` (a new premise of existing rules; `pctx_mok` becomes printed).
- (R3) `pj_field` gets the premise `syn_sized 𝔄 = true ∨ (u = true ∧ 𝔄la = [])` (the field
  is sized or the unsized tail; Rust's rule), closed by `done` in every existing use.
Recommendation: (R3) (smallest; true for every Rust struct), else (R1).
Not affected: the from-end case of `proj_unf` (`pu_cindex_uslice` at `EndLength`, `&mut` to a
suffix element) is guarded by `pctx_uend K = Some κ` (the referent of an unresolved unique
borrow, `wp_meta = true`).

### G4 step (3): ninth run (2026-12-11): G4-6 (R3), the `proj_ctx`/`proj_unf` cases

**Done:**
- **G4-6 (R3) (printed, approved):** `pj_field` (place_proj_base.v) has the premise
  `syn_sized 𝔄 = true ∨ (u = true ∧ 𝔄la = [])` (after its `proj_ctx` premise). `done` does not
  prove a disjunction, so the uses close it with the new tactic `solve_field_sized`
  (place_proj_rules.v: `first [left; first [done | apply _] | right; done]`): `solve_proj_ctx`
  (`ltac:(solve_field_sized)` in the `refine`), the five manual uses in
  examples/compound_box_union.v and examples/shrblk_relational.v (`[apply pj_nil|solve_field_sized]`).
- **New `proj_ctx` constructors (printed; new-constructor cases), place_proj_base.v:**
  - `pj_cindex_slice_end ty k pjs K … : 0 < k → proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjConstIndex k :: pjs) (slice_ty ty) (Kidx ty (EndLength k) inhabitant K) tyh
    (λ ks xs, g ks (xs !!! (length xs - k))) (λ ks xs y, <[length xs - k := s ks (xs !!! (length xs - k)) y]> xs)
    (λ ks xs, k ≤ length xs ∧ o ks (xs !!! (length xs - k)))` (G4-4 (a): the second elaboration of
    `PjConstIndex k`);
  - `pj_subslice_slice_end ty from to pjs K … : 0 < to → proj_ctx pjs (slice_ty ty) K tyh g s o →
    proj_ctx (PjSubslice from to true :: pjs) (slice_ty ty) (PConcatR (SliceLty ty) (PConcatL K
    (SliceLty ty) (EndLength to)) (ConstLength from)) tyh (λ ks xs, g ks (take (length xs - from - to)
    (drop from xs))) (λ ks xs y, take from xs ++ s ks (take (length xs - from - to) (drop from xs)) y ++
    drop (length xs - to) xs) (λ ks xs, from + to ≤ length xs ∧ o ks (take (length xs - from - to) (drop from xs)))`.
  - Their cases in `proj_ctx_lnend`, `proj_ctx_get`, `proj_ctx_set` (place_proj_base.v),
    `proj_ctx_fold`, `_nrc`, `_feq`, `_pctx_vin`, `_vin_pxok` (place_proj.v), `proj_ctx_uexcl`
    (place_proj_rules.v).
- `lty_wfg_proj_view` (place_proj.v, internal) takes `wp_meta s0 = true` (its callers pass the
  referent position of a shared reference; `done`); the induction is `lty_wfg_proj_view_gen`
  with `syn_sized 𝔄 = true ∨ wp_meta s0 = true` (the R3 premise of `pj_field` keeps it at a
  field: a non-sized field is the tail, whose position keeps `wp_meta`, `syn_sized_tstruct`).
- **New `proj_unf` constructor (printed), place_proj.v:** `pu_cindex_uslice_end` (as
  `pu_cindex_uslice` with `Kidx ty (EndLength k) …`, premise `0 < k`, value
  `xs !!! (length xs - k)`, bound `k ≤ length xs`): `&mut` to an element from the end of the
  whole referent of a unique borrow of a slice. Proof: `proj_cindex_uslice_end_unfold/_fold`
  (place_proj.v; `pctx_gpos_uend_meta`: the whole referent has `wp_meta`), with the new
  `ghost_vplace_slice_split_end` (premise `wp_meta (pctx_pos K) = true`) and
  `ghost_vplace_slice_join_end` (place_proj_cases.v); cases in `proj_unf_lnend`,
  `ghost_proj_unfold`, `proj_unf_get`, `proj_unf_set`, `ghost_proj_fold`.
- Tactics (place_proj_rules.v): `solve_proj_ctx_with fe`/`solve_proj_unf_with fe`
  (`solve_proj_ctx`, `solve_proj_unf` = `fe = false`; `solve_proj_ctx_end`, `solve_proj_unf_end`
  = `true`): a constant index of a slice is elaborated from the end when `fe = true` or when the
  context of the goal is already `PConcatR _ _ (EndLength _)`; `PjSubslice _ (S _) true` on a
  slice uses `pj_subslice_slice_end`.

**Build state:** `make -k -j16` of the whole tree (library and examples) succeeds (no
`Admitted`).

**Not done (next):** step (4): the share/read rules below `&` support holes on chains of right
parts only (`pctx_rtail`, place_fat.v, used by `pctx_stail` in `pctx_shr_bor_ok`), so sharing
`rest` of `[a, rest @ .., b]` (an unsized hole below a `PConcatL`) is not yet derivable. Plan:
`pctx_rtail` gets the case `@PConcatL _ 𝔄' K r px => syn_sized 𝔄' && lty_sshapeb r &&
pctx_rtail K` (a weaker predicate); new `vbytes_frz_slice_take`/`shr_view_slice_take` (as
`_drop`, the first `px_len px n` elements at the same address), their case in `shr_view_rtail`,
the `PESubL` case of `pe_wp_rtail` (pointer `(l, px_len px n)` from the parent's metadata;
`pctx_rtail_mflag` no longer holds, its use in place_proj_rules.v:579 needs the case split on
`pctx_mflag K' true`). Then step (5) (examples) and the closing as in "Next steps". Elements of
`rest` (sized holes) and the from-end elements need no step (4) (sized holes below `&`, and
`pu_cindex_uslice_end` below `&mut`).

### G4 steps (4), (5): tenth run (2026-12-11): `rest` below `&`, examples

**Step (4), done (internal; place_fat.v):**
- `pctx_rtail` has the case `@PConcatL _ _ _ 𝔄' K r px => px_end px && syn_sized 𝔄' &&
  lty_sshapeb r && pctx_rtail K` (a weaker predicate): a hole on the left part of a split at
  `EndLength` (the middle part `rest` of `[a, rest @ .., b]`, `PConcatR _ (PConcatL K _
  (EndLength to)) (ConstLength from)`). **Restriction:** only left parts at `EndLength`, not at
  `ConstLength`/`VariableLength`. With it `pctx_rtail_mflag` (`pctx_mflag K true = true`) still
  holds, so the case split at place_proj_rules.v (`type_share_shr_root_ctx_instr`, "below a fat
  referent, a place that does not need its metadata is sized") is unchanged. A left part at a
  constant or path length would reach that branch with an unsized hole and need an
  address-form share of an unsized hole below `&` (`type_share_vplace_pshr_root_addr_instr` is
  for sized holes); no projection produces such a context.
- New `vbytes_frz_slice_take`, `shr_view_slice_take` (the first `k` elements of a slice, at the
  same address; as the `_drop` lemmas); the `PConcatL` cases of `shr_view_rtail` and
  `pe_wp_rtail` (pointer `(l, px_len px n)` from the root's metadata), `pctx_rtail_slft`,
  `pctx_rtail_mflag`.
- Tactics (place_proj_rules.v): the from-end cases of `solve_proj_ctx_with`/`solve_proj_unf_with`
  close the side goals of `pj_cindex_slice_end`, `pj_subslice_slice_end`, `pu_cindex_uslice_end`
  by `solve [lia|solve_proj_side]` (the `Sized` instance goal of `pu_cindex_uslice_end` comes
  first; `[lia|…]` failed on it).

**Step (5), done: examples/slice_patterns.v** (new; `!assumptions` lines in the manifest): on
`s: &[i32]` (a root view): `read_shr_first` (`[first, ..]`, `PjConstIndex 0`), `read_shr_last`
(`[.., last]`, `PjConstIndex 1` from the end), `share_shr_last`, `share_shr_rest`
(`[_, rest @ .., _]`, `PjSubslice 1 1 true`: the step (4) case); on `b: Box<[i32]>`:
`share_box_last`, `share_box_rest` (the pointee shared and blocked as a whole); on `&mut [i32]`:
`read_uniq_last` (root `s ◁ₗ{α}`, `pu_cindex_uslice_end`), `borrow_uniq_last` (`&mut` to the
last element of a local `p: &mut [i32]`), `share_uniq_rest`. Explicit types and contexts (the
from-end context `K'` is passed to the rule, so the elaboration tactics pick the from-end
cases); `tyexact`. Not covered: a copy of an element of `Box<[T]>` (no `proj_unf` case for an
owned slice below a box: `pu_cindex_uslice[_end]` need the whole referent of a unique borrow;
`prd_shr` keeps the place type, which a share of the owned leaf changes to `ShrBlocked`).

**Re-check of `px_len px 0` in `lty_excl`/`pctx_excl`/`pctx_hoffset`:** holds. The offsets are
consumed only in the region of a union field (§G4-3 (d)); there every position has
`wp_meta = false`, and `lty_wfg` puts `EndLength` splits only at positions with `wp_meta`
(G4-5), so no `EndLength` shift occurs where offsets are read; the lemmas that equate the static
offsets with the dynamic ones (`pctx_hole_offset_hoffset`, `pctx_thin_ptr_hoffset`, pctx_xacc.v) take
`pctx_nend K`. The new examples put `EndLength` splits only at the referent of `&`, `&mut` and
the pointee of a box (`wp_meta = true`), outside union regions. The from-end `&mut` borrow
(`borrow_uniq_last`) checks `pctx_uniq_bor_ok (PUniq α Kidx … (EndLength 1) …)`, whose
`pctx_uexcl` is not in a union region.

**Generator:** `gen_interface.py` locates the second function of a mutual fixpoint
(`with pe_ptr`) and quotes each function of a mutual `Fixpoint … with …` block on its own
(`pe_addr` up to the `with`, `pe_ptr` from it).

### G4 closing (2026-12-11, tenth run)

**Interface closure check** (§Decisions, "Interface closure"): new script
`tools/interface/closure_check.py` (lists the library definitions — Definition, Fixpoint,
Inductive, Record, Class, Variant, identifier Notations; examples excluded — referenced by a
` ```coq ` block of interface.md without an entry of their own; a `sigs` signature counts as an
entry; binder names that coincide with definitions are in its `IGNORE` set). Run to a fixpoint
(7 rounds of `make interface`): 0 left. Added to the manifest, in a new subsection
"Definitions used by the statements" at the end of each of the parts 1 (Language), 2 (Types),
3 (Places): 284 `print` entries (descriptions from the doc comments of the sources, or written),
and 13 `decl` entries (header only) for the semantic interpretations, whose bodies would pull in
the whole ownership model: `vplace_own`, `val_own`, `val_cells`, `tctx_elt_interp`,
`elctx_elt_interp`, `ltype_obown`, `ltype_obownb`, `fun_own`, `uniq_ctx`, `llft_ctx`,
`llft_logicGS`, `proph_ctx`, `invctx_atomic_state` (**decision for the user:** print these too,
which adds the ~60 byte-ownership nodes of ltype.v, `bleaf`, `*_bnodeb`, `utok`, `lty_view`, …,
or keep them as `decl`). The full list is the diff of tools/interface/manifest.txt in the closing
commit (`git diff 4e7b1418 -- tools/interface/manifest.txt`). The `sigs` entries of the
"Auxiliary names" sections are signatures only, as before (not converted).
`gen_interface.py`: a `decl` of a function of a mutual fixpoint shows its header.

**Builds:** `make clean && make -j16` clean (at 4e7b1418 + manifest); after deleting the unused
items, `make -j16`, `make -j16 vos`, `make -j16 vok` clean; `make interface` and `make interface-axioms` clean (230 checked theorems, accepted axioms only: `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`); closure check 0 after the axiom run.
`tools/unused_items.py`: 7 items deleted (lpath.v `pctx_mok_mflag`, `pctx_actx_eq`,
`pctx_vexpr_shr`; place_pshr.v `wp_ptr_load_vguarded`, `wp_pctx_sptr`, `wp_pshr_open_root_at`,
`ptr_load_expr_not_val`) and the duplicate `ty_vvalid_pm_valid` of place_fat.v (the one of
pctx_acc.v is kept); `oroot_ok_pm_valid` (pctx_acc.v) has no duplicate in this tree and is used.

**Statement-level diff of interface.md against memory-model 4bd035e5** (all other changes are
line numbers, descriptions, the new closure entries above, and `lty_uok`/`lty_uniq_bor_ok`,
`pe_addr`/`pe_ptr` now quoted as separate items of their mutual blocks):
- the G1/G2/G7 items of §"Builds and interface (closing, after B2)" (unchanged since);
- **changed printed definitions (G4, approved D4 (a)/G4-3/G4-5/G4-6/O4/O5):** `plen` (new
  constructor `EndLength (k: nat)`); `px_len` (takes the length `n` of the split list;
  `EndLength k` gives `n - k`), `px_ok`, `px_cnt`, `px_expr` (`EndLength` cases); every use of
  `px_len px` as `px_len px (length xs)`: `pctx_get`, `pctx_bget`, `pctx_bset`,
  `pctx_hole_offset`, `lty_vin`, `lty_resolve_concat`; the path-length rules state
  `px_len (VariableLength pi) 0`: `tctx_vplace_shr_split_path`, `tctx_vplace_shr_join_path`,
  `type_vplace_slice_split_path_instr`, `type_vplace_asslice_split_path_instr`, `proj_idx_ok`;
  `pe_addr`/`pe_ptr` (mutual; an `EndLength` split reads the parent's pointer);
  `wpos` (field `wp_meta`), `lty_wfg` (the `ConcatLty` metadata condition, `ShrBlocked` via
  `wpos_blk`); `drop_boxes` (`#☠` at an `EndLength` split), `lty_mfreeb` (`negb (px_end px)`),
  `lty_crleaf` (`slty_crleaf` concat case: premise `px_end px = false`, O5);
  `proj_ctx` (`pj_field` premise `syn_sized 𝔄 = true ∨ (u = true ∧ 𝔄la = [])`, R3; new
  constructors `pj_cindex_slice_end`, `pj_subslice_slice_end`), `proj_unf` (new constructor
  `pu_cindex_uslice_end`); `pctx_rtail` (new case `@PConcatL _ _ _ 𝔄' K r px => px_end px &&
  syn_sized 𝔄' && lty_sshapeb r && pctx_rtail K`, this run);
- **renamed premise class** (approved): `PctxNoExcl` → `PctxNoExclBlockedUnderUnion` in
  `tctx_incl_oplace_sumany_elim`, `tctx_oplace_sum_sumany`, `tctx_oplace_sumany_map`,
  `tctx_oplace_sumany_sum`, `type_case_vplace_sumany_deep`, `type_sum_sumany_vplace_instr`,
  `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`, `unblock_tctx_oplace_sumany`;
- **new rules:** `tctx_vplace_shr_split_end`, `tctx_vplace_shr_join_end`;
- **new `!assumptions`:** the nine `examples.slice_patterns.*` (§G4 steps (4), (5)).
No other existing rule statement changed.

## G2: resolved `&mut` referents and views

**Still applicable.** `res_upers` still had its premise, `prfn_bfree`, `prfn_bfree_struct`,
`pctx_rfn_den_change` and `lty_vcl_rfn` existed, `lty_vcl` admits only `OfTy`, `ShrBlocked` and
non-union structs, `vcleaf_box` needs a sized pointee. Plan: exact-bytes.md §9.5 items 1–4
(U-c, the approved shape #3 of exact-bytes §3.2.8), then `lty_vcl (OwnPtrLty _ lt')` with
`syn_sized` and `lty_vcl lt'`, `vcleaf_sum` and an `lty_vcl` sum case, the pointer guard of
`view_own` at `prfn_pmeta r'` (S-h), and union cases on the counting design (`prfn_sval` is exact
at unions since P3/D17).

### U-c: done

`unblock_tctx_oplace_res` (place_res_ops.v) writes the final bytes of the unblocked leaf
(approved shape #3 of exact-bytes §3.2.8, as `unblock_tctx_oplace`): its third conjunct is now

```coq
x'.1.2 = pctx_set K x.1.2 (uniq_bor_set_current y
  (pctx_wset K2 (uniq_bor_current y) (pctx_get K2 (uniq_bor_current y'))
    (PlaceGhostB (pctx_get K2 (uniq_bor_current y))
      (blk_lookup x.2 (pctx_path K2 (false :: pctx_path K []))) π)))
```

(was `∃ fb, x'.1.2 = pctx_set K x.1.2 (uniq_bor_set_current y (pctx_bset K2 (pctx_set K2 …) 0
fb))`); the other conjuncts are unchanged. Then `res_upers (Some false)` (ltype.v) is the
observation `⟨π, (π (uniq_prvar (prfn_wit r') ξi)).1 = prfn_den r' π⟩` without the premise
`⌜prfn_bfree r'⌝`. Internals:
- `view_own` (ltype.v) keeps `⌜length bs = syn_vbsize (prfn_wit r')⌝` (the bytes recorded in the
  box have the size of its pointee); its producer `share_view_own` (place_res_view.v) has it
  from the byte tree of the box (`ltype_bown_len`, through the new `bor_pure_extract`), the
  closers of `view_pctx_acc` keep it.
- New pure lemmas (place_res_ops.v): `bover_unblock`, `uchunks_unblock` (the box bytes and the
  union chunks when the final bytes of a ghost leaf are written and its mask is gone);
  `pctx_dfits` (the facts of the regions below the root: valid ranges and separate union masks
  of the pointees, the size of the box bytes, the shape of the union chunks);
  `pctx_rfn_bmask_unblock` (from `prfn_bmask_plug`); `pctx_rfn_den_unblock` (item 1 of §9.5:
  the denotation of the referent is unchanged by the unblock with the final bytes written);
  `pctx_rfn_ext` (masks, denotation and metadata of `pctx_rfn K x ζm q r` depend only on those of
  `r`; replaces `pctx_rfn_den_change`). `view_pctx_dfits_pure` gives `pctx_dfits` from a view
  (item 2); the invariance of the view (item 3) is the existing closer of `view_pctx_acc`.
- Deleted: `prfn_bfree`, `prfn_bfree_inl`, `prfn_bfree_struct` (bytes_layout.v),
  `prfn_bfree_arr_split`, `pctx_rfn_den_change`, `pctx_bset_bfree` (place_res_ops.v); the third
  conjunct of `lty_vcl_rfn` (lty_wf.v). `res_upers_false_change`, `res_upers_hole_change` and
  `hole_res_ok` (place_res_case.v, internal) take the equality of the masks instead of that of
  `prfn_bfree`. `res_bnode_cpd_share` and `uniq_nval_res_cpd` use the observation directly.
- Example `union_res_view.unblock_read_type`: spec unchanged, its proof destructs the exact
  relation.

### U-b: done (boxes and enums)

Printed definitions widened (pure extensions; every place admitted before is admitted, the
rules that use them get weaker premises):
- `lty_vcl` (lty_wf.v, printed through `lty_shrinb`): new cases
  `OwnPtrLty _ lt' => syn_sized 𝔅 ∧ lty_vcl lt'` and `SumLty _ _ _ lt' => lty_vcl lt'`. So a
  resolved `&mut` whose referent is a struct containing an unfolded box (sized pointee) or an
  enum at a variant is exactly shareable (`lty_shrinb`, `ResUniqLty` case).
- `lty_vcleaf` (place_res_ops.v, manifest): new constructor
  `vcleaf_sum EL tyl i lt : syn_nozcell (𝔄l !!ₗ i) → lty_vcleaf _ lt → lty_vcleaf _ (SumLty EL tyl i lt)`;
  `uvcleafs_some` gets the premise `lty_vknown lt` (a union field must have known bytes in its
  view, which an enum has not: `lty_vknown (SumLty …) = false`). This premise held for every
  field admitted before (the old `vcleaf_facts_gen` derived it), so the predicate only grows.
- `lty_rlft` (place_res_ops.v, manifest): `SumLty _ _ _ lt => lty_rlft lt` (was `static`). No
  place admitted before by its users (`lty_vcleaf`, `lty_crleaf`, `lty_vcl`, `lty_vslft` at
  compound nodes) had an enum outside a `ShrBlocked` node, where `lty_rlft` stops.

Internals:
- `vcleaf_facts_gen` loses its `lty_vknown` conjuncts (only the union one stays, now from the
  premise); `crleaf_vknown_gen` (new) gives them for `lty_crleaf` (used by `crleaf_vcleaf_gen`).
- `vcleaf_view_gen`: the sum case (`shr_view_sum`, the rest guard at `κ ⊓ lty_rlft lt`,
  `prfn_bmask_sum`); new `view_sum_prfn_sum`.
- `lty_vcl_vcleaf` (place_share_comp.v): box and sum cases.
- `lty_vcl_rfn` (lty_wf.v) deleted: at an enum the refinement of a value of another variant is
  `prfn_dummy`, so `prfn_sval (lty_rfn lt x ζm q) x` does not hold for all `x`. Replaced by
  `lty_vcl_view_sval` (place_share_comp.v): the view of the referent at `lty_rfn lt y` gives
  `prfn_sval (lty_rfn lt y ζm q) y` (the view of an enum at another variant is `False`).
  `res_bnode_cpd_share` takes the witness from `lty_rfn_wit` and the shared value from the view.
- Example `compound_share.share_whole_resuniq_cpd_box`: `&*x` for `x: Box<S4>`,
  `S4 { m: &mut S3, x: i32 }`, `S3 { b: Box<(i32, i32)>, n: i32 }`, with `*( *x.m).b` unfolded,
  its second field shared at `β` and `x.m` resolved: shared as a whole at `α ⊑ β`. (Uses `apply`
  like its neighbours: `tyapply` of `type_share_place_comp_instr` fails on the spec.) Manifest:
  `!assumptions` line. `union_copy_read.v`: the new premise of `uvcleafs_some` (`vm_compute`).

### S-h

**Part 1: done.** `view_own` (ltype.v, internal) keeps the guard of the pointer cell at the
metadata of the refinement of the pointee, `ptr_vgrd (@[κ]) (g+1) l l' (prfn_pmeta r')`
(was `∃ pm, ⌜pm_kind pm = syn_kind 𝔅⌝ ∗ ptr_vgrd … pm`). Producer `share_view_own`
(place_res_view.v) has it from `ptr_vcell_grd_view` directly; the closers of `view_pctx_acc`
(place_res_ops.v) keep it by `pctx_rfn_pmeta_change` (and `pctx_rfn_bset` for the byte write);
the pointer guards on the path (`pctx_sguards`) get `∃ pm` back by `syn_kind_pmeta`; the box
case of `vcleaf_view_gen` rewrites it to the sized metadata (`prfn_pmeta_syn_sized`). No
printed statement changes.

**Part 2: done.** New constructor of the printed inductive `lty_vcleaf` (place_res_ops.v; a
weaker predicate):

```coq
| vcleaf_sbox {𝔄} n (lt: lty (sliceₛ 𝔄)) :
    syn_nozcell 𝔄 → slty_vcleaf _ lt → lty_vcleaf _ (OwnPtrLty n lt)
```

So the view of a resolved `&mut` referent with an unfolded `Box<[T]>` whose slice place is
an array/split of elements without zero-sized cells gives its shared view (the compound share
in a view, `pctx_vcsleaf`). Internals:
- Moved from place_share_comp.v to a new section `slice_view` of place_res_ops.v (before the
  `vcleaf` section; place_res_ops.v now imports `slice_ty lty_wf`): `vbytes_grd_slice_of_elems`,
  `shr_view_slice_of_slice_view`, `lty_sshape_fold_gen` (no longer `Local`), `lty_sshape_fold`,
  `lty_box_rfn_pmeta`, `lty_rfn_sval_pmeta`, `node_view_box_pointee`.
- `vcleaf_facts_gen`: the case as the sized box. `vcleaf_view_gen`: the case of `vcleaf_sbox`:
  the guard of the box at `prfn_pmeta (lty_rfn lt y0 …) = syn_pmeta y0` (`lty_rfn_pmeta`,
  `lty_sshape_pmok`), `oroot_ok` at `y0` (`oroot_ok_pmeta`), the slice IH at `m + 1`, then
  `node_view_box_pointee` (the shared view of the slice from the views of its elements, at
  the alignment and the length of `oroot_ok`) and the box's sharing as in the sized case.
- `lty_vcl` (printed through `lty_shrinb`) is not extended to slice pointees: its users
  (`lty_vcl_view_sval`, `res_bnode_cpd_share`) need a sized referent at each box; a slice case
  would need a slice version of `lty_vcl_view_sval`. (Possible follow-up.)
- Example `compound_view.share_view_whole_sbox`: `&*p` for the resolved `p: &mut S`,
  `S { b: Box<[i32]>, n: i32 }`, with `*( *p).b` unfolded as
  `ConcatLty (ArrayLty 1 (ShrBlocked (OfTy i32t) β)) (ArrayLty 1 (OfTy i32t)) (ConstLength 1)`:
  shared as a whole at `α ⊑ β, κ`. Manifest: `!assumptions` line; the `lty_vcleaf` description
  mentions `vcleaf_sbox`.

### Union cases: done

`lty_vcl` (lty_wf.v, printed through `lty_shrinb`) gets the case

```coq
| UnionLty _ _ lts => foldr and True (hcmap (λ 𝔅 ol, match ol with
    | Some lt' => syn_nocell 𝔅 ∧ lty_vknown lt' ∧ lty_vcl lt'
    | None => True end) lts)
```

(a pure extension: a resolved `&mut` whose referent contains an unfolded union whose valid
fields have no cells and known bytes is exactly shareable, `lty_shrinb` at `ResUniqLty`).
`lty_vcl_vcleaf` (place_share_comp.v): the union case (`vcleaf_union`, `uvcleafs_some` from the
three conjuncts and `lty_shrinb`). `lty_vcl_view_sval`: the union case, from the views of the
valid fields (`upat_p_eq` at the pattern of the refinement) by `prfn_sval_union_entries`. The
`lty_ind'` intro patterns of the two lemmas name the union case `𝔄l UL tyl lts IH`. No example
of its own (the share of a resolved `&mut` with a union inside, as `share_whole_resuniq_cpd_box`
with a union field, would exercise it).

## G7: union reinterpret reads

**Done, as the validation (V) of unions.md §6 item 1 (union-counting.md D12), not as a read
rule.** A read of field `j` after a write of field `i` is (V) at `j`, then (U) at the valid
fields, the generic read of the leaf of `j`, and (F): no new read machinery. New (place_union.v):

```coq
Definition uvalid_at {UL 𝔄l} (y: ~~(unionₛ UL 𝔄l)) (j: fin (length 𝔄l)) (z: ~~(𝔄l !!ₗ j)) : Prop :=
  is_Some (syn_fval (𝔄:=unionₛ UL 𝔄l) (y.1, pset y.2 j (Some z))).

Lemma type_union_validate_leaf_vplace_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
  NoCell (𝔄l !!ₗ j) → (∀ z d g tid, ⊢ (tyl +!! j).(ty_gho_own) z d g tid) →
  lctx_lft_alive E L (pctx_alft K) →
  typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
    (λ post '-[x], λ mask π, (∃ z, uvalid_at (pctx_get K x.1) j z) ∧
      ∀ z, uvalid_at (pctx_get K x.1) j z →
        post -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j (Some z)), x.2)] mask π).
```

and its own-rooted instance `type_union_validate_leaf_oplace_instr`. Notes:
- `uvalid_at`: the union value with entry `j` at `z` is a valid value, i.e. the bytes of the
  chunks at the range of `j` decode to the value of `z` (`union_val`/`uentry_okb`); there is no
  separate `ufield_ok` definition in the code.
- The spec has the existence `∃ z, uvalid_at …` as a precondition (the plan's `∀ y, ufield_ok j
  cs y → post y` alone would be unsound: if the bytes do not decode, MiniRust's read is
  undefined, and the rule could not produce a value). The ghost conversion
  (`vplace_conv_union_leaf_validate`, relation `uvalid_rel j`: entry `j` at a valid value, or
  no change if there is none) picks `z` by `Classical_Prop.classic` (accepted axiom; place_union.v
  now imports `Classical_Prop`).
- The field type has no ghost ownership (premise `∀ z d g tid, ⊢ ty_gho_own …`: integers,
  structs of integers); "plain" in the sense of unions.md §6.
- The bytes stay (`bytes_frz_union_set`, `syn_fval_union_pset_some`: the fancy value of a union
  does not depend on a cell-free entry once both values are valid); the ghost ownership of the
  union gets that of the new entry (`union_ty_own_laterN_set`); in `Uniq` mode the body of the
  borrow is switched to the new value, as (IL).
- Example `union.transmute_type`: `u.a = x; let v = u.b; drop(u); v` for `u: Box<U>`,
  `U { a: u32, b: [u8; 4] }`; spec: for the written bytes `fb` of `x`,
  `(∃ z, uvalid_at y 1 z) ∧ ∀ z, uvalid_at y 1 z → post z` at the written union value `y`.
  Manifest: `check` line after (IL), `print uvalid_at`, `!assumptions` line.

## B7, B2

**B7: done.** `wp_vplace_racc_ores` (place_read.v) is deleted: the read access of a resolved
leaf in `Owned` mode is `wp_vplace_racc_noshr` at `pctx_uend K = None` (`pctx_uend_dead`) on
every owned path, not only in the contents of an opened node (the `pctx_owned K` split of
`wp_vplace_racc` is gone). No public change.

**B2: done.** The 3 × 3 share grid had, per row (`noshr`, `uend`, `fat`), a rule for a
shared-blocked leaf and one for a reserved-blocked leaf with the same statement up to the
leaf. They are merged into one rule per row (place_fat.v, section "Sharing a blocked leaf
again"):

```coq
Lemma type_share_vplace_noshr_blk {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) (ty: type 𝔅) β α :
  lt = ShrBlocked (OfTy ty) β ∨ (∃ α', lt = RsvBlocked ty α' β) →
  pctx_uend K = None → lctx_lft_incl E L α β →
  lctx_lft_alive E L (pctx_alft K) →
  share_wp_b false E L p K α lt ty lt 0.
```

and `type_share_vplace_uend_blk` (premise `pctx_uend K = Some κ`, conclusion
`share_wp E L p K α lt ty lt 0`), `type_share_vplace_fat_blk` (premises `pctx_ltail K = true`,
`syn_kind 𝔅 = MKLen`). Each proof runs the access, the address/pointer WP and the suffix (the
shared reference from `shr_view β ty y dh gh tid lK`, `shr_bor_gho_of_view`,
`shr_view_lft_mono`) once; only the destructuring of the hole and the call of the closer are per
case, inside one `iAssert` that returns the view, the half token and the closed place. Deleted:
`type_share_vplace_{noshr,uend}_shrblk` (place_share.v), `type_share_vplace_fat_shrblk`,
`type_share_vplace_{noshr,uend,fat}_rsvblk` (place_fat.v). The dispatcher `share_place_wp` uses
the merged rules (`[left|..]`, `[right; eexists|..]`). None of the six was in the report: no
public change.

## Decisions

- **Interface entries for `PctxNoExclBlockedUnderUnion` (user request, 2026-12-10, relayed by the coordinator):**
  `print PctxNoExclBlockedUnderUnion` (with the `Hint Extern 0 (PctxNoExclBlockedUnderUnion _ _) => exact I` in its description),
  `print pctx_xseen`, `print lty_excl`, `print union_excl` added to the "Side conditions" section
  of tools/interface/manifest.txt (02129d18; no proof changes). New printed definitions in the
  statement-level diff.
- **Rename (user request, 2026-12-10, relayed by the coordinator):** the class `PctxNoExcl` is
  `PctxNoExclBlockedUnderUnion` (field `pctx_no_excl_blocked_under_union`, lemmas
  `pctx_no_excl_blocked_under_union_elem/_hcmap/_one`, section `no_excl_blocked_under_union`),
  everywhere (library, manifest entry and rule descriptions; older handovers keep the old name).
  The printed premises of the `sumany` rules change by this rename only.
- **Interface closure (user requirement, 2026-12-10, relayed by the coordinator):** "The
  interface doc needs to have the definitions so the human reading it can know what is proved."
  In the G4 closing step: a script lists the definitions/classes/fixpoints referenced
  (transitively) by printed items of interface.md and not printed themselves; each gets a
  `print` entry with a short description in the fitting manifest section (or is a `decl` with
  the laws users rely on, as `lty_res`), and the list is recorded here.
- **G4 user decisions (approved by the user directly, 2026-12-09; supersede G4-1/G4-2 below):**
  `proj` stays exactly as it is, matching Rust's projection kinds (no `PjSubsliceLen`, no path
  in projections); instead `plen` gains a new length kind (D4 (a), e.g. `EndLength to`: the split
  point `len − to` from the slice's runtime length). Scope: full generality — the whole
  `[a, rest @ .., b]` pattern, with the left-part analogue below shared references (not
  suffix-only). G4 is done after G2, G7 and B2 on this branch.
- **G4-3 / G4-4 user decisions (approved by the user directly, 2026-12-10):** G4-4 → (a): keep
  `PjConstIndex k` unchanged and add a second (from-end) elaboration case. G4-3: `&mut` to suffix
  elements must be supported (not option (b)); plan (d): `lty_excl` at an `EndLength` split uses
  the statically known length (pass `AsSliceLty`'s `n` down; arbitrary where no length is known),
  justified by: every consumer of `lty_excl` is inside the region of an unfolded union (no pointer
  step), where union fields are sized so any slice place there comes from `AsSliceLty n` of an
  array. Check that claim first; if it fails, fall back to (a) (value-dependent offsets).
- **G4-5 user decision (approved by the user directly, 2026-12-10):** option (d) — a
  well-formedness condition: an `EndLength` split is well-formed (`lty_wfg`) only at positions
  with metadata (below a pointer to the slice / at the fat position), so no `K` of a typed place
  puts an `EndLength` split at a thin position; the only printed change is the new
  constructor's case in `lty_wfg`; no existing rule premise changes. First check that the stuck
  case is excluded wherever `lty_wf` is available; if not, fall back to (a) (`PctxMetaOk K`) and
  report before adding premises to existing rules.
- **G4-5 printed changes accepted (approved by the user directly, 2026-12-10):** the `wpos`
  field `wp_meta: bool` and the position functions that set it (`wpos_top`, `wpos_child`,
  `wpos_slice`, `wpos_shr`, `wpos_res`, `wpos_uniq`, `wpos_open`, new `wpos_blk`, `wpos_own`/
  `wpos_field` written out), `lty_wfg`'s `ShrBlocked` case via `wpos_blk`, the `ConcatLty` case of
  `lty_uknode` (`px_end px = true → wp_meta s = true`), and `lty_vknown`'s `ConcatLty` case
  (`negb (px_end px) && …`).
- **G4-6 user decision (approved by the user directly, 2026-12-11):** (R3) — `pj_field` gets the
  premise `syn_sized 𝔄 = true ∨ (u = true ∧ 𝔄la = [])` (only the tail field may be unsized). User:
  "It's fine to have `Sized` constraints wherever Rust does."
- **G4-1 (superseded by the user decision above).** How the `usize` path of D4 (b) enters the projections:
  (a) a new constructor `PjSubsliceLen (from: nat) (q: path)` of `proj` (the printed inductive
  gets a constructor; `PjSubslice` unchanged); (b) a path-valued `to` in `PjSubslice` (a shape
  change of `proj` and of the array cases). Recommendation: (a).
- **G4-2 (superseded by the user decision above).** The middle part of `[a, rest @ .., b]` is a left part of a split
  with a path length, below a right part. Accept the extra cost (a left-part analogue of
  `pctx_rtail` with its view split and pointer computation, about 1.5–2.5 days instead of
  1–1.5), or restrict stage C to `[.., last]`-style patterns that need only the right part
  (`PjConstIndex` from the end through a right part at `q`, no middle part).

## Builds and interface (closing, after B2; df0d42ac + this report)

`make clean && make -j16` clean (at df0d42ac, B2); `make interface` and `make interface-axioms`
clean (221 checked theorems, accepted axioms only: `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`); `tools/unused_items.py`: 0 items.
(Earlier, after M-b' and B7: 4 items made unused by B7 deleted, `pctx_obgownb_valid_gen`,
`pctx_own_valid_gen`, `vroot_bframe_valid_gen`, `pctx_obgownx_valid_gen`.)

Statement-level diff of design_docs/interface.md against memory-model 4bd035e5 (all other
changes are source line numbers, descriptions and the header):
- **new** `type_sum_sumany_oplace_instr` (M-b), statement in §G1.
- **new** `type_sum_sumany_vplace_skips_instr` (M-b'), statement in §G1.
- **new printed definition** `lty_vnrc` (lpath.v, unchanged; now printed because the new rule
  uses it).
- **new** `type_union_validate_leaf_vplace_instr` (G7) and the printed definition `uvalid_at`,
  statements in §G7.
- **changed printed definitions (weaker predicates / pure extensions):**
  - `lty_vcleaf` (U-b, S-h): new constructors
    `vcleaf_sum {𝔄l} (EL: enum_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (lt: lty (𝔄l !!ₗ i)) :
    syn_nozcell (𝔄l !!ₗ i) → lty_vcleaf _ lt → lty_vcleaf _ (SumLty EL tyl i lt)` and
    `vcleaf_sbox {𝔄} n (lt: lty (sliceₛ 𝔄)) : syn_nozcell 𝔄 → slty_vcleaf _ lt → lty_vcleaf _ (OwnPtrLty n lt)`;
    `uvcleafs_some` gets the premise `lty_vknown lt` (it held for every field admitted before).
  - `lty_rlft` (U-b): `| OwnPtrLty _ lt | SumLty _ _ _ lt | ArrayLty _ lt | AsSliceLty _ _ lt => lty_rlft lt`
    (the `SumLty` case was `static`).
  - `lty_vcl` (U-b, union cases; not printed itself, used by the printed `lty_shrinb`): cases
    `OwnPtrLty`, `SumLty`, `UnionLty` (§U-b, §Union cases).
- **new** `!assumptions` entries: `examples.elaborated_drop_cell.drop_C_type` (D-b),
  `examples.sum_any.borrow_skip_join_type` (M-b), `examples.sum_any_uniq.join_skip_uniq_type`
  (M-b'), `examples.compound_share.share_whole_resuniq_cpd_box` (U-b),
  `examples.compound_view.share_view_whole_sbox` (S-h), `examples.union.transmute_type` (G7).
- No existing rule statement changed (`type_sum_sumany_vplace_instr` keeps its statement; U-c's
  `unblock_tctx_oplace_res`, `res_upers`, `view_own` and B2's six share rules are not in the
  report).

## EndLength follow-ups (2026-12-13, branch `endlength-followups`)

From `main` (b269db4f). The queued items of "Next steps" item 2: the restrictions O4/O5 of the
new constructor (§G4 step (2): seventh run), the `pctx_rtail` restriction (§G4 steps (4), (5)),
and the copy of an element of `Box<[T]>` by a projection. Examples in
examples/slice_patterns.v, each with an `!assumptions` line.

**1. O4 lifted** (8c5903f2): `wpos_res` (lty_wf.v, printed) has `wp_meta = true`, so an
`EndLength` split is well-formed in the top region of a resolved `&mut` referent. No pointer
forms are needed: the referent of a resolved borrow is sized or a leaf (`wp_res`), and below a
sized root every split that needs metadata is below an `AsSliceLty n` (`PAsSlice` gives the
metadata, `pctx_mok_sized`), so `pctx_mok_res_of_wfg` (internal) still gives
`pctx_mok K2 false` from the wf. The internal premises `pctx_mok K false` of `wp_view_racc`,
`wp_view_sacc`, `wp_view_case_*` stay (their callers derive them as before). Example:
`read_res_last` (`[.., last]` read in the view of a resolved `&mut [i32; 3]` split at
`EndLength 1`) with the wf lemma `res_last_wf`.

**2. O5 lifted** (3a7c1693): `scrleaf_concat` (place_res_ops.v, printed) has no premise
`px_end px = false`. `lty_vknown` (internal) at `ConcatLty l r px` is
`(negb (px_end px) || bool_decide (lty_excl r = [])) && …`: the static offsets of
`lty_excl r` are shifted by `px_len px 0`, which is right unless the split is at `EndLength`,
and a right part without exclusive bytes has no offsets to shift (`share_view` concat case,
place_res_view.v). The read leaves have no exclusive bytes (`crleaf_excl_gen`, from
`lty_shrinb_excl`, both moved before `crleaf_vknown_gen`). `lty_vknown_plug_eq`/`_imp` take
`pctx_nend K` (their caller is in the region of a union field, which has it). The extra `done`s
of examples/compound_slice.v are gone. Example: `read_res_whole` (a resolved `&mut [i32; 3]`
split into two arrays at `EndLength 1`, read as a whole) with `res_split_wf`.

**3. `pctx_rtail` generalised** (b38f9616): the `PConcatL` case of `pctx_rtail` (place_fat.v,
printed) has no `px_end px` conjunct: the left part of a split at any length. `pe_wp_rtail` and
`shr_view_rtail` were already general. `pctx_rtail_mflag` no longer holds and is deleted; the
branch of `type_share_shr_root_ctx_instr` (internal) that needs it takes the premise
`pctx_rtail K' = true → pctx_mflag K' true = true`, which the projections satisfy
(`proj_ctx_rtail_mflag`, place_proj_rules.v: their rtail holes are right parts and left parts
at `EndLength`). Example: `share_shr_left` (`&(*s)[..2]` below `&` after a split at
`ConstLength 2`, `type_share_place_instr`).

**4. `Box<[T]>` element copy** (4bd17fe6): new `proj_unf` constructors (place_proj.v,
printed) `pu_index_oslice` (runtime index) and `pu_cindex_oslice` (constant index) at the
slice pointee of a root box (`POwn m PHole`), with their cases in `ghost_proj_unfold`,
`ghost_proj_fold` and `solve_proj_unf`. The pointee is unfolded by
`ghost_unfold_oroot_slice`/`ghost_fold_oroot_slice` (place_fat.v), from the new
`vplace_ghost_oroot_fhole` (a `fhole_conv true` conversion at the whole pointee of a root box;
`vplace_ghost_oplace_fhole` needs a hole that is not a slice, and its conversion does not get
the alignment of the pointee, which the fold of a slice needs). Example: `read_box_index`
(`(*b)[i]` for `b: Box<[i32]>`, `type_read_proj_instr`).

**Statement diff of interface.md against origin/main** (b269db4f; besides line numbers):
- `wpos_res`: `wp_meta` is `true` (was `false`; `lty_wfg` admits more places);
- `slty_crleaf`, constructor `scrleaf_concat`: the premise `px_end px = false` is deleted;
- `pctx_rtail`, `PConcatL` case: `syn_sized 𝔄' && lty_sshapeb r && pctx_rtail K` (the conjunct
  `px_end px` is deleted);
- `lty_vknown` (a closure entry), `ConcatLty` case: `(negb (px_end px) || bool_decide (lty_excl r
  = [])) && …` (true at more places; it is only required, by `uvcleafs_some` and `lty_vcl`);
- `proj_unf`: new constructors `pu_index_oslice`, `pu_cindex_oslice`;
- new `!assumptions`: `examples.slice_patterns.read_res_last`, `read_res_whole`,
  `share_shr_left`, `read_box_index`.
No other printed statement changed.

**Checks:** `make clean && make -j16` clean (no `Admitted`); `make -j16 vos`, `make -j16 vok` clean
(nothing left to do after the `.vo` build); `make interface` without warnings; `make
interface-axioms`: 247 checked theorems, accepted axioms only (`functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`); `tools/unused_items.py`: 0 items;
`tools/interface/closure_check.py`: 0 missing; no private paths or names in the tree.

**Remaining:** a from-end index of the pointee of a box (`pu_cindex_oslice_end`, as
`pu_cindex_uslice_end`) and the pointee of a box below other owned steps (the new constructors
are at a root box only); the pointer forms of the view reads (not needed for item 1, see
above).

## Next steps

1. G4 is done (§G4 steps (4), (5): tenth run; §G4 closing). The branch is ready for review
   and the merge into memory-model (not merged): decide on the `decl` entries of the closure
   (§G4 closing).
2. Done on branch `endlength-followups` (§EndLength follow-ups, not merged): O4/O5 lifted, the
   `pctx_rtail` restriction lifted, the copy of an element of `Box<[T]>` by a projection; its
   "Remaining" items are optional.
3. (optional) `lty_vcl` with slice pointees (§S-h part 2), an example of the `lty_vcl` union
   case (a resolved `&mut` with a union inside, shared as a whole).
4. (optional) D-c (plan in §G1).
