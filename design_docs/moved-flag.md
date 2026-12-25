# Hidden validity flag on moved-out leaves (`MovedF`)

Branch `moved-flag` (from `memory-model` at b5f5505e). Paths are relative to
`src/lambda_verus/typing/` unless stated otherwise. Handover: `design_docs/moved-flag-handover.md`.

## 1. Goal

The case rule on an enum at any variant, `type_case_oplace_sumany` (place_sum_any.v), needs
`sumany_discr EL lts := ∀ j, discr_rest EL 𝔄l j ∨ lty_ofty (lts +!! j) = true`: on a niche
layout the discriminant can only be read when the payload is an intact leaf. A moved-out leaf
(`moved_leaf`, ltype.v) owns arbitrary bytes (`pad_cell`), so the reads of the discriminator in
the payload are not known to be defined. Rust moves do not change memory: the bytes left by a
move are the bytes of a valid value.

## 2. Approved plan (summary)

- `pb_reads_ok p bs := ∀ offset it lo hi, pb_read p offset it = Some (lo, hi) →
  ∃ z, bytes_reader bs offset it = Some z ∧ lo ≤ z < hi`. It is what `enum_reads_def` /
  `enum_rest_discr` (bytes_layout.v) consume; it follows from decoding
  (`mty_pbytes_sound`, `pb_read_sound`, `syn_pbytes_le_mty`), composes through `PBTuple`, and is
  trivial for descriptions without reads (`PBAny`, `PBEnum`).
- `MovedF (v: bool) (ty: type 𝔅)`, `Notation Moved ty := (MovedF true ty)`. `MovedF true`
  leaves carry `⌜pb_reads_ok (syn_pbytes 𝔅) bs⌝` for their memory bytes; `MovedF false` is the
  old leaf. Only R1 (`type_unfold_{v,o}place_union_moved_instr`) produces `MovedF false`; R4 and
  `pctx_wty_moved` are generalised over `v`.
- Moves and memcpy moves expose the decode fact of `gcont_open`.
- Forget: post `MovedF (lty_vb lt) (lty_fold lt)`, `lty_vb` false only at a top-level
  `MovedF false`.
- Droppable borrows: the moved-out disjunct of `udrop_body` keeps the fact; `drop_lender`
  returns it; `unblock_tctx_oplace_drop` yields `Moved`.
- Case rule: `sumany_discr` weakens to `∀ j, discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j)`,
  through a non-destructive "peek" lemma on forgettable places; `edt_ok_enum_any` follows.

## 3. Finding: the plan is not consistent as stated (open decision)

`lty_forget` (lty_forget.v) is `True` at every moved-out leaf, and it must stay `True` at
`MovedF false` for the generalised `pctx_wty_moved`: `pctx_wty_moved` is proved by the
constructor `pctx_wty_keep (lt) : lty_forget lt → pctx_wty K lt (lty_fold lt) K (pctx_set K)`
(place_write.v), and writing into the field left by R1 (examples union.v, union_cells.v) is
exactly `pctx_wty_moved` at `v = false`.

With `lty_forget (MovedF false _) = True`:

1. The weakened case premise `discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j)` is **unsound**: the
   component `lts +!! j` may be `MovedF false ty`, or a struct with a `MovedF false` field, whose
   bytes are arbitrary; the discriminator may then read a niche and give another variant.
2. A non-recursive `lty_vb` ("false only at a top-level `MovedF false`") is unsound for the
   forget post: forgetting `StructLty L +[MovedF false ty; …]` would give `MovedF true`.
   `lty_vb` has to look through struct fields and opened nodes (unions, sums, pointers: `true`;
   their descriptions have no reads in the moved-out bytes, or the bytes are pointers).
3. The elaborated drop (`edrop_stmt`, elaborated_drop.v) ends a dead part `lt`
   (`edt_ok_dead : lty_forget lt → …`) as `Moved (lty_fold lt)` through the forget rule. With the
   forget post `MovedF (lty_vb lt) _`, this needs `lty_vb lt = true`, which `lty_forget lt` does
   not give.

`MovedF false` leaves only ever occur directly below a `UnionFieldLty` (R1), but nothing in the
place types (well-formedness positions do not know about union parents) records it.

### Options

**(A) recursive `lty_vb`, keep `lty_forget`.** `lty_vb`: `MovedF v _ ↦ v`, struct ↦ conjunction
of the fields, opened node ↦ its contents, everything else `true`.
- forget post `MovedF (lty_vb lt) (lty_fold lt)` (approved shape; reduces to `Moved` on concrete
  places);
- case premise `discr_rest EL 𝔄l j ∨ (lty_forget (lts +!! j) ∧ lty_vb (lts +!! j) = true)`
  (not the approved text);
- `edt_ok_dead` gains `lty_vb lt = true` (public inductive changed), or `edrop_stmt` ends dead
  parts as `MovedF (lty_vb lt)` (drop statements changed, against the plan).

**(B) `lty_forget` excludes weak leaves outside union fields; writes use a weaker predicate.**
- `lty_forget (MovedF v _) := v = true`; the union case becomes
  `lty_sized lt' ∧ lty_forgetw lt'` with
  `lty_forgetw lt := match lt with MovedF _ _ => True | _ => lty_forget lt end`
  (a union field may be a weak leaf: the union's description has no reads);
- `pctx_wty_keep` / `pctx_wty_retype` / `lty_wold_fg` take `lty_forgetw lt` (a write only needs
  the bytes of the old contents, not their validity);
- then `lty_forget lt` implies valid reads, and: the forget rule keeps its statement
  (`Moved (lty_fold lt)`, no `lty_vb` at all), the case premise is exactly the approved
  `discr_rest ∨ lty_forget`, `edt_ok_dead` and the drop statements are unchanged;
- loss: a `MovedF false` leaf cannot be forgotten (`type_forget_place_instr`), nor a struct with
  such a field be overwritten as a whole; neither is constructible today.

On places without `MovedF false` (all places before this change), the new `lty_forget` and
`lty_forgetw` coincide with the old `lty_forget`.

**Recommendation: (B).** It keeps every approved statement text (and the forget rule unchanged),
and encodes the invariant "weak moved-out leaves only in union fields" in the one predicate that
all consumers use. Its public changes are the definition of `lty_forget` (two cases), the new
`lty_forgetw`, and the premise of `pctx_wty_keep`/`pctx_wty_retype` (`lty_forgetw`, weaker for
leaves, equal elsewhere).

Status: implementation stopped before S1 for this decision.

## 4. Evaluation of option (C): an internal validity flag of the interpretation

Request (user, via the coordinator): no `MovedF` constructor. `Moved ty` stays one constructor.
The interpretations take a boolean `inv` ("the bytes of this position must satisfy the byte
invariant"); `moved_leaf`/`moved_bleaf` at `inv = true` carry `pb_reads_ok (syn_pbytes 𝔄) bs`.
Read-only evaluation at e9032aae (no build).

### 4.1 Where `inv` is set

The positional flag `v` (fat position) is a precedent. It is threaded through
`ltype_own_ogcp (o c v)` (ltype.v:2601), `ltype_obown (o c v)` (ltype.v:2806), the frames
`pctx_ogown (o v)` (lpath.v:2298) and `pctx_obgown (o v)` (pctx_tree.v:71), and `hole_bown (o v)`
(pctx_acc.v:1208). The flag of the hole is computed by `pctx_hfat K v` (lpath.v:2391), and the
plug laws `ltype_obown_gplug_close/_open` (pctx_tree.v:207, :394) are stated with
`pctx_hfat K v`. `inv` would follow the same pattern, with `pctx_hinv K i`:

| step | `inv` of the child | why |
|---|---|---|
| `PSum` / `SumLty` payload, `SumAnyLty` components | `true` | the discriminator may read the payload |
| `PUnion` / `UnionFieldLty` field | `false` | a union has no reads (`PBAny`); R1's field is legitimately invalid |
| `GPField` / struct fields, `POpened`, slices (`ArrayLty`, `ConcatLty`, `AsSliceLty`, `AsArrayLty`, `PElem`, …), `ShrBlocked` contents | inherited | `PBTuple`: reads land in fields/elements |
| `POwn`/`OwnPtrLty`, `PUniq`/`UniqLty`, `PShr`/`ShrLty`, `PResUniq`/`ResUniqLty` pointees | `false` (reset) | the pointee is not in the bytes of the enum; the pointer bytes themselves are a valid pointer leaf at the parent's `inv` |
| root (`vroot_own`, `tctx_elt_interp`, `p ◁ₗ lt`) | `false` | |

Only the `Owned` branches of `Moved` and `DropBlocked` read `inv`. `Moved` is `False` in `Uniq`
mode and in views, so `lty_view` (86 uses, 8 files) needs no parameter.

### 4.2 Size of the change (item 1)

These counts are over `typing/*.v` (outside `examples/`):

- Occurrences of the interpretations: `ltype_obown` 475, `ltype_own_ogcp` 125, `ltype_own` 75,
  `hole_bown` 103, `vroot_own` 74, `ltype_bown`/`ltype_own_gcp`/`ltype_own_cp` 54, in 29 files.
  That is about 730 call sites, the same order as the earlier ~700 estimate for a position flag.
  None are in `examples/`.
- Definitions whose body uses them: 63. These include the frame and hole definitions; the
  closers `pctx_gcloser`, `pctx_vbcloser_gen`, `pctx_vbccloser`; the accessor results
  `pctx_gacc_res`, `pctx_uacc_res`, `pctx_vbacc_res_gen`; the conversion judgments `hole_bconv`
  (place_own.v:205), `hole_wconv` (place_union.v:489), `opened_conv` (place_opened.v:419),
  `vhole_conv`, `vplace_conv*`, `fhole_conv`, `uniq_hole_conv`, `lty_res`, `vroot_res`; and the
  `bown_obs` statements (`bown_obs_stmt` … `bown_exact_stmt`), `fgw_stmt`, `lty_wold_fg`,
  `share_*_stmt`.
- Lemma statements that mention them: about 261. The largest files are ltype.v (45),
  pctx_acc.v (40), bown_obs.v (16), pctx_tree.v (16), place_slice.v (12) and place_read.v (11).
- Inductions over `lty_ind'` (71, 55 of them with intro patterns): the patterns do not change,
  since there is no new constructor. Their `Moved` cases see one more pure conjunct. Their
  generalisation lists (`induction … in v, m, … |- *`) need `inv` wherever the children change
  it (sum, union, pointer cases).
- Most lemmas can be generic in `inv` without proof changes: every node except
  `Moved`/`DropBlocked` ignores it. The `v`-literal statements show how many sites are fixed
  today: obown's flag is `false` in 177, `true` in 61, a variable in about 100. With `inv`, each
  such statement either gets a new variable (most of them: anything reachable from a hole under
  a `PSum`) or stays at `false` (pointees of pointers, the bodies of unique borrows at their
  root, views). Restricting a lemma to `inv = false` is safe only where the position is known to
  be a reset point. Otherwise it forces a later generalisation chain, which is the main risk.

### 4.3 Accessors, plug laws, closers (item 2)

- The frame does not depend on the bytes of the hole. `pctx_ogown`'s `PSum` step
  (lpath.v:2316) keeps only `enum_rest` and the frame below. So the split hole/frame needs
  no side condition: `ltype_obown … (pctx_hfat K v) (pctx_hinv K i) lt … ∗ pctx_obgown o v i K … ⊢
  ltype_obown … v i (pctx_plug K lt) …`. This is the same statement shape as today with one
  argument more.
- The union special case (`union_bnode` holding `urest_ok`/`ufield_ok` about the child's
  bytes) is the opposite situation: there the node constrains the child's bytes. Here the
  constraint lives in the leaf, so whoever puts a `Moved` leaf at a hole must provide the fact
  when `pctx_hinv K i = true`.
- Changes to the closers' statements: the new hole is `hole_bown o v (pctx_hinv K i) lt' …`.
  The move closer of `wp_vplace_macc` (place_own.v:666) takes
  `⌜if pctx_hinv K false then pb_reads_ok (syn_pbytes 𝔅) bs else True⌝`. The other accessors
  (`pctx_acc*`, `bmask_plug`, `bown_obs`, `pctx_retype`) carry the argument through.
  `pctx_retype` needs `pctx_hinv (pctx_retype K _) = pctx_hinv K`, because retyping keeps the
  constructors.

### 4.4 Public statements (item 3)

- Typing rules about `p ◁ₗ lt` keep their text, because the root is at `inv = false`. R1 yields
  an ordinary `Moved` (at `inv = false` under the union). R4, `pctx_wty_moved`, the forget rule
  (`Moved (lty_fold lt)`, no `lty_vb`), `lty_forget`, `pctx_wty_keep` and `edt_ok` are
  unchanged. The case premise is exactly `discr_rest ∨ lty_forget (lts +!! j)`. The 5 example
  sites in union.v/union_cells.v are unchanged. No example mentions an interpretation.
- Public items that quote an interpretation gain the argument, quantified as `∀ inv` or at
  `pctx_hinv K false`. Printed in interface.md: `fhole_conv`, `lty_res` (field `lty_res_upd`),
  `vroot_res`, `tctx_oplace_change_fhole`. Referenced: `hole_bconv`, `hole_wconv`,
  `opened_conv`, `vplace_conv*`. These are semantic premises, proved by the library's instances.
  No new premise appears for users.
- Rules that place a `Moved` (or `DropBlocked`, which unblocks to `Moved`) at a hole with
  `inv = true` must provide the fact:
  - moves and memcpy moves: from the decode fact of `gcont_open`;
  - forget: `ltype_own_fg` at `inv` yields the fact (S3, case by case; consistent by
    construction, since the `Moved` leaves inside the forgotten place are at `inv = true` unless
    below a union or pointer, where no reads look at them);
  - drop unblock: S4 as planned, with `udrop_body` and `drop_lender` keeping the fact, because
    the borrow does not know the position.
- Rules that consume `Moved` (writes, `tctx_oplace_moved_uninit`, R4, drop) need nothing.
- I found no rule that relocates a `Moved` leaf from an `inv = false` position to an
  `inv = true` one. The constructors only change in place, and `SumLty`⇄`SumAnyLty` are both
  `true`. An enum below a union field gets `true` again at its `PSum`.

### 4.5 Other interactions (item 4)

- Exact bytes and pins: the fact is about the memory `bs` of a moved-out leaf, not its byte tree
  (`bt_leaf fbs`, the witness). Masks, pins, `bown_obs` and `hole_cond` are unchanged.
- Views and `ShrBlocked`: `Moved` is `False` in views. `ShrBlocked` inherits `inv`, and its
  well-formedness keeps `Moved` out.
- Uniq mode: `Moved` is `False` there, and `cpd_own` bodies start at a reset (`false`). Moves
  inside opened nodes below `&uniq` get the fact from the decode.
- `DropBlocked`: the lender returns memory with the fact (S4). `type_borrow_droppable_box_instr`
  needs the thin-box pointer lemma only because the box node may be at `inv = true`; the pointee
  of a box is `false`.
- elaborated_drop: `EVariant` payloads are at `true`. Dead parts are forgotten with the fact.
  Statements are unchanged.

### 4.6 Comparison and recommendation (item 5)

| | MovedF (approved) | (B) MovedF + `lty_forget` strict | (C) internal `inv` |
|---|---|---|---|
| constructor change | `MovedF v`, notation `Moved` | same | none |
| inductions to touch | 71 (`lty_ind'` patterns) + ~25 fixpoints | same | 0 patterns; ~71 `Moved` cases see one conjunct; IH generalisation over `inv` |
| interpretation threading | none | none | ~63 defs, ~261 statements, ~730 sites, 29 files |
| typing-rule statements | R1 post, R4/`pctx_wty_moved` over `v`, forget post, 5 examples, + case-premise or `edt_ok` change (unsound otherwise, §3) | R1 post, R4/`pctx_wty_moved`, 5 examples; `lty_forget` (2 cases), new `lty_forgetw`, `pctx_wty_keep/_retype` premise | none |
| semantic judgments (`fhole_conv`, `lty_res`, `hole_*conv`, …) | unchanged | unchanged | one more argument |
| case premise | needs `∧ lty_vb` | `discr_rest ∨ lty_forget` | `discr_rest ∨ lty_forget` |
| expressiveness | weak leaves anywhere (unsound without fix) | weak leaves only directly in union fields; cannot forget a `MovedF false` | any `Moved` under unions/pointers; forget everywhere |
| S2–S5 | as planned | as planned | as planned, simpler (no `lty_vb`, no weak variants) |
| extra effort over (B) | — | — | +4–6 days of threading (most of it mechanical), several 15–47 min build cycles |
| risk | — | low | medium: lemmas fixed at a literal later needed at `true` (generalisation chains); one more argument in big fixpoints (`cbn`/`Qed` time) |

Estimated total: (B) ~8–10 days; (C) ~12–15 days.

Recommendation: (C) is the cleaner model. The invariant is stated where it holds, no public
typing rule changes, and examples stay untouched. Its cost is mechanical threading of the same
kind as the existing fat flag `v`. If the extra 4–6 days are acceptable, I recommend (C).
Otherwise I recommend (B), which is sound, cheap, and changes only `lty_forget` and the
premises of the write constructors. A low-risk way into (C) is to add `inv` first everywhere as
a variable (no literal `false` except at the reset points in §4.1), so that no generalisation
chain arises.

## 5. Implementation of option (C)

Approved by the user (2026-12-03), replacing the MovedF plan. As implemented:

- **The flag.** `ltype_own_ogcp (o c v iv)` and `ltype_obown (o c v iv)` (ltype.v). Children:
  `true` below `SumLty` and `SumAnyLty` payloads (both modes); `false` below `UnionFieldLty`
  fields, pointer pointees (`OwnPtrLty`, `UniqLty` bodies) and in the bodies of `Uniq`-mode
  compound places (whole referents); inherited by struct fields, slice parts and elements,
  `AsSlice`/`AsArray`, opened and shared-blocked contents. Only `Moved` reads it:
  `moved_leaf iv` / `moved_bleaf iv` carry `moved_rd iv 𝔄 bs := if iv then pb_reads_ok
  (syn_pbytes 𝔄) bs else True`. `DropBlocked` does not depend on the flag: its lender always
  gives back memory valid at the reads ([mem_cellv]).
- **Laws.** `ltype_own_iv_false`/`ltype_bown_iv_false` (weakening to `false`, used by
  consumers such as resolution, `lty_resolve_sumany`, and the overwrite), `ltype_own_uniq_iv`
  (Uniq mode ignores it). `pctx_hinv K iv` (lpath.v), `pctx_hinv_retype`, `pctx_uend_hinv`
  (the whole referent of a unique borrow is at `false`). Frames `pctx_ogown`, `pctx_obgown`,
  `fields_*own` and `hole_bown` take the flag.
- **Semantic judgments** (approved: they gain the argument). Quantified `∀ iv`: `hole_bconv`,
  `hole_wconv`, `opened_conv`, `fhole_conv`, `lty_res_upd`, `pctx_gacc_stmt`, and the internal
  statements `owned_bytes_unblock`/`slice_bytes_unblock`/`fat_bytes_unblock`/
  `owned0_unblock_fold`, `bown_*_stmt`, `fgw_stmt`, `share_view(_f)stmt`, `shrin_share_stmt`,
  `cunblk_bown_gen`. At the hole of their context (`pctx_hinv K false`): `vplace_usconv`,
  `vplace_uconv`, `vplace_conv_pre`, `vplace_sconv`, `vplace_conv_r`, `vplace_conv_gen`,
  `vhole_conv`, `pctx_vbcloser_gen`, `pctx_vbccloser`; `uniq_hole_conv` at `false`;
  `lty_wold_fg` has `∃ iv`. Lemmas whose premise is a hole conversion quantify it over the flag
  (`vplace_conv_same`, `vplace_conv_shrblk_unfold/_fold`, `vhole_conv_asslice/_concats`,
  `share_view_fstmt_sized`, `share_view_leaf_sized`). `ltype_vown` and `ltype_own` (roots) stay
  at `false`. The resolution statements (`lty_sresolve`, `lty_fresolve`, `lty_rslv`, …) are
  unchanged.
- **S2.** `wp_gcont_load_move`, `wp_gcont_c_memcopy` give the decode fact,
  `wp_bytes_own_move`/`wp_bytes_frz_memcopy` the reads fact (`pb_reads_ok_decode`); the move
  closer of `wp_vplace_macc` takes it.
- **S3.** `mem_rd iv 𝔄 l`, `fg_out iv 𝔄 l` (lty_forget.v): `ltype_own_fg_open` at the flag,
  by cases (leaves by their decoded bytes, pointers by their pointer bytes, structs by
  composition, `bytes_fields_pad_sl`, enums and unions trivially, `pb_reads_ok_enum`/`_union`).
- **S4.** `udrop_body` keeps `pb_reads_ok` in its moved-out disjunct; `drop_lender α 𝔄 l` returns
  `mem_cellv 𝔄 l`; `mem_cellv_forget`; `mem_cellv_box_kind` for the box borrow
  (`box_ty (uninit …)` vs `own_ty m t`: thin boxes of pointees of the same kind).
  `unblock_tctx_oplace_drop` yields `Moved ty` at any flag.
- **S5.** `ltype_obown_peek` (place_sum_any.v; `gfbytes_fields_pad` for structs): a forgettable
  place at its byte tree gives fancy bytes of its size, valid at its reads at the flag `true`,
  and itself back. `sumany_discr EL lts := ∀ j, discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j)`;
  `wp_get_discr_oplace_sum` reads the discriminant from the rest of the bytes and the peeked
  payload. `edt_ok_enum_any` uses it unchanged.
- **Example.** `examples/niche_moved.v`: `Option<Box<i32>>` at `null_niche_layout`; one path moves
  the box out of `Some`; the paths join with an enum at any variant whose `Some` payload is
  `Moved`; its elaborated drop reads the discriminant (a niche read in the moved-out payload)
  through `edt_ok_enum_any` with the `lty_forget` disjunct. Deviation: a box payload rather than
  `(Box<i32>, Box<i32>)` (a two-field niche layout over abstract pointer sizes needs its own
  `el_wf` proof; the moved-out payload is the box holding the niche either way).
