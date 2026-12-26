# Fold and unfold rules at any position, including below shared references

Status: **implemented on `shr-fold` (see `design_docs/shr-fold-handover.md`; the nested-box positions by option (a2) there); decisions 1–12 decided as recommended.** Written against `main` at `9fe47f8e`.

The user's request (2026-12-25), about `type_change_vplace_shr_ctx_instr`
(`typing/place_proj_cases.v`, used by `box_shr_tail_split` in `typing/examples/shr_fat.v`):
"I would rather keep rules like this internal (since they rely on Iris interpretations to
apply). Instead I'd like the fold and unfold rules to apply without `PctxNoShr` premises."

Short answer:

- Every fold, unfold, split, join and view-conversion rule on place types can be stated at
  any context `K` with `PctxVRoot K`. Its premises stay syntactic. Below a shared reference
  the rule is a change of the view, and the proof sends it to the existing internal view
  change (§3).
- The run-time length of a split comes in as the context element `pi ◁ᵥ int_ty usize`, as
  in today's owned and unique-borrow split rules. The bounds stay a precondition in the
  specification. The internal proof uses the `_ctx` view change, whose Iris premises it
  discharges itself (§3.4).
- After that, the rules whose premises quantify over Iris interpretations or over view
  facts (`tctx_interp`, `lty_vin`, `ltype_obown`, fancy updates) can leave the printed
  interface (§1, §4).
- The restriction stays for the rules that change the value at the hole (union
  invalidation and validation, writes), for the rules of `SumAnyLty` (not allowed in views),
  and for the conversions inside a shared-blocked node (§2.3).

---

## 1. Audit: printed rules with semantic premises

The audit covers every `@check`/`@print` lemma of `tools/interface/manifest.txt` (as printed in
`design_docs/interface.md`) and every printed definition used as a premise. It looks for
premises that mention Iris-level interpretations or semantic predicates: `tctx_interp`,
`ltype_obown`/`ltype_obownb`, `ty_gho_own`, `-∗`/`⊢` between interpretations, `⧖`, fancy
updates, and pure facts about views quantified over values (`∀ y, lty_vin lt y → …`). These
are told apart from syntactic premises, the kind `solve_typing` or computation discharges:
`lctx_lft_alive`, `lty_wf_to`, `lty_fold` equalities, receipt counts, and pure conditions on
refinements in the specification.

### 1.1 (i) Make internal: syntactic rules cover their uses

| Rule (file) | Semantic premise | Uses outside its own file | Covered by |
|---|---|---|---|
| `type_change_vplace_shr_ctx_instr` (`place_proj_cases.v`) | `∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝`; `R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f`; `∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y` | `shr_fat.v` `box_shr_tail_split` | the generalized tstruct, tail and slice rules (§2, §5.1) |
| `type_change_vplace_shr_gen_instr` (`slice_uniq_place.v`) | `∀ y, lty_vin lt y → P y → lty_vin lt' y` | `shr_fat.v` `box_shr_tail_index`; `slice_field.v` `get_g`; `place_union.v` (the proofs of `type_unfold_vplace_shr_union_instr` and `type_fold_vplace_shr_union_instr`) | the generalized slice, tstruct and union rules (§5.2, §5.3); the union rules get their proofs from the internal lemma |
| `tctx_vplace_shr_change_gen` (`place_slice.v`) | the same three as `_ctx_instr`, at a root `ShrLty` | only in `place_slice.v`, for the printed root view rules (`tctx_vplace_shr_split_path`, `_join_path`, …) | those root rules, which are syntactic and stay printed |
| `tctx_oplace_change_fhole` (`place_fat.v`) | `∀ y …, ltype_obown … lt … ={⊤}=∗ ∃ tπ', ⌜hole_keep …⌝ ∗ ltype_obown … lt' …` | only in `place_fat.v`, for `tctx_unfold_oplace_tstruct`, `tctx_fold_oplace_tstruct`, `tctx_oplace_tstruct_tail_to_slice`, `tctx_oplace_tstruct_slice_to_tail` | those four printed rules. It can become internal now, independently of the rest |

### 1.2 (ii) Need a syntactic replacement first

| Rule | Semantic premise | Uses | Replacement |
|---|---|---|---|
| `type_change_vplace_own_fat_instr` (`place_fat.v`), with the printed definitions `fhole_conv` and `fhole_ok` | `fhole_conv (pctx_holeb K2) lt lt'`: an entailment between `ltype_obown` interpretations | `box_conv.v` (8 uses, always with one of the instances `fhole_conv_slice_unfold`/`_fold`, `fhole_conv_tstruct_unfold`/`_fold`, `fhole_conv_tail_to_slice`/`fhole_conv_slice_to_tail`) | the six instances as printed rules at the pointee of a nested box below unique borrows. These are the generalized slice, tstruct and tail rules of §2.2, whose position predicate `pctx_fhole` (§3.3) includes that position. Then the rule, `fhole_conv` and `fhole_ok` become internal |
| `type_change_opened_vplace_instr` (`place_opened.v`), with the declared `opened_conv` | `opened_conv lt lt'`: an `Owned`-mode fancy-update entailment between `ltype_obownb` interpretations | `opened.v` `retype_moved` (instance `opened_conv_moved`) | `type_opened_retype_moved_instr`: `OpenedLty (Moved ty) ty0 κo κl` → `OpenedLty (Moved ty') ty0 κo κl` for `ty ty': type 𝔅`, with the other premises of today's rule (`pctx_uend K = None`, `pctx_hnsl K`, liveness, `lty_wf_to`). The general rule and `opened_conv` become internal |
| `type_transmute_instr` (`minirust_ops.v`) | `∀ y d tid, ⊢ ty2.(ty_gho_own) y d d tid` | `minirust_ops.v` (the int/bool/pointer transmutes, which are printed) | a class `GhostTrivial ty` (the ownership predicate holds of every value), with instances for `int_ty`, `bool_ty`, `ptr_ty`, `unit_ty`. It is not a place-type premise, but it is an Iris premise in a printed rule |
| `type_union_validate_leaf_vplace_instr` (`place_union.v`) | `∀ z d g tid, ⊢ (tyl +!! j).(ty_gho_own) z d g tid` | `place_union.v` (its owned-place form) | the same class, at the field type |

### 1.3 (iii) Fine as they are

- **Program rules whose premises are typing judgments.** These are `type_let`, `type_seq`,
  `type_newlft`, `type_endlft`, `type_endlft_gen`, `typed_body_cctx_mono`, `type_cont_val`,
  `type_cont_norec_multi`, `type_cont_multi`, `type_cont_val_multi`,
  `typed_body_llctx_permut`, `type_eternalize`, `type_jump_ctx`, `type_if_val`,
  `type_abort`, `type_call`, `type_call_unwind`, `type_fn`, `type_arg_local`,
  `type_letcall_place`, `type_letcall_ptr`, `type_letcall_dyn_shr`, `type_letcall_dyn_uniq`,
  `type_sumany_vplace_elim`, `typed_body_dflag_new`, `type_if_dflag`, `type_if_dflag_known`,
  `type_if_maybe_moved`, the `type_case_*` rules (`_vplace_deep`, `_vplace_sumany_deep`,
  `_vplace_sum_deep`, `_vplace_pshr`, `_vplace_res_view`, `_vplace_res_view_sumany`,
  `_oplace_res_view`, `_oplace_res_view_sumany`, `_oplace_res`), and `type_elaborated_drop`,
  `_flags` and `_known`.
  Their `-∗`/`⊢` premises are `typed_body` judgments of the continuations (the iProp-valued
  judgment of the type system itself, as in RustBelt), not interpretations of contexts.
- **`typed_body_path_closed`.** Its `TCtx_sem 𝔄 p Φ` is a context element of any semantic
  predicate. The rule is structural (it adds `Closed [] p`), and the predicate is not
  inspected.
- **Laws.** `own_ty_fbytes_ok` (a property of the ownership of `own_ty`) and
  `lty_sagree_shrin` (a law of the printed `lty_sagree`) are facts about printed
  definitions, not typing rules.
- **Semantic judgments with syntactic instance lemmas.** These are `lctx_lft_alive`,
  `lctx_lft_incl`, `elctx_sat`, `resolve`, `resolve_keep` (premise of `lty_res_ofty`),
  `lty_res`/`vroot_res` (premises of `type_resolve_place_instr`/`type_resolve_vroot_instr`),
  `unblock_tctx` and `resolve_unblock_tctx`. They are defined semantically, as in RustBelt,
  and used through printed per-type instance lemmas. The type-constructor classes `Unsize`,
  `TypeContractive`, `TypeLftMorphism`, `Copy`, `Send`, `Sync` are likewise discharged per
  instance.
- **`tctx_shr_to_view`.** Its premises are syntactic (receipts, `lty_wf_to`). `lty_vin lt
  x.2` appears only as a precondition in its specification: a pure condition on the
  refinement, given by a printed, computable fixpoint. Decision 11 asks whether to replace it
  with per-shape rules anyway.

`lty_vin` is a pure fixpoint, but it describes the meaning of a view. As a premise
quantified over values (`∀ y, lty_vin lt y → …`), it is what makes
`type_change_vplace_shr_gen_instr` and its relatives "semantic". As a precondition at the
current value, inside a specification, it is acceptable (`tctx_shr_to_view`).

---

## 2. Fold and unfold rules with `PctxNoShr`, and what replaces them below `&shr`

### 2.1 Why the rules need `PctxNoShr K`

All the fold and unfold rules are instances of `vplace_ghost_change` /
`type_change_vplace_instr` (`place_puniq.v`) or of `vplace_ghost_change_gen`
(`place_slice_uniq.v`), at a `vplace_conv K κx lt lt' f`. The proof opens the place at the
hole of `K` with the accesses of `pctx_acc.v`: in `Owned` mode below owned pointers and
unique borrows, and in `Uniq` mode at the whole referent of the innermost borrow. It then
converts the ownership of the hole (`hole_bown … lt (pctx_kind K (Owned 0) x) …`). The
obligations of the conversion are:

- the ownership of the hole and its bytes (`hole_bown`, the byte trees of `ltype_obownb`,
  the masks and the bytes recorded in boxes, `hole_keep`);
- the refinement and the blocking map: `lty_rfn lt' y' ζm (pctx_vpath K)` against
  `lty_rfn lt …`, the reservations (`prfn_rsv`), and the prophecy metadata;
- the receipts `⧗(lty_vnrc …)`, which must not grow
  (`∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm`);
- the blocked lifetimes of the new place type (`lty_blk_ok E L K lt lt'`), and for
  `ShrBlocked` nodes the inheritance;
- the well-formedness at an owned position (`lty_wf_to (pctx_pos K)`), including `lty_uok`
  for the compound body at the whole referent of a borrow. That is why the tstruct and slice
  unfolds at a unique-borrow referent need `is_Some (pctx_uend K)` and switch the body
  (`cpd_unfold_uniq`, `cpd_rebody`).

The accesses of `pctx_acc.v` are defined only for paths without a view step. A `PShr`
(or `PResUniq`) step means that the hole is inside a `ShrLty` (or `ResUniqLty`) leaf. The
access stops at that leaf ("phase 1" of `place_pshr.v`), and what is below it is not owned.
It is the shared view: the guards of the bytes and `ty_shr` of the folded type, which are
persistent, together with the view facts `lty_vin`. So `PctxNoShr K` is the domain of the
proof method, not a restriction that soundness requires.

Below a shared reference the interpretation of the root leaf `ShrLty lt κ` is the leaf of
`&shr{κ} (lty_fold lt)` together with `lty_vin lt` of the referent
(`tctx_change_vplace_shr`, `place_pshr.v`). A change of `lt` to `lt'` is therefore sound
when:

- (V1) `lty_fold lt' = lty_fold lt`. The leaf is unchanged, and the referent is frozen.
- (V2) `lty_vin lt y ∧ P y → lty_vin lt' y`, where `P` is the precondition of the rule (and
  any pure facts it takes from consumed context elements).
- (V3) `lty_wf_to (pctx_pos (PShr κ K2)) lt lt'`, at a view position: `wpos_shr`,
  `wp_view = true`. The position of the hole does not depend on the part of `K` above the
  shared reference (`lty_wfg_shr_change`).
- (V4) The receipts do not grow. `ShrLty` passes the receipt count through; nothing below it
  is blocked, so for all the rules of §2.2 the counts are equal.

There is no ownership, no blocking map entry, no `ShrBlocked` inheritance and no receipt
payment below the view. The value does not change: the conversion relation is `(=)`. This
is exactly `type_change_vplace_shr_instr` (internal) and its `_gen`/`_ctx` forms.

### 2.2 The rules, their replacement today, and the generalization

"Today below `&shr`" names what a proof uses now when the hole is below a shared reference.
In every case that is a view change whose premises are (V1)–(V4) stated semantically.
"Generalized" is the proposed statement: the same rule with `PctxNoShr K` dropped (the rest
of the statement unchanged unless noted), proved by the dispatch of §3.

**Boxes, references, structs, arrays, enums**

| Rule (and its fold/converse) | Today below `&shr` | Generalized | View obligations |
|---|---|---|---|
| `type_unfold_vplace_struct_instr` / `type_fold_vplace_struct_instr` | `type_change_vplace_shr_gen_instr` (`P := True`) or the internal `type_change_vplace_shr_instr` / `tctx_change_vplace_shr` (`tstruct.v`, `pcell_borrows.v`, `pcell_tail.v`) | yes, unchanged | `lty_vin` of a struct of `OfTy` leaves is `True` |
| `type_unfold_vplace_uniq_instr` / `type_fold_vplace_uniq_instr` | the internal `type_change_vplace_shr_instr` (`function.v`, `place_pshr.v`, `untested_paths.v`) | yes; the fold's specification `∀ d g idx, post (… uniq_bor_set_meta …)` is used at the current metadata (§3.5) | `lty_vin (UniqLty lt κ) x = lty_vin lt (uniq_bor_current x)` |
| `type_unfold_vplace_own_any_instr` / `type_fold_vplace_own_any_instr` | `tctx_change_vplace_shr` at the root (`shr_fat.v` `get_box_slice`, `slice.v`, `dyn.v`) | yes, with the premise `syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin` kept | `lty_vin (OwnPtrLty n lt) x = lty_vin lt x.2` |
| `type_unfold_vplace_shr_instr` / `type_fold_vplace_shr_instr` (`&shr &shr T`) | the internal view change | yes | `lty_vin (ShrLty lt κ) x = lty_vin lt x.2` |
| `type_unfold_vplace_array_instr` / `type_fold_vplace_array_instr` | the internal view change | yes | the fields of `OfTy` leaves: `True` |
| `type_fold_vplace_sum_deep_instr` | the internal view change | yes | `OfTy` target: `True` |

The unfold of an enum is case analysis, not a ghost step. Below `&shr` it is
`type_case_vplace_pshr`, which is printed and syntactic and has the split form
`K1[ShrLty (K2[_]) κ]`. Unifying it with `type_case_vplace_deep` is decision 10.

**Slices, arrays as slices, splits** (§8 of `layout-meta-and-slices.md`)

| Rule (and its variants) | Today below `&shr` | Generalized |
|---|---|---|
| `type_unfold_vplace_asslice_instr` / `type_fold_vplace_asslice_instr` | the internal view change | yes |
| `type_vplace_asslice_split_path_instr`, `_split_const_`, `_join_path_`, `_join_const_`, `_subslice_to_array_`, `_array_to_subslice_`, `type_vplace_asslice_subslice_to_asarray_instr`, `_asarray_to_subslice_` | at the root: `tctx_vplace_shr_split_path`, `_const`, `_end`, `_join_*`, `_subslice_to_array`, `_array_to_subslice` (printed, syntactic); below a root pointer: `type_change_vplace_shr_gen_instr` (constants) or `type_change_vplace_shr_ctx_instr` (paths) | yes (§3.4 for the paths) |
| `type_vplace_slice_split_path_instr` and its five variants (`pctx_hnsl K`, `pctx_concats Ks`) | as above (`slice_field.v` `get_g`, `shr_fat.v`) | yes. `pctx_hnsl` is `True` at and below a `PShr` step (its `PShr` case), so its premise costs nothing in a view |
| `type_unfold_vplace_uniq_slice_instr` / `type_fold_vplace_uniq_slice_instr` (`pctx_uend K = Some κ`) | `tctx_vplace_shr_ofty_to_slice` / `_slice_to_ofty` at the root (`wp_res … = false`); nested: the internal view change (`slice_index.v`) | yes, as one rule pair `type_vplace_ofty_to_slice_instr` / `type_vplace_slice_to_ofty_instr` with the position premise `pctx_fhole K` (§3.3) in place of `pctx_uend K = Some κ` |
| `EndLength` splits | at the root only (`tctx_vplace_shr_split_end`, `_join_end`, `pctx_concats K`). In owned places they are not stated with a context `K` | the generalized forms need `px_end px = true → wp_meta s = true` (`lty_wknode`); at a view position `wp_meta` holds at the root of the view and along tail paths. Stated with the same `pctx_fhole K` |

**Structs with an unsized tail** (G-b of `nested-box-slice-places.md`)

| Rule | Today below `&shr` | Generalized |
|---|---|---|
| `type_unfold_vplace_tstruct_instr` / `type_fold_vplace_tstruct_instr` (`is_Some (pctx_uend K)`) | `tctx_change_vplace_shr` (`tstruct.v`, `tstruct_fat.v`, `pcell_tail.v`), `type_change_vplace_shr_ctx_instr` (`shr_fat.v`) | yes, with `pctx_fhole K` in place of `is_Some (pctx_uend K)` |
| `type_uniq_tstruct_tail_to_slice_instr` / `_slice_to_tail_instr` (`is_Some (pctx_uend K)`, `pat_blk_lfts … = []`) | as above | yes, with `pctx_fhole K`; `pat_blk_lfts … = []` kept (true by computation for the shapes used) |
| the owned-root `tctx_*_oplace_*` forms (`PctxOwnedPath K`, `pctx_hfat K true`) | not applicable (owned roots) | stay as the program-free forms at owned roots |
| `type_change_vplace_own_fat_instr` (semantic) | — | replaced by the six specific rules above at `pctx_fhole K`, which includes the pointee of a nested box below unique borrows (§1.2) |

**Unions**

| Rule | Today below `&shr` | Generalized |
|---|---|---|
| `type_unfold_vplace_union_instr` (`uapart`, precondition `upat_p (pctx_get K x.1).2 = vm`) | `tctx_unfold_vplace_shr_union` (root) and `type_unfold_vplace_shr_union_instr` (below a root pointer), printed and syntactic, with the weaker precondition "the fields of `vm` are valid" | yes. Its precondition implies the view one, and `uapart` is not needed in a view but is harmless. The two shared rules stay as the view form with the weaker precondition (decision 5) |
| `type_fold_vplace_union_instr` | `tctx_fold_vplace_shr_union`, `type_fold_vplace_shr_union_instr` | yes; the two shared forms become redundant (decision 5) |

**Boxes below `&shr`** have no printed rule of their own today: `get_box_slice` and `slice.v`
use the internal root `tctx_change_vplace_shr` (`OfTy (own_ty 0 (slice_ty i32t))` to
`OwnPtrLty 0 (SliceLty i32t)`). The generalized `type_unfold_vplace_own_any_instr`, followed by
the generalized `type_vplace_ofty_to_slice_instr` at `pctx_fhole` (the whole pointee of a box
in a view), gives the same two steps.

### 2.3 Rules that keep the restriction

- **Value-changing rules.** These are `type_union_invalidate_vplace_instr`,
  `_invalidate_leaf_`, `_invalidate_node_`, `_invalidate_cell_`, `_invalidate_leaf_cell_`,
  `type_union_validate_leaf_vplace_instr`, `type_write_union_field_instr`, and
  `type_write_union_empty_instr`. They set an entry of the union value (`pset … None`, or a
  written field). Below a shared reference the referent is frozen: the view must keep the
  value, so they have no view form. (A view does not record which fields are invalid:
  "invalidating" a field in a view is just forgetting it, which the generalized fold already
  does.) They keep `PctxNoShr K`.
- **`SumAnyLty` rules.** These are `type_sum_sumany_vplace_instr`, `_skips_`,
  `type_sumany_sum_vplace_instr`, `type_sumany_vplace_elim`, and
  `type_fold_vplace_sumany_instr`. `SumAnyLty` is not well formed in a view (`lty_wfg`:
  `wp_view s = false`; `lty_vin = False`), so their inputs never occur below `&shr`. Dropping
  the premise would make them true but vacuous below `&shr`. They keep `PctxNoShr K`
  (decision 7).
- **Conversions inside a shared-blocked node.** These are `type_shrblk_fold_struct_instr`,
  `_unfold_struct_`, `_fold_array_`, and `_unfold_array_`. They work in `Owned` mode below no
  unique borrow (`pctx_uend K = None`), where a `ShrBlocked` node converts its contents under
  the inheritance. A view needs no `ShrBlocked`: the generalized fold/unfold applies to the
  contents directly. They keep `PctxNoShr K`.
- The non-fold rules with `PctxNoShr` (write, memcpy, borrow, reserve, activate, open/close,
  the compound share, unblock, the projection write and borrow) need owned or uniquely
  borrowed memory and stay as they are.

---

## 3. The design

### 3.1 One dispatch lemma

A decomposition of a context at its first view step, in `Prop`, in the style of the existing
`pctx_sbox_split` (`place_fat.v`):

```coq
Lemma pctx_view_cases {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
  pctx_no_shr K ∨
  (∃ 𝔄' κ (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) (K2: pctx 𝔅 𝔄'),
     K = pctx_app K1 (PShr κ K2) ∧ pctx_no_shr K1) ∨
  (∃ 𝔄' κ (K1: pctx (uniq_borₛ 𝔄') 𝔄) (K2: pctx 𝔅 𝔄'),
     K = pctx_app K1 (PResUniq κ K2) ∧ pctx_no_shr K1).
```

It is proved by induction on `K`. With it, one internal lemma turns a pair of conversions
into a rule at any `K`:

```coq
(* internal *)
Lemma type_change_vplace_any {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt lt': lty 𝔅) P tr :
  lctx_lft_alive E L (pctx_lft K) →
  (* the owned/unique-borrow case: today's proof of the rule *)
  (PctxNoShr K → typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
                   (const +[p ◁ₗ pctx_plug K lt']) tr) →
  (* the view case: (V1)-(V4) for the pair, with the precondition P *)
  lty_fold lt' = lty_fold lt →
  (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
  (∀ y, lty_vin lt y → P y → lty_vin lt' y) →
  (¬ PctxNoShr K → lty_wf_to (pctx_pos K) lt lt') →
  (∀ post x mask π, tr post -[x] mask π → P (pctx_get K x.1) ∧ post -[x] mask π) →
  typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt']) tr.
```

In the `PShr` case with `K1 ≠ PHole`, it uses `type_change_vplace_shr_gen_instr` at `K1`
(`PctxVRoot K1` holds: `K1` starts with the first step of `K`). With `K1 = PHole` (the root
form `p ◁ₗ ShrLty (K2[lt]) κ`), it uses `tctx_change_vplace_shr` and spends the two steps
(a `typed_instr` from a `tctx_incl` and `Seq Skip Skip`). In the `PResUniq` case it uses a
view change below a resolved unique borrow (decision 1). The second form, with consumed and
produced context elements (`T`, `T'`, `Q`, `R`), has the same shape on top of
`ghost_change_vplace_shr_ctx` and is used for the path splits and joins (§3.4).

Every printed rule of §2.2 is then proved by `type_change_vplace_any`, with:

- the old proof as the first case;
- (V1), (V4) by computation (`lty_num_receipts_le_of_eq`, the existing `lty_fold_*`
  lemmas);
- (V2) by computation of `lty_vin` (`True` for the unfolds; `px_ok`, lengths and `lty_feq`
  for the slice rules, from the precondition);
- (V3) by new `lty_wfg_*` lemmas at view positions. These are the `wp_view = true` cases of
  the existing `lty_wfg_unfold_struct`, `lty_wfg_unfold_shr`, `lty_wfg_slice_join`,
  `lty_wfg_array_to_slice`, `lty_wfg_tstruct_fplace`, …; several already cover any `s`
  (e.g. those used by `place_slice.v`).

### 3.2 The statements

Every rule of §2.2 keeps its printed statement, minus `` `{!PctxNoShr K} ``. Two examples
(the rest are alike):

```coq
Lemma type_unfold_vplace_struct_instr {𝔅l 𝔄} E L I p Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
    `{!PctxVRoot K} (tyl: typel 𝔅l) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (struct_ty Lay tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))])
    (λ post '-[x], post -[x]).

Lemma type_vplace_slice_split_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
  let lt := pctx_plug Ks (SliceLty ty) in
  let lt' := pctx_plug Ks (ConcatLty (SliceLty ty) (SliceLty ty) (VariableLength pi)) in
  pctx_hnsl K →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

The specification does not change. `pctx_get K a.1` goes through the `PShr` step as for any
other step (`pctx_get (PShr κ K2) x = pctx_get K2 x.2`). So the bounds obligation is the same
refinement-level precondition at every position, as in the other rules.

`lctx_lft_alive E L (pctx_lft K)` includes, below a shared reference, the lifetimes of `K`
below the first `PShr`. The view change only needs `pctx_lft K1`. Keeping `pctx_lft K` is a
slight strengthening that `solve_typing` discharges. Every later access of the place needs
those lifetimes alive anyway (decision 3).

### 3.3 The position predicate for unsized holes

The slice and tstruct unfolds at a whole unsized hole are restricted today to the whole
referent of a unique borrow (`pctx_uend K = Some κ` / `is_Some (pctx_uend K)`). Other
positions use separate rules: owned fat positions (`PctxOwnedPath K`, `pctx_hfat K true`),
nested boxes below unique borrows (`type_change_vplace_own_fat_instr`), and the root of a
view (`tctx_vplace_shr_ofty_to_slice`, `wp_res … = false`). The proposal is one printed
boolean:

```coq
(* The hole is a whole unsized place with its own metadata: the whole referent of the
   innermost unique borrow, the whole pointee of a box at a tail path below unique borrows,
   or any hole of a view not below a resolved unique borrow. *)
Definition pctx_fhole {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  if pctx_no_shr K then
    (if pctx_uend K is Some _ then true else false) || pctx_nbfat K
  else negb (wp_res (pctx_pos K)).
```

`pctx_nbfat K` (new, printed) says that `K = pctx_app K0 (POwn n K2)` with
`PctxOwnedPath K2` and `pctx_fat K2 true`, below at least one unique borrow. These are the
positions that `type_change_vplace_own_fat_instr` covers today. In a view the hole has its
metadata wherever its type is unsized. The tstruct and slice nodes are well formed at any
view position, and `wp_meta` is only needed by `EndLength` splits, which take
`pctx_sfat`/`pctx_rtail` of the part below the first `PShr` (as `pctx_stail` does). The
exact form of the view disjunct is decision 6.

### 3.4 Run-time lengths: the index as a context element

The split at a path consumes `pi ◁ᵥ int_ty usize`, and the join gives it back. This is the
same convention as today's owned and unique-borrow rules and the root view rules. No
semantic premise appears in the statement. Inside the proof, in the view case:

- `Q xl := px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl)`. It
  comes from `tctx_interp tid +[pi ◁ᵥ int_ty usize] xl` by `tctx_val_elim` and
  `int_ty_val_inv`, as in the current proof of `box_shr_tail_split` (and in
  `tctx_vplace_shr_split_path`).
- `P y xl := Z.to_nat (phd xl) ≤ length (pctx_get Ks y)`, the precondition of the
  specification.
- (V2): `lty_vin` of the new `ConcatLty` needs `px_ok`, `px_len … ≤ length` and `lty_fold
  l = lty_fold r` (equal by construction).
- The join takes `R := px_ok (VariableLength pi)` from `lty_vin` of the split, and produces
  `pi ◁ᵥ int_ty usize` from it (`⧖D -∗ tctx_interp …`, as in `tctx_vplace_shr_join_path`).
- (V3) needs `px_closed (VariableLength pi)` (`lty_wknode`). Today's owned rule obtains it
  from the consumed element, whose path evaluates (`eval_path pi = Some _` implies
  `Closed [] pi`). The view case does the same.

So `ghost_change_vplace_shr_ctx` stays the internal engine. Its `tctx_interp` premises are
discharged once, for the context element `pi ◁ᵥ int_ty usize`, in the proof of the printed
rule.

### 3.5 Programs and values are unaffected

- Every rule is `Seq Skip Skip`, a ghost step: it evaluates no place expression and
  accesses no memory. The two steps are needed only in the owned/unique-borrow case (the
  credits and receipts of the access through `K1`). In the view case they are spent and not
  used.
- `pctx_vexpr` and `pctx_vptr` depend only on the context. The rule changes the place type
  at the hole, not `K`. Later rules address the new subplaces through the extended context
  (e.g. `pctx_app K (PConcatR l (PConcatL (PElem w PHole) r (ConstLength 1)) (VariableLength
  pi))`), whose address expression mentions `pi` (`PESubR (VariableLength pi) …`). The path
  `pi` is closed, and `lty_vin` holds `px_ok` persistently in the view, so the read and share
  rules evaluate `pi` to the split length. This is the same as for a root view today
  (`get_box_slice`).
- The value does not change in a view. For the rules whose specification quantifies over a
  changed value (`type_fold_vplace_uniq_instr`:
  `∀ d g idx, post -[(pctx_set K x.1 (uniq_bor_set_meta (pctx_get K x.1) d g idx), x.2)]`),
  the view case instantiates `d g idx` with the metadata of the current value. This needs
  the lemma `∃ d g idx, uniq_bor_set_meta y d g idx = y`, which is to be checked. If the
  lemma does not hold, the fold gets a view-only twin with `post -[x]`.

### 3.6 Soundness

The generalization is sound for every rule of §2.2. In a view, (V1)–(V4) are exactly what
the interpretation of `ShrLty` requires (§2.1). Each rule keeps its value (or, §3.5,
specifies the frozen value), keeps its folded type, adds no receipts, and produces place
types allowed at view positions: no `OpenedLty`, `SumAnyLty`, `MaybeMoved` or blocked
leaves. Its `lty_vin` facts follow from the precondition it already has. Where it would not
be sound (value changes, `SumAnyLty`, `ShrBlocked` contents), the rule keeps the restriction
(§2.3).

Points to check during implementation:

1. `pctx_fhole` in a view excludes positions below a resolved unique borrow (`wp_res`: there a
   slice node is not allowed, `wpos_res`).
2. The new `lty_wfg_*` view lemmas: the tstruct place below a view at an `EndLength` split
   (`wp_meta`).
3. The `uniq_bor_set_meta` lemma of §3.5.
4. The `PResUniq` case (decision 1).

---

## 4. The rules that become internal, and the interface

- **Internal** (removed from the manifest):
  - `type_change_vplace_shr_ctx_instr`, `type_change_vplace_shr_gen_instr`,
    `tctx_vplace_shr_change_gen`, `tctx_oplace_change_fhole`;
  - after §1.2: `type_change_vplace_own_fat_instr` with `fhole_conv` and `fhole_ok`, and
    `type_change_opened_vplace_instr` with `opened_conv`.
- **Restated**: the rules of §2.2, without `` `{!PctxNoShr K} ``. The four unique-borrow
  tstruct/slice rules take `pctx_fhole K` in place of `is_Some (pctx_uend K)` /
  `pctx_uend K = Some κ`. `type_unfold_vplace_uniq_slice_instr` / `_fold_` become
  `type_vplace_ofty_to_slice_instr` / `type_vplace_slice_to_ofty_instr`.
- **New printed**: `pctx_fhole`, `pctx_nbfat`, `type_opened_retype_moved_instr`, and the
  class `GhostTrivial` (decision 8).
- **Kept**: the root view rules `tctx_vplace_shr_*`, `tctx_unfold_vplace_shr_union`,
  `tctx_fold_vplace_shr_union`, `tctx_shr_to_view` (program-free forms; decision 4), and the
  owned-root `tctx_*_oplace_*` forms.
- The section texts of interface.md that say "below no shared reference" ("Boxes,
  references, structs, arrays, enums", "Owned slice places (indexing)", "Indexing below a
  unique borrow of an array", "Unions") are restated: "at any hole; below a shared reference,
  a change of the view".

---

## 5. The examples, redone with the syntactic rules

Notation as in `shr_fat.v`: `Kq α := POwn 16 (PShr α PHole)`; `Kqd α := POwn 16 (PShr α
(GPField S_head true +[OfTy usizet] PHole +[]))` (the tail).

### 5.1 `box_shr_tail_split` (`shr_fat.v`)

Today: one `type_change_vplace_shr_ctx_instr` from `ShrLty (OfTy S_ty) α` to `ShrLty (Spi
vi) α`, with the `tctx_interp` premise proved by `tctx_val_elim` / `int_ty_val_inv`.

With the generalized rules there are five ghost instructions, all at the box root
`vq ◁ₗown{16} …` (= `vq ◁ₗ pctx_plug (POwn 16 PHole) …`):

1. `type_unfold_vplace_tstruct_instr` at `K := Kq α` (`pctx_fhole`: a view, not below
   `PResUniq`). `OfTy S_ty` → `tstruct_fplace S_head +[usizet] i32t` (`= SpS`).
2. `type_uniq_tstruct_tail_to_slice_instr` (renamed `type_tstruct_tail_to_slice_instr`,
   decision 6) at `K := Kq α`, `lb := +[OfTy usizet]`. The tail leaf becomes
   `SliceLty i32t`; `pat_blk_lfts … = []` by computation.
3. `type_vplace_slice_split_path_instr` at `K := Kqd α`, `Ks := PHole`, `pi := vi`. It
   consumes `vi ◁ᵥ usizet`. The precondition is `Z.to_nat i ≤ length ys`, with `ys` the
   tail.
4. `type_vplace_slice_split_const_instr` at `Ks := PConcatR (SliceLty i32t) PHole
   (VariableLength vi)`, `k := 1`. The precondition is `1 ≤ length (drop i ys)`.
5. `type_vplace_slice_subslice_to_array_instr` at `Ks := PConcatR (SliceLty i32t) (PConcatL
   PHole (SliceLty i32t) (ConstLength 1)) (VariableLength vi)`, `k := 1`. The precondition
   is `length (take 1 (drop i ys)) = 1`.

The program is `Seq Skip Skip` five times (sequenced by `typed_instr_seq`). The program of
`box_shr_tail_split` changes accordingly, and so do those of `box_shr_tail_rindex` and
`box_shr_tail_rindex_share`, which call it. The conjunction of the preconditions, under
`px_len (VariableLength vi) 0 = Z.to_nat i`, is `Z.to_nat i < length ys`. A
`typed_instr_tr_impl` gives back today's specification
`(Z.to_nat i < length (plast x.1.2.2)) ∧ (px_len … = Z.to_nat i → post -[x])`. The proof
needs no `iIntros`: everything is computation and `lia`.

Alternatively, `box_shr_tail_rindex` alone is one `type_read_proj_instr` with
`pjs := [PjDeref; PjField data; PjIndex vi]` (`pu_shr`), which already does this
internally. The example exists to show the step-by-step form, which these rules give.

### 5.2 `box_shr_tail_index` (`shr_fat.v`) and `get_g` (`slice_field.v`)

`box_shr_tail_index` takes the same steps 1 and 2. Then it applies
`type_vplace_slice_split_const_instr` (`k := 1`, at `Ks := PHole`), `_split_const_` again at
`PConcatR … (ConstLength 1)`, and `_subslice_to_array_`, in place of
`type_change_vplace_shr_gen_instr` with `P := λ y, 2 ≤ length (plast y)`. The preconditions
combine to `2 ≤ length`, today's specification.

`get_g` (`s.g[1]` for `s.g: &[i32]` below `POwn 32 (Kg α)`) uses the hole
`K := POwn 32 (PField SL +[OfTy (&uniq{α} St)] (PShr β PHole) +[])`. The steps are:

1. `type_vplace_ofty_to_slice_instr`: `OfTy St` → `SliceLty i32t`;
2. `_split_const_` (`1`) twice and `_subslice_to_array_` (`1`), giving `Lg`;
3. the read;
4. back: `_array_to_subslice_`, `_join_const_` twice, `type_vplace_slice_to_ofty_instr`.

The second `type_change_vplace_shr_instr` (back to `OfTy St`) is replaced by these
converses.

### 5.3 The other users

- `box_conv.v`: each `type_change_vplace_own_fat_instr … fhole_conv_X` becomes the rule X
  (`type_vplace_ofty_to_slice_instr`, `type_unfold_vplace_tstruct_instr`,
  `type_tstruct_tail_to_slice_instr` and converses) at `K := pctx_app K0 (POwn nb PHole)`.
  `pctx_fhole` holds there by its `pctx_nbfat` disjunct. The rest of the proofs is
  unchanged.
- `opened.v` `retype_moved`: `type_opened_retype_moved_instr`.
- `place_union.v`: `type_unfold_vplace_shr_union_instr` / `type_fold_vplace_shr_union_instr`
  are proved from the internal lemma (or dropped, decision 5).
- `place_slice.v`: the root view rules are proved from the internal
  `tctx_vplace_shr_change_gen`, unchanged.
- Examples that use the internal `type_change_vplace_shr_instr` / `tctx_change_vplace_shr`
  directly (`tstruct.v`, `tstruct_fat.v`, `pcell_tail.v`, `pcell_borrows.v`, `slice.v`,
  `slice_index.v`, `dyn.v`, `function.v`, `place_pshr.v`, `untested_paths.v`) are not
  affected by the interface change. They may be redone with the generalized rules (struct,
  tstruct, box, uniq unfolds below `&shr`) as a check of coverage. Their `lty_vin` premises
  (`by intros`) disappear then.

---

## 6. Stages and effort

On one branch, with one merge at the end.

| Stage | Content | Size (lines) | Time (agent) |
|---|---|---|---|
| 0 | `pctx_view_cases`; `type_change_vplace_any` and its `_ctx` form, both view cases (root and below a root pointer); the `PResUniq` view change, or the restriction of decision 1 | 300–600 | ½–1 day |
| 1 | The generalized struct, array, asslice, box, uniq, shr, sum-fold and union fold/unfold rules: drop `PctxNoShr`, add the view case, the `lty_wfg` view lemmas, the `uniq_bor_set_meta` lemma | 600–900 | 1 day |
| 2 | Slices: the split/join/subslice rules (`asslice_*`, `slice_*`), paths through the `_ctx` form, `EndLength` at `pctx_fhole` | 600–1000 | 1 day |
| 3 | `pctx_fhole`, `pctx_nbfat`; tstruct unfold/fold and tail↔slice and `ofty↔slice` at `pctx_fhole` (unique-borrow referent, nested box below unique borrows, views); `box_conv.v` redone | 600–1000 | 1–1½ days |
| 4 | Interface: remove the internal rules from the manifest; `type_opened_retype_moved_instr`; `shr_fat.v` (§5.1, §5.2), `slice_field.v`, `opened.v` redone; section texts; `make interface`, the closure check | 300–600 | ½–1 day |
| 5 (optional) | `GhostTrivial`: `type_transmute_instr`, `type_union_validate_leaf_vplace_instr` and their derived rules | 100–200 | ¼ day |

Total: about 2500–4300 lines, about 4–5½ agent-days. The risk is in Stage 3, the position
predicate: the owned case of the tstruct unfold at a nested box comes from the proof of
`type_change_vplace_own_fat_instr` with the `fhole_conv_*` instances. That proof is
`Owned`-mode only, so `pctx_nbfat` must exclude the whole referent of a unique borrow,
which the `is_Some (pctx_uend K)` disjunct covers.

### 6.1 Interactions

- **dyn-tails** (`dyn-tails` / `dyn-tails-wip`; `design_docs/dyn-tails-handover.md` on that
  branch). Stage 3a adds the metadata of the value at the place layer. It touches
  `place_pshr.v` (`pctx_sguards`), `place_fat.v`, `pctx_tree.v`, `view_struct` at `prfn_pmeta`,
  and the program step `PETail`. All of these are files and definitions this design
  changes. Decision T7 is open between (a), (a′) extended and (a′) restricted. Under (a′)
  extended, about 20 printed unfold and case rules get `Forall Sized` / `HForall Sized`
  premises, among them `type_unfold_vplace_struct_instr`, `type_unfold_vplace_tstruct_instr`,
  `type_unfold_vplace_union_instr` and `type_unfold_vplace_shr_union_instr`. These are the
  same rules that are restated here, so the two restatements must be combined, and the view
  lemmas of Stage 1 need the same `Sized` facts. Under (a) only `lty_wknode` changes (a
  `GStructLty _ true` with an `MKVtable` last field only at `wp_meta s = true`). The view
  positions of `pctx_fhole` satisfy it for the slice tails used here (kind `MKLen`, the
  condition is vacuous). A tstruct with a trait-object tail below `&shr` (`&S<dyn Tr>`)
  is not unfolded by these rules: their tail is `slice_ty ty`. An unfold of dyn tails in
  views would come with dyn-tails (`PETail` in `pctx_place`).
  Recommendation: start after the dyn-tails place layer (3a/3b) is merged, or at least after
  T7 is implemented. If Stage 1 must run earlier, it is a statement change (one premise
  removed), and the conflicts are textual.
- **Slice unfold** (`slice-unfold-design.md`, `slice-unfold-d8-design.md`, queued). D1 (a)
  restates `SliceLty ty` as `SliceLty (OfTy ty)` in about 108 printed places, including all
  the slice rules generalized here. The element-wise conversions (its rule 5), the focus form
  `SliceAtLty`/`PSliceAt` and phantom blocking are new rules. Its §4.4 notes that below
  `&shr` nothing is blocked and today's `ConcatLty` views suffice. With this design, the new
  rules of slice unfold should be stated without `PctxNoShr` from the start. The view case
  costs one `lty_vin` case each (`Forall (lty_vin lt)` for `SliceLty lt`; `px_ok`,
  `k < length` and `lty_vin lt_x` for `SliceAtLty`). Phantom blocking (D3, D4, D6) does not
  arise in views: no column is blocked there. The focus and absorb rules are then the
  owned/unique-borrow case of `type_change_vplace_any` only, and in a view focus/unfocus is a
  pure view change. Recommendation: this design before slice-unfold Stage 1, so that its
  mechanical restatement includes the generalized rules once. Or, if slice unfold goes
  first, its Stage 2 rules get the view case directly.
- **Projection rules** (`place_proj*.v`). They already unfold below `&shr` internally
  (`pu_shr`, `proj_shr_unfold` with `ghost_change_vplace_shr_ctx`). They are not changed.
  With the generalized rules, `proj_unf` could be simplified to use them, but that is not
  needed.

---

## 7. Decisions

Decided (user, 2026-12-25): 1–12 as recommended below.

1. **Resolved unique borrows (`PResUniq`).** `PctxNoShr` also excludes the referent of a
   resolved `&uniq` (a read-only view, `ResUniqLty`). There is no view-change lemma below
   `ResUniqLty` today (the case rules `type_case_vplace_res_view*` exist).
   (a) Also generalize below `PResUniq`, with a new internal `vplace_conv_res_view` (the
   analogue of `vplace_conv_shr`, if the interpretation of `ResUniqLty` at a value root is
   also "leaf of the folded type and `lty_vin`").
   (b) Generalize below `PShr` only. The rules get a new class `PctxNoRes K` (no `PResUniq`
   step) in place of `PctxNoShr K`.
   **Recommendation: (a)** if Stage 0 confirms the shape of the `ResUniqLty`
   interpretation; otherwise (b), with (a) later.
2. **The form of the printed rules.** (a) Each rule keeps its statement minus `PctxNoShr`
   (§3.2). (b) One printed generic rule over a syntactic inductive relation
   `lty_conv lt lt' P` of the allowed fold/unfold steps, at any `K`.
   **Recommendation: (a)**. It is the smallest interface change, and the existing names
   and specifications stay. (b) is the internal `type_change_vplace_any`.
3. **The liveness premise below `&shr`.** (a) Keep `lctx_lft_alive E L (pctx_lft K)`,
   which includes the lifetimes below the first shared reference. (b) A new
   `pctx_alft K`, `pctx_lft` truncated at the first view step.
   **Recommendation: (a)**. It needs no new definition, and the later accesses need those
   lifetimes anyway.
4. **The root view rules** (`tctx_vplace_shr_split_*`, `_join_*`, `_subslice_to_array`,
   `_array_to_subslice`, `_slice_to_ofty`, `_ofty_to_slice`, `tctx_unfold/fold_vplace_shr_union`).
   (a) Keep them as the program-free forms at a root `ShrLty` (no `Skip`, usable inside
   `tctx_incl` chains, as in `get_box_slice`). (b) Remove them in favour of the generalized
   `typed_instr` rules at `K = PShr κ K2`.
   **Recommendation: (a)**. Print them as "also" lines of the generalized rules.
5. **The shared union rules with the weaker precondition**
   (`type_unfold_vplace_shr_union_instr`: the fields of `vm` are valid, not exactly
   `vm`). (a) Keep them as the view-specific instance, with the root forms. (b) Drop them.
   The generalized `type_unfold_vplace_union_instr` then needs the exact pattern, which
   below `&shr` is a stronger obligation.
   **Recommendation: (a)** for the unfold. Drop `type_fold_vplace_shr_union_instr`, which
   the generalized fold covers exactly.
6. **The position predicate for unsized holes, and the names.** (a) `pctx_fhole` as in
   §3.3, with the view disjunct `negb (wp_res (pctx_pos K))`, and the renames
   `type_uniq_tstruct_tail_to_slice_instr` → `type_tstruct_tail_to_slice_instr` (and back),
   `type_unfold_vplace_uniq_slice_instr` → `type_vplace_ofty_to_slice_instr`. (b) Keep the
   unique-borrow rules as they are and add separate view rules for unsized holes.
   **Recommendation: (a)**.
7. **`SumAnyLty` rules below `&shr`.** (a) Keep `PctxNoShr K`. (b) Drop it, with a vacuous
   view case (the input is not well formed in a view).
   **Recommendation: (a)**. The statement stays precise, and the vacuous case adds proof
   noise only.
8. **The `ty_gho_own` premises** of `type_transmute_instr` and
   `type_union_validate_leaf_vplace_instr`. (a) A class `GhostTrivial ty` with instances.
   (b) Leave them (a type-level fact, not a place interpretation).
   **Recommendation: (a)**, as optional Stage 5.
9. **`type_change_opened_vplace_instr`.** (a) Replace it by `type_opened_retype_moved_instr`
   and make it and `opened_conv` internal. (b) Keep it printed, with `opened_conv` as a
   declared judgment with instance lemmas, like `lty_res`.
   **Recommendation: (a)**. The only use is the moved-leaf retype.
10. **Case analysis.** (a) Unify `type_case_vplace_deep` and `type_case_vplace_pshr` into
    one rule at any `K`, as for the folds. (b) Leave them. The shared case is printed and
    syntactic, in the split form `K1[ShrLty (K2[_]) κ]`.
    **Recommendation: (b)** in this stage. A case is a program, not a ghost step, and its
    proofs differ (guarded discriminant read). A unification can follow.
11. **`tctx_shr_to_view`.** (a) Keep it (`lty_vin` only as a precondition in the
    specification). (b) Replace it by per-shape rules (a variant, a split).
    **Recommendation: (a)**.
12. **The program of `box_shr_tail_split`.** (a) Five `Seq Skip Skip` instructions, one per
    rule (§5.1). (b) Keep one `Seq Skip Skip` through an internal composite.
    **Recommendation: (a)**. The examples show the printed rules, and the number of ghost
    steps does not matter to the specification.
