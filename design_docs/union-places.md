# Union places with one optional child per field (`UnionLty`)

Status: **design only**. Branch `union-places-design`, from `memory-model` at `e59895c1`. No `.v`
file was changed and nothing was built. Paths are relative to `src/lambda_verus/typing/` unless
stated otherwise, and line numbers are those of `e59895c1`. Claims marked *(expected)* were not
checked against a proof.

Revision 2 (2026-12-04, user feedback): field-level shared borrows of several fields at once
are made possible with fractions of the union's bytes, through the guarding library
(`fractional.v`): the node's **pool mode** (§2.6, §3.5, D3). Revision 1 had them only through
the whole-union share.

The user's proposal (2026-12-04), verbatim:

> "I think we've been doing unions wrong. A Union place should have one child per field. Each
> child is an optional lty (use None for the field being invalid). This folds and unfolds
> straightforwardly without dealing with "stale" data. Then we need a requirement that to write
> or take a uniq borrow to a union field, all the other fields must be in the invalid state.
> However, reads and shared borrows don't have this requirement. This means that it's possible
> to borrow from two fields at once (e.g., `&u.x` and `&u.y`) which is allowed by Rust. But a
> mutable borrow of one field can't overlap with a borrow to another field (which is rejected by
> Rust)."

Contents:
0. Summary
1. Current state
2. The new node
3. Rules
4. Why the stale data disappears: the fold and unfold laws are equalities
5. Soundness flags
6. Migration: what is replaced, every changed public statement
7. Cost, risk, staged plan
8. Open decisions, with recommendations

---

## 0. Summary

- **Place type.** `UnionLty UL tyl (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)`: one optional child
  per field, `None` for an invalid field. `tyl` is kept: it gives the types of the `None` fields
  in the folded type. It replaces `UnionFieldLty UL tyl i lt`.
- **Context step.** `PUnionF UL tyl os i w K`: the field `i` of a union whose other fields are
  invalid (`os +!! j = None`) or valid folded leaves (`os +!! j = Some u_j`, the child
  `Some (OfTy u_j)`). It replaces `PUnion UL tyl i w K`.
- **Value and refinement.** The value is unchanged: `(chunks, plist option)`. The refinement
  becomes `chunks × plist (option prfn)`, one optional child refinement per field. **Invariant:
  entry `j` of the value is `Some` exactly when child `j` is `Some`.** There are no stale entries.
- **Bytes.** Children whose fields overlap cannot each own their bytes. So **at most one `Some`
  child (the *focus*) is not an `OfTy` leaf.** The focus owns the bytes of its field, and the
  node owns the rest. The other `Some` children are *passive*: an `OfTy` child owns only the ghost
  part of its value, and the node keeps the pure fact that the chunks decode to that value at its
  field. If no child is a non-leaf, the node owns all the bytes. With the hole at an `OfTy` field,
  the frame/hole split is the same law in both cases (§2.4).
- **Exclusivity.** A rule that can change the bytes of the hole needs every `PUnionF` step
  between the hole and the nearest pointer above it to have all other fields `None`. These rules
  are writes, memcpy into a place, `&mut` borrows, two-phase and droppable borrows. The premise is
  `PctxUExcl K`, a computed class solved by instances. It is added to the constructors of
  `pctx_wty` (so `pctx_wty_same`/`moved`/`res`) and to `pctx_uniq_bor_ok`. Reads, moves, and
  shared borrows of a field only need the field `Some`.
- **Shared fields at once (`&u.x`, `&u.y`, at independent lifetimes): the pool mode** (§2.6).
  The node has a flag `ushr`. In pool mode the union's frozen bytes `Pu` are deposited in a
  fraction storage (`sto_frac γ Pu`, guarding/lib/fractional.v).
  - The node keeps the fraction `own_frac γ q₀`.
  - Each shared field child `ShrBlocked (OfTy ty_j) α_j` lends its fraction `own_frac γ q_j` to
    `α_j`. Its guard is `@[α_j] &&> own_frac γ q_j &&> ▷Pu &&> (field j's frozen bytes)`, by
    transitivity, and its inheritance gives the fraction back.
  - The last fraction back gives `own_frac γ 1`, which withdraws `Pu`.
  - The children unblock in any order and the lifetimes are independent.
  - A shared field can sit next to merely valid (passive) fields; fields that are not `Some` are
    simply absent from the pool.
  - Writes and `&mut` are impossible in pool mode by construction: there is no `PUnionF` step
    and no full `↦b`.
  - The whole-union share stays available as a second route.
- **Stale data is gone.** Unfold and fold do not change the value (§4). Below `&uniq` they no
  longer change the borrow's state. The shared value of an unfolded union is its value, so
  unions become **exact**. This closes the open decision of exact-bytes.md §9.8: its option (c)
  now holds by construction.
- **New capabilities.** Several fields can be unfolded and read at once. A field can be moved out
  below `&mut` (`Moved` → `None` → fold for the lender). A `None` field can be validated "by
  transmute" when the chunks decode at its type and the type has no ghost ownership (optional).
- **Cost.** 19–27 working days in 5 stages (the pool mode is stage S5, 4–6 days). The highest risk is the frame with passive siblings
  in `pctx_acc.v`/`bown_obs.v`/`pctx_tree.v`. A cheaper alternative is D1 (b): keep
  `UnionFieldLty`, add a no-stale invariant, about 2–3 days.

## 1. Current state

### 1.1 Types, values, refinements

- The syntactic type is `unionₛ UL 𝔄l` (prophecy/syn_type.v:38). Its value is
  `list (list fbyte) * plist (λ 𝔄, option (~~𝔄)) 𝔄l` (syn_type.v:147). Its prophetic
  interpretation has the chunks too (syn_type.v:186; the U-1 (a) choice of unions.md §3.1 was
  replaced by the chunks being in the prophecy in P3/P4, union-cells-and-byte-prophecies.md
  §5–§6).
- `syn_val`/`syn_fval` (syn_type.v:1056, :1080) use `union_val` (:978) and `union_fok`
  (:1024). Every `Some` entry must decode from the chunks at its field. Cell entries must be
  pairwise disjoint and apart from the cell-free `Some` entries (`fields_apart`, `ulabels_okb`).
  So **several `Some` entries are already valid values**, and they may overlap unless one of them
  holds a cell.
- The refinement of an unfolded union is `prfn_struct (unionₛ _ 𝔅l) = list (list fbyte) *
  psum (λ 𝔅, prfn 𝔅) 𝔅l` (lstate.v:247): the chunks, and one field refinement selected by its
  index. `prfn_wit` (lstate.v:304) and `prfn_den` (lstate.v:463) use `psum_ponly`, which is
  `Some` only at that field. `prfn_bmask` (lstate.v:400) and `prfn_uchunks` (lstate.v:441)
  overlay the byte prophecies of the field on the chunks. `prfn_union i rc r` is at lstate.v:669.
- The type is `union_ty UL tyl` (union.v, built from `ucons_ty`/`unil_ty`, union.v:46–187). Its
  ownership and sharing are the separating conjunction over the `Some` entries
  (`union_ty_own_lookup`, `union_ty_shr_ponly`, union.v:336–357). It is `Copy`/`Send`/`Sync`
  when its fields are. It resolves its `Some` entries or leaks them (`union_resolve`,
  union.v:396). Subtyping is field-wise (`union_subtype`, union.v:767).
- `MkUnion` gives `(ucanon UL 𝔄l i v, ponly i (Some y))`, or `ucanon_f` with cells
  (`type_mk_union_instr`, `type_mk_union_cell_instr`, union_val.v:18, :44; canonical labels,
  `reg_wf`).

### 1.2 The place type and the context step

- `UnionFieldLty UL tyl i lt : lty (unionₛ UL 𝔄l)` (ltype.v:354) is the union unfolded at one
  field. Its folded type is `union_ty UL (hlist_set tyl i (lty_fold lt))` (ltype.v:565). Its
  pattern is `PatSum (lty_pat lt)` (ltype.v:432). Below a shared reference, `lty_vin` asks for
  entry `i` to be `Some` (ltype.v:869).
- `PUnion UL tyl i w K` (lpath.v:659):
  - `pctx_get K (union_get i x w)` (lpath.v:706);
  - `pctx_set`: `union_put i x (…)`, which sets entry `i` and keeps the others (lpath.v:725;
    union.v:285–291);
  - `pctx_in`: entry `i` is `Some` (lpath.v:949);
  - `pctx_rfn`: `prfn_union i x.1 (…)` (lpath.v:1034);
  - `pctx_hole_offset`: `union_offset + …` (lpath.v:1091);
  - `pctx_bset`: merges the bytes into the chunks (`union_merge_at`) and sets entry `i`
    (lpath.v:1114);
  - frame `pctx_ogown`: `union_rest UL 𝔄l i x.1 l ∗ (frame below)` (lpath.v:2325);
  - `pctx_hinv`: `false`, the `inv` flag of moved-flag (C) (lpath.v:2411).
- Nodes:
  - `union_rest`: the bytes before and after field `i`, at chunks `rc` (`urest_ok`,
    ltype.v:1440–1460);
  - `union_node` (ltype.v:1775): the rest, a byte tree `tπ'` with the pins `ufield_ok`
    (ltype.v:1747: the field's bytes merged into the chunks equal `prfn_uchunks`) and `umark_ok`
    (ltype.v:1759), and the child at `l +ₗ union_offset`;
  - `union_bnode` (ltype.v:1996): the byte-tree form, `tπ = bt_mid b1 tπ' b2`;
  - interpretations at ltype.v:2739 (`Owned m`; `Uniq` as a `cpd_own` body) and ltype.v:2894
    (`ltype_obown`);
  - the lender's fold: the union case of `owned_bytes_unblock` (ltype.v:6765,
    `bytes_frz_union_fold_exact`).
- **The stale-entries convention** (unions.md §5.2, U-5). While the union is unfolded at `i`,
  entry `i` is the value of the field place. The other entries are stale: nothing in the
  interpretation constrains them, and every fold resets them. `pctx_bset` updates the chunks but
  not the stale entries, so after a write the stale entries need not agree with the chunks. This
  is why every way back has to be a fold that changes the value.

### 1.3 Rules (place_union.v)

| rule | statement (short) | value |
|---|---|---|
| R1 `type_unfold_{v,o}place_union_moved_instr` (:607, :634) | `OfTy U ⇝ UnionFieldLty i (Moved ty_i)`, owned path, junk `w` with some bytes, `uall_nocell` | `(union_merge rc i fb, (union_put i y w).2)` and `pctx_bset` |
| R2 `type_unfold_{v,o}place_union_instr` (:372, :396) | `OfTy U ⇝ UnionFieldLty i (OfTy ty_i)`, any mode, `is_Some (os i)`, `uothers_nocell` | unchanged (others stale) |
| R3 `type_fold_{v,o}place_union_instr` (:454, :473) | `UnionFieldLty i (OfTy u) ⇝ OfTy (union_ty (tyl[i:=u]))` | `(rc, ponly i (os i))` |
| R4 `type_fold_{v,o}place_union_moved_instr` (:670, :695) | `UnionFieldLty i (Moved u) ⇝ OfTy …`, owned path | `(union_merge rc i bs, pnone)` and `pctx_bset` |
| U-6 `type_write_union_field_instr` (:718) | write field `i` of a leaf `OfTy U` at any hole, `NoCell`, `uothers_nocell` | `(union_merge rc i fb, ponly i (Some b))` |
| `tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr` (:816, :835) | view unfold at a `Some` field | unchanged |

- R2/R3 below `&uniq` change the borrow's state, because the denotation forgets the other
  entries (`cpd_unfold_uniq_gen`/`cpd_fold_uniq_gen`). R1/R4 are not available there: `Moved` has
  no `Uniq` interpretation and is not foldable for a lender (`lty_uknode`/`lty_uok`,
  ltype.v:5125–5206).
- `inv` (moved-flag.md §4.1): `false` below a union field, because R1's `Moved` field holds junk
  bytes.
- Forget: `lty_forget (UnionFieldLty …) = lty_sized lt' ∧ lty_forget lt'` (lty_forget.v:40).
  Freeing: `lty_mfreeb` is `false` (place_resolve.v:288). The elaborated drop has **no union
  node** (`edt`, elaborated_drop.v:35): a union is dropped as a leaf (`EStatic`, whose glue does
  nothing to the fields) or forgotten (`edt_ok_dead`, `lty_forget`).
- **P3, shared places.** At an unfolded union, `prfn_sval` (bytes_layout.v:2213) is
  `y.1 = s.1 ∧ (field exact)`. `prfn_sval_union` (bytes_layout.v:2308) gives `y = (rc, ponly i
  (Some z))`. The value `x` of the type context may have `Some` entries at other fields, so
  `lty_rfn_sval_exact` (`y = x`) fails at unions. Unions are therefore kept out of
  `lty_shrinb false`, `lty_vcleaf` and `lty_vcl`, and they are an exception in `lty_sagree`
  (place_proj_rules.v:796). This is the open decision of exact-bytes.md §9.8, options (a), (b)
  and (c).

### 1.4 Examples

union.v (`mk`, `write_read`, `set_b`, `take_a`, `reborrow_a`, `set_a_mut`, `set_su_a_mut`,
`get_a_mut`, `get_su_a_mut`, `set_b_mut`, `get_a`, subtyping), union_cells.v (`cell_union`,
`mk_cell_union`, `shr_cell`, `maybe_uninit`), union_box.v (`f`, `g`), union_nested.v
(`store3`), union_tail.v (`set_tu_a_mut`), compound_box_union.v (`share_whole_union`,
`share_whole_union_field`, `share_whole_uniq_cpd_union_field`), opened.v (3 uses).

## 2. The new node

### 2.1 Place type and context step

```coq
(* ltype.v *)
| UnionLty {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (ushr: bool)
    (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) : lty (unionₛ UL 𝔄l)
    (* ushr = false: focus mode (§2.3); ushr = true: pool mode (§2.6) *)

(* lpath.v: field i of a union whose other fields are invalid (None) or valid folded
   leaves (Some u_j: the child Some (OfTy u_j)); w is the default of pctx_get. *)
| PUnionF {𝔅 𝔄l} (UL: union_layout) (tyl: typel 𝔄l)
    (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) (i: fin (length 𝔄l))
    (w: ~~(𝔄l !!ₗ i)) (K: pctx 𝔅 (𝔄l !!ₗ i)) : pctx 𝔅 (unionₛ UL 𝔄l)

pctx_plug (PUnionF UL tyl os i w K) lt :=
  UnionLty UL tyl false (hlist_set (hmap (λ _, option_map OfTy) os) i (Some (pctx_plug K lt)))
```

- **`tyl` stays** (the user's question). The folded type is
  `lty_fold (UnionLty UL tyl lts) = union_ty UL (uftys tyl lts)`, with
  `uftys tyl lts +!! j := match lts +!! j with Some lt => lty_fold lt | None => tyl +!! j end`.
  Folds then need no type equation, as for sums. The entry `os +!! i` of `PUnionF` is ignored
  (D8).
- **The siblings of `PUnionF` are types, not place types.** In the frame of field `i` the
  siblings must be passive (§2.4), so only `OfTy` siblings can appear there. A union with a focus
  `j ≠ i` is not entered at `i` (§5, F6).
- **The nested inductive.** `hlist (λ 𝔄, option (lty 𝔄)) 𝔄l` nests `lty` through `option` inside
  the uniform parameter of `hlist`. This is the same kind of nesting as `GStructLty`'s
  `hlist lty`, and Coq's positivity check should accept it *(expected)*; check it first in
  stage 1. `lty_ind'` (ltype.v:676–725) gets the case `HForall (λ _ o, ∀ lt, o = Some lt → P _
  lt) lts → P _ (UnionLty UL tyl lts)`, with a nested `go` as for `GStructLty`/`SumAnyLty`.
- **Precedent.** `SumAnyLty EL lts` (ltype.v:382, multi-variant-sum.md) has one child per variant
  and a node that interprets the current one. `UnionLty` is the same shape with options, and with
  **several** children interpreted at once.
- Structural cases:
  - `lty_core`: pointwise.
  - `lty_pat`: `PatSum (PatStruct (hcmap (λ _ o, default PatLeaf (lty_pat <$> o)) lts))`, as
    `SumAnyLty` (ltype.v:437).
  - `pctx_path` at `PUnionF i`: the field-index path of a struct field, so that the children
    have distinct prophecy paths (D11).
  - `pctx_offset`, `pctx_hole_offset`, `pctx_expr`, `pctx_thin_ptr`: as `PUnion`, with `union_offset i`.
  - `pctx_hinv`: `false` (D10).
  - `pctx_in_region`, `pctx_no_sum` (`False`), `pctx_owned`, `pctx_sized`, …: as `PUnion`.

### 2.2 Value invariant and refinement

```coq
(* lstate.v *)
| unionₛ _ 𝔅l => list (list fbyte) * plist (λ 𝔅, option (place_rfn 𝔅 + prfn_struct 𝔅)) 𝔅l

(* the pattern of entries (which are Some) *)
upat (os: plist (λ 𝔄, option (F 𝔄)) 𝔄l) : list bool
```

- **Invariant:** `upat x.2 = upat lts`. It goes into `lty_vin`, `pctx_in` (at `PUnionF i`: entry
  `i` is `Some`, and the pattern is that of `os` with `i` set) and the node, as `sum_node` holds
  only at its variant. Under it, every `Some` entry of the value is the value of a child.
- `lty_rfn (UnionLty UL tyl lts) x ζm q := if decide (upat x.2 = upat lts) then inr (x.1,
  pzip_opt (λ j lt y, lty_rfn lt y ζm (fpath j q)) lts x.2) else prfn_dummy x`. A mismatch is
  never owned, as for `SumLty` at another variant.
- `prfn_wit (inr (rc, rs)) = (rc, pmap (λ _, option_map prfn_wit) rs)`.
- `prfn_den (inr (rc, rs)) = λ π, (prfn_uchunks rc rs π, pmap (λ _, option_map (λ r, prfn_den r
  π)) rs)`. The chunks are overlaid with the masks of **all** `Some` children.
- `prfn_bmask`/`prfn_uchunks` combine the children's masks with a "`Some` wins" merge
  (`mask_merge`), **not** `list_inserts`. A passive child's mask is all `None`, and inserting it
  after the focus would erase the focus's byte prophecies (§5, F3). With at most one non-passive
  child, the merge is order-independent.
- `prfn_rsv`: every `Some` child. `prfn_union`: replaced by `prfn_unionl rc rs`, with
  `prfn_den_unionl` and `prfn_rsv_unionl`.
- `pctx_get (PUnionF … i w K) x = pctx_get K (union_get i x w)` (unchanged).
  `pctx_set (PUnionF … i w K) x y = union_put i x (pctx_set K (union_get i x w) y)` (unchanged:
  `union_put` keeps the other entries, which are now genuinely valid).
  `pctx_bset` is as today (lpath.v:1114). Under `PctxUExcl` the other entries are `None`; without
  it, `pctx_bset` is only applied with the same bytes (`pctx_bset_same`).
- `pctx_rfn (PUnionF … i w K) x ζm q r := inr (x.1, pset (rs_of os x) i (Some (pctx_rfn K …)))`,
  where `rs_of os x` holds the passive siblings `inl (PlaceIn y_j)`.

### 2.3 Interpretation in `Owned`, `Uniq` and byte-tree modes

Let `ufocus lts : option (fin n)` be the unique `j` with `lts +!! j = Some lt` and
`lty_ofty lt = false`, and let `ufocus_ok lts` say that there is at most one such `j`. Both are
computed from the syntax.

```coq
upassive UL 𝔅l j (rc: list (list fbyte)) (ty: type 𝔄j) (r: prfn 𝔄j) d g tid :=
  ∃ y, ⌜r = inl (PlaceIn y)⌝ ∗ ⌜uent_ok UL 𝔅l rc j y⌝ ∗ ty.(ty_gho_own) y d g tid
     (* uent_ok: the chunks decode at field j to y (the entry condition of union_fok) *)

union_lnode UL tyl (cs: hlist (λ 𝔅, option child) 𝔅l) (pas: hlist (option type)) r tπ d g tid l :=
  match r with inl _ => False | inr (rc, rs) =>
    ⌜ufocus_ok ∧ upat rs = upat cs⌝ ∗
    [∗ j | passive] upassive UL 𝔅l j rc (pas +!! j) (rs -!! j) d g tid ∗
    match ufocus with
    | Some i => ∃ b1 b2 tπ', ⌜tπ = bt_mid (inr <$> b1) tπ' (inr <$> b2)⌝ ∗ ⌜urest_ok i rc b1 b2⌝ ∗
                ⌜ufield_ok i (rc, rs) (bt_bytes ∘ tπ')⌝ ∗ ⌜umark_ok i rc tπ'⌝ ∗
                ⌜passives ≠ ∅ → ∀ π, prfn_bmask (rs -!! i) _ π = replicate _ None⌝ ∗
                union_rest_at i l b1 b2 ∗ child_i (rs -!! i) tπ' d g tid (l +ₗ union_offset i)
    | None   => ∃ bs, ⌜tπ = λ _, bt_leaf bs ∧ union_fchunks bs = rc⌝ ∗ union_whole_at l bs
                (* all the bytes: plain bytes, or gfbytes with gcells for cell entries *)
    end
  end
```

- `Owned m`: `union_lnode` with the children `ltype_obown o c false false lt m (pat_nth p j)`
  (`v = false`, `inv = false`, as today).
- `Uniq κ ξi`: `cpd_own κ ξi (union_ty UL (uftys tyl lts)) p (λ p', union_lnode … (Owned 0
  children))`, as the `UnionFieldLty` case (ltype.v:2741–2745).
- `ltype_obown`: `union_lnode` directly (byte-tree mode).
- **The passive children.** A `Some (OfTy u_j)` child that is not the focus owns only
  `ty_gho_own` of its value. The fact that its bytes decode to it is a pure fact about the
  recorded chunks `rc`. The chunks are exact: the rest is pinned by `urest_ok`, and the focus by
  `ufield_ok`/`umark_ok`, which is the overlay with byte prophecies. The extra conjunct says the
  focus has no byte prophecy when there are passive siblings (§5, F2), so `rc` is then the actual
  memory.
- **Several children over overlapping bytes** are the main point. Passive children own no bytes,
  so overlap is harmless. Their validity at `rc` is the condition of `union_fok` restricted to
  them. Cells: `union_fok` already forces cell entries to be apart from every other `Some` entry
  (`fields_apart`), so a cell child never overlaps another `Some` child (§5, F4).
- `inv`: the children are at `inv = false`, as today (D10).
- **Exact-bytes pins.** `ufield_ok`/`umark_ok`/`urest_ok` are unchanged and apply only to the
  focus. Without a focus, the node holds the whole bytes at the tree `bt_leaf bs`, as the leaf of
  `union_ty` does. The tree, the masks and the pins of `bown_obs.v`/`bmask_plug.v` then see one
  child, as today, or one leaf.

### 2.4 The frame of `PUnionF i` and the split law

```coq
pctx_ogown … (PUnionF UL tyl os i w K) x ζm q d g tid l :=
  ⌜pattern of x = that of os[i := Some]⌝ ∗
  [∗ j ≠ i | os +!! j = Some u_j] upassive j x.1 u_j (inl (PlaceIn (x.2 -!! j))) ∗
  union_rest UL 𝔄l i x.1 l ∗ pctx_ogown … K (union_get i x w) … (l +ₗ union_offset i)
```

**Split law** (the plug law at `PUnionF`, *(expected)*): frame ∗ hole ⊣⊢ node.
- With a non-`OfTy` hole, the right-hand side is the `ufocus = Some i` case, literally.
- With an `OfTy u_i` hole (no focus), the hole owns the bytes of field `i` and its ghost part. By
  `ufield_ok` and `uent_ok`, these bytes and the rest give `union_whole_at` at chunks `rc`, and
  the ghost part is `upassive i`.

So a hole may switch freely between "an `OfTy` field" and "the focus". This is how the generic
read, move and share rules apply at a field whose siblings are valid. The closers of the
accessors (`pctx_acc.v`) close the frame at the **old** chunks only. A closer that changes the
bytes needs `PctxUExcl K` (§3.3), because then there are no passive siblings to re-check.

### 2.5 Views (below a shared reference)

In a view every child is read-only, and guards are persistent, so **the view needs no focus
restriction**. `lty_view (UnionLty …)` is a guard of the frozen bytes of the whole union, plus the
view of each `Some` child at its offset, each with its guard derived from the union's guard
(`union_frz_field_grd`, a new lemma: the union's frozen bytes at `rc` give those of field `j` at
`uent_ok`). `lty_vin`: the pattern, and `lty_vin` of each `Some` child. Several fields can then be
unfolded in a view at once (§3.6).

### 2.6 Pool mode (`ushr = true`): fractional shares of the union's bytes

The focus mode (§2.3) allows at most one byte owner among the children. Several overlapping
fields shared at once need the union's bytes held **once** and guarded for **several independent
lifetimes**. The user's construction: share a fraction `own_frac γ q` instead of the bytes, and
get a guarded `↦b` by transitivity, through `own_frac γ q &&> ▷P`. The inheritance gives back the
fraction.

**The library** (src/guarding/lib/fractional.v):
- `frac_alloc2 N P : P ={E}=∗ ∃ γ, own_frac γ 1 ∗ □ (own_frac γ 1 ={↑N}=∗ ▷ P) ∗ (∀ q,
  own_frac γ q &&{↑N}&&> ▷ P)` (fractional.v:439);
- `frac_join`: `own_frac γ q1 ∗ own_frac γ q2 ⊣⊢ own_frac γ (q1 + q2)` (:393);
- `frac_guard`, `frac_withdraw` (:419, :401).

`frac_split_guard_in_half` (used in lft_contexts.v:97, place_res_rslv.v:81, place_memcpy.v:153,
place_deep.v:91) is the two-halves special case of the same construction. With
`N := NllftG`, the guards are at `↑NllftG`, the mask of `bytes_xgrd`. `Pu` (below) is timeless
(`bytes_frz_timeless`, own.v), so the `▷` of the guard is stripped as for the other timeless
guarded resources. **Fractions are recommended over counting permissions** (counting.v): halving
is enough, and nothing needs a count of the outstanding shares (D3).

**Where the pool lives: in the node.** The children only hold their own fraction, lent to their
lifetime. In pool mode the node interpretation (Owned, at `inr (rc, rs)`) is:

```coq
union_pnode UL tyl lts (rc, rs) tπ d g tid l :=
  ⌜upat rs = upat lts ∧ ulpool_ok lts⌝ ∗          (* Some children: OfTy or ShrBlocked (OfTy _) _ *)
  ∃ γ fbs q₀ (qs: fin n → Qp),
    ⌜union_fchunks fbs = rc ∧ tπ = λ _, bt_leaf fbs⌝ ∗                (* exact, constant tree *)
    ⌜q₀ + Σ_{j pooled} qs j = 1⌝ ∗
    (∀ q, own_frac γ q &&{↑NllftG}&&> ▷ Pu UL l fbs) ∗ □ (own_frac γ 1 ={↑NllftG}=∗ ▷ Pu UL l fbs) ∗
    own_frac γ q₀ ∗
    [∗ j | lts +!! j = Some (OfTy u_j)] upassive j rc u_j (rs -!! j) d g tid ∗
    [∗ j | lts +!! j = Some (ShrBlocked (OfTy u_j) α_j)] upooled γ (qs j) α_j j rc u_j (rs -!! j) d g tid l

Pu UL l fbs := ⌜thin_ptr_aligned …⌝ ∗ gfbytes l fbs ∗ gcells l (union_mty …) (union cells of fbs)
               (* the frozen bytes of the union, value-independent: the value-dependent facts
                  are the pure uent_ok of the children *)

upooled γ q α j rc ty r d g tid l :=                 (* a shared field of a pooled union *)
  ∃ y fbsj, ⌜r = inl (PlaceIn y) ∧ uent_ok rc j y ∧ fbsj = list_slice (union_offset j) (ty_bsize ty) fbs⌝ ∗
    bytes_xgrd (llft_alive α) (↑NllftG) 1 ty (l +ₗ union_offset j) y fbsj ∗   (* derived, below *)
    ty.(ty_shr) α y d g tid ∗
    ([†α] ={lazyB}=∗ own_frac γ q ∗ ty.(ty_gho_own) y d g tid)
```

- **The guard of a pooled child.** It is built at the share, once:
  `@[α] &&> own_frac γ q` (the lent fraction, turned into a guard as the shared-blocked leaves
  do), then `&&> ▷Pu` (the pool's guard), then `&&> bytes_frz ty_j (l +ₗ offset_j) y fbsj`
  (`union_frz_field_grd`: `Pu` contains the field's bytes and cells, and `uent_ok` gives
  `ty_fbytes`), all by `guards_transitive`. It is exactly the guard of `shr_blocked_owned_b`
  (ltype.v:1047). So the **shared view** of a pooled child is that of a shared-blocked leaf, and
  everything that only reads the guard and `ty_shr` works unchanged: reads through the reference,
  reshares at `α' ⊑ α`, and views. Only the inheritance differs: a fraction and the ghost part,
  instead of `ofty_owned_at`.
- **The single-byte-owner rule (D2).** Pool mode has **no byte owner among the children**: the
  pool owns the bytes. Focus mode keeps the rule of §2.3. A node is in one mode or the other,
  given by the flag, so the interpretation is deterministic. The pool never coexists with a focus,
  since the focus would own part of `Pu`.
- **No context step in pool mode.** `PUnionF` plugs `ushr = false`. Pooled children are reached
  only by union rules (§3.5). This also enforces the exclusivity of §3.3 structurally: in pool
  mode no rule holds `↦b`, and nothing can write or take `&mut`.
- **Exact bytes and frozen bytes.** All the pooled children are frozen at the same `fbs`, the
  bytes in the pool, so they agree on the chunks `rc = union_fchunks fbs`. The node's byte tree
  is the constant leaf `bt_leaf fbs`. Every child is `PlaceIn`, so no child has a byte prophecy:
  - **F2** is trivial in pool mode (no prophetic focus);
  - **F3** too: all masks are `None`, so the merge order is irrelevant.

  `ufield_ok`/`umark_ok`/`urest_ok` are not used in pool mode. The shared value is exact:
  `prfn_sval` of the node is its value (L5).
- **Cells.** `Pu` contains the `gcells` of the union's cell entries. A cell field is shared from
  the pool like any other field: its guard gives the cell's `bytes_frz`, which holds its `gcells`
  (`PCell::borrow(&u.c, perm)`). `union_fok` keeps cell fields apart from the other valid fields,
  so the cell part of `Pu` is never shared with an overlapping field. Invalidating a cell field
  in pool mode is not allowed (it would change `Pu`'s labels); leave pool mode first.
- **Unblocking in any order.** When `α_j` is dead, the pooled child's inheritance gives
  `own_frac γ (qs j)` and the ghost part. The child becomes `Some (OfTy u_j)` (passive), and
  `q₀ := q₀ + qs j` (`frac_join`). If no pooled child is left, `q₀ = 1`, and the node may leave
  pool mode: `own_frac γ 1 ={↑NllftG}=∗ ▷ Pu`, and `Pu` with the passive children is the no-focus
  case of §2.3 (`union_whole_at`). The lifetimes are **independent**: no `α_j ⊑ α_k` is needed,
  because each child holds its own fraction. A second share of an already shared field at an
  independent lifetime takes a new fraction (D3 (d)); a reshare at `α' ⊑ α_j` uses the child's
  guard.
- **A shared field next to merely valid fields** (the generalization the user asked about):
  yes. The passive children are unchanged in pool mode (ghost part and `uent_ok`). Their bytes are
  in `Pu`, which the node can still read through its own fraction `own_frac γ q₀`: guarded reads,
  the read bank (lang/heap.v), as reads through `&shr`. So in pool mode:
  - a valid field can be **read** by a union rule (`type_read_union_field_pool_instr`, §3.5);
  - it can be **moved out** (`ptr::read`): the ghost part is taken, the bytes are read through
    the guard, and the child becomes `None`; `Pu` does not change;
  - it can be **shared** from the pool at any time.

  A single shared field with no other valid field is the same construction with one child, so
  field-level shares of union fields always use the pool, for one uniform route (D14).
- **Uniq mode and the lender.** In `Uniq κ ξi` the pool node is the body of `cpd_own`, in
  `Owned 0` mode, as in focus mode. The lender's fold (`owned_bytes_unblock`, `lty_uknode`): a
  pooled node is foldable once all its lifetimes are dead (they are `⊑ κ`). The fold runs the
  inheritances lazily, joins the fractions, withdraws `Pu`, and folds the leaf, as for a
  shared-blocked leaf (`lty_uknode` admits `ShrBlocked` at `UIn`). Pool mode below `&uniq` is
  stage S5b (D15).
- **Views and `inv`.** The view of a pool node is the view of the folded union (the guard of `Pu`
  through `q₀`'s guard) and the shared views of its children. `inv` is irrelevant: there are no
  `Moved` leaves in pool mode.

## 3. Rules

`K[·]` is `pctx_plug K ·` for a value-rooted place `p ◁ₗ …`. The own-rooted `p ◁ₗown{n}` forms
are the instances at `POwn n K`, as today. `x` is the root value and `y := pctx_get K x.1 =
(rc, os)`. `UnionLty UL tyl lts` without a flag abbreviates `UnionLty UL tyl false lts` (focus
mode). `uleaves tyl vm` is the child list `Some (OfTy (tyl +!! j))` where `vm j = true`, and
`None` elsewhere.

### 3.1 Unfold and fold (replace R2, R3; R1 and R4 are deleted)

- **(U) Unfold** `type_unfold_{v,o}place_union_instr`:
  `K[OfTy (union_ty UL tyl)] ⇝ K[UnionLty UL tyl (uleaves tyl vm)]`.
  - In any mode (`PctxNoShr K`), including below `&uniq`.
  - Spec precondition: `upat y.2 = vm`. **The value is unchanged.**
  - No `uothers_nocell`: nothing is dropped.
  - It is an instance of `type_change_vplace_instr` with `f = (=)`. Below `&uniq` it is a pure
    body conversion, as `struct_ofty_unfold_uniq`. The borrow's state does not change, because
    the denotation is the same (§4).
- **(F) Fold** `type_fold_{v,o}place_union_instr`:
  `K[UnionLty UL tyl lts] ⇝ K[OfTy (union_ty UL (uftys tyl lts))]`.
  - Side condition: every `Some` child is a leaf `OfTy u_j` (`lts_leaves lts`). Cells need no
    `NoCell`: the node with no focus holds the whole bytes, with the `gcells` of its cell
    entries.
  - **The value is unchanged.** It is an instance of `type_change_vplace_instr` with `f = (=)`.
- Convenience corollary **(U1)**, "unfold at `i` only": invalidate all `j ≠ i` on the leaf
  (§3.2), then (U) at `{i}`. Precondition `is_Some (os i)`; value `(rc, ponly i (os i))`, which
  is the old R2+R3 net effect, now explicit.

### 3.2 Invalidate a field (`Some lt_j → None`)

- **(I) Node form** `type_union_invalidate_{v,o}place_instr`:
  `K[UnionLty UL tyl lts] ⇝ K[UnionLty UL tyl (hlist_set lts j None)]` if `lts +!! j = Some lt_j`.
  - Side conditions: `lty_forget lt_j` (lty_forget.v: it owns its bytes, with no blocked,
    shared-blocked or reserved leaf), `lty_sized lt_j`, and `syn_nocell (𝔄l !!ₗ j) ∨` the cell
    condition of today's R1 (`uall_nocell`, F4).
  - Value: entry `j := None`. The chunks are unchanged: the bytes stay, and the field's ghost part
    is leaked. Union fields are never dropped in Rust (`ManuallyDrop`), as `union_resolve`
    already assumes. The bytes of `lt_j` (its `lty_forget` memory, `lty_omem`-like) return to the
    node.
  - Below `&uniq`, the denotation changes (entry `j` becomes `None`). This needs the ghost
    update of the pinned state that R2 does today (`type_change_vplace_gen_instr`,
    `cpd_unfold_uniq_gen`).
- **(IL) Leaf form** `type_union_invalidate_leaf_instr`: on `K[OfTy (union_ty UL tyl)]`, set
  the entries of a set `J` to `None`. This is (U), then (I) for each `j ∈ J`, then (F). It is
  the step that replaces "the other entries become stale, then the fold resets them".

### 3.3 Writes, memcpy, `&mut`: the exclusivity premise

```coq
(* lpath.v: every PUnionF step between the hole and the nearest pointer step above it has
   all other fields None (the steps below a pointer are in another byte region). *)
Fixpoint pctx_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  (* a union above a pointer step of K is in another byte region than the hole *)
  | PUnionF _ _ os i _ K =>
      (pctx_hasptr K || hall_except i (λ _ o, is_None o) os) && pctx_uexcl K
  | POwn _ K | PUniq _ K | PShr _ K | PResUniq _ K
  | GPField _ _ _ K _ | PSum _ _ _ _ K | POpened _ _ _ K | (slice steps) K => pctx_uexcl K
  end.
Class PctxUExcl K := pctx_uexcl_holds : pctx_uexcl K = true.   (* instances by computation *)
```

Contexts are written root-to-hole (`PUnionF … K` has the hole inside `K`). A `PUnionF` step
counts only if no pointer step lies between it and the hole (`pctx_hasptr K`, lpath.v:2721).
This is the region of `pctx_in_region`/`pctx_bset` (D4).

- **Writes** (`type_write_place_instr`, place_write.v): `pctx_wty_keep` (place_write.v:66) gets
  the premise `PctxUExcl K`, so `pctx_wty_same`, `pctx_wty_moved` and `pctx_wty_res` get it too.
  It is solved by instance resolution in every existing use; no example writes through a valid
  sibling. `pctx_wty_retype` needs `pctx_no_sum K`, which already excludes `PUnionF`.
- **Memcpy into a place** (place_memcpy.v): the same premise, through `pctx_wty` or a direct
  `PctxUExcl` argument.
- **`&mut` borrows**: `pctx_uniq_bor_ok K := (…today…) && pctx_uexcl K` (place_puniq.v:1846). It
  is a boolean decided by computation, so the statements of the borrow rules do not change.
- The same applies to two-phase borrows (`RsvBlocked`: activation is mutable) and droppable
  borrows (`DropBlocked`), which take `pctx_uniq_bor_ok` or need the premise added.
- **Not required for:** reads (`type_read_place_instr`), moves (the bytes do not change, and the
  `Moved` leaf keeps them), shared borrows (the bytes are frozen), and writes **below a pointer**
  inside a field (`*u.b = 5` for `b: ManuallyDrop<Box<T>>`), since the region ends at the
  pointer.
- **Leaf write U-6** (`type_write_union_field_instr`): **statement unchanged**. It is (IL) of all
  entries, then (W0), then (F), or it keeps its current proof (D9).

### 3.4 Making a field valid

- **(W0) Write into an all-invalid union** `type_write_union_empty_instr` (replaces R1 + write +
  R3/R4):
  `K[UnionLty UL tyl (hnone)]; pb ◁ᵥ tyl +!! i ⇝ K[UnionLty UL tyl (hsingle i (OfTy (tyl +!! i)))]`.
  - It works in any mode, also below `&uniq`, because no `Moved` leaf appears. Program
    `pctx_vexpr K p +ₗ #(union_offset i) <-{…} pb`.
  - Spec `∀ fb, syn_fbytes_ok b fb → is_Some (syn_val (union_merge rc i fb, ponly i (Some b)))
    → post (pctx_bset K (pctx_set K x (union_merge rc i fb, ponly i (Some b))) (union_offset i)
    fb)`. This is U-6's spec.
  - No junk value. Hence no `MovedF`/`inv = false` producer under unions (D5).
- **(V) Validate by transmute** `type_union_validate_instr` (optional, D6): `None → Some (OfTy
  ty_j)`.
  - Conditions:
    - the union has no focus (all its `Some` children are leaves), since its chunks are then the
      memory (F5);
    - `ty_j` has no ghost ownership (a class `GhoFree ty := ∀ x d g tid, ty_gho_own x d g tid ⊣⊢
      True`, with instances for `int_ty`, `bool_ty`, and structs and arrays of them);
    - spec `∃ z, uent_ok rc j z`, with the post `∀ z, uent_ok rc j z → post (… (rc, pset os j
      (Some z)))`.
  - The value is determined: decoding is a function, and `syn_val` is injective on these types.
  - This is Rust's "read another field" (`u.b` after writing `u.a`). It is possible only because
    the chunks are exact.
- **Optional** (D5): "materialize" `None → Some (Moved ty_i)` for in-place initialization of
  sub-fields of an invalid field, below no `&uniq`, with a junk value as in R1. Not recommended.

### 3.5 Reads, moves, shared borrows of a field

- **Reads** (by copy): the generic rule at the hole of `K ∘ PUnionF i` (`Copy ty_i`), with any
  passive siblings and no premise. Or, without unfolding, an optional leaf rule
  `type_read_union_field_instr`: on `OfTy (union_ty UL tyl)` with `os i = Some z`, read field
  `i` at its offset, at any hole including below `&uniq`.
- **Moves** (`ManuallyDrop::take`, `ptr::read`): the generic move at the hole. The child becomes
  `Some (Moved ty_i)` at `inv = false`. Then (I) makes it `None` and (F) folds. **New:** this
  also works below `&uniq` (`ManuallyDrop::take(&mut (*p).a)`), because the lender folds a `None`
  field (F9).
- **Field shares go through the pool** (§2.6; D3 (a)).
  - **(S) Share a field** `type_share_union_field_instr`: from `K[UnionLty UL tyl b lts]` with
    `lts +!! i = Some (OfTy ty_i)` and no focus (all `Some` children are leaves, or `b = true`),
    produce `v ◁ᵥ &shr{α} ty_i` and `K[UnionLty UL tyl true (lts[i := Some (ShrBlocked (OfTy
    ty_i) α)])]`.
    - Program: `&ˢ (pctx_vexpr K p +ₗ #(union_offset i))`. The value is unchanged, and the
      reference is at `(location, os i)` (exact).
    - If `b = false`, the rule first deposits `Pu` (`frac_alloc2`).
    - It then halves the node's fraction, lends one half to `α`, and shares the field's ghost
      part (`ty_share`, `d` steps, as the generic share rule).
    - Premises as for `type_share_vplace_noshr` (place_share.v:461): `PctxNoShr K`,
      `PctxVRoot K`, `pctx_uend K = None` (stage S5a; below `&uniq` in S5b), `α` alive and
      `α ⊑ pctx_blft K`.
    - No premise relates `α` to the other shared fields.
  - **(S′) Share a field again at an independent lifetime**: the same rule on a child
    `Some (ShrBlocked (OfTy ty_i) α)`, with a new fraction. The child then needs two lifetimes, so
    this needs a list of lifetimes per child (D3 (d), optional). The **reshare** at `α' ⊑ α` needs
    nothing new: the child's guard and `ty_shr` give `&shr{α'} ty_i`
    (`type_reshare_union_field_instr`).
  - **(UB) Unblock a field** `unblock_tctx_vplace_union_pool`: `[†α]` given, the child becomes
    `Some (OfTy ty_i)`, and the fraction returns to the node (any order). The variant for the last
    pooled child also leaves pool mode (`b := false`), or there is a separate rule
    `type_union_pool_close_instr`.
  - **(RP) Read a valid field in pool mode** `type_read_union_field_pool_instr` (`Copy ty_j`): a
    guarded read of field `j`'s bytes through the node's own fraction, which works while other
    fields are shared (Rust's `let a = &u.x; let v = u.y;`). There is an optional move-out variant
    (§2.6).
  - The generic share rules at the hole of `K ∘ PUnionF i` with a **direct leaf** hole are
    excluded (`pctx_shr_bor_ok` false there, D14), so that the pool is the only route for
    field-level shares. Shares of **deeper** subplaces of a field (`&u.s.x`) stay generic, in
    focus mode: the field `s` is the focus, and they need its siblings passive or `None`.
- **Shared borrows through the union shared as a whole** (the second route, unchanged from
  revision 1):
  1. Share the union as a whole at `κ`: `type_share_place_instr`/`type_share_place_ucomp_instr`
     on the leaf, or on `UnionLty` with leaf children. The place becomes
     `ShrBlocked (OfTy U) κ` or `ShrBlocked (UnionLty …) κ`.
  2. Take each field reference by `type_share_proj_ushrblk_instr` (place_proj_rules.v:687) at
     `α ⊑ κ`, with `α = κ` allowed, or through the shared view (`tctx_shr_to_view` and the view
     unfold of §3.6).
  - Both references can be at the same `κ`, or at independent `α₁, α₂ ⊑ κ`.
  - Since unions are exact, `prfn_sval` gives the reference at the value of the place, and
    `tyexact` works (§3.7).
  - Reading `u.y` while `&u.x` lives (Rust allows it) is `type_read_proj_ushrblk_instr`
    (place_proj_rules.v:632) on the shared-blocked union.

### 3.6 Views

`tctx_unfold_vplace_shr_union` and `type_unfold_vplace_shr_union_instr` are restated as
`ShrLty (K[OfTy U]) κ ⇝ ShrLty (K[UnionLty UL tyl (uleaves tyl vm)]) κ`. The precondition is
`∀ j, vm j → is_Some (os j)`, and the value is unchanged. In a view, `None` children are
harmless: nothing is owned, and the view of a `None` field is `True`. So `vm` may be any subset of
the valid fields, and several fields are unfolded at once. The fold of a view is the converse
(new, cheap).

### 3.7 MkUnion, resolution, forget, drop, subtyping, shared places

- **MkUnion** (`type_mk_union_instr`, `type_mk_union_cell_instr`, `ucanon`, `ucanon_f`,
  canonical labels, `reg_wf`): value-level. **Unchanged.**
- **Forget** (`lty_forget`, lty_forget.v:40): the `UnionLty` case is "every `Some` child is
  sized and forgettable". The forget rule's post is `Moved (lty_fold lt)` as today.
- **Resolve**: `union_resolve` is unchanged (the folded leaf). Place resolution (`lty_res`) of a
  `UnionLty`: resolve the `Some` children, or leak them (`resolve_just`).
- **Drop**: the elaborated drop has no union node, and needs none, because Rust never drops
  union fields. A `UnionLty` is ended by `edt_ok_dead` (`lty_forget`) or folded first and dropped
  as a leaf (`EStatic`).
- **Freeing** (`lty_mfreeb`, place_resolve.v:288): stays `false`; fold first (D12).
- **Subtyping**: `union_subtype` is unchanged. Field subtyping inside an unfolded union uses the
  generic rules at the hole. The passive siblings' types `u_j` change only by entering them.
- **Lender fold** (`lty_uknode`, `lty_uok`, `owned_bytes_unblock`, ltype.v:5136, :5149, :6765):
  - `UnionLty` is foldable when every `Some` child is foldable. `None` is trivially foldable.
    `Moved` is still not foldable at `UIn`; invalidate it first.
  - Cells: as today, through `lty_uknode`.
  - The union case of `owned_bytes_unblock` folds the focus as today. Passive children add their
    ghost parts and their `uent_ok` facts at the chunks of the folded value.
- **Shared places (P3)**:
  - `prfn_sval` at a `UnionLty` refinement `inr (rc, rs)` becomes `y.1 = rc ∧ ∀ j, (rs -!! j,
    y.2 -!! j)` both `None`, or `Some r`/`Some z` with `prfn_sval r z`.
  - `prfn_sval_union` becomes `∃ zs, … ∧ y = (rc, zs)`, with the pattern of `rs`.
  - Since the value has no stale entries, `lty_rfn_sval_exact` (lty_wf.v:1494) **holds at
    unions**.
  - So unions can enter `lty_shrinb false`, `lty_vcleaf` and `lty_vcl` (for `lty_vcl`, the
    remaining condition of exact-bytes.md §9.5 on `res_upers` still applies). The union
    exception of `lty_sagree` (place_proj_rules.v:796) can be dropped.
  - **This closes the open decision of exact-bytes.md §9.8**: option (c), "an invariant on union
    values", is the invariant of §2.2, and options (a)/(b) are superseded.
  - `share_whole_union`, `share_whole_union_field` and `share_whole_uniq_cpd_union_field` get the
    exact post: the reference at `pctx_get K x.1`.
  - `lty_ucpd`/`lty_shrinb true` are unchanged.

## 4. Why the stale data disappears: the fold and unfold laws are equalities

Today the value of a union unfolded at `i` is `(rc, os)`, and only `rc` and `os i` are tied to
the place. R2 is the identity on values, but R3 maps `(rc, os) ↦ (rc, ponly i (os i))`. So
`R3 ∘ R2 ≠ id` whenever another entry is `Some`, and `pctx_bset` can leave the stale `os j` out
of agreement with the merged chunks. The laws below *(expected)* replace that:

- **(L1) Refinement of leaves.** If `upat x.2 = vm`, then `lty_rfn (UnionLty UL tyl (uleaves tyl
  vm)) x ζm q = prfn_unionl x.1 (pmap (λ _, option_map (inl ∘ PlaceIn)) x.2)`, and
  `prfn_den (that) = vπ x`. The chunks are unchanged, because the masks of `PlaceIn` leaves are
  all `None`, and the entries are `vπ` of the entries.
- **(L2) Interpretation.** For every mode `k` and pattern: `ltype_own (UnionLty UL tyl (uleaves
  tyl vm)) k (lty_pat …) (lty_rfn … x …) ⊣⊢ ltype_own (OfTy (union_ty UL tyl)) k PatLeaf (inl
  (PlaceIn x))`.
  - In `Owned`: the no-focus case of `union_lnode` is the leaf of `union_ty`: the whole bytes at
    chunks `rc`, and `[∗ j] ty_gho_own` of the `Some` entries. `uent_ok` for all `j` is
    `union_fok`/`union_val` (syn_type.v:978, :1024), and `uftys tyl (uleaves tyl vm) = tyl`.
  - In `Uniq`: both are `cpd_own` of the same type, at the same denotation (L1), so the
    conversion is `cpd_unfold_uniq`, **without a state change**.
- **(L3) Round trip.** `(F) ∘ (U) = id` and `(U) ∘ (F) = id`, on place types and values.
- **(L4) Context step.**
  - `pctx_get (PUnionF … i w K) (pctx_set … x y) = y`.
  - `pctx_set (PUnionF … i w K) x (pctx_get … x) = x` (under `pctx_in`).
  - Under `PctxUExcl`, `pctx_bset (PUnionF …) (pctx_set … x y) o fb = (union_merge_at … rc …
    fb, ponly i (Some (pctx_bset K y o fb)))`, which is exactly the value that (F) folds. No
    reset step is needed.
- **(L5) Shared value.** `prfn_sval (lty_rfn (UnionLty …) x ζm q) y → y = x` (the union case of
  `lty_rfn_sval_exact`).

The only value changes are those of real state changes: (I) and (IL) set entries to `None`
(fields made invalid), (W0)/U-6/writes merge bytes into the chunks, and (V) adds an entry.

## 5. Soundness flags

- **F1 — overlapping valid children and bytes (the central one).** Two children whose fields
  overlap cannot both own their bytes: the byte points-to has no fractions (`heap_mapsto_bytes`,
  lang/heap.v:110), and sharing goes through guards of frozen bytes. Resolution: at most one
  non-`OfTy` `Some` child (`ufocus_ok`), and the others passive (ghost and pure validity at the
  chunks).
  - With the *generic* `ShrBlocked` leaf, two field-level shared children cannot coexist: each
    inheritance gives back its whole field's bytes, and the two overlap.
  - The **pool mode** (§2.6) represents
    `UnionLty UL tyl true [Some (ShrBlocked (OfTy X) κ₁); Some (ShrBlocked (OfTy Y) κ₂)]`. The
    bytes are held once, in a fraction storage. Each child holds a fraction, with the same guard
    and shared view as a shared-blocked leaf, and an inheritance that returns the fraction.
  - Soundness argument: `own_frac γ q` for different children are separable (`frac_join`), the
    pool's guard is persistent (`∀ q, own_frac γ q &&> ▷Pu`), and `Pu` is withdrawn only with
    `own_frac γ 1`, i.e. after every lent fraction is back. Nothing holds `↦b` while any
    fraction is lent, so no write can happen.
- **F2 — passive siblings and a prophetic focus.** A passive sibling is valid at the recorded
  chunks `rc`. The memory equals `rc` overlaid with the focus's byte prophecies. So the node
  requires the focus's mask to be all `None` when there are passive siblings (§2.3).
  - The rules that create prophetic leaves inside the region (`&mut`, two-phase and droppable
    borrows, nested borrows of sub-fields) all need `PctxUExcl`, so they never meet passive
    siblings.
  - A `ShrBlocked` focus has constant bytes (`shr_blocked_owned_b`, ltype.v:1047), and so does a
    `Moved` focus (`bt_leaf`).
- **F3 — masks of several children.** `prfn_bmask`/`prfn_uchunks` must merge the children's
  masks with "`Some` wins". Inserting the masks of the children one after another
  (`list_inserts`, the current `bmask_at`) would let a passive child's `None` mask erase the
  focus's prophecies.
- **F4 — cells in unions.** `union_fok` makes cell entries apart from all other `Some` entries.
  So a cell child never overlaps another valid child, and the labels in the chunks lie in cell
  fields only (`ulabels_okb`). Invalidating a valid cell field (I) would leave labels in the
  chunks outside any cell entry, so (I) at a cell field needs today's R1 treatment: the cell's
  bytes are made plain (`uall_nocell`/`uothers_nocell` stay, as side conditions of (I)/(IL)).
  MkUnion with cells is unchanged.
- **F5 — `&mut` of a field while the others are `None`.** This is today's design: the borrower
  owns the field's bytes, and the node owns the rest (`urest_ok` ∀ `fb`). After the borrow ends,
  the chunks are the merge. (V) must not run while the focus is prophetic: it requires no focus.
- **F6 — reading field `j` through a shared borrow while field `i` is shared too.**
  - In pool mode, field `j` is a pooled child (shared) or passive. Its reference's guard is
    derived from `Pu` through its own fraction. A passive `j` is read by (RP) through the node's
    fraction. Overlapping guards of `Pu` are sound, since guards are persistent.
  - In focus mode, a direct-leaf share is excluded (D14), so the case "focus `ShrBlocked`, sibling
    passive" arises only for a deep subplace share (`&u.s.x`). There sibling `j` cannot be
    entered, because its bytes are partly in the borrow. This is a limitation, not unsoundness.
  - **New flag F11 — the pool and value changes.** `Pu` is value-independent: raw frozen bytes
    and cells, with the value facts as pure `uent_ok` in the node. So invalidating a passive
    field in pool mode is fine. Writes, (W0), (V) and cell invalidation are not available there
    (they need `↦b` or change `Pu`).
  - **F12 — `▷` in the pool guard.** `frac_guard` gives `▷ Pu`. `Pu` is timeless, so the later is
    stripped (`guards_later_absorb`-style, as the existing users of `frac_split_guard_in_half`
    do with timeless resources). If a needed lemma is missing, add it at the guarding layer.
  - Through the whole-union share: the union's frozen bytes at `κ` give a guard of each field's
    bytes (`union_frz_field_grd`). `ty_shr` of `union_ty` is the conjunction over the `Some`
    entries, so both fields are readable at once.
  - Guards are persistent, so overlapping guards are sound.
- **F7 — niche and discriminant.** Unions are `PBAny` (no reads, no niche), and an enclosing
  enum never reads into a union's bytes. `inv = false` below union fields stays correct, and with
  R1 gone it is no longer needed for junk bytes. It is kept for simplicity (D10). Decoding a union
  always succeeds, so a `None` child imposes nothing on the bytes.
- **F8 — below `&uniq`.** (U)/(F) no longer change the borrow's denotation; they are pure body
  conversions. (I) and (W0) do, and they use the pinned-state ghost update that R2 and U-6 use
  today. The final value of a `&mut U` then has `None` at invalidated fields, which is the
  intended prophecy.
- **F9 — the lender's fold with several children and `None`.** `None` is foldable, and passive
  children are leaves. This makes moving out of a field below `&mut` foldable, which `Moved` is
  not today. The fold's denotation is `(prfn_uchunks rc rs, entries)`, with no junk at moved
  fields.
- **F10 — Rust faithfulness.** Rust's borrow checker treats all fields of a union as overlapping
  whatever the layout, and `PctxUExcl` does the same. Rust allows `&u.x` with `&u.y` (at independent lifetimes), and
  `&u.x` with a read of `u.y`: both are supported at the field level by the pool mode (§2.6, (S),
  (RP)), and also through the whole-union share. Rust rejects `&mut u.x` with any other borrow of `u`: `PctxUExcl` rejects it.

## 6. Migration: what is replaced, every changed public statement

### 6.1 Replaced or deleted

- `UnionFieldLty` → `UnionLty`; `PUnion` → `PUnionF`. Every case (§6.3 counts).
- R1 `type_unfold_{v,o}place_union_moved_instr`, R4 `type_fold_{v,o}place_union_moved_instr`:
  **deleted**. Use (I)/(IL) and (W0); for a moved-out field, the generic move, then (I), then (F).
- `hole_wconv`, `hole_wconv_union_unfold_moved`/`_fold_moved` (place_union.v:489–666),
  `tctx_oplace_change_whole`, `tctx_vplace_change_whole`, and `lty_wfg_unfold_union_moved`: only
  used by R1/R4. Delete them, unless another user is found (`tools/unused_items.py`).
- `union_node`/`union_bnode` → `union_lnode`. `union_rest`, `urest_ok`, `ufield_ok`, `ufield_pin`
  and `umark_ok` are kept (focus). `uent_ok` and `upassive` are new.
- `prfn_union` → `prfn_unionl`. `psum_ponly` is no longer used by unions.
- The stale-entries convention (unions.md U-5) is deleted with its comments (lpath.v:656,
  union.v:280). `union_get`/`union_put` are kept, with new comments.
- The `UnionFieldLty` cases of `lty_vin`, `lty_view` (`view_union`), `lty_uknode`, `lty_uok`,
  `lty_uniq_bor_ok`, `lty_shr_bor_ok`, `lty_cfacts`, `lty_scnt`, `lty_forget`, `lty_mfreeb`,
  `lty_omem_gen`, `lty_sbl`, `share_view_stmt`, `lty_nblkin`, `lty_feq`, `lty_otoks`, and the
  `PUnion` cases of every `pctx_*` function: restated.

### 6.2 Public statements that change (manifest items and other user-visible lemmas)

| item | change |
|---|---|
| `type_unfold_vplace_union_instr`, `type_unfold_oplace_union_instr` (R2) | result `UnionLty UL tyl (uleaves tyl vm)` instead of `UnionFieldLty UL tyl i (OfTy ty_i)`; precondition `upat … = vm` instead of `is_Some (os i) ∧ uothers_nocell i` |
| `type_fold_vplace_union_instr`, `type_fold_oplace_union_instr` (R3) | source `UnionLty UL tyl lts` with leaf children; post value **unchanged** instead of `(rc, ponly i (Some z))` |
| `type_unfold_vplace_union_moved_instr`, `…_oplace…` (R1) | **deleted** |
| `type_fold_vplace_union_moved_instr`, `…_oplace…` (R4) | **deleted** |
| `type_write_union_field_instr` (U-6) | **unchanged** |
| `tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr` | result `UnionLty … (uleaves tyl vm)`; precondition `∀ j, vm j → is_Some (os j)` |
| `pctx_shr_bor_ok` (definition, D14) | false at a hole that is a direct union field leaf; rule statements unchanged |
| new (pool mode) | `type_share_union_field_instr` (S), `type_reshare_union_field_instr`, `unblock_tctx_vplace_union_pool` (UB), `type_union_pool_close_instr`, `type_read_union_field_pool_instr` (RP); `UnionLty` gains the flag `ushr` |
| new | `type_union_invalidate_{v,o}place_instr` (I), `type_union_invalidate_leaf_instr` (IL), `type_write_union_empty_instr` (W0), `type_fold_vplace_shr_union` (view fold), optional `type_union_validate_instr` (V), optional `type_read_union_field_instr` |
| `pctx_wty_keep` (constructor), `pctx_wty_same`, `pctx_wty_moved`, `pctx_wty_res` | new premise `PctxUExcl K` (class; solved by instances, so `by apply pctx_wty_same` keeps working) |
| `pctx_uniq_bor_ok` (definition) | `… && pctx_uexcl K`; rule statements unchanged |
| two-phase / droppable borrow creation rules | the same premise, if they do not already take `pctx_uniq_bor_ok` (check in stage 3) |
| memcpy-into rules (place_memcpy.v) | `PctxUExcl K` |
| `lty_forget` (definition) | the union case: all `Some` children |
| `pctx_bset`, `pctx_owned`, `pctx_hinv` (printed definitions) | the `PUnionF` case; the text of `pctx_hinv` is unchanged |
| `prfn_sval` (definition) | the union case: all entries, exact |
| `lty_shrinb` (definition and its manifest text) | unions may appear at `false` (exact); "unions at a field" becomes "unfolded unions" |
| `lty_sagree` | the union exception is dropped (optional, stage 4) |
| manifest section "Unions" (manifest.txt:1127–1151) | rewritten |
| examples (`compound_box_union.v`) | `share_whole_union`, `share_whole_union_field`, `share_whole_uniq_cpd_union_field`: more precise posts (exact) |
| examples (union.v, union_cells.v, union_box.v, union_nested.v, union_tail.v, opened.v) | proofs change. Specs: the same (the old R3's "others `None`" is now an explicit (IL)) except where noted in stage 4; `write_read`/`set_b` lose the junk-value step |

Weaker premises or more precise posts (allowed without asking): R3's post, the view rules'
precondition, the exact share examples. **Shape changes the user must approve**: the R2/R3
place types, the deletion of R1/R4, and the `PctxUExcl` premise on `pctx_wty_*` and memcpy.

### 6.3 Size

There are about 210 occurrences of `UnionFieldLty`/`PUnion` in 26 `.v` files outside the
examples:

| file | occurrences |
|---|---|
| lpath.v | 54 |
| place_union.v | 44 (rewritten) |
| ltype.v | 26, plus the node definitions and the `owned_bytes_unblock` case |
| pctx_acc.v | 23 |
| lty_wf.v | 10 |
| bown_obs.v | 6 (heavy: exact observations of the union node) |
| place_share.v | 6 |
| place_read.v | 5 |
| place_res_view.v, place_pshr.v, pctx_tree.v | 4 each |
| bmask_plug.v, place_fat.v, place_resolve.v, lty_forget.v | 2–3 each |
| others | 1 each |

The examples have about 40 uses in 6 files (about 1,900 lines). Most cases go from "one child"
(`SumLty`-like) to "a list of optional children" (`GStructLty`/`SumAnyLty`-like), with an
`hlist` induction. This is more than a rename.

## 7. Cost, risk, staged plan

On a dedicated branch (`union-places`), with one merge into `memory-model` after all stages.
`make -j16 vos && make -j16 vok` is the clean build of each stage. A full `make clean && make
-j16` and `make interface-axioms` run before the merge.

| stage | content | days | risk |
|---|---|---|---|
| S1 | `UnionLty`, `PUnionF`, refinement (`plist option`), `upat`, `mask_merge`, `lty_ind'`, all structural cases (`lty_*`, `pctx_*`), `union_lnode` and the three interpretations, `lty_vin`/view. Delete R1/R4 and the stale convention. Check the nested inductive first. | 4–6 | medium (volume; the `hlist option` inductions) |
| S2 | Laws: the split law of `PUnionF` with passive siblings; `pctx_acc.v` accessors and closers (`PctxUExcl` on the byte-changing closers); `pctx_tree.v`, `bmask_plug.v`, `bown_obs.v` (exact observations with passive siblings and no focus); `owned_bytes_unblock`; `place_share_comp.v` (union case: no focus, exact). | 5–7 | **high**: frames with passive siblings and the "no focus" case in exact-bytes observations |
| S3 | Rules: (U), (F), (I), (IL), (W0), U-6 reproved or kept, view unfold/fold, `PctxUExcl` into `pctx_wty_keep`, `pctx_uniq_bor_ok`, memcpy and two-phase; optional (V), leaf read. | 3–4 | medium |
| S5a | Pool mode, owned (below no `&uniq`): the `ushr` flag cases, `union_pnode`, `Pu`, `upooled`, `union_frz_field_grd`, the guard chain; rules (S), reshare, (UB) and pool close, (RP), optional move-out; `pctx_shr_bor_ok` excludes direct union leaves (D14); examples `&u.x`/`&u.y` at independent lifetimes, ended in both orders, a cell field shared next to a valid field. | 3–4 | medium: new resource layer (fractions), but local to the node; the shared view reuses `shr_blocked_owned_b`'s guard form |
| S5b | Pool mode inside `&uniq` referents (`Uniq` body), and the lender's fold of a pool node (`owned_bytes_unblock`). | 1–2 | medium |
| S4 | Examples (all union examples; new: `&u.x` and `&u.y` through the whole-union share, take below `&mut`, two valid fields unfolded and read, optional transmute read); P3 integration (`lty_rfn_sval_exact` at unions, unions in `lty_shrinb false`/`lty_vcleaf`, `lty_sagree`); manifest, interface, axioms; unions.md, union-followups.md and exact-bytes.md §9.8 marked superseded. | 3–4 | low–medium |

Total: **19–27 working days** (S1–S4 15–21, S5 4–6). The order is S1, S2, S3, S5a, S4 (the
examples include the pool), then S5b. S5b can be deferred: without it, field shares below
`&uniq` use the whole-union route.

- **Fallback inside the plan** (D4 (b)): `PUnionF` only for exclusive unions (no `os`; siblings
  always `None`). The frames are then today's, which saves about 3 days of S2. The cost: reads,
  moves and field-level shares of a union with valid siblings need the leaf rules or (IL) first.
- **Cheap alternative** (D1 (b)): keep `UnionFieldLty` and add the invariant "the other entries
  are `None`" to the node. R2 then has an (IL) step built in, `lty_rfn_sval_exact` holds, and P3
  closes. There are no multiple children and no new capabilities. About 2–3 days. This is
  exact-bytes.md §9.8 (c).

## 8. Open decisions, with recommendations

- **D1 — scope.**
  - (a) The full redesign (this document).
  - (b) The no-stale invariant on `UnionFieldLty` only.

  **Recommend (a)**, which the user asked for. It gives exactness, real multi-field unfolds,
  moves below `&mut`, and clean laws. (b) is the fallback if the budget is short.
- **D2 — bytes with several valid children.**
  - (a) One focus, the other `Some` children passive `OfTy` (§2.3).
  - (b) Several non-passive children whose fields are pairwise apart (`fields_apart`, layout
    computed).
  - (c) A fraction storage for the union's bytes, so that field-level shared children have
    independent lifetimes.

  **Recommend (a) and (c) together, as two modes** (revision 2): (a) is focus mode, for
  writes, `&mut`, moves and deep places; (c) is pool mode, for field-level shares (§2.6). (b) is
  a later generalization, useful for unions with disjoint fields, which are rare.
- **D3 — `&u.x` and `&u.y` at once (revised).**
  - (a) **Pool mode with fractions** (§2.6; the user's construction):
    - the pool lives in the node (`sto_frac γ Pu`, the node's `own_frac γ q₀`);
    - each shared field child lends `own_frac γ q_j` to `α_j`, and its guard is
      `@[α_j] &&> own_frac γ q_j &&> ▷Pu &&> field bytes`;
    - its inheritance returns the fraction, the fractions return in any order, and the last
      return allows withdrawing `Pu`;
    - lifetimes are independent; shared fields coexist with passive (merely valid) fields, which
      can be read (RP) and moved out;
    - cells work (`Pu` holds the cells, and cell fields are apart).
  - (a′) Counting permissions (guarding/lib/counting.v) instead of fractions. Equivalent here;
    fractions are already used for this pattern (`frac_split_guard_in_half`) and halving needs
    no counter.
  - (b) The whole-union share plus projections (revision 1). It stays as a second route, with no
    extra cost.
  - (c) Field-level secondary shares at nested lifetimes (revision 1's option). Superseded by
    (a).
  - (d) Several shares of the **same** field at independent lifetimes: a list of lifetimes (and
    fractions) per pooled child. It is optional; reshares at `α' ⊑ α` need nothing.

  **Recommend (a) with fractions**, keeping (b). (d) only if an example needs it.
- **D13 — how the mode is recorded.**
  - (a) A flag `ushr: bool` on `UnionLty`.
  - (b) A separate constructor `UnionPoolLty` (twice the cases).
  - (c) Inferred: pool mode iff some child is `ShrBlocked (OfTy _) _`. This is ambiguous with a
    generic shared-blocked focus.

  **Recommend (a)**: the interpretation is deterministic, `PUnionF` plugs `false`, and the
  pool-only rules match `true`.
- **D14 — the generic share of a direct union field leaf.** In focus mode it is sound, but it
  makes the siblings unusable while it lives. **Recommend excluding it** in `pctx_shr_bor_ok`
  (a boolean definition, so no rule statement changes), so that field-level shares always use the
  pool. Deep subplace shares stay generic.
- **D15 — pool mode below `&uniq`.** **Recommend stage S5b** after the owned case. Until then,
  shares of fields of `*p` for `p: &mut U` use the whole-union route.
- **D4 — where exclusivity is checked.**
  - (a) `PctxUExcl K`, limited to the region (§3.3), on `pctx_wty_keep`, in `pctx_uniq_bor_ok`,
    and on memcpy and two-phase borrows; `PUnionF` carries the passive siblings.
  - (b) `PUnionF` only for exclusive unions.

  **Recommend (a)**, with (b) as the fallback if S2 overruns.
- **D5 — making an invalid field valid by a write.**
  - (a) (W0) only.
  - (b) Also "materialize" `None → Some (Moved ty)` (a junk value, `inv = false`).

  **Recommend (a)**: no junk, works below `&uniq`, and subsumes R1+write+R3 and U-6.
- **D6 — validate by transmute (V).** **Recommend including it**, with a `GhoFree` class
  restricted to plain data. It is cheap given exact chunks, and models Rust's reads of another
  field.
- **D7 — the unfold pattern.**
  - (a) An exact pattern precondition (`upat y.2 = vm`), plus (IL) and the corollary (U1).
  - (b) An unfold that leaks the entries outside `vm`.

  **Recommend (a)**: the laws stay equalities, and leaking is explicit.
- **D8 — `tyl` and the siblings of `PUnionF`.** Keep `tyl` for `None` fields. `PUnionF` carries
  `os : hlist (option type)`, and its entry `i` is ignored. **Recommend** this over `vm : list
  bool` with the types taken from `tyl`, so that sibling types other than `tyl` (after
  subtyping a field) can be entered.
- **D9 — U-6.** **Recommend keeping its statement and proof.** Reprove it from
  (IL)+(W0)+(F) only if that makes it shorter.
- **D10 — `inv` at `PUnionF`.** **Recommend keeping `false`** (no change in moved-flag (C)). With
  R1 gone it could be inherited, but nothing gains from that.
- **D11 — prophecy paths of the children.** **Recommend the struct field-index paths**, which
  are distinct per child, replacing the single `false :: q`.
- **D12 — freeing an unfolded union (`lty_mfreeb`).** **Recommend keeping `false`** (fold
  first).
