# Reading and sharing compound places: design question

Branch `compound-read-share` (from `memory-model` 699f50c), 2026-11-18. Status: §5 (the
design after the user's decisions) is in implementation (§5.8: one camera for the bytes and the
cell rights); status and next steps in §5.9.

The request has two parts:

1. `type_read_place_instr` (typing/place_read.v): let the hole be a compound place whose leaves
   are all readable. Example: read `s` whole while `s.0` is `ShrBlocked`.
2. `type_share_place_instr` (typing/place_fat.v, `pctx_sleaf` of typing/place_share.v): share a
   compound hole as a whole, giving `&shr{α} (lty_fold lt)`. Each `OfTy` leaf becomes
   `ShrBlocked α`, and `ShrBlocked β` / `RsvBlocked _ _ β` leaves (`α ⊑ β`) are unchanged.

Part 1 needs no design decision. Part 2 has a soundness problem in the owned part of a place
(§2). Options and a recommendation are in §3.

## 1. The read rule: no design issue

A read is a temporary access. The read access `wp_vplace_racc` hands the continuation
`vplace_rcont` a guard `G2` of the bytes, the ghost ownership of the value, and a closer
`G2 ={E}=∗ place`. For a compound hole, `G2` can be the separating conjunction of:

- the node's own bytes: struct padding (`struct_vpad`), the enum rest (`enum_rest`), and the
  union rest (`union_rest`), all owned in `Owned` mode and given back by the closer;
- the owned bytes of each `OfTy`/`OfRes` leaf;
- the guards that `ShrBlocked β` and `RsvBlocked _ _ β` leaves already hold (at `β`).

The frozen bytes of `lty_fold lt` come from the frozen bytes of these parts (as in
`bytes_own_struct`, own.v). The ghost ownership of the folded value comes from the
ghost ownership of the parts (`shr_view_copy` for the shared leaves). The place is given back
unchanged.

The nodes that can be supported are the ones a `Copy` folded type can have:

- structs, with or without a tail;
- sums;
- union fields;
- slice places (`ArrayLty`, `ConcatLty`, `AsSliceLty`, `SliceLty`);
- opened nodes;
- `ShrLty` sub-places, read as leaves of `shr_ty`.

Boxes and unique borrows are never `Copy`, so they can't appear.

Planned definition:

```coq
Inductive lty_rleaf {ℭ} : lty ℭ → type ℭ → lft → Prop :=
| (the four leaf cases, unchanged)
| lty_rleaf_struct L u lts κs : ltys_rleaf lts κs → lty_rleaf (GStructLty L u lts) (lty_fold _) κs
| lty_rleaf_sum …  | lty_rleaf_union …  | lty_rleaf_array … | lty_rleaf_concat … | …
```

Here `κs` is the intersection of the leaves' lifetimes, and the type index is
`lty_fold lt`, so every existing use stays valid. `pctx_rleaf` does not change: its `PHole`
case is `lty_rleaf`.

The proof needs three inductions over `lt`, one per mode in which the hole is reached:

- `Owned` mode (`ltype_own_gcp`): a hole below no unique borrow, or strictly inside the
  referent of one.
- `Uniq` mode: the whole referent of the innermost unique borrow (`pctx_uend K = Some κ`),
  a `cpd_own`. Opening its borrow (as `cpd_fold_uniq_gen` does) gives the byte-indexed
  interpretation `ltype_bown`, so this needs a second induction.
- Views below a resolved unique borrow (`lty_view`, `wp_view_racc`). Their nodes already hold
  guards of their bytes.

Below a shared reference, nothing changes. Estimated size: 1500–2500 lines, mostly the three
inductions and the byte-combination lemmas (frozen bytes of a struct, sum or union from their
parts; there is only `bytes_grd_sub`/`bytes_grd_struct_field` for the other direction).

## 2. The share rule: the node bytes of the owned part

`&shr{α} ty` holds `shr_view α ty y`, whose first conjunct is `vbytes_shr α (g+1) ty l y`. That
is a guard, at `α`, of **all** the bytes of the folded value, as long as `α` is alive
(place_pshr.v `shr_view`, `shr_bor_gho_of_view`).

- A leaf `OfTy ty` lends its bytes to `α` (`ofty_owned_share`, place_shr.v). The new leaf
  `ShrBlocked ty α` records this: it holds the guard and the inheritance that gives the bytes
  back at `[†α]` (`shr_blocked_owned_b`, ltype.v).
- A compound node in `Owned` mode also owns bytes of its own, exclusively, and nothing in its
  place type can record that they are lent:
  - `struct_node` (ltype.v:1019) owns the padding (`struct_vpad`: `pad_own`, points-to of every
    byte outside the fields);
  - `sum_node` owns `enum_rest` (the tag and the bytes around the payload);
  - `union_node` owns `union_rest`;
  - `own_node` owns the box's pointer bytes (`ptr_vcell`);
  - a `UniqLty` node owns the pointer of the borrow.

After sharing, the place keeps the same node (only its leaves change), so the node would still
own its bytes exclusively while `α` holds a guard of them. That is unsound: the next write or
fold of the place would overwrite bytes that a live `&shr` reads.

Cases without the problem:

- below a resolved unique borrow (`pctx_vsleaf`): the view nodes only hold guards of their
  bytes (`union_rest_grd`, the struct views of place_res_view.v), so a compound view can be
  shared at a lifetime of the view;
- below a shared reference: any place can already be shared;
- in the owned part, nodes with no bytes of their own:
  - structs whose fields cover every byte (no padding; `u = false`, or a tail struct whose
    trailing padding is empty at the metadata);
  - the slice places (`ArrayLty`, `ConcatLty`, `AsSliceLty`), whose elements are contiguous.

## 3. Options for the share rule

**(A) Restrict the owned-part compound share to nodes without their own bytes.**

- Extend `lty_sleaf` (place_share.v) inductively: `GStructLty L u lts` when `struct_nopad L u
  𝔄l` (a decidable layout condition: every byte below the size is in a field), and
  `ArrayLty`/`ConcatLty`/`AsSliceLty` nodes. Their leaves are shared with the existing leaf
  cases (`OfTy ↦ ShrBlocked α`, shared-blocked and reserved-blocked unchanged).
- In views (`b = false`, `pctx_vsleaf`), allow all node kinds.
- Sums, unions, boxes, padded structs and unique borrows in the owned part stay leaf-only: fold
  them first, as today.
- The requested example works with a struct of fields of one size (e.g. `(i32, i32)`, a
  `c_layout`). It does not work for `(u8, u32)` or `Option<T>`.
- Proof: one `Owned`-mode induction (frozen bytes of the node from those of its leaves; guards
  at `α` combined with `guards_and_point`), plus the `Uniq`-mode whole referent (`cpd_own`,
  the bytes of the opened body lent to `α` as `uniq_body_share` does) and the views. About
  1500–2000 lines.

**(B) Record lent node bytes in the place type.** Add a shared-blocked node state: a new
constructor `ShrNode α lt`, or an optional lifetime in the struct, sum and union constructors.
Its interpretation holds a guard of the node's own bytes at `α` and their inheritance at
`[†α]`, in place of the owned bytes.

- Sharing a compound gives `ShrNode α lt'`, where `lt'` is `lt` with `OfTy ↦ ShrBlocked α`.
- When `α` ends, an unblock rule turns `ShrNode α lt'` back into the node; the leaves unblock as
  today.
- Writes, moves and folds of such a node require the unblock first.
- This supports every node, padded structs and sums included.
- Cost: every fixpoint and induction over `lty` gets a new case: `lty_fold`, `lty_pat`,
  `lty_wfg`, `lty_uok`, the views, resolution, unblocking, the fold/unfold rules, the
  accessors. The interpretation also gains a node state that `vroot_acc`'s closers and
  `pctx_plug` reasoning must carry. Roughly 3000–5000 lines over 20+ files, with design work on
  the unblock rule below unique borrows (as `unblock_tctx_vplace_shr_deep`).

**(C) Keep the share rule leaf-only (status quo).** Do the read rule only. A whole struct with a
shared field then can't be shared again until the field is unblocked.

**Recommendation: (A) now, together with the read rule.** It covers the requested pattern
for padding-free structs and arrays/slices, in the owned part and everywhere in views. It keeps
the existing statement (only weaker premises), and its extension to (B) later is compatible: (B)
would add the padded/tagged nodes as new `lty_sleaf` cases. Take (B) only if sharing whole
padded structs or enums with already-shared fields is needed.

## 4. Interface report (part 3 of the request)

Independent of the decision. The report currently quotes the wrong `lty_sleaf`: the manifest name
resolves to `lty_sleaf` of ltype.v:5401 (slice leaves at a fat position), not the
`Inductive lty_sleaf` of place_share.v that `pctx_sleaf`/`pctx_vsleaf` use. The manifest
should name both with qualified paths, and add `lty_leafb`, `lty_esized`, `lty_nrsv` and
`lty_vslft`/`pctx_vslft` where the statements need them.

## 5. Design after the user's decisions (2026-11-18)

The user's decisions were: (1) the shared view of a struct is the separating conjunction of
the shared views of its fields (plus what the padding needs), instead of one guard of all its
bytes; (2) on top of (1), share a compound place with shared-blocked or reserved-blocked
subplaces as a whole, lending the node's own bytes and recording that in the place; (3) the
compound read rule and the interface-report fix (§4), on the same branch.

### 5.1 Padding: it must be in the shared view, as a guard of its own

Option (b), no padding in the shared view, is unsound. MiniRust's `typed_load`
(`spec/lang/representation.md`) calls `mem.load(ptr, size, align, atomicity)` on the full
size of the type, padding included. Only the decoding ignores the padding. The load is checked
for data races on every byte. In VerusBelt, `wp_load_na_guarded_gen` (lang/lifting.v) needs
`l ↦b bs` for all `mty_size m` bytes in the same opening of the guard
(`bytes_ctx_read_begin_guarded`, heap.v). So a reader through `&shr{α} S` needs, while `α`
is alive, read access to the padding bytes. The owner must not write or free them during that
time.

The padding is therefore option (a): a guard of the padding bytes at fixed contents,
`∃ bs, @[α] &&> struct_vpad_at L u 𝔄l pm l bs`, as its own conjunct. The view nodes already
have this form (`view_struct`, ltype.v).

### 5.2 Finding: what makes the share rule hard is combining guards, not the representation

A typed load of the whole struct through `&shr` (a `Copy` struct) needs all its bytes under
**one** guard opening, as above. With decision (1), the shared view of a struct holds one
guard per field (each at the lifetime where that field was shared) plus the padding guard.
So the load needs a lemma that combines guards with the same left-hand side:

    (G &&> P₁) ∗ … ∗ (G &&> Pₖ) ⊢ G &&> (P₁ ∗ … ∗ Pₖ)    (disjoint byte ranges)

This holds for the plain bytes of a value (`l ↦b bs` at fixed `bs`):

- `heap_mapsto_st` is a `ghost_map` element (heap.v), so it is a point proposition, and so
  is a separating conjunction of such elements (`point_prop_own`, `point_prop_sep`);
- `guards_and_point` (guarding/guard.v) gives `G &&> S` from `G &&> Q` and `G &&> R` when
  `Q ∧ R ⊢ S` and `S` is a point proposition;
- `Q ∧ R ⊢ Q ∗ R` for elements at distinct keys follows from `andsep_to_sepand_ucmra`
  (guarding/own_and_own_sep.v). That lemma is already used for prophecy tokens
  (prophecy.v:1258).

Cell bytes are harder. `gcells` (gcont.v) has an existential instance name `γ` in front of
the move right `gca γ l`, and the rights of different cells live in different ghost names. So
the combination would first have to fix each `γ` by opening the guards (`gcell_reg` is
persistent), and then use a version of `andsep_to_sepand` that works across ghost names.

The same combination is needed in every place where a shared value is used as a whole.
Decision (1) as a *definition* does not avoid it:

- typed loads of `Copy` structs through `&shr` (`wp_shr_ty_load`, `type_read_place_instr`
  below a shared reference);
- `memcpy` from shared places (`place_memcpy.v`);
- the coercions of `&shr` between syntactic types: `shr_ty_type_incl` (subtype.v) with any
  byte-preserving map `f : 𝔄 →ₛ 𝔅` (`bytes_grd_bincl`); unsizing (`unsize.v`, for example a
  sized struct with an array tail to a struct with a slice tail, `tstructₛ`); and the slice
  coercions (`slice_subtype.v`, `slice.v`);
- the compound read rule (part 3). The write-up's §1 missed this: with two shared leaves,
  at `β₁` and `β₂`, the read guard `G2` must guard the bytes of both at once.

Once the combination lemma exists for the values in question, the single guard and the
separating conjunction are **equivalent**:

- one guard ⊢ the conjunction: weaken the right-hand side of the guard (as
  `bytes_grd_struct_field` does today);
- the conjunction ⊢ one guard: the combination lemma.

### 5.3 The two ways to implement decision (1)

**(I) Keep the definition; prove the equivalence. (Recommended.)** `shr_view`, `&shr`,
`vbytes_shr` and all the coercions stay as they are. Add the lemma

    shr_view_struct : shr_view α (struct) y d g tid l ⊣⊢
        (∗ᵢ shr_view α tyᵢ yᵢ d g tid (l +ₗ offsetᵢ)) ∗ ∃ bs, @[α] &&{g+1}&&> struct_vpad_at … l bs

The right-to-left direction holds for values without cells (`NoCell`). With it, the shared view
of a struct *is* the separating conjunction of its fields, but as a theorem. The share rule
builds the struct's guard from the guards of its parts. The first version of the compound
share rule requires the folded type to be `NoCell`. All the requested examples satisfy this:
`(u8, u32)`, `(i32, i32)`, `Option<i32>`, arrays of integers. Cells can be added later with
the `γ`-fixing combination (§5.2), with no change to the statements.

**(II) Decision (1) literally: change the definition.** Define the shared bytes by recursion
on the syntactic type: for `structₛ L 𝔄l`, the separating conjunction of the fields' shared
bytes and the padding guard; otherwise the current single guard. Use them in `shr_ty_own`,
`shr_view`, `ShrLty`/`place_pshr` and the leaves.

- Advantage: sharing a compound place whose fields contain cells needs no combination.
- Cost: loads, `memcpy`, the compound read rule and every `&shr` coercion of §5.2 still need
  conjunction ⊢ one guard, so (II) needs the same combination lemma as (I). For structs with
  cells, those coercions would need the cell version of the lemma or would have to be
  restricted: today `shr_ty_type_incl` holds for any types and any byte-preserving `f`.
- On top of that, (II) is a refactoring of every user of the shared bytes (about 25 uses of
  `shr_ty_own`, about 50 of `shr_view`, and the struct cases of `place_pshr.v`).

So (II) costs (I) plus a representation change, and it gains only cell-containing structs in
the share rule.

### 5.4 The place records the lent padding: a padding state on the struct node

Sharing a compound struct in the owned part lends the node's padding to `α`: the padding is
borrowed and frozen, the guard goes into the `&shr`, and the node keeps only the inheritance
`[†α] ={lazyE}=∗ ▷ struct_vpad_at … l bs`, as the leaf `ShrBlocked` does for its bytes. The
lifetime must be recorded in the place type, for two reasons:

- the owner may write or free the padding again only after `[†α]`;
- a semantic encoding is not robust. For example, "the padding is lent iff all leaves are
  shared-blocked, at a lifetime included in theirs" makes the node's interpretation depend on
  the states of its leaves. Then every rule that changes a leaf below a struct (unblocking,
  two-phase activation, …) would have to re-establish the node.

Design: a padding state in the struct node. `GStructLty L u lts` becomes
`GStructLty L u (pd: option lft) lts`:

- `None`: the padding is owned (`struct_vpad`, the current interpretation);
- `Some α`: the padding is lent to `α` (the inheritance above; in `Uniq` mode at a byte
  state, as for `shr_blocked_owned_b`).

The rules change as follows:

- compound share: `None ↦ Some α`; with `Some β` and `α ⊑ β`, the state is unchanged (the
  padding is already shared at `β`, and its guard is weakened to `α`);
- a new unblock rule, `unblock_tctx_vplace_pad`: `K[GStructLty L u (Some α) lts] ↦
  K[GStructLty L u None lts]` at `[†α]`, used by `type_endlft` as for the leaves;
- the rules that need the padding owned require `pd = None`: folding the struct back to
  `OfTy`, a whole write or move (these go through the fold), the closing of a unique borrow
  (its body is folded), and resolution. The other rules only carry `pd` along: projections,
  field reads, writes, moves and shares, and the views (a view node holds a guard of its
  padding anyway, and `lty_view` of `Some α` gives that guard at `κ ⊓ α`);
- every fixpoint over `lty` (`lty_core`, `lty_fold`, `lty_pat`, `lty_wfg`, …) gets the
  extra argument. There are about 140 occurrences of `GStructLty`, about 20 of them in
  examples, where `GStructLty L false +[…]` becomes `GStructLty L false None +[…]`.

The other nodes in the owned part:

- `SumLty` (`enum_rest`) and `UnionFieldLty` (`union_rest`) have the same problem. They would
  get the same state, which is needed only for the `Option<T>` example. Not in this round,
  unless requested.
- `ArrayLty`, `ConcatLty` and `AsSliceLty` own no bytes of their own (`asslice_node`'s
  `struct_pad` of an array is empty). They need only the combination, so they can join the
  compound share rule without a state.
- `OwnPtrLty` and `UniqLty` (pointer bytes) stay leaf-only.

### 5.5 Statements

- `lty_sleaf` (place_share.v) gets compound constructors in the owned part (`b = true`):
  - `lty_sleaf_struct L u pd pd' lts lts'`, from `ltys_sleaf` over the fields and
    `pd' = Some α` if `pd = None`, or `pd' = pd = Some β` with `α ⊑ β`. The type index stays
    `lty_fold lt`.
  - The rule requires `NoCell 𝔅` for the folded type, and the hole is sized. The array and
    slice nodes come in the same way.
- `pctx_sleaf` is unchanged: its `PHole` case is `lty_sleaf`. So is
  `type_share_place_instr`, except that it accepts more holes. In the first version, a
  compound hole must be in `Owned` mode: `pctx_uend K = None`, below no shared reference and
  no resolved unique borrow. The whole referent of a unique borrow (`Uniq` mode) and views
  stay leaf-only.
- `lty_rleaf` gets compound constructors, as in §1. `NoCell` comes from `Copy`. The rule needs
  the combination lemma of §5.2.
- New rule: `unblock_tctx_vplace_pad` (and the `oplace` version).
- Changed statements: every rule and definition that names `GStructLty`, which gets the
  padding state. The fold rules require `None`.

### 5.6 Decision needed

1. **(I) or (II)** (§5.3). (I) realizes decision (1) as the equivalence lemma
   `shr_view_struct` (for `NoCell` values first) and leaves all definitions and coercions
   unchanged. (II) changes the definition, needs the same combination lemma anyway, and is
   much larger. **Recommendation: (I).**
2. **Padding state on `GStructLty`** (§5.4): `option lft`, the lifetime the padding is lent
   to. This is a change of the place-type syntax, which is public: every statement that names
   `GStructLty` changes. **Recommendation: yes.** (The alternative, a new constructor for a
   struct with lent padding, duplicates every struct case.)
3. **Scope of this round.** Recommendation:
   - structs (with or without padding, sized), in `Owned` mode, `NoCell`, in both the share
     rule and the read rule;
   - the array and slice nodes in the read rule, and in the share rule if cheap;
   - later: enums and unions (the same state), the `Uniq`-mode whole referent, views, cells.

### 5.7 Cells: the guard combination is not provable for cell move rights (stopped again)

The user's answer to §5.6 was: (I); the padding state; structs and the array/slice nodes in
`Owned` mode; and **cells in scope**, with an example of a struct with a `PCell` field.

`shr_view_struct` from right to left combines guards of the fields' frozen bytes
`bytes_frz` into one guard. With cells, `bytes_frz` contains `gcells`, the move rights
`gca γ l'` of the nested cells (`gmb_a`, the fragment `xa_frag (gmb_a_name γ)` of
guarded_bor.v). The only combinator, `guards_and_point` (via `lfguards_and`), needs
`Q ∧ R ⊢ Q ∗ R` for the two right-hand sides. That splits into three cases:

1. **Heap bytes against heap bytes: provable.** These are elements of the same `ghost_map`
   (`heap_bytes_name`) at disjoint keys. `andsep_to_sepand_ucmra` applies, with a
   disjointness condition like `auth_frag_disjointness` (guarding/internal/auth_frag_util.v).
2. **Heap bytes against cell move rights: not provable.** The two come from different
   `inG` instances: `ghost_mapG Σ thin_ptr bval` and the RA of `gmb_a`. `own γ a ∧ own γ' b ⊢
   own γ a ∗ own γ' b` holds only if the two resources occupy different slots of
   `iResUR Σ`, that is, different `inG_id`s or different ghost names. With an abstract `Σ`
   and the `inG` instances as hypotheses, Coq cannot exclude that the ids coincide. That
   would need a disequality of the two RA types. Ghost names are also not known to differ.
   So the conjunction does not give the separating conjunction, and no other combinator of
   guards with a shared left-hand side exists. `fguards_sep_disjoint` needs disjoint masks,
   but all lifetime guards use `↑NllftG`.
3. **Cell rights against cell rights** (same type, `gmb_a_name γ₁` and `gmb_a_name γ₂`):
   this needs `γ₁ ≠ γ₂`. It would have to come from the registry invariant (`gcells_inv`: one
   `gmb_inv` per entry), proved with an update that opens `gcells_ctx`. There is also a
   corner case: two zero-sized cells at the same address.

Case 2 rules out option (I) for cell-containing values. There, a guard of all of a struct's
bytes (`vbytes_shr`) cannot be built from guards of its parts. This holds whatever the share
rule does, so it is not a proof-engineering gap.

**Options**

- **(A) Cells out of the compound share rule (`NoCell`).** Option (I) as in §5.3.
  `shr_view_struct` holds from right to left for `NoCell` values; this needs only case 1.
  The compound read rule needs only `NoCell`, which comes from `Copy`. A struct with a
  `PCell` field can still be shared field by field; it can be shared as a whole only once
  its fields are unblocked (as today). There is no public change. It is the smallest option.
- **(B) Keep the cell rights out of the combined guard (a change of the byte layer, internal
  only).** Redefine the shared bytes, `bytes_grd`/`vbytes_grd` (own.v), as two parts:
  - one guard of the frozen plain bytes and pure facts (no `gcells`), with `fbs` outside, as
    now;
  - a separate guard for each nested cell of its move right. This is a fixpoint
    `gcells_grd G n l m fv` that mirrors `gcells`, with the `FVCell` case
    `∃ γ, gcell_reg g γ m ∗ (G &&> gca γ l)`, so `γ` is outside the guard.

  Then the combination only ever meets case 1 (plain bytes). The cell guards of a struct are
  the separating conjunction of those of its fields, since `gcells` of a tuple is
  structural. So `shr_view_struct` holds for all values, cells included. Typing rules,
  `&shr`, `shr_view`, `type_incl` and the coercions keep their statements; their proofs
  change wherever they open a `bytes_frz` guard as one piece.
  - Users: about 110 of `bytes_frz` and 76 of `vbytes_frz` in about 20 files, mostly
    lemmas of own.v, bytes_layout.v and subtype.v, which transport frozen bytes between
    types.
  - The cell code that reads a shared cell's right through the guard (pcell.v
    `vbytes_shr … (pcell_ty …)`, gmb_cells.v) would open the cell's own guard instead.
  - The subtle part: the guard of a cell's move right must be created when the bytes are
    frozen (`bytes_shr_bor`, `vbytes_shr_bor`: the frozen borrow is split into the borrow
    of the plain bytes and one borrow per cell right, so `fbs` and the `γ`s are fixed
    first).
  - Estimate: 1500–2500 lines, before the share-rule work (§5.5), which then covers cells.
- **(C) Decision (1) literally** (§5.3 (II), recursive shared bytes). It meets the same
  obstacle at every user of a whole shared value with cells, and `shr_ty_type_incl` with any
  byte map `f`. So for cells it also needs (B)'s split, or restrictions. Not recommended.

**Recommendation:** (A) now: structs, padding state, arrays/slices, the read rule, the
report fix and the examples without cells. Then (B) as a separate step if cell-containing
structs must be shared whole. (B) is internal to the byte layer and changes no typing-rule
statement, so it can come later without changing (A)'s rules: `lty_sleaf_struct` would only
lose its `NoCell` premise.

### 5.8 One camera for the heap bytes and the cell move rights (user decision)

The user's decision on §5.7 was to put the plain bytes and the cell move rights in the same
camera, so that case 2 becomes a disjointness argument inside one ghost name.

**The camera.** `heap_bytes_name` (lang/heap.v) gets the camera

    memR := prodR (gmap_viewR thin_ptr (agreeR bvalO))
                  (gmapUR positive (excl_authR (leibnizO (gmb_sstate thin_ptr FValue))))

- The first component is the current byte map; its `ghost_map` uses are replaced by the same
  operations on `own heap_bytes_name (_, ε)`. That means `bheap` and `heap_mapsto_st`, and
  in heap.v the lookup, update, insert and delete lemmas and `ghost_map_elem_ne`. The
  allocation is in lang/adequacy.v.
- The second component holds the `a` sides of the cell instances, keyed by the cell id.
- `gmb_sstate` moves to a new file, util/gmb_state.v, so that heap.v can use it.

**The guarded-borrow library (lifetime/guarded_bor.v).** The `a` side of an instance
(`xa_half`/`xa_frag` on `gmb_a_name γ`) is taken from an *a-store*. This is a class
`gmb_astore Σ X` with:

- `gas_own k (a : excl_authR (leibnizO X))`, and its laws: `op`, valid, update, and
  `point_prop`;
- `gas_alloc`: a fresh key `k` with `I k`, for any `pred_infinite I` (from
  `alloc_updateP_strong'`). With a fresh ghost name for each instance this is `own_alloc`
  (which also gives infinitely many choices);
- the `and` lemma used by `xa_frag_and_half`.

`gmbG Σ S T W` takes its `a` side from such a store (the field `gmb_aG`):

- the default instance is `inG (excl_authR …)` with one ghost name per instance, as today.
  It is used by the other clients of `gmbG` (the tests, `gmb_uniq`);
- `gcellsGS` uses the instance on the second component of `heap_bytes_name` (in gcont.v).

`gmb_create_mask` takes the predicate `I` for the key of its `a` side.

**The cell id is the key.** `gcell_create` (gmb_cells.v) opens the registry first, and then
creates the instance with `I g := g ∉ dom Reg ∧ pcell_slice_len g = k`, which is infinite
(`pcell_slice_len_fresh`). It sets `g := gmb_a_name γ`. `gcell_reg g γ m` records
`gmb_a_name γ = g`. As a result:

- `gca γ l` is the fragment at key `g` of the cell's id, and the `FVCell g` case of
  `gcells` becomes `(∃ γ, gcell_reg g γ m) ∗ gas_own g (◯ Excl' (GmbHere l))`. Its
  existential is in the persistent part;
- so `bytes_frz ty l x fbs` at fixed `fbs` is a point proposition: `ownM` of an element
  computed from `l`, `fbs` and `fv`, with `□` of the registry facts and the pure facts;
- the combination needs no update and no credits. `shr_view_struct` is an equivalence
  (`⊣⊢`), as asked.

**Disjointness, and the zero-sized corner case.** `Q ∧ R ⊢ Q ∗ R` for the frozen bytes of
two fields, from `and_own_discrete_ucmra` and the inclusion `x ⋅ y ≼ z`, holds when, for the
two elements:

- (heap) the byte keys are disjoint. The fields' ranges are disjoint, and each key carries a
  fragment of fraction 1;
- (cells) at a common key `g`, the fragments are `◯ Excl' (Here l₁)` and
  `◯ Excl' (Here l₂)` with `l₁ ≠ l₂`. Then the case is vacuous: two such fragments are not
  both included in a valid `z`.

A common key with `l₁ = l₂` would be one cell at the same address in two fields:

- the registry records the cell's `m` (`gcell_reg`, persistent, agreeing), so both are of the
  same size;
- for a cell of nonzero size, its bytes lie inside its field's range, so `l₁ ≠ l₂`;
- only a **zero-sized cell** (e.g. `PCell<()>`) can sit at the same address in two fields: at
  the end of one field and the start of the next, or in two zero-sized fields at the same
  offset. In a valid state this cannot happen (the two fragments are exclusive), but the
  conjunction cannot see that.

**Handling:** the combination lemmas and the compound share rule require the folded type to
have no zero-sized cell: `NoZCell 𝔄`, a class on syntactic types like `NoCell`, decided by
recursion. A `pcellₛ lm` is excluded when its size is 0. The other syntactic types are
structural. `NoZCell` is implied by `NoCell`. The read rule needs only `NoCell`, which
comes from `Copy`. The user's example (a `PCell<i32>` field and an `i32` field) satisfies
`NoZCell`. A finer condition is possible later without changing the rest: at most one field
may contain a zero-sized cell.

**Statement-level effect.** `lty_sleaf_struct` gets the premise `NoZCell` of the folded
type. The other changes are internal to the heap, guarded-borrow and cell layers. The
public `gmbG`/`gcellsGS` classes and the adequacy theorem change only in how their
instances are built.

### 5.9 Implementation status and next steps

Done on `compound-read-share` (coordinator):

- `util/gmb_state.v`: `gmb_sstate`, moved out of guarded_bor.v; the class `gmb_astore` with
  `gas_own`, its laws and `gas_own_alloc` with `pred_infinite`; the instance
  `inG_gmb_astore`, one ghost name per key.
- `lifetime/guarded_bor.v`:
  - the `xa_*` helpers are over `gmb_astore`;
  - `gmbG`'s field `gmb_aG` is an a-store;
  - `gmb_create_key`: the key of the `a` side satisfies a `pred_infinite` predicate;
    `gmb_create_mask` is derived from it.
- `lang/heap.v`:
  - `memR` (§5.8): the byte map and the cell `a` sides in `heap_bytes_name`;
  - `bheap` and `heap_mapsto_st` are elements of it, with the ghost-map lemmas reproved
    (`bown_op`, `bown_update`, `bown_valid_2`, `heap_mapsto_st_ne`);
  - `heap_cell_astore`.
- `lang/adequacy.v`: allocation of `memR`.
- `typing/gcont.v`:
  - `gcellsGS` keeps only the other gmb components (`gcells_bgmbG`);
  - the instance `gcells_gmbG` uses `heap_cell_astore`;
  - `gcell_reg` records `gmb_a_name γ = g` (`gcell_reg_key`).
- `typing/gmb_cells.v`: `gcell_create` opens the registry first and creates the instance
  with `gmb_create_key`, so the cell id is the key.

Merged from `compound-read-share-pad` (3eb567f): the padding state `GStructLty L u pd lts`,
`PatStruct pd ps`, `pat_pad`, and the interpretations `struct_pad_own` and `struct_pad_bown`
(`Some α`: `struct_pad_lent`, a guard at `α` with `g+1` laters and the inheritance at
`[†α]`). Also `unblock_tctx_vplace_pad`, `unblock_tctx_oplace_pad(_deep)`, and these other
changes:

- `lty_nrc` counts one receipt for a lent padding below a unique borrow (`pad_nrc`); the
  share rule that creates `Some α` must provide it;
- the closers accept `pat_blk_lfts p' ⊆ pat_blk_lfts p`;
- the unblock rule is for `Owned` mode only;
- the fold, conversion and view-creation rules are at `None`.

Full build after the merge: 26.5 min (-j8).

Done after that (this round):

- `typing/bytes_comb.v`: the elements of `memR` (`mel`, `mown`), `mown_and` (the conjunction of
  elements at disjoint locations is their separating conjunction, by `mel_op_incl` and
  `and_own_discrete_ucmra_specific`), footprints `mfp` (an element at a set of locations with
  persistent facts; `mfp_and`, `guards_mfp_sep` by `guards_and_point`), the footprints of
  `l ↦b bs`, `gfbytes`, `gcells` (the cell right is the element at the key of its id,
  `gcell_reg_key`), `bytes_frz` (`mfp_bytes_frz`: the cells have nonzero sizes and lie within
  the bytes, `frepr_mcells_bound`), the padding and the fields of a struct;
  `syn_nozcell`/`NoZCell` (`syn_nozcell_mcells`); `bytes_grd_struct` (the guard of the frozen
  bytes of a struct ⊣⊢ the guards of its fields, its valid range and a guard of its padding)
  and `guards_frz_sep`.
- `typing/place_share_comp.v`: `shr_view_struct` (`⊣⊢`, for fields without zero-sized cells);
  the compound share `type_share_vplace_noshr_comp`, with `csleaf_owned_share`: the unblocked
  leaves are shared in parallel (`shr_proc`, `share_par`), so the credits needed are
  `pctx_hmode K 0 + dh`, independent of the number of leaves.
- `typing/place_share.v`: `pad_sleaf`, `lty_csleaf` (mutual with `ltys_csleaf`) and the
  constructor `lty_sleaf_comp` (a non-leaf, sized, `α` alive); `pctx_sleaf` requires a leaf
  below a unique borrow (`PUniq _ K => if lty_leafb lt then … else False`).
- `type_share_place_instr` (place_fat.v): statement unchanged; the new case dispatches to
  `type_share_vplace_noshr_comp`.
- Examples `examples/compound_share.v`: `(u8, u32)` (`repr(C)`, padded) and `(i32, i32)` in a
  box, shared as a whole while a field is shared.
- Interface report: both `lty_sleaf`s under qualified names, `lty_csleaf`, `pad_sleaf`,
  `syn_nozcell`, `lty_leafb`, `lty_esized`, `lty_nrsv`, `lty_vslft`/`pctx_vslft`,
  `shr_view_struct`.

**Scope restriction found during the implementation: the compound share was below no unique
borrow.** Below a unique borrow (Owned mode strictly inside a referent, `e ≥ 1` in `lty_nrc`),
each new shared-blocked leaf and the lent padding hold one time receipt (`lty_nrc`,
`pad_nrc`), and one program step gives only `⧗(D+2)` (`wp_cumulative_time_receipt_linear`),
so a struct with more unblocked leaves than about `D` cannot be shared in one step. (In
`Owned 0` mode the inheritances also need one credit per leaf.) The user chose more steps
(option (b)): see below.

Done after that (2026-11-19):

- **Compound share below unique borrows.** The program of `type_share_place_instr` is
  `skips (lty_nskip lt) (&ˢ (pctx_vptr K p))` (`skips` of lang/lang.v: `k` `Skip`s before the
  expression). `lty_nskip lt` is 0 for a leaf (so the program of every leaf share is
  unchanged) and `lty_scnt lt` for a compound hole: one step for each unblocked leaf and each
  struct node. Each step gives a receipt and a credit (`wp_skips`); the receipts pay the new
  shared-blocked leaves and lent paddings (`lty_csleaf_nrc`), the credits the inheritances of
  the leaves in `Owned 0` mode (`csleaf_owned_share`). `type_share_vplace_noshr_comp` is for
  any hole in `Owned` mode (`pctx_uend K = None`). `pctx_sleaf` excludes a compound hole only
  at the whole referent of a unique borrow (`PUniq _ K` with `pctx_holeb K`). Below a shared
  reference or a resolved unique borrow and at fat holes the steps are skipped
  (`typed_instr_skips`).
- The closers of the accesses (`pctx_gcloser`, `pctx_vcloser`, `pctx_vfcloser`) accept a new
  pattern whose blocked lifetimes are each a blocked lifetime of the old pattern or included
  in every enclosing unique borrow lifetime (`pat_mix`, lpath.v): the compound share adds `α`
  to the old blocked lifetimes. The callers that gave `pat_ok` for all lifetimes use
  `pat_mix_of_ok`.
- **Compound read** (`lty_rleaf_comp` of place_res_ops.v, with `lty_crleaf`: structs without
  a tail whose fields have no zero-sized cells, unblocked and shared-blocked leaves of `Copy`
  types, owned or lent paddings; lifetime `lty_rlft`): `crleaf_owned_read` takes out the owned
  bytes `R` of the unblocked leaves and owned paddings; `G2 := G' ∗ R` guards the bytes of the
  struct (`bytes_grd_struct_r`) and its ghost ownership (one guard, combined with
  `guards_and_point` from the persistent ownerships), so one opening each gives the ghost
  ownership and the value; the credits do not depend on the number of leaves
  (`wp_vplace_racc_noshr_comp`). In `Owned` mode only: `pctx_rleaf` excludes a struct at the
  whole referent of a unique borrow, and `lty_nrsv` (the readable leaves in the view of a
  resolved referent) excludes structs. `type_read_place_instr` is unchanged.
- Examples (`examples/compound_share.v`): `&( *x).0` for `x: &mut ((i32, i32), u8)` with
  `x.0.0` shared (Owned 0 below the unique borrow); `*x` for `x: Box<(i32, i32)>` with `x.0`
  shared; `( *x).0` for `x: &mut ((i32, i32), u8)` with `x.0.0` shared and the padding lent.
- The PCell program (`examples/pcell_compound.v`): `PCell::new`'s pair in a box, its
  permission field shared at `β`, the pair shared as a whole at `α ⊑ β` (two steps),
  `PCell::borrow` through the fields of the result (`type_shr_ty_field_instr`,
  `type_pcell_borrow_instr`), the contents read, `α` ended (`unblock_tctx_oplace_comp`: the cell
  field and the padding), `β` ended (`unblock_tctx_oplace_shr`), the pair folded and dropped;
  the function returns 17.
- The derived projection rules `type_share_proj_instr` and `type_read_proj_shr_instr`
  (place_proj_rules.v) take the same steps (`skips (lty_nskip lt)`) before their share.

Remaining (next steps):

1. The whole referent of a unique borrow (`Uniq` mode, `pctx_uend K = Some κ`) in the compound
   share and read: done (option (A), no new state), see §6.5.
2. Views (below a resolved unique borrow) in the compound share and read. Done at holes of
   the resolved referent itself (no pointer step in between), see §5.11.
3. Slice places (`ArrayLty`, `ConcatLty`, `AsSliceLty`) in the compound share and read. (An
   array unfolded into its elements, `ArrayFieldsLty`, is a struct node and is covered.)
   Done for sized holes, see §5.10.

### 5.10 Slice places in the compound share and read (branch `compound-slices`)

The slice nodes own no bytes of their own (`array_node`, `concat_node`; `asslice_node` owns the
empty padding of the array, only its alignment, `struct_pad_array`). So they need no state:
only the combination of the guards of their elements.

**The share.** `lty_csleaf` (place_share.v) gets the constructor `csleaf_asslice n ty lt lt'`
for the slice place of an array `AsSliceLty n ty lt` (premises: `syn_nozcell 𝔄` of the element
type, `lty_fold lt = slice_ty ty`), with a third mutual inductive `slty_csleaf` for the slice
nodes in `lt`:

- `scsleaf_array n lt lt'`: an array place `ArrayLty n lt`, each of its elements shared as
  `lt` (`lty_csleaf lt lt'`; all elements have the same place type, so they all change the
  same way);
- `scsleaf_concat l r l' r' px`: a split slice, its parts shared (premise `lty_fold r =
  lty_fold l`, the fold equation of `lty_feq`). The split point is any `plen`: a constant or
  the value of a path (`VariableLength`); `concat_node` holds `px_ok px` and `px_len px ≤ length
  xs`, and the right part is at the offset `px_len px * syn_bsize 𝔄`.

A leaf at a slice type (`OfTy T`, `T : type (sliceₛ 𝔄)`) and `SliceLty ty` (folded elements
of any length) are not slice nodes of `slty_csleaf`: `SliceLty` has no shared-blocked variant.
A part `SliceLty ty` of known length is first converted to `ArrayLty k (OfTy ty)`
(`type_vplace_asslice_subslice_to_array_instr`); `k` may be `px_len (VariableLength p)`.

`lty_scnt` counts `n * lty_scnt lt` for `ArrayLty n lt` (each element), the sum for
`ConcatLty`, and `lty_scnt lt` for `AsSliceLty` (no step for the node: it lends nothing). With
a variable `n` (e.g. `px_len (VariableLength vi)`) the number of steps `lty_nskip lt` is the
same function of the place type.

The proof (`csleaf_share_gen`, place_share_comp.v) is one induction over the three
inductives (`lty_csleaf_comb`, a `Combined Scheme`). The shared view of a slice node is
`node_view` (place_pshr.v): for any element type `ty` with `lty_fold lt = slice_ty ty`, the
shared views of the elements (`slice_view`). The elements of an array place are shared in
parallel (`big_sepL_shr_proc`); the views of the parts of a split slice combine with
`slice_view_take_drop`; types whose slices are equal have equal shared views
(`shr_view_slice_ty_eq`). At `AsSliceLty`, `shr_view_array_of_slice_view` (place_res_ops.v)
combines the guards of the bytes of the elements into one guard of the bytes of the array
(`bytes_grd_array_r`: `bytes_grd_struct_r` at the array layout, the padding guard from
`struct_vpad_at_array`, alignment from the node's `struct_pad`).

**The compound unblock.** `lty_cunblk` gets `cunblk_asslice` with the mutual `slty_cunblk`
(`scunblk_array`, `scunblk_concat`). This is needed: an element of `ArrayLty n lt` with `n > 1`
cannot be unblocked alone (all elements have the place type `lt`).

**The read.** `lty_crleaf` (place_res_ops.v) gets `crleaf_asslice n ty lt` (premises:
`syn_nozcell 𝔄`, `Copy ty`, `lty_fold lt = slice_ty ty`) with the mutual `slty_crleaf`
(`scrleaf_array`, `scrleaf_concat`, as for the share); `lty_rlft` gets the slice cases.
`lty_structb` is renamed `lty_compb` ("a compound node read as a whole") and is also `true` at
`AsSliceLty`. The read induction (`crleaf_read_gen`, place_read.v) gives, for a slice node,
the guards of the bytes of its elements and a guard of their ghost ownership
(`slice_rgrd`); they combine with `guards_big_sepL_pers` (the ghost ownerships of a `Copy`
type are persistent) and, at `AsSliceLty`, with `bytes_grd_array_r` and
`array_ty_own_slice`.

**Statements.** `type_share_place_instr` and `type_read_place_instr` are unchanged (they accept
more holes). Changed definitions: `lty_csleaf` (new constructor and mutual `slty_csleaf`),
`lty_crleaf` (new constructor and mutual `slty_crleaf`), `lty_cunblk` (new constructor and
mutual `slty_cunblk`), `lty_scnt`, `lty_rlft`, `lty_cfacts`, `lty_structb` (renamed
`lty_compb`, true at `AsSliceLty`). `lty_nrsv` (not a compound node) excludes `AsSliceLty`,
which was not a readable leaf before.

**Examples** (`examples/compound_slice.v`): the pointee of `x: Box<[i32; 4]>` as
`AsSliceLty 4 i32 (ConcatLty (ArrayLty 1 _) (ConcatLty (ArrayLty 1 (ShrBlocked i32 β))
(ArrayLty 2 _) 1) 1)`: `&*x` at `α ⊑ β` (three steps), the same with the first split point at
the value of a path `vi` (arrays of `px_len` and `3 - px_len` elements), `*x` read whole, and
the compound unblock after `α`.

**Not done (follow-up).** A whole slice node at an unsized hole (`&*b` for `b: Box<[i32]>`
split into parts, at a fat position): the result is `&shr{α} (slice_ty ty)`, whose bytes are
`vbytes_frz (slice_ty ty)` at the metadata. The combination exists (`vbytes_grd_slice_array`
and `bytes_grd_array_r`); it needs the alignment of the hole outside the guards, which the
slice nodes do not hold (for an empty slice there is no element whose bytes give it). At the
pointee of a box, `oroot_ok` gives it; on a tail path through a struct with a slice tail, it
must be derived from the struct's alignment. It needs a new `lty_sleaf` case at an unsized
type and a fat variant of `type_share_vplace_noshr_comp` (as `type_share_vplace_fat_instr`).
A `&mut [i32]` referent is the whole referent of a unique borrow: §6.

### 5.11 Compound share and read in views (branch `compound-views`)

Below a resolved unique borrow the place is a view (`lty_view`): its nodes hold guards of
their bytes (`view_struct`: the padding at the lifetime `κ` of the view; `view_asslice`: the
array padding), and its leaves hold shared views (`view_leaf`: an unblocked leaf at `κ`, a
shared-blocked one at `κ ⊓ β`). So a compound place in a view has no state to change: its
shared view is the combination of those of its parts.

- `lty_vcleaf` (place_res_ops.v, mutual with `ltys_vcleaf`, `slty_vcleaf`): the compound
  places shared or read as a whole in a view: unblocked and shared-blocked leaves (of any
  type), structs without a tail whose fields have no zero-sized cells, the slice place of an
  array (with its array and split-slice nodes). `lty_crleaf` implies it
  (`lty_crleaf_vcleaf`).
- `vcleaf_view_shared`: the view of such a place gives its shared view at `κ ⊓ lty_rlft lt`
  (`shr_view_struct`, `shr_view_array_of_slice_view_pad`: the array padding from its guard).
  `shr_view_struct` and `fields_shr_view` moved from place_share_comp.v to place_res_ops.v.
- **The location must be valid** (`shr_view` holds `ptr_valid_range` of the whole struct, not
  implied by those of its fields when there is trailing padding). The views have no validity
  of their own; the resolved borrow (`res_node`) has that of its referent. So the compound
  share and read in a view are at a hole of the referent itself: no pointer step between the
  resolved borrow and the hole (`pctx_noptr`: fields, sums, unions, slice steps), where the
  validity follows from that of the referent (`pctx_noptr_valid`). Holes below a pointer
  inside the view (a box or a nested unique borrow in the referent) stay leaf-only.
- **Read:** `pctx_rleaf` at `PResUniq _ K` requires `lty_vrleaf K lt` instead of `lty_nrsv lt`:
  a leaf as before, or a compound node with `pctx_noptr K` (weaker). `wp_view_racc` takes the
  validity of the referent and reads the compound from `vcleaf_view_shared`.
- **Share:** `pctx_sleaf` at `PResUniq _ K` accepts, next to `pctx_vsleaf`, `pctx_vcsleaf`: a
  compound node at a hole with `pctx_noptr K`, `lty_vcleaf`, and `α ⊑ lty_rlft lt` (weaker).
  `lty_vslft κ lt` (the lifetime of the shared view of the hole) is `κ ⊓ lty_rlft lt` for a
  compound node. The place does not change. `wp_view_sacc`, `type_share_vplace_res(_root)`
  and `pctx_vslft_incl` take the disjunction.
- Examples (`examples/compound_view.v`): the referent of a resolved `p: &mut (i32, i32)`
  read as a whole, and shared as a whole while its first field is shared at `β`.
- **Update (D17 stage R0, `design_docs/vrleaf-removal.md`):** the `pctx_noptr` condition is
  gone. The validity of the hole now comes from the view itself: a box view has `oroot_ok`, and
  the view of a nested unique borrow (`view_uniq`) holds `ty_vvalid` of its referent;
  `view_pctx_valid` follows the context. The read condition is `lty_not_rsv lt` (not
  reserved-blocked) and `pctx_vcsleaf` has no context condition; below a shared reference in
  the view, a compound share goes through `pctx_vsleaf`.

## 6. The whole referent of a unique borrow (`Uniq` mode): design (2026-11-21)

Request: share and read the whole referent of `x: &mut S` as a compound while a field is
shared (`&(*x).0` live: then `&*x`, and a whole read `*x`). The request and §5.9 (item 1) say
that this needs a new "referent lent to `α`" state in `Uniq` mode, the compound counterpart of
`shr_blocked_uniq`. **That claim does not hold** for the share as specified; there are two
designs, and the choice between them is a public-interface choice.

### 6.1 What the `Uniq`-mode interpretation already supports

- A **leaf** referent `PUniq κ PHole` with `OfTy ty` is interpreted by `leaf_uniq`: the body
  of the borrow is the leaf's contents, with no node structure. A shared-blocked whole
  referent therefore needs its own leaf interpretation, `shr_blocked_uniq`, which takes the
  whole body (`uniq_body`) out and keeps it as an inheritance at `[†α]`.
- A **compound** referent (`GStructLty`, `AsSliceLty`, …) is interpreted by `cpd_own`: the
  borrow at `κ` of the byte-indexed node interpretation (`cpd_gbody`, `ltype_bown … 0`), with
  the pattern in a ghost variable (`cpd_state`). The pattern of the body already expresses
  shared-blocked leaves (`PatShrBlocked α`: `shr_blocked_owned_b` in `ltype_bown`) and lent
  paddings (`PatStruct (Some α) _`: `struct_pad_bown`, `struct_pad_lent`). These states are
  used today: sharing a field strictly inside the referent (`&( *x).0`, `Owned 0` below the
  borrow) opens `cpd_own` (in `vroot_acc`), shares the leaf, and re-pins the state with the new
  pattern (`cpd_rebody_gen`). The example `share_whole_below_uniq` shares a struct strictly
  inside a referent this way, lending its padding.

So sharing the whole compound referent needs no new state: it is the same operation as a
compound share strictly inside the referent, at the root node of the body.

### 6.2 Option (A), recommended: no new state

`&*x` with `x ◁ PUniq κ lt`, `lt` compound (`lty_csleaf`), gives `&shr{α} (lty_fold lt)` and
the place `PUniq κ lt'` with the same `lt'` as in `Owned` mode (unblocked leaves become
`ShrBlocked _ α`, paddings become `Some α`).

- **State and interpretation:** none new. The body stays in the borrow at `κ`, with the new
  pattern; the guards at `α` of the shared leaves and the lent padding are persistent and are
  copied out of the opened body into the shared view (`shr_view_struct`,
  `shr_view_array_of_slice_view`).
- **Proof:** an accessor for the whole compound referent that opens `cpd_own` to its body
  (`cpd_rebody_gen`: the body at a tree `tπ` agreeing with the pinned one) and closes it with
  a new pattern and the same refinement; a share induction over `ltype_bown … 0` (the analogue
  of `csleaf_share_gen` for byte-indexed nodes: a shared-blocked `bown` leaf keeps its exact
  bytes, so the tree, the box bytes (§4.3 of box-bytes.md) and the pins do not change, and the
  closer gives the same tree); `κ` alive (it is in `pctx_alv`) and `α ⊑ κ` (`pctx_blft`). The
  receipts: each new shared-blocked leaf and lent padding is below the borrow (`lty_nrc` with
  `e ≥ 1`), paid by the `lty_nskip lt` steps, as in §5.9.
- **Unblocking at `[†α]`:** the leaves strictly inside the referent are unblocked one by one
  by `unblock_tctx_vplace_shr_deep` (leaves of an `ArrayLty n _` with `n > 1` only all at
  once, §5.10). A padding lent at the root of the referent is in `Uniq` mode, which
  `unblock_tctx_vplace_pad` excludes (`pctx_uend K = None`; it handles paddings strictly
  inside a referent). So a new rule is needed: the compound unblock of the whole referent
  (`lty_cunblk` in `Uniq` mode: open `cpd_own`, run the unblock on the `bown` body, close with
  the new pattern).
- **Read:** `*x` as a whole: open `cpd_own`, the read induction over `ltype_bown`
  (`crleaf_read_gen` for byte-indexed nodes), close with the same pattern; the guard `G2` and
  the closer are as in `wp_vplace_racc_noshr_comp`.
- **Statement changes:** `pctx_sleaf` at `PUniq _ K` with `pctx_holeb K` drops the condition
  `lty_leafb lt` (a weaker premise of `type_share_place_instr`); `pctx_rleaf` at the whole
  referent drops `lty_compb lt = false` (a weaker premise of `type_read_place_instr`); a new
  rule `unblock_tctx_vplace_comp_uniq` (the compound unblock at the whole referent). No change
  of the place-type syntax.
- **Limits:** the same nodes as the `Owned`-mode compound share (structs without a tail whose
  fields have no zero-sized cells, the slice place of an array); not enums, unions, boxes.
- Estimate: 800–1200 lines (the two `bown` inductions, the accessor, the unblock rule,
  examples).

### 6.3 Option (B): a "referent lent to `α`" state, as requested

A new state of the referent, recorded in the place type: e.g. an optional lifetime on
`UniqLty` (or a pattern `PatShrBody α`), whose `Uniq`-mode interpretation is the compound
counterpart of `shr_blocked_uniq`: the whole `uniq_body` of the referent is lent to `α`
(`uniq_body_share`: one guard at `α` of all the bytes of the referent and its sharing
predicate), with the inheritance `[†α] ={lazyB}=∗ ∃ idx, uniq_body …`.

- **Share:** the referent `lt` is folded into the lent body; the place records the state and
  keeps `lt` for the unblock (or becomes the leaf `ShrBlocked (lty_fold lt) α`, losing the
  structure). One step, no per-leaf receipts.
- **Advantage:** works for every compound referent (padded structs, enums, unions, zero-sized
  cells), since the guard is of the whole body, not a combination of guards (no `NoZCell`).
- **Cost:** a change of the place-type syntax (every fixpoint over `lty`, the closers, the
  unblock rules, the conversions, as the padding state of §5.4: 2000–3500 lines); an
  already-shared field inside `lt` (`ShrBlocked _ β`) must be folded into the lent body,
  which requires its bytes back, i.e. `β` ended — so (B) does **not** support the requested
  example (`&(*x).0` live while `&*x` is taken) unless the shared-blocked field's guard is
  combined with the guard of the rest — which is option (A)'s combination again.

### 6.4 Recommendation

**(A).** It covers the requested example (a field shared at `β`, the whole referent shared at
`α ⊑ β, κ`, and read), uses only weaker premises and one new unblock rule, and keeps the
place-type syntax. (B) does not cover the example by itself. The user chose (A).

### 6.5 Implementation (branch `compound-uniq-a`, 2026-11-22)

- **One accessor instead of two `bown` inductions.** `vroot_acc_cpd` (typing/place_read.v)
  gives a sized compound hole (`lty_is_cpd`) below no shared reference in its `Owned`-mode
  interpretation in both modes: in `Owned` mode it is `vroot_acc`; at the whole referent it
  opens `cpd_own` (`cpd_rebody_gen`, one credit for the later of its contents), runs the lazy
  contents, and the node `ltype_obown true false true lt 0` becomes the hole
  `ltype_own (Owned 0) lt` (`ltype_bown_own`, the outer tokens `utok false` added,
  `ltype_own_ogcp_utok`; the fat flag is irrelevant for a sized hole). The closer
  (`pctx_vccloser`) takes a new compound hole in `Owned` mode, rebuilds the byte tree
  (`ltype_bown_obs_keep`, `cpd_contents_eager_fat`) and the pattern condition `pat_ok κp`
  of the body from the closer's premise (`pat_mix_elem`). The mode of the hole is
  `pctx_cmode K x` (0 at the whole referent). So the `Owned`-mode share and read inductions
  (`csleaf_owned_share`, `crleaf_owned_read`) and the unblock (`cunblk_vown`) are reused
  unchanged: no induction over `ltype_bown`.
- **Share:** `type_share_vplace_noshr_comp` takes `lty_leafb lt = false` instead of
  `pctx_uend K = None`; `pctx_sleaf` at `PUniq _ K` is `pctx_sleaf E L K α` (no `lty_leafb`
  condition at the whole referent); `pctx_sleaf_comp_uend` is deleted.
- **Read:** `wp_vplace_racc_noshr_comp` takes `lty_compb lt = true` instead of
  `pctx_uend K = None`; `pctx_rleaf` at `PUniq _ K` is `pctx_rleaf K` (no
  `lty_compb lt = false`); `pctx_rleaf_comp_uend` is deleted.
- **Unblock:** `unblock_tctx_vplace_comp_deep` (place_share_comp.v): a compound place below a
  unique borrow (`pctx_ulfts K ≠ []`: strictly inside a referent, in `Owned` mode, or the
  whole referent), not a leaf, unblocked with `lty_cunblk α`, provided at least one leaf or
  padding is given back: `lty_nrc lt' 1 0 < lty_nrc lt 1 0`. The receipt of that leaf or
  padding pays the credits of the access (an unblock has no program step); the number of
  receipts given back does not depend on the depth below the borrow (`cunblk_nrc_S_gen`).
  (Without the premise, a compound unblock that gives nothing back, e.g. inside an
  `ArrayLty 0 _`, would have no credits for the access.) Helpers: `lty_cunblk_cpd`,
  `cunblk_blk_gen` (the new pattern has fewer blocked lifetimes and no opened keys).
- **Examples** (`examples/compound_uniq.v`): `x: &mut (i32, i32)` with `( *x).0` shared at `β`:
  `&*x` at `α ⊑ β` (two steps), `*x` read whole, the compound unblock after `α`, the field
  unblocked after `β` (`unblock_tctx_vplace_shr_deep`); the same for `x: &mut (u8, u32)`
  (padded, `repr(C)`) with `( *x).1` shared.
- Not done (left as recorded in §5.10): the whole unsized slice node at a fat position
  (`&*b` for `b: Box<[i32]>` split into parts, or a `&mut [i32]` referent); it needs a fat
  variant of the share (`lty_sleaf` at an unsized type, the alignment of the hole outside the
  guards).
