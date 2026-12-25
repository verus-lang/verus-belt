# The pointee's bytes in the model of `Box<T>`

Status: **design only** (2026-11-18), on branch `boxbytes-design`, written against
`memory-model` at `79838be`. No code was written and nothing was built. File:line citations are
for that commit, with paths relative to `src/lambda_verus/`. Claims marked *(expected)* were not
checked in Coq.

User decision: the bytes of the pointee are part of the spec-level model of `Box<T>` (its
syntactic type and refinement), "even if it complicates the specs". A `Box<T>` value becomes the
pointer, the pointee value and the pointee's fancy bytes, related by the byte relation. After
this, re-evaluate unions unfolded below a box pointee inside a borrowed region, and separately
below a nested `&uniq` (`union-followups.md` §2, on branch `union2-design`).

Background: `byte-prophecies.md` (fancy bytes, `fbytesₛ`, `uniq_cellₛ`, `pbrel`, `ltype_bown`),
`union-cells-and-byte-prophecies.md` (§2.3: why option (d), bytes in the refinement, failed),
`union-followups.md` (§2: the region tree T1–T3), `nested-box-slice-places.md` (fat box nodes).

## 0. Summary

- **The model.** A new syntactic type `boxₛ 𝔄` with `~~(boxₛ 𝔄) = (thin_ptr * ~~𝔄) * list fbyte`
  and `proph_interp (boxₛ 𝔄) = (thin_ptr * 𝔄) * list fbyte`. So `x.1` is the old `(l, v)` pair and
  `x.2` is the pointee's fancy bytes: `syn_vbsize v` bytes at the value-dependent MiniRust type
  (padding and enum bytes included; a slice pointee is its array; the block's slack beyond the
  value is not included). Byte-cell labels are kept, as decided by B8 (a). The bytes are not
  prophetic (`vπ ((l, v), bs) π = ((l, vπ v π), bs)`). `own_ty n ty : type (boxₛ 𝔄)` owns the
  pointee at exactly these bytes (`vbytes_frz ty l v bs`, own.v:874, instead of the existential
  `vbytes_own`, own.v:871). `&shr` keeps `at_thin_ptrₛ`.
- **Relation.** A new pure predicate `syn_vfbytes_ok v bs` (the value-dependent analogue of
  `syn_fbytes_ok`, bytes_layout.v:1447) holds for every owned box. It is stored in the
  persistent predicate of `own_ty`. `pbrel` at `boxₛ` stays *shallow* by default: it covers
  only the pointer bytes, as `at_thin_ptrₛ` does today (pbrel.v:128). A *deep* `pbrel` (the box case
  also requires `pbrel v bs` of the pointee) needs a new field in the `type` record (decision
  X-3).
- **The place layer: stale bytes in the refinement, real bytes in the byte tree.**
  - The box node's refinement and the spec value of an unfolded box keep the bytes *from when
    the box was unfolded*. Writes below the box do not update them (`pctx_set` at `POwn` keeps
    `x.2`). Unions treat their chunks the same way (`union_put`, `prfn_union`, lstate.v:193).
  - Inside the region of a unique borrow, the denotation of a box node must give the **current**
    bytes. Otherwise the lender, which folds the box back from memory, gets bytes that differ
    from the prophecy. The current bytes live in the pointee's region, where they are
    existential. So the denotation must read them from a **byte tree**, the kid of the box node.
    That is stage T1 of `union-followups.md` §2.3.
  - The tree is existential in the body and chosen by the closer *after* the update, as the
    byte state is today. Refinements stay pure functions of the spec value. So there is no
    ordering problem (§4.4).
  - **Conclusion: box bytes require T1.** With T1, a box's bytes are the kid's root bytes, and a
    union inside the pointee reads its chunks from the same kid. So the box half of the
    union-below-pointer problem is solved by the same work.
- **Folds state the new bytes by quantification.** The fold `OwnPtrLty n (OfTy ty)` →
  `OfTy (own_ty n ty)` and the root folds (`◁ₗown` → `◁ᵥ own_ty`) get
  `∀ fb, syn_vfbytes_ok y fb → post (… ((l', y), fb))`. Unfolds, reads, writes, moves and
  borrows below a box keep their statements: the owned-place root `◁ₗown{n}` carries no bytes,
  and box nodes carry stale ones. Typed stores give canonical bytes, so a whole-box store rule
  can state them exactly (§5.3).
- **Nested `&uniq` gets worse before it gets better.** Today a box unfolded below a nested
  referent inside a region is allowed (`lty_uok` at `UniqLty`, ltype.v:4593, accepts
  `OwnPtrLty` at `URoot`). With box bytes, the outer body denotes the nested borrow's current
  value by `prfn_den` of the inner refinement, which has the stale bytes. This is the same
  failure as for unions (`union-followups.md` §2.2). So either T2 (the inner tree pinned in the
  inner ghost state) comes first or together, or box unfolds below a nested `&uniq` get the
  union restriction. No example uses such a path today (§6.3).
- **Specs.**
  - Every spec that destructures a box changes: `'(l, v)` becomes `'((l, v), fbs)`.
  - Every fold of a box adds a `∀ fb` binder.
  - Equalities between values that contain boxes become equalities up to box bytes: a relation
    `≈ᵦ` and the projections `bx_thin_ptr`, `bx_val`, `bx_fbs`, `bx_pair`.
  - The partial resolution rules with a `prfn_den` conclusion need "no unfolded box" next to
    `lty_nounion`, or an `≈ᵦ` conclusion.
  - Recursive types with boxes (the list example) carry the bytes of every node in their model.
- **Byte prophecies.** The final value of a `&mut Box<T>` now contains the **final pointee
  bytes** (`(uniq_bor_future b π).2`). These are separate from `uniq_bor_fbytes b`, which are
  the pointer's bytes. With a shallow `pbrel`, nothing relates them to the final pointee value
  in a spec. A deep `pbrel` would (X-3).
- **Size.** About +3,700/−1,700 lines in five stages, 11–15 working days (§9). About 50 library
  statements change, 35 of them in their spec. About 30 example files change.

## 1. What exists

**The syntactic type of a box.**
- `own_ty n ty : type (at_thin_ptrₛ 𝔄)` (typing/own.v:1075). `~~(at_thin_ptrₛ 𝔄) = thin_ptr * ~~𝔄` and
  `proph_interp (at_thin_ptrₛ 𝔄) = thin_ptr * 𝔄` (prophecy/syn_type.v:102, 137). Further:
  - `vπ (l, v) π = (l, vπ v π)` (syn_type.v:471);
  - `syn_meta = plain_meta (ptr_mty (syn_kind 𝔄))` (876);
  - `syn_val x = ptr_val x.1 (syn_pmeta x.2)` (979);
  - `syn_fval` is the lift of `syn_val` (the default case, ~1019).
- `at_thin_ptrₛ` is shared with:
  - `&shr` (`shr_ty : type (at_thin_ptrₛ 𝔄)`, shr_bor.v:72), with `ShrLty`/`PShr`;
  - join handles (spawn.v:28);
  - the ghost points-to `points_to_ty ty := tracked_ty (own_ty (ty_bsize ty) ty)` (pptr.v:49),
    which *is* a box value.
- `pbrel` at `at_thin_ptrₛ`: plain bytes that decode to the pointer (prophecy/pbrel.v:128).

**The semantic box** (own.v:1075–1146).
- `ty_gho_own (l, v) (S d) := vbytes_own ty l v ∗ freeable_sz (own_blk n ty v) (ty_vsize ty v) l ∗ ⌜ty_vvalid⌝ ∗ ▷ ty_gho_own v d`.
- `vbytes_own ty l v := ∃ fv, ⌜ty_fval v = Some fv⌝ ∗ ⌜aligned⌝ ∗ gcont l (ty_vmty ty v) fv`.
  So the bytes are existential (`gcont`, typing/gcont.v), and `vbytes_own ⊣⊢ ∃ fbs, vbytes_frz …
  fbs` (`vbytes_own_frz`).
- The sharing predicate guards `vbytes_frz` at some frozen `fbs` (`vbytes_grd`, own.v:880).
- `wp_own_ty_store` writes `encode_value` bytes, and `wp_own_ty_new` writes them into fresh
  memory (own.v:1215–1257). So typed stores produce *canonical* bytes.

**The place layer.**
- `OwnPtrLty n lt : lty (at_thin_ptrₛ 𝔄)` (ltype.v:173). `POwn n K : pctx 𝔅 (at_thin_ptrₛ 𝔄')`
  (lpath.v:553).
- Refinements:
  - `lty_rfn (OwnPtrLty _ lt) x = inr (x.1, lty_rfn lt x.2 …)` (lpath.v:138);
  - `pctx_get`/`pctx_set` at `POwn` (lpath.v:611, 629);
  - `pctx_rfn` (lpath.v:988);
  - `prfn_struct (at_thin_ptrₛ 𝔅) = thin_ptr * prfn 𝔅` (lstate.v:193);
  - `prfn_den (inr (l', r')) = λ π, (l', prfn_den r' π)` (lstate.v:278).
- Nodes:
  - `own_node` (ltype.v:990) in `Owned` mode;
  - `own_bnode` (ltype.v:1130) in the byte-indexed interpretation. Its child is
    `ltype_own_gcp c true lt' (Owned (m + 1))`, a separate region whose bytes are existential
    (ltype.v:1843).
- The denotation at a byte state, `prfn_den_bs` (typing/bytes_layout.v:1491–1515), slices
  structs, enums, unions and slices. At every other type, pointers included, it is
  `prfn_den r` (line 1514).
- The bodies:
  - `uniq_gbody`/`cpd_body` (uniq_util.v:1129, 1156) state
    `∀ π, (wπ π).1 = prfn_den_b r (λ π, (wπ π).2.1) π`;
  - the closers choose the new byte state after the update (`cpd_rebody_gen`,
    pctx_acc.v:740);
  - the conversions choose the new hole value after the update (`vplace_conv`,
    place_puniq.v:133: `∃ y', ⌜f (pctx_get K x) y'⌝ ∗ …`);
  - the generic rule `type_change_vplace_instr` (place_puniq.v:219) takes a relation `f`
    between the old and the new hole value.
- The union restriction:
  - `uk_nounion` at `UniqLty`/`OwnPtrLty` children in `lty_uok` (ltype.v:4483, 4593–4594);
  - the flag `wp_nu`, set by `wpos_own` among others (lty_wf.v:34–66);
  - `PctxUnionOk` (lty_wf.v:1022).
  `lty_uok` accepts an unfolded box below a nested referent (`UniqLty lt'` checks
  `lty_uok URoot lt'`, and `lty_uknode URoot (OwnPtrLty …)` holds, ltype.v:4407–4437).
- Resolution with a `prfn_den` conclusion needs `lty_nounion`:
  - `tctx_drop_vplace_uniq` (place_resolve.v:241), derived from the `_b` form (164) by
    `prfn_den_bs_nounion`;
  - also place_res_rslv.v:580, 682, 863 and `lty_rslv_uniq_blk` (place_puniq.v:2051).

## 2. The new model (decision X-1)

### 2.1 Which bytes

`bx_fbs x` is the fancy bytes of the pointee at `ty_vmty ty v`, of length `ty_vsize ty v`.
These are exactly the bytes that `vbytes_frz ty l v fbs` (own.v:874) pins.
- **Padding inside the pointee**: included. Struct padding, enum bytes outside the payload and
  union bytes outside the chunks are part of the pointee's bytes. They are what a typed copy
  loses and a byte copy keeps.
- **Slack in the block**: excluded. `own_blk n ty v` may be larger than the value (the parameter
  `n` for a sized pointee, own.v:1053). Those bytes are not owned as contents, only through
  `freeable_sz`.
- **Unsized pointees**: `Box<[T]>` has `length v * syn_bsize T` bytes (the array of the
  elements). A `Box<S>` with a slice tail has the bytes of `syn_vmty v` (head, tail and trailing
  padding). The metadata stays a function of `v` (`syn_pmeta`), and the length of `bs` agrees
  with it.
- **Cells**: fancy bytes, with the labels pinned by the registry of the contents (B8 (a)). The
  labels are arbitrary local names, so the bytes of a box of a cell are known only up to their
  labels.
- **ZST pointees**: `[]`.

### 2.2 The syntactic type

The options:
- **(a) (rec)** A new constructor `boxₛ 𝔄`, the last but one in `syn_type`, with
  `~~(boxₛ 𝔄) := (thin_ptr * ~~𝔄) * list fbyte`.
  - Every fixpoint of syn_type.v gets a case, as for `fbytesₛ` (`byte-prophecies.md` §10.1):
    `proph_interp`, `abstracted_syn_type`, `vπ`, `ξl`, `syn_abstract`, the inhabitants,
    `syn_kind`/`syn_pmeta` (default `MKThin`/`PMThin`), and `syn_meta := plain_meta (ptr_mty
    (syn_kind 𝔄))` (as `at_thin_ptrₛ`). Also `syn_val ((l, v), _) := ptr_val l (syn_pmeta v)`,
    `syn_fval` (the default lift), `syn_nocell` (`true`), `sem_pmeta`, and the equality
    deciders. The new map is `box_mapₛ f : boxₛ 𝔄 →ₛ boxₛ 𝔅`, with
    `((l, v), bs) ↦ ((l, f v), bs)`.
  - `OwnPtrLty : lty (boxₛ 𝔄)` and `POwn : pctx 𝔅 (boxₛ 𝔄')`. `ShrLty`/`PShr` keep
    `at_thin_ptrₛ`.
- (b) Change `at_thin_ptrₛ` itself, so that every `at_thin_ptrₛ` value has bytes. `&shr` would then carry
  the frozen bytes too. Every `&shr` spec (~25 example files) and every shared-borrow rule would
  need a `∀ fb` for the frozen bytes, since the place's owner does not know them. Join handles
  would carry meaningless bytes. This is more churn for nothing the user asked for.
- (c) A wrapper without a constructor, such as `own_ty : type (prodₛ (at_thin_ptrₛ 𝔄) fbytesₛ)`.
  This does not work: `syn_meta (prodₛ _ _)` is the default ZST (syn_type.v:888, the default case), so the
  pointer's layout and its fat metadata are lost. And `OwnPtrLty`'s pointee is typed by the
  argument of `at_thin_ptrₛ`, not by a product.

**Order of the components.** Use `(thin_ptr * ~~𝔄) * list fbyte`, rather than `thin_ptr * (~~𝔄 * …)`. Then
`x.1` is literally the old box value, and an old spec `post -[x]` becomes `post -[(x, fb)]`.
Projections:
- `bx_pair x := x.1`, `bx_thin_ptr x := x.1.1`, `bx_val x := x.1.2`, `bx_fbs x := x.2`;
- the notation `((l, v), bs)`;
- `bx_of l v bs` as a constructor.

### 2.3 The relation (decision X-3)

- **`syn_vfbytes_ok v bs`** (pure, bytes_layout.v next to `syn_fbytes_ok`):
  `∃ R, reg_wf R ∧ length bs = syn_vbsize v ∧ ∃ fv, syn_fval v = Some fv ∧ frepr R (syn_vmty v)
  bs fv`. For a sized type it is `syn_fbytes_ok` (by `syn_vmty_sized`, `syn_vbsize_sized`).
  `vbytes_frz ty l v bs ⊢ ⌜syn_vfbytes_ok v bs⌝` holds by definition (`ty_vfbytes`, own.v:867).
  Then `syn_vfbytes_ok v bs → pbrel (vπ v π) bs` follows from `pbrel_fbytes`.
- **`pbrel` at `boxₛ`**, two options:
  - **(a) shallow (rec)**: `fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value v.1.1 (sem_pmeta
    v.1.2))`. This is the `at_thin_ptrₛ` case. `pbrel_repr` (pbrel.v) is unchanged in shape, because
    `syn_fval` of a box only sees the pointer. Sound, and it costs nothing.
  - (b) deep: the same, plus `pbrel v.1.2 v.2`. `pbrel_repr` then no longer follows from
    `syn_fval`: a `~~` box value `((l, v), junk)` has a fancy value, but its bytes are unrelated
    to `v`. Getting the deep relation for a leaf of any type that contains a box needs the type
    to vouch for it.
    - A new field of the `type` record (type.v:397):
      `ty_gho_own_bwf : ty_gho_own x d g tid ⊢ ⌜syn_bwf x⌝`. Here `syn_bwf` is a fixpoint on
      `~~` values that requires `syn_vfbytes_ok` at each box and stops at `uniq_borₛ`, whose
      current referent is owned by the borrow.
    - `own_ty`'s ownership must then carry `⌜syn_bwf v⌝` of its pointee outside the later. Its
      producers (the folds, `wp_own_ty_new`/`store`) get it from the pointee's ownership before
      it goes under `▷`.
    - About 33 type definitions get the field, most of them by a lemma `syn_bwf_nobox` for
      syntactic types without `boxₛ`. Fixpoints of types (`fix_ty`) must preserve it, which is
      an entailment into a constant and closed under limits *(expected)*.
    - Cost: +400–600 lines, 1.5–2 days. Gain: `pc_cstr` relates the final pointee bytes of a
      `&mut Box<T>` to its final pointee value.
  - With (a), `own_ty`'s persistent predicate gets `⌜syn_vfbytes_ok v bs⌝`, so that clients can
    get the relation of a *typed* box (`own_ty_fbytes_ok`).

### 2.4 Prophecies and abstraction

- `vπ ((l, v), bs) π := ((l, vπ v π), bs)` and `ξl x := ξl x.1.2`. The bytes are current
  state, not prophecies.
- `syn_abstract ((l, a), bs) := ((l, syn_abstract a), bs)`. The bytes are kept, so invariants
  and spawn specs see them. The alternative, erasing them in the abstraction, would make
  `atomic_inv`/`spawn` specs blind to bytes. That is a small decision (X-8); keeping them is
  the simpler choice.
- `uniq_borₛ (boxₛ 𝔄)`: the final value of a `&mut Box<T>` is `((l', v_f), bs_f)`.
  `bs_f` is the **final pointee bytes**, and `uniq_bor_fbytes b` is still the pointer bytes
  (§7).

## 3. The semantic type (typing/own.v)

```coq
Program Definition own_ty {𝔄} (n: nat) (ty: type 𝔄) : type (boxₛ 𝔄) := {|
  ty_gho_own x d g tid := [S(d') := d]
    vbytes_frz ty x.1.1 x.1.2 x.2 ∗ (freeable_sz (own_blk n ty x.1.2) (ty_vsize ty x.1.2) x.1.1 ∗
      ⌜ty_vvalid ty x.1.1 x.1.2⌝) ∗ ▷ ty.(ty_gho_own) x.1.2 d' g tid;
  ty_gho_pers x d g tid := [S(d') := d]
    ⌜ty_vvalid ty x.1.1 x.1.2 ∧ syn_vfbytes_ok x.1.2 x.2⌝ ∗ ▷ ty.(ty_gho_pers) x.1.2 d' g tid;
  ty_shr κ x d g tid := ⌜ty_vvalid …⌝ ∗ ▷ [S(d') := d]
    (@[κ] &&{↑NllftG; g+1}&&> vbytes_frz ty x.1.1 x.1.2 x.2) ∗ ty.(ty_shr) κ x.1.2 d' g tid;
  … |}.
```
- `ty_gho_res` is the same as `ty_gho_own`, with `ty_gho_res` inside.
- The share is simpler than today. The bytes are already exact, so `vbytes_shr_bor`
  (own.v:1031) no longer freezes; it only guards.
- `vbytes_grd_at` exists already (ltype.v), as the guard at exact bytes.
- The laws are re-proved with `vbytes_frz` in place of `vbytes_own`:
  - `wp_own_ty_load`, `wp_own_ty_store`, `wp_own_ty_new`, `wp_own_ty_delete` (own.v:1199–1276);
  - `own_ty_ne`/`contractive` (own.v:1150, 1161);
  - `own_ty_gho_*`.
- New store bytes: after a store of `w`, the bytes are `inr <$> encode_value (ty_mty ty) w`
  (`ty_bytes_encode`). A helper `syn_venc v := (λ w, inr <$> encode_value (syn_mty 𝔄) w) <$>
  syn_val v` gives them.
- `own_ty_subtype` (subtype.v:140) uses `box_mapₛ f`, whose bytes are preserved by `syn_bincl
  f` (syn_type.v:2683, from `subtype_bincl_elim`). `own_ty_resolve(_keep)` (own.v:1294, 1319)
  matches `'((l, v), _)`.
- **Ghost points-to** (pptr.v:49): `points_to_ty ty` is a tracked box, so its value gets the
  bytes too (`trackedₛ (boxₛ 𝔄)`). `PPtrFromOwn` (pptr.v:122) and its converse keep them. The
  rptr.v conversions (`own_ty_unsized_gho`, rptr.v:64) only change patterns.

## 4. The place layer

### 4.1 Refinements and contexts: stale bytes (decision X-2)

- `prfn_struct (boxₛ 𝔅) := thin_ptr * list fbyte * (place_rfn 𝔅 + prfn_struct 𝔅)`: the location,
  the bytes from when the box was unfolded, and the pointee.
  - `lty_rfn (OwnPtrLty _ lt) x := inr (x.1.1, x.2, lty_rfn lt x.1.2 …)`;
  - `pctx_rfn (POwn _ K) x … r := inr (x.1.1, x.2, pctx_rfn K x.1.2 … r)`;
  - `pctx_get (POwn _ K) x := pctx_get K x.1.2`;
  - `pctx_set (POwn _ K) x y := ((x.1.1, pctx_set K x.1.2 y), x.2)`. This **keeps the bytes**,
    as `union_put` keeps the chunks (union.v:521).
  - `prfn_wit (inr (l', bs, r')) := ((l', prfn_wit r'), bs)` and
    `prfn_den (inr (l', bs, r')) := λ π, ((l', prfn_den r' π), bs)`;
  - `prfn_rsv`, `prfn_bpins`, `prfn_bdep`, `prfn_nounion` and `prfn_mobs` get the box case of
    the old `at_thin_ptrₛ` one.
- **Why the stale bytes are carried rather than dropped.** Without them, the box case of
  `prfn_den` would need dummy bytes. Then the identity `prfn_den (lty_rfn lt x ζm q) = vπ x`,
  for places whose leaves are unblocked (lpath.v, e.g. the `prfn_den_in` uses after
  `lty_rfn_plug`), would fail at every unfolded box. With the stale bytes it holds, because
  they are `x`'s own component.
- **Why the plug laws stay true.** `pctx_rfn K x` reads the bytes of every enclosing box from
  the old `x`, and `pctx_set` keeps them. So `lty_rfn (pctx_plug K lt) (pctx_set K x y) =
  pctx_rfn K x (lty_rfn lt y)` (`lty_rfn_plug`, lpath.v:1548) is unchanged.
- **The owned-place root carries no bytes.** `p ◁ₗown{n} lt` keeps a spec value of type
  `~~(at_thin_ptrₛ 𝔄) * blk_map`. Its pointee is the place `lt`, whose bytes are existential in
  `ltype_vown`. So the many `◁ₗown` rules keep their statements, and only the conversions at
  the root change (§5.2).

**Options for X-2.**
- **(a) (rec)** Stale bytes, refreshed at the fold by `∀ fb` (this section). Only the folds and
  the value rules change.
- (b) **Exact bytes tracked by the rules.** Each write below a box updates the bytes of the
  innermost enclosing box (`pctx_bset K x offset fb`), and each write rule states
  `∀ fb, … → post (pctx_bset …)`. This needs three things:
  - closers that close at a *new* context refinement, which is what made (d1) cost 4–6 days
    (`union-cells-and-byte-prophecies.md` §2.3);
  - box nodes that pin their region's bytes, which fails at blocked leaves (whose bytes are a
    prophecy) and at moved-out leaves (junk);
  - a byte argument in every write, move, memcpy and borrow rule below a box.
  It changes most place-rule statements. Rejected.
- (c) Like (a), but with a flag on `OwnPtrLty` that records "the pointee region has not been
  written since the unfold", so that a fold without writes keeps the bytes exactly. It is
  cheap in the semantics (own_node pins the bytes while the flag is set). Every write, move and
  borrow rule below a box clears the flag, which is one more `pctx` function in about 25 rule
  statements. It is useful for paths that go through a box without changing it (the outer box
  of `swap_elem`, box_conv.v:505). This could be added later.

### 4.2 Owned mode

`own_node` (ltype.v:990) is unchanged except for its index type. The pointee's bytes stay
existential in `ltype_own_gcp (Owned (m + 1))`. Nothing in an owned place relates them to the
stale `x.2`, which is sound because nothing reads them.

### 4.3 Uniq regions: the box kid of the byte tree (T1, now required)

**Why it is required.**
- In the region of a unique borrow, the body states the controller as the denotation of the
  pinned refinement at the byte state (`uniq_gbody`, `cpd_body`).
- If the denotation of a box node had the stale bytes, then a lender that folds the box back
  (`ltype_owned_bytes_unblock_gen`, ltype.v:5678; `fat_bytes_unblock_fold(_m)`, 5641, 5666)
  would get bytes `fbs` from memory and need `bs_stale = fbs`. After a write below the box,
  that is false.
- So the box node's denotation must read the pointee region's current bytes. Those bytes are
  existential inside `own_bnode` (ltype.v:1130, 1843).
- A reborrow does not avoid this. `&mut **b` leaves `OwnPtrLty n (Blocked ty α)` in the outer
  region, and the box's bytes are then the blocked leaf's byte prophecy, which is also in the
  pointee region.

**Design.** This is T1 of `union-followups.md` §2.3 (T-1 to T-3), with one more component at
the box node:
- `btree := BT (bt_bytes : list fbyte) (bt_kids : list (nat * btree))`, and `prfn_den_bt : prfn
  𝔄 → btree → proph 𝔄` (bytes_layout.v, replacing `prfn_den_bs`).
- **The box case**:
  `prfn_den_bt (inr (l', _, r')) t := λ π, ((l', prfn_den_bt r' (bt_kid t) π), bt_bytes (bt_kid t))`.
  The stale bytes in the refinement are ignored; the bytes come from the kid.
  The `uniq_borₛ` case is the T-2 case of union-followups.md, through `bt_kid` once T2 is done.
- `own_bnode`: `tπ π = BT (inr <$> ptr bytes) [(0, tπ' π)]`, with the child at its own tree:
  `ltype_bown c true lt' (m + 1) (pat_own p) r' tπ'` instead of `ltype_own_gcp …`.
- `ltype_own_bown : ltype_own_gcp (Owned m) ⊣⊢ ∃ tπ, ltype_bown … tπ` (ltype.v:2240) keeps the
  272 uses of `ltype_own_gcp`.
- `ltype_bown_obs` (bown_obs.v:749) observes the shallow `pbrel` at the root bytes. Under X-3
  (b) it would also observe the deep relation at box nodes: the kid's `ltype_bown_obs`, by
  induction.
- **Unfolding the root `OfTy (own_ty)` of a referent** (`cpd_unfold_uniq_gen`). The controller
  was `vπ ((l', y), fbs)`. Afterwards it is `prfn_den_bt (inr (l', fbs, inl (PlaceIn y)))
  (BT ptr [(0, bt_leaf fbs)])`, which is the same value: the `own_ty` ownership pins `fbs`, and
  the unfolded pointee owns exactly those bytes. So the controller does not jump.
- **The lender fold of a box node.**
  - The pointee's `owned_bytes_unblock` already gives the exact bytes and the joint equalizer
    `prfn_beqz r' bπ' y fbs` (ltype.v:4923), now at the kid.
  - Together with the pointer bytes, this is the equalizer of the box node with
    `vπ ((l', y), fbs)`.
  - The fold gives `OfTy (own_ty n ty)` at `((l', y), fbs)`, with `vbytes_frz` at the bytes it
    has.
  - Unlike today, the box case of the fold-back does not convert through
    `ltype_bown_nounion`: the pointee is read at its kid.
- **The partial resolution forms** (`tctx_drop_vplace_uniq_b` and the three others,
  place_resolve.v:164, place_res_rslv.v) quantify over a tree `t` with `prfn_bpins_t r t π`, as
  in union-followups.md §2.4.

### 4.4 How the closers obtain the new bytes

The question: refinements are fixed before the update, so can the bytes of a box node be a
function of the actual byte state?
- **Not in the refinement.** The context refinement `pctx_rfn K x ζm q` is computed from the old
  spec value before the access. The new bytes exist only after the update. This is reason 2 of
  the failure of option (d) (`union-cells-and-byte-prophecies.md` §2.3). Option X-2 (b) would
  repair it at the cost of the rule statements.
- **Yes as an existential at the box node, pinned by the pointee's ownership, exposed in the
  tree.**
  - In a uniq region, the box node's bytes are the root bytes of its kid. The child
    `ltype_bown … tπ'` pins them to the pointee's exact contents.
  - The closer converts the new node with `ltype_own_bown` *after* the update and chooses the
    whole tree `tπ'`, kids included. The existing `cpd_rebody_gen` view shift already returns
    `∃ bπ'` (pctx_acc.v:740), and with T1 it returns `∃ tπ'`.
  - The controller update `pc_upd` happens after that, so the ordering is the existing one.
- **At a fold**, the hole changes and its new value is chosen after the update. The conversions
  return `∃ y'` (`vplace_conv`, place_puniq.v:133), so the fold picks `y' = ((l', y), fbs)`
  with the bytes it read from the pointee. The rule's spec quantifies over them.
- **At a box leaf**, the bytes are in the value and pinned exactly by `own_ty`'s ownership.

## 5. Rule statements

### 5.1 Unchanged

- All read, write, memcpy, move, borrow and share rules through any `K`. They are generic in
  `K`, and `pctx_set` at `POwn` keeps the bytes.
- The unfolds of a box (`type_unfold_oplace_own_instr`, `tctx_unfold_oplace_own`,
  `type_unfold_vplace_own_any_instr`, place_own.v:159, 181; place_proj_cases.v:643). Their
  statements are `post -[x]`, and only the index type `at_thin_ptrₛ 𝔅` of `K` becomes `boxₛ 𝔅`. The
  slice and tail conversions at a box node change the same way (place_fat.v,
  slice_own_place.v).
- Every `◁ₗown` rule (the root carries no bytes, §4.1).
- The closers (`pctx_gcloser`/`vcloser`/`vfcloser`, `cpd_rebody(_gen)`), apart from T1's
  internal tree.

### 5.2 Changed (library)

Folds and root conversions (the bytes are quantified):

| rule | new spec |
|---|---|
| `tctx_fold_oplace_own` (place_own.v:169), `type_fold_vplace_own_any_instr` (place_proj_cases.v:660), `type_fold_oplace_own…` | `∀ fb, syn_vfbytes_ok y fb → post (pctx_set K x ((l', y), fb))` with `((l', y), _) := pctx_get K x`; as an instance of `type_change_vplace_instr` with `f y y' := y'.1 = y.1 ∧ syn_vfbytes_ok y.1.2 y'.2` |
| `tctx_oplace_to_own` (place_own.v:62), `tctx_vplace_fold_own` (vplace.v:193), `tctx_oplace_slice_to_own`, `tctx_oplace_own_slice_fold` (slice_own_place.v:99, …) | `∀ fb, syn_vfbytes_ok x.1.2 fb → post -[(x.1, fb)]` (with the blocking map where the target is a place) |
| `tctx_own_to_oplace(_gen)` (place_own.v:43, place_root.v:35), `tctx_vplace_unfold_own` (vplace.v:172), `tctx_own_slice_to_oplace` | the bytes are dropped: `post -[(a.1, [])]` |
| `type_change_vplace_own_fat_instr`, `type_change_oplace_own_fat_instr` (place_fat.v), when they fold a box node | the relation gets the bytes conjunct |

Value rules (the bytes are exact where the operation determines them):

| rule | new spec |
|---|---|
| `type_new_bytes_instr`, `type_new_bytes` (subtype.v:44, 69) | `∀ l junk, post -[((l, junk), replicate n (inr Uninit))]` (exact) |
| `type_unsize_own(_path)(_gen)_instr` ×4 (unsize.v:177–255), `type_unsize_pcell_own_instr` (pcell_slice.v:118) | `post -[((a.1.1, f a.1.2), a.2)]` (exact: the array and the slice have the same bytes) |
| `tctx_subtype_own_ty` (subtype.v:253), `own_ty_subtype`/`eqtype` | `box_mapₛ f` (exact, by `syn_bincl`) |
| `type_pcell_new_instr`, `type_pcell_from_own_instr`, `type_pcell_into_inner_instr` (pcell.v:419, 525, 568) | `∀ fb, syn_vfbytes_ok _ fb → …`: the cell's labels are new, and the contents' bytes are those inside the cell |
| `type_load_own_ty_copy_instr` (value_ctx.v), `type_slice_len_own_instr`, `type_delete_own_slice_instr` (slice.v:128, 150), `type_delete_own_tstruct_instr` (tstruct.v:95), `type_offset(_from)_inb_own_instr` (minirust_ops.v:895, 909), `own_ty_resolve(_keep)` | patterns only (`a.2` → `a.1.2`, `'(l, v)` → `'((l, v), _)`) |
| pptr.v / rptr.v conversions | patterns and `trackedₛ (boxₛ 𝔄)` |
| new: `type_store_own_ty_instr` (a store of a plain value into a box value, without unfolding) | `post -[((l, v), syn_venc v)]`: exact canonical bytes (`wp_own_ty_store`) |

Resolution (the `prfn_den` conclusion is false at an unfolded box, because of the stale
bytes):

| rule | change |
|---|---|
| `tctx_drop_vplace_uniq` (place_resolve.v:241), `lty_rslv_uniq_blk` (place_puniq.v:2051), place_res_rslv.v:580, 682, 863 | premise `lty_nounion lt` → `lty_bfree lt` (no `UnionFieldLty` and no `OwnPtrLty`; solved by computation); new variants `…_beq` under `lty_nounion` alone, concluding `uniq_bor_future x.1 π ≈ᵦ prfn_den (…) π` |
| the `_b` forms (place_resolve.v:164 and three others) | over trees (T1) |

Restriction until T2 (decision X-5 (b)):

| rule | change |
|---|---|
| `type_unfold_vplace_own_any_instr`, `type_change_vplace_own_fat_instr` (when below a `PUniq`) | premise `PctxNestOk K` (no `PUniq`/`PResUniq` strictly below the innermost `PUniq` step above the hole; the flag of `PctxUnionOk` without `wpos_own`) |

**Count.** About 50 library statements change:
- about 10 folds and root conversions;
- about 20 value rules and lemmas;
- 5 resolution premises and 5 new `≈ᵦ` variants;
- 4 `_b` forms;
- 2 restricted unfolds;
- about 10 that only change the index type of `K`.
Of these, about 35 change their spec. The interface report has about 140 lines that mention
boxes (`grep -c` on interface.md); most of them are index types and patterns.

### 5.3 Helpers to keep specs readable

- Projections `bx_pair`, `bx_thin_ptr`, `bx_val`, `bx_fbs`, and `bx_of` (§2.2).
- **Equality up to box bytes**: `beq {𝔄} : 𝔄 → 𝔄 → Prop`, notation `≈ᵦ`, and its `~~` twin.
  It is a fixpoint on the syntactic type that ignores the bytes component at every `boxₛ` and is
  structural elsewhere (products, sums, structs, enums, lists, slices, union entries), with
  `=` at the leaves.
  - Lemmas: `beq_nobox : syn_nobox 𝔄 → (v ≈ᵦ w ↔ v = w)`, so the specs of box-free types keep
    their `=`; `beq_refl/sym/trans`; `beq_vπ`.
  - `prfn_den_bt_beq : prfn_nounion r → prfn_den_bt r t π ≈ᵦ prfn_den r π` (the value part does
    not depend on the tree).
  - About 150 lines.
- `syn_venc v` (canonical bytes of a plain value) and `syn_venc_ok : syn_val v = Some w →
  syn_vfbytes_ok v (syn_venc v)`.
- A spec combinator for the folds: `box_fold_post y Φ := ∀ fb, syn_vfbytes_ok y fb → Φ fb`, with
  the notation `∀ᵦ fb ∈ y, Φ`.
- For recursive types: the list example's model becomes
  `rlistₛ 𝔄 := boxₛ (listₛ (𝔄 * (thin_ptrₛ * fbytesₛ)))`. Each element carries the location *and the
  bytes* of the next node. `list_to_sumₛ`/`sum_to_listₛ` move the bytes along
  (examples/list.v:41–60), and `list_resolve` matches `'(x, _)` as before *(expected)*.

## 6. Examples

### 6.1 Estimate

About 38 example files mention boxes. The ones that change are those whose spec mentions a box
value:
- the `own_ty` arguments: `'(l, v)` patterns, about 25 files;
- the folds before a return: a `∀ fb` per fold, e.g. box_conv.v (`set_sb`, `swap_elem`),
  box_fat_nodes.v, box_slice*.v, slice_nested.v, tstruct_*.v, place_own.v, place_rules.v,
  untested_paths.v;
- list.v and niche.v (models of recursive or niche-optimized types with boxes);
- pptr examples (points-to values).
Estimate: about 30 files, about 80 lemmas, +500/−350 lines. The proofs mostly change in the fold
steps (one more `intros fb Hfb`).

Examples that resolve a borrow while a box in its referent is still unfolded must fold first,
or use the `≈ᵦ` variant. None was found by a grep for `tctx_drop_vplace_uniq` next to a
`POwn` below `PUniq` *(expected; to be checked file by file)*.

### 6.2 New examples

1. **A union in a borrowed box** (T1, `union-followups.md` §2.5 example 1):
   `fn f(s: &mut Box<U>) { let r = &mut (**s).a; *r = 5 }`. While `r` lives, the outer body's
   value of the box is `((l, (union_merge cs₀ 0 (field bytes of the kid), ponly 0 (Some _))),
   bytes of the kid)`. The chunks and the box bytes come from the same kid, so they agree.
2. **Final pointee bytes**: `fn keep(b: &mut Box<u32>) -> &mut Box<u32> { **b = 5; b }`. Its
   spec: `bx_val (uniq_bor_future b π) = (l, 5)`, with `bx_fbs` free under X-3 (a), or related
   by `pbrel` under X-3 (b).
3. **Exact bytes after a store**: `let b = Box::new(5u32)`, with spec `b = ((l, 5),
   syn_venc 5)`.

### 6.3 Nested borrows

No example has `POwn` below a nested `PUniq` inside a region:
- a grep for `PUniq … (PUniq … (POwn` and `UniqLty (OwnPtrLty` finds nothing;
- the `POwn … (PUniq α (PUniq β …))` contexts of new.v, place_deep.v and place_res.v have the
  box at the root of an owned place.

So the restriction X-5 (b) costs no example. It does lose a feature that exists today:
`***x = 5` for `x: &mut &mut Box<u32>` without the reborrow `&mut **x`.

## 7. Byte prophecies

- **`&uniq` of a box.** `uniq_bor_fbytes b` (`byte-prophecies.md` §10.1) is the final bytes of
  the referent, i.e. the box's pointer (8 or 16 bytes). The new model adds the final bytes of
  the pointee, *in the value*: `bx_fbs (uniq_bor_future b π)`. This holds for every box reached
  through the borrow, at any depth, which gives nested byte prophecies for boxes without new
  prophecy variables.
- **What relates them.**
  - The body equation, at the tree, makes the controller's box bytes the kid's bytes. These are
    the pointee region's memory, pinned at the blocked leaves to their reborrows' final bytes
    (`prfn_bpins_t`).
  - In a spec, only `pc_cstr` relates final components. Under X-3 (a) it relates the pointer
    bytes only.
  - Under X-3 (b), `uniq_own_future_fbytes` (uniq_bor.v) gives
    `pbrel (bx_val …) (bx_fbs …)` for the final value as well.
- **`pc_upd`'s observation.** `ltype_bown_obs` at a box node needs the pointer bytes and the
  metadata observation (`prfn_mobs` of the kid, §10.5 item 13 of byte-prophecies.md), as today.
  Under X-3 (b) it also needs the kid's observation, by induction.
- **Reborrows of a whole box** (`&mut s.bx`). The blocked leaf's prophecy `PlaceGhost x₀ ζi`
  denotes a box value, final bytes included. Its byte prophecy `PlaceGhostB` is the pointer's
  bytes. Nothing new is needed.
- **Partial resolution** gives the box bytes only through the tree (`∀ t, prfn_bpins_t r t π →
  future = prfn_den_bt r t π`). The `≈ᵦ` form drops them.

## 8. Unions below pointer nodes, re-evaluated

### 8.1 Below a box inside a borrowed region

- **Box bytes do not fix the stale chunks by themselves.** `prfn_den` of a box node still has
  no access to the current bytes of the pointee. The model only *adds* a component, the box
  bytes, that needs the same thing.
- **They force the fix.** The box bytes must be current at every close (§4.3), so the byte
  tree's box kid (T1) is no longer optional. Once the box node's denotation reads its pointee
  at the kid, an unfolded union in the pointee reads its chunks from that kid. That is the T1
  result of union-followups.md, at no extra cost.
- **What is left for boxes.**
  - Remove `uk_nounion` at the `OwnPtrLty` children (ltype.v:4594, 4617).
  - Stop setting `wp_nu` in `wpos_own` (lty_wf.v).
  - Then R2 (`type_unfold_vplace/oplace_union_instr`, place_union.v) is accepted on paths
    through `POwn` inside a region.
  - The struct-tail part (`uk_tnounion`, §12.4 of the background doc) stays until T3. Today it
    applies to boxes of tail structs whose tail holds an unfolded union.
- **Consistency for free.** The chunks of a union in a box and the box's bytes come from the
  same kid, so the prophetic value of the box is self-consistent (example 6.2.1).

### 8.2 Below a nested `&uniq`

- **Unions: unchanged.** The outer body still denotes the nested borrow's current value by
  `prfn_den r'`. Its chunks are stale, and the inner byte state is in the inner body. This
  needs T2: the inner tree pinned in `lstate_t`, readable by the outer `UniqLty` node
  (union-followups.md T-4).
- **Boxes: a new instance of the same problem.**
  - Today it is sound and allowed. After the change, a box unfolded inside a nested referent has
    a current value with bytes that only the inner body knows.
  - The outer lender folds the inner borrow back at the inner controller's value, which has the
    real bytes, while the outer prophecy has the stale ones.
  - So: either T2, or the restriction X-5 (b) on box unfolds below a nested `&uniq`. This is the
    same flag as `PctxUnionOk` once `wpos_own` no longer sets it.
- **After T2**, both restrictions go away together. `prfn_den_bt` at a `UniqLty` node reads
  the pinned inner tree, and the inner tree has the inner box kids and union bytes. Box bytes
  make T2 more valuable: it removes a restriction that box bytes would otherwise add.

### 8.3 Assessment

- **Box bytes ⇒ T1.** T1 ⇒ unions below boxes in regions, almost free.
- **Box bytes + no T2 ⇒ a new restriction** for boxes below nested borrows, a feature loss with
  no affected example.
- **T2 ⇒ both restrictions lifted.**
- The remaining risk is T2's own risk: the reordered ghost updates in the closers, and the
  nested lender fold (union-followups.md §2.6).
- Nothing about box bytes makes T2 harder *(expected)*: the box kids live inside the inner tree
  that T2 pins.

## 9. Decisions

The default is marked **(rec)**: it is what "use your recommendations" selects.

**X-1. The syntactic type of a box.**
- **(a) (rec)** A new constructor `boxₛ 𝔄`, with `~~ = (thin_ptr * ~~𝔄) * list fbyte`.
- (b) Change `at_thin_ptrₛ` for every user (`&shr` gets frozen bytes, with `∀ fb` in every
  shared-borrow rule).
- (c) A product with `fbytesₛ`: rejected (it loses the layout).

**X-2. Bytes of an unfolded box.**
- **(a) (rec)** Stale bytes in the spec value and the refinement, current bytes in the byte
  tree inside uniq regions, and `∀ fb` at the folds.
- (b) Exact bytes tracked by every rule: rejected (closers with new context refinements, and
  most rule statements change).
- (c) (a) plus an "untouched" flag on `OwnPtrLty`, so that a fold without writes keeps the
  bytes. This can be added later (+300 lines, about 25 statements).

**X-3. `pbrel` at a box.**
- **(a) (rec)** Shallow (the pointer bytes), plus `⌜syn_vfbytes_ok v bs⌝` in `own_ty`'s
  persistent predicate.
- (b) Deep, with a new `type` field `ty_gho_own_bwf` (+400–600 lines, 1.5–2 days). It gives the
  relation between the final value and the final bytes of a `&mut Box<T>`'s pointee.

**X-4. Order of the components.**
- **(a) (rec)** `((l, v), bs)`, so that `x.1` is the old value.
- (b) `(l, (v, bs))`.

**X-5. Boxes below nested `&uniq` inside a region.**
- (a) Do T2 before, or together with, box bytes: no restriction at any time.
- **(b) (rec)** Box bytes first, with `PctxNestOk` on the two box-unfold rules (no example is
  affected), then T2, which deletes it together with the union restriction. This keeps the
  high-risk T2 in a merge of its own.
- (c) Box bytes without ever doing T2: the restriction stays.

**X-6. Resolution with an unfolded box.**
- **(a) (rec)** Keep the `=` statements under `lty_bfree`, and add `≈ᵦ` variants under
  `lty_nounion`.
- (b) Only the `≈ᵦ` statements. This changes the spec of every existing use, even for box-free
  referents, where it is `=` by `beq_nobox`.

**X-7. Exact store bytes.**
- **(a) (rec)** Add `type_store_own_ty_instr` (a store into a box value with canonical bytes),
  keeping the place rules as they are.
- (b) No new rule.

**X-8. Abstraction.**
- **(a) (rec)** `syn_abstract` keeps the bytes.
- (b) It erases them.

If the user says "use your recommendations": X-1 (a), X-2 (a), X-3 (a), X-4 (a), X-5 (b),
X-6 (a), X-7 (a), X-8 (a).

## 10. Staged plan

Each stage ends with a clean full build, a commit, a push to `share`, a merge into
`memory-model`, and a regenerated interface report.

| stage | contents | size | days | risk |
|---|---|---|---|---|
| **S1 = T1** | the byte tree (`btree`, `bt_slice` laws, `prfn_den_bt`, `prfn_bpins_t`, `prfn_bok_t`), `ltype_bown` and the nodes at trees, `own_bnode` with the pointee at its kid, the bodies at trees (leaf-only kids for nested borrows), the box-pointee fold read at the kid, `uk_nounion` dropped at `OwnPtrLty` and `wpos_own` no longer setting `wp_nu`, `_b` resolution forms at trees; example 6.2.1 (union-followups.md §3, T1) | +900/−300 | 3–3.5 | high: the churn of the byte state's type |
| **S2** | `boxₛ` in every fixpoint of syn_type.v, pbrel.v (shallow), `box_mapₛ`, `syn_vfbytes_ok`, `beq`/`≈ᵦ` with its lemmas, projections, `syn_venc`; nothing uses them yet | +450/−20 | 1–1.5 | low |
| **S3** | box bytes: `own_ty` at `boxₛ` with exact bytes; `OwnPtrLty`/`POwn` re-indexed; the box cases of `prfn_struct`/`prfn_wit`/`prfn_den`/`prfn_rsv`/`pctx_rfn`/`pctx_get`/`pctx_set`/`lty_rfn` with stale bytes; the box case of `prfn_den_bt` with the kid's bytes; the lender fold at `((l', y), fbs)`; `cpd_unfold_uniq_gen` at a box root; the folds with `∀ fb`; the value rules (§5.2); `lty_bfree` and the `≈ᵦ` resolution variants; `PctxNestOk` (X-5 (b)); `type_store_own_ty_instr`; pptr/rptr; list.v and the examples (§6) | +1,850/−900 | 5–7 | medium–high: the volume, the lender fold, the examples |
| **S4 = T2** | `lstate_t`, `cpd_own_t`, `ltype_uown_t`, the pinned inner tree, the reordered ghost updates in `cpd_rebody(_gen)` and the uniq_util.v re-body lemmas, the nested lender fold; deletes `PctxNestOk` and `uk_nounion` at `UniqLty`; examples `h`/`k` of union-followups.md §2.5 and a box one (`***x = 5` for `x: &mut &mut Box<u32>`) | +550/−200 | 2–3 | high (union-followups.md §2.6) |
| **S5 = T3** | tails read from their offset; delete `wp_nu`, `pctx_gnu`/`pctx_nu`, `lty_hok`'s second conjunct, `uk_tnounion`, `PctxUnionOk`; R2 without the premise | +150/−300 | 0.5–1 | low |

Totals: about +3,900/−1,700 lines, 11.5–16 days. S1 and S2 are independent and can each be merged
on their own; S3 needs both. With X-3 (b): +400–600 lines and +1.5–2 days in S3. With X-5 (a), S4
moves before S3, and S3 loses `PctxNestOk` (−100 lines).

Why S1 comes before S3 rather than with it: S3 alone is not sound in uniq regions (§4.3), so
S3 cannot be merged without the tree. T1 alone is useful and mergeable (unions below boxes),
which splits the high-risk churn of the byte state's type from the high-volume churn of the box
values. This is the same reasoning as B11 (b) in byte-prophecies.md §10.2.

## 11. Gaps that remain

- The box bytes after a fold are known only through `syn_vfbytes_ok` (X-2 (a)). Typed stores of
  whole values are exact only through the value-level store rule (X-7).
- Under X-3 (a), the final pointee bytes of a `&mut Box<T>` are not related to its final value
  in specs.
- Until S4, there are no box or union unfolds below a nested `&uniq` inside a region.
- The bytes of a box of cells are known only up to their labels (B8 (a)).
- `&shr` carries no bytes (X-1 (a)). A spec about the frozen bytes behind `&T` is not
  expressible.

## 12. Implementation status of S1 (= T1) (branch `box-bytes-wip`)

S1 is done: the whole development builds, with the byte trees as the byte state of the place
layer, and the union restriction is lifted below the pointees of boxes inside a region (§12.1).
It remains below nested and resolved unique borrows (S4 = T2) and in the tails of structs with
an unsized tail (S5 = T3).

Decisions taken in the code (internal, not in the interface):
- **The tree** (bytes_layout.v, `btree`): `BT bt_bytes bt_kids`, kids keyed by offset (N-2 (a)).
  Only the kids at an offset inside the bytes count (`bt_inkids`); `bt_slice o n` keeps the
  in-range kids in `[o, o+n)`, re-based; `bt_kid` is the in-range kid at offset 0; `bt_norm`
  drops the out-of-range kids, and the denotation and the pins do not see them
  (`prfn_den_bt_norm`, `prfn_bpins_t_norm`). Node trees: `bt_ptr`, `bt_fill` (fields over
  padding), `bt_mid` (payload between rests), `bt_app`, `bt_concat`; their slice laws need only
  the lengths of the children's bytes (`bt_slice_fill_zip`, `bt_slice_mid`, `bt_slice_app_l/r`,
  `bt_slice_concat_uniform`), as the byte laws did. Nodes of leaves are leaves
  (`bt_fill_leaves`, …).
- `prfn_den_bs`/`prfn_bpins` became `prfn_den_bt`/`prfn_bpins_t` on trees; the box case
  (`at_thin_ptrₛ`, `inr`) reads the pointee at `bt_kid`; `prfn_nounion` is deep at boxes;
  `prfn_bdep` is generic in the byte-state type. The node laws of pbrel_nodes.v are restated on
  trees (`prfn_den_bt_struct_fill`, `_sum_fill`, `_union_fill`, `_slice_concat`, `_slice_app`,
  `_tstruct_fill`, `_asslice`, `_array_concat`, and the `prfn_bpins_t_*` laws).
- **Bodies** (uniq_util.v). `uniq_gbody` has no tree: its equation is
  `prfn_den_ok r (λ π, (wπ π).1) (λ π, (wπ π).2.1)` (the controller is the denotation of `r` at
  *some* tree whose bytes are the controller's), and `leaf_contents` takes the denotation `vπ`
  directly (`prfn_place_v r vπ` instead of `prfn_place_b r bπ`). So the leaf-only lemmas
  (`uniq_gbody_triv_*`) keep their statements. `cpd_body` has `∃ p r tπ` with
  `bt_bytes (tπ π) = (wπ π).2.1`, `(wπ π).1 = prfn_den_b r tπ π` and `prfn_bok r tπ`.
- **Deviation: the node of a compound body is at an agreeing tree.** `cpd_contents … tπ` holds
  `guarded_upd (⧖ ∗ ∃ tπ', ⌜bt_agree r tπ tπ'⌝ ∗ node p r tπ')` (same bytes and the same
  denotation of `r`). Reason (a gap of the design): when the root `OfTy (own_ty n ty)` of a
  referent is unfolded (`vplace_conv_own_unfold_uniq`, place_proj_cases.v), the body's tree is
  fixed outside the lazy update, but the pointee's bytes (the kid) are only known inside it
  (they are existential in `own_ty`'s ghost ownership until S3). With the agreement, the body
  is at `λ _, bt_leaf fbs` and the node at the real tree. `cpd_rebody(_gen)` return the node at
  the agreeing tree. In S3 the box value has its bytes, so the agreement could be dropped
  again (the unfolds can compute the tree from the value); it is harmless to keep it.
- **Nodes** (ltype.v): every `*_bnode` is at `tπ : proph btree` with a tree equation
  (`struct_tree`, `bt_mid`, `elems_tree`, `bt_app`); leaves through `bleaf F r tπ :=
  ∃ bπ, ⌜∀ π, tπ π = bt_leaf (bπ π)⌝ ∗ F r bπ` (so the leaf definitions keep their byte
  states); `res_bleaf`/`moved_bleaf` directly at `bt_leaf fbs`; `ptr_bcell l l' pm tπ tπ'`
  (`tπ π = bt_ptr (inr <$> bs) (tπ' π)`); `own_bnode` has `∃ tπ'` with the child
  `ltype_bown c true lt' (m + 1) (pat_own p) r' tπ'` (in `ltype_bown` and in the `Uniq` case of
  `ltype_own_gcp`); `uniq_bnode`/`res_bnode` have a leaf kid (`λ _, bt_leaf []`) until S4.
- `cpd_unfold_uniq(_gen)`: the body is at `λ _, bt_leaf fbs`, and the conversion returns the
  node at an agreeing tree; the pin premise is `∀ t π, prfn_bpins_t r t π`.
- **The port of the later files.**
  - The obligations of the region read the pointee of a box at the kid: `ltype_bown_obs`
    observes `pbrel (prfn_den_b r tπ π) (bt_bytes (tπ π))` (a box: by
    `sem_pmeta_prfn_den_bt`); `ltype_bown_dep` covers the kid (`proph_dep_constr bt_ptr`);
    `ltype_bown_pin_gen` gives the pins of the pointee at the kid (`ptr_bcell_kid`, from
    `PTR_SIZE_pos`: a pointer has bytes).
  - `fat_bytes_unblock_fold_m` takes the pointee at its tree (`ltype_bown … tπ'`) and returns
    the equalizer of the pointee at that tree (§12.1).
  - `cpd_rebody_gen` (pctx_acc.v) is as `cpd_rebody`: the old node is at an agreeing tree.
  - `cpd_gbody_pin` (place_res_view.v) keeps the tree in the unnested part
    (`∃ tπ, ⌜bytes⌝ ∗ ⌜den⌝ ∗ ⌜prfn_bok⌝ ∗ …`); the users freeze it. `llftl_bor_cpd_contents(_step)`
    return the node at an agreeing tree (`∃ tπ', ⌜bt_agree r tπ tπ'⌝ ∗ &{κ} …`), and their
    leaf view callback gets the agreement.
  - `uniq_res_cpd` (place_res_rslv.v) resolves to a predicate with the tree existential
    (`∃ tπ, (∀ π, pins ∧ value = prfn_den_b r tπ π) ∧ tπ ./ ζl`); the dependency of the value
    comes from that tree.
  - The `_b` forms are on trees: `∀ t, prfn_bpins_t r t π → … = prfn_den_bt r t π`
    (`tctx_drop_vplace_uniq_b`, `type_giveup_vplace_uniq_b_instr`, `lty_res_uniq_cpd_b`,
    `vroot_res_uniq_cpd_b`, `uniq_res_cpd`, `uniq_nval_res_cpd`).
  - The unfold of a box at the whole referent (`ownptr_ofty_unfold_bown`, place_proj_cases.v)
    is the case of the agreement: the node's tree is `bt_ptr (inr <$> bs) (bt_leaf fbs')`,
    with the pointee's frozen bytes `fbs'` from the ghost ownership of `own_ty`.
  - General tree lemmas in bytes_layout.v: `btree_inhabited`, `bt_inkids_concat`,
    `bt_app_assoc`, `bt_concat_app`; `elems_tree_app` in ltype.v.

### 12.1 Unions below box pointees inside a region (the rest of S1)

- **The restriction at boxes is gone.** `lty_uok`/`lty_bok` (ltype.v) have no `uk_nounion` at
  the `OwnPtrLty` child; `wpos_own` (lty_wf.v) does not set `wp_nu`, and `pctx_gnu` (lpath.v)
  does not set its flag at `POwn`. So `PctxUnionOk K` holds for a `K` that goes through `POwn`
  inside a region, e.g. `PUniq α (POwn n PHole)`, and R2 (`type_unfold_vplace_union_instr`)
  applies there. The statement of R2 is unchanged (the class is the same; only its value on
  such contexts changed).
- **The fold of a box pointee** (`fat_bytes_unblock_fold_m`) has no `lty_nounion` premise. It
  returns `▷ (prfn_den_b r tπ :== vπ x)`, the pointee's equalizer at its tree (from
  `prfn_beqz_eqz`). The box case of `ltype_owned_bytes_unblock_gen` combines it with the
  pointer bytes: the box node's tree is `bt_ptr (inr <$> bs) (tπ' π)`, its kid is `tπ' π`
  (`ptr_bcell_kid`, moved from bown_obs.v to ltype.v), so `prfn_den_b (inr (l', r')) bπ` is
  `(l', prfn_den_b r' tπ')`, which is equalized with `(l', x)`.
- `fat_bytes_unblock_fold` (the fold of a nested referent, `owned0_unblock_fold`) keeps its
  `lty_nounion` premise and converts with `ltype_bown_nounion`/`prfn_den_b_nounion` itself:
  the restriction at `UniqLty` (`uk_nounion`) is unchanged until S4.
- **Nothing else depended on the restriction at boxes.** The observation (`ltype_bown_obs`:
  at a box, `pbrel` of the pointer depends only on the address and the metadata,
  `sem_pmeta_prfn_den_bt`), the dependency (`ltype_bown_dep`), the pins (`ltype_bown_pin_gen`,
  at the kid), R2/R3 (`vplace_conv_union_unfold`/`_fold`, which were already generic in `K`),
  the closers and the `_b` resolution forms (on trees) built unchanged. The `lty_nounion`
  corollaries of resolution (`tctx_drop_vplace_uniq`, `type_giveup_vplace_uniq_instr`, …) keep
  `lty_nounion`, which is deep: they still exclude an unfolded union below a box.
- **The proofs that changed** are the `OwnPtrLty` cases of the structural lemmas over
  `lty_uok`/`lty_bok`/`lty_wfg` (`lty_bok_unone`, `lty_uok_unone`, `lty_bok_uok_unone`,
  `lty_gok_plug_change`, `lty_uok_feq` in lpath.v; `lty_wfg_nu`, `lty_wfg_setnu`,
  `lty_wfg_gok` in lty_wf.v; `ltype_bown_pin_gen` in bown_obs.v).
- **Examples** (typing/examples/union_box.v, §2.5 of union-followups.md, examples 1 and 2):
  - `f_type`: `fn f(s: &mut Box<U>) { let r = &mut (**s).a; *r = 5 }`: the box unfolded
    (`type_unfold_vplace_own_any_instr`), R2 at `PUniq α (POwn 4 PHole)`, the field reborrowed at
    a local `β ⊑ ϝ`, written through, the reborrow resolved and ended
    (`unblock_tctx_vplace_deep`), R3, the box folded, `s` resolved. Spec: `a` valid in the
    current value, and for the bytes `fb` of `5`, `future(s) = (l', (union_merge cs 0 fb,
    ponly 0 (Some 5)))` where `(l', (cs, _))` is the current value.
  - `g_type`: `fn g(s: &mut S) { (*s.bx).a = 5 }` for `S { n: u32, bx: Box<U> }`: the referent
    and the box unfolded, R2 at `PUniq α (PField SL +[OfTy u32t] (POwn 4 PHole) +[])`, the write,
    R3, the box folded. Spec: `future(s) = -[n; (l', (union_merge cs 0 fb, ponly 0 (Some 5)))]`.
  - The example in §2.5 of union-followups.md also reads `s.bx.b` afterwards; that needs a
    transmute (a gap), so `g` only writes.
- **What remains of the restriction**: `wp_nu` is set by `wpos_uniq`/`wpos_res` (a nested or a
  resolved unique borrow inside a region) and by `wpos_field` at the tail of a struct with an
  unsized tail inside a region; `pctx_gnu` likewise; `uk_nounion` at `UniqLty` and
  `uk_tnounion` at tails. These go in S4 (T2) and S5 (T3).

## 13. Implementation status of S3 (branch `box-bytes-s3`)

Decisions X-1 (a), X-2 (a), X-3 (a), X-5 (b), X-6 (a), X-7 (a), X-8 (a) are implemented.
Deviations from the design and choices taken in the code:

- **The owned-place root carries stale bytes** (the claim of §4.1 is false). `p ◁ₗown{n} lt`
  is notation for `p ◁ₗ OwnPtrLty n lt` (vplace.v), so its value is a box value:
  `oplaceₛ 𝔄 = vplaceₛ (boxₛ 𝔄)`, `(((l, bs), x), ζm)`. The bytes `bs` are those of when the
  box was unfolded (as at every `POwn`); `oplace_own` ignores them. Most `◁ₗown` rules keep
  their statements (they use `x.1.1`/`x.1.2`, and `x.1.1` is now the pair of the location and
  the bytes). `tctx_own_to_oplace` keeps the box value (`post -[(a, [])]`);
  `tctx_oplace_to_own`, `tctx_vplace_fold_own` and the fold rules quantify the current bytes
  (`∀ fb, syn_vfbytes_ok (bx_val x.1) fb → …`). The value relation of the folds is
  `box_refold` (place_own.v).
- **Ghost points-to permissions keep their bytes** (user decision). `points_to_ty ty :=
  tracked_ty (own_ty (ty_bsize ty) ty)`, so a permission's model is the box value
  `((l, bs), x)`. `typed_pptr_to_own(_slice)` and `typed_pptr_from_own(_slice)` keep the bytes
  exactly. `typed_pptr_borrow_mut` (pptr.v, and `typed_pptr_borrow_mut_slice` in rptr.v)
  states the permission's final value through the new borrow's full prophecy:
  `uniq_bor_future bor π = ((l, uniq_bor_fbytes bor' π), uniq_bor_future bor' π)`. The
  proof uses `uniq_body_transform_bytes` (uniq_util.v), the forced form of
  `uniq_body_transform_bdep`, whose old value is a function `fp v bs` of the value *and the
  bytes* of the new borrow's prophecy (`uniq_gbody_map_dep` got the same generalization;
  `uniq_body_transform_dep` is its corollary for maps that ignore the bytes). The raw byte
  prophecy (`uniq_bor_fbytes`, not the `bfit`-normalized `PlaceGhostB` form) is used: at the
  end of the new borrow it is equalized with the exact bytes `fbs'` it gives back, which are
  the bytes of the permission's box (`vbytes_frz ty l y fbs'`), so `syn_vfbytes_ok` holds for
  them by `vbytes_frz_vfbytes_ok`. The old controller's constraint is trivial (the permission
  is zero-sized, its `pbrel` is `fbs = []`). `own_lv_ty` (the box at some bytes) is deleted.
- **Restricted positions** (X-5 (b) and the struct tails). `lty_wfg` requires `wp_nu s =
  false` at an `OwnPtrLty` node, as at a `UnionFieldLty` node: no unfolded box below a nested
  or resolved unique borrow inside a region, nor in the tail of a struct with an unsized tail
  there (the tail is read at the static size of its type by `prfn_den_bt`, which would lose
  the kid of a box node). The rules that unfold a box at a hole that may be such a position
  take `PctxNestOk K` (lty_wf.v; the same condition `pctx_nu K = false` as `PctxUnionOk`):
  `type_unfold_vplace_own_any_instr`. The owned-path rules need nothing (`lty_wf_to_owned_nu`).
  S4 (T2) removes the nested part, S5 (T3) the tail part.
- **Names.** The predicates of the restricted positions are now about unions *and* boxes:
  `lty_bfree`, `prfn_bfree`, `uk_bfree`, `uk_tbfree`, `ltys_lbfree`, `prfns_lbfree`,
  `ltype_bown_bfree`, `prfn_den_bt_bfree` (renamed from `*nounion*`; the box case of
  `prfn_bfree` and `lty_bfree` is `False`). `lty_nounion`/`prfn_nounion` are the weak
  predicates (no union; boxes allowed), used by the `≈ᵦ` variants
  (`prfn_den_bt_beq : prfn_nounion r → prfn_den_bt r t π ≈ᵦ prfn_den r π`,
  `lty_rfn_nounion`).
- **`≈ᵦ` resolution variants**: `tctx_drop_vplace_uniq_beq`,
  `type_giveup_vplace_uniq_beq_instr`, `lty_res_uniq_cpd_beq`, `vroot_res_uniq_cpd_beq`.
  `lty_rslv_uniq_blk` has no `≈ᵦ` variant: its proof sets the new controller to `prfn_den r`,
  which with unfolded boxes is not the body's denotation (a variant would set it to the
  denotation at the body's tree; not needed by any example).
- **The box root of a referent** (`vplace_conv_own_unfold_uniq`, place_proj_cases.v):
  `cpd_unfold_uniq_gen` takes the byte tree of the body as a function `T x' fbs` of the value
  and the bytes of the payload; the box uses `bt_ptr fbs (bt_leaf (bx_fbs x'))`, the bytes of
  the box value. `bt_agree` in `cpd_contents` is kept (the agreement is then reflexive).
- **Value rules.** `type_new_bytes(_instr)`: `∀ l junk, post -[((l, replicate n (inr Uninit)),
  junk)]`. Unsizing and subtyping keep the bytes (`box_mapₛ`). The pcell rules quantify the
  new bytes. `type_store_own_ty_instr` (value_ctx.v): `∀ fb, syn_venc y = Some fb → post
  -[((a.1.1, fb), y)]` (the old pointee is dropped). `wp_own_ty_store`/`new` give
  `inr <$> encode_value (ty_mty ty) v`.
- **Projections** (place_proj.v): `pctx_meq` has a box case (the box folded at the current
  bytes of its pointee, as the unique-borrow case); `pu_own` takes `PctxNestOk K`;
  `proj_own_fold` quantifies the bytes. `type_borrow_proj_root_instr`/`type_borrow_proj_instr`
  (place_proj_rules.v) conclude with `≈ᵦ` (their contexts may unfold boxes; they use
  `type_giveup_vplace_uniq_beq_instr`, `proj_unf_nounion`).
- `type_change_vplace_own_fat_instr` needs no `PctxNestOk`: it changes the pointee of a box
  node that is already unfolded (it does not create an `OwnPtrLty`).

### 13.1 Status of S3

S3 is done: the whole development builds, without `Admitted`. The examples were ported
mechanically (§13.1 of the WIP status: `boxₛ` in the syntactic types, box patterns
`((l, bs), v)`, one `∀ fb` binder per fold in the specs, `≈ᵦ` turned into `=` by `beq_nobox`
for box-free referents). Specs worth noting:
- **Folds below a borrow or in a collection state a rebuilt value.** A box folded inside a
  unique borrow or inside a slice or struct of boxes gets new bytes `fb`, so the spec states
  the rebuilt value (`uniq_bor_set_current x ((bx_thin_ptr …, fb), …)`,
  `<[k := ((bx_thin_ptr s, fb), bx_val s)]> ss`) instead of the unchanged value (box_conv.v,
  box_fat_nodes.v, slice_nested.v `get_at2_type`).
- **Lists.** `rlistₛ 𝔄 := boxₛ (listₛ (𝔄 * (thin_ptrₛ * fbytesₛ)))` (list.v): every element carries
  the location and the bytes of the box of the next node (§0: recursive types with boxes carry
  the bytes of every node).
- **Niches.** niche.v has `_box` variants of the null-niche lemmas for a `boxₛ` payload
  (`Option<Box<T>>`); the `at_thin_ptrₛ` ones stay for `Option<&T>`.
- `examples/box_bytes.v`: `keep` and `store5` (§6.2.2–3); `examples/union_box.v` (§6.2.1).

## 14. S4 (= T2) status (branch `box-bytes-s4`)

S4 is done for the library and the examples, with decision (b) of the orchestrator (§14.4).
S5 (T3) is not done (§14.3).

### 14.1 The code

- **The pinned tree.** The state of the body of a unique borrow has a tree component:
  `lstate_t p r tπ` (lstate.v; `lstate p r := lstate_t p r (λ _, bt_leaf [])`,
  `lstate_t_inj`). `btree` is defined in lstate.v, its laws stay in bytes_layout.v.
  - `cpd_body` pins its own tree (`ghost_var (cell_γ c) (1/2) (lstate_t p r tπ)`);
    `uniq_gbody` has its state at some tree (`∃ tπ, …`), which the leaf-only lemmas ignore.
  - The owner: `cpd_own_t … r tπ` holds `cpd_state γ p r tπ := ghost_var γ (1/2) (lstate_t p
    r tπ) ∗ ⌜prfn_bdep r tπ⌝`; `cpd_own` has `∃ tπ, cpd_state …` in the same position
    (`cpd_own_ex`).
  - The children of the nodes of nested borrows: `uown_t lt bnode leaf κ ξi p r tπ`
    (`⌜lty_ufeq lt⌝ ∗ cpd_own_t … tπ` for a compound `lt`; the leaf `∗ ⌜∀ π, tπ π = bt_leaf
    []⌝` otherwise), `ltype_uown_t`, `ltype_uown_t_ex`, `ltype_uown_t_dep` (ltype.v), and
    `uown_t_own`/`own_uown_t` (pctx_acc.v: to and from `ltype_own_gcp … (Uniq κ ξi)`).
  - `uniq_node`, `uniq_nval` and `uniq_bnode` have `∃ tπ', ⌜prfn_bdep r' tπ'⌝` outside the
    laters and the child at `tπ'`; in `uniq_bnode` the kid of the pointer is `tπ'`
    (`ptr_bcell … tπ tπ'`). `uniq_rnval` (the root of a place rooted at a value) has no tree;
    `uniq_rnval_nval` gives the `uniq_nval` at the constant leaf tree.
- **The denotation** (bytes_layout.v). `prfn_den_bt` at `uniq_borₛ` reads the referent at
  `bt_kid t`; so do `ltype_bown_obs`, `ltype_bown_dep` and the lender fold of a nested borrow.
  `prfn_bfree`/`prfn_nounion` and `lty_bfree`/`lty_nounion` are deep at nested and resolved
  unique borrows. `prfn_bpins_t` has no pins at a nested borrow (its kid is pinned by the
  nested body).
- **Tails** (decision (b)). The fields of a struct with an unsized tail are read at
  `fslice_t true o r t = bt_slice o (mty_size (syn_vmty (prfn_wit r))) t`: the size of the
  value-dependent MiniRust type at the metadata of the refinement (`fslice_t_sized`: the head
  fields are sized, so they are read at `tslice`). `prfn_den_bt_tstruct_fill` (pbrel_nodes.v)
  reads the tail at its tree (`tslice_tstruct_fill_tail`), with no `prfn_bfree` premise; it
  needs the head fields sized and the metadata of the bytes to be that of the tail's
  refinement. `pbrel_tstruct_fill_den` (bown_obs.v) gets the metadata from the observation
  `prfn_mobs`, and `fat_bytes_unblock_tstruct` (ltype.v) gets the sizedness of the head fields
  from their frozen bytes (`fields_bytes_frz_sized`, bytes_exact.v). `prfn_bpins_t` still has
  no pins at such a struct (sound; weaker for the `_b` resolution forms). Deleted:
  `ltype_bown_bfree(_gen)`, `bown_bfree_stmt`, `fields_bown_bfree`, `fields_bown_lbfree`,
  `elems_bown_bfree`, `ltys_bown_bfree`, `ltys_lbfree`, `ltys_uok_lbfree`, `ltys_bok_lbfree`,
  `prfns_lbfree`.
- **The ghost updates.** `cpd_rebody` updates to `lstate_t p' r' bπ'` (its argument).
  `cpd_rebody_gen` (pctx_acc.v) updates the state inside the closer's callback, after the view
  shift `VS` returns the new tree; the owner's half comes back through the frame of the closer
  (`R ∗ ∃ tπ, cpd_state γ p' r' tπ`). The unfolds (`struct_ofty_unfold_uniq`,
  `cpd_unfold_uniq_gen`, the unfold of a nested borrow in place_puniq.v, `cpd_open` in
  place_opened.v) update the state once they know the tree. `cpd_gbody_pin` (place_res_view.v)
  is at the pinned tree (a parameter); its users freeze the tree of the node.
- **The nested lender fold.** `owned0_unblock_fold` and `fat_bytes_unblock_fold` (no
  `lty_bfree` premise) give the equalizer at the tree of the node; `cpd_own_unblock_fold` and
  `ltype_uniq_unblock_fold` give it at the pinned tree; the `UniqLty` case of
  `ltype_owned_bytes_unblock_gen` reads the kid (`ptr_bcell_kid`). So a nested referent folds
  back for its lender whatever is unfolded in it (the risk of union-followups.md §2.6 does not
  arise).
- **The restriction below nested borrows is gone.** `lty_uok`/`lty_bok` have no `uk_bfree` at
  the `UniqLty` child; `wpos_uniq` (lty_wf.v) and `pctx_gnu` at `PUniq` (lpath.v) do not set
  the flag `wp_nu`. The flag is set only in the tail of a struct with an unsized tail inside a
  region (`wpos_field`) and below a resolved unique borrow there (`wpos_res`, a position that
  `lty_wfg` already rejects). So `PctxNestOk K` and `PctxUnionOk K` are the same condition
  (`pctx_nu K = false`), true on every context that does not go through such a tail, e.g.
  `PUniq α (PUniq β PHole)`: the box-unfold rules and R2 apply below a nested borrow.

### 14.2 Statements and examples

- **No statement of a typing rule changed**, and the manifest is unchanged. What changed is
  the value of `prfn_den_bt` (and so the meaning of the `_b` resolution forms,
  `tctx_drop_vplace_uniq_b`, …) at a nested unique borrow (the referent at the kid) and at the
  tail of a struct with an unsized tail (the tail at the size of its value), and the value of
  `PctxNestOk`/`PctxUnionOk` on contexts through `PUniq`.
- **Existing examples** needed no change (a clean `make -j6` of every file of `_CoqProject` takes 35 min; the library is done after 34): those that discharge `PctxNestOk`/`PctxUnionOk` by
  `apply _`/computation still do (the classes are kept).
- **New example** `examples/union_nested.v`, `store3` (`***x = 5` for `x: &mut &mut
  Box<u32>`): the nested borrow unfolded (`type_unfold_vplace_uniq_instr` at `PUniq α PHole`),
  the box unfolded below it (`type_unfold_vplace_own_any_instr` at `PUniq α (PUniq β PHole)`,
  refused before S4 by `PctxNestOk`), the write, the box and the nested borrow folded back, and
  `x` resolved. Spec: for the bytes `fb` of `5`, `future(x) = (((bx_thin_ptr (cur (cur x)), fb),
  5), future(cur x))`.
- **Not done**: examples `h` and `k` of union-followups.md §2.5 (R2 below a nested borrow; the
  same mechanism as `store3`). For `h`, the `_b` resolution form does not pin the bytes of the
  union in the referent of the nested borrow (no pins at nested borrows), so its spec would
  quantify the chunk bytes (`∀ fb`) instead of stating `fbytes r`.

### 14.3 What remains for S5 (T3)

With decision (b) nothing semantic uses the tail restriction: the tails are read at the size
of their values, so a union, a box or a nested borrow in a tail has its chunks and its kid. S5
can delete, with no new premise anywhere: the flag `wp_nu` (lty_wf.v, with `wpos_nu`,
`wpos_setnu`, `lty_wfg_nu`, `lty_wfg_setnu`, `nu_or_le`, `uk_bfree_of_wfg` and the conjuncts
`wp_nu s = false` at `OwnPtrLty`/`UnionFieldLty` in `lty_wfg`), `pctx_gnu`/`pctx_nu` and the
second conjunct of `lty_hok` (lpath.v, with `lty_bfree_plug_gnu`), `uk_tbfree`/`uk_bfree` in
`lty_uok`/`lty_bok` (ltype.v), and `PctxUnionOk`/`PctxNestOk` with their premises on
`type_unfold_vplace_union_instr`, `type_unfold_oplace_union_instr`,
`type_unfold_vplace_own_any_instr`, `pu_own` and the projection rules. The examples that pass
these premises lose the goal (mechanical). Not done in S4 for lack of time.

### 14.4 The decision

The first S4 attempt found that the claim of union-followups.md T-6 is false without a new
condition: the tail restriction relied on `ltype_bown_bfree` (`lty_bfree lt → … ⊢ ⌜prfn_bfree
r⌝`), which fails once `prfn_bfree` is deep at nested borrows (the refinement of a nested
referent is only in the nested body). Options: (a) forbid unfolded nested borrows in tails (a
new premise `PctxUnionOk` on `type_unfold_vplace_uniq_instr`); (b) read the tails at the size
of their values, so that tails need no restriction. Decision of the orchestrator: (b),
implemented as in §14.1.

## 15. S5 (= T3) status (branch `box-bytes-s5`)

S5 deletes the restriction on unfolded unions and boxes in the tail of a struct with an unsized
tail inside the region of a unique borrow, with the flag machinery. With the tails read at the
size of their values (§14.1, decision (b) of §14.4), no proof used it; no new premise was
needed anywhere.

### 15.1 What was deleted

- lty_wf.v: the field `wp_nu` of `wpos` (`WPos` has six fields; `wpos_field s u b :=
  wpos_child s (uk_field (wp_uk s) u b)`, `wpos_res` keeps no flag), `wpos_nu`, `wpos_setnu`,
  `nu_or_le`, `lty_wfg_nu`, `lty_wfg_setnu`, `uk_bfree_of_wfg`, `pctx_gpos_nu`,
  `pctx_gpos_owned_nu`, `pctx_gpos_view_nu`, `pctx_pos_shr_nu`, `lty_wf_to_nu`,
  `lty_wf_to_owned_nu` (their users take `lty_wf_to_all`), the conjuncts `wp_nu s = false` at
  `OwnPtrLty` and `UnionFieldLty` in `lty_wfg`, and the classes `PctxUnionOk`, `PctxNestOk` with
  their instances `pctx_union_ok_own`, `pctx_nest_ok_own`.
- lpath.v: `pctx_gnu`, `pctx_nu`, `pctx_gnu_le`, `pctx_gnu_mono`, `uk_inr`,
  `lty_bfree_plug_gnu`, `lty_bfree_plug_change`, `ltys_bfree_app`, and the second conjunct of
  `lty_hok` (now `lty_hok K lt := lty_gok (pctx_uopen K) (pctx_ukpos K) lt`).
- ltype.v: `uk_bfree`, `uk_tbfree`, and the conjunct `uk_tbfree k u (hnilb lts') lt'` at each
  field in `lty_uok`, `lty_bok`, `ltys_uok`, `ltys_bok`.
- `lty_nounion`/`lty_bfree` stay: they are premises of the resolution corollaries (`=` forms).

### 15.2 Statement changes

- Typing rules that lose a premise: `type_unfold_vplace_union_instr` and
  `type_unfold_oplace_union_instr` (R2, place_union.v) lose `` `{!PctxUnionOk K} ``;
  `type_unfold_vplace_own_any_instr` (place_proj_cases.v) and `proj_own_unfold` (place_proj.v)
  lose `` `{!PctxNestOk K} ``; the constructor `pu_own` of `proj_unf` loses `PctxNestOk K`.
- Internal lemmas: `lty_wfg_unfold_union`, `lty_wfg_unfold_own`, `lty_wfg_unfold_union_moved`,
  `lty_wfg_ofres_own` and `lty_wfg_proj_view` lose their premise `wp_nu s = false`;
  `lty_gok_plug_change`, `lty_uok_plug_change` and `lty_hok_gukpos` lose the flag argument
  `nu` and the premise `pctx_gnu K k nu → lty_bfree lt'`; `ltys_uok_app`, `ltys_bok_app`,
  `lty_uok_field`, `lty_bok_field` lose the `uk_tbfree` conjuncts.
- Definitions with a changed body: `wpos` (and `wpos_top`, `wpos_child`, `wpos_slice`,
  `wpos_shr`, `wpos_res`, `wpos_uniq`, `wpos_open`, `wpos_field`, `wpos_uref`), `lty_wfg`,
  `lty_uok`, `lty_bok`, `lty_hok`.
- The examples needed no change: they discharged the classes by instance resolution.

### 15.3 Examples

- Existing examples: unchanged except a comment (`examples/union_tail.v`).
- New `examples/tail_box.v`, `write_uniq_tail_box`: `*s.data[2] = v` for `s: &mut B`,
  `B { len: usize, data: [Box<i32>] }`, by `type_write_proj_instr` along `[PjField 1;
  PjConstIndex 2; PjDeref]`: `pu_tcindex_uniq` (the tail element below the borrow), then
  `pu_own` (the box unfolded in the tail, refused before S5 by `PctxNestOk`). Spec: `2 <
  length data` and, for the bytes `fb` of `v`, the current value of `s` becomes `-[len;
  <[2 := ((bx_thin_ptr (data !!! 2), fb), v)]> data]`. The index is a constant: with a runtime index
  (`PjIndex vi`) the fold of the box states the bytes of the element at `eval_path vi`, which
  the spec cannot relate to the integer value of `vi`.
- The example of union-followups.md §2.5 item 5 (a union in a head field) is
  `examples/union_tail.v`, `set_tu_a_mut` (S4).

### 15.4 Build

A clean `make -j8` of every file of `_CoqProject` (432 files, with `examples/tail_box.v`)
takes 35 min; `make interface` was regenerated after it.
