# Union follow-ups: `MkUnion` with cells, and unions below pointer nodes in a region

> **Superseded** (2026-12-05) by the union places redesign (`design_docs/union-places.md`, implementation decisions in `design_docs/union-places-handover.md`): the union places of this document are replaced by `UnionLty`/`PUnionF`.

Status: **design only** (2026-11-17), written against `memory-model` at `b340901`. No code was
written and nothing was built. File:line citations are for that commit, with paths relative to
`src/lambda_verus/`. Claims marked *(expected)* were not checked in Coq.

Implementation of item 1: done (M1+M2 in §1.7, M3 in §1.8). Implementation of item 2: done, in the stages of `box-bytes.md` (§12 T1, §14 T2, §15 T3). The
restriction is deleted (`PctxUnionOk`, `wp_nu`, `pctx_nu`, `uk_tbfree`), so §2.1 describes the
state before the work.

User requests:
1. **Lift `MkUnion`'s no-cell premise.** Design how `MkUnion`, or an equivalent at the place
   level, can build a union whose field contains cells. Cover union subtyping with cells if it
   comes cheaply.
2. **Unions below pointer nodes inside a borrowed region.** This is P3-2 (b), also called B5 (b).
   Lift the restriction that an unfolded union may not sit below a nested `&uniq` referent or
   below a box pointee inside the region of a unique borrow.

Background: `union-cells-and-byte-prophecies.md` (decision C-4 in §9, gaps in §11, outcomes in
§12–§16), `byte-prophecies.md` (§7.2 and B5 in §9), `unions.md` (§6, items 6 and 11).

## 0. Summary

- **Item 1 is mostly a ghost-state problem, and it is cheap.**
  - The reason recorded so far ("a cell has no MiniRust value, so a `MkUnion` operand cannot be
    a cell", C-4 (a); `unions.md` §6 item 11) is not the real obstacle. `p ◁ᵥ ty` already
    carries cells in transit: `val_own` holds a MiniRust value `w` together with
    `val_cells (ty_mty ty) fv w` (typing/value_ctx.v:35–39). `MkTuple` and `MkVariant` already
    take operands with cells (`val_cells_tuple`, `val_cells_enum`, value_ctx.v:149, 272;
    example typing/examples/pcell_parts.v).
  - The real obstacle is the **fancy chunks**. The fancy value of the result,
    `FVUnion fcs ces`, contains the chunks of the fancy bytes, byte-cell labels included
    (`frepr_union`, lang/fvalue.v:203–213). The spec value must state them (`x.1 = fcs`,
    `union_fval`, prophecy/syn_type.v:969). But the closer of a value in transit
    (`gtransit`, typing/gmb_cells.v:644) returns contents `gcont l' m fv` with an *existential*
    registry and existential fancy bytes. So nobody knows the labels before the store. Also,
    `ucanon` (syn_type.v:2487) computes the spec chunks from `syn_val a`, which is `None` for a
    value with cells.
  - **Design (rec).**
    - `gtransit` exposes the *label pattern* `lp` of the value in transit. Its closer then
      returns the exact contents at `fb_mix lp bs'`.
    - A new lemma `val_cells_union` gives the cells in transit of a union made of one field.
    - A new rule `type_mk_union_cell_instr` states the chunks as `union_merge UL 𝔄l
      (uinit_chunks UL 𝔄l) i fb`, for every `fb` with `umk_ok a fb`. That is the length, and
      `fb` is the encoding when `a` has a MiniRust value.
    - The MiniRust semantics does not change (`MkUnionS`, lang/lang.v:613).
    - Cost: about +450/−40 lines, 1.5 days.
  - **Union subtyping with cells** does not follow from this work, but it is cheap on its own.
    `union_subtype`/`union_eqtype` drop `NoCellL`, and `syn_bincl_union_map` is proved at the
    fancy level, through the field-wise `syn_bincl` and `syn_cells_pres`. About +220/−50 lines,
    0.5–1 day.
- **Item 2 needs a region tree.**
  - Why: the denotation of a region at its byte state (`prfn_den_bs`, typing/bytes_layout.v:1491)
    reads a pointer node by `prfn_den` of the pointee (lines 1513–1514). That denotation has
    the stale chunks `s.1` of any union unfolded inside the pointee (`prfn_den`, lstate.v:292).
  - The current bytes of such a union live in another region:
    - for a box pointee, the bytes are existential inside `own_bnode` (ltype.v:1130, 1843);
    - for a nested `&uniq` referent, they are in the inner body (`cpd_body`, uniq_util.v:1156),
      which the outer body cannot see.
  - **Design (rec): a byte tree.**
    - Type: `btree := BT (bytes : list fbyte) (kids : list (nat * btree))`, with each kid at
      the offset of its pointer.
    - Every byte state of `ltype_bown` and of the bodies becomes `proph btree`, and the root
      bytes stay the controller's bytes.
    - At a pointer node, `prfn_den_bt` reads the pointee at the kid at offset 0 of its slice.
    - A box pointee is owned in the region, so its kid is its own byte tree in `ltype_bown`.
    - A nested `&uniq` referent is another body. Its tree is **pinned in its ghost state**:
      `lstate p r` becomes `lstate_t p r t`, so the outer `UniqLty` node knows it through the
      owner half. The closers already update both halves.
    - This does not fail the way option (d) did (§2.3 of the background doc). The tree is
      existential in the semantic interpretation and in the ghost state. It is never part of a
      refinement that `lty_rfn` must compute, and the ghost update moves to after the new tree
      is chosen (§2.4).
  - **`PctxUnionOk` can then be deleted**, together with `wp_nu`, `pctx_gnu`/`pctx_nu`,
    `uk_nounion`/`uk_tnounion` in `lty_uok`/`lty_bok`, and the second conjunct of `lty_hok`.
    This needs the trees for boxes and nested borrows, plus the tail fix of
    `union-cells-and-byte-prophecies.md` §12.4: a struct with an unsized tail reads its tail
    from its offset on. The flag at `PResUniq` is vacuous, because a `ResUniqLty` is never
    foldable inside a region (`lty_uknode`, ltype.v:4407–4437, default `False`).
  - **Statements.**
    - R2 (`type_unfold_vplace/oplace_union_instr`) loses `PctxUnionOk K`.
    - The `_b` resolution forms (`tctx_drop_vplace_uniq_b` and three others) quantify over a
      tree `t` instead of bytes `bs`.
    - The closers keep their statements *(expected)*.
    - Cost: about +1,500/−700 lines, 5–7 days, in three stages that can each be merged on
      their own: boxes, then nested borrows, then tails and the deletion.
- **Order (rec).** Item 1 first: it is small and independent, and it fixes a statement that is
  in the interface. Then item 2 in stages T1–T3 (§5).

## 1. Item 1: `MkUnion` with a cell field

### 1.1 Current state

- **The rule.** `type_mk_union_instr` (typing/union_val.v:18–22):
  ```coq
  NoCell (𝔄l !!ₗ i) →
  typed_instr E L I +[p ◁ᵥ tyl +!! i] (MkUnion (syn_mty (unionₛ UL 𝔄l)) i p)
    (λ v, +[v ◁ᵥ union_ty UL tyl])
    (λ post '-[a], post -[(ucanon UL 𝔄l i a, ponly i (Some a))]).
  ```
  Its proof rewrites the operand by `val_own_nocell` (union_val.v:26), so it has a MiniRust
  value `ty_val a = Some w`. It builds the result with `syn_val_ucanon` (syn_type.v:2850) and
  `val_cells_intro` (the cell-free transit, value_ctx.v:51).
- **The semantics.** `MkUnionS` (lang/lang.v:613–616) needs `fs !! i = Some (o, fm)` and
  `val_wf fm v`. It returns `VUnion (union_chunks chs (list_inserts o (encode_value fm v)
  (replicate sz Uninit))))`. It works on the plain value `v`.
- **Values with cells.**
  - `val_own ty x tid v := ∃ w d fv, ⌜v = MLitV w ∧ ty_fval x = Some fv⌝ ∗ val_cells (ty_mty ty)
    fv w ∗ ⧖d ∗ ty_gho_own x d d tid` (value_ctx.v:37–39).
  - `val_cells = gtransit` (value_ctx.v:35; gmb_cells.v:644–646):
    ```coq
    gtransit m fv v := ⌜val_wf m v ∧ ∀ w0, fv = fv_lift w0 → v = w0⌝ ∗
      ∀ l' bs', ⌜decode_value m bs' = Some v⌝ -∗ l' ↦b bs' ={lazyE}=∗ gcont l' m fv.
    ```
    `gcont l m fv = ∃ R fbs, gfbytes l fbs ∗ ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv`
    (typing/gcont.v:169).
  - Producers of `gtransit`:
    - `gcont_open` (gmb_cells.v:662), from the closer `gclose R m fbs fv v`, whose result is the
      *exact* `gfbytes l' (fb_mix fbs bs') ∗ gcells ∗ ⌜frepr R m (fb_mix fbs bs') fv⌝`
      (gmb_cells.v:224–226);
    - `gtransit_lift` (648);
    - `val_cells_tuple` (value_ctx.v:149) and `val_cells_enum` (272), the only places that
      unfold `gtransit` (value_ctx.v:160, 277).
  - Consumers that only forget the shape: `gtransit_close` (gmb_cells.v:728), `wp_gtransit_store`
    (991), `gtransit_wf` and `gtransit_lift_inv`.
- **The fancy union** (lang/fvalue.v:199–213). `frepr_union … : … → frepr R (MUnion fs chs sz
  al) fbs (FVUnion (fchunks chs fbs) ces)`.
  - The chunks of the *fancy* bytes are part of the value, with the labels of the cells (`inl`).
  - A cell's labels are its registry entry: `frepr_cell` needs `R !! g = Some (m, cs)` and the
    bytes `inl <$> cs` (fvalue.v:183). `R` is existential in `gcont`.
- **The spec chunks.** `ucanon` (syn_type.v:2487–2494) is `map (map inr)` of the MiniRust
  chunks of `syn_val a`, and `[]` if `syn_val a = None`. For a cell, `syn_val (pcellₛ _) = None`
  (syn_type.v:982).
- **Subtyping.** `union_subtype`/`union_eqtype` (typing/union.v:549, 565) take `NoCellL 𝔄l`,
  `NoCellL 𝔅l`. They go through `syn_bincl_union_map` (488), which uses `syn_bincl_same` and
  `syn_fval (f x) = syn_fval x` via `syn_fval_nocell`. It also uses `syn_bincl_decode` (422),
  which needs `NoCell` of both fields.

### 1.2 The core problem

1. **The labels are chosen at the store, but the spec value fixes them at `MkUnion`.** The
   result's spec value `x` has `ty_fval x = Some (FVUnion x.1 ces)`, so `x.1` must be the fancy
   chunks of the bytes that the later store will produce. That store runs the field's closer,
   which picks its own `R` and fancy bytes (`gcont`, existential). So the labels inside the
   field, and even its plain bytes, are not known when `MkUnion` runs.
2. **The plain bytes of the field.** The chunks inside the field are the stored bytes, which are
   `encode_value fm w` at the chunk positions (`decode_value` at `MUnion` reads the chunks).
   The closer must keep those bytes, which `gtransit` does not state. `gclose` does state it,
   by `fb_mix`.
3. **`ucanon` has no cell case.** For a value with cells it gives `[]`, which has the wrong
   length.
4. **Not a problem: cells outside the chunks.** By coverage (`ul_covered`,
   lang/minirust.v:3245), the used bytes of field `i` lie in the chunks. So the cell's contents,
   which are used bytes of `fm`, survive `MkUnion`, as they survive a typed move of a union with
   a cell entry (§15.1 of the background doc). Padding of `fm` outside the chunks is lost, as in
   MiniRust.

### 1.3 Design

**D1. `gtransit` exposes the label pattern** (typing/gmb_cells.v):
```coq
gtransit m fv v :=
  ⌜val_wf m v ∧ ∀ w0, fv = fv_lift w0 → v = w0⌝ ∗
  ∃ lp : list (positive + abyte), ⌜length lp = mty_size m ∧ (∀ w0, fv = fv_lift w0 → Forall is_plain lp)⌝ ∗
    ∀ l' bs', ⌜decode_value m bs' = Some v⌝ -∗ l' ↦b bs' ={lazyE}=∗ gcont_c m l' fv (fb_mix lp bs').
```
- `gcont_c` (gcont.v:175) is the exact form, and `gcont = ∃ fbs, gcont_c … fbs` (`gcont_c_ex`,
  gcont.v:179). So `gtransit_close` and `wp_gtransit_store` keep their statements and get a
  one-line `gcont_c_ex` step.
- The producers:
  - `gcont_open`: `lp := fbs`, the fancy bytes of the source. `gclose` already returns
    `fb_mix fbs bs'` with its `frepr`. For a lift, `fbs` is plain by `frepr_lift`
    (fvalue.v:397).
  - `gtransit_lift`: `lp := inr <$> replicate (mty_size m) Uninit`. Then `fb_mix lp bs' =
    inr <$> bs'`, and `gcont_of_bytes` (gcont.v:386) is exact.
  - `val_cells_tuple`: `lp := fill_fields (zip offsets lps) (inr <$> replicate sz Uninit)`. It
    needs an exact form of `gcont_tuple` (`gcont_c_tuple`, about 40 lines). The registry merge
    after closing is unchanged.
  - `val_cells_enum`: `lp := inr Uninit … ++ lp_payload ++ inr Uninit …`. `gcont_enum_intro`
    (value_ctx.v:203) already builds these bytes explicitly; restate it at `gcont_c`.

**D2. `val_cells_union`** (typing/value_ctx.v, next to `val_cells_enum`):
```coq
Lemma val_cells_union fs chs sz al i o fm fv w :
  mty_wf (MUnion fs chs sz al) → fs !! i = Some (o, fm) →
  ranges_sub (shift_ranges o (mty_used fm)) chs →
  val_cells fm fv w -∗ ∃ fb, ⌜umk_bytes fm w fb⌝ ∗
    val_cells (MUnion fs chs sz al)
      (FVUnion (fchunks chs (list_inserts o fb (inr <$> replicate sz Uninit))) (ucell_of i fv))
      (VUnion (union_chunks chs (list_inserts o (encode_value fm w) (replicate sz Uninit)))).
```
- `ucell_of i fv := if fv_cells fv = [] then [] else [(i, fv)]`.
- `umk_bytes fm w fb := fb = fb_mix lp (encode_value fm w)` for the `lp` of D1. It is exported
  as: `length fb = mty_size fm`, and `(∀ w0, fv = fv_lift w0 → fb = inr <$> encode_value fm w0)`.
- **The closer.** Given `bs'` that decodes to the union value:
  - The chunks of `bs'` are those of the value. So `bs'` agrees with `encode_value fm w` on the
    chunk positions of field `i`, and with `Uninit` on the others.
  - `ul_covered_decode` (minirust.v:3316) and `decode_encode_value` (minirust.v:2121) give
    `decode_value fm (list_slice o (mty_size fm) bs') = Some w`. This is the argument of
    `syn_val_ucanon` (syn_type.v:2873–2880).
  - The field's closer gives `gcont_c fm (l' +ₗ o) fv (fb_mix lp slice)`.
  - The union's fancy bytes are `inr <$> b1 ++ fb_mix lp slice ++ inr <$> b2`. `frepr_union`
    applies with `ces = ucell_of i fv` and `ufs = [(o, fm)]`: coverage is the premise, and the
    bytes outside the field are plain.
  - Their chunks equal the stated ones. At a label they are the label. At a plain position
    inside the field they are `bs'`, which is the encoding there. Outside the field they are
    `Uninit` in both.
  - If `fv` has no cells, the lemma is `val_cells_intro` of the MiniRust value (by
    `gtransit_lift_inv`).

**D3. The spec chunks.**
- `uinit_chunks UL 𝔄l := union_fchunks UL 𝔄l (replicate (union_size UL 𝔄l) (inr Uninit))`
  (typing/bytes_layout.v).
- By `union_merge_at_fchunks` (bytes_layout.v:1412), `union_merge UL 𝔄l (uinit_chunks UL 𝔄l) i
  fb = union_fchunks UL 𝔄l (list_inserts (union_offset UL 𝔄l i) fb (replicate … (inr Uninit)))`.
  That is the fancy chunks of D2 at the syn level.
- New `ucanon_merge`: `syn_val a = Some v → ucanon UL 𝔄l i a = union_merge UL 𝔄l (uinit_chunks
  UL 𝔄l) i (inr <$> encode_value _ v)` (about 15 lines).
- New `syn_fval_union_mk` (prophecy/syn_type.v, about 80 lines, modelled on `union_frepr_ponly`,
  syn_type.v:3196, and `syn_val_ucanon`): if `syn_fval a = Some fv` and `fb` is as in D2, then
  `syn_fval (union_merge … (uinit_chunks …) i fb, ponly i (Some a)) = Some (FVUnion … (ucell_of
  i fv))`. The proof checks each conjunct of `union_fok` (syn_type.v:960):
  - the shape;
  - entry `i`: a cell entry; or cell-free, by `ufield_okb` on the erased chunks with
    `fv_unlift (fv_lift w0) = Some w0`;
  - the labels lie in field `i`, since `lp` has the field's length;
  - the disjointness, trivial for one field.

**D4. The rule** (typing/union_val.v):
```coq
Definition umk_ok {𝔄} (a: ~~𝔄) (fb: list fbyte) : Prop :=
  length fb = syn_bsize 𝔄 ∧ ∀ v, syn_val a = Some v → fb = inr <$> encode_value (syn_mty 𝔄) v.

Lemma type_mk_union_cell_instr {𝔄l} UL (tyl: typel 𝔄l) (i: fin (length 𝔄l)) p E L I :
  typed_instr E L I +[p ◁ᵥ tyl +!! i] (MkUnion (syn_mty (unionₛ UL 𝔄l)) i p)
    (λ v, +[v ◁ᵥ union_ty UL tyl])
    (λ post '-[a], ∀ fb, umk_ok a fb →
       post -[(union_merge UL 𝔄l (uinit_chunks UL 𝔄l) i fb, ponly i (Some a))]).
```
- The proof:
  - `wp_val_cells` (value_ctx.v) for the operand;
  - the pure step, with `val_wf` from `gtransit_wf`;
  - `val_cells_union` at `syn_mty_union`, with coverage from `union_lay_wf`;
  - `syn_fval_union_mk` for `ty_fval`;
  - `union_ty_own_ponly` (union.v:309) for the ghost ownership.
- `umk_ok a fb`: the length holds. If `syn_val a = Some v`, then `fv = fv_lift v`
  (`syn_fval_val`, syn_type.v:2780). So `w = v` and `lp` is plain (D1), and `fb = inr <$>
  encode v`.
- So for a value with a MiniRust value the post is the old one (by `ucanon_merge`). For a value
  with cells, the client only learns the length of the field's bytes. The labels are arbitrary
  local names, as after R3.
- `type_mk_union_instr` stays as it is (decision M-2).

**Examples** (typing/examples/union_cells.v):
1. `mk_cell_union`: `let c = *bx; let u = CU { a: c }; *v = u; *s = v.a` for `CU { a:
   ManuallyDrop<PCell<i32>>, b: u32 }`. The steps are:
   - a typed move of the cell out of a box;
   - `type_mk_union_cell_instr`;
   - a typed store into a box;
   - R2 at `a` (`uothers_nocell_ponly`);
   - a move of the cell out.

   The final `into_inner` gives 17, as in `cell_union_type`.
2. **The existing route keeps working**: build in place by R1, a typed store and R3, then move
   the whole union out (`cell_union_type`, union_cells.v:61). It needs a place, but no new
   rule.

### 1.4 Union subtyping with cells (C-4 (b))

- **Statement.** `union_subtype`/`union_eqtype` lose `NoCellL 𝔄l`, `NoCellL 𝔅l`. The rest is
  unchanged: the same MiniRust field types (`syn_mty <$> 𝔄l = syn_mty <$> 𝔅l`) and `subtypel`.
- **Proof of `syn_bincl (union_mapₛ UL fl)`** (syn_type.v:2683). It needs the following.
  - **`syn_fbytes R x fbs ↔ syn_fbytes R (union_map x) fbs`.**
    - Both sides are a represented union. Its entries are represented at their field slices
      (`union_frepr_field`, syn_type.v:2957).
    - For a cell entry, the field's `syn_bincl` (the `syn_fbytes` iff at the slice) gives the
      image's `frepr`.
    - `syn_cells_pres` of the field (syn_type.v:2672) gives `mcells` equal, so the image is
      again a cell entry, at the same index.
    - Cell-free entries: the `ufield_okb` check on the erased chunks transfers by a
      generalized `syn_bincl_decode`. Its `Key` (union.v:426) holds for a *value* whose fancy
      value is cell-free, through `frepr_lift`, without `NoCell` of the type.
    - `union_fok`'s apartness and label conditions depend only on the entries' indices and
      MiniRust types, which do not change.
  - **`syn_cells_pres`**: `mcells` of `FVUnion _ ces` is the union of the entries' `mcells` at
    their offsets (`mcells_union`). It is equal field by field.
  - **Size, alignment and `pb_read_eq`**: the same `mty` and `PBAny`.
- No ghost-state change: `union_gho_incl` (union.v:509) does not mention cells.
- Cost: about +220/−50 lines in union.v, 0.5–1 day. Use: lifetime variance of the other fields
  of a union with a cell field, for example `union { a: PCell<i32>, b: &'long u8 }` ≤ `union
  { a: PCell<i32>, b: &'short u8 }`.

### 1.5 Decisions for item 1

**M-1. How the rule states the chunks.**
- **(a) (rec)** `∀ fb, umk_ok a fb → post (union_merge … (uinit_chunks …) i fb, …)` (D4). It
  needs D1, the label pattern in `gtransit`. It is exact for values with a MiniRust value.
- (b) Exact chunks through **canonical labels**.
  - `reg_wf R` (fvalue.v:324) would also require `cs = replicate (mty_size m) g`. This holds at
    the only place that creates an entry (`gcont_cell`, gmb_cells.v:739) and in the tests
    (gmb_cells_tests.v:121), and `frepr_merge`/`frepr_restrict` keep it.
  - A fixpoint `fv_fbytes m fv` would give the canonical fancy bytes, and the rule would state
    `ucanon_f a` without a quantifier.
  - It still needs D1, because of the plain bytes. Cost: +1 day, and it changes `reg_wf`, which
    every registry lemma uses.
- (c) `syn_fbytes_ok a fb` as the hypothesis, as in R3. This needs a *pure* representation of
  the label pattern when `MkUnion` runs. For a value in transit built by `val_cells_tuple`, the
  fields' registries can only be merged if their cells are disjoint. That is known only from
  the ownership `gcells` after closing (`gcells_disj`, gcont.v:443). Rejected.

**M-2. The name.**
- **(a) (rec)** A new rule `type_mk_union_cell_instr`, with `type_mk_union_instr` unchanged. The
  example `mk` (typing/examples/union.v:75) and the interface entry stay.
- (b) Replace the old rule, with the old statement as a corollary
  `type_mk_union_nocell_instr`. This changes one example and the interface.

**M-3. Union subtyping with cells.**
- **(a) (rec)** Do it, as its own stage (§1.4).
- (b) Leave it as a gap.

### 1.6 Plan for item 1

| stage | contents | size | days |
|---|---|---|---|
| **M1** | D1: `gtransit` with `lp`; `gcont_open`, `gtransit_lift`, `val_cells_tuple`, `val_cells_enum` (`gcont_c_tuple`, exact `gcont_enum_intro`); `gtransit_close`, `wp_gtransit_store` through `gcont_c_ex` | +130/−30 | 0.5 |
| **M2** | D2, D3, D4: `val_cells_union`, `uinit_chunks`, `ucanon_merge`, `syn_fval_union_mk`, `umk_ok`, `type_mk_union_cell_instr`; example 1; manifest entries; `unions.md` §6 item 11 | +320/−10 | 1 |
| **M3** | §1.4: `syn_bincl_union_map` and `union_subtype`/`union_eqtype` without `NoCellL`; a test in examples/union.v | +220/−50 | 0.5–1 |

M1+M2 form one merge; M3 is a separate merge.


### 1.7 Implementation of M1+M2 (branch `mkunion-cells`)

Implemented with **M-1 (b)** (canonical labels), M-2 (a). Differences from §1.3:
- `reg_wf R` requires `cs = replicate (mty_size m) g` for each entry `g ↦ (m, cs)`
  (lang/fvalue.v); `reg_wf_length` gives the old length conjunct.
- `fv_fbytes m fv` (lang/fvalue.v) are the canonical fancy bytes: labels `inl g` for a cell,
  the encoding elsewhere, a union's fancy chunks over its entries' labels. Two laws:
  `frepr_canon` (represented bytes are `fb_mix (fv_fbytes m fv) bs` for any plain bytes `bs`
  that agree with them) and `frepr_encode` (the plain bytes of `fv_fbytes m fv` are those of the
  encoding of the value that bytes of `fv` decode to).
- D1 needs no existential label pattern: the closer of `gtransit m fv v` returns
  `gcont_c m l' fv (fb_mix (fv_fbytes m fv) bs')`. Producers convert with `gcont_c_canon`;
  `gconts_c_union`/`gcont_c_tuple` moved from typing/bytes_exact.v to typing/own.v, where
  `gcont_tuple` is now derived from `gcont_c_tuple` (`gconts_union` deleted);
  `gcont_enum_intro` became `gcont_c_enum_intro`.
- D2: `val_cells_union` (typing/value_ctx.v) with `ucell_of i fv` (lang/fvalue.v), via
  `gcont_c_union_one`, `union_field_decode`, `fchunks_mk_union`.
- D3/D4: `syn_cfbytes a` (the canonical fancy bytes of a value), `ucanon_f UL 𝔄l i a :=
  union_fchunks (list_inserts offset (syn_cfbytes a) (replicate size (inr Uninit)))`, with
  `ucanon_f_val` (= `ucanon` for a value with a MiniRust value) and `syn_fval_union_mk`; the
  pure part of `union_frepr_ponly` became `union_fval_ponly`. `syn_fval_nocells_lift` gives
  the lift of a cell-free fancy value. The rule:
  `type_mk_union_cell_instr : … (λ post '-[a], post -[(ucanon_f UL 𝔄l i a, ponly i (Some a))])`.
- Example `mk_cell_union_type` (typing/examples/union_cells.v).
- The `∀ fb, syn_fbytes_ok … fb` of R3 and the other union rules stay: canonical labels fix the
  labels of `fb`, but its plain bytes are the bytes in memory (e.g. any bytes that decode to the
  field's value), which no fixpoint of the value determines.

### 1.8 Implementation of M3 (branch `union-subtype-cells`)

Implemented as in §1.4, with M-3 (a). `union_subtype`/`union_eqtype` (typing/union.v) lose
`NoCellL 𝔄l`, `NoCellL 𝔅l`; the rest of their statements is unchanged. In typing/union.v:
- `syn_bincl_union_map` no longer needs `NoCellL`. It is not proved by `syn_bincl_same` (the
  fancy value changes: the cell entries are mapped); size, alignment and `pb_read_eq` follow from
  `syn_mty (unionₛ UL 𝔄l) = syn_mty (unionₛ UL 𝔅l)` (`PBAny` of the size). The cell regions of
  the two unions (`syn_cells`) may differ, but `syn_bincl` does not mention them.
- The core is `union_fval_frepr_map`: if the entries `ovs'` are related to the entries
  (`uentries x`) of a represented union value `x` field by field (`uent_rel m oa ob`: `Some` iff
  `Some`, and any bytes of the field's size that represent `oa` represent `ob`, with the same
  `mcells`), then `union_fval UL ms x.1 ovs'` is represented by the same bytes, with the same
  `mcells`. Proof:
  - every `Some` entry of `x` is represented at its field (`union_frepr_field`), so its image is
    too;
  - `frepr_mcells_ids` (the ids of `mcells m fv` are `fv_cells fv` for a represented `fv`) gives
    the same cell-freeness, so `ucell_go_shape` gives cell entries `ces'` at the same indices
    (`ces'.*1 = ces.*1`) and the same fields `ufs`;
  - `union_fok`: only the `uentry_okb` conjunct changes; a cell-free image entry is a lift
    (`fv_nocells_lift`) of plain bytes (`frepr_lift`), which decode as the erased chunks do
    (`union_fchunks_decode`, via `ul_covered_decode`); `fields_apart` is that of `x`'s entry;
  - `frepr_union` with the same chunks and `ufs`; `mcells_union` entry by entry.
- `uentries_map_rel`: the entries of `x` and of `union_mapₛ UL fl x` are related both ways, from
  each field's `syn_bincl` (fancy-bytes iff and `syn_cells_pres`). Both directions of the
  fancy-bytes iff of the union use `union_fval_frepr_map` (the converse with `𝔅l` and the
  image as `x`).
- Deleted: `syn_bincl_decode`, `ufield_okb_map`, `union_okb_popt_map`, `syn_val_union_map`.
- Example `union_cell_shr_subtype` (typing/examples/union.v):
  `union CR<'a> { c: PCell<i32>, r: &'a u8 }`, `CR<'α> <: CR<'β>` when `α` outlives `β`.

No design decision was needed.

## 2. Item 2: unfolded unions below pointer nodes in a region

### 2.1 Current state

- **The denotation at a byte state** (`prfn_den_bs`, typing/bytes_layout.v:1491–1515).
  - It is a fixpoint over the syntactic type that slices the region's bytes at the children's
    offsets (`fslice`, 1293).
  - An unfolded union is `union_merge_at … s.1 os.1 (field slice)` (1501–1504).
  - Every other type, including `uniq_borₛ` and `at_thin_ptrₛ`, is `prfn_den r` (1514).
  - `prfn_den` of a pointer node is `(prfn_den r' π, final)` or `(l', prfn_den r' π)`
    (typing/lstate.v:273–282). Its union case is `(s.1, …)`, the chunks at unfold time (292).
- **The pins** (`prfn_bpins`, bytes_layout.v:1531): pointer nodes have none (`inr _ => True`,
  1556). `prfn_bok r bπ := prfn_bdep r bπ ∧ ∀ π, prfn_bpins r (bπ π) π` (1562).
- **The bodies.** `uniq_gbody` (uniq_util.v:1129) and `cpd_body` (1156) have
  `⌜∀ π, (wπ π).1 = prfn_den_b r (λ π, (wπ π).2.1) π⌝` and `ghost_var (cell_γ c) (1/2) (lstate
  p r)`. The owner half is in `cpd_own` (ltype.v:1307) or in `uniq_tokγ` (uniq_util.v:194–196,
  with `lstate_triv x`). `lstate p r := (p, existT 𝔄 r)` (lstate.v:644).
- **The byte nodes** (ltype.v:1117–1146).
  - `ptr_bcell` (the canonical pointer bytes).
  - `uniq_bnode`: its child is the *Uniq-mode* interpretation of the referent (ltype.v:1840–1842),
    which for a compound referent is `cpd_own` with its own body.
  - `own_bnode`: its child is `ltype_own_gcp c true lt' (Owned (m + 1))`, with existential bytes
    (1843).
  - `ltype_own_gcp (Owned m) ⊣⊢ ∃ bπ, ltype_bown … bπ` (`ltype_own_bown`, ltype.v:2240).
- **The restriction (P3-2 (a)), in four places:**
  - the position flag `wp_nu` (typing/lty_wf.v:34–40). It is set by `wpos_uniq`, `wpos_res`,
    `wpos_own` and by `wpos_field` with an unsized tail, inside a region (lty_wf.v:57–66).
    `UnionFieldLty` is well formed only at `wp_nu s = false` (108). Related: `lty_wfg_nu` (251)
    and `lty_wfg_setnu` (278);
  - its context form `pctx_gnu`/`pctx_nu` (typing/lpath.v:784–795) and the second conjunct of
    `lty_hok` (lpath.v:3365–3366);
  - `uk_nounion` at the `UniqLty`/`OwnPtrLty` children and `uk_tnounion` at the fields of a tail
    struct, in `lty_uok`/`lty_bok` (ltype.v:4483–4490, 4593–4600, 4616–4623);
  - the class `PctxUnionOk K := pctx_nu K = false` (lty_wf.v:1022), a premise of R2
    (`type_unfold_vplace_union_instr`, `type_unfold_oplace_union_instr`, typing/place_union.v:257,
    282).
- **The folds of a pointee** (`fat_bytes_unblock_fold_m`, `fat_bytes_unblock_fold`,
  ltype.v:5641, 5666) take `lty_nounion lt` and convert by `ltype_bown_nounion`
  (`prfn_den_b_nounion`).
- **Writes are not restricted.** U-6 (`type_write_union_field_instr`, place_union.v:479) works on
  an `OfTy` union leaf at any `K`. What is missing below a pointer node in a region is R2: a
  field read, `&mut u.a`, a move of a field, and a write that goes through the unfolded field.

### 2.2 The core problem

The body of a unique borrow states its controller as the denotation of its pinned refinement at
its byte state. That equation must hold at *every* close, because the borrow may end at any
time. The lender then folds what it gets back (`lty_uok`).
- **A box pointee** with an unfolded union. Its current chunks are `union_merge rc i (field
  bytes)` (P4). The field bytes are in the pointee's region, whose byte state is existential in
  `own_bnode`. `prfn_den` at the box node only has `rc`, which is stale.
- **A nested `&uniq` referent** with an unfolded union. The outer controller holds the inner
  borrow's value `(current, final)`. Its `current` must be the inner controller's value
  `prfn_den_b r' bπ_inner`, since the outer lender gets the inner borrow back as a typed
  `&uniq` at that value. `bπ_inner` is existential in the inner body, so the outer body cannot
  state it.
- **A struct with an unsized tail** (§12.4 of the background doc): `prfn_den_bs` reads every
  field at its static size, which is wrong for the tail.

So the outer equation needs the pointees' bytes, and for a nested borrow those bytes belong to
another body.

### 2.3 Design: the region tree (B5 (b))

**T-1. The tree** (typing/bytes_layout.v):
```coq
Inductive btree := BT { bt_bytes : list fbyte; bt_kids : list (nat * btree) }.
Definition bt_leaf (bs: list fbyte) : btree := BT bs [].
(* the slice of a tree: its bytes at [o, o+n), and the kids in that range, re-based *)
Definition bt_slice (o n: nat) (t: btree) : btree :=
  BT (list_slice o n (bt_bytes t))
     (omap (λ e, if decide (o ≤ e.1 < o + n) then Some (e.1 - o, e.2) else None) (bt_kids t)).
Definition bt_kid (t: btree) : btree := default (bt_leaf []) (snd <$> head (filter (λ e, e.1 = 0) (bt_kids t))).
```
- A kid is the region of a pointee: a box pointee, or a nested borrow's referent. It sits at
  the offset of its pointer in its parent. Pointers have a non-zero size, so offsets identify
  kids.
- The tree is a nested inductive. Its induction principle is written by hand, like
  `FValue_ind'` (fvalue.v:36). The fixpoints below recurse on the syntactic type, not on the
  tree, so they do not need it.

**T-2. The denotation and the pins** (bytes_layout.v). `prfn_den_bs` becomes `prfn_den_bt : prfn
𝔄 → btree → proph 𝔄`. It is the same fixpoint, with these changes:
- Children are read at `bt_slice o (syn_bsize X) t` instead of `fslice o X bs`. An unfolded
  union reads `bt_bytes` of its slice.
- **New pointer cases**:
  ```coq
  | at_thin_ptrₛ 𝔅 => λ r t, match r with inl lr => place_rfn_den lr
      | inr (l', r') => λ π, (l', prfn_den_bt r' (bt_kid t) π) end
  | uniq_borₛ 𝔅 => λ r t, match r with inl lr => place_rfn_den lr
      | inr (l', r', ξi) => λ π, (prfn_den_bt r' (bt_kid t) π, (π (uniq_prvar (prfn_wit r') ξi)).1) end
  ```
- **The tail of a struct with an unsized tail** is read at `bt_slice o (length bytes - o)` (the
  rest), in both `prfn_den_bt` and `prfn_bpins_t`. This lifts §12.4.
- `prfn_den_b r tπ := λ π, prfn_den_bt r (tπ π) π`.
- `prfn_bpins_t` is the same as `prfn_bpins`, plus the box pointee: `at_thin_ptrₛ inr (l', r') =>
  prfn_bpins_t r' (bt_kid t) π`. Nested borrows have no pins (`True`). Their kid is pinned by
  the inner body, not by the outer owner.
- `prfn_bok_t r tπ := prfn_bdep_t r tπ ∧ ∀ π, prfn_bpins_t r (tπ π) π`. `prfn_bdep_t` is the
  dependency of the whole tree: every kid's bytes depend only on the variables of
  `prfn_rsv r`. For a nested borrow, `prfn_rsv (inr (l', r', ξi))` covers `prfn_rsv r'`
  *(expected)*.
- The laws of `prfn_den_bs`/`prfn_bpins` carry over (`_inl`, `_ext`, `_nounion`,
  `sem_pmeta_…`, the node laws of typing/pbrel_nodes.v), with `bt_slice` laws instead of
  `fslice` laws:
  - `bt_slice_struct_fill`, `bt_slice_app`, `bt_slice_concat`;
  - one new pointer law: `bt_kid (ptr_tree bs t') = t'`.
- `prfn_den_bt_nounion` now needs the *deep* `prfn_nounion`, which descends into the pointees.
  It is the form `ltype_bown_nounion` already gives.

**T-3. The byte-indexed interpretation** (typing/ltype.v). The byte state of `ltype_bown` and
of every `*_bnode` becomes `tπ : proph btree`. Each node equation is the old one on `bt_bytes`,
plus its kids:
- leaves, `ptr_bcell` without a pointee, moved leaves, shared-blocked leaves: `kids = []`;
- `struct_bnode`: the kids of the fields, shifted by `struct_goffsets` (`struct_tree`, which
  extends `struct_bytes`, ltype.v:1151);
- `sum_bnode`, `union_bnode`: the payload's kids shifted by `length b1`;
- slices and arrays: the elements' kids shifted by `j * size`; `ConcatLty`: by `px_len px * size`;
- **`own_bnode`**: `tπ π = BT (inr <$> ptr bytes) [(0, tπ' π)]`, and the child at the byte
  state `tπ'`, i.e. `ltype_bown c true lt' (m + 1) (pat_own p) r' tπ'` instead of
  `ltype_own_gcp … (Owned (m + 1))`;
- **`uniq_bnode`**: `tπ π = BT (inr <$> ptr bytes) [(0, tπ' π)]`, with the child given its
  pinned tree `tπ'` (T-4).

`ltype_own_bown` becomes `ltype_own_gcp (Owned m) ⊣⊢ ∃ tπ, ltype_bown … tπ`, so the 272 uses
of `ltype_own_gcp` stay. `ltype_bown_obs` (bown_obs.v:749) observes `pbrel (prfn_den_b r tπ π)
(bt_bytes (tπ π))`. That is unchanged in meaning: `pbrel` at a pointer depends only on its
address and metadata, which do not depend on the kid (a `sem_pmeta_prfn_den_bt` law).
`ltype_bown_pin_gen` (bown_obs.v:1075) gets the box case.

**T-4. Nested borrows: the tree is pinned in the ghost state** (typing/lstate.v,
typing/uniq_util.v, typing/ltype.v).
- `ltype_state` gets a tree component: `lstate_t p r t := (p, existT 𝔄 r, t)` with `t : proph
  btree`, and `lstate p r := lstate_t p r (λ _, bt_leaf [])`. The uses that only compare states
  (`lstate_inj`, `lstate_triv`) are unchanged.
- **The bodies.** `uniq_gbody` and `cpd_body`:
  ```coq
  ∃ p r tπ, … ⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1 ∧ (wπ π).1 = prfn_den_b r tπ π⌝ ∗
    ⌜prfn_bok_t r tπ⌝ ∗ ghost_var (cell_γ c) (1/2) (lstate_t p r tπ) ∗ contents … tπ …
  ```
  The root bytes are still the controller's bytes (`(wπ π).2.1`), so `uniq_bor_fbytes`,
  `PlaceGhostB` and every byte-prophecy statement are unchanged. The kids are the new part.
- **The owner.** `cpd_own` (ltype.v:1307) gets `∃ tπ, ghost_var γ (1/2) (lstate_t p r tπ) ∗
  ⌜prfn_bok_t r tπ⌝`. A tree-indexed form `cpd_own_t … tπ` exposes it, with `cpd_own ⊣⊢ ∃ tπ,
  cpd_own_t … tπ`. `ltype_uown_t lt κ ξi p r tπ` is `cpd_own_t` for a compound `lt`. For a leaf
  `lt` (`leaf_own` in `Uniq` mode, `uniq_tokγ`) it is `ltype_own_gcp … ∗ ⌜∀ π, tπ π =
  bt_leaf (…)⌝`: the denotation of a leaf ignores the kids. The equivalence `ltype_own_gcp
  (Uniq κ ξi) ⊣⊢ ∃ tπ, ltype_uown_t … tπ` is a case split, not an induction, because in `Uniq`
  mode only the root is a `cpd_own`.
- **`uniq_bnode`'s child** is `ltype_uown_t lt' κ' ξi p' r' tπ'` (T-3).
- **The closers update the pinned tree after choosing it.** In `cpd_rebody_gen`
  (typing/pctx_acc.v:740) the ghost update `ghost_var_update_halves (lstate p' r')` now runs
  *before* the view shift `VS` that chooses the new byte state (pctx_acc.v:771 against 777).
  Both halves move into the `Close` callback. The update to `lstate_t p' r' tπ'` happens after
  `VS` returns `tπ'`, and the owner half comes back through `R`, which `Close` passes through.
  `cpd_rebody` (ltype.v) and the uniq_util.v re-body lemmas get the same reordering.
  - This is why the design does not repeat option (d)'s ordering failure: the tree is never in
    `pctx_rfn K x ζm q r'`. It is in ghost state that only the closer writes.
- **Who else writes the pinned state.** Only holders of both halves: the closers, the reborrow
  and settle lemmas, the lender fold (`uniq_lender_unblock`, uniq_util.v:1914), and the
  `cpd_gbody` fold disjunct. Each passes the tree it already has. The tree is leaf-only
  whenever the refinement is a leaf.

**T-5. The folds.**
- The fold of a box pointee (`fat_bytes_unblock_fold_m`) uses the pointee's own byte equalizer
  at its kid. Its `lty_nounion` premise and the `ltype_bown_nounion` step go away, and the box
  case of the lender fold (`ltype_owned_bytes_unblock_gen`) reads the kid.
- The lender fold of a nested compound referent (`lty_uknode` `UniqLty`) needs the folded
  `&uniq` at the current value `prfn_den_b r' tπ'`. That value is the inner controller's, by
  the agreement of the pinned trees. *(expected; this is the main risk, §2.6.)*

**T-6. Deleting the restriction.** After T-2 to T-5:
- `wp_nu` is set only at `PResUniq`/`ResUniqLty` inside a region, and there `lty_wfg` already
  fails, because `lty_uknode` at `UIn`/`URoot`/`UTail` is `False` for `ResUniqLty`
  (ltype.v:4407–4437).
- Delete:
  - the field `wp_nu`, `wpos_nu`, `wpos_setnu`, `lty_wfg_nu`, `lty_wfg_setnu`, `nu_or_le`,
    `uk_nounion_of_wfg`, `pctx_gpos_nu`, `pctx_gpos_owned_nu`, `pctx_gpos_view_nu`,
    `pctx_pos_shr_nu` (lty_wf.v);
  - the conjunct `wp_nu s = false` of `UnionFieldLty` (lty_wf.v:108);
  - `pctx_gnu`, `pctx_nu`, `pctx_gnu_le`, `pctx_gnu_mono`, and the second conjunct of `lty_hok`
    with the lemmas threading it (lpath.v:778–806, 3365–3460, e.g. `lty_uok_plug_change`);
  - `uk_nounion`/`uk_tnounion` in `lty_uok`/`lty_bok` and `ltys_uok_tnounion` (ltype.v);
  - `PctxUnionOk` and its instance (lty_wf.v:1022–1025).
- `lty_nounion` itself stays. It is the premise of the `prfn_den` corollaries of resolution
  (place_resolve.v:241; place_res_rslv.v:580, 682, 863; place_puniq.v:1909) and of
  `lty_rslv_uniq_blk`.

### 2.4 Rule statements

| rule | change |
|---|---|
| `type_unfold_vplace_union_instr`, `type_unfold_oplace_union_instr` (place_union.v:257, 282) | lose `` `{!PctxUnionOk K} `` |
| `tctx_drop_vplace_uniq_b` (place_resolve.v:164), `type_giveup_vplace_uniq_b_instr`, `lty_res_uniq_cpd_b`, `vroot_res_uniq_cpd_b` (place_res_rslv.v) | `∀ bs, prfn_bpins r bs π → … = prfn_den_bs r bs π` becomes `∀ t, prfn_bpins_t r t π → … = prfn_den_bt r t π` |
| `cpd_unfold_uniq(_gen)` | premise `∀ t π, prfn_bpins_t r t π` |
| the `lty_nounion` corollaries | unchanged |
| closers, `pctx_gcloser`, `pctx_vcloser`, `cpd_rebody_gen` | unchanged *(expected)*: the tree is existential, chosen by the closer |
| `uniq_gbody`, `cpd_body`, `cpd_own`, `uniq_bnode`, `own_bnode`, `ltype_bown`, `prfn_bok` | internal: the tree |

The examples that use the `_b` resolution forms (`get_a_mut_type` in typing/examples/union.v)
read `bt_bytes t` where they read `bs`. The examples that discharge `PctxUnionOk` by `apply _`
lose the goal.

### 2.5 Examples

For `U { a: u32, b: [u8; 4] }`:
1. **A box pointee in the referent** (T1): `fn f(s: &mut Box<U>) { let r = &mut (**s).a; *r = 5 }`.
   - R2 at `PUniq α (POwn n PHole)`, which is refused today by `PctxUnionOk`.
   - A reborrow of the field, a write, the end of the reborrow, R3.
   - While the field is borrowed, the outer body's value of the box is `(l, (union_merge cs₀ 0
     (field bytes of the kid), ponly 0 (Some _)))`.
2. **A box inside a borrowed struct** (T1): `fn g(s: &mut S) { s.bx.a = 5; let x = s.bx.b; }`
   for `S { n: u32, bx: Box<U> }`. It uses R2 below the box: the write needs the unfolded field
   before the read of `b` (a transmute, still a gap).
3. **A nested borrow** (T2): `fn h(s: &mut &mut U) -> &mut u32 { &mut (**s).a }`.
   - R2 at `PUniq α (PUniq β PHole)`, then a reborrow at `α`.
   - The spec: `future(s) = (cur, future(*s))`, with `cur = (union_merge cs₀ 0 (fbytes r),
     ponly 0 (Some (future r)))`.
   - That is `get_a_mut` through two borrows, without the intermediate reborrow `&mut **s` that
     is required today.
4. **A borrow field** (T2): `fn k(t: &mut T) { t.r.a = 5 }` for `T { r: &mut U }`.
5. **A tail struct** (T3): `fn m(w: &mut W) { w.u.a = 5 }` for `W { u: U, tail: [u8] }`.

### 2.6 Risks

- **The re-ordered ghost update in the closers** (T-4). Every lemma that updates the pinned
  state of a compound body must first get the new tree. The `Close` callback of
  `proph_idx_bor_gen_rsv_acc_rebody_ext` passes `R` through, so the owner half can come back
  *(expected)*. The uniq_util.v re-body lemmas (27 uses of `uniq_gbody_triv_close` and similar,
  byte-prophecies.md §5.3) take the tree as a parameter instead.
- **The lender fold of a nested compound referent with an unfolded union** (T-5). The folded
  `&uniq` must be pinned at the triv state of the current value, with the merged chunks. The
  root-region version of this fold exists (`prfn_beqz_union`, the union fold-back at the
  chunks). Whether it applies inside the inner body at the time of the outer lender's fold has
  not been checked.
- **Churn.** The byte state's type changes in ltype.v (18 constructors), bown_obs.v (40 uses of
  `prfn_den_b(s)`/`prfn_bpins`), pbrel_nodes.v (39), bytes_layout.v (49), place_res_rslv.v (20)
  and place_resolve.v (10).
  - Mitigation: keep `bπ := λ π, bt_bytes (tπ π)` as a notation-level projection, so that the
    byte equations of the nodes keep their form.
  - T1 goes first and checks the shape on boxes, which need no ghost-state change.

### 2.7 Alternatives and decisions for item 2

**N-1. How to lift the restriction.**
- **(a) (rec)** The region tree of §2.3, in stages T1 (boxes), T2 (nested borrows) and T3
  (tails, deletion). No premise is left.
- (b) Boxes only (T1, and T3 for tails), with nested borrows still restricted. `PctxUnionOk`
  stays, reduced to "no `PUniq`/`PResUniq` strictly below the first `PUniq`". The user
  reborrows `&mut **s` first.
- (c) No core change: derived rules that reborrow the pointee first (a nested `&uniq`, or
  `&mut *s.bx`), apply R2 at the root of the new borrow, and keep the outer view at the
  blocked leaf.
  - About 150 lines, but every use introduces a new borrow variable and a local lifetime into
    the spec.
  - Add a leaf rule for reading a `Copy` field of an `OfTy` union leaf (+150), so that a read
    needs no unfold.
- (d) A flat map from locations to bytes (`thin_ptr → list fbyte`) instead of a tree. There is no
  nesting, but two pointees at the same address must be shown to agree. Zero-sized pointees
  may share an address with a real region, so every node combination needs a disjointness
  argument drawn from the points-to facts. Rejected.

**N-2. The shape of the tree.**
- **(a) (rec)** Kids keyed by the offset of their pointer (`list (nat * btree)`, T-1). Slicing
  re-bases the offsets, and the pointer reads the kid at offset 0.
- (b) The kid stored in the first byte of the pointer (`list tbyte`, `tbyte := TB fbyte
  (option btree)`). Slicing is free, but every byte state changes its element type, and so does
  every `pbrel` use (`tb_erase`). More churn.
- (c) Kids as a function `nat → btree` (strictly positive). It needs no nested induction, but
  the equalities between trees need functional extensionality, and the struct law must find
  the field that contains an offset.

**N-3. What is pinned for a nested borrow.**
- **(a) (rec)** The inner tree, in the inner pinned state (`lstate_t`). This is uniform with
  boxes.
- (b) The inner *current value* `proph 𝔅` instead. Kids would then be heterogeneous
  (`sigT (λ 𝔅, proph 𝔅)`, with a type test at the pointer node). Box pointees need trees
  anyway.

**N-4. Pins at a nested borrow.**
- **(a) (rec)** None (`True`). The outer resolution form then gives the inner current value at
  some tree, which is sound but weaker.
- (b) Also pin the inner kid's blocked leaves. This needs `prfn_bpins_t` in the pinned state,
  which `prfn_bok_t` already has, so it is +50 lines later if a spec needs it.

## 3. Staged plan

Each stage ends with a clean full build, a commit, a push to `share`, a merge into
`memory-model`, and a regenerated interface report.

| stage | contents | size | days | risk |
|---|---|---|---|---|
| **M1+M2** | item 1: `gtransit` with the label pattern; `val_cells_union`; `syn_fval_union_mk`; `type_mk_union_cell_instr`; example | +450/−40 | 1.5 | low |
| **M3** | union subtyping with cells | +220/−50 | 0.5–1 | low |
| **T1** | `btree`, `bt_slice` laws; `prfn_den_bt`, `prfn_bpins_t`, `prfn_bok_t` and the node laws (pbrel_nodes.v); `ltype_bown`/nodes at trees; `own_bnode` with the pointee at its tree; the bodies at trees with leaf-only kids for nested borrows; the box pointee fold without `lty_nounion`; `uk_nounion` dropped at `OwnPtrLty` and `wp_nu` not set by `wpos_own`; `_b` resolution forms at trees; examples 1–2 | +900/−300 | 3–3.5 | high: the churn of the byte state's type |
| **T2** | `lstate_t`; `cpd_own_t`, `ltype_uown_t`; the pinned tree in `uniq_gbody`/`cpd_body`; the re-ordered ghost updates in `cpd_rebody(_gen)` and the uniq_util.v re-body lemmas; `uniq_bnode` with the pinned kid; the lender fold of nested referents; `uk_nounion` dropped at `UniqLty`; examples 3–4 | +450/−150 | 1.5–2.5 | high: the closers' ghost ordering and the nested lender fold (§2.6) |
| **T3** | tail structs read their tail from the offset (`prfn_den_bt`, `prfn_bpins_t`); delete `wp_nu`, `pctx_gnu`/`pctx_nu`, `lty_hok`'s second conjunct, `uk_nounion`/`uk_tnounion`, `PctxUnionOk`; R2 without the premise; example 5; interface manifest | +150/−300 | 0.5–1 | low |

Totals:
- Item 1: about +670/−90 lines, 2–2.5 days.
- Item 2: about +1,500/−750 lines, 5–7 days.
- T1, T2 and T3 can each be merged on their own. T1 alone already gives example 1. With N-1 (b),
  stop after T1 and the tail part of T3.

## 4. Gaps that remain

- **Item 1.**
  - `MkUnion` gives the chunks of a value with cells only up to their labels (`umk_ok`). An
    exact form needs canonical labels (M-1 (b)).
  - Several valid entries are still never created (`unions.md` §6 item 1).
- **Item 2.**
  - There are no pins at nested borrows (N-4 (a)).
  - `lty_rslv_uniq_blk`, the resolution of a nested borrow in an owned place, keeps
    `lty_nounion`.
  - Resolved unique borrows (`ResUniqLty`) stay outside regions, as today.
- **Unchanged:** transmute reads and byte-level access (`unions.md` §6 items 2, 3).
