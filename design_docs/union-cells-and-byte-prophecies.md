# Cells in unions, and byte prophecies for unions (P3, P4)

Status: **implemented** (S0–S4, 2026-11-16; §12–§16). The design sections (§0–§11) were written
against
`memory-model` at `531e41c`; file:line citations are for that commit unless they name the branch
`byteproph-p3` (`3d3de5d`). Claims marked *(expected)* were not checked in Coq. Paths are
relative to `src/lambda_verus/`.

User requests:
1. Cells in unions: `union { a: ManuallyDrop<UnsafeCell<T>>, … }`, i.e. union fields whose
   types contain `pcellₛ`.
2. Byte prophecies for unions: P3, which is U-1 (b) (the chunks of a borrowed union in its
   prophecy), and P4, which is rest preservation (B6) and partial resolution with an unfolded
   union (B9) (`byte-prophecies.md` §7, §8, §9).

Background documents: `unions.md` (U-1 … U-12, §6 gaps, §9 outcome), `byte-prophecies.md` (§7,
§10, and §10.8–§10.9 on the branch `byteproph-p3`), `guarded-mutable-borrows-plan.md` (the GMB
cells), and `opened-lty-nested-plan.md` N15 (a) (`moved_wit`).

## 0. Summary

- **Cells in unions are a fancy-value problem first.** A cell is a GMB instance placed at a
  location. Its *move right* `gmb_a γ l` belongs to the bytes of the parent (`gcells`,
  typing/gcont.v:132), and its contents bytes belong to the instance. Today `FVUnion` holds
  plain chunks (lang/fvalue.v:33), `frepr` has no union case (fvalue.v:125), and `gcells`/`mcells`
  ignore unions. So no fancy union value can carry a cell, and `syn_nocell (unionₛ _ _) = true`
  (syn_type.v:955, the default case).
  - **Design (C1).** `FVUnion fcs ces`: the *fancy* chunks, and the fancy values of the valid
    entries whose values embed cells, by field index. These are the *cell entries*.
  - A new `frepr` constructor treats a union as a tuple of its cell entries (their fields must be
    pairwise disjoint), with the chunks pinned to the fancy bytes and plain bytes outside the cell
    entries.
  - `gcells`, `mcells` and the deep opening `gopen_rec` (typed moves) get the same case. The
    closer of a typed move uses the coverage of the layout.
  - `syn_nocell (unionₛ _ 𝔄l) := forallb syn_nocell 𝔄l`.
- **Place rules with cells (C2).**
  - R2, R3, U-9 and the lender fold-back lose their `NoCell (𝔄l !!ₗ i)` premise. The bytes are
    split and joined at a union field through `frepr` rather than through plain bytes.
  - R1, R2 and U-6 drop or overwrite the other valid entries. They get a spec precondition:
    every other valid entry has a cell-free field type. Every reachable state satisfies it, since
    every rule creates at most one valid entry.
  - `MkUnion` and union subtyping keep `NoCell`/`NoCellL`.
- **P3: what failed.**
  - **Option (a) was implemented first.** It allows an unfolded union below `&uniq` only at the
    whole referent of the innermost borrow.
  - **The user then chose option (d)** (2026-11-14): the union node's refinement carries its
    bytes. It was *analysed* against the code and **ruled out without a design change**. No code
    was written for (d). Two reasons:
    - refinements are computed by `lty_rfn` from the place type, the spec value and `ζm`, and
      none of them contains the current bytes of a field;
    - the closers fix the refinement before the new bytes exist.
  - **The branch is on hold on (a).** According to its doc it builds up to `typing/ltype.v`.
    Some later files are written but not compiled.
- **P3: a new option (e), recommended.** What really blocks unions inside a region is that
  the byte state of a blocked leaf has its length only as a prophecy observation. Two changes
  fix this:
  - make that length pure: normalize `PlaceGhostB` to the size of its type, and add a pure
    length conjunct to the blocked leaves;
  - make `prfn_den_b` a structural fixpoint that slices the region's byte state at the
    offsets.

  This removes the restriction of (a) *inside* a region and changes no rule statement. The
  restriction remains only below pointer nodes inside a region (nested referents and box
  pointees), as `byte-prophecies.md` §7.2 already planned.
- **P4 needs the chunks in the union node's refinement.** `union_node` sees only the
  refinement `r` (ltype.v:1048), and `prfn_struct (unionₛ _ _)` has no chunks (lstate.v:144). So
  B6 ("tie the rest bytes to `x.1`") can only be stated if the refinement carries `x.1`.
  - Unlike option (d), this is computable: the spec chunks are in `x`, and they do not change
    while the union is unfolded.
  - R3, R4 and U-6 then state rest preservation. U-6's statement is exact, because the written
    bytes are canonical.
  - B9 (`tctx_drop_vplace_uniq_b` with `lty_bok`) gives `get_a_mut`.
- **Order (rec).** P3 (rebased, with (e)), then P4, then C1, then C2. C1 can run in parallel with
  P3/P4 on its own branch: it overlaps them only in `pbrel`'s union case. About **+3,400/−590
  lines, 11–14 working days** in total (§10).
- **Rebase or restart (rec).** Start a new branch from `memory-model` and cherry-pick the
  syn-layer commit `3d71287`, which merges textually clean. Then port the useful hunks of
  `d5bdd6b`/`0e9b0c0`/`d58e956` by hand, and drop most of the `lty_nounion` threading. Merging
  or rebasing the whole branch gives 14 conflict hunks and stale design (§8).

## 1. Current state

### 1.1 Unions (merged: U1–U4, union subtyping)

- **Values.**
  - `MUnion`/`VUnion`; `FVUnion (cs : list (list AbstractByte))` (lang/fvalue.v:33). These are
    plain chunks: U1 deviated from unions.md §2.1 because fancy chunks contradict
    `fv_nocells_lift` (fvalue.v:697; unions.md §9 U1).
  - `fv_lift (VUnion cs) = FVUnion cs` (fvalue.v:62); `fv_cells (FVUnion _) = []` (fvalue.v:66).
  - `frepr` has no union constructor. A union is represented only by `frepr_plain`
    (fvalue.v:125–145).
- **Syn type.**
  - `~~(unionₛ UL 𝔄l) = list (list fbyte) * plist option` (syn_type.v:122);
    `proph_interp = plist option`, with no chunks (U-1 (a), syn_type.v:158).
  - `syn_val` (syn_type.v:891, union case 907) requires plain chunks (`mapM (mapM fb_plain)`).
    Each `Some` entry must decode from the chunk bytes, with `Uninit` outside the chunks
    (`union_val`/`ufield_okb`, syn_type.v:877, 883).
  - `syn_fval` has no union case; it is `fv_lift <$> syn_val` (syn_type.v:921).
  - `syn_nocell (unionₛ _ _) = true` (syn_type.v:955, default), so `union_nocell` is
    unconditional (typing/union.v:558).
  - `union_meta` has the cell region `[]` and `PBAny` (syn_type.v:838).
- **Semantic type.** `union_ty` (union.v:147) owns the ghost ownership of the `Some` entries
  (`oprop`). Its bytes belong to the parent.
- **Byte lemmas of the place layer** (ltype.v:3566–3655):
  - `union_bytes_split`/`_join`;
  - `cbytes_union_unfold`, `cbytes_union_fold` (`NoCell` of the field, ltype.v:3616),
    `cbytes_union_moved_unfold`, `cbytes_union_moved_fold`.

  All of them go through `bytes_own_nocell_bytes` (own.v:359) at the *union* type, through the
  instance `union_nocell`.
- **The node.** `union_rest_at` (typing/bytes_exact.v:113) is any plain bytes `b1`, `b2` around
  the field, not tied to the chunks. `union_node` (ltype.v:1048) and `union_bnode`
  (ltype.v:1198, `bπ π = inr b1 ++ bπ' π ++ inr b2`) take only the refinement.
- **The rules** (typing/place_union.v):

  | rule | statement | `NoCell` of the field |
  |---|---|---|
  | R2 | 194, 243 | yes |
  | R3 | 278, 316 | yes |
  | R1 | 352, 368 | — (`PctxOwnedPath`, `Sized`, junk `w` with a byte witness, N15 (a)) |
  | R4 | 398, 414 | — |
  | U-6 `type_write_union_field_instr` | 454 | yes |
  | U-9 `tctx_unfold_vplace_shr_union` | 541, 561 | yes |
  | `type_mk_union_instr` | typing/union_val.v:19 | yes |
  | `bytes_frz_union_fold_exact` | bytes_exact.v:607 | yes |
  | `lty_wfg_unfold_union` | lty_wf.v:610 | yes |

  `lty_uknode` at `UIn`/`URoot` requires `syn_nocell` of the unfolded field (ltype.v:4424, 4436).
- **Subtyping.** `union_subtype`/`union_eqtype` (union.v:803, 819) take `NoCellL 𝔄l`,
  `NoCellL 𝔅l`. They go through `syn_bincl_decode` (union.v:681), which needs plain bytes. The
  proph map of `union_mapₛ` is `popt_map_proph fl` (syn_type.v:1862): it has no chunks, which
  matters for P3 (§8).

### 1.2 Cells (GMB, merged)

- **A cell is a GMB instance.**
  - Its placement is its location, and its contents are a fancy value at the cell's `mty`
    (typing/gcont.v:1–31, typing/pcell.v:1–40).
  - `gcont l m fv = ∃ R fbs, gfbytes l fbs ∗ ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv`
    (gcont.v:157). `gfb (inl _) = True`, so the bytes of a nested cell are not owned there.
  - `gcells` (gcont.v:132) owns `gcell_reg g γ m ∗ gmb_a γ l` for each `FVCell g`, following
    the structure of `m`. `mcells` (syn_type.v:1887) is its pure counterpart.
- **Byte-cell names are local labels.** `reg_wf R` only fixes lengths and that no cell has a
  `never_mty` type (fvalue.v:252). The names need not be distinct, and `R` is existential in
  every `gcont`.
- **Typed moves.**
  - `gcont_open` (gmb_cells.v:570) opens the registry once and moves every cell out by
    `gopen_rec` (gmb_cells.v:384; tuples through `gopen_fields`, 239). After that, the location
    holds plain bytes that decode at `m`.
  - `gtransit` (gmb_cells.v:552) puts the cells back at any location whose bytes decode to the
    same value.
  - `gcont_open`'s first step uses `fv_nocells_lift` (gmb_cells.v:577).
- **Forgetting cells.** Dropping, overwriting or freeing a value with cells moves its cells out
  through the registry (`bytes_own_forget`, own.v:403). This needs `gcells_ctx` and a credit. The
  write rules do it in `lty_wold_resolve` (place_write.v:111). The generic conversion
  `vplace_conv` (place_puniq.v:110) has no `gcells_ctx`.
- **The cell region.** `syn_cells`/`lm_cells` is used almost only by `syn_fbytes_plain`
  (syn_type.v:2210; `ty_fbytes_plain`, bytes_layout.v:673): outside the region, the fancy
  bytes are plain.
- **`moved_wit`** (N15 (a), ltype.v:802; `cbytes_moved_wit`, uniq_util.v:666). A moved-out leaf
  keeps a byte witness: constant fancy bytes related by `pbrel` to its refinement's denotation.
  R1 takes it as the premise `∃ fbs, ∀ π, pbrel (vπ w π) fbs` for the junk value
  (place_union.v:354).

### 1.3 Byte prophecies (P0–P2′ merged; P3 on `byteproph-p3`)

- **Merged.**
  - `uniq_cellₛ` holds the bytes component `fbytesₛ`.
  - `pbrel` (prophecy/pbrel.v). Its union case is still only "plain bytes of the size"
    (pbrel.v:114).
  - The byte state `bπ` in every body and every Owned region, through `ltype_bown`. The nodes
    hold *existential* child byte states (`struct_bytes`, ltype.v:1154; `sum_bnode`,
    `union_bnode`, 1186–1210).
  - A blocked leaf has an existential `bπ` with only `⟨π, pbrel (den) (bπ π)⟩`, its dependency,
    and `syn_sized` (`blocked_owned_b`, uniq_util.v:783; `rblk_owned_b`, ltype.v:653).
  - The byte prophecy of a prophetic refinement is `PlaceProph x₀ f fb` (lstate.v:122), and for
    a reborrow it is `PlaceGhostB` (lstate.v:128).
- **`byteproph-p3` (`3d3de5d`, 7 commits, not merged).**
  - It is based on `adb32a5` (the P2′ merge). `memory-model` has 50 commits more since, among
    them OpenedLty (C′1–C′3), two-phase borrows, union subtyping, later-credits and dedup-conds.
  - Contents, from its §10.9:
    - **`3d71287`** (syn layer): `proph_interp (unionₛ) = list (list fbyte) * plist option`,
      `vπ (cs, os) π = (cs, pmap …)`, `union_fchunks`; the U-1 (b) union case of `pbrel` (plain
      bytes, `v.1 = union_fchunks fbs`, entries on the field slices); `pbrel_repr`'s union case;
      the pure union-value block of union.v moved into syn_type.v.
    - **`d5bdd6b`, `0e9b0c0`**:
      - `prfn_den_b` as a `Definition`: `prfn_den`, except that an unfolded union at the root
        reads `union_fchunks (bπ π)` (branch lstate.v:290–294);
      - the bodies at `prfn_den_b`, and `prfn_beqz_union` (the union fold-back at the chunks);
      - `cpd_unfold_uniq_gen` with a byte-dependent `Q`;
      - `lty_nounion`/`uk_nounion` at every child position of a region (branch ltype.v:2829,
        4340).
    - **`d58e956`, `c7fa218`**: the nounion threading through bown_obs.v, lpath.v, lty_wf.v,
      pctx_acc.v and place_resolve.v (`tctx_drop_vplace_uniq` under `lty_nounion`).
    - **`3d3de5d`**: doc §10.8.1 (option (d)).
  - According to its §10.9, it builds up to `typing/ltype.v`. lpath.v, lty_wf.v, bown_obs.v,
    pctx_acc.v and place_resolve.v are written but not compiled to the end. Not started: the
    remaining place files, R2/R3 at the chunks, `tctx_drop_vplace_uniq_b`, the examples, and P4.

## 2. The core problems

### 2.1 Cells against union chunks

1. **The fancy value has no room for cells.** `gcells`, `mcells`, `gopen_rec` and `frepr` follow
   the *structure* of the fancy value. A union value has none: which bytes are cells depends on
   which entries are valid, and the `mty` cannot tell, because a cell's `mty` is that of its
   contents.
2. **Byte-cell names cannot identify groups.** Names are local to an `R` and may collide
   (§1.2). So the fancy chunks alone cannot name the cells that `gcells` must own. The groups
   (`g`) must come from the valid entries.
3. **`fv_nocells_lift` is false for fancy chunks** (this was U1's deviation). With fancy chunks,
   a cell-free fancy union may have labels and not be a lift. Every use (gmb_cells.v:577,
   fvalue.v:722) has an `frepr` hypothesis in scope, and with it the lemma is true again.
4. **Dropping a valid entry with cells is not free.** The cell's bytes belong to its instance.
   A rule that drops the entry (R1, R2) or overwrites its bytes (U-6) must take the bytes back
   by forgetting the cell through the registry, or must exclude the case. `vplace_conv` has no
   registry (§1.2).
5. **Typed copies drop the bytes outside the chunks.** A cell's contents may have padding
   outside the chunks. The closer of a typed move needs the cell's *used* bytes
   (`mty_used`, minirust.v:3059) to lie in the chunks. That follows from `ul_covered` for the
   field that holds the cell, but `frepr` cannot see the layout, so it must state it.
6. **Overlapping valid entries.** With several valid entries, the cells of one may overlap the
   plain bytes of another. `syn_val` already allows several `Some` entries (unions.md §3.2), but
   no rule creates them. So the design may make overlapping cell entries invalid outright.

### 2.2 How `pbrel` relates union values with cells to bytes

`pbrel`'s union case on the branch (branch pbrel.v:127–137) is: plain bytes ∧
`v.1 = union_fchunks fbs` ∧ each `Some` entry related to its field slice. With cells, the
"plain" conjunct is false: a cell entry's slice holds `inl` labels (`pbrel` of `pcellₛ` is
`∃ cs, fbs = inl <$> cs`).
- **Fix.** Labels are allowed only inside the fields of `Some` entries of *cell-carrying*
  types, and every cell-free `Some` entry's field is disjoint from those fields.
- **What carries over.** Then `pbrel_repr` follows from the new `frepr` constructor. The
  node-level fill lemma `pbrel_union_fill` (pbrel_nodes.v:409, which today takes `syn_nocell`
  of the field, G1) gets the same relaxation.
- **Labels.** The prophetic chunks contain the labels of memory (B8 (a): "keeps the cell
  positions for cells in unions").

### 2.3 What P3 needs, and why option (d) failed

- **What P3 needs.** U-1 (b) puts the chunks into `proph_interp (unionₛ)`. The denotation of an
  unfolded union in a borrow body must then compute the *final* chunks:
  - from the byte state of the region (the field's bytes);
  - and, with B6, from the spec chunks (the rest).

  The body equation is the pure `∀ π, (wπ π).1 = prfn_den_b r bπ π` (`uniq_gbody`, `cpd_body`).
- **Root unions work.** For a union at the root of the region, `union_fchunks (bπ π)` works
  (branch lstate.v:294).
- **Inside a region, slicing is the problem.** Slicing `bπ π` at the union's offset must give
  the union node's child byte state `bπ'`. The nodes hold `bπ'` existentially, with pure
  equations such as `bπ π = inr b1 ++ bπ' π ++ inr b2`. These give the slice only if
  `length (bπ' π)` is known purely, and for a blocked leaf it is known only as
  `⟨π, pbrel …⟩` (branch doc §10.8). This is why the branch took (a).
- **Option (d)**, the user's choice of 2026-11-14 (branch doc §10.8.1), puts the bytes in the
  refinement of the union node. It fails for two independent reasons, both checked against the
  code:
  1. **The bytes are not in the inputs of `lty_rfn`.** Refinements are `lty_rfn lt x ζm q`
     (lpath.v:130), and every place rule states its states at such refinements. The current
     bytes of an unblocked field are existential in its ownership: `x.1` has only the chunks,
     it is stale while the union is unfolded, and the bytes outside the chunks are arbitrary.
     So `lty_rfn` cannot produce them.
  2. **The ordering.** The closers (`pctx_gcloser`/`vcloser`/`vfcloser`, pctx_acc.v) close at
     `pctx_rfn K x ζm q r'`. That refinement is fixed before the new hole's byte state is chosen
     inside the update.

  The repairs:
  - (d1): bytes in the place type, with every closer returning a new `K'`. It changes most
    place-rule statements, 4–6 days.
  - (d2): a prophecy variable for the field bytes. It contradicts the invariant that each body
    keeps value and bytes related at every close (`pc_cstr_ok`, byte-prophecies.md §2.2).

  Neither is acceptable. **No code was written for (d).** The branch stays on (a), on hold.

### 2.4 P4

- **B6 (rest preservation).** It ties the rest bytes `b1`, `b2` to the spec chunks outside
  field `i`. But `union_node`/`union_bnode` see only `r` (ltype.v:1048, 1198), and
  `prfn_union i r'` has no chunks (lstate.v:144, 392). So B6 needs the chunks *in the
  refinement*.
  - Unlike (d), this is fine: they are in `x`, so `lty_rfn` computes them. They also do not
    change while the union is unfolded: `union_put` keeps `x.1` (union.v:521), and no write
    below the union touches the rest.
- **B9 (partial resolution with an unfolded union).** It needs P3 and B6. The owner knows the
  byte state only through `lty_bok`:
  - blocked leaves: their `PlaceGhostB`;
  - the union rest: the spec chunks;
  - unblocked leaves: any bytes related to the current value.

## 3. Design C1: cells in union values (fancy layer)

### 3.1 The fancy value

```coq
| FVUnion (fcs : list (list (positive + AbstractByte))) (ces : list (nat * FValue))
fv_lift (VUnion cs) = FVUnion (map (map inr) cs) []
fv_cells (FVUnion _ ces) = concat ((λ e, fv_cells e.2) <$> ces)
```

`ces` holds the *cell entries*: the field index and fancy value of each valid entry whose value
embeds cells. Valid entries without cells stay checked at the spec level, as now (U-3 (a)).

### 3.2 `frepr` (lang/fvalue.v)

```coq
| frepr_union fs chs sz al fbs fcs ces :
    length fbs = sz →
    union_chunks chs fbs = fcs →                       (* the fancy chunks, labels included *)
    NoDup ces.*1 →
    fields_disjoint (ufields fs ces) →                 (* the fields of the cell entries *)
    (∀ k fe, (k, fe) ∈ ces → fv_cells fe ≠ [] ∧
       ∃ o m, fs !! k = Some (o, m) ∧
         ranges_sub (shift_ranges o (mty_used m)) chs ∧          (* coverage, §2.1 item 5 *)
         frepr R m (list_slice o (mty_size m) fbs) fe) →
    (∀ j fb, fbs !! j = Some fb → ¬ in_field (ufields fs ces) j → is_plain fb) →
    frepr R (MUnion fs chs sz al) fbs (FVUnion fcs ces)
```

- `ufields fs ces` is the list of `(o, m)` of the cell entries.
- Lemmas to restate:
  - `frepr_mono`, `frepr_length`, `frepr_restrict` and `frepr_union` (the registry merge,
    gcont.v:421) get the case;
  - `frepr_lift`/`frepr_never` get an inversion case;
  - `frepr_union_plain`: `ces = []` is `frepr_plain` at `MUnion`;
  - `fv_nocells_lift` becomes `frepr R m fbs fv → fv_cells fv = [] → ∃ v, fv = fv_lift v`. With
    `ces = []`, there are no labels, so the chunks are plain.

  There are about 21 inductions and inversions on `frepr` and `FValue` in fvalue.v, gcont.v,
  gmb_cells.v, pbrel.v, bytes_layout.v and syn_type.v.
- **`fv_sub`** gets `fv_sub_ufield` (an entry of `ces` at its field offset), so that
  `frepr_sub` and the field split of `bytes_frz` (`bytes_frz_sub`, own.v:674) extend to
  unions.

### 3.3 `gcells`, `mcells`, typed moves

- **`gcells`/`mcells`:**
  `gcells l (MUnion fs …) (FVUnion _ ces) := [∗ list] e ∈ ces, match fs !! e.1 with Some (o, fm)
  => gcells (l +ₗ o) fm e.2 | None => True end`. `mcells` is the same with `mshift`. `gcells_disj`
  and `gcells_cell_in` get the case.
- **`gopen_rec`.** The union case is `gopen_fields` (gmb_cells.v:239) over the cell-entry
  fields. They are disjoint, and the positions outside them are plain: exactly its premises.
  After opening, the location's plain bytes decode at `MUnion` to `VUnion (union_chunks chs
  bs)`.
- **The closer.** Given `bs'` at `l'` that decodes to the same value, the chunks are equal. So
  each cell-entry field's used bytes are equal (by coverage), so `decode m_k (slice bs') = decode
  m_k (slice bs)` (`decode_used`, minirust.v:3110). This gives each sub-closer its premise.
  - The labels at `l'` are put back by the sub-closers. So `union_chunks chs fbs' = fcs` again,
    and the fancy value `FVUnion fcs ces` is unchanged. The bytes of the cells outside the chunks
    are lost, as in Rust, which is fine, because a cell's contents need only decode (`gtransit`).

### 3.4 The syntactic type (prophecy/syn_type.v)

```coq
syn_fval (x : ~~(unionₛ UL 𝔄l)) :=
  ces ← ucell_entries x.2 ;        (* (i, fv_i) for the Some entries with fv_cells fv_i ≠ [];
                                      None if a Some entry has no fval *)
  if union_fok UL 𝔄l x.1 x.2 ces then Some (FVUnion x.1 ces) else None
```

- **`union_fok`.** It checks:
  - the shape of the chunks;
  - every cell-free `Some` entry, by `ufield_okb` on the *erased* chunk bytes (`fb_erase`);
  - the labels of `x.1` lie in cell-entry fields;
  - the cell-entry fields are pairwise disjoint;
  - every cell-free `Some` entry's field is disjoint from them (§2.2).

  These are decidable checks, like `union_val`.
- **The laws.**
  - With `ces = []`, `syn_fval x = fv_lift <$> syn_val x` *(expected: same check)*. So
    `syn_fval_nocell` (syn_type.v:1526) holds, and `syn_fval_val` (bytes_layout.v:625) holds
    for every union type: a MiniRust value has no `Some` cell entry, since `ufield_okb (Some
    None) = false`.
  - Cell entries are checked *only* by `frepr` (§3.2). A spec value whose chunks do not fit its
    cell entry is fval-valid but has no bytes, which is harmless: no rule can produce it, as for
    an out-of-range integer.
- **The type's metadata.**
  - `syn_nocell (unionₛ _ 𝔄l) := forallb syn_nocell 𝔄l`; `union_nocell` becomes
    `NoCellL 𝔄l → NoCell (unionₛ UL 𝔄l)`.
  - `union_meta`'s cell region is the union of the fields' regions at their offsets (C-3);
    `PBAny` is kept.
- **`pbrel`'s union case** (on top of P3's): it is relaxed as in §2.2. `pbrel_repr`'s union case
  goes by `frepr_union`; the cell entries use the induction hypothesis on the field slices.

### 3.5 The semantic type

- `union_ty`'s definition does not change: the ghost ownership of a cell entry is
  `pcell_ty`'s, which is persistent (pcell.v:82).
- `union_copy` is unchanged, since `ListCopy` implies `NoCellL` through `copy_nocell`. `Send`
  and `Sync` are structural.
- `type_mk_union_instr` and `union_subtype` keep their `NoCell`/`NoCellL` premises (C-4).

## 4. Design C2: place rules with cells

- **The byte lemmas** (ltype.v:3599–3655) are generalized through `gcont`, without
  `bytes_own_nocell_bytes`:
  - **Unfold.** Take `frepr_union` and the precondition of the next item. Then `ces` is
    entry `i` alone, or empty if field `i`'s value has no cells. Split `gfbytes` at the field,
    and `gcells` gives field `i`'s `gcells` and nothing else. The field gets `gcont` at its slice
    (with `frepr` from `ces`, or from `ufield_okb` and coverage when cell-free). The rest is
    plain bytes.
  - **Fold.** The field's `gcont` and the plain rest give `gcont` of `FVUnion (union_chunks fbs)
    [(i, fv)]`, with `fv` dropped from `ces` when it is cell-free.
- **The precondition for dropped entries (C-2 (a)).** Write
  `uothers_nocell i x := ∀ j, j ≠ i → is_Some (x.2 -!! j) → syn_nocell (𝔄l !!ₗ j)`.
  - R2 and U-6 take `uothers_nocell i x`. R1 takes the stronger form for every `j`.
  - Every state that the rules create has at most one `Some` entry (`ponly`/`pnone`), so specs
    discharge it by computation.
  - To overwrite a valid cell field, use R2 + write. The write rule forgets the old cell through
    the registry (`lty_wold_resolve`).
  - To switch from a valid cell field to another field, use R2, a move out, R4, then R1.
- **R2, R3, U-9, `bytes_frz_union_fold_exact`, `lty_wfg_unfold_union`.** They drop
  `NoCell (𝔄l !!ₗ i)`. U-9's view splits `bytes_frz` at the field (`fv_sub_ufield`) and keeps
  the rest under the guard.
- **U-6** keeps `NoCell` of the *written* field: its value is a MiniRust value.
- **The lender fold-back.** `lty_uknode` at `UIn`/`URoot` drops the `syn_nocell` premise
  (ltype.v:4424, 4436). The union case of `ltype_owned_bytes_unblock_gen` (ltype.v:5503) uses the
  fold above. `pbrel_union_fill` takes the relaxed union case of `pbrel` (§2.2).
- **Shared cells.** `&(*r).a : &PCell<T>` through U-9; then `type_pcell_borrow_instr`
  (pcell_borrow.v:28) applies to the field as to any shared cell.

## 5. Design P3: U-1 (b) with pure-length byte states (option (e))

1. **Normalize the byte prophecy of a reborrow.** Define
   `PlaceGhostB x₀ ζi := λ π, fit (syn_vbsize x₀) ((π (uniq_prvar x₀ ζi)).2.1)`, where `fit n bs`
   truncates `bs`, or pads it with `inr Uninit`, to length `n`.
   - `place_ghostb_dep` (lstate.v:458) is unchanged: it is still a function of one variable.
   - The joint equalizers made by the lender settle (`place_rfn_brel (PlaceGhost …)
     (PlaceGhostB …)`, uniq_util.v:1919, 1943) are mapped by `proph_eqz_combine1`
     (prophecy.v:1723). On the right-hand side, `fit n fbs = fbs`, since `length fbs = n` by
     `pbrel_length`.
   - `uniq_bor_fbytes` (public) stays unnormalized.
2. **Make the blocked leaves' lengths pure.** `blocked_owned_b`/`rblk_owned_b` (sized) gain
   `⌜∀ π, length (bπ π) = syn_bsize 𝔄⌝`. Their producers (place_puniq.v:729, 1568;
   place_two_phase.v:144, 439) pass the normalized `PlaceGhostB`. Every other leaf already has a
   constant byte state: exact leaves (`ofty_rel_b`), moved leaves (`moved_bleaf`), shared-blocked
   leaves, and the pointer cells `ptr_bcell` (ltype.v:622–658, 802, 1120).
3. **`ltype_bown_len`.** `ltype_bown … lt … bπ ⊢ ⌜∀ π, length (bπ π) = lty_size lt⌝` for
   sized `lt`, by induction (+150). Then the node equations give the child states as pure
   slices: `list_slice_fill_fields` for structs, and `app` for sums and unions.
4. **`prfn_den_b` as a structural fixpoint.**
   - It slices the region's byte state at `struct_goffsets`, `enum_offset`, `union_offset` and
     `j * size`.
   - At an unfolded union it reads `union_fchunks UL 𝔅l (slice)`; with B6 (§6) it reads
     `union_merge rc i (field slice)`.
   - At a pointer node (`uniq_borₛ`/`at_thin_ptrₛ` `inr`) it uses `prfn_den` of the pointee, which is
     another region.
   - It keeps the branch's laws `prfn_den_b_nounion`/`_inl`/`_ext`, plus a node law per
     constructor. These are the laws the closers and the fold-backs use instead of the branch's
     nounion threading.
5. **The remaining restriction.** There is no unfolded union *below a pointer node* inside a
   region: in a nested referent (`UniqLty`) or a box pointee (`OwnPtrLty`) at `k ≠ UNone`. This
   is `uk_nounion` only at those two positions of `lty_uok`, instead of at every child as on the
   branch. Owned places are unaffected. `(**b).a` and `(*s.bx).a` go through a reborrow, or
   through U-6 and a leaf read (byte-prophecies.md §7.2).
6. **The rest is as on the branch:**
   - the union fold-back at the chunks of the final bytes (`prfn_beqz_union`);
   - `cpd_unfold_uniq_gen` with a byte-dependent `Q`;
   - R2 at the chunks of the leaf's bytes, and R3 at the chunks of the folded bytes;
   - `tctx_drop_vplace_uniq` under `lty_nounion` (B9 (a)), with its general form in P4;
   - the `union_mapₛ` proph map: `λ x, (x.1, popt_map_proph fl x.2)` (§8).

**Why (e) and not (a).** (a) forbids `s.u.a = 5` and `&mut s.u.a` for `s: &mut S` whenever
`S { u: U, … }` has the union *inside* the referent. That is the case the user's (d) wanted to
allow. (e) costs about one extra day over finishing (a), changes no rule statement, and makes
most of the branch's nounion threading unnecessary.

**Risks of (e).**
- Every producer of a blocked leaf must have the normalized byte state. Only the four sites of
  item 2 build one with an explicit byte state; the others reuse an existing leaf *(expected)*.
- The `pbrel` observation of a blocked leaf must be re-derived through `fit`, which is easy given
  `pbrel_length` *(expected)*.

## 6. Design P4: rest preservation (B6) and partial resolution (B9)

### 6.1 Chunks in the union node's refinement

- `prfn_struct (unionₛ _ 𝔅l) := list (list fbyte) * psum (λ 𝔅, place_rfn 𝔅 + prfn_struct 𝔅)
  𝔅l`.
- `prfn_union i rc r'`; `lty_rfn (UnionFieldLty …) x … = prfn_union i x.1 (lty_rfn lt y …)`.
- `pctx_rfn` at `PUnion` takes the chunks from `pctx_get` of the union value.
- `prfn_wit` gives `(rc, ponly i _)`, and `prfn_den(_b)` gives `(chunks, ponly i _)`.

### 6.2 The rest

- `union_rest_at UL 𝔅l i l b1 b2 rc` adds `⌜urest_ok UL 𝔅l i rc b1 b2⌝`: every chunk position
  outside field `i` has, in `inr <$> b1 ++ _ ++ inr <$> b2`, the byte of `rc`.
- R2 establishes it: the leaf's chunks are memory's (`frepr_union`, or `syn_val` for plain
  unions). Field writes keep it.

### 6.3 Statements

Write `union_merge UL 𝔄l rc i fb` for the chunks of `rc` with field `i` replaced by `fb`.

- **R3:** `∀ z fb, (pctx_get K x).2 -!! i = Some z → syn_fbytes_ok z fb → post (pctx_set K x
  (union_merge UL 𝔄l (pctx_get K x).1 i fb, ponly i (Some z)))`, where `syn_fbytes_ok z fb :=
  ∃ R, reg_wf R ∧ syn_fbytes R z fb` (syn_type.v:1999).
- **R4:** the same, with any plain `fb` of the field's size and `pnone`.
- **U-6 (exact):** `post (pctx_set K x (union_merge … (inr <$> encode_value (ty_mty tyi) v),
  ponly i (Some b)))`, where `syn_val b = Some v`. The bytes a typed store writes are canonical.
- **Denotation.** `prfn_den_b` at a union: `(union_merge rc i (field slice of bπ), …)`.

### 6.4 B9: partial resolution with an unfolded union

`tctx_drop_vplace_uniq_b` (place_resolve.v, next to 129):

```
∀ bπ, lty_bok lt (uniq_bor_current x.1) x.2 [] bπ →
  uniq_bor_future x.1 π = prfn_den_b (lty_rfn …) bπ π → post
```

`lty_bok` pins:
- the blocked leaves to their (normalized) `PlaceGhostB`;
- the union rests to `rc`;
- the unblocked leaves to "some bytes related to the current value".

### 6.5 Examples (typing/examples/union.v)

- `set_a_mut_type` and `set_b_mut_type` state `union_merge cs₀ i …`.
- `reborrow_a_type` gets the chunks.
- New `get_a_mut_type` (§7, example 4).

## 7. Examples

1. **A cell moved through a union** (C1, C2; modelled on typing/examples/pcell_move.v):
   ```rust
   union CU { a: ManuallyDrop<PCell<i32>>, b: u32 }      // union_ty UL +[cellt; u32t]
   let (c, Tracked(perm)) = PCell::new(17);             // c: Box<PCell<i32>>
   let mut u: Box<CU> = Box::new_uninit();               // pnone
   u.a = *c;          // R1 at a (precondition: pnone), move the cell in, R3 → ponly a (Some g)
   let mut v: Box<CU> = Box::new_uninit();
   *v = *u;           // typed move of the whole union: gcont_open's union case moves g
   let mut s: Box<PCell<i32>> = Box::new_uninit();
   *s = v.a;          // R2 at a (others None), move the cell out, R4 → pnone
   *s.into_inner(Tracked(perm))                          // 17
   ```
2. **A shared cell field.** For `r: &CU` with `a` valid: U-9 at `a`, `&(*r).a : &PCell<i32>`,
   then `type_pcell_borrow_instr` with a shared permission.
3. **`MaybeUninit<PCell<i32>>`-like.** `union MU { uninit: (), value: ManuallyDrop<PCell<i32>>
   }`: write a cell into the uninitialized union (R1 at `value`, write, R3), then
   `assume_init` (R2, move).
4. **`get_a_mut`** (P3, P4, B9). For `U { a: u32, b: [u8; 4] }`:
   ```rust
   fn get_a(u: &mut U) -> &mut u32 { &mut u.a }   // a valid
   // spec: future(u) = (union_merge cs₀ 0 (fbs(r)), ponly 0 (Some (future r)))
   ```
   The spec is `uniq_bor_future u π = (union_merge cs₀ 0 (uniq_bor_fbytes r π), ponly 0 (Some
   (uniq_bor_future r π)))`. It goes R2 at the whole referent, reborrow, then
   `tctx_drop_vplace_uniq_b` with the field blocked.
5. **A union inside a borrowed struct** (needs (e); fails under (a)):
   `fn f(s: &mut S) { s.u.a = 5 }` for `S { x: i32, u: U }`. The steps are: unfold `*s` (a
   struct), then R2 at `s.u`, *inside the region* at offset 4, then write, then R3. The final
   value of `s` gives `s.u`'s chunks `union_merge cs₀ 0 (encode 5)`.

## 8. Rebase or restart `byteproph-p3`

- **Measured** with `git merge-tree`, with no working-tree change:
  - merging the whole branch into `memory-model`: 14 conflict hunks in `bown_obs.v` (3),
    `lpath.v` (3), `lty_wf.v` (3), `ltype.v` (3) and `uniq_util.v` (2);
  - replaying the commits one by one: `3d71287` is clean, `d5bdd6b` has 3 conflicted files,
    `0e9b0c0` 1, `d58e956` 3, `c7fa218` 2.
- **Semantic conflicts** that a clean textual merge would hide:
  - `union_mapₛ`'s proph map (from union subtyping, merged after the branch base) has type
    `plist option` and must carry the chunks under U-1 (b);
  - the constructors added since the base (`OpenedLty`, `RsvBlocked`, `POpened`) and the files
    place_opened.v and place_two_phase.v need the new cases;
  - dedup-conds rewrote the derivations of `lty_wf`/`lty_uok` that the nounion conjuncts thread
    through.
- **The design changes.** With (e), most of the branch's `uk_nounion` threading (`d5bdd6b`,
  `d58e956`, `c7fa218`) is replaced by the pure-length lemmas and by `uk_nounion` below pointer
  nodes only.
- **Recommendation.**
  - Start a new branch `byteproph-p3b` from `memory-model`.
  - Cherry-pick `3d71287`, the syn layer. It is reusable as is, apart from `union_mapₛ`.
  - Port by hand from `d5bdd6b`/`0e9b0c0`: the bodies at `prfn_den_b` (uniq_util.v, gmb_uniq.v),
    `prfn_beqz_union`, the union fold-back at the chunks, `cpd_unfold_uniq_gen` with the
    byte-dependent `Q`, `bytes_frz_union_fold_exact` with exact chunks, and `pbrel_union_fill`.
  - Leave the old branch untouched as a reference.
  - Restarting from zero would redo `3d71287` (+441/−282), which is the riskiest
    syn-layer part (`pbrel_repr`'s union case). Merging the whole branch would import the design
    of (a).

## 9. Decisions

**C-1. The representation of a fancy union.**
- **(a) (rec)** Fancy chunks (labels included) and the cell entries `(field index, fancy value)`
  (§3.1). `frepr` treats a union as a tuple of its cell entries; `fv_nocells_lift` gets an
  `frepr` hypothesis.
- (b) Erased chunks (cells as `Uninit`) and the cell entries. This keeps `fv_nocells_lift`
  unchanged, but the prophetic chunks lose their labels (`pbrel` must compare erased chunks),
  against B8 (a).
- (c) Erased or fancy chunks and a flat list of cells `(offset, g, mty)` (as `mcells`). `frepr`
  cannot give the field's representation then. It needs a boolean fancy check in `syn_fval`
  (a label-agnostic `frepr`, about +250 lines) and a transfer lemma.

**C-2. Valid entries with cells that a rule drops or overwrites** (R1, R2, U-6).
- **(a) (rec)** The spec precondition `uothers_nocell` (§4), which holds by computation in every
  reachable state.
- (b) Forget their cells through the registry inside the conversion. `vplace_conv` would gain
  `gcells_ctx` and a credit, and its mask `↑gcellsN`. This changes an internal judgment used by
  every conversion, and below `&uniq` (R2 at the whole referent) the bytes layer `lazyB`
  excludes `gmbN`.

**C-3. The cell region of a union.**
- **(a) (rec)** The union of the fields' regions at their offsets. This is Rust's conservative
  `!Freeze` for unions.
- (b) The whole union, if any field has cells.

Only `syn_fbytes_plain` reads the region (§1.2); (a) is exact for it.

**C-4. Scope.**
- **(a) (rec)** `MkUnion` and union subtyping keep `NoCell`/`NoCellL`. A cell has no MiniRust
  value, so a `MkUnion` operand cannot be a cell. Subtyping cell types inside unions has no
  use yet.
- (b) Extend both: for subtyping, `syn_bincl` at the fancy level.

**P3-1. Unfolded unions inside a region below `&uniq`.**
- (a) Restrict to the whole referent of the innermost borrow (the branch). No rule statement
  changes; about 2.5–3.5 days to finish after the rebase.
- **(e) (rec)** Pure-length byte states and a slicing `prfn_den_b` (§5). No rule statement
  changes; about +1 day over (a).
- (b) Thread `⟨π, length …⟩` observations through every closer and equalizer (branch doc §10.8
  (b)); +1.5–2 days.
- (c) A region tree (B5 (b)); +600 lines.
- (d1), (d2): rejected (§2.3).

**P3-2. Unfolded unions below a pointer node inside a region** (nested referents, box pointees).
- **(a) (rec)** Forbid them (`uk_nounion` there), as byte-prophecies.md §7.2 planned. The user
  reborrows first.
- (b) A region tree with pointee subtrees (B5 (b)), later if a use appears.

**P3-3. The branch.** **(rec)** Cherry-pick `3d71287` and port the rest by hand (§8). The
alternatives are to merge or rebase the whole branch, or to restart.

**P4-1. Rest preservation.** **(rec)** Chunks in the union node's refinement (§6.1). This is the
only place a node can see them. R3/R4 quantify over related field bytes, and U-6 is exact.
(B6 (a) and B9 (a) were approved on 2026-11-13; this is how to implement them.)

**O-1. Order.**
- **(a) (rec)** P3, P4, C1, C2. The branch rots with every merge. C1's `pbrel` change is best
  stated on P3's union case. C2 restates R3/U-6 once, at their P4 form.
- (b) C1, C2, P3, P4: cells first (the user's first request). The P3 rebase gets the C1
  conflicts in `pbrel.v`, `syn_type.v` and the union fold-back.
- (c) C1 on its own branch in parallel with P3/P4. It overlaps them only in `pbrel.v`'s union
  case, `pbrel_union_fill` and `syn_type.v`'s union cases (different functions).

## 10. Staged plan

Each stage ends with a clean full build (about 1900–2000 s since P2′), a commit, a push to
`share`, a merge into `memory-model`, and a regenerated interface report.

| stage | contents | size | days | risk |
|---|---|---|---|---|
| **S0** rebase | new branch from `memory-model`; cherry-pick `3d71287`; `union_mapₛ` proph map with the chunks; union subtyping re-proved at U-1 (b) | +60 | 0.5 | low |
| **S1** P3 with (e) | normalized `PlaceGhostB`; pure length in the blocked leaves and their 4 producers; `ltype_bown_len`; `prfn_den_b` fixpoint and its node laws; the bodies at `prfn_den_b` (ported); the union fold-back at the chunks; `cpd_unfold/fold_uniq_gen` at the bytes; `uk_nounion` below pointer nodes (incl. OpenedLty/RsvBlocked cases); closers and downstream place files; R2/R3 at the chunks; `tctx_drop_vplace_uniq` under `lty_nounion`; examples at the chunks | +1,300/−350 | 4–5 | high: the node laws of `prfn_den_b` in the closers, ltype.v's 18 constructors |
| **S2** P4 | chunks in the union refinement (lstate.v, lpath.v); `union_rest_at` with `urest_ok`; R3/R4/U-6 statements; `lty_bok`, `tctx_drop_vplace_uniq_b`; `get_a_mut_type`, the nested-struct example; interface manifest | +700/−100 | 2–3 | medium: the refinement change touches every `prfn_union` use |
| **S3** C1 | `FVUnion fcs ces`; `frepr_union` and the `frepr` laws; `fv_sub_ufield`; `gcells`/`mcells`/`gopen_rec` union cases; `fv_nocells_lift` restated; `syn_fval` union case, `syn_nocell`, `union_meta` cells; `pbrel` union case relaxed and `pbrel_repr`; `union_nocell` conditional; tests in `gmb_cells_tests.v` | +700/−60 | 2.5–3 | medium: the `gopen_rec` closer (coverage), 21 `frepr` inductions |
| **S4** C2 | the cbytes/bytes_frz union lemmas through `gcont`; R1/R2/U-6 with `uothers_nocell`; `NoCell` dropped from R2/R3/U-9/`lty_wfg_unfold_union`/`lty_uknode`; the union fold-back with cells; `pbrel_union_fill` with cells; examples 1–3 | +650/−80 | 2–2.5 | medium |

Total: about **+3,400/−590 lines, 11–14 working days**.
- Without (e) (P3-1 (a)): S1 is about −1 day, and example 5 needs an intermediate reborrow.
- C1 alone (S3) gives typed moves of unions with cells; C2 gives the place rules.

**Which parts can be merged on their own.** S0+S1 is one merge (U-1 (b) changes
`proph_interp`). S2, S3 and S4 are separate merges. S3 can also be merged before S1 (O-1 (c)).

## 11. Gaps that remain

- **Several valid entries with cells.** Cell entries with overlapping fields are invalid by
  construction (§3.2). No rule creates several valid entries anyway (unions.md §6 item 1).
- **Leaving a valid cell field without a move.** R1 from a valid cell field needs the move out
  first (C-2 (a)).
- **`MkUnion` with a cell field** (its no-cell premise stays, C-4 (a); recorded in
  `unions.md` §6 item 11 as a limitation to lift later), and **subtyping of unions with
  cells** (C-4).
- **Unfolded unions below pointer nodes inside a borrowed region** (P3-2).
- **Transmute reads** and byte-level access (unions.md §6 items 2, 3): unchanged.

## 12. Implementation status of S0+S1 (2026-11-16), and a gap in §5

Branch `byteproph-p3b-wip` (from `memory-model` `6e93945`, with this doc merged): S0 done,
S1 in progress. **Stopped on a design gap (§12.3): option (e) does change rule statements.**
Nothing is merged; `byteproph-p3b` itself holds only this write-up.

### 12.1 What is implemented (builds up to `typing/ltype.v`, `typing/pbrel_nodes.v`)

- **S0.** `3d71287` cherry-picked (clean). `union_mapₛ`'s proph map keeps the chunks
  (`λ x, (x.1, popt_map_proph fl x.2)`). The union case of the dependency lemma of
  `prophecy/prophecy.v` (hunk of `d5bdd6b`).
- **`prfn_den_b`** (typing/bytes_layout.v) is a structural fixpoint `prfn_den_bs r bs π` over
  the syntactic type, with `prfn_den_b r bπ := λ π, prfn_den_bs r (bπ π) π`. A child is read
  at its offset and static size (`fslice o 𝔅 bs := list_slice o (syn_bsize 𝔅) bs`): struct
  fields at `struct_goffsets`, enum payloads at `enum_offsets`, union fields at `union_offsets`, slice
  elements at `j * size`; an unfolded union reads `union_fchunks` of its slice; pointer nodes
  and leaves are `prfn_den`. Laws: `prfn_den_b_inl/_in/_ext`, `prfn_den_b_nounion` (deep
  `prfn_nounion`: no unfolded union outside the pointees), `sem_pmeta_prfn_den_b`,
  `prfn_den_b_union`, `prfn_den_b_fields_in`; node laws in typing/pbrel_nodes.v
  (`prfn_den_bs_sum_fill`, `_union_fill`, `_slice_concat`, `_slice_app`, `_struct_fill`,
  `_asslice`, `_array_concat`).
- **Normalized `PlaceGhostB`**: `λ π, bfit 𝔄 (π ξ).2.1`, `bfit` = `fit (syn_bsize 𝔄)` at a
  sized type, the identity otherwise (so the unsized case needs no length lemma).
  `place_ghost_brel_eqz` maps the lender's joint equalizer. `blocked_owned_b` has the pure
  length `∀ π, length (bπ π) = syn_bsize 𝔄`; `rblk_owned_b` has it under `syn_sized 𝔄`.
- **The bodies** (`uniq_gbody`, `cpd_body`, `leaf_contents`, `cpd_rebody(_gen)`,
  `uniq_pc_upd_rfn(_upd)`, `cpd_unfold_uniq_gen` with a byte-dependent `Q`) are at
  `prfn_den_b`; `prfn_beqz` and the lender fold-back (`ltype_owned_bytes_unblock_gen`) are at
  `prfn_den_b`, with a generic `proph_eqz_bimpl` (the node's value and bytes from those of its
  children, `proph_eqz_combine1`). `bytes_frz_union_fold_exact` gives the exact chunks (hunk of
  `0e9b0c0`). The fold of a nested referent / box pointee (`fat_bytes_unblock_fold(_m)`,
  `owned0_unblock_fold`) converts by `ltype_bown_nounion` (new, deep).
- **Restriction (P3-2 (a))**: `lty_nounion` (with `OpenedLty`, `RsvBlocked` cases), `uk_nounion`
  at the `UniqLty`/`OwnPtrLty` children in `lty_uok`/`lty_bok`/`lty_wfg`, and `uk_tnounion` at
  the fields of a struct with an unsized tail (see 12.2).
- Deleted: `proph_eqz_union`, `pbrel_union_plain`, and the unused
  `owned_bytes_unblock_fold`/`ltype_owned_unblock_fold`/`uniq_node_unblock_fold`.
- Written, not yet compiled: `typing/bown_obs.v` (the observation at `prfn_den_b`, all
  node cases), `typing/pctx_acc.v`, `typing/gmb_uniq.v`, `typing/lty_wf.v`; `typing/lpath.v`
  compiles up to `ltys_uok_app` (line 3063).

### 12.2 Findings (not blocking)

- **`ltype_bown_len` (§5 item 3) has not been needed.** Every place that slices a byte state
  knows the children's lengths: in `ltype_bown_obs` from `pbrel` inside the observation, in
  the fold-backs from the equalizer's premise (`proph_eqz_combine1`: at the `π` where the
  children's bytes are the exact bytes). §2.3's "the slice only if `length (bπ' π)` is known
  purely" is so far not borne out. The normalization of `PlaceGhostB` is kept: it makes the
  P4 specs (`union_merge cs₀ i (uniq_bor_fbytes r)`, §6) exact without a length observation.
  If no later step needs it, `ltype_bown_len` will not be written.
- **Structs with an unsized tail inside a region** (small extension of P3-2 (a)): no unfolded
  union in *any* field (`uk_tnounion`), not only below pointer nodes. `prfn_den_bs` reads every
  child at its static size, which is not the size of the tail; with this restriction a struct
  with a tail is `prfn_den` there (`prfn_den_b_nounion`). Alternative: only the tail, with the
  head fields' node law against the tail's range (+~100 lines). (Implemented later, 12.6.)

### 12.3 The gap: the restriction needs a side condition of R2 (the claim "(e) changes no rule statement" is false)

The restriction of P3-2 (a) is a condition on the *parent* of the union: `uk_nounion k lt'` at
a pointer node inside a region constrains the whole subtree `lt'`. R2 (`type_unfold_vplace_union_instr`,
`type_unfold_oplace_union_instr`) replaces a leaf by `UnionFieldLty` at the hole of an arbitrary
`K`. Its obligations are local to the hole: `lty_wf_to (pctx_pos K) (OfTy union) (UnionFieldLty …)`
and, for the closers, `lty_hok K lt'`; and the generic lemmas that rebuild the plugged place
(`lty_gok_plug_change`, `lty_wfg_plug_change`) take only the condition of the new hole at its
position. None of them can see that the hole is below a pointer node of a region. So either the
hole condition carries the restriction, or the generic lemmas get a premise "the hole is below a
pointer node of a region → `lty_nounion lt'`" — and in both cases R2 needs a premise on `K`: for
`K = PUniq κ (GPField … (POwn n PHole) …)` (`(*s.bx).u` below `s: &mut S`) the rule must be
refused. (The branch `byteproph-p3` had the same gap in its uncompiled lpath.v/lty_wf.v threading.)

**Options.**
- **(A) (rec)** A decidable side condition on the context, as a type class
  `PctxUnionOk K`: no pointer step (`PUniq`, `POwn`, `PResUniq`) and no field step of a struct
  with an unsized tail strictly below the first `PUniq` of `K` (instances by the structure of
  `K`, so concrete examples discharge it by `apply _`). Internally, a flag `wp_nu` of the
  position `wpos` ("below a pointer node, or in a struct with a tail, inside a region") and the
  shallow condition `wp_nu s → lt is not UnionFieldLty` in `lty_wfg`; `lty_uok`/`lty_bok` keep
  `uk_nounion`/`uk_tnounion`, derived from `lty_wfg` by `lty_wfg_gok`. The generic plug-change
  lemmas are unchanged, since the condition is shallow per position. Statement changes: R2
  and its oplace variant gain `PctxUnionOk K`. R1 (`PctxOwnedPath`) needs nothing. Cost about
  0.5 day.
- (B) Thread `pctx_hnu K → lty_nounion lt'` through `lty_hok`, every closer
  (`pctx_gcloser`/`vcloser`/`vfcloser`) and the plug-change lemmas. R2 still needs a premise on
  `K`; about +1 day more than (A), and the condition reaches every closer statement.
- (C) Lift the restriction: the denotation of a pointer node inside a region reads the
  pointee's own byte state (B5 (b), a region tree). +600 lines; then no premise.

With (A), example 5 of §7 (`s.u.a = 5` for `s: &mut S { x: i32, u: U }`) is unaffected: the
union is a field of the referent, not below a pointer node.

### 12.4 Decision (2026-11-16) and limitation

The user chose (A). Implemented on `byteproph-p3b-wip`: the position flag `wp_nu` of `wpos`
(set below `UniqLty`/`OwnPtrLty`/`ResUniqLty` nodes and in the fields of a struct with an
unsized tail, inside a region), `UnionFieldLty` well-formed only at `wp_nu s = false`
(`lty_wfg`), `lty_wfg_nu`; the context form `pctx_gnu`/`pctx_nu` (typing/lpath.v), with
`lty_hok K lt := lty_gok … ∧ (pctx_nu K → lty_nounion lt)`; the class
`PctxUnionOk K := pctx_nu K = false` (typing/lty_wf.v; solved by computation for concrete
contexts, and an instance for `POwn`), a premise of R2 (`type_unfold_vplace_union_instr`,
`type_unfold_oplace_union_instr`).

**Limitation.** Inside the region of a unique borrow, the tail of a struct with an unsized tail
holds no unfolded union (12.2), in addition to P3-2 (a). (Until branch `union-tail-narrow`,
2026-11-17, no field of such a struct could; see 12.6.) (Since 2026-11-20 the box pointees are no longer restricted, box-bytes.md §12.1.)

### 12.5 S0+S1 completed (2026-11-16)

S0+S1 build cleanly (full `make -j8`, no `Admitted`). Beyond 12.1–12.4:
- **The position flag.** `lty_wfg_setnu`: clearing `wp_nu` preserves `lty_wfg` (the users of
  the referent position `wpos_uref`, which has `wp_nu = false`, convert to it:
  `wpos_uniq_wfg_uref`, `wpos_in_wfg_uniq`). `pctx_gpos_owned_nu`, `pctx_gpos_view_nu`: no
  position below no unique borrow, or in a view, is `wp_nu` (R1 and U-9 need no premise).
- **R2 at the exact chunks.** `vplace_conv_union_unfold` (the uniq case) uses the byte-dependent
  `Q x' fbs := x' = (union_fchunks UL 𝔄l fbs, ponly i (Some y))` of `cpd_unfold_uniq_gen`;
  the fold-back (R3) uses the exact chunks of `bytes_frz_union_fold_exact`. The statements of
  R2/R3 are unchanged (R3 still quantifies over the chunks; P4 makes them exact).
- **Deviation: the resolution of a compound referent is under `lty_nounion`** (as
  `tctx_drop_vplace_uniq`, B9 (a)). `uniq_res_cpd`, `uniq_nval_res_cpd`, `lty_res_uniq_cpd`,
  `vroot_res_uniq_cpd` and `type_giveup_vplace_uniq_instr` gain the premise `lty_nounion lt`
  (their specs give the final value as `prfn_den`, which has no chunks; with an unfolded union
  it is `prfn_den_b` of the bytes, P4). The derived `type_borrow_proj_root_instr` discharges it
  by `proj_unf_nounion` (projections unfold no union); examples by `done`.
- **Examples.** `set_a_mut_type`/`set_b_mut_type` (typing/examples/union.v) state the final
  value with its chunks, `(cs, ponly i (Some _))`. New `set_su_a_mut_type`: §7 example 5,
  `s.u.a = x` for `s: &mut S { n: u32, u: U }` (R2/R3 inside the region).
- `ltype_bown_len` was not needed (12.2).

### 12.6 The restriction narrowed to the tail (branch `union-tail-narrow`, 2026-11-17)

The head fields of a struct with an unsized tail are sized, at static offsets, so the
denotation at the byte state reads each at its bytes; only the tail (read at the static size of
an unsized type, which is not its size) must have no unfolded union.
- `uk_tnounion k u last lt := if u && last then uk_nounion k lt else True` (ltype.v); the
  position flag `wp_nu` is set only at the tail (`wpos_field s u b`: `u && b && uk_inr …`,
  lty_wf.v), and so is `pctx_gnu` (`u && hnilb la && uk_inr k`, lpath.v). So R2 (`PctxUnionOk`)
  accepts a union in a head field.
- The node law: `prfn_den_bs_tstruct_fill` (pbrel_nodes.v): at the bytes of the fields of a
  struct with a tail (`fill_fields` at `tstruct_goffsets`, the padding of the size of the
  value-dependent MiniRust type), its denotation is that of the head fields at their bytes
  (`fslice_tstruct_fill`, from the disjointness and bounds of `lm_vmty_tstruct`) and of the tail
  at its denotation, when the tail has no unfolded union (`prfns_lnounion`). Used by
  `ltype_bown_obs` (bown_obs.v, `pbrel_tstruct_fill_den`) and by the unblocking of a struct with
  a tail (`fat_bytes_unblock_tstruct`, ltype.v, now by `proph_eqz_bimpl` at the bytes of the
  fields, its premise weakened to `lty_nounion lt` of the tail). `ltys_uok_tnounion` and
  `ltys_bok_tnounion` became `ltys_uok_lnounion`/`ltys_bok_lnounion` (the tail only,
  `ltys_lnounion`); `pbrel_vlen_ok` moved from bown_obs.v to pbrel_nodes.v.
- `fslice` is unchanged: the head fields are already read at their static sizes; the tail keeps
  its restriction, so its reading is irrelevant (`prfn_den_bs_nounion`).
- Example: `set_tu_a_mut` (typing/examples/union_tail.v): `s.u.a = x` for `s: &mut T`,
  `struct T { u: U, data: [u32] }`: the referent unfolded, `u` unfolded at `a` (R2), written,
  folded back (R3), and `s` given up.

## 13. Implementation status of S2 (P4), 2026-11-16 (on `byteproph-p3b-wip`, not merged)

### 13.1 Done (builds through `typing/place_union.v`; examples being updated)

- **Chunks in the refinement (§6.1).** `prfn_struct (unionₛ _ 𝔅l) := list (list fbyte) * psum …`;
  `prfn_union i rc r`; `lty_rfn`/`pctx_rfn` of `UnionFieldLty`/`PUnion` take `rc := x.1` (the
  chunks of the union value when it is unfolded); `prfn_den`/`prfn_wit` give `(rc, ponly i _)`.
- **`union_merge` (§6.3).** `union_merge_at chs rc o fb` (chunk-wise overlay of `fb` at offset
  `o`, typing/bytes_layout.v) and `union_merge UL 𝔄l rc i fb`; `union_merge_fchunks`,
  `union_merge_fchunks_self`. `union_merge` is `Global Opaque`: conversion would otherwise
  compute the union layout (an example's `tyapply` did not terminate).
- **`prfn_den_b` at a union** is `(union_merge rc i (field slice), ponly i _)`
  (`prfn_den_bs_union`, via the offset/size `psum_osz` of the active field).
- **The rest (§6.2).** `urest_ok UL 𝔅l i rc b1 b2 := ∀ fb, length fb = size_i →
  union_merge UL 𝔅l rc i fb = union_fchunks UL 𝔅l (b1 ++ fb ++ b2)` (pure), in `union_rest`
  (owned node, now with `rc`) and in `union_bnode`. Established at R2/R1 from the chunks of the
  value (`union_syn_val_chunks`, `bytes_frz_union_chunks`, `urest_ok_ubytes`); used by the lender
  fold-back and `ltype_bown_obs` (union case).
- **Statements.** R3 (`type_fold_vplace/oplace_union_instr`): `∀ z fb, entry i = Some z →
  syn_fbytes_ok z fb → is_Some (syn_val (union_merge rc i fb, ponly i (Some z))) → post (…
  (union_merge rc i fb, ponly i (Some z)) …)` with `rc = (pctx_get K x).1` and
  `syn_fbytes_ok z fb := ∃ R, reg_wf R ∧ syn_fbytes R z fb`. R4: `∀ bs, length bs = size_i →
  … (union_merge rc i (inr <$> bs), pnone)`. U-6: as R3 with the written value (deviation from
  §6.3: `syn_fbytes_ok b fb` instead of the canonical encoding, the same form as R3; still a
  NoCell field).

### 13.2 Remaining for S2

- **B9 (§6.4): `tctx_drop_vplace_uniq_b`** (partial resolution with an unfolded union, `∀ bπ,
  lty_bok … bπ → future = prfn_den_b (lty_rfn …) bπ π → post`) and the general forms of the
  resolutions that S1 put under `lty_nounion` (§12.5). Finding: the byte state of a blocked
  leaf is not pinned to its `PlaceGhostB` by `blocked_owned_b` (it has only the `pbrel`
  observation, the dependency and the length), so the pin of §6.4 needs either a conjunct
  `⌜∀ π, bπ π = PlaceGhostB …⌝` in the blocked leaves (their four producers already pass it) or
  an observation; to decide when B9 is implemented.
- `get_a_mut_type` (§7 example 4) needs B9; the nested-struct example; the interface manifest
  (`union_merge`, `urest_ok`, `syn_fbytes_ok`).

### 13.3 Decision needed for B9 (stopped here)

§6.4 assumes that `lty_bok` can pin the byte state of a blocked leaf to its (normalized)
`PlaceGhostB`. In the code the blocked leaves (`blocked_owned_b`, `rblk_owned_b`) carry only
`⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩`, `place_rfn_bdep lr bπ` and the pure length; nothing
says `bπ = PlaceGhostB x₀ ζi`. Without a pin, `get_a_mut`'s spec cannot state the final chunks
through `uniq_bor_fbytes r`. (The union rests need no pin: with §6.1 the chunks outside the field
come from `rc`, not from the byte state.)

- **(a) (rec)** Pin the blocked leaves: `blocked_owned_b`/`rblk_owned_b` gain
  `⌜∀ π, bπ π = place_rfn_bytes lr π⌝` (for `lr = PlaceProph x₀ vπ bπ₀`, `bπ₀`; their four
  producers already pass the normalized `PlaceGhostB`, §5 item 2). Then a pure
  `prfn_bpin r bπ` (at each blocked leaf, the slice of `bπ` is the leaf's byte prophecy),
  derived from `ltype_bown` by induction (as `ltype_bown_obs`), and
  `tctx_drop_vplace_uniq_b : ∀ bπ, prfn_bpin (lty_rfn …) bπ → uniq_bor_future x.1 π =
  prfn_den_b (lty_rfn …) bπ π → post` without `lty_nounion` (and the same general form for
  `type_giveup_vplace_uniq_instr` and `lty_res_uniq_cpd`). Internal change plus 1–3 new rule
  statements; about 1 day.
- (b) No pin in the leaves; an observation `⟨π, bπ π = …⟩` produced where the reborrow is created
  and threaded through `ltype_bown_obs` and the closers. More invasive.
- (c) Only a special rule for a union whose field is a blocked leaf (the `get_a_mut` shape).
  Smallest, but not general (nested structs need (a) anyway).

### 13.4 B9 with option (a) (chosen 2026-11-16): implementation plan

1. `place_rfn_bpin lr bπ := match lr with PlaceProph _ _ fb => ∀ π, bπ π = fb π | PlaceIn _ => True end`
   (lstate.v); a conjunct `⌜place_rfn_bpin lr bπ⌝` in `blocked_owned_b` (uniq_util.v:794) and
   `rblk_owned_b` (ltype.v:660), before the `[†α]` wand. The four producers (place_puniq.v:730,
   1571; place_two_phase.v:144, 441) pass `PlaceGhostB y ζi` for `PlaceGhost y ζi`: the pin is
   `reflexivity`.
2. The pin is over the *place type*, not the refinement (an unblocked `OfTy` leaf may carry a
   `PlaceProph` refinement whose bytes are not its `fb`): `lty_bpins lt r bs π` (bown_obs.v), a
   fixpoint on `lt` — `Blocked`/`RsvBlocked`: the leaf pin on `bs`; `GStructLty`: the fields at
   `fslice (struct_goffsets …)`; `SumLty`: the payload at `enum_offset`; `UnionFieldLty`: the field at
   `union_offset`; `OpenedLty`: transparent; pointer nodes and slice-place nodes: `True`.
3. Deriving it from `ltype_bown` needs the children's lengths: a node writes each child's bytes at
   its offset (`fill_fields`), so an over-long sibling could cover a blocked leaf's range.
   Either the pure `ltype_bown_len` of §5 item 3 (sized children, by induction, +150) giving a
   pure `ltype_bown ⊢ ⌜∀ π, lty_bpins lt r (bπ π) π⌝`, or the lengths inside the observation
   (`pbrel_slength` of the children's `ltype_bown_obs`). The pure form is preferred (it is what
   (a) asks for); it also makes the slice laws of the fold-backs unconditional.
4. `tctx_drop_vplace_uniq_b : … lty_nblkref lt = true → lty_blk_plain lt →
   tctx_incl … (λ post '-[x], λ mask π, ∀ bs, lty_bpins lt r bs π →
   uniq_bor_future x.1 π = prfn_den_bs r bs π → post -[] mask π)` with
   `r := lty_rfn lt (uniq_bor_current x.1) x.2 []`: the proof of `tctx_drop_vplace_uniq`
   pre-resolves to `λ π, prfn_den_b r (λ π, (wπ π).2.1) π` instead of `prfn_den r` (its
   dependency from `prfn_bdep` and `lty_blk_plain_dep`), and gets the pin from the contents of
   the body (the pure pin of step 3, stored with the contents or re-derived from the node).
   The same for `type_giveup_vplace_uniq_instr` and `lty_res_uniq_cpd`/`vroot_res_uniq_cpd`;
   the `lty_nounion` forms stay as corollaries (`prfn_den_b_nounion`).
5. `get_a_mut_type`: R2 at the whole referent, reborrow at `PUniq α (PUnion … PHole)`, then
   `tctx_drop_vplace_uniq_b` with `UnionFieldLty … (Blocked u32t α)`; its pin gives the field
   slice `= PlaceGhostB r`, so `future u = (union_merge cs₀ 0 (PlaceGhostB r π), ponly 0 (Some
   (future r)))`, with `PlaceGhostB r π = uniq_bor_fbytes r π` up to `bfit` (equal when the
   final bytes have the field's size, `pbrel_length`).

### 13.5 B9 implemented (2026-11-16)

Following §13.4, with one deviation in item 2 (the pins are over the refinement, not the place
type):

- **The leaf pin.** `place_rfn_bpin lr bπ` (typing/lstate.v; `∀ π, bπ π = fb π` for
  `PlaceProph _ _ fb`) is a conjunct of `blocked_owned_b` (typing/uniq_util.v) and `rblk_owned_b`
  (typing/ltype.v). The four producers pass `PlaceGhostB y ζi` (`place_ghost_bpin`). The unused
  `blocked_owned_b_intro` is deleted.
- **The pins of a byte state** (deviation). `prfn_bpins r bs π` (typing/bytes_layout.v) is a
  fixpoint over the syntactic type, like `prfn_den_bs`: at each prophetic leaf (`PlaceProph x₀ f fb`)
  of `r` outside the pointees, the slice of `bs` at the leaf is `fb π`; children at the offsets of
  `prfn_den_bs` (`psum_all_offset`, `pall_offset`); slices of sized elements elementwise; a struct with
  an unsized tail and the pointer nodes have no pins. It needs no place type: in a node, the
  unblocked leaves are at their current values (`lty_rok`, a premise of every closer), so the
  prophetic leaves *are* the blocked leaves. A pin over `(lty_pat lt, r)` was considered and
  rejected: the pattern of an array viewed as a slice (`AsSliceLty`, `PatStruct [p]` at an
  `arrayₛ`, which is a `gstructₛ`) is ambiguous with that of a struct, and the closers take any
  pattern. A pin over the place type (§13.4 item 2) cannot be stored in the body (`cpd_body` is
  generic in the node).
- **Lengths and pins of a node** (typing/bown_obs.v, section `bown_pins`): `ltype_bown_pin_gen` —
  under `lty_bok k lt` (`k ≠ UNone`) and `lty_rok lt p r`, `ltype_bown … ⊢ ⌜∀ π, prfn_blen r (bπ π) ∧
  prfn_bpins r (bπ π) π⌝`, where `prfn_blen` is the pure length (§5 item 3: the size of a sized type,
  `length es * size` for a slice of sized elements). The node laws are in typing/pbrel_nodes.v
  (`prfn_bpins_struct_fill`, `_sum_fill`, `_union_fill`, `_slice_concat`, `_slice_app`,
  `_asslice`; `fslice_struct_fill` is now shared with `prfn_den_bs_struct_fill`).
- **Stored in the body.** `cpd_body` carries `prfn_bok r bπ := prfn_bdep r bπ ∧ ∀ π, prfn_bpins r (bπ π) π`
  instead of `prfn_bdep r bπ`. The producers get it from `ltype_bown_obs_keep` (which now returns
  `prfn_bok`), or, at constant bytes, from `prfn_bok_const`/`prfn_bok_in`;
  `cpd_unfold_uniq(_gen)` gain the premise `∀ bs π, prfn_bpins r bs π` (by computation at their
  callers).
- **The rules.**
  - `tctx_drop_vplace_uniq_b` (typing/place_resolve.v): no `lty_nounion`;
    `∀ bs, prfn_bpins r bs π → uniq_bor_future x.1 π = prfn_den_bs r bs π → post`, with
    `r = lty_rfn lt (uniq_bor_current x.1) x.2 []`. The controller is pre-resolved to
    `prfn_den_b r` of the body's bytes; its dependency is `prfn_den_b_dep` (from
    `prfn_den_bs_den_eq`: the denotation at a byte state depends on the prophecies only through
    `prfn_den`).
  - `type_giveup_vplace_uniq_b_instr`, `lty_res_uniq_cpd_b`, `vroot_res_uniq_cpd_b`
    (typing/place_res_rslv.v; the learnt fact `∃ bs, prfn_bpins r bs π ∧ … = prfn_den_bs r bs π`);
    `uniq_res_cpd`/`uniq_nval_res_cpd` lose `lty_nounion`.
  - The `lty_nounion` forms keep their names and statements, as corollaries
    (`prfn_den_bs_nounion`; `vroot_res_impl` is new). `lty_rslv_uniq_blk` (a nested borrow in an
    owned place) keeps `lty_nounion`.

**S2 complete** (2026-11-16): merged into `memory-model` (`47ee419`); clean `make clean && make -j8`
in 2000 s.

## 14. Next: S3 (C1) and S4 (C2) — not started

S3 and S4 are not started. The design is §3 (C1) and §4 (C2); the decisions C-1 (a), C-2 (a)
(`uothers_nocell`), C-3 (a), C-4 (a) stand. Suggested order for S3, each step ending with a
`make` of the touched files:
1. lang/fvalue.v: `FVUnion fcs ces` (§3.1), `fv_lift`, `fv_cells`; the constructor `frepr_union`
   (§3.2) and the laws (`frepr_mono`, `frepr_length`, `frepr_restrict`, the inversions of
   `frepr_lift`/`frepr_never`, `frepr_union_plain`, `fv_nocells_lift` with an `frepr` hypothesis),
   `fv_sub_ufield`. Then the about 21 inductions/inversions on `frepr` and `FValue` in gcont.v,
   gmb_cells.v, pbrel.v, bytes_layout.v and syn_type.v (grep `frepr_ind`, `inversion … frepr`).
2. typing/gcont.v, prophecy/syn_type.v: the union cases of `gcells`, `mcells`, `gcells_disj`,
   `gcells_cell_in`, `frepr_union` (the registry merge, gcont.v:421).
3. typing/gmb_cells.v: `gopen_rec`'s union case through `gopen_fields` over the cell-entry fields;
   the closer by the coverage of the layout (`decode_used`).
4. prophecy/syn_type.v: `syn_fval`'s union case (`ucell_entries`, `union_fok`), `syn_nocell
   (unionₛ _ 𝔄l) := forallb syn_nocell 𝔄l`, `union_meta`'s cell region (C-3 (a)),
   `syn_fval_nocell`, `syn_fval_val`; `union_nocell` becomes conditional (typing/union.v).
5. prophecy/pbrel.v: the union case of `pbrel` relaxed (§2.2) and `pbrel_repr`'s union case.
6. tests in typing/gmb_cells_tests.v (a typed move of a union with a cell entry).

## 15. Implementation status of S3 (C1), 2026-11-16 (branch `union-cells`)

### 15.1 Done

- **Fancy values** (lang/fvalue.v). `FVUnion fcs ces` (§3.1); `fv_lift (VUnion cs) = FVUnion
  (map (map inr) cs) []`; `fv_cells` of the cell entries; `fchunks` (moved here from
  syn_type.v) and `fchunks_plain`; `fv_unlift` (the inverse of `fv_lift`, `fv_unlift_lift`,
  `fv_unlift_Some`).
- **`frepr_union`** (§3.2): the cell entries `ces` with their fields `ufs`
  (`Forall2 (λ e f, fs !! e.1 = Some f) ces ufs`), `NoDup ces.*1`, `fields_disjoint ufs`, each
  entry with cells and covered by the chunks, represented at its field slice, plain bytes
  outside `ufs`, at `FVUnion (fchunks chs fbs) ces`. `frepr_union_inv` puts the `frepr_plain`
  case of a union into this form. The `frepr` laws (`frepr_length`, `frepr_mono`,
  `frepr_plain_of_nocells`, `frepr_lift`, `frepr_vread`, `frepr_cells_in`, `frepr_restrict`)
  have the case. **`fv_nocells_lift` takes an `frepr` hypothesis** (C-1 (a)). `fv_sub` has no
  union case (U-9 goes through `bytes_frz_union_field`, see below).
- **The registry** (typing/gcont.v): `gcells`/`mcells` union cases (`gcells_union`,
  `mcells_union`), `gcells_mcells`, `gcells_cell_in`, `gcells_union_field` (the cells of a
  field that is a cell entry or cell-free). The registry merge lemma `frepr_union` of gcont.v
  is renamed `frepr_merge` (the name is now the constructor).
- **Typed moves** (typing/gmb_cells.v). `gopen_rec`'s union case: `gopen_fields` over the
  cell-entry fields; the closer by the coverage of the layout (`decode_used`). Deviation: the
  deep opening states that **the opened bytes keep the plain bytes** (`fb_agree fbs bs`, a new
  conjunct of `gopen_stmt` and of `gopen_fields`), which is needed to show that the fancy
  chunks are unchanged by the move (`fchunks chs (fb_mix fbs bs') = fchunks chs fbs`).
- **The syntactic type** (prophecy/syn_type.v). `syn_fval (unionₛ)` = `union_fval UL ms x.1
  (entries)`, with the entries given by their fancy values (`None` for a `None` entry):
  `ucell_entries` (the `Some` entries with cells, by index), `union_fok` (the shape, each
  cell-free `Some` entry by `fv_unlift` and `ufield_okb` on the erased chunks and apart from the
  cell entries' fields, the labels of the chunks in the cell entries' fields
  (`ulabels_okb`), the cell entries' fields pairwise disjoint). Deviation from §3.4: the
  entries carry only their fancy values; a cell-free entry is checked through `fv_unlift`
  (instead of `syn_val`), so that a represented field always folds back
  (`union_frepr_ponly`). Laws: `syn_fval_nocell`, `syn_fval_val`, `syn_abstract_fval_eq`,
  `syn_fval_cells_plain`, `syn_fval_union_uall` (a union value whose valid entries have
  cell-free types). `syn_nocell (unionₛ _ 𝔄l) := forallb syn_nocell 𝔄l`; `union_meta`
  has the cell region of C-3 (a). Pure lemmas of the fancy layer: `union_frepr_chunks`,
  `union_frepr_field`, `union_frepr_plain`, `union_frepr_entries`, `union_frepr_unfold` (under
  `uothers_nocell`), `union_frepr_nocells` (under `uall_nocell`), `union_frepr_ponly`.
- **`pbrel`'s union case** relaxed (§2.2): the length, plain bytes outside the fields of the
  `Some` entries of types with cells (`ucfields`), the chunks, the entries. `pbrel_repr`'s
  union case goes through the lemmas above. `pbrel_union_fill` (typing/pbrel_nodes.v) takes
  `syn_sized` of the field instead of `syn_nocell`.
- **`union_nocell`** (typing/union.v) is `NoCellL 𝔄l → NoCell (unionₛ UL 𝔄l)`; `ucons_copy`
  and `syn_bincl_union_map` adapted.
- **The byte lemmas of the place layer, through `gcont`** (§4, done here because the
  unconditional `union_nocell` is gone): `cbytes_union_unfold` (under `uothers_nocell i x`),
  `cbytes_union_moved_unfold` (under `uall_nocell x`), `bytes_frz_union_field_rest`/
  `bytes_frz_union_field` (no condition: a field of a valid entry, with the way back),
  `bytes_frz_union_split_exact(')` (under `uothers_nocell`), `bytes_grd_union` (no condition;
  only the field's guard, the rest guard was unused and `bytes_frz_union` is deleted),
  `ty_fval_union_ponly_eq` (no condition).
- **Statement changes (C-2 (a))**: R2 (`type_unfold_vplace/oplace_union_instr`) gains the spec
  precondition `uothers_nocell i (pctx_get K x)`; R1 (`type_unfold_vplace/oplace_union_moved_instr`)
  `uall_nocell (pctx_get K x)`; U-6 (`type_write_union_field(_oplace)_instr`) `uothers_nocell i
  (pctx_get K x)`. R1's conversion is a `vplace_conv_pre` (new: `vplace_conv` with a
  precondition on the value of the hole; `type_change_vplace_pre_instr`, of which
  `type_change_vplace_instr` is now a corollary). Examples discharge the preconditions by
  `uothers_nocell_of_l`/`uall_nocell_of_l`.

### 15.2 Left for S4 (done, §16)

R3, U-9, `bytes_frz_union_fold_exact`, `cbytes_union_fold`, `lty_wfg_unfold_union` and
`lty_uknode` kept `NoCell (𝔄l !!ₗ i)` in S3. A WP-level test of a typed move of a union with a
cell entry in typing/gmb_cells_tests.v (§14 item 6) was not written: the typed move is exercised
by `cell_union_type` (§16).

S3 merged into `memory-model` (`6fd8cac`); clean `make clean && make -j8` in 2007 s.

## 16. Implementation status of S4 (C2), 2026-11-16 (branch `union-cells`)

- **No `NoCell` of the field** in R2 (`type_unfold_vplace/oplace_union_instr`), R3
  (`type_fold_vplace/oplace_union_instr`), U-9 (`tctx_unfold_vplace_shr_union`,
  `type_unfold_vplace_shr_union_instr`), `lty_wfg_unfold_union` and the lender fold-back
  (`lty_uknode` at `UIn`/`URoot` is `True` for a union node). `cbytes_union_fold` and
  `bytes_frz_union_fold_exact` go through `union_frepr_ponly`. U-6 keeps `NoCell` of the written
  field.
- **Deviation (R3):** the folded value's condition is `is_Some (syn_fval …)` instead of
  `is_Some (syn_val …)` (a union value with a cell entry has no MiniRust value); for a cell-free
  field the two agree (`syn_fval_union_uall`). U-6 keeps `is_Some (syn_val …)` (its field has no
  cells), R4 too.
- **Examples** (typing/examples/union_cells.v): `cell_union_type` (§7 example 1: R1, a typed store
  of a cell, R3 with the cell entry, a typed move of the whole union, R2, a move of the cell out,
  R4), `shr_cell_type` (example 2: U-9 at a cell field, `type_share_place_instr` below the shared
  reference, then `type_pcell_borrow_instr`), `maybe_uninit_type` (example 3). The spec
  preconditions of R1 (`uall_nocell`) and R2 (`uothers_nocell`) are discharged from the fn specs
  (`u.2 -!! a = None`) and by `uothers_nocell_ponly`.
- `pbrel_union_fill` takes `syn_sized` of the field (S3).

Remaining gaps: §11 (several valid entries with cells, `MkUnion` and union subtyping with
cells, unions below pointer nodes inside a borrowed region, transmutes).

Note (2026-11-20): unions below the pointee of a box inside a region are now allowed (the box
node reads its pointee at the kid of the region's byte tree); the restriction remains below
nested and resolved unique borrows and in the tails of structs with an unsized tail. See
box-bytes.md §12.1.
