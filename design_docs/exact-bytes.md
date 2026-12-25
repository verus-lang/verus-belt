# Exact bytes in box values and union chunks

Status: **design only** (2026-11-26), on branch `exact-bytes-design`, written against
`share/shrblocked-gaps` at `9dfab5a`. No `.v` file was changed and nothing was built. File:line
citations are for that commit, with paths relative to `src/lambda_verus/typing/` unless stated
otherwise. Claims marked *(expected)* were not checked in Coq.

User request (verbatim): "I want the bytes to be exact. When a write is done, the bytes should
be updated immediately. (This will complicate the spec for writing slightly, since we may have
to update the bytes on some Box/union in the path to the target place, but that's ok.) (for
Blocked places, the bytes might be prophecies, or might just be missing)."

Background: `box-bytes.md` (§4.1, decision X-2, and the implementation notes §12–§15),
`unions.md` (§5.2, convention U-5), `union-cells-and-byte-prophecies.md` (§2.3, why option (d)
failed; §6, the chunks in the refinement), `union-followups.md` (§2, the byte tree),
`shrblocked-lty.md` (§8.7, §9.4–§9.10).

## 0. Summary

- **The invariant.** In every place, the bytes `bs` of an unfolded box value `((l, bs), v)`
  and the chunks `cs` of an unfolded union value `(cs, os)` are the current fancy bytes of
  memory, at every position that is not inside a `Blocked`/`RsvBlocked` leaf. Inside such a
  leaf the current value holds the bytes of the time of the borrow (they are "missing": nothing
  depends on them), and the **denotation** (`prfn_den`, hence every prophecy, future and
  resolution) holds the leaf's **byte prophecy** there (`PlaceGhostB`, already in the
  refinement). Moved-out leaves keep the fancy bytes of the moved value (memory does not
  change on a move). Shared-blocked regions are frozen, so they are exact; cells keep their
  labels, which a write through a shared reference does not change.
- **Why X-2 (b)'s objections do not hold any more.**
  - "Box nodes pin their region's bytes, which fails at blocked leaves and at moved-out
    leaves": the pin is an equation with the *denotation* of the bytes,
    `∀ π, bt_bytes (tπ' π) = prfn_breg r' bs π`, where `prfn_breg` puts the byte prophecy of
    each blocked leaf of `r'` into `bs`. The byte tree already has exactly these bytes at the
    blocked leaves (`blocked_owned_b`, uniq_util.v:635, and `rblk_owned_b`, ltype.v:812, pin them). Moved-out leaves have a
    witness in the tree (`moved_bleaf`, ltype.v:1110), which the pin chooses as the moved
    value's bytes. One conflict remains (R1's junk value, §2.4, flag F1); it needs a small
    change of `moved_bleaf`.
  - "Closers that close at a new context refinement": the context refinement `pctx_rfn K x`
    reads the bytes from `x` (lpath.v:871, 877). So the only new thing a closer needs is the
    new hole bytes `fb`, as an **argument** supplied by the rule, which knows them before it
    calls the closer: a store knows what it writes, a memcpy what it copies, an unblock what
    the inheritance gave back. The closer then closes at `pctx_rfn K (pctx_bset K x 0 fb)`.
    The two reasons why option (d) failed (union-cells §2.3) were: the bytes are not in the
    inputs of `lty_rfn` (they now are, in `x`), and the refinement is fixed before the new
    bytes exist (the bytes are now fixed by the caller, before the closer runs). **The real
    cost is elsewhere**: to re-pin a box node after the update, the accessor must expose the
    bytes of the region of the box, so `pctx_gacc`, the root accessors and the conversions
    (`vplace_conv`) move to the byte-tree interpretation (§4).
- **The write spec.** A new path function `pctx_bset K x o fb` writes the bytes `fb` at
  offset `o` of the hole into the box and the unions above the hole, up to the nearest pointer
  (§3.1). Writes, memcpys, the union field write, R4 and the Blocked unblocks get it in their
  post. A write of a cell-free value is exact (`syn_cfbytes b`); a write of a value with cells
  quantifies the labels (`∀ fb, syn_vfbytes_ok b fb`). Moves, borrows, shares, two-phase
  reservations, open/close and every fold/unfold do not change memory, so their statements
  do not change (or become exact: the box folds and R3 lose their `∀ fb`).
- **What gets simpler.** `prfn_den` becomes the true denotation of every place
  (`prfn_den_bt r t π = prfn_den r π` at the tree of the place, without `prfn_bfree`). So:
  - the `lty_bfree`/`prfn_bfree`/`lty_nounion`/`prfn_nounion` premises and predicates go;
  - `≈ᵦ` (`beq`, `bx_erase`, `syn_bx_erase`, `syn_nobox`), the `_beq` variants and the `_b`
    resolution forms go (the `=` forms replace them);
  - `prfn_sval` is an equation at boxes and unions (relational only in the depths and the
    index of nested unique borrows), and `prfn_sden` and `box_refold` go;
  - the box folds, the root folds, `pctx_meq`'s box case and R3 become exact.
  - The ShrBlocked gaps whose obstacle is the spec value close on the spec side: the box/union
    exclusions of exactly shareable places (§9.8 and the exact share rules), views of compound
    places with boxes and unions (the refinement is the value; the view construction of a box
    node is still to write), and the value change of a box fold under `ShrBlocked` (§9.10 S5;
    the obstacle "lazy view shifts inside the inheritance" remains).
- **Shape changes** (need approval, §3.4): the post of `type_write_place_instr`,
  `type_write_proj_instr`, the two memcpy rules, `type_write_union_field_instr`, R4
  (`type_fold_{v,o}place_union_moved_instr`); the relation of the Blocked unblocks
  (`unblock_tctx_oplace`, `unblock_tctx_vplace_deep`, `unblock_tctx_oplace_deep`,
  `unblock_tctx_oplace_res`); the posts of the folds (exact instead of `∀ fb`); the meaning of
  `prfn_den` at boxes and unions; deleted rules (the `_b` and `_beq` forms).
- **Cost.** Six stages, about +2,600/−1,700 lines, **15–19 working days**, plus an optional
  seventh stage (collapse the byte trees back to byte lists, 3–5 days). The high-risk parts
  are the pins in the nodes (S2) and the byte-tree accessor (S3).

## 1. Current state

### 1.1 Where the stale bytes live

**Spec values.** A box value is `((l, bs), v)` (prophecy/syn_type.v:69, 148, 188); a union
value is `(cs, os)` with chunks `cs` (syn_type.v:147, 186).

**Refinements** (lstate.v):
- `prfn_struct (boxₛ 𝔅) = thin_ptr * list fbyte * prfn 𝔅`, "the bytes of the pointee when the box
  was unfolded (they are not updated by the writes below the box)" (lstate.v:178–181);
  `prfn_struct (unionₛ _ 𝔅l) = list (list fbyte) * psum …`, "its chunks when it was unfolded"
  (lstate.v:184–187).
- `prfn_wit` (lstate.v:236–247) and `prfn_den` (lstate.v:266–283) copy them:
  `prfn_den (inr (l', bs, r')) = λ π, ((l', bs), prfn_den r' π)`;
  `prfn_den (inr s) = λ π, (s.1, psum_ponly …)` at a union. The comment at lstate.v:272–279
  says `prfn_den` agrees with the body's denotation only on `prfn_bfree` refinements.
- `prfn_rsv` box/union cases (lstate.v:353, 361).

**Place layer** (lpath.v):
- `lty_rfn (OwnPtrLty _ lt) x = inr (x.1.1, x.1.2, …)` (lpath.v:129); `lty_rfn
  (UnionFieldLty _ _ i lt) x = prfn_union i x.1 …` (lpath.v:149–153).
- `pctx_rfn` at `POwn` and `PUnion` take the bytes and chunks from `x` (lpath.v:871, 877–881).
- `pctx_get` (lpath.v:558, 567); `pctx_set (POwn _ K) x y = (x.1, pctx_set K x.2 y)` keeps the
  bytes (lpath.v:576); `pctx_set (PUnion …) = union_put i x (…)` (lpath.v:585), and
  `union_put i x y = (x.1, pset x.2 i (Some y))` keeps the chunks and the other entries
  (union.v:288–290).
- `lty_vrfn`/`pctx_vrfn` at a root box (lpath.v:3524–3548).

**Semantics** (ltype.v):
- `own_node` ignores the bytes of `inr (l', _, r')` (ltype.v:1361–1369); so does `own_bnode`
  (ltype.v:1522–1529), `vroot_own` (pctx_acc.v:1491–1501) and `lty_vown`'s box case
  (ltype.v:2470–2472).
- `union_node`/`union_bnode` pin only the *rest* against the chunks, for any field bytes
  (`urest_ok … := ∀ fb, length fb = … → union_merge rc i fb = union_fchunks (b1 ++ fb ++ b2)`,
  ltype.v:1144–1146, 1423–1433, 1617–1628).
- `moved_bleaf`'s witness is any fancy bytes related to the junk value by `pbrel`, not memory
  (ltype.v:1104–1115; `moved_wit`, ltype.v:1108).

**Byte trees** (bytes_layout.v, since box-bytes.md S1/S4):
- `prfn_den_bt` reads the current bytes of a box from the kid of the tree, ignoring the stale
  ones (bytes_layout.v:1684–1690: "the bytes of the refinement are those of when the box was
  unfolded; the current ones are in the tree"), and the field of a union from the tree slice
  merged into the stale chunks (bytes_layout.v:1695–1701).
- `prfn_bpins_t` (1809), `prfn_bok` (1845), `bt_agree` (1983), the bodies at trees
  (`cpd_body`, uniq_util.v:916; `cpd_state`, ltype.v:1731).

**Folds** refresh by quantification (`∀ fb, syn_vfbytes_ok … fb → …`):
`tctx_oplace_to_own` (place_own.v:76–78), `tctx_fold_oplace_own` (place_own.v:231–234),
`proj_own_fold` (place_proj.v:228–233), `ghost_fold_vplace_own_any`/`type_fold_vplace_own_any_instr`
(place_proj_cases.v:833, 851), `tctx_oplace_ofty_to_slice`/`tctx_oplace_slice_to_ofty`
(place_root.v:35, 45), `tctx_oplace_slice_to_own` (slice_own_place.v:98),
`tctx_vplace_fold_own` (vplace.v:183), the relation `box_refold` (place_own.v:41) and its
conversions (place_proj_cases.v:786, place_puniq.v:659), `pctx_meq`'s box case
(place_proj.v:~1140). Unions: R3 `type_fold_{v,o}place_union_instr` (`∀ z fb`,
place_union.v:334–363), R4 (`∀ bs`, place_union.v:438–468), U-6
`type_write_union_field_instr` (`∀ fb`, place_union.v:481–489).

### 1.2 What exists only because of staleness

| item | where | why it exists |
|---|---|---|
| `prfn_bfree`, `prfn_den_bt_bfree` | bytes_layout.v:1865, 1913 | `prfn_den` ≠ body denotation at unfolded boxes/unions |
| `lty_bfree`, `ltys_bfree`, `lty_rfn_bfree` | ltype.v:4873–4894, lpath.v:1590 | premise of the `=` resolution corollaries and of the exact share/read rules |
| `prfn_nounion`/`lty_nounion`, `prfn_den_bt_beq`, `lty_rfn_nounion` | bytes_layout.v:2031, 2081; ltype.v:4912; lpath.v:1621 | the `≈ᵦ` variants |
| `beq`/`≈ᵦ`, `bx_erase`, `syn_bx_erase`, `syn_nobox`, `beq_nobox` | prophecy/syn_type.v:730–906 | equality up to the stale bytes |
| `_beq` rules: `ghost_giveup_vplace_uniq_beq`, `type_giveup_vplace_uniq_beq_instr`; `≈ᵦ` conclusions of `type_borrow_proj_root_instr`, `type_borrow_proj_instr` | place_res_rslv.v:941, 977; place_proj_rules.v:329–431 | resolution with unfolded boxes |
| `_b` forms: `tctx_drop_vplace_uniq_b`, `lty_res_uniq_cpd_b`, `vroot_res_uniq_cpd_b`, `type_giveup_vplace_uniq_b_instr` | place_resolve.v:160; place_res_rslv.v:524, 636, 920 | resolution reads the bytes from a tree |
| `lty_bfree` premises: `tctx_drop_vplace_uniq`, `lty_res_uniq_cpd`, `vroot_res_uniq_cpd`, `type_giveup_vplace_uniq_instr` | place_resolve.v:239; place_res_rslv.v:550, 654, 960 | idem |
| exact share/read rules with `lty_bfree`: `lty_sleaf_shrblk`, `lty_sleaf_comp`, `lty_crleaf`/`lty_rleaf_shrblk`, `vcleaf_shrblk` | place_share.v:194, 204; place_res_ops.v:537, 584, 670 | "the shared value is the value of the place" |
| relational `prfn_sval` at boxes/unions, `prfn_sden`, `prfn_sval_den` | bytes_layout.v:2098–2263 | the shared value refreshes the stale bytes |
| `prfn_nu` false at boxes/unions | bytes_layout.v:2296 | idem (`lty_rfn_sval_exact`, lty_wf.v:1383) |
| `res_upers`'s premise `⌜prfn_bfree r'⌝ →` | ltype.v:1538–1550 | the observation is at `prfn_den` |
| `lty_shrinb false` excluding boxes/unions (exactly shareable places; §9.8 referents; `lty_vcl`) | lty_wf.v:110–140 | exact share = value of the place |
| `box_refold`, the `∀ fb` of the folds, R3's `∀ fb` | §1.1 | the fold refreshes |

## 2. The new invariant

### 2.1 Statement

For every place `p ◁ₗ lt` at value `x` and blocking map `ζm`, and every box node `inr (l', bs,
r')` and union node `inr (rc, s)` of its refinement `lty_rfn lt x ζm q`:

- **(I1)** `bs` is the fancy bytes of the pointee region of the box, and `rc` the chunks of the
  union's bytes, *at every position outside the prophetic leaves of `r'`* (the `Blocked` and
  `RsvBlocked` leaves, whose refinement is `PlaceGhost`);
- **(I2)** the denotation of the region is `prfn_breg r' bs`: `bs` with the slice of each
  prophetic leaf replaced by its byte prophecy. This is what the byte tree of the region holds
  (`bt_bytes`), so `prfn_den_bt r t = prfn_den r` at the tree of the place.

"Fancy bytes of memory" is meant as today: byte-cells (labels) at the positions of cells, as
pinned by the registry (B8 (a)); for a moved-out leaf, the witness of §2.4.

### 2.2 Blocked and RsvBlocked regions (decision E-1)

Inside a blocked leaf the owner has no access to memory: the borrower may write. The current
value cannot know these bytes; the prophecy can.

- **(a) (rec) Missing in the current value, prophetic in the denotation.** `x` keeps at those
  positions the bytes of the time of the borrow (the borrow does not change `x`); nothing reads
  them. `prfn_den` and `prfn_den_bt` read the leaf's byte prophecy (`PlaceGhostB x₀ ζi`,
  lstate.v:163, normalized to the size of a sized type). The unblock writes the final bytes
  into `x` (§3.2.8). No borrow rule changes.
- (b) Partial bytes in the value: `~~(boxₛ 𝔄) = (thin_ptr * list (option fbyte)) * ~~𝔄`. Every
  folded box (`OfTy (own_ty …)`, all of them exact) would carry `Some <$> fb`; every box spec
  in every example changes. The `None`s would be set by every borrow rule (a new post). No
  gain over (a): nothing can be stated about the `None` positions either.
- (c) A canonical filler at the borrow (e.g. `inr Uninit`): every borrow rule's post changes,
  and the filler is a real byte, so the value would be misleading.

### 2.3 The denotation of the bytes of a region

New (bytes_layout.v, next to `prfn_den_bt`; the union case needs `union_merge`, so the box
and union cases of `prfn_den` move with it, or `prfn_den` is defined after it):

```coq
(** The bytes of the region of [r] (up to the next pointer) when [bs] are the bytes recorded
    for it: [bs], with the slice of each prophetic leaf (a blocked or reserved leaf) replaced
    by its byte prophecy. Pointers end the region (their bytes are those of [bs]). *)
Definition place_rfn_breg {𝔄} (lr: place_rfn 𝔄) (bs: list fbyte) : proph (list fbyte) :=
  match lr with PlaceIn _ => λ _, bs | PlaceProph _ _ fb => fb end.

Fixpoint prfn_breg {𝔄} : prfn 𝔄 → list fbyte → proph (list fbyte) :=
  match 𝔄 return prfn 𝔄 → list fbyte → proph (list fbyte) with
  | gstructₛ L u 𝔅l => λ r bs π, match r with
      | inl lr => place_rfn_breg lr bs π
      | inr rs => pfold_offset (λ X o r' acc,
          list_inserts o (prfn_breg (𝔄:=X) r' (list_slice o (rsize r') bs) π) acc)
          (struct_goffsets L u 𝔅l) rs bs
      end
  | enumₛ EL 𝔅l => (* the payload at [enum_offset] *) …
  | unionₛ UL 𝔅l => (* the field at [union_offset] *) …
  | sliceₛ 𝔅 => (* element [j] at [j * syn_bsize 𝔅] *) …
  | _ => λ r bs π, match r with inl lr => place_rfn_breg lr bs π | inr _ => bs end
  end.
```

`rsize r'` is the static size of a sized field and `mty_size (syn_vmty (prfn_wit r'))` at the
tail of a struct with an unsized tail (as `fslice_t`, bytes_layout.v:1666). The box and union
cases of `prfn_den`:

```coq
| boxₛ 𝔅 => … | inr (l', bs, r') => λ π, ((l', prfn_breg r' bs π), prfn_den r' π)
| unionₛ UL 𝔅l => … | inr (rc, s) => λ π,
    (union_merge_at (union_chs UL 𝔅l) rc (ufield_offset s)
       (prfn_breg (ufield_rfn s) (ufield_bytes UL 𝔅l rc s) π),
     psum_ponly (λ _ r', prfn_den r' π) s)
```

where `ufield_bytes UL 𝔅l rc s` is the slice of the field of `s` in the union bytes of `rc`.
For a refinement without prophetic leaf `prfn_breg r bs π = bs` (`prfn_breg_noproph`), so
`prfn_den (lty_rfn lt x ζm q) = vπ x` still holds for places without blocked leaves.

Laws (all pure, by induction like the `bt_slice` laws):
- `prfn_breg_length`: lengths are kept (the byte prophecies are normalized, `bfit`);
- `prfn_breg_plug`: for a context `K` without pointer step (`pctx_in_region K`, §3.1),
  `prfn_breg (pctx_rfn K y ζm q r) (list_inserts (pctx_hole_offset K y) fb bs) π =
   list_inserts (pctx_hole_offset K y) (prfn_breg r fb π) (prfn_breg (pctx_rfn K y ζm q r0) bs π)`;
- `prfn_den_bt_exact : prfn_bexact r t π → prfn_den_bt r t π = prfn_den r π`, where
  `prfn_bexact r t π` says that at every box node of `r` (at any depth) the kid's bytes are
  `prfn_breg r' bs π`, and at every union node the field slice of the tree is
  `prfn_breg r' (ufield_bytes …) π`; nested unique borrows recurse into the kid.

### 2.4 Moved-out leaves (decision E-2)

A move (`type_move_place_instr`, place_own.v:417; `type_memcpy_move_place_instr`,
place_memcpy.v:151) is a typed load: memory does not change; cells move out with the value,
so memory then holds the cells' contents where the fancy bytes had labels.

- **(a) (rec) The bytes of the moved value.** The value `x` keeps the old bytes, so the move
  rules do not change. The pin chooses the witness of `moved_bleaf` (ltype.v:1110) as the slice
  of `bs`, which at the move is the old exact bytes, so `moved_wit` (`pbrel` with the old
  value) holds.
  - **Conflict (flag F1).** R1 (`type_unfold_{v,o}place_union_moved_instr`, place_union.v:386,
    408) makes a field `Moved` at a *junk* value `w` over the existing chunks: the pinned
    witness (the chunk slice) need not satisfy `pbrel w`. Fix: `moved_bleaf` takes the body
    flag `o` and requires `moved_wit` only inside the body of a unique borrow (`o = true`),
    where `pbrel` is observed (`ltype_bown_obs`). R1 is only on owned paths
    (`PctxOwnedPath`), so inside bodies every moved leaf comes from a move, whose witness is
    the old bytes. *(expected: `ltype_bown_obs` is the only consumer of `moved_wit`.)*
- (b) Missing: `lty_rfn (Moved _) x = inl (PlaceProph x (λ _, vπ x) (λ _, syn_cfbytes x))`
  (a junk byte state), excluded from the pin like a blocked leaf. It changes the refinement
  of `Moved` (today `PlaceIn`, used by `moved_leaf`'s proofs and the plug laws).
- (c) Junk by quantification: the move rules get `∀ fb, length fb = … → post (pctx_bset …)`.
  It changes the two move rules for nothing: memory did not change.

### 2.5 Shared-blocked regions, cells

- **ShrBlocked**: the bytes are frozen (`shr_blocked_owned_b` keeps them, ltype.v:797), so
  (I1) holds with no rule involvement.
- **Cells**: the fancy bytes of a region have byte-cell labels at the positions of cells
  (`frepr`, lang/fvalue.v:182; `pbrel` at `pcellₛ` is `fbs = inl <$> cs`). A write to a cell's
  contents (through `&PCell`, `type_pcell_store_sc_instr`, pcell.v:815, or a permission) changes
  the instance's memory, not the parent's fancy bytes. So a cell write below a box does **not**
  change the box's bytes, in an owned place or a shared one. The labels themselves change only
  when a cell is created or removed at the place (value-level rules: `type_pcell_new_instr`,
  `type_pcell_from_own_instr`, `type_pcell_into_inner_instr`, pcell.v:430–592, which already
  quantify the new bytes), or when a value with cells is written (§3.2.1).
- **NoZCell**: zero-sized cells have no bytes; nothing changes.
- **Unions with cells** (C1): the chunks are fancy (labels at the cell entries). R2/R3/U-6
  keep the labels of the field; `ucanon_f`/`syn_cfbytes` (syn_type.v:3752, 3764) are the
  canonical bytes of `MkUnion` and of typed stores (§6.2).

### 2.6 The pins in the semantics

```coq
Definition own_node {𝔅} (m n: nat)
    (child: prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
    (r: prfn (boxₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
  match r with
  | inl _ => False
  | inr (l', bs, r') =>
      ptr_vcell l l' (prfn_pmeta r') ∗ ⌜oroot_ok l' (prfn_wit r')⌝ ∗ ⌜d ≠ 0%nat⌝ ∗
      ▷^m (oroot_fr n (prfn_wit r') l') ∗
      ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = prfn_breg r' bs π⌝ ∗ child r' tπ' (pred d) g tid l'
  end%I.
```

- `ltype_own_ogcp (OwnPtrLty n lt') (Owned m)` passes `ltype_obown o c true lt' (m + 1)` as
  `child` (today `ltype_own_ogcp …`, ltype.v:2266). `own_bnode` gets the same pin
  (ltype.v:1522). `ltype_own_bown` (ltype.v:2842) stays an equivalence.
- `union_node`/`union_bnode`: the field child at a tree with
  `∀ π, bt_bytes (tπ' π) = prfn_breg r' (ufield_bytes UL 𝔅l rc s) π`; the rest keeps
  `urest_ok`. So the chunks are pinned at the field too.
- `vroot_own (OwnPtrLty …)` (pctx_acc.v:1491) and `lty_vown`'s box case (`own_nval`,
  ltype.v:2470): the root pointee at a tree with the pin.
- `prfn_bok r tπ` (bytes_layout.v:1845) gets a third conjunct `∀ π, prfn_bexact r (tπ π) π`,
  so that the pinned state of a nested body (`cpd_state`, ltype.v:1731) gives exactness for the
  outer denotation at a `UniqLty` node.
- New lemma `ltype_bown_exact : ltype_obown o c v lt m p r tπ d g tid l ⊢ ⌜∀ π, prfn_bexact
  r (tπ π) π⌝`, by induction on `lt` (the pins at boxes and unions; `uniq_bnode` from
  `prfn_bok` of the nested state; leaves have no box).

## 3. The write spec

### 3.1 The path functions

```coq
(** The hole of [K] is in the region of the root of [K]: no pointer step. *)
Fixpoint pctx_in_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | POwn _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => false
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnion _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _
  | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K => pctx_in_region K
  end.

(** The offset of the hole in the region of the root of [K] (for [pctx_in_region K]). *)
Fixpoint pctx_hole_offset {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → nat := (* as [pctx_thin_ptr], lpath.v:806 *) …

(** [pctx_bset K x o fb]: the bytes [fb] at offset [o] of the hole written into the box and
    the unions above the hole, up to the nearest pointer above it; the values are unchanged. *)
Fixpoint pctx_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → nat → list fbyte → ~~𝔄 :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → nat → list fbyte → ~~𝔄 with
  | PHole => λ x _ _, x
  | GPField _ _ _ K _ => λ x o fb,
      papp (psepl x) (pctx_bset K (phd (psepr x)) o fb -:: ptl (psepr x))
  | POwn _ K => λ x o fb,
      ((x.1.1, if pctx_in_region K then list_inserts (pctx_hole_offset K x.2 + o) fb x.1.2 else x.1.2),
       pctx_bset K x.2 o fb)
  | PSum _ _ i w K => λ x o fb, pinj i (pctx_bset K (psum_proj_or i x w) o fb)
  | @PUnion _ 𝔄l UL _ i w K => λ x o fb,
      (if pctx_in_region K
       then union_bsplice UL 𝔄l (union_offset UL 𝔄l i + pctx_hole_offset K (union_get i x w) + o) fb x.1
       else x.1,
       (union_put i x (pctx_bset K (union_get i x w) o fb)).2)
  | PUniq _ K | PResUniq _ K => λ x o fb,
      uniq_bor_set_current x (pctx_bset K (uniq_bor_current x) o fb)
  | PShr _ _ => λ x _ _, x
  | PConcatL K _ px => λ xs o fb, pctx_bset K (take (px_len px) xs) o fb ++ drop (px_len px) xs
  | PConcatR _ K px => λ xs o fb, take (px_len px) xs ++ pctx_bset K (drop (px_len px) xs) o fb
  | PElem w K => λ xs o fb, pctx_bset K (hd w xs) o fb :: tail xs
  | PAsSlice n _ K => λ xs o fb, parray_set n xs (pctx_bset K (array_to_list xs) o fb)
  | POpened _ _ _ K => pctx_bset K
  end.

(** The bytes of the hole recorded in the nearest box or union above it, if any. *)
Fixpoint pctx_bget {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → option (list fbyte) := …

(** A write of the value [y] with the bytes [fb] at the hole. *)
Definition pctx_wset {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (y: ~~𝔅) (fb: list fbyte) : ~~𝔄 :=
  pctx_bset K (pctx_set K x y) 0 fb.
```

`union_bsplice UL 𝔄l o fb cs := union_fchunks UL 𝔄l (list_inserts o fb (union_fbytes UL 𝔄l cs))`
(the bytes outside the chunks are not kept by a union value; the enclosing box keeps them).
A box *inside* the hole is not touched (the box bytes of the hole value are the hole value's
own business). A box above a pointer step keeps its bytes (the pointer did not change).

Laws (pure, by induction on `K`): `pctx_get_bset` (`pctx_get K (pctx_bset K x o fb) =
pctx_get K x`), `pctx_bset_set` (commutes with `pctx_set`), `pctx_bset_bget` (`pctx_bget K x =
Some fb → pctx_bset K x 0 fb = x`), `pctx_bset_noreg` (identity for a `K` with no box/union in
the region of the hole, e.g. `PUniq κ PHole`: by computation), `pctx_in_bset`,
`pctx_vrfn_bset`/`lty_rfn_bset` (the refinement of `pctx_bset K x o fb` is `pctx_rfn K
(pctx_bset K x o fb)` of the old hole refinement: `lty_rfn_plug`, lpath.v:1368, is unchanged).
`lty_wf`, `pctx_ptrs`, `pctx_thin_ptr`, `pctx_kind` do not read bytes, so they are invariant.

### 3.2 The rules, one by one

Below, `syn_sbytes b fb := syn_vfbytes_ok b fb ∧ (fv_cells (syn_fval b) = [] → fb = syn_cfbytes
b)`: the fancy bytes a typed store of `b` writes (canonical if `b` has no cells).

1. **`type_write_place_instr`** (place_write.v:531). Today
   `Φ (pctx_get K x.1) π → post -[(f x.1 b, x.2)]`. New:
   `Φ (pctx_get K x.1) π → ∀ fb, syn_sbytes b fb → post -[(pctx_bset K' (f x.1 b) 0 fb, x.2)]`.
   `f` is `pctx_set K` for a same-type write and the strong-write function of `pctx_wty`
   otherwise; `K'` is the context of the written place (same path). The proof: the store
   (`wp_val_cells_store`, value_ctx.v:127) gives `bytes_own ty' l b`, i.e. some frozen bytes;
   for a cell-free value they are `syn_cfbytes b` (needs a strengthening of
   `wp_gtransit_store` to the bytes written, flag F3). The closer (§4) is called with `fb`.
   Corollary `type_write_place_nocell_instr` (decision E-4): `NoCell 𝔅'` and the exact post
   `post -[(pctx_wset' …(syn_cfbytes b) …, x.2)]`, no binder.
2. **`type_write_proj_instr`** (place_proj_rules.v:99): the same change through its projection
   context.
3. **memcpy** (place_memcpy.v:49, 151): the destination gets the copied bytes
   `fb`, with `syn_vfbytes_ok (pctx_get Ks xs.1) fb` and, when the source is in a byte-carrying
   region, `pctx_bget Ks xs.1 = Some fb'' → fb = fb''` (decision E-9). The source of the
   copy is unchanged; that of the move becomes `Moved` with its bytes (§2.4).
4. **The union field write U-6** (`type_write_union_field_instr`, place_union.v:481): the hole
   is the union leaf; the field bytes go to the union's chunks (already in the post) and to
   the box/unions above: `post -[(pctx_bset K (pctx_set K x.1 u') (union_offset UL 𝔄l i) fb,
   x.2)]` with `u' = (union_merge … i fb, ponly i (Some b))`. With E-4 the `∀ fb` becomes
   `syn_sbytes b fb` (the field is `NoCell`, so `fb = syn_cfbytes b`).
5. **Moves** (`type_move_place_instr`, `type_memcpy_move_place_instr`'s source,
   `type_move_vplace_opened_instr`, `type_memcpy_move_vplace_opened_instr`): unchanged
   (§2.4 (a)); the closer is called with the old bytes.
6. **Borrows** (`type_borrow_*`, shares, two-phase reservations, `gsp` lends): memory does not
   change; the statement is unchanged; the closer is called with the old bytes
   (`pctx_bget`), and the new blocked/shared leaf satisfies the pin by its own byte state.
   `gsp` values are zero-sized (`ghostₛ`), so even a write of one is `pctx_bset … []`.
7. **Activation of a reservation** (`unblock_tctx_{v,o}place_rsv_deep`,
   place_two_phase.v:537, 599: `RsvBlocked → Blocked`, `x' = x`): unchanged (both are
   prophetic leaves with the same byte prophecy).
8. **The Blocked unblocks**: the final bytes are written into the value.
   - `unblock_tctx_vplace_deep` (place_puniq.v:961). Today
     `x'.1 = pctx_set K x.1 (pctx_get K x'.1) ∧ x'.2 = x.2 ∧ vπ (pctx_get K x'.1) π =
     vplace_blk_fin K x π`. New first conjunct:
     `x'.1 = pctx_wset K x.1 (pctx_get K x'.1) (vplace_blk_finb K x π)`, with the new
     `vplace_blk_finb K x := PlaceGhostB (pctx_get K x.1) (blk_lookup x.2 (pctx_vpath K))`
     (vplace.v, next to `vplace_blk_fin`, vplace.v:97). The proof gets the final memory bytes
     from the inheritance (`owned_bytes_unblock` already returns the exact bytes and the joint
     equalizer of the leaf, ltype.v:6033) and closes with them; the observation `fb =
     PlaceGhostB … π` is the leaf's byte equalizer (flag F4).
   - The same for `unblock_tctx_oplace_deep` (place_puniq.v:1060), `unblock_tctx_oplace`
     (place_own.v:259; its relation is on `x.1.2`: `x'.1 = (bset of the root box)`), and
     `unblock_tctx_oplace_res` (place_res_ops.v:1023, the hole inside a resolved referent: its
     `pctx_bset` is on `K2` inside the referent value).
   - `unblock_tctx_vplace_uniq` (place_puniq.v:1701): the hole is the whole referent of a
     unique borrow (`pctx_uend K = Some κ`), so `pctx_bset K` is the identity in the region
     of the hole (`pctx_in_region (PUniq κ PHole) = false`); statement unchanged.
   - ShrBlocked unblocks (`unblock_tctx_vplace_shr_deep(_ofty)`, place_puniq.v:1829;
     `unblock_tctx_{o,v}place_{shr,comp}…`, place_share_comp.v:1918–2157): frozen memory,
     unchanged.
9. **Resolution**: no memory change. `tctx_drop_vplace_uniq`, `type_giveup_vplace_uniq_instr`,
   `lty_res_uniq_cpd`, `vroot_res_uniq_cpd` (place_resolve.v:239; place_res_rslv.v:550, 654,
   960) lose `lty_bfree lt` (weaker premise; same conclusion text, with the new `prfn_den`).
   Their proofs: the `_b` forms give a tree `t` with pins; with `ltype_bown_exact` they also
   give `prfn_bexact r t π`, and `prfn_den_bt_exact` concludes. `res_upers` (ltype.v:1538)
   loses `⌜prfn_bfree r'⌝ →`. `lty_rslv_uniq_blk` (place_puniq.v) is unchanged.
10. **Box fold/unfold.**
    - Unfold (`type_unfold_vplace_own_any_instr`, place_proj_cases.v:823;
      `tctx_own_to_oplace`, place_own.v:71; the slice/tail conversions): unchanged.
    - Folds: the folded value is `x` itself (`OfTy (own_ty n ty)` at `((l', bs), y)`, the
      pin gives `vbytes_frz ty l' y bs` when the pointee is `OfTy ty`). Every `∀ fb,
      syn_vfbytes_ok … → post (… fb …)` of §1.1 becomes `post -[x]` (or the place-value
      shape of the rule): `tctx_oplace_to_own`, `tctx_fold_oplace_own`, `proj_own_fold`,
      `ghost_fold_vplace_own_any`, `type_fold_vplace_own_any_instr`,
      `tctx_oplace_ofty_to_slice`, `tctx_oplace_slice_to_ofty`, `tctx_oplace_slice_to_own`,
      `tctx_vplace_fold_own`; `box_refold` becomes `y' = y`, and `pctx_meq`'s box case
      becomes `pctx_meq K'' …` (place_proj.v:~1140; only the unique-borrow case stays
      relational).
11. **Union folds.**
    - R2 (`type_unfold_{v,o}place_union_instr`, place_union.v:260, 284): unchanged.
    - R3 (`type_fold_{v,o}place_union_instr`, place_union.v:334, 355): exact,
      `∀ z, (pctx_get K x.1).2 -!! i = Some z → post -[(pctx_set K x.1 ((pctx_get K x.1).1,
      ponly i (Some z)), x.2)]`. The other entries are reset (they are leaked by R2,
      `uothers_nocell`; decision E-5).
    - R1 (unfold to `Moved`, place_union.v:386, 408): unchanged (memory unchanged).
    - R4 (fold of a moved field, place_union.v:438, 460): keeps `∀ bs` (memory under a moved
      leaf is plain bytes, which differ from the witness when the moved value had cells),
      and writes them above: `post -[(pctx_bset K (pctx_set K x.1 u') 0 (union_fbytes u'.1),
      x.2)]`. For a field moved by R1 (no cells) the bytes are those of `x` and the rule could
      be exact; one statement covers both.
12. **Other conversions** (struct, enum, slice/array/concat/as-slice, tail↔slice, nested
    unique borrows, `OpenedLty` open/close and retype, ShrBlocked struct/array
    fold/unfold, `type_change_vplace_own_fat_instr`, the generic `type_change_vplace_instr`,
    `type_change_vplace_gen_instr`, `type_change_vplace_ctx_instr`): memory is unchanged, the
    statements are unchanged; each conversion must now *preserve the bytes of the hole's tree*
    (§4.4).
13. **Cells.** No place rule writes a cell's contents. The value-level cell rules are
    unchanged (§2.5).

### 3.3 What users see

- A write below an unfolded box: the box's bytes in the value change at the written offset:
  `((l, list_inserts o (syn_cfbytes b) bs), v')`. A write through `&mut` at the whole
  referent: no change (`pctx_bset` is the identity).
- Example specs that state `∀ fb, post ((l, fb), …)` for a returned box (e.g.
  examples/box_conv.v:66) stay valid: the exact post implies them (`exact (Hspec _)`). Their
  proofs lose the `intros fb Hfb` of the folds.
- 38 example files use `type_write_place_instr`, 24 `tctx_oplace_to_own`, 20
  `unblock_tctx_oplace`, 5 the memcpy rules, 4 `unblock_tctx_vplace_deep` (grep). Most
  changes are in the hand-written relational steps of the unblocks.

### 3.4 Classification of the public statement changes

**Weaker premise or more precise post only** (no approval needed by the usual rule):
- `lty_bfree` dropped: `tctx_drop_vplace_uniq`, `type_giveup_vplace_uniq_instr`,
  `lty_res_uniq_cpd`, `vroot_res_uniq_cpd`, `lty_sleaf_shrblk`, `lty_sleaf_comp`, the
  `lty_crleaf`/`lty_rleaf_shrblk`/`vcleaf_shrblk` constructors.
- `≈ᵦ` → `=` in `type_borrow_proj_root_instr`, `type_borrow_proj_instr` (place_proj_rules.v:374,
  413) (a stronger hypothesis for the user).
- `lty_shrinb false` admits boxes and unions (more places are shareable exactly).

**Shape changes (approval needed)**:
1. The posts of `type_write_place_instr`, `type_write_proj_instr`,
   `type_memcpy_copy_place_instr`, `type_memcpy_move_place_instr`,
   `type_write_union_field_instr` (`pctx_bset`, and the bytes binder or `syn_cfbytes`).
2. The posts of R4 (`type_fold_{v,o}place_union_moved_instr`): `pctx_bset` added.
3. The relations of `unblock_tctx_vplace_deep`, `unblock_tctx_oplace_deep`,
   `unblock_tctx_oplace`, `unblock_tctx_oplace_res`: `pctx_set` → `pctx_wset … (…_blk_finb …)`.
4. The posts of the folds of §3.2.10 and of R3: exact instead of `∀ fb` (stronger rules, but a
   different spec text).
5. The meaning of `prfn_den` (box and union cases), which appears in the public resolution
   rules and in `type_borrow_proj_*`.
6. Deleted public rules: `tctx_drop_vplace_uniq_b`, `type_giveup_vplace_uniq_b_instr`,
   `lty_res_uniq_cpd_b`, `vroot_res_uniq_cpd_b`, `type_giveup_vplace_uniq_beq_instr` (and the
   ghost lemma); deleted spec vocabulary `≈ᵦ`, `beq_nobox` (decision E-6).
7. `prfn_sval` (in the statements of `type_share_place_ucomp_instr`,
   `type_read_proj_ushrblk_instr`, `type_share_proj_ushrblk_instr`): an equation at boxes and
   unions (same text, more precise meaning).

## 4. The closers

### 4.1 What breaks

The access to the hole of `K` (`pctx_gacc_stmt`, pctx_acc.v:957) takes the root at
`pctx_rfn K x ζm q r` in `ltype_own_ogcp` (no tree) and returns the hole in `ltype_own_ogcp`
with the closer `pctx_gcloser` (pctx_acc.v:930–944), which gives the root back at
`pctx_rfn K x ζm q r'`, the same `x`.

- **`pctx_acc_own`** (pctx_acc.v:982–1013) rebuilds `own_node` at `inr (x.1.1, x.1.2, pctx_rfn
  K x.2 … r')`. With the pin, `own_node` needs the tree of the new pointee region with
  `bt_bytes = prfn_breg (pctx_rfn K x.2 … r') bs'`. The closer of `K` gives only
  `ltype_own_ogcp` of the new region: its tree is lost (`ltype_own_bown` gives *some* tree),
  and `bs' = x.1.2` is the old bytes. Both fail after a write.
- **`pctx_acc_union`** (pctx_acc.v:1032–1048): the same for the new field pin.
- **`vroot_acc_own`** (pctx_acc.v:1748) and `own_nval`: the same at the root box.
- **`pctx_acc_ubody`/`pctx_acc_uniq_cpd`** (pctx_acc.v:1232, 1344): the rebody
  (`cpd_rebody_gen`, pctx_acc.v:846) is given the new refinement of the referent
  `pctx_rfn K x ζm q r'` as an argument (`"Close" $! … (pctx_rfn K x ζm q r')`), before the
  view shift `VS` runs; a box inside the referent then has the old bytes. The tree of the
  body is chosen inside `VS` (`∃ bπ'`), which is fine; the refinement is not.
- **The vplace closers** (`pctx_vcloser`, `pctx_vfcloser`, pctx_acc.v:1670, 1697;
  `vplace_wcloser`, place_write.v:149) inherit both problems.
- **The conversions** (`vplace_conv`, place_puniq.v:122; `vplace_conv_pre`, `_gen`, `_r`)
  return the new hole in `ltype_own_gcp`, without its bytes, so the closer cannot re-pin.
- **The lender folds under `&uniq`** (`ltype_owned_bytes_unblock_gen`, ltype.v:6033;
  `fat_bytes_unblock_fold_m`, ltype.v:5996; `cpd_fold_uniq_gen`): they read the pointee of a
  box at its kid and fold to `OfTy (own_ty …)` at the bytes in memory. They do *not* break:
  the box's denotation is `prfn_breg r' bs`, and the pin says it is the kid's bytes, which
  the fold reads. Box folds at the whole referent (`vplace_conv_own_unfold_uniq` and its
  fold, place_proj_cases.v:758, 784) become simpler: no `box_refold` choice inside the lazy
  update.

### 4.2 Why there is no ordering problem any more

Option (d) failed because the new bytes existed only inside the update, after the refinement
was fixed (union-cells §2.3, reason 2). Now:
- the bytes are a component of `x`, fixed by the caller of the closer;
- every rule that changes memory knows the new bytes before it calls the closer: the store's
  bytes are those written; the memcpy's those copied; an unblock's those given back by the
  inheritance before the closer runs (`vplace_conv`'s `∃ y'` is outside the token view shift,
  place_puniq.v:131); R4's are read in an eager access (owned path only);
- the cpd-root conversions run inside lazy updates (`cpd_unfold_uniq_gen`,
  `cpd_fold_uniq_gen`), but they do not change bytes (a box fold is now exact; R4 is not
  allowed there).

So the closer takes the new bytes as an argument. This was checked for the rules of §3.2; it is
*(expected)* for the conversion instances of §4.4, which all preserve bytes.

### 4.3 The fix: the accessor at byte trees

```coq
(** The hole of [K] at a tree, and its bytes recorded in [x] (the pin of the nearest box or
    union above it, if the hole is in its region). *)
Definition pctx_hole_at {𝔅 𝔄} (K: pctx 𝔅 𝔄) o v lt m p r (x: ~~𝔄) (fb: list fbyte) dh gh tid lh
    : iProp Σ :=
  match pctx_kind K (Owned m) x with
  | Owned m' => ∃ tπh, ltype_obown o false (pctx_hfat K v) lt m' p r tπh dh gh tid lh ∗
      ⌜∀ π, bt_bytes (tπh π) = prfn_breg r fb π⌝
  | k => ltype_own_ogcp o false (pctx_hfat K v) lt k p r dh gh tid lh  (* whole referent *)
  end.

Definition pctx_gcloser {𝔅 𝔄} (K: pctx 𝔅 𝔄) (o v: bool) (lt: lty 𝔅) (m: nat) (p: lpat)
    (r: prfn 𝔅) (x: ~~𝔄) (ζm: blk_map) (q: lpath) (tπ0: proph btree) (d g: nat)
    (tid: thread_id) (l: thin_ptr) (E: coPset) (G G': iProp Σ) : iProp Σ :=
  ∀ (lt': lty 𝔅) p' r' (fb: list fbyte) dh' gh' dn gn ζl' (qq: Qp) (R: iProp Σ),
    (* the premises of today, pctx_acc.v:933–938 *) … -∗
    (qq:+[ζl'] ={E}=∗ pctx_hole_at K o v lt' m p' r' x fb dh' gh' tid
        (pctx_thin_ptr K (lty_size lt) x l) ∗ R) ={E}=∗
    ∃ tπ0', ltype_obown o false v (pctx_plug K lt') m (pctx_pat K p')
        (pctx_rfn K (pctx_bset K x 0 fb) ζm q r') tπ0' dn gn tid l ∗
      ⌜∀ π, bt_bytes (tπ0' π) = if pctx_in_region K
         then list_inserts (pctx_hole_offset K x) (prfn_breg r' fb π) (bt_bytes (tπ0 π))
         else bt_bytes (tπ0 π)⌝ ∗ G ∗ R.
```

- `pctx_gacc_stmt` takes the root at a tree `tπ0` and gives the hole with
  `pctx_hole_at K … r x (default [] (pctx_bget K x))` (the old bytes).
- `pctx_acc_own`: from the pin of `own_node` and the bytes of the closer of `K`,
  `prfn_breg_plug` gives the new pin at `bs' = (pctx_bset (POwn n K) x 0 fb).1.2`.
  `pctx_acc_union` likewise. The other steps (`pctx_acc_sum`, `_concat_l/_r`, `_elem`,
  `_asslice`, `pctx_gacc_field`, `pctx_gacc_opened`) reassemble the node tree from the frame
  trees kept by the access and the new hole tree (`struct_tree`, `bt_mid`, `elems_tree`,
  `bt_app` and their slice laws exist, bytes_layout.v:1380–1411, pbrel_nodes.v).
- `pctx_acc_uniq_hole`, `pctx_acc_uniq_cpd`, `pctx_acc_ubody`: the hole in `Uniq` kind needs no
  bytes; below it, the new referent refinement given to `cpd_rebody_gen` is
  `pctx_rfn K (pctx_bset K cur 0 fb) …`, known when the closer is called.
- The old statement (`ltype_own_ogcp` at the root, a closer with no bytes) follows for the
  callers that do not change bytes, by `ltype_own_bown` and `pctx_bset_bget`
  (`pctx_gcloser_keep`). This keeps most of the 117 uses of `pctx_vacc*` in 15 files on the
  keep form, with one new obligation: the new hole is at the old bytes.
- `pctx_vcloser`/`pctx_vfcloser`/`vplace_wcloser` and the `vroot_acc_*` lemmas
  (pctx_acc.v:1748–1945) get the same `fb` argument and the root pin.

**Option (decision E-3).**
- **(a) (rec) Bottom-up, at the byte trees** (above). The trees and their node laws exist since
  box-bytes S1; the nodes in `ltype_obown` exist for every constructor (ltype.v:2400–2440).
- (b) Top-down: a new argument `ob: option (list fbyte)` of `ltype_own_ogcp`/`ltype_obown`, the
  expected bytes of the place, passed down by the nodes (a slice at each child, `None` below a
  unique borrow), checked at the leaves (`bytes_frz … fbs ∗ ⌜fbs = slice⌝`). The closers then
  need only "the frame's slices are unchanged" (a pure lemma), and `pctx_rfn` would not need
  `prfn_breg`. But it changes the signature of the two interpretations, about 700 uses
  (`grep -c`: `ltype_own_ogcp` 160, `ltype_own_gcp` 111, `ltype_own ` 166, `ltype_vown` 185,
  `ltype_obown` 199), and every leaf case. More churn than (a), and it duplicates what the
  trees already say.

### 4.4 Conversions must preserve the bytes

`vplace_conv K lt lt' f` (place_puniq.v:122) and its variants take the hole at a tree and return
it at a tree with the same bytes:

```coq
… ltype_obown false false (pctx_vfat K) lt m (lty_pat lt) (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπ dh gh tid lh ={E}=∗
  ∃ y' ζl' q, ⌜f (pctx_get K x) y'⌝ ∗ … ∗ q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
    ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)⌝ ∗
      ltype_obown … lt' … (lty_rfn lt' y' ζm (pctx_vpath K)) tπ' dh gh tid lh ∗ G)
```

(in `Owned` kind; the `Uniq` kind is the cpd case, unchanged). Every conversion instance needs a
tree form: struct, enum, union R1–R3, box, nested unique borrow, slice/array/concat/as-slice,
tail↔slice (place_fat.v), opened open/close/retype (place_opened.v), ShrBlocked struct/array
(place_shrblk_conv.v), ShrBlocked compound share (`shrblk_bnode`), resolution to `OfRes`.
Some exist already for the cpd roots (`ownptr_ofty_unfold_bown`, place_proj_cases.v:716;
`union_ofty_unfold_bown`, `union_ofty_fold_bown`, place_union.v:102, 123); about 20 are new
(each a copy of the `Owned` lemma with the node tree equation). R4 is the only conversion that
changes the bytes: it gets a `vplace_bconv` variant with new bytes `fb'` returned next to `y'`.

## 5. What becomes simpler, and the ShrBlocked gaps

### 5.1 Deletions and simplifications (stage S6)

| item | change |
|---|---|
| `prfn_bfree`, `lty_bfree`, `ltys_bfree`, `lty_rfn_bfree`, `prfn_bfree_struct`, `prfn_den_bt_bfree` | deleted (`prfn_den_bt_exact` replaces the last) |
| `prfn_nounion`, `lty_nounion`, `ltys_nounion`, `lty_rfn_nounion`, `proj_unf_nounion` (place_proj_rules.v:224–240), `prfn_den_bt_beq` | deleted |
| `beq`/`≈ᵦ`, `bx_erase`, `syn_bx_erase`, `syn_nobox`, `beq_nobox`, the `beq_*` lemmas (syn_type.v:730–906) | deleted (used by 2 examples: examples/place_proj.v, examples/tstruct_proj.v, which get `=`) |
| `_beq` rules, `_b` resolution forms | deleted, or kept as internal lemmas of the `=` forms (E-6) |
| `prfn_sval` | box case `y.1 = (l', bs) ∧ prfn_sval r' y.2`; union case `y = (rc, ponly i (Some z)) ∧ prfn_sval r' z`; `prfn_sval_box`, `prfn_sval_union` simplify |
| `prfn_sden`, `prfn_sval_den` | `prfn_sden` deleted; `prfn_sval_den : prfn_sval r y → ∀ π, prfn_den r π = vπ y π` for refinements without prophetic leaf |
| `prfn_nu` | true at boxes and unions (false only at structured nested unique borrows); `lty_rfn_sval_exact` covers boxes and unions |
| `box_refold`, `box_refold_pmeta` | deleted (equality) |
| `res_upers`'s premise | deleted |
| `lty_shrinb false` | admits `OwnPtrLty` with a sized pointee and `UnionFieldLty` (as `lty_shrinb true` does, lty_wf.v:123) |
| `bt_agree` in `cpd_contents` | already reflexive at boxes since S3 (box-bytes.md §13); can be dropped *(expected)* |

`prfn_den_bt`, `prfn_bpins_t`, the trees and the T2 pinned inner tree stay for now: the body's
root bytes (the controller's bytes) are still a tree root, and the accessor uses trees. With
exact refinements the kid of a box node and of a nested borrow is redundant (both are in `r`),
so the trees could collapse back to byte lists (optional S7, decision E-7).

### 5.2 ShrBlocked gaps (shrblocked-lty.md §9.10 and the task list)

| gap | effect of exact bytes |
|---|---|
| exact rules keep `lty_bfree` (`lty_sleaf_comp`, `lty_sleaf_shrblk`, `lty_rleaf_shrblk`, `crleaf_shrblk`, `vcleaf_shrblk`) | **closed**: the premise goes; the box/union cases of the exact share are the relational ones at `y = x` |
| relational rules (`type_share_place_ucomp_instr`, `type_read_proj_ushrblk_instr`, `type_share_proj_ushrblk_instr`) | stay (the depths and index of nested unique borrows are still relational); exact corollaries for places without structured nested borrows (`prfn_nu`) follow |
| box/union exclusions of live `&uniq` compound referents (§9.8, `lty_shrinb false` in `lty_ucpd`) | **closed on the spec side**: the refinement of a box/union in a shared-blocked referent is its value and not prophetic (`lty_rfn_shrin_rsv` extends); the share case reuses §8.7's box/union share *(expected, ~0.5 day)* |
| views through boxes/unions (`lty_vcleaf`, `lty_vcl` for resolved referents, §9.9, §9.6) | **spec obstacle removed** (refinement = value); the view of a shared-blocked box/union node (`vcleaf_view_gen` box case) is still to write (~1 day) |
| box folds under `ShrBlocked` (§9.10 S5) | **half closed**: the fold no longer changes the value, so the wrapper's refinement is unchanged; the lazy view shift with receipts inside the inheritance remains (`&uniq` folds unaffected) |
| `lty_cunblk` through union nodes (§9.6), fat positions (§9.10 S4), enum unfold under ShrBlocked, Gap 1 | unaffected |

## 6. Interactions

### 6.1 The byte tree

- The trees keep their role in the bodies (controller bytes, `pbrel` observation
  `ltype_bown_obs`, bown_obs.v:818) and become the carrier of the pins in `Owned` mode.
- `prfn_den_bt` keeps its definition (it reads the kid); `prfn_den_bt_exact` says it is
  `prfn_den` on the trees of places. `prfn_bpins_t` (bytes_layout.v:1809) is unchanged; the
  `_b` resolution forms add `prfn_bexact` to the tree they give.
- `cpd_unfold_uniq_gen` (ltype.v:6508) already takes the tree of the body from the value and
  bytes of the payload; with exact bytes the box root uses `bt_ptr fbs (bt_leaf (bx_fbs x'))`
  as today, and the pin holds by `vbytes_frz` of `own_ty`.

### 6.2 Cells, NoZCell, unions with cells

- Labels are exact (pinned by the registry); a box of cells is known up to the labels its
  value had when it was written or created (box-bytes.md §11, unchanged).
- `syn_cfbytes` (syn_type.v:3752) is "the bytes that a typed store writes, with the canonical
  labels of its cells". For a store of a value with cells the actual labels come from the
  registry, so the write rule quantifies them unless the store can be shown to use the
  canonical ones (flag F3; E-4 makes the exact form cell-free only).
- R2/R3 with cells (C2): the chunks keep the labels of the field; exactness changes nothing
  there. `ucanon_f` is unaffected (value level).
- NoZCell (`syn_nozcell`, the ShrBlocked union share): unaffected.

### 6.3 Unsized pointees

- `Box<[T]>`: `bs` has `length v * syn_bsize T` bytes; `prfn_breg` at a slice refinement puts
  each element at `j * syn_bsize T` (elements are sized, their byte prophecies normalized).
- A whole unsized pointee reborrowed (`Blocked` at a fat position): `prfn_breg (inl
  (PlaceProph …)) bs = fb`, no splice.
- The tail of a struct with an unsized tail, blocked as a whole: `PlaceGhostB` is not
  normalized for an unsized type (`bfit`, lstate.v:148), so the splice length is not pure
  (flag F2). Options: normalize to the value-dependent size of the witness
  (`fit (syn_vbsize x₀)`, as union-cells §5 item 1 first proposed; the metadata of a blocked
  leaf does not change, `prfn_mobs`), or splice with `take o ++ fb π ++ drop (o + n)` with `n`
  from the witness and prove the pin with the metadata observation. Recommendation: the
  normalization.
- `type_unsize_*` (unsize.v), `own_ty_subtype`: value level, bytes kept, unchanged.

### 6.4 OpenedLty, gsp, two-phase borrows

- `OpenedLty` is transparent (same bytes); moves and writes inside it are §3.2.1/§3.2.5.
- `gsp` values are zero-sized: no bytes; `unblock_tctx_gsp_lent` (gsp_typing.v:835) is on
  values, unchanged.
- `RsvBlocked`: a prophetic leaf like `Blocked` (`rblk_owned_b` pins its byte state,
  ltype.v:812); memory is unchanged while reserved.

## 7. Plan, decisions, flags

### 7.1 Staged plan

Each stage ends with a clean full build, a commit, a push to `share`, and (S1–S6) a merge into
`memory-model` with a regenerated interface report.

| stage | contents | size | days | risk |
|---|---|---|---|---|
| **S1** | definitions and pure laws: `pctx_in_region`, `pctx_hole_offset`, `pctx_bset`, `pctx_bget`, `pctx_wset`, `union_bsplice`, `prfn_breg` and its laws, `vplace_blk_finb`, `syn_sbytes`; `prfn_den` box/union cases through `prfn_breg`; the repairs of the proofs that unfold `prfn_den` at boxes and unions; `PlaceGhostB` normalization at unsized types (F2) | +600/−80 | 2–2.5 | medium (the `prfn_den` change ripples) |
| **S2** | the pins: `own_node`, `own_bnode`, `union_node`, `union_bnode`, `vroot_own`, `own_nval`; `moved_bleaf` with the body flag (F1); `prfn_bok` with `prfn_bexact`; `ltype_bown_exact`, `prfn_den_bt_exact`; the existing producers of these nodes (folds, unfolds, `cpd_unfold_uniq_gen`, lender folds) | +500/−150 | 3 | high |
| **S3** | the accessor at trees: `pctx_gacc_stmt`/`pctx_gcloser` with `fb`, the 12 step lemmas, `pctx_vcloser`/`pctx_vfcloser`/`vplace_wcloser`, `vroot_acc_*`, `pctx_gcloser_keep`; the keep form for the callers | +600/−200 | 3–4 | high |
| **S4** | conversions at trees with bytes preserved (`vplace_conv` and variants, ~20 new tree-form conversion lemmas), `vplace_bconv` for R4 | +500/−100 | 3–4 | medium (volume) |
| **S5** | the rule statements of §3.2 (writes, memcpy, U-6, R3, R4, folds, unblocks, resolution without `lty_bfree`); the examples | +300/−350 | 2.5–3 | medium |
| **S6** | the deletions and ShrBlocked items of §5 (`≈ᵦ`, `_b`/`_beq`, `prfn_sden`, `lty_bfree`/`lty_nounion`, `box_refold`, `res_upers`, `lty_shrinb false` with boxes/unions, the §9.8 referent case); examples with exact shared values | +150/−800 | 1.5–2.5 | low–medium |
| S7 (optional) | collapse the trees to byte lists (`prfn_den_bt` → `prfn_den`, `btree` and its laws, the T2 pinned trees `lstate_t`/`cpd_own_t`/`uown_t`, `bt_agree`) | +300/−1,200 | 3–5 | high |

Totals S1–S6: about +2,650/−1,680 lines, **15–19 days**. S1 alone is mergeable (nothing uses
it yet). S2 cannot be merged without S3 and S4 (the closers would not re-pin), so S2–S4 are one
merge, on a WIP branch with intermediate builds. S5 and S6 are separate merges.

### 7.2 Open decisions

The default is marked **(rec)**.

**E-1. Bytes inside Blocked/RsvBlocked regions** (§2.2).
- **(a) (rec)** Missing in the value (the bytes of the time of the borrow), prophetic in the
  denotation; written at the unblock.
- (b) `option` bytes in the box value.
- (c) A filler at the borrow.

**E-2. Moved-out regions** (§2.4).
- **(a) (rec)** The bytes of the moved value; `moved_bleaf` requires `moved_wit` only inside
  bodies.
- (b) Missing, with a distinguished refinement of `Moved`.
- (c) Junk by quantification in the move rules.

**E-3. The pin mechanism** (§4.3).
- **(a) (rec)** Bottom-up at the byte trees, with the accessor and the conversions at trees.
- (b) Top-down expected bytes as an argument of the interpretations.

**E-4. The written bytes.**
- **(a) (rec)** One rule with `∀ fb, syn_sbytes b fb → …` (canonical for cell-free values) and
  an exact `_nocell` corollary with `syn_cfbytes b` and no binder.
- (b) Only the quantified rule.
- (c) Only the exact rule (`NoCell` written values; values with cells by memcpy only).

**E-5. The other entries of an unfolded union.**
- **(a) (rec)** R3 resets them (`ponly i (Some z)`); R2 and `union_put` unchanged.
- (b) R2 resets them at the unfold (a new post for R2), R3 is `post -[x]`.

**E-6. The `_b` forms and the `≈ᵦ` variants.**
- **(a) (rec)** Delete them from the interface (keep the `_b` forms as internal lemmas if the
  `=` proofs use them); delete `≈ᵦ`.
- (b) Keep them as public corollaries.

**E-7. The byte trees after this.**
- **(a) (rec)** Keep them; decide S7 after S6.
- (b) Plan S7 now.

**E-8. Unblock relation.**
- **(a) (rec)** `x'.1 = pctx_wset K x.1 (pctx_get K x'.1) (vplace_blk_finb K x π)` (the final
  bytes as a function of `π` inside the relation).
- (b) `∃ fb, x'.1 = pctx_wset … fb ∧ fb = vplace_blk_finb K x π` (the same, more verbose).

**E-9. memcpy source bytes.**
- **(a) (rec)** The copied bytes are the source's recorded bytes when it has them
  (`pctx_bget Ks xs.1`), else any related bytes.
- (b) Always any related bytes.

**E-10. Scope of the union part.**
- **(a) (rec)** Boxes and unions together (they share `pctx_bset`, `prfn_breg`, the pins and
  the closers).
- (b) Boxes first, unions later (the union chunks stay stale; `lty_bfree` would then remain
  for unions only, as the old `lty_nounion`).

If the user says "use your recommendations": E-1 (a), E-2 (a), E-3 (a), E-4 (a), E-5 (a),
E-6 (a), E-7 (a), E-8 (a), E-9 (a), E-10 (a).

### 7.3 Soundness and provability flags

- **F1 (unprovable as stated).** With the pin, `moved_bleaf`'s `moved_wit lr fbs := ∀ π, pbrel
  (place_rfn_den lr π) fbs` (ltype.v:1108) cannot hold after R1: the witness is the chunk slice
  and the value the user's junk `w`. Fix of E-2 (a): require `moved_wit` only at `o = true`.
- **F2 (unprovable as a pure equation).** The pin at a blocked unsized tail needs the length of
  its byte prophecy, which is known only by observation; normalize `PlaceGhostB` at the
  value-dependent size (§6.3).
- **F3 (needs a strengthening).** The exact write of a cell-free value needs the store's WP to
  give the written bytes (`inr <$> encode_value …`); `wp_val_cells_store` gives `bytes_own`,
  existential (value_ctx.v:127–134). The heap store knows them; `wp_gtransit_store` must
  return them *(expected easy)*. For values with cells, the labels are chosen by the registry,
  so only `syn_vfbytes_ok` holds.
- **F4 (expected).** The Blocked unblocks need the final bytes and their equalizer at the
  time of closing; `owned_bytes_unblock` provides both today for the fold-backs, but the
  `unblock_tctx_*` proofs use `leaf_contents_unblock`'s value-level results. Check that the
  bytes are available there (they are in `ofty_owned_at`, given back by the inheritance).
- **F5 (by design).** "Exact" is up to the moved-out values with cells (the value keeps the
  labels; memory has the contents) and up to blocked regions (the value has stale bytes; the
  prophecy is exact). Nothing in a spec can observe the difference: a box with a moved-out or
  blocked leaf cannot be folded, resolved exactly or read there.
- **F6 (soundness of the union pin).** `urest_ok` stays `∀ fb` on the field; the new field pin
  is separate. The two together give "the chunks are memory", and the consistency between the
  union's chunks and the enclosing box's bytes is a consequence of both pins (both are
  memory), not a stored invariant. No new obligation for rules that do not change memory.
- **F7 (ordering, expected).** §4.2: all callers that change bytes know them before calling the
  closer. If one of the ~20 conversion instances of §4.4 changed memory inside a lazy update,
  it would need the old relational form; none was found.
- **F8 (proof churn).** `prfn_den`'s new box/union cases change every proof that computes
  `prfn_den` of a box or union refinement (e.g. `prfn_den_union`, lstate.v:430;
  `pctx_rfn_den_change`, place_res_ops.v; the `sem_pmeta_prfn_den_bt` family). The metadata
  does not depend on bytes, so most of these are one rewrite with `prfn_breg_length`.

## 8. Implementation notes and deviations (branch `exact-bytes`)

The plan was implemented on `exact-bytes`, branched from `memory-model` at `47da7d8` (which
contains shrblocked-fat). File:line citations above are for `9dfab5a`; the names they point at
are unchanged at `47da7d8` unless listed here.

### 8.1 S1 (definitions)
- **The bytes of a region are an overlay, not a recursive splice.** Instead of `prfn_breg r bs`
  defined by slicing `bs` at every node (§2.3), the prophetic leaves of a region give a *mask*
  `prfn_bmask r n π : list (option fbyte)` (lstate.v): `Some b` at the positions of the
  prophetic leaves (their byte prophecy fitted to the size of their slot, `fit`), `None`
  elsewhere; struct and slice nodes are `fill_fields` of the masks of their children at the
  layout offsets, enum and union nodes insert the payload's mask; pointers end the region.
  Then `prfn_breg r bs π = bover (prfn_bmask r (length bs) π) bs` (the recorded bytes overlaid
  with the mask) and the union chunks are `prfn_uchunks rc s π = uover chs rc o (mask of the
  field)` (the chunks overlaid at the chunk positions). The reasons: the union case needs no
  reconstruction of the field's bytes from the chunks (a union does not record its padding, so
  `ufield_bytes` of §2.3 is not determined by `rc`), the length of `prfn_breg r bs π` is always
  `length bs`, and a refinement without prophetic leaf gives the empty mask, so
  `prfn_den` is the value without any well-formedness condition (`bover_none`, `uover_none`,
  `prfn_sval_bmask`).
- The layout offsets the masks need (`enum_ly`, `enum_offsets`, `struct_offsets`, `tstruct_goffsets`,
  `struct_goffsets`) moved from bytes_layout.v to lstate.v, before `prfn_den`.
- `pctx_bset K x o fb` (lpath.v) is the identity at a sum of another variant and at an absent
  union entry (rather than resetting them as `pctx_set` does); `pctx_bget K n x` takes the size
  of the hole and returns only bytes recorded by a box (the bytes of a union field are not all
  recorded, see above). `pctx_bset K x 0 (bget)` is not the identity as a pure law (the chunks of
  a union and the bytes of the enclosing box are both recorded; their agreement is a consequence
  of the two pins, F6), so the accesses of S3 provide it as a semantic fact.
- `vplace_blk_finb` and `syn_sbytes` are added with their first users (S5); F2 (the
  normalization of `PlaceGhostB` at unsized types) is done with the pins (S2), where it is used.

### 8.2 S2 (in progress): findings

- **F1 as proposed does not work.** The flag `o` of the interpretations is not "inside the body
  of a unique borrow": an access whose root is at `o = false` gives its hole at `o = false` even
  when the hole is in a body (the unique borrow node splits off the outer tokens, `utok`), and
  the bodies are rebuilt from `o = false` interpretations by `ltype_obown_split` /
  `ltype_own_ogcp_split` (`o = false ⊣⊢ o = true ∗ otoks`, used in both directions:
  pctx_acc.v `pctx_acc_ubody`'s closer, place_fat.v, place_proj_cases.v, slice_uniq_place.v,
  place_share_comp.v). With `moved_wit` required only at `o = true` that equivalence is false at
  `Moved` leaves, and moves out of the fields of `&mut` referents (examples/opened.v) need the
  witness in the body. Options (decision pending):
  - (a) (rec) R1 records the bytes of its junk value: its post writes a witness `fb` of `w`
    (`∀ π, pbrel (vπ w π) fb`, from its premise) into the union's chunks and the boxes/unions
    above (`pctx_bset … (union_offset i) fb`), as U-6 and R4 do. Then `moved_bleaf` keeps
    `moved_wit` unconditionally and every moved-out leaf's witness is its recorded bytes.
    Public change: the posts of `type_unfold_{v,o}place_union_moved_instr`.
  - (b) A separate "inside a body" flag of the interpretations (no public change; changes the
    signature of `ltype_own_ogcp`/`ltype_obown`, ~700 uses).
  - (c) `Moved` leaves free in the pins (an lty-dependent mask); `prfn_den` is then not the
    denotation at moved-out leaves below a box or union, and the resolution rules of S5 need a
    premise "no moved-out leaf in a byte region" instead of `lty_bfree`.
- **`pctx_bset K x 0 fbh = x` is not a consequence of the pins.** At the positions of the
  prophetic leaves of the old hole, the recorded bytes of a box and the chunks of a union below
  it are both unconstrained (both pins overlay the byte prophecies), so they need not agree, and
  no `fbh` makes `pctx_bset` the identity there. Planned fix (internal): the closers have a keep
  mode, which closes at `x` itself when the new hole's tree has the bytes of the old one overlaid
  with its own mask (`bover (prfn_bmask r' n π) (old hole bytes)`) and the prophetic positions
  of the old hole refinement are prophetic in the new one (all the byte-preserving callers:
  moves, borrows, shares, activations, conversions); the write mode (`Some fb`) closes at
  `pctx_bset K x 0 fb`.

### 8.3 S2–S5 chain (in progress): state and findings

- **F1 (decided).** `moved_wit` stays unconditional in `moved_bleaf`/`moved_leaf`; R1
  (`type_unfold_{v,o}place_union_moved_instr`) keeps its premises and program and its post
  will record a byte witness `fb` of the junk value (`∀ π, pbrel (vπ w π) fb`), merged into the
  union's chunks at `union_offset i` and written into the enclosing boxes by `pctx_bset` (S5).
- **F2 (done).** `PlaceGhostB x₀ ζi := λ π, fit (syn_vbsize x₀) (…)` (lstate.v): the byte
  prophecy of a blocked leaf has the size of its value for every type (`length_place_ghostb_v`),
  so that the pin of a box whose pointee is a blocked unsized place is a pure equation.
  `bfit` is kept (used by the spec of examples/union.v). The producers of blocked leaves use
  `uniq_constr_brelb` (uniq_util.v), which combines the metadata and the byte relation of the
  constraint of the variable (`pbrel_vbsize`: related bytes have the size of a value of the same
  metadata); `place_ghost_brel_eqz` takes `length fbs = syn_vbsize x₀`.
- **State of the WIP chain.** The pins of `own_node`/`own_bnode`/`union_node`/`union_bnode` are
  in place and the whole development builds with seven admitted proofs, each marked by a
  `WIP-S3`/`WIP-S4`/`WIP-S5` comment (`grep -n WIP-S src/lambda_verus/typing/*.v`):
  - S3 (accessor at trees): the box and union cases of `ltype_own_gplug` (lpath.v),
    `pctx_acc_own` and `pctx_acc_union` (pctx_acc.v);
  - S4 (conversions preserving the bytes of the hole): `ownptr_fat_conv` (slice_own_place.v),
    the box case of `cunblk_vown_gen` (place_share_comp.v);
  - S5: `union_ofty_unfold_moved_own` (place_union.v), whose statement is false with the union
    pin (F1): it must take a witness `fb` of `w` and give the field at the chunks
    `union_merge x.1 i fb`; then R1 changes as decided.
  The pins are not yet in `vroot_own`/`own_nval`/`lty_vown` (S2 item left): the root box of a
  place still records stale bytes.
  The other repairs were local: destruct patterns with the new pure conjunct, the box unfolds
  (`ownptr_ofty_unfold_own1`, `vplace_conv_own_unfold`, `ownptr_ofty_unfold_bown`) keep the frozen
  bytes `bs` of the folded box (`oroot_own_ty_frz_inv`) and pin the leaf tree at them
  (`prfn_breg_in`); R2 (`union_ofty_unfold_own`, `union_ofty_unfold_bown`) proves the field pin
  from `bytes_frz_union_split_exact'` (`uover_none`, `union_merge_fchunks`); R3/R4 drop it.
  The list lemmas `list_inserts_twice`, `list_lookup_inserts_out`, `list_inserts_comm`,
  `fill_fields_replace` (lpath.v) are the first pieces of the mask plug law.
- **Bytes form of the accesses (S3 design, refined).**
  - `ltype_own_at o c v lt m p r fb := ∃ tπ, ltype_obown o c v lt m p r tπ … ∗
    ⌜∀ π, bt_bytes (tπ π) = prfn_breg r fb π⌝` ("the place at its recorded bytes `fb`"); the
    pointee of `own_node` is literally `ltype_own_at … r' bs`.
  - The mask plug law, with the slot of the hole given by the value: for `pctx_in_region K`,
    `pctx_in K x`, `pctx_swf K`, `pctx_tpmok K` and `prfn_pmeta r = prfn_pmeta r' =
    syn_pmeta (pctx_get K x)`:
    `prfn_bmask (pctx_rfn K x ζm q r') (syn_vbsize x) π = list_inserts (pctx_hole_offset K x)
       (prfn_bmask r' (syn_vbsize (pctx_get K x)) π) (prfn_bmask (pctx_rfn K x ζm q r) (syn_vbsize x) π)`,
    with the bound `pctx_hole_offset K x + syn_vbsize (pctx_get K x) ≤ syn_vbsize x`. The struct step
    needs `fill_fields_replace` (earlier fields disjoint from the replaced one: `fields_disjoint`
    of the struct layout, `struct_fields_disjoint`; the tail of a struct with an unsized tail
    after its head), the element steps `list_inserts` of a nested insertion inside the slot
    (needs the bound). The struct tail slot is `fslot u r = mty_size (syn_vmty (prfn_wit r))`,
    equal to `syn_vbsize` except for slices of unsized elements (which have no place).
  - Lengths of trees: the pins give `length (bt_bytes (tπ' π)) = length bs`; relating it to the
    layout needs a pure length lemma `obown … r tπ ⊢ ⌜∀ π, length (bt_bytes (tπ π)) =
    syn_vbsize (prfn_wit r)⌝`. All leaves have pure lengths except the shared-blocked leaf at an
    unsized position (`rshr_blocked_owned_b`: only `syn_sized 𝔄 → …` and an observation); it needs
    `⌜length fbs = syn_vbsize x⌝` (producers in place_shr.v, place_root.v, place_res_view.v).
  - Keep mode (closing at `x`): the new hole at the bytes `prfn_breg r' (old hole tree bytes)`,
    and every position prophetic in the mask of the old hole refinement prophetic in the new one
    (needed only for the union pins: a union's chunks agree with the bytes of its field outside
    the mask of the field). Write mode (closing at `pctx_bset K x 0 fb`): the new hole at
    `prfn_breg r' fb` with `length fb` the length of the old hole's tree bytes.

### 8.4 S3 (in progress): the mask plug law and the design of the accessor at trees

- **Done (`typing/bmask_plug.v`, builds, no admits).**
  - `prfn_bmask_plug` (the mask plug law), for every `n`:
    `prfn_bmask (pctx_rfn K x ζm q r') n π = list_inserts (pctx_hole_offset K x)
       (prfn_bmask r' (pctx_hslot K x (prfn_pmeta r) n) π) (prfn_bmask (pctx_rfn K x ζm q r) n π)`
    for `pctx_in_region K`, `pctx_in K x`, `pctx_swf K`, `pctx_tpmok K`, `prfn_pmeta r' = prfn_pmeta r` and
    `pctx_hfits K x ζm q (prfn_pmeta r)`. `pctx_hslot K x pm n` is the size of the slot of the hole as
    the masks compute it (the box pointee: `n`; a struct field: `fslot`; enum/union payloads and slice
    elements: their static size); `pctx_hfits` says that at every node on the path the slot of the hole
    fits in the slot of the child (`hoffset + hslot ≤ slot`), and, at a struct, that the slots of the
    fields before the hole are disjoint from the hole's (`fill_fields` applies the earlier fields last).
    Both are pure; `pctx_hfits` is to be derived from layout bounds (next item).
  - `pctx_rfn_bset`, `pctx_hole_offset_bset`: masks, metadata and offsets do not read the recorded bytes, so
    `pctx_bset` does not change them.
  - The pin lemmas, pointwise (`lookup_inserts_gen`, `chunks_map`): `bpin_write`, `bpin_keep` (box),
    `upin_write`, `upin_keep` (union, in the form of `union_merge_at`/`uover`; `bmask_incl mk mk'`:
    the prophetic positions of `mk` are prophetic in `mk'`).
- **Closer modes (refined).** The closer of an access gets the new hole at a tree `tπh'`:
  - keep (`ob = None`, closes at `x`): `∀ π, bt_bytes (tπh' π) = bover (prfn_bmask r' nh π) (bt_bytes (tπh π))`
    and `∀ π, bmask_incl (prfn_bmask r nh π) (prfn_bmask r' nh π)` (`tπh` the old hole's tree given by
    the access, `nh` the slot). A byte-preserving conversion (same masks, same tree bytes) satisfies it
    because the old hole's bytes are already overlaid with its mask (they are a slice of a pinned tree).
  - write (`ob = Some fb`, closes at `pctx_bset K x 0 fb`): `∀ π, bt_bytes (tπh' π) = prfn_breg r' fb π`,
    `length fb = nh`.
  The root comes back at a tree `tπ0'` with `bt_bytes (tπ0' π) = list_inserts (pctx_hole_offset K x)
  (bt_bytes (tπh' π)) (bt_bytes (tπ0 π))` when `pctx_in_region K` (else the bytes of `tπ0`); a hole in
  `Uniq` kind (the whole referent) needs no condition. At a box step, `bpin_write`/`bpin_keep` with
  `prfn_bmask_plug` and `pctx_rfn_bset` give the new pin; at a union step `upin_write`/`upin_keep`.
- **Done: `pctx_hfits_valid`** (`bmask_plug.v`): for `pctx_in_region K`, `pctx_in K x`, `pctx_swf K`,
  `pctx_tpmok K` and `ptr_valid_range l (syn_vbsize x)` (the region is at a valid range), with
  `pm = syn_pmeta (pctx_get K x)`: `pctx_hfits K x ζm q pm`, `pctx_hole_offset K x + syn_vbsize (pctx_get K x) ≤
  syn_vbsize x` and `pctx_hslot K x pm (syn_vbsize x) = syn_vbsize (pctx_get K x)`. The validity excludes
  the pathological layouts (unsized fields/payloads/elements at static slots, `ptr_valid_range_sized`;
  slices of unsized elements, `vmty_valid_size`); helpers `gstruct_hole_disj`, `tstruct_fields_disj`,
  `fslot_sized_list`. So the pure side of the pin maintenance is complete; what remains is the length
  of the trees (next item).
- **Open point: the lengths of the trees and the slot of the hole.** The pin maintenance needs the
  length of the old hole's tree to be its slot (`pctx_hslot`), and the slot to fit in the region
  (`pctx_hole_offset + pctx_hslot ≤ length bs`). A byte tree's length is not fixed by its node (a struct tree is
  `fill_fields` of the field trees over the padding, which truncates), so a lemma on the
  interpretations is needed: `ltype_obown … r tπ … ⊢ ⌜∀ π, length (bt_bytes (tπ π)) = syn_vbsize
  (prfn_wit r)⌝` (`pbrel_vbsize` already has value-dependent lengths for every type). It fails for
  "pathological" places only: an unsized type at a position that is not fat (an unsized leaf in a
  struct without a tail, a non-last field of a struct with a tail, an enum or union payload, a slice
  element), where the leaves hold the static size (`bytes_frz`, `ty_fbytes`) and the masks use
  `fslot`. Planned resolution: the hypothesis `ptr_valid_range l (syn_vbsize (prfn_wit r))` (the
  region of a box has it by `oroot_ok`, the referent of a unique borrow by `ty_vvalid`) and the layout
  bounds give the validity of the static size of every non-fat child, hence its sizedness
  (`ptr_valid_range_sized`), which excludes the pathological cases; the same argument proves
  `pctx_hfits` and `pctx_hslot K x pm (syn_vbsize x) = syn_vbsize (pctx_get K x)`. (An alternative is a
  syntactic condition "unsized types only at fat positions" in `lty_wf`; it changes `lty_wf`.)
- **The length lemma, case by case (planned `ltype_bown_len`, not started).** Proposed statement:
  `bown_vlen v lt r l → ltype_obown o c v lt m p r tπ d g tid l ⊢ ⌜∀ π, length (bt_bytes (tπ π)) =
  syn_vbsize (prfn_wit r)⌝`, with `bown_vlen v lt r l := (if v then ptr_valid_range l (syn_vbsize
  (prfn_wit r)) ∧ syn_vsized 𝔄 else ptr_valid_range l (syn_bsize 𝔄) ∨ (lty_sshape lt ∧
  ptr_valid_range l (syn_vbsize (prfn_wit r)) ∧ syn_vsized 𝔄)) ∧ (the parts of a [ConcatLty] and the
  contents of an [AsSliceLty] are [lty_sshape])`. At a position that is not fat the static validity gives
  the sizedness (`ptr_valid_range_sized`), so `syn_bsize = syn_vbsize` there.
  - No induction needed: struct nodes (`struct_vpad_at`: the padding has the value-dependent size),
    pointer nodes (`ptr_bcell_len`), `SliceLty` (elements `bytes_frz`), `Moved` (`pbrel_length`),
    `ShrLty`.
  - By the hypothesis on the children: sums and unions (`enum_rest_ok`/`union_rest_at` give
    `|b1| + syn_bsize P + |b2|` = the size, and the validity of the payload slot), `ArrayLty`,
    `ConcatLty`, `AsSliceLty`, `OpenedLty`, `ShrBlocked` at `c = true`.
  - Leaves: `ofty_rel_b`/`blocked_owned_b`/`shr_blocked_owned_b` at a non-fat position: static size
    (sized). At a fat position: `rofty_rel_b` gives `ty_vsize = mty_size (syn_vmty x)`, which is
    `syn_vbsize x` for `syn_vsized` types (a lemma to add). **Definitions to strengthen** (internal; their
    producers must prove it, from F2's `length_place_ghostb_v` and `pbrel_vbsize`):
    `rblk_owned_b` (only `syn_sized 𝔄 → length`), `rshr_blocked_owned_b` (idem), and `shrblk_facts` at
    an unsized compound (`prfn_blen` is sized-guarded; the observation `⟨π, pbrel …⟩` gives no pure
    length). `res_bleaf` at a fat unsized position has static bytes (`bytes_frz`): check that it cannot
    occur (or require `syn_sized`).
  - Note: when the hole is the whole pointee of a box (`K = PHole` below `POwn`), no length lemma is
    needed: the pin itself gives `length (bt_bytes kid) = length bs` (`length_bover`), and the slot is
    `length bs`. The lemma is needed for holes below a node of the region (and for the siblings of the
    path in `fill_fields`, whose trees must not overlap the hole's slot).

### 8.5 S3 (in progress): the lengths of the byte trees

- **Done: `ltype_bown_len`** (`bown_obs.v`, section `bown_len`): for all `o c v lt m p r tπ d g tid l`,
  `ptr_valid_range l (syn_vbsize (prfn_wit r)) → ltype_obown o c v lt m p r tπ d g tid l ⊢
  ⌜∀ π, length (bt_bytes (tπ π)) = syn_vbsize (prfn_wit r)⌝`. The hypothesis is simpler than the
  planned `bown_vlen`: only the validity at the size of the value, for every flag `v`, and no
  syntactic condition (no `lty_sshape` of the parts of a split slice):
  - a leaf at a position that is not fat is sized by its bytes (`bytes_frz_sized`: there are no
    frozen bytes of an unsized type at its static MiniRust type), so is a resolved leaf
    (`res_bleaf` needed no change) and a moved-out leaf (`moved_bleaf` records `syn_sized`);
  - a leaf at a fat position: `vbytes_frz_vbsize`;
  - a struct's tree has the length of its padding (`struct_vpad_at`), whatever its fields;
  - the payloads of enums and unions and the elements of `ArrayLty` are sized by the validity of
    their slot (`ptr_valid_range_sized`); the parts of `ConcatLty` and the contents of
    `AsSliceLty` get sub-ranges;
  - a shared compound place (`shrblk_facts`): `prfn_blen` (`prfn_blen_vbsize`).
- **Definitions strengthened (internal, producers updated):** `shr_blocked_owned_b`
  (`⌜syn_sized 𝔄 ∧ length fbs = syn_bsize 𝔄⌝`), `rshr_blocked_owned_b` (`⌜length fbs = syn_vbsize x⌝`),
  `rblk_owned_b` (`⌜∀ π, length (bπ π) = syn_vbsize (place_rfn_wit lr)⌝`), `prfn_blen` (a structured
  struct: `length bs = syn_vbsize (prfn_wit r)` for any tail; a slice: also when it has no elements).
- **Done (`bmask_plug.v`):** the plug law of tree bytes per node (`bt_fill_replace`: a field replaced
  by a tree of the same length, earlier fields disjoint from it; `bt_mid_replace`, `bt_app_replace_l/r`,
  `bt_ptr_replace`), and `ltype_own_at o c v lt m p r fb := ∃ tπ, ⌜∀ π, bt_bytes (tπ π) = prfn_breg r fb π⌝
  ∗ ltype_obown …` with `own_node_at` (the pointee of a box is the place at its recorded bytes),
  `ltype_own_at_own`, `ltype_own_at_len` (at a valid range, `length fb = syn_vbsize (prfn_wit r)`),
  `ltype_obown_at`.
- **Next (step 2, the tree-level open/close of a context), proposed shape:** a tree-level frame
  `pctx_obgown o v K n pm m x ζm q r tπh tπ d g tid l` (as `pctx_ogown`, plus: the root tree `tπ` is the
  node tree built from the sibling trees and `tπh` at the struct/sum/union/slice steps, the box steps hold
  `ptr_bcell` and the pin of the inner region `∀ π, bt_bytes (pointee π) = prfn_breg (pctx_rfn K' …) bs π`,
  the union steps `urest_ok`/`ufield_ok`), so that
  `ltype_obown o false v (pctx_plug K lt) m (pctx_pat K p) (pctx_rfn K x ζm q r) tπ … ⊣⊢
   ∃ tπh, ltype_obown o false (pctx_hfat K v) lt (pctx_mode K m) p r tπh … ∗ pctx_obgown … r tπh tπ …`
  holds (no pin is lost: the frame depends on `r` and `tπh`). The frame-change lemma then takes the new
  hole `r'`, `tπh'` with `length (bt_bytes (tπh' π)) = length (bt_bytes (tπh π))` and the keep or the write
  condition of §8.4, and gives `pctx_obgown … r' tπh' tπ'` at `x` (keep) or at `pctx_bset K x 0 fb` (write),
  with `bt_bytes (tπ' π) = list_inserts (pctx_hole_offset K x) (bt_bytes (tπh' π)) (bt_bytes (tπ π))` inside the
  region: by `bt_*_replace` at each step (the disjointness of the earlier fields from `ltype_bown_len` and
  `pctx_hfits_valid`), `prfn_bmask_plug` + `pctx_rfn_bset` + `bpin_write`/`bpin_keep` at a box step,
  `upin_write`/`upin_keep` at a union step. `ltype_own_gplug` is then the `∃ tπ` of both sides at the
  callers that do not change the hole across a box/union, and the others use the frame-change lemma.

### 8.6 S3 (in progress): the tree-level frame of a context

- **Done (`typing/pctx_tree.v`, no admits):**
  - `pctx_obgown o v K n pm m x ζm q r tπh tπ d g tid l`: the rest of a place at byte trees (as
    `pctx_ogown`, plus the trees: struct steps hold the sibling trees and the struct tree is
    built from them and the kid's tree; box steps hold `ptr_bcell`, the pin of the pointee
    region and the mask plug fact `pctx_mplug`; union steps hold `urest_ok`, `ufield_pin`, the
    field tree length and `pctx_mplug`; slice steps the part trees). The pure length facts the
    change of the hole needs are recorded in the frame: at a struct step the kid fits in the
    padding and the earlier siblings are disjoint from it (`bt_before_disj`); at a right part
    the left part has `px_len * size` bytes. `pctx_mplug` is the plug law of the masks at the
    slot of the hole (`|tπh|`), stated for every hole refinement of the same metadata, so that
    `pctx_bset` (and a change of the hole) keeps it without bset lemmas for `pctx_hfits`.
  - `ltype_obown_gplug_close` (hole ∗ frame ⊢ plug), `ltype_obown_gplug_open` (plug ⊢ ∃ tπh,
    hole ∗ frame ∗ `|tπh| = syn_vbsize (pctx_get K x)`, for `prfn_pmeta r = syn_pmeta (pctx_get
    K x)` and `ptr_valid_range l (syn_vbsize x)`), `ltype_obown_plug_hole` (the hole without the
    frame), `pctx_obgown_self` (in a region, the root bytes contain the hole bytes at
    `pctx_hole_offset`).
  - `pctx_obgown_change` (the frame-change lemma): from `r, tπh` to `r', tπh'` (same metadata),
    at `pctx_xset K x ob` (`ob = None`: keep, `x`; `ob = Some fb`: write, `pctx_bset K x 0 fb`),
    under `hole_cond ob r r' tπh tπh'` (keep: new bytes = old bytes overlaid with the new mask,
    old prophetic positions prophetic in the new mask; write: new bytes = `prfn_breg r' fb`,
    `|fb| = |tπh|`), with the root bytes `list_inserts (pctx_hole_offset K x) …` in a region. Helpers:
    `prfn_bmask_noreg` (below a pointer the mask does not depend on the hole), `urest_ok_merge`,
    `ufield_pin_len`, `pctx_rpmeta_bset`, `pctx_mplug_change`, `ptr_bcell_change`.
  - Owned level: `pctx_obgownx` (`∃` root tree), `ltype_own_gplug_open` (for a hole refinement
    `lty_rfn lt (pctx_get K x) ζm q'`; the metadata fact comes from `ltype_own_gplug_pmeta`),
    `ltype_own_gplug_close`, `pctx_obgownx_change`; frame facts `pctx_obgownx_in/mode_le/
    hfat_kind/valid_gen` (through `pctx_obgownx_ogown`), `pctx_obgownx_depth_mono`,
    `pctx_obgown_pe_wp`, `wp_pctx_expr_bmask`, `wp_pctx_bexpr`.
- **Porting the callers of `ltype_own_gplug` (in progress).** Ported: place_own.v
  (`tctx_oplace_change_hole(_rel)`, `unblock_tctx_oplace`), place_fat.v
  (`tctx_oplace_change_fhole`, `vplace_ghost_oplace_fhole`). The conversions there are at the
  `Owned` level, so the `hole_cond None` of the new tree is admitted (`WIP-S4`; `WIP-S5` for the
  unblock, which writes the final bytes). Remaining callers: place_read.v, place_share.v,
  uniq_drop.v (reads: the hole is rebuilt at the `Owned` level; they need the hole at its tree,
  e.g. `res_bnode`, or a `WIP` keep condition), place_sum.v, place_res_ops.v, place_res_rslv.v,
  place_share_comp.v, place_res.v/place_write.v/place_forget(_gen).v (these change the type of
  the hole, `pctx_retype`/`pctx_reset`: they need a retype form of `pctx_obgown_change`, not
  written). When no caller is left, delete `ltype_own_gplug` (lpath.v, the two admits).
- **Planned simplification for S4.** The conversions of S4 keep the bytes and the masks of the
  hole; `hole_cond None` then needs `bytes tπh = bover (mask r |tπh|) (bytes tπh)`, which holds
  inside a region (from the pin, `pctx_obgown_self` and `pctx_mplug` with `r'' = r`) but not at
  the root region. A variant of `pctx_obgown_change` under "same tree bytes and same masks"
  (derive the keep condition at the box and union steps) would let the S4 conversions state only
  that.

### 8.7 S3 (in progress): the callers of the tree frame, retyping, and a flag

- **Ported to the tree frame** (`ltype_own_gplug_open(_pm/_len)`/`ltype_own_gplug_close`):
  place_read.v (`wp_vplace_racc_res`, `wp_vplace_racc_ores`) and place_share.v
  (`type_share_vplace_res`): the hole is read and rebuilt at its own tree (the pointer cell at
  `ptr_bcell`, `wp_ptr_load_bexpr`; the resolved leaf at its frozen bytes), no condition;
  place_res_ops.v (`unblock_tctx_oplace_res`): the hole is a pointer, whose tree has no byte
  prophecy (`hole_cond_nomask`); uniq_drop.v (`type_borrow_droppable_place_instr`): retyped,
  the new blocked leaf is at its byte prophecy (`hole_kcond_proph`, `ltype_obown_blocked_bytes`).
  With an admitted keep condition (the conversion is at the `Owned` level): place_res_rslv.v
  (resolution, WIP-S5), place_share_comp.v (`unblock_tctx_oplace_comp`, WIP-S4), place_res.v
  (`type_case_oplace_res`, `type_oplace_res_uniq_to_shr_instr`, WIP-S4), place_write.v
  (`wp_vplace_wacc_own`, WIP-S5: the write mode with the bytes of the store), place_forget.v
  (`tctx_oplace_moved_uninit`, see the flag below). Left on `ltype_own_gplug`:
  place_forget_gen.v (`type_forget_oplace_uninit_gen_instr`, flag below; its hole may be unsized).
- **Retyping** (new file `typing/pctx_retype.v`, no admits): for `pctx_nosum K`, sized holes of
  the same layout: `prfn_bmask_retype` (the masks of `pctx_rfn (pctx_retype K 𝔅') (pctx_reset K
  x y)` are those of `K` outside the slot of the hole), `pctx_obgown_retype` (keep mode, under
  `hole_kcond`, the keep condition for a hole of another type), `ltype_own_gplug_close_retype`.
  The slot of the hole at a box step is recovered from the validity of the pointee
  (`pctx_hfits_valid`) and the length of the root tree of a field-only frame
  (`pctx_obgown_len_in_region`).
  Also there: `pctx_obgown_change_same` (the variant of §8.6 "planned simplification for S4"):
  a new hole at the same tree bytes and with the same masks gives the frame at `x` with the same
  root bytes, without any overlay condition (every pin keeps both sides; `pctx_mplug_same`). The
  S4 conversions at trees then only have to preserve the tree bytes and the masks of the hole.
- **Flag (public statement, decision needed): forgetting into uninitialized memory.**
  `type_forget_oplace_uninit_instr` (place_forget.v) and `type_forget_oplace_uninit_gen_instr`
  (place_forget_gen.v) keep the root value `(x.1.1, pctx_reset K x.1.2 …)`, i.e. the bytes
  recorded by the root box and the boxes of `K`. The forgotten place's tree has the fancy bytes
  of its leaves (cells included); the new `OfTy ↯`/`OfTy (uninit …)` leaf has the plain bytes
  of the memory (`syn_fbytes_uninit`: uninitialized fancy bytes are plain), which differ when
  the place had cells (the cells are dropped). With the pins, the boxes above must record the
  new bytes, so these posts must change (they are not in the approved list of §3.4). The same
  holds for the internal `tctx_oplace_moved_uninit` (a moved-out leaf's witness may contain
  cells; its memory is plain bytes). Options:
  - (a) (rec) as R4: the posts write the plain bytes of the memory above the hole,
    `∀ bs, length bs = … → post -[((x.1.1, pctx_bset (pctx_retype K _) (pctx_reset K x.1.2 …) 0
    (inr <$> bs)) …)]` (with the root bytes, `pctx_bset (POwn n …)`). Exact for places without
    cells (`bs` are then the old bytes).
  - (b) a `NoCell` premise on the forgotten type: the old tree bytes are then the plain memory
    bytes and the keep mode applies; the statements keep their posts (a stronger premise).
  - (c) keep the cells in the uninitialized leaf (not dropped): needs an uninitialized type
    whose fancy bytes may hold cells; changes `uninit`.

### 8.8 S3/S5 (in progress): retyping in write mode, the forget rules

- **Decision (a) for the forget rules, implemented.** `type_forget_oplace_uninit_instr`
  (place_forget.v), `type_forget_oplace_uninit_gen_instr` (place_forget_gen.v) and the internal
  `tctx_oplace_moved_uninit` keep their premises and programs; their posts become
  `λ post '-[x], λ mask π, ∀ bs, length bs = N → post -[(pctx_bset (POwn n (pctx_retype K 𝔅'))
  (x.1.1, pctx_reset K x.1.2 y) 0 (inr <$> bs), x.2)] mask π` with `N = syn_bsize 𝔅` (sized rule)
  or `N = syn_vbsize (pctx_get K x.1.2)` (general rule), `y` the new uninitialized value: the root
  and the boxes above the hole record the plain bytes of the memory of the forgotten place. For a
  place without cells these are its old bytes; no separate cell-free corollary was added (it
  needs the exactness of the old tree bytes, `prfn_bexact`, not yet available at the `Owned`
  level). Examples updated: examples/place_forget.v (`forget_struct_uninit`,
  `forget_struct_box_uninit`, `forget_slice_uninit`, `forget_slice_place_uninit`; at `PHole` the
  root bytes are `list_inserts 0 (inr <$> bs) x.1.1.2`); examples/drop_box.v unchanged.
- **Retyping in both modes** (`pctx_retype.v`): `hole_rcond ob r r' tπh tπh'` (keep: `hole_kcond`;
  write: new bytes `prfn_breg r' fb`, `|fb| = |tπh|`), `pctx_obgown_retype_gen` (the frame at
  `pctx_xset (pctx_retype K 𝔅') (pctx_reset K x y) ob`, for holes of any size: the facts of the new
  hole as a root follow from those of the old one, as in `pctx_own_reset_gen0`;
  `pctx_root_okm_retype`, `pctx_obgown_slot`), `pctx_obgown_retype` is its sized keep corollary;
  `ltype_obown_gplug_close_retype` (close at a new hole at its tree), `ltype_obown_ofty_plain`
  (the tree of a leaf of a type whose values are MiniRust values has plain bytes),
  `syn_pmeta_bset_nosum`, `pctx_thin_ptr_bset`, `pctx_nosum_retype`, `oroot_okm_retype_sized`.
  `pctx_sized_nohole`/`pctx_root_sized_nohole` moved there from place_forget_gen.v.
- `ltype_own_gplug` (lpath.v, with its two admits) is deleted: no caller is left.
- The root box (`vroot_own`) still has no pin, so the root bytes written by the forget posts are
  not yet checked by the interpretation; they are where the root pin will need them.

### 8.9 S3 (in progress): the accessor at byte trees

- **The access is at byte trees** (`pctx_acc.v`, no admits in its proofs). `pctx_gacc_stmt K o v lt`
  takes the root at its tree (`ltype_obown … tπ`, with `ptr_valid_range l (syn_vbsize x)` when the
  hole is in the region of the root, `pctx_in_region K`); `pctx_gacc_res` gives the hole at its tree
  `tπh` in `Owned` mode (`hole_bown`; in `Uniq` mode, the whole referent of a unique borrow, the
  referent as before) and the pointer cells at their bytes `bss` (`pctx_bptrs`, a version of
  `pctx_ptrs` with `ptr_vcell_at`: the bytes of a pointer are recorded in the region that contains
  it, so they must come back unchanged). `pctx_gcloser` takes `ob` and the new hole at a tree
  `tπh'` with `hole_ok` (= `hole_cond ob` in `Owned` mode, nothing in `Uniq` mode) and closes the
  root at `pctx_rfn K (pctx_xset K x ob) ζm q r'`, at a tree with `pctx_rbytes` (the hole's new
  bytes at `pctx_hole_offset` in a region; otherwise the same bytes).
- **Proof structure.** A context in a region (`pctx_in_region`) is accessed through its frame
  (`pctx_gacc_reg`: `ltype_obown_gplug_open`, `pctx_obgown_change`, `ltype_obown_gplug_close`, via
  `pctx_gclose_frame`); so is the pointee of an owned pointer whose context below is in its region
  (`pctx_gacc_own_reg`: the frame of `POwn n K` is rebuilt at closing, its cell given out as
  `bss = [bs0]`). All other steps (`pctx_acc_own`, `_sum`, `_union`, `_concat_l/r`, `_elem`,
  `_asslice`, `pctx_gacc_field`, `_opened`) have a context below that is not in a region, where the
  bytes are kept and the pins follow from `prfn_bmask_noreg` and `xset_masks`. Unique borrows:
  `pctx_acc_ubody` (its body is accessed at its tree, the validity of the referent from
  `ty_vvalid`), `pctx_acc_uniq_hole`, `pctx_acc_uniq_cpd`. New facts: `pctx_rfn_rsv_bset`,
  `pctx_rfn_sem_bset`, `pctx_rfn_xset_facts`, `pctx_thin_ptr_xset`, `syn_pmeta_xset`, `xset_*`.
- `PctxNoRef` (`pctx_tree.v`): the frame lemmas `ltype_obown_gplug_open/close`,
  `ltype_obown_plug_hole` hold below opened nodes too (owned paths are an instance).
- **Places rooted at a value**: `vroot_bacc_own`, `vroot_bacc_uniq(_hole/_cpd)`,
  `vroot_bacc_gen(_olft/_blft)` give `pctx_vbacc_res` (closer `pctx_vbcloser`, same shape at the
  hole's fat position `pctx_vfat`, cells `pctx_vbptrs`, root at `pctx_vrfn K (pctx_xset K x ob)`).
  The old `pctx_vacc_fres`/`pctx_vfcloser` (hole without tree) are derived through the single
  admitted bridge `pctx_vbacc_res_fres` (WIP-S3) until the callers are ported.

### 8.10 S3 (in progress): porting the callers of the accesses to byte trees

- **The keep condition also allows the same bytes and masks.** `hole_cond None` (pctx_tree.v) is
  now `hole_ocond None ∨ hole_same` (`hole_ocond` is the old overlay condition; `hole_same r r'
  tπh tπh'`: same tree bytes and same masks). Reason: a hole given back unchanged (a read, a
  share of a shared-blocked leaf) must close without any fact on its bytes, and the overlay
  condition `bytes = bover (mask r) bytes` fails for an unblocked leaf at a prophetic refinement
  (constant bytes) and for a moved-out leaf. `pctx_obgown_change` handles both cases
  (`pctx_obgown_ochange` + `pctx_obgown_change_same`, which moved from pctx_retype.v to
  pctx_tree.v); `hole_cond_same : hole_cond None r r tπh tπh`. Internal; no public change.
- **Caller-side tools** (pctx_acc.v): `pctx_bptrs_pe_wp`, `wp_ptr_cell_at_load`,
  `wp_pctx_vbptrs/vbptr/vfbptrs/vbb`, `pctx_vbptrs_valid/uend_valid/uend_vsized`; the closer and
  result are generic in the fat flag (`pctx_vbcloser_gen vf`, `pctx_vbacc_res_gen vf`;
  `pctx_vbcloser`/`pctx_vbacc_res` at `pctx_vfat K`); sized accesses `vroot_bacc(_olft/_blft)`
  at flag `false` via `ltype_obown_sized`, `rleaf_bown_sized`, `hole_bown_sized`,
  `pctx_vbacc_res_sized`. place_puniq.v: `pctx_vbptrs_ltail_valid`, `wp_pctx_vlfbptrs`,
  `wp_pctx_bptrs`, `wp_pctx_bptr`; `pctx_beval` (internal premise of the borrow lemmas) now
  takes the cells at their bytes (`pctx_vbptrs`). place_shr.v: `ofty_owned_share_at` (the
  shared-blocked leaf at the bytes of the leaf). place_two_phase.v: `rsv_blocked_weaken_hbown`.
- **Ported** (no admits): place_share.v (all four accesses), place_read.v
  (`wp_vplace_racc_noshr`), place_two_phase.v (all four), place_puniq.v (`borrow_wp_owned`,
  `borrow_wp_uniq`, `borrow_wp_fat`). Recipe: `vroot_bacc*` with `(G' dh gh tπh bss)`; in Owned
  mode unfold `hole_bown`, `iSimpl`, destruct the leaf at its tree (`bπ Htπ …`); give the closer
  `None tπh'` and prove `hole_ok` (`hole_cond_same` when the hole is kept; for a new blocked or
  reserved leaf at its byte prophecy `left; apply hole_kcond_proph`); in Uniq mode `hole_ok` is
  `True`. Split `iEval (rewrite … //) in "H". iEval (rewrite /hole_bown) in "H".` (in one
  `iEval` with `;` the unfolding does not happen).
- **Left on the bridge `pctx_vbacc_res_fres`** (each needs S4 or S5 work, not mechanical):
  conversions at the Owned level (`vplace_conv*`/`fhole_conv`: place_opened.v, place_slice_uniq.v,
  place_puniq.v:183, place_fat.v, place_deep.v `type_case_vplace_deep`, place_res_rslv.v); the
  compound read/share/unblock (`vroot_acc_cpd(_fat)`, place_read.v/place_share_comp.v: needs a
  tree-level `crleaf_owned_read`, i.e. `crleaf_read_gen` at `ltype_obown`); the writes
  (`vplace_leaf_acc`, `wp_vplace_wacc`, place_write.v/place_memcpy.v/place_union.v: write mode,
  S5 posts); the unblocks of Blocked leaves in Owned mode (place_puniq.v ~1036/1909,
  place_own.v:402: S5 `vplace_blk_finb`); place_pshr.v:875 and place_forget.v:295 (mechanical:
  the cell of a shared reference at `bytes_frz` ↔ `ptr_vcell_at`, `bytes_frz_at_thin_ptr`).

### 8.11 S3/S4 (in progress): compound accesses, compound unblocks, forget into a moved-out leaf

- **Ported to byte trees** (no admits): place_pshr.v `wp_pshr_open_val` (the cell of the shared
  reference at its bytes, `bytes_frz_at_thin_ptr_gen`), place_forget.v `type_forget_place_instr`,
  place_puniq.v (the Uniq-mode unblock of a Blocked leaf, the shared-blocked unblock in both modes:
  `unblock_shr_blocked_bkind`, `hole_ok_same`), place_read.v and place_share_comp.v (all compound
  accesses).
- **Forget into a moved-out leaf.** `type_forget_place_instr` keeps its statement: the tree of a
  place that owns its bytes (`lty_fg`) at an unblocked refinement has constant bytes related to a
  value and empty masks (`ltype_obown_fgw`, place_forget.v), so the moved-out leaf takes these
  bytes as its witness (`moved_wit`), and the keep condition holds (`bover_none`, empty masks). The
  value of the leaf is that value (the rule's post quantifies over it).
- **Compound accesses at trees** (place_read.v): `vroot_bacc_cpd_fat`/`vroot_bacc_cpd` (closer
  `pctx_vbccloser vf`: the new compound hole at a tree with `hole_ok … None`), the compound read
  `crleaf_bread_gen`/`crleaf_bown_read` (the place comes back at the same tree),
  `ltype_obown_asslice_sshape`, `big_sepL2_cread`. The old `vroot_acc_cpd(_fat)`,
  `pctx_vccloser(_gen)`, `crleaf_read_gen`, `crleaf_owned_read` are deleted.
- **Compound unblocks at trees** (place_share_comp.v): `cunblk_bown_gen`/`cunblk_bown` (the
  unblocked place keeps the tree of the shared-blocked node; below a box the pin of the pointee is
  kept as is), `unblock_shr_blocked_bown`; `cunblk_vown` is derived. This removes the admits of the
  box case of the compound unblock and of `unblock_tctx_oplace_comp` (whose frame is now kept as
  is: same refinement, same tree).
- **S4 started: conversions of places rooted at an owned location at trees** (place_own.v):
  `hole_bconv v m lt lt' f` (a conversion of the hole at its byte tree that gives the new tree with
  `hole_cond None`), `hole_cond_same_bytes` (same tree bytes and same masks suffice),
  `tctx_oplace_change_bhole(_rel)` (no admit; the `_rel` form also gives `pctx_in`). Instances:
  structs (`struct_ofty_bconv`, `struct_bconv_ofty`; `struct_ofty_frz_bown`/`struct_bown_ofty_frz`
  moved from place_shrblk_conv.v and generalized to any `o`; `struct_bmask_none`,
  `prfn_bmask_fields_in`), boxes (`ownptr_ofty_unfold_bown1`, `ownptr_ofty_fold_bown_m`: the leaf
  of a box has the bytes of its pointer cell, the box node the same bytes), sums
  (`sum_ofty_bown_rfn`, place_sum.v), resolved leaves (`res_bleaf_to_ofty`, place_res.v). Ported:
  `tctx_{un,}fold_oplace_struct`, `tctx_{un,}fold_oplace_own`, `tctx_fold_oplace_sum`,
  `tctx_oplace_res_to_ofty`. The old `tctx_oplace_change_hole(_rel)` (admitted keep condition) stay
  only for slice_own_place.v (`tctx_oplace_own_slice_{un,}fold`, through `ownptr_fat_conv`).

### 8.12 S4 (in progress): conversions of owned-rooted places at trees, done

- **`fhole_conv` is at byte trees** (slice_own_place.v): a conversion of a hole at a fat position
  in `Owned` mode takes the hole at a tree `tπ` and gives the new hole at a tree `tπ'` with
  `hole_cond None` (same value). This is the change of §4.4 for the premise of
  `type_change_vplace_own_fat_instr` and of the place_fat.v rules (the definition is a side
  condition listed in the interface; its instances are the library's). Instances at trees:
  slices (`fhole_conv_slice_unfold/_fold`, via `slice_ofty_bown_gen`/`slice_bown_ofty_gen`,
  `prfn_bmask_slice_in`), structs with a slice tail (`fhole_conv_tstruct_unfold/_fold`;
  `tstruct_fat_bown_l/_r` now at any mode `m`, the latter with the bytes of the tree), the tail
  of such a struct (`fhole_conv_tail_to_slice`/`fhole_conv_slice_to_tail`, via
  `tstruct_tail_slice_bown`/`tstruct_slice_tail_bown`, `tstruct_tail_bmask`), box nodes
  (`fhole_conv_own_fat`).
- **`ownptr_fat_conv` at trees**: the pointee of the box is opened at its tree and closed through
  the frame of `POwn n K2` (`pctx_gclose_frame`, as in `pctx_gacc_own_reg`), which keeps the pin;
  the box tree keeps the bytes of its pointer cell (`ownptr_fat_hole_cond`). `ownptr_fat_conv_own`
  is the `Owned`-level corollary (used by the `Owned` branch of `vplace_conv_own_fat` until the
  value-rooted conversions are at trees). `ownptr_slice_own` is replaced by the `hole_bconv`
  instances `ownptr_slice_unfold_bconv`/`ownptr_slice_fold_bconv`.
- **`tctx_oplace_change_fhole`, `vplace_ghost_oplace_fhole`** (place_fat.v): their conversion
  premise is at trees (hole at `tπ`, new tree with `hole_cond None`, same value), as for
  `tctx_oplace_change_bhole`. The old `tctx_oplace_change_hole(_rel)` are deleted.
- **Case analysis on sums at trees**: `type_case_oplace` (place_sum.v) and `type_case_oplace_res`
  (place_res.v) read the discriminant from the frozen bytes of the leaf (`wp_get_discr_frz`) and
  build the sum place at a tree with the same bytes (`ofty_sum_bown`, `res_sum_bown`,
  `prfn_bmask_sum_ofty`). `type_oplace_res_uniq_to_shr_instr` converts the resolved borrow at its
  tree (`res_bleaf_uniq_to_shr`: the shared reference keeps the bytes of the pointer) and closes
  with `ltype_obown_gplug_close_retype` in keep mode.
- Left admitted (5 lemmas): the bridge `pctx_vbacc_res_fres` (WIP-S3, for the value-rooted
  conversions and the writes), `unblock_tctx_oplace` (place_own.v, S5), the resolution of
  place_res_rslv.v (S5), R1 (place_union.v, S5), the write (place_write.v, S5).

### 8.13 S4 (in progress): value-rooted conversions at trees, started

- **Tree-level conversion of the hole of a place rooted at a value** (place_puniq.v):
  `vplace_bconv_pre K lt lt' P f` (and `vplace_bconv` = `_pre` at `λ _, True`, the sized
  `vplace_bsconv` with `vplace_bconv_sized`) takes the hole as `hole_bown false (pctx_vfat K)`
  at a tree `tπh` and gives the new tree `tπh'` before the token view shift, with
  `⌜hole_ok (pctx_kind K (Owned 0) x) None r r' tπh tπh'⌝` (§4.4). Generic rules without the
  bridge: `vplace_ghost_bchange_pre`, `type_change_vplace_bpre_instr`, `vplace_ghost_bchange`,
  `type_change_vplace_binstr` (through `vroot_bacc_gen` and `pctx_vbcloser`). In `Uniq` mode the
  hole has no tree, so an old conversion is one at trees there (`vplace_bconv_pre_of_uniq`,
  `vplace_bconv_of_uniq`): Uniq-only instances need no change.
- **Ported instances** (the old ones deleted): structs (`vplace_bconv_struct_unfold/_fold`),
  unique borrows in `Owned` mode (`vplace_bconv_uniq_unfold_own/_fold_own` via
  `uniq_ofty_unfold_bown`/`uniq_ofty_fold_bown`: the node has the bytes of the pointer) and
  their combinations `vplace_bconv_uniq_unfold/_fold`, boxes in `Owned` mode
  (`vplace_bconv_own_unfold/_fold`); their rules (`ghost_{un,}fold_vplace_struct`,
  `ghost_{un,}fold_vplace_uniq`, `ghost_{un,}fold_vplace_own_any` of place_proj_cases.v) use
  `vplace_ghost_bchange`. The `b` names are transitional: once every instance is ported, the old
  definitions and rules are deleted and the `b` ones take the old names (the public rule
  `type_change_vplace_instr` then has the tree-level premise, §4.4).

### 8.14 S4 (in progress): value-rooted conversions at trees, instances

- **Generic conversions at trees, defined in place.** `vplace_conv_gen` (place_slice_uniq.v) and
  `vplace_conv_r` (place_opened.v) now take the hole as `hole_bown` at a tree `tπh` and give the
  new tree with `hole_ok … None` (as `vplace_bconv`); their rules (`vplace_ghost_change_gen`,
  `type_change_vplace_gen_instr`, `type_change_vplace_ctx_instr`) use `vroot_bacc_gen` and
  `pctx_vbcloser`. `vhole_conv` (place_proj_cases.v), `uniq_hole_conv_slice`,
  `uniq_hole_conv_asslice` and `opened_conv` take their `Owned` conversions at trees, keeping
  the tree (§4.4; these are premises of public rules: `type_vplace_*slice*_instr`,
  `type_change_opened_vplace_instr`).
- **Sub-slice conversions keep the tree** (place_slice.v): `concats_bconv`,
  `asslice_concats_bconv`, `slice_split_bconv`/`slice_join_bconv` (the elements' trees are split
  or joined, `bt_concat_app`), `slice_to_array_bconv`/`array_to_slice_bconv`;
  `ltype_obown_concat_sshape`, `ltype_obown_slice`, `ltype_obown_array_ofty`;
  `ltype_obown_asslice_sshape` moved here from place_read.v.
- **Instances ported** (Owned branches at trees with `hole_cond_same_bytes`; Uniq-only ones
  wrapped with `vplace_bconv_of_uniq`): sums (place_deep.v `vplace_bconv_sum_fold`), shared
  references (`vplace_bconv_same`: same tree and refinement), arrays as slice places
  (`ofty_array_frz_bown`/`asslice_bown_ofty_array_frz` moved to place_slice_uniq.v, any `o`),
  unions R2/R3 (`union_ofty_unfold_bown_m`/`union_ofty_fold_bown_m`, mode `m`), the fat box
  node (`vplace_bconv_own_fat` via `ownptr_fat_conv`), tstruct/tail Uniq ones, opened
  open/close/change, shared-blocked struct/array fold/unfold (`shrblk_leaf_unfold/_fold` at
  trees; `prfn_lconv` also requires empty masks).
- **Callers moved off the bridge**: `type_case_vplace_deep` (place_deep.v, reads the
  discriminant from the frozen bytes), the fat-position shares of place_fat.v (leaf, shared-
  blocked, reserved; `rofty_owned_share_at` in place_root.v).
- Still on the bridge (all S5): `vplace_leaf_acc` (place_deep.v) and the writes
  (place_write.v, place_memcpy.v, place_union.v), `unblock_tctx_oplace` (place_own.v),
  place_res_rslv.v. Still on the old `vplace_conv`/`vplace_conv_pre`: R1 and R4 (S5) and the
  Uniq-only instances (through `vplace_bconv_of_uniq`).
- **F3 holds**: `wp_val_cells_store_frz` (value_ctx.v) gives the frozen bytes of a typed store,
  the canonical ones (`syn_cfbytes`) for a value without cells (`wp_gtransit_store_c`,
  gmb_cells.v: the exact contents are `fb_mix (fv_fbytes m fv) (encode_value m v)`).

### 8.15 S5 (in progress): writes at byte trees

- **The write closer takes the frozen bytes of the new value.** `vplace_wcloser` (place_write.v)
  takes `bytes_frz ty' l y' fb` and closes the place at `pctx_bset K' (f x₀ y') 0 fb` (write mode
  `Some fb`); `vplace_leaf_acc`/`vplace_leaf_closer` (place_deep.v) are at byte trees
  (`vroot_bacc`, the new leaf at `bt_leaf fb`, `hole_cond (Some fb)`), as are
  `wp_vplace_wacc_dead` and `wp_vplace_wacc_own` (same type: `pctx_obgownx_change … (Some fb)`;
  retyping: `ltype_obown_gplug_close_retype … (Some fb)`). The two admits of place_write.v are gone.
  Pure laws (place_write.v): `pctx_hole_offset_set`, `pctx_in_bset`, `pctx_bset_set` (writing bytes
  above the hole commutes with setting the hole, for `pctx_in K x`), `pset_pset`,
  `parray_set_indep`.
- **`type_write_place_instr`** (§3.2.1, approved shape): post
  `Φ (pctx_get K x.1) π → ∀ fb, syn_sbytes b fb → post -[(pctx_bset K' (f x.1 b) 0 fb, x.2)]`, with
  `syn_sbytes x fb := syn_vfbytes_ok x fb ∧ ∀ fv, syn_fval x = Some fv → fv_cells fv = [] → fb =
  syn_cfbytes x` (from `wp_val_cells_store_frz`). Corollary `type_write_place_nocell_instr`
  (`NoCell 𝔅'`, bytes `syn_cfbytes b`, no binder; `syn_sbytes_nocell`).
  `type_write_proj_instr`: `Φ … → ∀ fb, syn_sbytes b fb → ∀ x1, pctx_meq K' K (pctx_bset
  (pctx_app K K') (pctx_set K x.1 (s …)) 0 fb) x1 → …`.
- **memcpy** (both rules): post `Φ … → ∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb → post
  -[(pctx_bset Kd' (fd xd.1 (pctx_get Ks xs.1)) 0 fb, xd.2); xs]`. The E-9 conjunct
  (`pctx_bget Ks xs.1 = Some fb'' → fb = fb''`) is NOT added: it is false for a reserved-blocked
  source leaf (`lty_rleaf_rsvblk`, allowed by `type_memcpy_copy_place_instr`) in the region of a
  box: such a leaf is prophetic (`PlaceProph`, mask `Some`), so the pin leaves the box's recorded
  bytes at its slot unconstrained, while the copied bytes are the memory bytes. Open decision
  (reported): restrict E-9 to sources without byte prophecies, or drop it.
- **U-6** (`type_write_union_field_instr`): post `… ∀ fb, syn_fbytes_ok b fb → is_Some … →
  post -[(pctx_bset K (pctx_set K x.1 u') (union_offset UL 𝔄l i) fb, x.2)]` (the approved shape;
  `syn_fbytes_ok` is kept, `syn_sbytes` would be more precise). One admitted step (WIP-S5): the
  closer writes the whole frozen bytes `FB` of the new union at offset 0, and
  `pctx_bset K X 0 FB = pctx_bset K X (union_offset i) fb` needs (a) a frozen-bytes form of
  `cbytes_union_fold` (`FB` = old bytes with `fb` at the field) and (b) the agreement of the
  records above the hole with the old bytes of a hole without byte prophecies
  (`pctx_bset K x 0 fbh = x` for such a hole; a property of the tree frame, by induction on K).
- **R3 exact** (`type_fold_{v,o}place_union_instr`): post `∀ z, (pctx_get K x.1).2 -!! i = Some z →
  post -[(pctx_set K x.1 ((pctx_get K x.1).1, ponly i (Some z)), x.2)]`: the field pin with an
  empty mask gives `union_merge rc i fb = rc` (`union_ofty_fold_bown(_m)`, `uover_none`).

### 8.16 Reserved-blocked leaves keep their bytes (handover UPDATE 14): analysis, stopped for a decision

- **Approval recorded.** The user approved the conversion premises restated at byte trees
  (`fhole_conv`, `vhole_conv`, `opened_conv`, `uniq_hole_conv_slice`/`_asslice`, `vplace_conv_gen`,
  `vplace_conv_r`, the premise of `tctx_oplace_change_fhole`).
- **Finding 1 (soundness): the denotation of the bytes at a reserved leaf must stay prophetic.** Once
  the resolution rules lose `lty_bfree` (approved, §3.2.9), `tctx_drop_vplace_uniq` and the other
  resolutions accept `UniqLty (OwnPtrLty n (… RsvBlocked ty α κ' …)) κ`: `lty_blk_plain` and
  `lty_nblkin` admit a reserved leaf below a box. The prophecy of the outer borrow is then resolved
  to `prfn_den`, whose box bytes must be the bytes the lender finds at the end of `κ`: those written
  by the reservation after its activation, i.e. the byte prophecy `PlaceGhostB` of the leaf, not the
  current bytes. So "not updated to the prophecized value until the end of the reservation" can only
  hold for the recorded bytes (the pins), not for `prfn_den`/`prfn_den_bt`. (The alternative, the
  current bytes in the denotation, needs resolution premises that exclude live reservations in box
  and union regions: a stronger public premise, not proposed.)
- **Finding 2: the pins cannot distinguish a reserved leaf today.** Both `Blocked` and `RsvBlocked`
  are refined as `PlaceGhost x (blk_lookup ζm q)` (lpath.v `lty_rfn`), and the masks
  (`prfn_bmask`) and the byte trees read only the refinement. Two designs:
  - **(A) A distinct refinement, the tree at the current bytes.** New constructor
    `PlaceRsv x₀ f fb` of `place_rfn` (current value `x₀`, final value `f`, final bytes `fb`),
    `lty_rfn (RsvBlocked …) = inl (PlaceRsv x f fb)`, `place_rfn_bmask (PlaceRsv …) = None`, the
    leaf's byte state = its current (frozen) bytes, with the blocked part kept inside at `fb` for
    the activation (`PlaceRsv` → `PlaceProph`, keep mode: `bover` of the new mask). Because of
    finding 1, `prfn_den`, `prfn_den_bt` and `ltype_bown_obs` must overlay the final bytes at the
    `PlaceRsv` leaves (`pbrel (prfn_den_b r tπ π) (bover (prfn_bmask (prfn_act r) …) (bt_bytes …))`,
    `prfn_act` turning `PlaceRsv` into `PlaceProph`), and so must the byte state of the controller of
    a unique body with a reserved leaf (its bytes are related to its prophetic value). Touches every
    match on `place_rfn`, the denotation laws (lstate.v, bytes_layout.v), all node cases of
    bown_obs.v, `cpd_state`/`prfn_bok`. No public statement changes.
  - **(B) Same refinement, the current bytes as a marker in the tree (recommended).** The tree of a
    reserved leaf is `BT fb [(0, bt_leaf cur)]` (bytes: the final bytes, as today; one kid: the
    current bytes), the pins get a second conjunct `prfn_rpin r' tπ' bs` ("at each reserved leaf
    (a leaf refinement whose tree has a kid), the recorded bytes at its slot are the bytes of the
    kid"), and the leaf owns its current bytes `cur` (guard of `vbytes_frz … cur` in its shared
    view, for E-9). `prfn_bmask`, `prfn_den`, `prfn_den_bt`, `prfn_bexact`, `ltype_bown_obs`, the
    controllers and `place_rfn` are unchanged; the work is in the pin infrastructure: the rpin plug
    law (bmask_plug.v), its maintenance by the frame changes (`pctx_obgown_change`, write/keep/retype,
    `hole_cond`: a new hole keeps or re-establishes the rpin), the leaf lemmas that assume
    `tπ = bt_leaf …` at a `RsvBlocked` leaf, the two-phase creation (the new marker is the old leaf
    bytes, equal to the recorded slice by the old pin) and the activation (the marker is dropped:
    same bytes, same masks). No public statement changes.
- **Finding 3: E-9 needs more than the reserved leaves.** The copy reads the bytes guarded by the
  source leaf, the post compares them with the recorded bytes `pctx_bget Ks xs.1`. Needed, in both
  designs: (i) a frame lemma: for a hole without byte prophecies (mask `None`, or a reserved marker in
  (B)), `pctx_bget K n x = Some (bytes of the hole)` (the same lemma closes the admitted U-6 step,
  §8.15); (ii) `wp_vplace_racc` giving the guard at those exact bytes; (iii) for shared-blocked
  sources, `shr_blocked_owned_b`/`rshr_blocked_owned_b` (and `shr_zsview` for compound sources) must
  guard exactly the bytes of their byte state (today the guarded bytes are existential, "need not be
  `fbs`", because of `shrblk_leaf_fold`), and their producers re-proven; (iv) for a `Copy` (cell-free)
  type, the frozen fancy bytes of the destination are determined by the copied plain bytes
  (`inr <$> bs`), to check. All internal; E-9 is not known to be false for any source after (A)/(B)
  and (iii).

### 8.17 Design (B) for reserved leaves (approved, handover UPDATE 16): implementation

- **Decision recorded.** Reserved leaves keep their current (frozen) bytes in the recorded bytes
  and the pins; `prfn_den`/`prfn_den_bt` keep the byte prophecy (finding 1 of §8.16). Same
  refinement as `Blocked` (`PlaceGhost`); the leaf's tree carries the current bytes as a marker.
- **Definitions (bytes_layout.v).** `bt_mark n t` (the bytes of the kid at offset 0 of a leaf
  tree, fitted to `n`, if the tree has a kid inside its bytes), `place_rfn_rmark` (marks only at
  prophetic leaves), `prfn_rmark r t n` (the marks of a region, at the slices and slots of
  `prfn_bmask`/`prfn_den_bt`; `None` at box and unique-borrow nodes: a pointer ends the region),
  `bmark_ok mk bs := bover mk bs = bs`. Laws: `length_prfn_rmark`, `prfn_rmark_norm`,
  `prfn_rmark_nokids` (a tree without kids has no marks).
- **Leaf (ltype.v).** `rsv_bleaf`: tree `BT bπ [(0, bt_leaf cur)]` with `length cur = length bπ`;
  `ltype_obown (RsvBlocked …)` is `rsv_bleaf` outside the core interpretation, `bleaf` in it.
- **Second pin.** `own_node`/`own_bnode`: `∀ π, bmark_ok (prfn_rmark r' (tπ' π) (length bs)) bs`,
  next to the first pin. Unions get no second pin: `pctx_bget` (E-9) reads only the nearest box.
- **Maintenance (planned).** The POwn step of `pctx_obgown` carries the second pin; the change
  lemmas (`pctx_obgown_ochange`, `_change_same`, `pctx_obgown_retype_gen`) return the marks of the
  new region tree as `list_inserts (pctx_hole_offset K x) (marks of the new hole) (old marks)` (in a
  region), so the pin is re-established from the hole condition, which gets a conjunct
  `hole_rpin ob r r' tπh tπh'`: write mode `bmark_ok (prfn_rmark r' (tπh' π) (length fb)) fb`; keep
  mode: every slot `bs` of the hole's length that satisfies the old pins of the hole
  (`bover (mask r) bs = bt_bytes (tπh π)` and `bmark_ok (marks r tπh) bs`) satisfies
  `bmark_ok (marks r' tπh') bs` (covers same trees, new holes without marks, and the creation
  of a reservation, whose marker is the old unblocked bytes = the recorded slot). The slicing of
  the struct trees of the frame needs the lengths of all field trees and the disjointness of all
  field slots (not only the earlier ones, as for the bytes): the GPField step of the frame gets
  these facts at its creation (`ltype_obown_gplug_open`, from validity).

### 8.18 Design (B): positional marks (deviation of representation), maintenance done

- **Deviation (internal representation, no statement change).** The current bytes of a reserved
  leaf are not a kid of its tree but a third, positional component of byte trees:
  `btree := BT bytes kids rmk`, `bt_marks t` (the marks at the length of the bytes, `None`
  elsewhere). Reserved leaf: `rsv_bleaf` at `BT bπ [] (Some <$> cur)`; leaves, pointers, slices
  and `bt_norm` have no marks; nodes combine the marks of their children like their bytes
  (`bt_fill`: `fill_fields` of the children's marks; `bt_mid`, `bt_app`, `bt_concat`). Reason:
  with kid markers, the marks of a region (`prfn_rmark`) had to be read through the refinement and
  the slices of the tree, so the frame changes needed the lengths of all field trees and the
  disjointness of all slots in every frame step (not stored there); positional marks have the
  same plug laws as the bytes (`bt_fill_mreplace`, `bt_mid_mreplace`, `bt_app_mreplace_l/r`,
  `pctx_obgown_mself`), proven exactly like them. `prfn_rmark`/`bt_mark`/`place_rfn_rmark`
  are deleted. Denotations (`prfn_den_bt`, slices) ignore the marks.
- **Second pins.** Box: `∀ π, bmark_ok (bt_marks (tπ' π)) bs` (`own_node`, `own_bnode`, POwn
  step of the frame). Union (handover UPDATE 18): `umark_ok UL 𝔅l i rc tπ' := ∀ π, uover
  (union_chs UL 𝔅l) rc (union_offset UL 𝔅l i) (bt_marks (tπ' π)) = rc` (`union_node`,
  `union_bnode`, PUnion step of the frame): the chunks keep the current bytes of the reserved
  leaves of the field.
- **Maintenance.** The hole conditions get a marks conjunct `hole_rpin ob r tπh tπh'`
  (`hole_rpin_at`): write mode `bmark_ok (marks of the new hole) fb`; keep mode
  `rmarks_keep`: each new mark is an old mark or at a position without byte prophecy of the old
  hole whose tree byte it is (covers same trees, new holes without marks, and the creation of a
  reservation). `hole_cond`, `hole_rcond` = old condition ∧ `hole_rpin`; `hole_kcond` unchanged
  (`ltype_own_gplug_close_retype` and `pctx_obgown_retype` take `hole_rpin None` beside it).
  `pctx_obgown_ochange`, `pctx_obgown_change_same`, `pctx_obgown_change`,
  `pctx_obgown_retype_gen` return the marks of the new root tree (`pctx_rmarks`), and so does
  the closer (`pctx_rbytes` = bytes ∧ marks). The pins are re-established by `bmark_change` and
  `umark_change` (bmask_plug.v). Helpers for callers: `hole_rpin_same`, `hole_rpin_nomarks`,
  `hole_rpin_same_marks`, `hole_rpin_leaf`, `hole_rpin_ptr`; `hole_cond_same_bytes` takes
  `hole_rpin None` as a premise.

### 8.19 Root pins (in progress)

- **Root box at a byte tree.** The pointee of the root owned pointer of a place rooted at a value
  (`vroot_own (OwnPtrLty n lt)`, pctx_acc.v) or at an owned location (`oplace_own`, vplace.v) is
  `vroot_bown lt r bs` (ltype.v): at a byte tree pinned to the bytes `bs` of the box value, as the
  child of `own_bnode` (`bt_bytes = prfn_breg r bs`, `bmark_ok (bt_marks _) bs`). Before, the
  bytes of the root box were unconstrained (`ltype_vown true (Owned 1)`), so E-9, the U-6 step,
  the exact box folds and the `vplace_blk_finb` unblocks could not be proven at roots.
  No public statement changes (interpretations only).
- **Pin maintenance, pure.** `bpins_change` (pctx_tree.v, extracted from the box step of
  `pctx_obgown_ochange`) and `bpins_hole_cond` (pctx_acc.v, for any `hole_cond`, from the bytes
  and marks of the new root tree, `pctx_rbytes`): the new root tree is pinned to
  `vroot_xbytes K x ob bs` (the bytes of `ob = Some fb` written at the hole in the region).
- **Root API (pctx_acc.v)**, the root counterpart of the Owned-level API of pctx_tree.v:
  `vroot_bframe` (frame of `K` at a pinned root tree, with the mask plug law), `vroot_bown_gplug_open`
  (`_rfn`: without the metadata premise), `vroot_bframe_change`, `vroot_bown_gplug_close`,
  `vroot_bframe_in`/`_mode_le`/`_hfat_kind`/`_valid_gen`/`_depth_mono`, `wp_vroot_bframe_expr`,
  `vroot_xbytes(_xset/_none)`, `vroot_bown_vown` (forget the pins), `vroot_bown_grfn_pmeta`.
  `vroot_bacc_own` is proven with the pins (region case through the frame of `K`, otherwise
  through `pctx_gacc` with unchanged bytes).
- **Root retype close.** `bpins_retype` (pctx_retype.v; the box step of `pctx_obgown_retype_gen`
  uses it) is the pure pin re-establishment of a retyped region; `vroot_bown_gplug_close_retype`
  (pctx_acc.v; `oroot_ok l x` gives the slot facts through `pctx_obgown_slot`) closes the root box
  at `vroot_xbytes K x ob bs`; `vroot_own_gplug_close_retype` is its sized keep form with the new
  hole at the `Owned` level and a keep condition. Root forms of the frame facts:
  `vroot_bframe_hfat_pm` (place_fat.v), `vroot_bframe_hfat_okm_root` (place_forget_gen.v).
- **Ported root sites:** place_write.v (`wp_vplace_wacc_own`: the root bytes become
  `vroot_xbytes K x₀ (Some fb) bs0`), place_forget.v, place_forget_gen.v, place_res.v,
  place_res_ops.v, place_res_rslv.v, place_read.v, place_share.v, place_share_comp.v,
  place_fat.v, uniq_drop.v, place_resolve.v (drops: the pins are forgotten,
  `vroot_bown_vown`), slice_own_place.v (`tctx_own_slice_to_oplace` builds the root tree from the
  frozen bytes of the box value).
- **FLAG (reported): `type_uninit_oplace_instr`** (place_resolve.v) keeps the root bytes `x.1.1` in
  its post while the pointee becomes `OfTy (↯ n)` at the plain bytes `bs` of its memory after
  `drop_boxes`; the root pin needs `bt_bytes = bs0` (the recorded bytes), which is false when the
  dropped place had cells (frozen cell bytes vs plain bytes), and the resolution (`lty_omem`)
  forgets the bytes anyway. Its proof is admitted (`WIP-R`). Options: (a) the forget-shaped post
  `∀ bs, length bs = n → post -[(((x.1.1.1, inr <$> bs), ()), [])]` (as approved for the forget
  rules, UPDATE 6), recommended; (b) the exact post for cell-free places, with an exact-bytes
  `lty_omem`/`wp_drop_boxes` (much more work).
- **Blocked unblocks with the final bytes (approved shape #3).** `vplace_blk_finb K x :=
  PlaceGhostB (pctx_get K x.1) (blk_lookup x.2 (pctx_vpath K))`, `oplace_blk_finb` (vplace.v).
  `unblock_tctx_oplace` (place_own.v; no admit now), `unblock_tctx_vplace_deep` (place_puniq.v;
  on `vroot_bacc_gen`, no bridge) and `unblock_tctx_oplace_deep` (derived) have the relations
  `x'.1 = pctx_wset (POwn n K) x.1 (pctx_get K x'.1.2) (oplace_blk_finb K x π)` (owned roots) and
  `x'.1 = pctx_wset K x.1 (pctx_get K x'.1) (vplace_blk_finb K x π)` (value roots), the other
  conjuncts unchanged. The proofs fire the inheritance at the byte state of the leaf
  (`ofty_gho_b`: joint equalizer of the value and the bytes, `proph_eqz_obs_by_share_b`, moved to
  vplace.v) and close in write mode `Some fbs`. Moved: the pure `pctx_bset_set` section
  (`syn_sbytes`, `pctx_hole_offset_set`, `pctx_in_bset`, `pctx_bset_set`) from place_write.v to
  place_own.v. `unblock_tctx_oplace_res` is not changed yet.
- **Moves at byte trees.** `wp_vplace_macc` (place_own.v) is on `vroot_bacc_olft`: the moved-out
  leaf keeps the tree of the old leaf (its witness is the frozen bytes of the moved value), so the
  closer is called with `None` and the same tree.
- **Open decision (reported): the resolution judgement at trees.** `lty_res_upd` (place_res_rslv.v)
  is stated at the `Owned` level (`ltype_vown`), so the owned-root resolution rule cannot close the
  root box with the new hole at a tree of the old bytes (its WIP-S5 admit). Options: (a) restate
  `lty_res_upd` at byte trees (`∀ tπ, ltype_obown … tπ` ⊢ … `∃ tπ', ⌜hole_cond None …⌝ ∗
  ltype_obown … tπ'`), as the conversion premises approved in UPDATE 15, recommended; (b) a second,
  tree-level judgement used by the owned-root rule only.

### 8.20 User decisions of handover UPDATE 22, and the agreement of the records

- **Approved (UPDATE 22 (a)): `type_uninit_oplace_instr`** (place_resolve.v) has the post
  `Φ x.1.2 π → ∀ bs, length bs = n → post -[(((x.1.1.1, inr <$> bs), ()), [])]`: the root box
  records the plain bytes of the new `OfTy (↯ n)` leaf (the proof builds the leaf at the memory
  bytes returned by `wp_drop_boxes`, `ltype_obown_ofty_plain`). Done, no admit.
- **Approved (UPDATE 22 (b)): `lty_res_upd` at byte trees** (place_res_rslv.v). The judgement
  `lty_res` has two new pure fields, `lty_res_wit` (same witness) and `lty_res_bmask` (same byte
  masks), and `lty_res_upd` takes the place at a byte tree `tπ` (`ltype_obown false false v lt m …`)
  and returns it at a tree `tπ'` with the same bytes and marks (from which `hole_cond None` follows
  by `hole_cond_same_bytes`, `hole_rpin_same_marks`). The instances (`lty_res_ofty`,
  `lty_res_struct` with `fields_res_wit_bmask`, the three `lty_res_uniq_*`) keep their statements.
  `type_resolve_place_instr` is proven without admit and without the bridge (the opened case is
  on `vroot_bacc_gen`).
- **Accepted (UPDATE 22): the positional reserved marker** (`btree := BT bytes kids rmk`, §8.18).
- **Agreement of the records above a hole without byte prophecies** (pctx_tree.v,
  `pctx_obgown_agree`; pure helpers `bagree`, `uagree`, `list_inserts_nest_in`,
  `union_merge_at_nest`): in the tree frame of `K`, if the hole's refinement has no byte prophecy
  (`∀ k π, prfn_bmask r k π = replicate k None`) and its tree has the constant bytes `B`, then
  `pctx_bset K x 0 B = x` and `pctx_bset K x o fb = pctx_bset K x 0 (list_inserts o fb B)` (for
  `o + length fb ≤ length B`). This is the frame lemma (i) of §8.16 for owned frames; it is what the
  U-6 step, R1 (write of the witness at the field offset) and E-9 need. Not yet used.

### 8.21 R1, R4, deletion of the old conversions, the U-6 step (handover UPDATE 24)

- **R1** (`type_unfold_{v,o}place_union_moved_instr`, place_union.v) has the approved post
  `uall_nocell (pctx_get K x.1) ∧ ∀ fb, (∀ π, pbrel (vπ w π) fb) → post -[(pctx_bset K
  (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 i fb, (union_put i (pctx_get K x.1) w).2))
  (union_offset UL 𝔄l i) fb, x.2)]` (premises and program unchanged). Proof: a writing conversion
  at the hole of an owned path (`hole_wconv`, `tctx_oplace_change_whole`,
  `tctx_vplace_change_whole`): a hole without byte prophecies at the bytes `B` becomes a leaf
  tree at `list_inserts o fb B`, the root box is closed in write mode
  (`vroot_bframe_change … (Some _)`), and the value is rewritten with `vroot_bframe_agree`.
  Tree-level lemmas: `bytes_frz_union_nocell_split` (a union whose valid entries have no cells
  has plain frozen bytes: rest and field), `union_ofty_unfold_moved_bown`. No program step is
  needed (`typed_instr_skip2_incl`).
- **R4** (`type_fold_{v,o}place_union_moved_instr`): **deviation of shape** within the approved
  "pctx_bset added": the doc's `pctx_bset … 0 (union_fbytes u'.1)` is not expressible (the
  chunks do not record the padding); the post writes the plain bytes `bs` of the field at its
  offset, as U-6 and R1: `∀ bs, length bs = … → is_Some (syn_val u') → post -[(pctx_bset K
  (pctx_set K x.1 u') (union_offset UL 𝔄l i) (inr <$> bs), x.2)]` with
  `u' = (union_merge UL 𝔄l (pctx_get K x.1).1 i (inr <$> bs), pnone 𝔄l)`. Tree-level lemma
  `union_moved_fold_bown`.
- **Deleted**: the old `ltype_own`-level `vplace_conv_pre`, `vplace_ghost_change(_pre)`,
  `type_change_vplace(_pre)_instr` (place_puniq.v), the bridge `pctx_vbacc_res_fres`, and
  `pctx_vcloser`, `pctx_vfcloser`, `pctx_vacc_(f)res`, `vroot_acc*` (pctx_acc.v). The `b`
  forms are renamed back (`vplace_conv(_pre)`, `vplace_sconv`, `vplace_conv_sized`,
  `vplace_ghost_change(_pre)`, `type_change_vplace(_pre)_instr`, `vplace_conv_*` instances);
  the `Uniq`-mode conversion at the `ltype_own` level is `vplace_uconv` (`vplace_usconv`,
  `vplace_uconv_sized`), used through `vplace_conv_of_uniq`.
- **Agreement through the value-root accesses** (pctx_acc.v): `pctx_bagree K x B`
  (`pctx_bset K x 0 B = x` and writes at an offset are writes of `B` updated at that offset)
  and `hole_agree K x r tπh` (for a hole without byte prophecies at constant bytes `B`). The
  access results `pctx_gacc_res`, `pctx_uacc_res`, `pctx_vbacc_res_gen` carry
  `⌜hole_agree K x r tπh⌝` (a new conjunct right after the pure depth conjunct), proven per
  step (`hole_agree_*`; the regions by `pctx_obgown_hole_agree`, the root box by
  `hole_agree_own_reg`; at the whole referent of a unique borrow nothing is recorded,
  `pctx_bset_uend`). `vplace_leaf_acc` (place_deep.v) returns the leaf at its frozen bytes `B`
  with `pctx_bagree K x₀ B`, so does `wp_vplace_wacc_same` (place_write.v, with `pctx_in`).
  The U-6 step uses it: no admit left in place_union.v.

### 8.22 E-9 for the move rule, the records at the hole (handover UPDATE 25)

- **`pctx_bagree` with the recorded hole bytes** (pctx_acc.v): a third conjunct
  `∀ fb'', pctx_bget K (length B) x = Some fb'' → fb'' = B` (the nearest box above a hole without
  byte prophecies records exactly its bytes). `pctx_obgown_agree` (pctx_tree.v) proves it from the
  slot bounds of the region (`pctx_obgown_self`); `hole_agree_own_reg` the same at the root box;
  the step lemmas pass it through; `pctx_bget_uend` (nothing recorded at the whole referent of a
  unique borrow). `vroot_bframe_agree` now concludes `pctx_bagree (POwn n' K) x B`.
- **Moves keep the frozen bytes.** `gcont_c_open` (the deep opening of exact contents gives
  `fbs = fb_mix (fv_fbytes m fv) bs`, by `frepr_canon`), `wp_gcont_c_memcopy` and
  `wp_bytes_frz_memcopy` (place_memcpy.v; in that file to avoid a rebuild from gmb_cells.v):
  a `MemCopy` of `bytes_frz ty l x fbs` gives `bytes_frz ty l' x fbs` (cell ids do not depend on
  the location). `wp_vplace_macc` (place_own.v) gives the moved leaf at its frozen bytes `B` with
  `pctx_bagree K x₀ B` (internal statement change).
- **E-9, move rule** (`type_memcpy_move_place_instr`): the post has the approved premise
  `(∀ fb'', pctx_bget Ks (syn_bsize 𝔅) xs.1 = Some fb'' → fb = fb'')` after
  `syn_vfbytes_ok (pctx_get Ks xs.1) fb`.
- **Exact box folds (approved shape #4)**: the pointee of a box is pinned to the bytes of the box
  value, so a fold leaves the value unchanged. `tctx_oplace_to_own` (`post -[x.1]`),
  `tctx_vplace_fold_own`, `tctx_fold_oplace_own`, `ghost_fold_vplace_own_any`,
  `type_fold_vplace_own_any_instr`, `proj_own_fold` (`post -[x]`), `tctx_oplace_slice_to_own`
  (`post -[x.1]`), `tctx_oplace_ofty_to_slice`, `tctx_oplace_slice_to_ofty`
  (`post -[(x.1, [])]`). `box_refold` and `box_refold_pmeta` are deleted (the conversions
  `vplace_conv_own_fold`, `vplace_conv_own_fold_uniq` are at `(=)`), and the box case of
  `pctx_meq` is `pctx_meq K'' (pctx_app K (POwn n PHole))`. Helpers: `vroot_bown_ofty` (vplace.v),
  `ownptr_ofty_fold_bown_m`/`ownptr_ofty_fold_bown` at the bytes of the box (the pin of
  `own_bnode`). `ownptr_ofty_fold_own` (ltype.v) is unused (to delete at the next ltype.v change).

### 8.23 Examples, cleanup, and two findings (handover UPDATE 26)

- **Examples.** The four timeouts (array, opened, resolve_opened, place_moved) were local lemmas
  stated at the old write/memcpy posts: `apply` of the rule against a different post does not
  fail but unfolds without end. They are restated at the new posts (cell-free writes through
  `type_write_place_nocell_instr`: `post -[(pctx_bset K (pctx_set K x.1 b) 0 (syn_cfbytes b), x.2)]`;
  memcpys with the `∀ fb, syn_vfbytes_ok … →` binder, and E-9 for the move rule).
  `uninit_moved_pair` (place_moved.v) has the approved forget-shaped post.
- **Spec change, examples/box_bytes.v `keep_type`** (the write post records the written bytes in
  the box at offset 0, `list_inserts 0 fb bs`, whose length is not known from the spec):
  - old: `∀ fb, syn_vfbytes_ok (5%Z: ~~ u32ₛ) fb → ∀ d g idx, post (uniq_bor_set_meta
    (uniq_bor_set_current b (bx_of (bx_thin_ptr (uniq_bor_current b)) fb 5%Z)) d g idx) mask π`
  - new: `∀ fb, syn_vfbytes_ok (5%Z: ~~ u32ₛ) fb → ∀ d g idx, post (uniq_bor_set_meta
    (uniq_bor_set_current b (bx_of (bx_thin_ptr (uniq_bor_current b)) (list_inserts 0 fb
    (bx_fbs (uniq_bor_current b))) 5%Z)) d g idx) mask π`
- **Spec changes, union examples** (the exact R3 and box folds give no `is_Some (syn_fval …)` or
  `syn_vfbytes_ok … fbu` of the folded union, and nothing pure supplies them for the unknown chunks
  of an input union; these specs are weaker for their callers):
  - examples/union.v `set_b_type`, `set_a_mut_type`, `set_su_a_mut_type`: the premise
    `is_Some (syn_fval ((union_merge UL Ul … fb, ponly (Xl:=Ul) … (Some …)) : ~~Uₛ)) →` is deleted
    (the rest unchanged); new local lemma `union_merge_at_twice`.
  - examples/union_box.v `f_type`: old `∀ fb, syn_fbytes_ok (5%Z: ~~ (intₛ u32)) fb → let u := … in
    ∀ fbu, syn_vfbytes_ok (𝔄:=Uₛ) u fbu → uniq_bor_future … → post tt mask π`; new `∀ fb, let u := …
    in ∀ fbu, uniq_bor_future … → post tt mask π` (the chunks and box bytes are the final bytes of
    the unblock, `vplace_blk_finb`, of which nothing pure is known).
  - examples/union_box.v `g_type`: the premise `syn_vfbytes_ok (𝔄:=Uₛ) u fbu →` is deleted.
  - examples/union_nested.v `store3_type`: in the future equation the box bytes `fb` become
    `list_inserts 0 fb (bx_fbs (uniq_bor_current (uniq_bor_current m)))` (as box_bytes.v).
- **Spec change, examples/tail_box.v `write_uniq_tail_box`** (same reason as box_bytes.v):
  old `<[2%nat := ((bx_thin_ptr (plast (uniq_bor_current (𝔄:=Bₛ) x.1) !!! 2%nat), fb), v)]>`; new
  `<[2%nat := ((bx_thin_ptr (plast (uniq_bor_current (𝔄:=Bₛ) x.1) !!! 2%nat), list_inserts 0 fb
  (bx_fbs (plast (uniq_bor_current (𝔄:=Bₛ) x.1) !!! 2%nat))), v)]>` (the `∀ fb, syn_vfbytes_ok v fb →`
  binder unchanged).
- **Spec changes, examples/tstruct_proj.v** (three box writes stated the box bytes unchanged,
  `x.1.1`, false with exact bytes):
  - `write_box_tail_index`: old `post -[(x.1.1, -[phd x.1.2; <[Z.to_nat i := v]> (phd (ptl x.1.2))],
    x.2); i] mask π`; new `∀ fb, post -[((x.1.1.1, fb), -[phd x.1.2; <[Z.to_nat i := v]> (phd (ptl
    x.1.2))], x.2); i] mask π` (the offset depends on `eval_path vi`, not on `i`);
  - `write_box_len`: old `(λ post '-[x; v], post -[(x.1.1, -[v; phd (ptl x.1.2)], x.2)])`; new
    `(λ post '-[x; v], λ mask π, ∀ fb, post -[((x.1.1.1, list_inserts S_len_offset fb x.1.1.2), -[v;
    phd (ptl x.1.2)], x.2)] mask π)`;
  - `write_box_tail_cindex`: old `post -[(x.1.1, -[phd x.1.2; <[2%nat := v]> (phd (ptl x.1.2))],
    x.2)] mask π`; new `∀ fb, post -[((x.1.1.1, list_inserts (S_data_offset + 2 * syn_bsize i32ₛ) fb
    x.1.1.2), -[phd x.1.2; <[2%nat := v]> (phd (ptl x.1.2))], x.2)] mask π`.
- **Proof notes for examples**: `simpl`/`/=` on final goals with `pctx_bset`/`union_merge_at`/
  `PlaceGhostB` terms can take minutes (use `cbn - [union_merge union_merge_at union_offset
  list_inserts PlaceGhostB …]`); `pctx_bset` through index/slice contexts rebuilds the list as
  `take n l ++ match take 1 (drop n l) with … end ++ drop 1 (drop n l)` even without a box above,
  which examples normalize by hand (a lemma `pctx_bset K x o fb = x` for holes outside box regions,
  or a simpler `PElem` case of `pctx_bset`, would remove this).
- **Cleanup**: `gblocked_fire`, `ownptr_ofty_fold_own` (ltype.v), `ltype_vown_uend` (pctx_acc.v)
  deleted (unused).
- **FLAG: E-9 for `type_memcpy_copy_place_instr` is not provable for reserved sources** with the
  current unique-borrow machinery. A reserved leaf in a box region is recorded at its current
  bytes `cur` (design (B), §8.17), and a copy reads it through its shared view at `κ'`, created
  by `uniq_body_share_tok` (place_shr.v) at the two-phase creation (place_two_phase.v). That
  guard is of `vbytes_frz ty l x (wπ0 inhabitant).2.1` for the controller prophecy `wπ0` frozen
  by `proph_bor_tok_share_gen` (util/proph_bor.v), an existential state of the prophetic borrow:
  no ghost fact ties it to `cur` (the state ghost variable holds `lstate_triv x`, whose tree is
  not the bytes; `uniq_gbody` does not relate its tree to the controller bytes; the controller has
  no ghost fragment). Options:
  (a) internal: `uniq_gbody` pins the tree of a leaf state to the controller bytes (as
      `cpd_body` does), the reservation creates its body at
      `lstate_t PatLeaf (inl (PlaceIn y)) (λ _, bt_leaf fbs)` and keeps the owner's half, and a
      variant of `uniq_body_share_tok` returns the guard at the bytes of the state; touches every
      user of `lstate_triv` in uniq_util.v and the unique-borrow rules (large, uncertain);
  (b) internal: the two-phase creation shares the frozen bytes at `κ'` first (exact guard) and
      creates the body of the unique borrow when the reservation ends; changes the ownership
      protocol of reservations and their activation (large);
  (c) public: E-9 in the copy rule for non-reserved sources only (e.g. the conjunct
      `lty_nrsv lt → ∀ fb'', pctx_bget Ks (syn_bsize 𝔅) xs.1 = Some fb'' → fb = fb''`);
  (d) public: no E-9 in the copy rule (kept in the move rule).
  Recommendation: (c). Independently of the choice, E-9 for the other sources needs exact guards
  in `shr_blocked_owned_b`, `rshr_blocked_owned_b` and `shr_zsview`/`shrblk_bown` (at the bytes
  of the tree), hence exact versions of the guard compositions of the compound share
  (`shrin_share`, place_share_comp.v; `bytes_grd_struct`, `bytes_grd_sum_r`, `bytes_grd_union_r`,
  `bytes_grd_array_r`, `vbytes_grd_tstruct_r`), of `shrblk_leaf_fold`, and of the compound read
  (`crleaf_bread_gen`): feasible, large.
- **Finding: `ltype_bown_exact` as planned (§2.6) needs more than the pins** (for the
  resolution without `lty_bfree`): (1) a `ResUniqLty` node keeps no tree of its referent
  (`ptr_bcell … (λ _, bt_leaf [])` in `res_bnode`), so `prfn_bexact` fails there for a compound
  referent with a box or a union; such nodes occur in bodies (contents of opened nodes,
  `lty_bknode`); (2) the exactness of the referent tree of a nested unique borrow must be outside
  the laters (`uniq_node`, `uniq_bnode`, `uniq_nval`, next to `prfn_bdep`) and in `cpd_state`;
  (3) a shared-blocked compound node needs it in `shrblk_facts`. Plan (internal, no public
  statement change): add these conjuncts; `res_bnode` keeps the referent's tree (exact, constant
  where needed) from the resolution; `prfn_bok` with `∀ π, prfn_bexact r (tπ π) π`;
  `ltype_bown_exact` by induction (as `ltype_bown_dep_gen`); the `_b` resolution forms then also
  give `prfn_bexact r t π` and the `=` forms follow by `prfn_den_bt_exact`.

### 8.24 E-9 option (c) for the copy rule: a second gap (handover UPDATE 28), stopped for a decision

- **Scope of `lty_nrsv`.** The approved conjunct is `lty_nrsv lt → ∀ fb'', pctx_bget Ks
  (syn_bsize 𝔅) xs.1 = Some fb'' → fb = fb''`. `lty_nrsv` (place_res_ops.v) is "not
  reserved-blocked AND not a compound node" (`lty_compb lt = false`), so with the existing
  definition the conjunct covers the leaf sources only: `OfTy ty`, `ShrBlocked (OfTy ty) β`,
  `OfRes ty`, and any `lt` below a shared reference (where `pctx_bget` is `None`). Compound
  sources get no E-9, so exact compound reads (`crleaf_bread_gen`) are not needed for it.
- **Cases of the read access** (`wp_vplace_racc*`, place_read.v), for a leaf source:
  - below a shared reference: `pctx_bget` is `None` (nothing to show);
  - no shared reference, `Uniq` mode (whole referent): `pctx_bget_uend`, nothing recorded;
  - no shared reference, `Owned` mode: the access gives `hole_agree` (§8.21), so the nearest
    box records the bytes of the hole tree. `OfTy`/`OfRes`: the guard is `bytes_grd_refl` at the
    frozen bytes of the tree (exact already). `ShrBlocked (OfTy ty) β`: the guard in
    `shr_blocked_owned_b` is of SOME frozen bytes (not the tree bytes): needs the exact guard,
    whose only non-trivial producer is `shrblk_leaf_fold` (place_shrblk_conv.v), which needs an
    exact guard in `shrblk_bown`/`shr_zsview`, i.e. exact compound shares (`shrin_share`,
    place_share_comp.v, every constructor) — as listed in §8.23;
  - **below a resolved unique borrow** (`wp_vplace_racc_res`, `wp_vplace_racc_res_root`):
    `pctx_bget (PResUniq κ K2) n x = pctx_bget K2 n (uniq_bor_current x)`, which is `Some` when
    the leaf is in a box region of the resolved referent (e.g. `*(*r)` for a resolved
    `r: &mut Box<i32>`; `pctx_read`/`pctx_rleaf` allow it). The leaf is read from the VIEW of
    the referent (`lty_view`), and views do not record bytes: `view_own` (ltype.v) ignores the
    box bytes of its refinement (`inr (l', _, r')`), view leaves guard some frozen bytes, and
    views have no byte trees. **This case is not in the §8.23 list; E-9 for it is not provable
    without exact views.**
- Options for the resolved-referent case:
  (A) the conjunct also requires that there is no resolved unique borrow on the source path
      (`pctx_nores Ks`, the existing predicate of place_read.v: none down to the first shared
      reference): `lty_nrsv lt → pctx_nores Ks → ∀ fb'', …`. Public premise added to the approved
      conjunct (weaker post). Views of resolved referents are read-only, like shared references,
      where E-9 says nothing either. Recommended.
  (B) `pctx_bget` is `None` below `PResUniq` (as below `PShr`): same effect as (A) for the copy
      rule, the move rule is unaffected (`PctxMovable` sources are never below a resolved
      borrow), but it changes a definition that the public posts mention and makes `pctx_bget`
      no longer "the bytes recorded by the nearest box".
  (C) exact views: byte trees (or pins of the box bytes) in `lty_view` (`view_own`, `view_leaf`,
      `view_struct`, …), and exact guards where views are created (resolution of unique borrows,
      place_res_view.v) and pushed (`view_pctx_acc`); internal, large (comparable to the exact
      compound share).

### 8.25 E-9 in the copy rule: dropped (handover UPDATE 29)

Decision (handover UPDATE 29, option (d) of §8.23): **`type_memcpy_copy_place_instr` carries no
E-9 conjunct.** Its post is

```coq
(λ post '-[xd; xs], λ mask π, Φ (pctx_get Kd xd.1) π →
  ∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb →
  post -[(pctx_bset Kd' (fd xd.1 (pctx_get Ks xs.1)) 0 fb, xd.2); xs] mask π)
```

i.e. the destination gets *some* bytes of the copied value; a copy through a shared view of the
source cannot say which. E-9 stays in `type_memcpy_move_place_instr` (§8.22), where the source is
owned (`PctxMovable`) and its frozen bytes are the ones the nearest box records.

Consequences:
- the two gaps of §8.23 (reserved sources) and §8.24 (sources below a resolved unique borrow) are
  closed by construction, and option (c)'s `lty_nrsv`/`pctx_nores` premise is not needed;
- **no exact-guard work is needed for E-9**: `shr_blocked_owned_b`, `rshr_blocked_owned_b`,
  `shr_zsview`/`shrblk_bown` keep their existential frozen-bytes guards, and the compound share
  (`shrin_share`, `bytes_grd_*`), `shrblk_leaf_fold` and the compound read (`crleaf_bread_gen`)
  are unchanged. Exact guards remain a possible later strengthening, needed only if E-9 is
  wanted for copies (§5.2).

So §3.2.3's "when the source is in a byte-carrying region" applies to the move rule only.

### 8.26 Exactness of the byte trees: `prfn_bexact`, `ltype_bown_exact` (§2.6's plan)

Implemented as the doc plans it (§2.6, §8.23's "Plan"), with these pieces.

- **Pure laws** (bytes_layout.v): `prfn_bexact_inl`, `prfn_bexact_norm`, `prfn_bexact_fields_in`,
  `union_merge_unfold` (the duplicate in pctx_tree.v is deleted), `list_slice_mid`;
  (pbrel_nodes.v) the node laws `prfn_bexact_struct_fill`, `prfn_bexact_tstruct_fill`,
  `prfn_bexact_sum_fill`, `prfn_bexact_union_fill` (its chunk conjunct is `ufield_ok`),
  `prfn_bexact_slice_concat`, `prfn_bexact_slice_app`, `prfn_bexact_asslice`, with the
  plist helpers `pall_offset_snoc`, `pall_list_snoc`, `pall_list_impl`, `pall_list_vblen`, and the
  layout lemmas `mty_tuple_field_valid`, `struct_field_valid`, `tstruct_field_valid`,
  `pall_offset_valid_sized` (a field of a struct at a valid range of the struct's value size is at
  a valid range of the size of its own value, from `mty_wf` of the struct's MiniRust type).
- **`prfn_bok`** gets the third conjunct `∀ π, prfn_bexact r (tπ π) π` (so `prfn_bok_const`
  takes it as a hypothesis).
- **Node conjuncts** (ltype.v), outside the laters: `shrblk_facts` and `cpd_state` (the owner's
  half of a body's state), read by `cpd_own_t_exact`. The internal `prfn_lconv`
  (place_shrblk_conv.v, the refinements that a shared-blocked leaf converts to and from) gains the
  exactness at any tree, from `prfn_bexact_fields_in` at its only producer.
- **Deviation (nested unique borrows).** `prfn_den_bt` reads the referent of a nested unique
  borrow from its own refinement (`prfn_den r`), not from the kid of the pointer in the tree;
  `prfn_bexact` therefore requires nothing at a `uniq_borₛ` node, and `prfn_bt_val` is the
  identity there. This is sound by the invariant: the referent of a nested unique borrow is the
  region of its own body, whose state records the same refinement `r'` together with a tree that
  is exact for it (`cpd_state`), so the two readings agree (`prfn_den_bt r' tπ' π = prfn_den r' π`).
  A nested unique borrow node (`uniq_node`, `uniq_bnode`) carries that exactness of the
  referent's tree, `⌜∀ π, prfn_bexact r' (tπ' π) π⌝`, next to its `prfn_bdep`, which is what the
  unblocks read. `res_node` and `res_bnode` are unchanged (in particular a resolved unique borrow
  keeps the dummy kid `bt_leaf []`), and so the deviation avoids the obligation that
  the doc's plan creates: an exact byte tree for the referent of a *resolved* borrow — which the
  unblocks inside a resolved referent (`unblock_tctx_oplace_res`) would have to re-establish at a
  changed refinement, with a canonical exact tree or the approved `pctx_bset` in their relation.
  The byte
  trees keep their role at boxes and unions (where the pins are), i.e. this is the part of
  decision E-7 that the exactness of the refinements makes free.
- **`ltype_bown_exact`** (bown_obs.v): by induction on the place type, as `ltype_bown_pin_gen`,
  with the premise `ptr_valid_range l (syn_vbsize (prfn_wit r))` (the lengths of the field,
  payload and element trees come from `ltype_bown_len`, which needs it; the doc's §8.3 "rule out
  pathological types by validity"). The box case is the pin of `own_bnode`, the union case
  `ufield_ok`, the nested/resolved unique borrow and shared-blocked cases the new conjuncts, and
  the leaves are refinements `inl` (exact by `prfn_bexact_inl`). Its internal user
  `ltype_bown_obs_keep` (pctx_acc.v) takes the same validity premise, and so `prfn_bok` of a node's
  tree now comes with the exactness wherever that observation is taken.
- **`res_upers`** keeps its `⌜prfn_bfree r'⌝` premise (§8.27 records it as a gap): the resolution
  of a compound referent does observe `(π ξ).1 = prfn_den r' π` unconditionally (from the
  exactness of the body's tree and `prfn_den_bt_exact`), and so the *producers* of a resolved
  node no longer need it; but the *consumer* `unblock_tctx_oplace_res` needs the premise, because
  the unblock of a leaf inside the resolved referent changes `prfn_den` of the referent at an
  unfolded union (the chunks in the refinement keep the pin of the blocked leaf) and its relation
  does not write the final bytes (the approved shape change #3 of §3.2.8, not implemented).

### 8.27 S6: the deletions of §5.1, what is done and what is kept

**Done.**
- **`lty_bfree` deleted** (with `ltys_bfree`, `ltys_bfree_fix`, `lty_bfree_struct`, ltype.v, and
  `lty_rfn_bfree`, lpath.v): the resolution rules state the final value as the denotation of the
  referent, and the `_b` forms (at a byte tree) are gone, their proofs having become the proofs
  of the `=` forms:
  `tctx_drop_vplace_uniq` (place_resolve.v), `lty_res_uniq_cpd`, `vroot_res_uniq_cpd`,
  `type_giveup_vplace_uniq_instr`, `ghost_giveup_vplace_uniq` and the internal
  `uniq_res_cpd`/`uniq_nval_res_cpd`/`giveup_vplace_uniq_ctask` (place_res_rslv.v). The
  observation comes from the exactness of the body's byte tree (`cpd_state`, `prfn_bok`) and
  `prfn_den_bt_exact`. The share side loses the premise as well: `lty_sleaf_shrblk`,
  `lty_sleaf_comp` (place_share.v), `crleaf_shrblk`, `lty_rleaf_shrblk`, `vcleaf_shrblk`
  (place_res_ops.v) and `lty_vcl_vcleaf` (place_share_comp.v).
  The `prfn_bfree`-style hypothesis of `cpd_unfold_uniq` becomes the exactness of the
  refinement at any tree (`prfn_bexact_fields_in`, `tstruct_fplace_bexact`).
- **`≈ᵦ` deleted**: `type_borrow_proj_root_instr` and `type_borrow_proj_instr` state the final
  value with `=` (the approved weaker-hypothesis change), via `ghost_giveup_vplace_uniq`;
  `type_giveup_vplace_uniq_beq_instr`, `ghost_giveup_vplace_uniq_beq`, `prfn_den_bt_beq`,
  `prfn_den_bt_erase`, `prfn_nounion`, `lty_nounion`, `ltys_nounion`, `lty_rfn_nounion`,
  `proj_unf_nounion` and the box-erasure vocabulary of syn_type.v (`syn_bx_erase`, `bx_erase`,
  `syn_beq`, `beq`, `box_eq`/`≈ᵦ`, `syn_nobox`, `beq_nobox`, …) are deleted.

**Kept, with the reason (remaining gaps).**
- **`res_upers`'s premise `⌜prfn_bfree r'⌝`** (and hence `prfn_bfree`, `prfn_den_bt_bfree`,
  `prfn_nu_bfree`, `pctx_rfn_den_change`): the observation of a resolved compound referent is
  about the denotation of the referent's refinement, which the unblocks *inside* a resolved
  referent change (`unblock_tctx_oplace_res`, place_res_ops.v) without writing the final bytes
  into the chunks of an unfolded union (or the box bytes) of the referent's value. Dropping the
  premise needs the approved shape
  change #3 of §3.2.8 for that rule (its relation writes the final bytes with `pctx_bset` on
  `K2`), which is not implemented.
- **`prfn_sden`, exact `prfn_sval`** (§5.1): the shared value of a box/union node still carries
  *some* fancy bytes (`syn_vfbytes_ok`) and the chunks refreshed at some bytes, so `prfn_sden`
  is still needed to state the denotation of a shared place. Making `prfn_sval` exact needs
  exact bytes in the compound share (`shrin_share`, the `bytes_grd_*` compositions), the same
  work as the exact guards of §8.23.
- **`lty_shrinb false` at boxes and unions**, `bt_agree` in `cpd_contents`: unchanged (both are
  strengthenings, not needed for the deletions above).

### 8.28 Exactness at the place-type conversions inside a borrow body: a flag, options

The exactness invariant of §8.26 (`prfn_bok`'s third conjunct, read by `cpd_state`) must be
re-established at every point that closes a compound body with a new place type, refinement or
byte tree. There are seven such points (the callers of `ltype_bown_obs_keep`). Four of them have
the region's validity at hand and are done:

- `pctx_acc.v` (`pctx_rebody`'s closer: `pctx_rfn_vbsize` of the root's value),
- `place_read.v` (`vroot_bacc_cpd_fat`'s closer: `pctx_vbptrs_uend_valid` of the pointer cells
  of the access),
- `place_res_view.v` (`share_view_uniq_cpd`: the `ty_vvalid` of the borrow's node),
- `place_res_rslv.v` (`uniq_res_cpd`: its `ty_vvalid` premise).

The remaining three are *place-type conversions of the whole referent of a unique borrow*, where
nothing in the invariant says that the referent's region is valid (`uniq_body` and `cpd_meta`
record the metadata, its validity and the alignment, not `ptr_valid_range`; the region's validity
is recorded only in the *lender's* node, `uniq_node`'s `ty_vvalid`, which is not available while
the body is open):

- `slice_uniq_place.v` `uniq_hole_conv_slice` and `place_proj_cases.v` `uniq_hole_conv_asslice`
  (a slice place at the hole is converted; the refinement and the tree are *unchanged*),
- `place_fat.v` `vplace_conv_uniq_fhole` (a conversion at a fat hole, `fhole_conv`: the
  refinement *and the tree* change).

`ltype_bown_exact` cannot drop the validity premise: it needs the lengths of the field, element
and payload trees (`ltype_bown_len`) to line up the slices of the tree with the nodes (the doc's
§8.3 "rule out pathological types by validity").

**Options.**
1. **The hole's region validity in the conversion interfaces** (recommended): add
   `ptr_valid_range lh (syn_vbsize (pctx_get K x))` to `vplace_conv`, `vplace_conv_gen`,
   `vplace_conv_r` (and the internal `vplace_uconv`, `uniq_hole_conv`, `vplace_usconv`). Every
   caller of a conversion holds the pointer cells of the access and so has the fact
   (`pctx_vptrs_valid`, `pctx_vbptrs_uend_valid`); the ≈20 instances take one more (mostly
   ignored) hypothesis, and the three sites become uniform with the four above. This changes the
   public statement of three manifest items (`vplace_conv`, `vplace_conv_gen`, `vplace_conv_r`).
2. **An exactness transfer in the conversion interfaces**: add
   `(∀ π, prfn_bexact r (tπ π) π) → ∀ π, prfn_bexact r' (tπ' π) π` to `fhole_conv` (a manifest
   item) and to the internal conversion premises. The slice and struct-tail instances are easy
   (`tstruct_fplace_bexact`, `prfn_bexact_fields_in`, equal trees), but `fhole_conv_own_fat`
   (a conversion below a box, recursive through an owned path `K2`) needs the same length facts
   at its struct steps, so it would need option 1 anyway.
3. **Close the body at the state's tree** (no public change, partial): in the two
   `uniq_hole_conv_*` sites the refinement and the tree are unchanged, so the body can be closed
   with the *state's* tree (`cpd_contents_agree`, which has to move from place_share_comp.v to
   uniq_util.v) and the old state's `prfn_bok` (exposed by `cpd_rebody`/`cpd_rebody_gen`). This
   does not reach `vplace_conv_uniq_fhole`, whose tree changes.
4. **Drop the exactness from `cpd_state`/`prfn_bok`** and derive the resolution's observation at
   the resolution sites only (they have the validity): but the deviation of §8.26 reads a nested
   borrow's referent from its own refinement, and the conjunct of `uniq_node`/`uniq_bnode` that
   justifies it has the body's state as its only natural source, so the obligation moves to every
   producer of a nested-borrow node (which would need the validity there instead).

### 8.29 The hole's validity in the conversion interfaces (handover UPDATE 31)

**User decision (handover UPDATE 31):** option 1 of §8.28 is APPROVED: the conversions take the
validity of the hole's region, `ptr_valid_range lh (syn_vbsize (pctx_get K x))`, as a
hypothesis; the callers supply it from the pointer cells of the access.

**Implementation.**
- Public statements (the approved change, one hypothesis more, placed after `dh < D →`):
  `vplace_conv` (through `vplace_conv_pre`, place_puniq.v), `vplace_conv_gen`
  (place_slice_uniq.v), `vplace_conv_r` (place_opened.v). Internal counterparts with the same
  hypothesis: `vplace_uconv`, `vplace_usconv`, `vplace_sconv` (place_puniq.v) and
  `uniq_hole_conv` (slice_uniq_place.v: `ptr_valid_range l (syn_vbsize x)` at the referent).
  The rules built on them (`type_change_vplace_instr`, `type_change_vplace_pre_instr`,
  `type_change_vplace_gen_instr`, `type_change_vplace_ctx_instr`, …) are unchanged.
- The fact comes from the new `pctx_ptrs_hvalid` / `pctx_vbptrs_hvalid` (place_puniq.v): the
  location of the hole is at a valid range of the size of its value for any value-rooted,
  share-free context (the root's validity is recorded by `pctx_vbptrs`; fields by
  `struct_field_vbound`, which also covers an unsized tail; payloads of enums/unions are sized;
  each pointer step records the validity of its referent). The generic rules
  (`vplace_ghost_change_pre`, `vplace_ghost_change_gen`, `type_change_vplace_ctx_instr`) take it
  from the pointer cells of `vroot_bacc_gen`. The instances ignore it, except the three sites of
  §8.28, which pass it to `ltype_bown_obs_keep` (`syn_vbsize_pmeta` with `lty_rfn_pmeta`).
- Files that had not been built since the S6 changes needed adaptations of their proofs (no
  statement change): the exactness premise of `cpd_unfold_uniq_gen` at its two direct users
  (place_proj_cases.v `vplace_conv_own_unfold_uniq`, a box unfolded below a unique borrow: the kid of the pointer
  tree is the pointee's bytes, `prfn_breg` of a leaf by `bover_none`; place_union.v `vplace_conv_union_unfold`, R2 below a
  unique borrow: `union_merge_fchunks_self` with `uover_none`), the exactness conjunct of
  `shrblk_facts` at the three compound shares of place_share_comp.v (`type_share_vplace_noshr_ucomp`,
  `_fcomp`, `_tcomp`) (from `ltype_bown_exact` at
  the validity of the hole), and the `lty_sleaf` constructors without their `lty_bfree` premise
  (place_fat.v; `lty_vcl_vcleaf` in place_share_comp.v).

**Example spec change (examples/union.v)**, from the deletion of `tctx_drop_vplace_uniq_b`
(approved shape change 6 of §3.4; the `=` form states the final value as the denotation of the
referent, in which the final bytes of the reborrow are overlaid on the union's chunks, `uover`,
instead of merged by `union_merge`). The two specs differ only in the final chunks of `u`:
- `get_a_mut_spec` (lemma `get_a_mut_type`), old:
  `uniq_bor_future (𝔄:=Uₛ) m π = (union_merge UL Ul (uniq_bor_current m).1 0%fin (bfit (intₛ u32) (uniq_bor_fbytes r π)), ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π))) → post r mask π`;
  new:
  `uniq_bor_future (𝔄:=Uₛ) m π = (uover (union_chs UL Ul) (uniq_bor_current m).1 (union_offset UL Ul 0) (Some <$> bfit (intₛ u32) (uniq_bor_fbytes r π)), ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π))) → post r mask π`.
- `get_su_a_mut_spec` (lemma `get_su_a_mut_type`), old second component:
  `(union_merge UL Ul (phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).1 0%fin (bfit (intₛ u32) (uniq_bor_fbytes r π)), ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π)))`;
  new:
  `(uover (union_chs UL Ul) (phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).1 (union_offset UL Ul 0) (Some <$> bfit (intₛ u32) (uniq_bor_fbytes r π)), ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π)))`.
- The two specs agree whenever the chunk list is no longer than the union's chunk layout (an
  overlay with a full mask is the merge), e.g. for every chunk list of a valid union value.
  The `!assumptions` descriptions of both lemmas in the manifest are updated.
- The helper `fit_place_ghostb` (lstate.v: the normalized final bytes of a reborrow of a sized
  type are `bfit` of its final bytes). Two corrections to the draft patch
  (design_docs/exact-bytes-drafts/eb30/p_unionex.py, updated): the proof of
  `fit_place_ghostb` used a lemma `fit_fit` that does not exist (now `fit_length` with
  `length_fit`), and the offset is the natural number `union_offset UL Ul 0` (with `0%fin` the
  length index of the coerced `fin` stays an unresolved evar, and Coq raises an anomaly).
- Other example adaptations (proof scripts only, no spec change), from the S6 premises that
  had not been rebuilt: the tactic lists of `tctx_drop_vplace_uniq`,
  `type_giveup_vplace_uniq_instr`, `lty_res_uniq_cpd`, `vroot_res_uniq_cpd` and
  `crleaf_shrblk` lose the goal of the deleted `lty_bfree` premise (compound_slice.v,
  place_res.v, place_rules.v, slice.v, slice_borrow.v, tstruct_uniq.v, uniq_giveup.v,
  uniq_partial.v, untested_paths.v).

**Interface and cleanup.**
- `make interface`: no missing manifest name (726 items; the manifest needed no change for
  this round beyond the two `!assumptions` descriptions above).
- `make interface-axioms`: passes, 139 `Print Assumptions` checks (61 min), only the accepted
  axioms.
- `tools/unused_items.py`: 149 orphans (1583 lines; none on memory-model, so all from this
  branch; none is a manifest item), deleted with `--delete` (a second run finds none), and the
  comments that referred to them reworded:
  - bmask_plug.v (8): `ff_at_app`, `uover_some`, `bt_ptr_replace`, `ltype_own_at`, `own_node_at`, `ltype_own_at_own`, `ltype_own_at_len`, `ltype_obown_at`
  - bytes_layout.v (6): `syn_mty_uniq_bor`, `syn_mty_uniq_bor_sized`, `syn_bytes_at_thin_ptr`, `syn_bytes_uniq_bor`, `bt_marks_norm`, `prfn_den_bt_bfree`
  - lpath.v (18): `parray_set_forall`, `fields_own_depth_mono`, `fields_gown_depth_mono`, `ltype_own_struct_field`, `pctx_gown_ntail`, `ltype_own_gstruct_field`, `ltype_own_concat_l`, `ltype_own_concat_r`, `ltype_own_elem`, `ltype_own_asslice`, `pctx_own_depth_mono`, `wp_ptr_load_expr`, `pctx_gown_pe_wp`, `wp_pctx_expr_mask`, `wp_pctx_expr`, `struct_pad_retype`, `pctx_own_reset0`, `pctx_own_reset`
  - lstate.v (7): `psum_all_pinj`, `length_bfit`, `bfit_length`, `prfn_breg_proph`, `bover_inserts`, `bover_fill_fields`, `prfn_den_box`
  - ltype.v (44): `shrblk_bnode_false_b`, `shrblk_node_false_b`, `shrblk_node_depth_mono`, `struct_node_hmap_mono`, `sum_node_mono`, `asslice_node_mono`, `sum_node_sum`, `union_node_mono`, `ltype_own_cp_union_owned`, `union_node_union`, `leaf_owned_depth_mono`, `rleaf_owned_depth_mono`, `fields_node_hmap_lastb_mono`, `ltype_own_gcp_owned_depth_mono`, `ltype_own_cp_owned_depth_mono`, `rblk_owned_fire`, `leaf_owned_s_rleaf`, `ltype_own_gcp_intro`, `ltype_vown_intro_nshr`, `gofty_owned`, `gofty_owned_split`, `gleaf_ofty_eq`, `uniq_node_otoks`, `uniq_node_split`, `fields_node_split`, `unblock_shr_blocked_vown`, `fields_ofty_own`, `struct_ofty_unfold_own`, `urest_ok_ubytes`, `ofty_owned_enum`, `union_bytes_split`, `union_bytes_join`, `cbytes_union_unfold`, `cbytes_union_fold`, `cbytes_union_moved_unfold`, `cbytes_union_moved_fold`, `sum_ofty_unfold_own`, `oroot_own_ty_inv`, `uniq_ofty_unfold_own`, `uniq_ofty_fold_own`, `fields_array_bytes`, `rbytes_slice_elems_array`, `rbytes_slice_elems`, `ltype_own_gcp_leafb`
  - own.v (5): `pad_own_sizes`, `pad_own_struct_layout`, `bytes_own_iff`, `fields_bytes_own_app`, `struct_pad_layout`
  - pctx_acc.v (11): `wp_pctx_ptrs`, `wp_pctx_ptr`, `pctx_ptrs_bptrs`, `pctx_in_region_cred`, `hole_bown_own`, `vroot_xbytes_xset`, `pctx_vptrs_pe_wp`, `wp_pctx_vptrs`, `wp_pctx_vptr`, `wp_pctx_vfptrs`, `wp_pctx_vb`
  - pctx_retype.v (2): `struct_goffsets_retype`, `pctx_obgown_retype`
  - pctx_tree.v (6): `xset_length`, `hole_cond_len`, `ltype_own_gplug_open`, `ltype_own_gplug_close`, `pctx_obgownx_change`, `pctx_obgownx_depth_mono`
  - place_fat.v (3): `tstruct_fat_own_gen`, `tstruct_ofty_fat_own`, `tstruct_tail_slice_own`
  - place_forget_gen.v (2): `pctx_own_reset_gen0`, `pctx_own_reset_ulm`
  - place_own.v (1): `ownptr_ofty_unfold_own1`
  - place_puniq.v (2): `type_change_vplace_pre_instr`, `wp_pctx_vlfptrs`
  - place_read.v (1): `big_sepL_cread`
  - place_res.v (3): `res_leaf_to_ofty`, `res_leaf_uniq_to_shr`, `sum_res_unfold_own`
  - place_res_rslv.v (1): `vroot_res_impl`
  - place_root.v (1): `rofty_owned_share`
  - place_shr.v (1): `ofty_owned_share`
  - place_slice.v (1): `ltype_own_slice`
  - place_union.v (1): `pctx_uend_owned`
  - slice_own_place.v (3): `slice_own_elems_gen`, `slice_own_elems`, `ownptr_fat_conv_own`
  - tstruct_ty.v (5): `bytes_own_meta_eq`, `bytes_own_tstruct_sized`, `tstruct_head_own`, `vbytes_own_tstruct_split`, `struct_vpad_tstruct_slice`
  - uniq_util.v (16): `cbytes_aligned`, `cbytes_at_thin_ptr`, `cbytes_uniq_bor`, `cbytes_uniq_bor_gen`, `cbytes_box_gen`, `cbytes_fval`, `cbytes_fval_some`, `cbytes_fbytes`, `fbytes_cbytes`, `rfbytes_pmeta`, `rfbytes_rbytes_pmeta`, `fbytes_ex`, `rfbytes_ex`, `fbytes_at_fbytes`, `rfbytes_at_rfbytes`, `blocked_owned_fire`
  - value_ctx.v (1): `wp_val_cells_store`
- Build: `make clean && make -j8` from scratch at the final state: exit 0, 2818 s (47 min), no
  `Admitted`/`admit`. The interface report is regenerated with `make interface-axioms` after it.

**Remaining gaps** (unchanged by this round): `res_upers` keeps its `⌜prfn_bfree r'⌝` premise
(and with it `prfn_bfree`, `pctx_rfn_den_change`, §8.27), `prfn_sden` and the exact `prfn_sval`
(exact guards in the compound share, §8.27), `lty_shrinb false` at boxes and unions, and no
E-9 in `type_memcpy_copy_place_instr` (§8.25, by decision).

## 9. Follow-ups (branch `exact-followups`)

Phases and rules: `design_docs/followups-handover.md`.

### 9.1 P1: the exact shared value of a box

**The observation (verified).** Neither the sharing predicate of `own_ty` (own.v, `ty_shr`
reads `x.1.1` and `x.2` only) nor the frozen bytes of a box (`bytes_frz_box_gen`, bytes_exact.v:
the pointer cell at `x.1.1` with the metadata of `x.2`) depends on the box bytes `x.1.2`. So the
box case of `shrin_share` (place_share_comp.v) takes the shared value `((l', bs0), y')`, with the
bytes `bs0` of the refinement, and no longer opens the guard of the pointee's frozen bytes.

**Definitions (bytes_layout.v).**
- `prfn_sval` at a box `inr (l', bs, r')`: `y.1 = (l', bs) ∧ prfn_sval r' y.2` (the approved
  equation of §5.1); `prfn_sval_box` states it.
- `prfn_nu` at a box: `prfn_nu r'` (true when the pointee has no structured nested unique borrow
  and no unfolded union); `prfn_sval_nu` and `prfn_sval_nu_den` get the box case (the bytes of
  the denotation are `prfn_breg r' bs π = bs` by `prfn_sval_bmask`).
- `prfn_sden` at a box: `(v.1, prfn_sden r' v.2)` (it only puts back the chunks of the unions
  now); `prfn_sval_den`'s box case follows. `prfn_sden` stays for the unions (P3).
- `prfn_nu_bfree` is deleted (false at boxes now). Its only user, `res_bnode_cpd_share`
  (place_share_comp.v), takes `prfn_bfree` from `lty_vcl_rfn` (lty_wf.v), which gets a third
  conjunct `prfn_bfree (lty_rfn lt x ζm q)` (a place of `lty_vcl` has no box anyway).

**Shareable places (lty_wf.v).** `lty_shrinb u (OwnPtrLty n lt')` is `syn_sized 𝔅 ∧
lty_shrinb u lt'` (the conjunct `u = true` is gone), so `lty_shrin` admits boxes with a sized
pointee. Extended with a box case: `lty_rfn_wit`, `lty_rfn_nu`, `lty_rfn_shrin_rsv`; so
`lty_rfn_sval_exact`, `lty_rfn_sval_exact_tstruct` and `lty_rfn_sval_exact_u` (unchanged proofs)
cover boxes. The proofs that case-split on `lty_shrinb` (`lty_shrin_otoks`, `lty_shrin_okeys`,
`lty_shrin_bok`, and the box case of `shrin_share`) destruct one conjunct less; the other
case-splits (place_share.v, place_res_ops.v, place_read.v, place_proj_rules.v) go through the
generic `lty_rfn_sval_exact` and needed no change. `lty_ucpd` (the shared-blocked compound
referents of a unique borrow in a shared place) admits boxes with it; `uniq_cpd_share` goes
through unchanged (it needs only `lty_rfn_shrin_rsv`). The exact rules with `lty_shrin`
(`lty_sleaf_comp`, `lty_sleaf_shrblk`, `lty_rleaf_shrblk`, `crleaf_shrblk`, `vcleaf_shrblk`,
`type_share_vplace_noshr_shrblk_cpd`, the compound shares of place_share_comp.v) cover places
with unfolded boxes with unchanged proofs.

**`lty_scnt`** is unchanged (a manifest item): the box keeps its step `S (lty_scnt lt)`; the
credit that paid for the later of the extracted guard is now unused (dropped in the share).

**`grd_extract_frz`** is still used, by the union case of `shrin_share` (the field's fancy bytes
for `union_merge`); `node_zgrd` (the guard of the frozen bytes returned by the share) is still
needed there and for the box node itself.

**Public statements.** No statement of a rule changes. Definitions in the manifest: `prfn_sval`
(the approved equation) and `lty_shrinb` (weaker: admits boxes at `u = false`); their manifest
descriptions are updated.

**Example spec change** (examples/compound_box_union.v, `share_whole_box`, still by
`type_share_place_ucomp_instr`): the post is exact.
- old: `λ post '-[x], λ mask π, ∀ fb, syn_vfbytes_ok (𝔄:=structₛ PL [intₛ i32; intₛ i32]) (pctx_get K x.1).2 fb → post -[(pctx_vloc K (lty_size lt) x.1, ((((pctx_get K x.1).1.1, fb), (pctx_get K x.1).2) : ~~(boxₛ (structₛ PL [intₛ i32; intₛ i32])))); x] mask π`
- new: `λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]`

The proofs of `read_shared_box_field` (compound_box_union.v) and `share_shared_box_field`
(examples/shrblk_relational.v) lose the `syn_vfbytes_ok` conjunct (no spec change).

**New example** `share_whole_box_field_exact` (compound_box_union.v; `!assumptions` line in the
manifest): `x: Box<S>`, `S { b: Box<(i32, i32)>, n: i32 }`, `x.b` unfolded with `(*x.b).0`
shared at `β`, shared as a whole at `α ⊑ β` by the exact rule (`type_share_place_instr`,
`lty_sleaf_comp`): the reference is at `pctx_get K x.1`.

**What the union case needs (P3).** The shared value of a union is `(union_merge UL 𝔅l rc i fb,
ponly i (Some z))` with `fb` the frozen bytes of the field's guard (extracted by
`grd_extract_frz`). For `y.1 = rc` the guard returned by the field's share must be at the bytes
of the field's chunks in `rc` (the bytes of its tree): exact guards in the compound share, as
the handover says. The box case does not need this, because the box value does not carry the
pointee's bytes into anything the share must produce.

### 9.2 P2: boxes with unsized pointees in shared places

**Shareable places (lty_wf.v).** `lty_shrinb u (OwnPtrLty n lt')` is `(syn_sized 𝔅 ∨
lty_sshape lt' ∧ lty_enozcell lt') ∧ lty_shrinb u lt'` (weaker than `syn_sized 𝔅 ∧ …`): the
pointee may be a slice place (`ArrayLty`, `ConcatLty`, `SliceLty`) of elements without
zero-sized cells, at both `u` (the exact `lty_shrin` and the relational `lty_ushrin`). Helper
lemmas `lty_box_shrin_enozcell`, `lty_box_shrin_ssized`. Extended: `lty_rfn_wit` (so
`lty_rfn_sval_exact` covers these boxes; `lty_rfn_nu`, `lty_rfn_shrin_rsv` unchanged proofs),
`lty_shrin_bok` (new `lty_bok_sshape_uroot`: a slice place byte-observable as a part of a slice
place is byte-observable at the root of a region). `lty_shrin_otoks`/`lty_shrin_okeys`,
`lty_shrin_ushrin`, `lty_wfg`, `lty_sok`/`lty_cfacts`/`lty_scnt` unchanged (`lty_scnt` keeps
`S (lty_scnt lt')` at a box; the slice pointee counts as at any other position).

**The share (place_share_comp.v).** The box case of `shrin_share` is generic in the pointee
(sized or a slice place); no new case of the induction. The differences from the sized case:
- the pointer cell is the fat one already (`ptr_vcell_at l l' (prfn_pmeta r') bs`); the
  metadata of the refinement is that of the value (`lty_box_rfn_pmeta`), and that of the shared
  value of the pointee too (`lty_rfn_sval_pmeta`: for a slice place, `prfn_sval` is a
  `Forall2`), so the guard of the frozen bytes of the box (`bytes_frz_box_gen`) is at the
  metadata of the shared value;
- the valid range of the pointee for the induction hypothesis comes from `oroot_ok` of the box
  at the witness of the refinement (same metadata, `syn_vbsize_pmeta`);
- the flag of the fat position of the pointee does not matter for a slice place
  (`ltype_bown_vsized` takes `syn_sized 𝔄 ∨ lty_sshape lt`; `lty_sshape_fatb`);
- the shared view of the pointee (needed by the sharing predicate of `own_ty`) is built from
  the slice node view returned by the induction (`node_view_box_pointee`:
  `shr_view_slice_of_slice_view`, with the alignment, the valid range and the valid metadata
  (`array_len_of_range`) from `oroot_ok` of the box, as §10.1 of shrblocked-lty.md does
  through `pctx_ptrs`). `shr_view_slice_of_slice_view`, `vbytes_grd_slice_of_elems`,
  `lty_sshape_fold(_gen)` moved up into the section `shrin_share`.
The guard `node_zgrd` of the pointee (per element for a slice) is dropped at the box, as in the
sized case; the guard returned for the box node is that of its pointer cell. No new guard and no
new guard composition.

**Not done: structs with an unsized tail as pointee** (`ltys_tshrin`). Their share is
`tstruct_shrin_share`, proven after and from `shrin_share` (it needs the validity of the
metadata, which the rule has from the root or the body of the borrow, and `shrin_share_stmt`
is for sized or slice places only). The box case would need it inside the induction of
`shrin_share`: a joint induction, or `shrin_share_stmt` generalized to the places of
`lty_ushapeb` with a premise on the metadata (which `oroot_ok` gives at a box). Not cheap; left
out. `lty_cunblk` (the compound unblock in `Owned` mode) keeps its box case for sized
pointees; the unblock of such a place goes through `unblock_tctx_vplace_shr_deep`.

**Public statements.** No statement of a rule changes. Definition in the manifest:
`lty_shrinb` (weaker at boxes); its manifest description is updated.

**New examples** (examples/compound_fat.v; `!assumptions` lines in the manifest):
`share_whole_box_field_slice` (`&*x` for `x: Box<T>`, `struct T { v: Box<[i32]>, n: i32 }`, `x.v`
unfolded to the split slice place of compound_fat.v with its first element shared at `β`,
shared as a whole at `α ⊑ β` by the exact rule `type_share_place_instr`/`lty_sleaf_comp`; the
reference is at `pctx_get K x.1`) and `unblock_whole_box_field_slice` (after `α`, by
`unblock_tctx_vplace_shr_deep`). No existing example spec changes. The proofs of `share_whole_box`,
`share_whole_box_field` and `share_whole_box_field_exact` (compound_box_union.v) pick the
sized disjunct of the box condition (no spec change). The new examples and `share_whole_box_field_exact` apply their
rule with `tyexact` (each is a single rule: `tyapply`, for rules with a continuation, does not
apply).

**For P3.** Nothing new: the box case still drops the pointee's `node_zgrd` (the box value
carries no pointee bytes); for an exact union guard P3 only concerns the union case and the
guards that the slice nodes already return (per element, `node_zgrd` slice case).

### 9.3 P3: exact guards in the compound share (skipped at the budget gate)

P3 was scoped and not implemented: the estimate (about 3.5–4.5 days of focused work, with
several near-full rebuilds from `ltype.v`) is well above the ~2-day budget, and the work is the
case the gate names: the guard statement of every case of the share induction changes, and the
interpretation of shared-blocked places (leaves and compounds) in `ltype.v` changes, with
consumers in about ten files. No code was changed.

**Why the union case needs more than the union case.** The union node (`union_bnode`, ltype.v)
has `ufield_ok`: `∀ π, union_merge UL 𝔅l rc i (bt_bytes (tπ' π)) = prfn_uchunks rc s π`, and
`prfn_uchunks rc s π = rc` whenever the field has a shared value (`prfn_sval_bmask`). So the
exact union value `(rc, ponly i (Some z))` follows as soon as the guard of the field's frozen
bytes returned by the share is at `bt_bytes (tπ' π)` (the bytes of the field's tree), instead
of at some `fb` with only `syn_fbytes_ok z fb` (fancy bytes of a value are not unique). That
guard comes from the field's own share, i.e. from every case of `shrin_share`
(place_share_comp.v), including the two cases that do not create the guard but reuse a stored
one:
- a shared-blocked leaf (`ShrBlocked (OfTy ty) β`): `shr_blocked_owned_b`/`rshr_blocked_owned_b`
  (ltype.v) store `bytes_grd … ty l x` (an existential over the frozen bytes), not a guard at the
  leaf's bytes `fbs`, although every producer (`ofty_owned_share_at`, place_shr.v; place_root.v;
  `shrblk_leaf_fold`, place_shrblk_conv.v; place_fat.v; pctx_acc.v) creates it at `fbs`;
- a shared-blocked compound (`ShrBlocked lt β`): `shrblk_bown` stores `shr_zsview` (ltype.v), a
  guard at some fancy bytes of the shared value, not at `bt_bytes` of the node's tree.
The flagship example `share_whole_union` (a union whose field is shared-blocked) is exactly
the first case, so restricting `lty_shrinb` to avoid shared-blocked fields would not help (and
would strengthen a premise at `u = true`).

**What would have to change (plan, in order).**
1. An exact guard at a tree: e.g. `node_xgrd κ T y l tπ := ⌜vvalid⌝ ∗ □ ∀ π, @[κ]
   &&{↑NllftG; 1}&&> vbytes_frz T l y (bt_bytes (tπ π))` (for a slice: per element, at the
   sub-list of the element), with `node_xgrd → node_zgrd`. Exact composition lemmas at given
   bytes: struct (a variant of `guards_fields_frz`/`bytes_grd_struct_r`, bytes_comb.v, at the
   concatenation of the fields' and the padding's bytes), enum (`bytes_grd_sum_r`), union
   (`bytes_grd_union_r` already builds the guard at `(inr <$> b1) ++ fp ++ (inr <$> b2)`; expose
   it), array/as-slice (`bytes_grd_array_r`, `vbytes_grd_slice_of_elems`), box and unique-borrow
   pointer cells (already at the cell bytes). About 0.5 day.
2. ltype.v: `shr_blocked_owned_b`, `rshr_blocked_owned_b` keep the guard at `fbs` (a
   `bytes_xgrd … fbs` with a projection to `bytes_grd`); `shr_zsview` takes the tree and keeps
   `node_xgrd` (and `shrblk_bown` passes `tπ`). Fix the ~30 uses in ltype.v and the uses in
   bown_obs.v, lpath.v, pctx_acc.v, place_fat.v, place_res_view.v (`share_view_shrblk_cpd`,
   `_fcpd`), place_root.v, place_shr.v, place_shrblk_conv.v, and any proof that destructures the
   guard after unfolding `ltype_obown`. About 1–1.5 days; every iteration rebuilds nearly all of
   `typing/` (ltype.v is near the bottom; a full build is ~47 min).
3. place_share_comp.v: `node_szview` → an exact version at the tree; `shrin_share_stmt` returns
   it; all cases of `shrin_share` (leaf, shared reference, resolved leaf, resolved unique borrows
   `res_bnode_share`/`res_bnode_cpd_share`, `uniq_cpd_share` (both), box, struct
   (`fields_shrin_share`), shared-blocked leaf and compound (from step 2), enum, slice, array,
   split slice, as-slice, union), `tstruct_shrin_share`, and the share rules that store the
   result in `shrblk_bown` (`type_share_vplace_noshr_ucomp`/`_fcomp`/`_tcomp`, the exact rules).
   The union case then takes `y = (rc, ponly i (Some y'))` from `ufield_ok` and
   `prfn_sval_bmask`; `grd_extract_frz` and the later credit `£e` of that case become unused
   and are deleted. About 1–1.5 days.
4. bytes_layout.v / lty_wf.v / examples: `prfn_sval` union case `y = (rc, ponly i (Some z)) ∧
   prfn_sval r' z`; `prfn_nu` at a union `prfn_nu r'`; `prfn_sval_den` becomes
   `prfn_sval_nu_den`-like and `prfn_sden` is deleted (one user, place_res_view.v
   `view_pgrd_map … (prfn_sden _)`); `lty_shrinb false` admits `UnionFieldLty` (drop `u = true`);
   `lty_rfn_wit`, `lty_rfn_nu`, `lty_rfn_shrin_rsv`, `lty_shrin_bok`, `lty_shrin_otoks/okeys`
   union cases; example `share_whole_union` gets the exact post (`post -[(pctx_vloc K (lty_size
   lt) x.1, pctx_get K x.1); x]`, or `(rc, ponly 0 (Some a))`), manifest descriptions of
   `prfn_sval` and `lty_shrinb`. About 0.5 day.

**Risks.** (a) Any lemma that rebuilds a shared-blocked node at a different tree must preserve
`bt_bytes` (marks may change; bytes do not, but this has to be checked lemma by lemma). (b) The
per-element exact guard of slice nodes needs sub-list arithmetic on `bt_bytes` of
`elems_tree`/`bt_concat` for the split-slice and as-slice cases. (c) Kernel-check times of the
examples that unfold shared-blocked places may grow. No statement is expected to become
unprovable; no public rule statement changes (only `prfn_sval` (more precise) and `lty_shrinb`
(weaker) among the definitions in the manifest, and the more precise `share_whole_union` spec).

**For P4/P5.** Nothing of P3 is in place: `prfn_sval` is exact at boxes only; boxes inside a
live `&uniq`'s compound referent (P4) need only P1's box case; unions there (and views through
unions, P5) need P3 first.

### 9.4 P4: boxes inside a live `&uniq`'s shared-blocked compound referent

**Already covered by P1/P2 (checked, no code change).** The shared-blocked compound referents
of a live unique borrow in a shared place (`lty_ucpd`, lty_wf.v; shrblocked-lty.md §9.8) are
`ShrBlocked lt' β` with `lty_ofty lt' = false`, `syn_sized`, `lty_is_cpd lt'`, `lty_uok UIn lt'`
and `lty_shrinb false lt'`. None of these excludes a box any more:
- `lty_shrinb false (OwnPtrLty n lt'')` is `(syn_sized 𝔅 ∨ lty_sshape lt'' ∧ lty_enozcell lt'')
  ∧ lty_shrinb false lt''` (P1, P2); the exclusion of boxes that §9.8 of shrblocked-lty.md
  calls a deviation was this conjunct (`u = true` at boxes before P1);
- `lty_uok UIn` admits `OwnPtrLty` (`lty_uknode UIn`), with the pointee at `URoot`;
  `lty_is_cpd` admits `OwnPtrLty`; the sizedness is that of the whole referent;
- `lty_rfn_shrin_rsv` has a box case since P1 (the refinement of a box is not prophetic when
  that of its pointee is not);
- `uniq_cpd_share` (place_share_comp.v) does not look inside the referent: it copies the
  shared view kept by `shrblk_bown` and needs only `lty_ucpd` (through `lty_rfn_shrin_rsv` for
  the unreservation of the observer).
So boxes inside the referent (sized pointees, or slice-place pointees of elements without
zero-sized cells) are covered. No statement and no definition changes.

**New example** (examples/compound_share.v; `!assumptions` line in the manifest):
`share_whole_uniq_cpd_box_field`: `x: Box<S3>`, `S3 { m: &'κ mut R, x: i32 }`, `R { b: Box<(i32,
i32)>, n: i32 }`, `*x.m` unfolded with its box `b` unfolded (`UniqLty (ShrBlocked (StructLty
+[OwnPtrLty 8 (StructLty +[OfTy; OfTy]); OfTy]) β) κ`) and shared as a whole at `β ⊑ κ`; `&*x`
shared as a whole at `α ⊑ β` by `type_share_place_ucomp_instr`, applied with `tyexact` (a single
rule). Spec as `share_whole_uniq_cpd_field` (relational: the depths and index of `m`). `Print
Assumptions`: `functional_extensionality_dep` only (checked by coqtop; `make interface-axioms`
not run). No existing example spec changes.

**Manifest.** The description of `lty_shrinb` now names the compound referents of unique
borrows (`lty_ucpd`, boxes allowed) and of resolved unique borrows (`lty_vcl`), which it had
left out; the definition is unchanged.

**Out of scope: unions inside the referent.** `lty_shrinb false` still requires `u = true` at
`UnionFieldLty` (the exact shared value of a union needs P3, §9.3, skipped), so `lty_ucpd`
still excludes unfolded unions (and unique borrows) inside the referent.

**For P5.** `lty_vcleaf` (place_res_ops.v) already admits `ShrBlocked lt β` for any `lty_shrin
lt` (so shared-blocked places with boxes inside), but `lty_vcl` (lty_wf.v, the compound
referents of resolved unique borrows) admits only unblocked leaves, tail-free structs and
shared-blocked such places: no box. Widening `lty_vcl` to boxes needs (a) a box case of
`lty_vcleaf`/`vcleaf_view_gen` for an unblocked unfolded box (the shared view of
`own_ty` from the view of the pointer cell and of the pointee), and (b) the observation of the
resolution: `res_upers` (ltype.v) keeps it only under `prfn_bfree r'`, and `lty_vcl_rfn` gives
`prfn_bfree`, which is false at an unfolded box (P1 deleted `prfn_nu_bfree`); so either
`res_upers` keeps the observation without `prfn_bfree` (the P7 item "`res_upers` drops
`prfn_bfree`"), or a box-aware observation. A widening limited to `ShrBlocked lt'` with
`lty_shrin lt'` inside `lty_vcl` hits (b) as soon as `lt'` has a box.

### 9.5 P5: views through boxes; resolved `&uniq` referents with boxes (partial)

**Done: views through unfolded boxes.**
- `view_own` (ltype.v, the view of an unfolded box below a resolved unique borrow) keeps the
  facts of the pointee's location, `⌜oroot_ok l' (prfn_wit r')⌝` (as `own_bnode` does). The only
  producer, `share_view_own` (place_res_view.v), has them from the box's ownership; the closer
  of `view_pctx_acc` (place_res_ops.v) keeps them by `oroot_ok_pmeta` and
  `pctx_rfn_pmeta_change`. Without them the view of a box gives no valid range for its pointee,
  which the shared view of `own_ty` (`ty_vvalid` of the pointee) and the struct and array cases
  of the pointee's own view need.
- `lty_vcleaf` (place_res_ops.v, manifest item) gets the constructor `vcleaf_box n lt :
  syn_sized 𝔄 → lty_vcleaf 𝔄 lt → lty_vcleaf _ (OwnPtrLty n lt)` (a weaker premise of the rules
  that use it: `pctx_vcsleaf`, hence `type_share_place_instr` in a view). `vcleaf_view_gen` is
  generalized over the number `m` of owned pointers above (the pointee is viewed at `m + 1`);
  its box case builds the shared view of `own_ty` from the guard of the pointer cell (thin: the
  pointee is sized, `pm_kind`), the facts of the location and the shared view of the pointee.
  Slice pointees are not covered: the pointer guard of `view_own` is at *some* metadata of the
  right kind, not at that of the refinement, so a slice pointee's length would not match the
  frozen bytes of the box (`bytes_frz_box_gen`); it needs `view_own`'s guard at `prfn_pmeta r'`
  (a change of `view_own`, its producer and the pointer reads in views, ~0.5 day).
- `lty_rlft` (place_res_ops.v, manifest item) goes through boxes (`OwnPtrLty _ lt => lty_rlft
  lt`, before `static`): the lifetimes of the shared-blocked parts of a pointee. No statement
  changes for the places admitted before: every user (`pctx_vcsleaf`, `lty_rleaf_comp`/`lty_crleaf`,
  `lty_sok`/`lty_cfacts` of `ResUniqLty` via `lty_vcl`, `lty_vslft` at compound nodes) admitted
  no unfolded box outside a `ShrBlocked` node, where `lty_rlft` stops.
- New example `share_view_whole_box` (examples/compound_view.v, `tyexact`; `!assumptions` line;
  `Print Assumptions`: `functional_extensionality_dep` only, checked by coqtop): the resolved
  referent of `p: &mut S`, `S { b: Box<(i32, i32)>, n: i32 }`, with `( *p).b` unfolded and the
  first field of its pointee shared at `β`, shared as a whole in the view at `α ⊑ β, κ`; the
  reference is at `pctx_get K x.1` (exact). No existing example spec changes.

**Not done: `lty_vcl` with boxes (resolved `&uniq` referents with boxes, shared from outside),
and `res_upers` without `prfn_bfree` (the second half of P7).** `res_bnode_cpd_share` needs the
observation `⟨π, (π ξ).1 = prfn_den r' π⟩` of the resolved node; `res_upers` keeps it only
under `prfn_bfree r'`. The producer (`uniq_nval_res_cpd`) has it unconditionally; the obstacle
is the consumer `unblock_tctx_oplace_res`: unblocking a leaf below an unfolded box (or union)
of the resolved referent turns a prophetic leaf (`PlaceGhost`, whose byte prophecy overlays the
box bytes in `prfn_den`) into `PlaceIn`, while the box bytes in the value keep the bytes of
the time of the borrow, so the denotation changes and the observation is false in general.
The fix is the approved shape change #3 of §3.2.8 for that rule (write the final bytes with
`pctx_wset K2 … (PlaceGhostB …)`, as `unblock_tctx_oplace` does). Its proof needs:
1. a denotation lemma `prfn_den (pctx_rfn K (pctx_wset K x y fb) ζm q ri) π =
   prfn_den (pctx_rfn K x ζm q rg) π` (`rg` the ghost leaf, `ri` the unblocked one) by
   induction on `K`; the box and union cases go through `prfn_bmask_plug` (bmask_plug.v), which
   needs `pctx_hfits` of the in-region segment, i.e. (`pctx_hfits_valid`) the valid range of the
   region root (the referent: `res_bnode`'s `ty_vvalid`; a box: `view_own`'s `oroot_ok`, now
   there) and `length bs = syn_vbsize` of the box bytes (not in `view_own` yet; from
   `own_bnode`'s tree pin in `share_view_own`); the union case needs a chunk law like
   `upin_write` for `uover`/`union_merge_at`; ~1 day;
2. a lemma extracting these facts for the nodes on the path of `K2` from the view (or a
   variant of `view_pctx_acc` returning them), ~0.3 day;
3. the invariance of the view under `pctx_bset` (`lty_view` ignores the box bytes and union
   chunks, but the refinement of the context changes), by induction on `K`, ~0.3 day;
4. the rule: new relation, the closing at `pctx_wset`, `res_upers` without premise (ltype.v,
   rebuild), deletion of `prfn_bfree`, `prfn_bfree_struct`, `pctx_rfn_den_change`, the third
   conjunct of `lty_vcl_rfn`; `place_res.v`'s `res_nested` (no box on `K2`, spec unchanged);
   ~0.3 day.
Then `lty_vcl` gets a box case (`OwnPtrLty _ lt'` with `syn_sized` and `lty_vcl lt'`; the
compound referents then include `ShrBlocked lt'` with boxes inside), `lty_vcl_vcleaf` and
`lty_vcl_rfn` (box case of `prfn_sval`/`prfn_nu` from P1) extend, `res_bnode_cpd_share` takes
the observation unconditionally; example: `share_whole_resuniq_cpd_field` with a box in the
referent; ~0.3 day. Total about 2–2.5 days, beyond the remaining budget of this phase, so not
started. A cheaper alternative (not approved, a stronger premise of an existing rule): restrict
`unblock_tctx_oplace_res` to contexts `K2` with no box or union in the region of the hole
(then `pctx_rfn_den_change` holds without `prfn_bfree`, and `res_upers` can drop it), ~0.5 day;
it loses the unblock below a box inside a resolved referent, which is covered today.

**Public statements.** Definitions in the manifest: `lty_vcleaf` (weaker: one more
constructor) and `lty_rlft` (box case, see above); descriptions updated. No rule statement
changes.

### 9.6 P6: exact corollaries of the relational share and read rules

**The `prfn_nu` corollaries as planned are redundant (checked).** `prfn_nu` is false at every
`UniqLty`/`ResUniqLty` node (their refinement is always `inr`, lpath.v) and at every
`UnionFieldLty` node at a value whose field entry is `Some` (the only owned case), and
`lty_shrinb true` differs from `lty_shrinb false` only at these three nodes (`u = true ∧ …`).
So a place of `lty_ushrin` whose refinement is `prfn_nu` at all its (owned) values is a place of
`lty_shrin`, and the contents of every `ShrBlocked` node are `lty_ushrin` (`lty_wfg`). For such
places the exact rules exist already:
- whole share: `type_share_place_instr` with `lty_sleaf_comp` (`lty_shrok`) has the premises of
  `type_share_place_ucomp_instr` with `lty_shrin` for `lty_ushrin` (`pctx_sok` holds for a
  sized hole, `pctx_sleaf` at a context without shared reference is `lty_sleaf … true`); a
  corollary of `type_share_place_ucomp_instr` would add nothing, and none is added;
- read and share at a projection of a `ShrBlocked lt β` with `lty_shrin lt`: `type_read_proj_instr`
  / `type_share_proj_instr` with `prd_shr`/`pctx_sleaf` (`lty_sleaf_shrblk`), which need in
  addition only `α ⊑ pctx_blft K` (and allow unsized places and views).

**What is not covered: exactness along the projection.** The shared value `y` of a place with
an unfolded unique borrow differs from its value only in the depths and index of the borrow
(and, for unions, in the chunks). A read or a share at a projection that does not end at (or
contain) such a node sees only the locations of the pointers on the way and the value at the
hole, which `prfn_sval` fixes: boxes have the location and bytes of the refinement (P1), unique
borrows the location and the current value. So the corollaries are stated per projection:
- `pctx_agree K y x` (place_proj_rules.v): `y` and `x` agree along `K` (the locations of the
  pointers, the value at the hole; equality below the other steps); `pctx_agree_thin_ptr`: the
  location of the hole is the same; `proj_ctx_agree`: `g ks y = g ks x` and `o ks y ↔ o ks x`
  for the functions of `proj_ctx`.
- `lty_sagree lt K' := ∀ x ζm q y, prfn_sval (lty_rfn lt x ζm q) y → pctx_agree K' y x`;
  `lty_sagree_shrin`: `lty_shrin lt → syn_sized ℭ → lty_sagree lt K'` (the planned `prfn_nu`
  case, via `lty_rfn_sval_exact`). For a concrete place it is proved by computation (unfold
  `prfn_sval_struct`/`prfn_sval_box`, destruct).
- `type_read_proj_ushrblk_exact_instr` and `type_share_proj_ushrblk_exact_instr`: the premises
  of `type_read_proj_ushrblk_instr`/`type_share_proj_ushrblk_instr` and `lty_sagree lt K'`; the
  posts are those of `type_read_proj_instr`/`type_share_proj_instr` (`m` the identity):
  `o (idx_vals zs) (pctx_get K x.1) ∧ post (g (idx_vals zs) (pctx_get K x.1) -:: x -:: zs)`,
  and for the share the reference at `(pctx_vloc (PShr α K') (lty_size (OfTy ty))
  (pctx_vloc K (lty_size (ShrBlocked lt β)) x.1, pctx_get K x.1), g (idx_vals zs) (pctx_get K
  x.1))`. Proofs: the relational rule and `typed_instr_tr_eq` (thin).
The places they cover beyond the existing exact rules: projections beside or through unfolded
unique borrows (and beside unfolded unions) of a shared-blocked compound place, and the
`lty_shrin` places without `α ⊑ pctx_blft K`. Not covered: a projection that ends at a unique
borrow or a union node, or a whole share (`pjs = []`) of a place with one (the depths/index
and the chunks stay relational there).

**Public statements.** New: `pctx_agree`, `lty_sagree` (definitions of the side condition),
`lty_sagree_shrin`, the two rules (manifest). No existing statement changes.

**Example spec change** (examples/shrblk_relational.v, `share_shared_box_field`, now by
`type_share_proj_ushrblk_exact_instr`): the location of the reference is exact.
- old: `λ post '-[x], λ mask π, ∀ l, post -[(l, phd (pctx_get K x.1).2); x] mask π`
- new: `λ post '-[x], post -[(pctx_vloc (PShr β K') (lty_size (OfTy i32t)) (pctx_vloc K
  (lty_size (ShrBlocked lt α)) x.1, pctx_get K x.1), phd (pctx_get K x.1).2); x]`

`read_shared_uniq_field` (shrblk_relational.v) and `read_shared_box_field`
(compound_box_union.v) keep the relational rule: their specs are exact already (proved from
`prfn_sval` by hand), so the exact rule would not make them more precise.

**New examples** (shrblk_relational.v; `!assumptions` lines; `Print Assumptions`:
`functional_extensionality_dep`, `eq_rect_eq`, checked by coqc): `share_shared_uniq_field`
(`&(*x).n` at `γ ⊑ α` through `x: Box<S>`, `S { m: &mut i32, n: i32 }`, `x.m` unfolded, shared
as a whole at `α`: the reference is at the field `n` of the value, at its location) and
`read_shared_uniq_deref` (`*(*x).m` read through the same place, through the unique borrow: the
value read is `uniq_bor_current (phd (pctx_get K x.1))`). The examples apply the rules with
`eapply` and `typed_instr_tr_eq`, as the other examples of the projection rules: `tyexact`
needs the transformer of the rule up to conversion, and the specs are stated at `'-[x]`
without the trivial bound `o … = True` (`'(x -:: zs)` at `zs : plist _ []` is not convertible
to it).

### 9.7 P7 (first half): the box kids of `prfn_den_bt`/`prfn_bexact` (not done)

**The idea checked.** Read a box node of a byte tree like a nested unique borrow: `prfn_den_bt`
at `boxₛ` would be `prfn_den r` (the bytes `prfn_breg r' bs` of the refinement and the pointee at
`prfn_den r'`), `prfn_bexact` at `boxₛ` would be `True`, and `prfn_bt_val` at `boxₛ` the identity.
Neither definition is a manifest item, and no rule statement mentions them, so the change would
be internal. The trees themselves would keep their kids: `prfn_bpins_t` reads the pins of a
pointee at the kid, and `own_bnode`'s pin `bt_bytes (tπ' π) = prfn_breg r' bs π` stays.

**Why the box kids are not redundant after P1.** P1 made the *shared value* of a box exact
(`prfn_sval`). The box kids of `prfn_den_bt`/`prfn_bexact` serve the *owned* unblock, which P1
does not touch. The joint equalizer of a node (`prfn_beqz`, ltype.v) is built from those of
its children *at their trees*. At a box (the `OwnPtrLty` case of the owned unblock in ltype.v,
`fat_bytes_unblock_fold_m` on the pointee) the pointee returns
`prfn_beqz r' tπ' x fbs`, i.e. `prfn_den_b r' tπ' :== vπ x`, and the box's equalizer
`prfn_den_b (inr (l', bs0, r')) bπ :== vπ ((l', fbs), x)` follows *only because* `prfn_den_bt`
reads the kid (`ptr_bcell_kid`). If the box read `prfn_den r'` instead, this step would need
`prfn_den_b r' tπ' = prfn_den r'`, i.e. the exactness of the pointee's tree, inside ltype.v.
Today that exactness reaches the pointee through the box conjunct of `prfn_bexact` itself: the
exactness of a body's tree (`cpd_state`, `prfn_bok`) covers the pointees of its boxes. Dropping
the conjunct leaves no source for it in ltype.v. `ltype_bown_exact` (bown_obs.v) is downstream
and needs `ptr_valid_range`, `lty_bok` and `lty_rok`.

**What it would take.** Do what the nested unique borrow does (§8.26's deviation): put
`⌜∀ π, prfn_bexact r' (tπ' π) π⌝` into `own_bnode` (ltype.v, rebuild from there). Then every
producer of `own_bnode` that changes the pointee or its tree must prove it, with
`prfn_bexact_inl` at leaves or `ltype_bown_exact` with its premises. The producers are in
pctx_acc.v (the closers through a box), pctx_tree.v, place_own.v, place_proj_cases.v,
place_puniq.v, place_res_view.v, place_share_comp.v, slice_own_place.v and the `Uniq` case of
`OwnPtrLty` in ltype.v. The estimate is about 1–1.5 days. That is not a simplification: the
exactness invariant moves from the tree reading to the box node, a conjunct is added to
`own_bnode`, and new obligations appear at about ten producers, against the loss of one
conjunct in `prfn_bexact` and one case in `prfn_den_bt`/`prfn_bt_val`. It does not help the
second half (`res_upers` without `prfn_bfree`, §9.5): that obstacle is about `prfn_den` of a
resolved referent, which does not read byte trees.

**Decision.** Not done (no code change). The box kids stay as the means by which the exactness of
a region's tree reaches the pointees of its boxes, as described in §8.26.

### 9.8 P3 (branch `exact-unions`): exact guards in the compound share, done

Handover: `design_docs/exact-unions-handover.md`. Implemented as planned in §9.3, with these
choices:

- **Exact guards** (own.v): `bytes_xgrd G E n ty l x fbs := ⌜ptr_valid_range l (ty_bsize ty)⌝ ∗
  (G &&{E; n}&&> bytes_frz ty l x fbs)` and `vbytes_xgrd` (value-dependent); `bytes_grd` is
  their existential (`bytes_xgrd_grd`). Exact compositions at the concrete bytes the old
  `_r` lemmas already built inside: `bytes_xgrd_struct_r` (at `fill_fields (zip offsets fbss) (inr
  <$> bs)`, from `fields_frz_xgrd`, `guards_fields_xfrz`), `bytes_xgrd_sum_r` and
  `bytes_xgrd_union_r` (at `(inr <$> b1) ++ fp ++ (inr <$> b2)`), `bytes_xgrd_array_r` (at
  `concat fbss`, given the element lengths). The old `bytes_grd_struct_r`, `bytes_grd_sum_r`
  are derived from them; `bytes_grd_union_r` had no other user and is gone.
- **Stored guards** (ltype.v): the shared-blocked leaves keep the guard at their own bytes `fbs`
  (all producers created it there). `shr_zsview κ ty r tπ` (the shared view kept by
  `shrblk_bown`) takes the tree and has the guard at some `fbs` with `syn_sized 𝔄 → ∀ π,
  bt_bytes (tπ π) = fbs`: exactness only for sized places, since only a sized shared-blocked
  compound can be the field of a union, and the unsized shares (`tstruct_shrin_share`, the fat
  share of a slice place) need no exact composition for the whole (`shr_zsview_unsized`).
  No lemma rebuilds a shared-blocked node at another tree (risk (a) of §9.3 did not occur); the
  fold of a compound into a leaf (`shrblk_leaf_fold`) gets the leaf bytes from the constant tree
  of the compound, which are the bytes of its guard.
- **The share** (place_share_comp.v): `node_xgrd κ T y l fbs` (a slice node: `fbs = concat
  fbss`, each element at its bytes, with its length) and `node_xsview κ T r tπ` (`∃ y fbs, ⌜prfn_sval
  r y⌝ ∗ ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗ node_view ∗ node_xgrd`); `shrin_share_stmt` returns
  `node_xsview … tπ`. The trees of all shareable nodes have constant bytes (leaves: their byte
  state; pointers: the cell bytes; structs/enums/unions/slices: composed), proven case by case.
  The element trees of slices use `bt_bytes (tπ' inhabitant)` (`elems_tree_bytes_const`,
  `elems_tree_bytes_len`); the array case takes the element lengths from `ltype_bown_len`.
  Union case: `ufield_ok` at the field's tree and `prfn_sval_bmask` give `union_merge UL 𝔄l rc
  i fb = rc`, so the shared value is `(rc, ponly i (Some y'))` and the guard is at the bytes of
  the union's tree. Deleted: `grd_extract_frz`, `node_zgrd`, `node_szview`,
  `shr_proc_wand_guard`; the credit `£e` of the union case is dropped (`lty_scnt`, a manifest
  item, is unchanged).
- **`prfn_sval`** (bytes_layout.v, manifest definition, more precise): at an unfolded union `y.1
  = s.1` and the field exact (`prfn_sval_union`: `∃ z, prfn_sval r z ∧ y = (rc, ponly i (Some
  z))`). `prfn_sden` and `prfn_sval_nu_den` are deleted: `prfn_sval_den` is now `prfn_sval r y →
  ∀ π, prfn_den r π = vπ y π` (its users: `share_view` of a shared-blocked compound in a view,
  place_res_view.v; `res_bnode_cpd_share`).

**Example spec change** (examples/compound_box_union.v, `share_whole_union`, still by
`type_share_place_ucomp_instr`): more precise post (no fancy bytes).
- old: `λ post '-[x], λ mask π, ∀ a fb, (pctx_get K x.1).2 -!! 0%fin = Some a → syn_fbytes_ok (𝔄:=intₛ u32) a fb → post -[(pctx_vloc K (lty_size lt) x.1, ((union_merge UL Ul (pctx_get K x.1).1 0%fin fb, ponly (Xl:=Ul) 0%fin (Some a)) : ~~(unionₛ UL Ul))); x] mask π`
- new: `λ post '-[x], λ mask π, ∀ a, (pctx_get K x.1).2 -!! 0%fin = Some a → post -[(pctx_vloc K (lty_size lt) x.1, (((pctx_get K x.1).1, ponly (Xl:=Ul) 0%fin (Some a)) : ~~(unionₛ UL Ul))); x] mask π`

**Unions in the referents of live unique borrows (`lty_ucpd`, weaker).** The referent condition
(in `lty_ucpd` and in the `UniqLty` case of `lty_shrinb`) is `lty_shrinb true lt' ∧ lty_nouq lt'`
instead of `lty_shrinb false lt'` (implied by it: `lty_shrin_ushrin`, and `lty_shrinb false`
admits no unique borrow): the
referent may contain unfolded unions, but no unique borrows (`lty_nouq`, new manifest
definition: no `UniqLty`/`ResUniqLty` node; their refinements are prophetic). `uniq_cpd_share`
needs only that the refinement of the referent is not prophetic: `lty_rfn_ushrin_rsv`
(`lty_ushrin` and `lty_nouq`; union case by `prfn_rsv_union`), which replaces
`lty_rfn_shrin_rsv` (its only user was `uniq_cpd_share`). `guards_fields_frz` is deleted (the
struct guards are combined at given bytes, `guards_fields_xfrz`). No other proof changed.

**Not done: unions in the exact rules (`lty_shrinb false`), views through unions (`lty_vcleaf`),
`lty_vcl` with unions — a blocker of the value, not of the bytes.** The exact rules give the
reference at the value of the place (`lty_rfn_sval_exact`: `prfn_sval (lty_rfn lt x ζm q) y → y
= x`). At an unfolded union the value `x = (rc, ys)` of the type context may have `Some` entries
at other fields (the refinement keeps only field `i`, `lty_rfn_union`; nothing in the
interpretation constrains the others), while the shared value is `(rc, ponly i (Some z))`
(`prfn_wit` and the sharing predicate of `union_ty`, `union_ty_shr_ponly`, are at `ponly`). So
`y = x` is false for such values, and `lty_rfn_wit` fails at unions; the same holds for the
shared view of a view at its value (`vcleaf_view_gen`). Options: (a) leave unions relational:
`type_share_place_ucomp_instr` with the now exact `prfn_sval` gives the reference at `(rc, ponly i
(Some z))` (the examples do this); (b) new exact rules whose post is at a normalized value
(`lty_snorm lt x`: the other entries of the unfolded unions set to `None`), no change of the
existing rules, about 1 day; (c) an invariant in the interpretation of `UnionFieldLty` (the other
entries `None`, the unfold rule establishes it), which makes `y = x` true, about 2 days and a
change of the union nodes in ltype.v. `lty_vcl` with unions additionally needs `res_upers`
without `prfn_bfree` (§9.5). `lty_cunblk` through union nodes does not depend on P3 (the
compound unblock gives back the node at the same tree); not done.

**New examples** (examples/compound_box_union.v; `!assumptions` lines):
`share_whole_union_field` (`x: Box<S>`, `S { u: U, n: i32 }`, `x.u` unfolded at `a` with `a`
shared at `β`, shared as a whole at `α ⊑ β`; spec: `∀ a, (phd (pctx_get K x.1)).2 -!! 0 = Some a
→ post -[(…, -[((phd (pctx_get K x.1)).1, ponly 0 (Some a)); phd (ptl (pctx_get K x.1))]); x]`,
by `type_share_place_ucomp_instr` and `typed_instr_tr_eq`: the transformer of the rule is the
relational `∀ y, prfn_sval … y → post …`, so `tyexact` gives only that) and
`share_whole_uniq_cpd_union_field` (`M { m: &'κ mut S, x: i32 }` with `*x.m` shared as a whole
at `β ⊑ κ` and its union unfolded: a union in a live `&uniq`'s compound referent, by `tyexact`;
relational spec as `share_whole_uniq_cpd_box_field`).
