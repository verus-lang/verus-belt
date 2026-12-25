# One form for the view of an unfolded union (`view_union`)

Plan only (no `.v` change). Branch `union-d17` (worktree `~/verus-belt-union3`),
on top of HEAD `e43e1aeb`. It replaces decision V-a/V-b of `design_docs/union-d17-handover.md`
("Stage R: blockers found", point 1). It also gives R2b of `design_docs/union-counting-handover.md`
(decisions 49/50) for free. Everything is done on `union-d17`, with a single merge at the end of D17.

## 0. Summary

- **Today** (`view_union`, ltype.v:2608) there are two forms. The **leaf form** is used when no
  valid field is a "byte owner" (`uvrole … = Some false`, i.e. every valid field is `OfTy` at
  `PatLeaf`). It is the view of the folded union at `(rc, xs)`. The **focus form** has exactly
  one owner `i`. It holds `union_rest_grd` (the bytes outside field `i`) and the views of all
  valid fields. In it, `rc` is not tied to memory. With two owners the view is `False`, which is
  where UP-d26's disjunct of `lty_no_opened` comes from. Both forms come from union-places
  (focus/passive roles, real bytes owned by the focused field). The counting design has no
  roles: every byte of the node is in the storage (`bkslots`) or owned by one exclusive leaf
  (`X = union_excl UL 𝔅l Xs`, with `Xs = ults_excl lts`).
- **Proposed single form** (§1): a mirror of `union_cnode` that owns nothing.
  - the pattern fact;
  - `∃ fbs`: the length and the alignment, a pin that ties `rc` (overlaid with the masks of the
    fields, as `union_cpins`) to `fbs` outside `X`, and, when the valid fields are cell-free,
    the fact that `fbs` is plain outside `X`;
  - one guard `@[κ] &&{↑NllftG; g+1}&&>` of the plain bytes of `fbs` at every position outside
    `X`;
  - the view of **every** valid field at its offset. There are no roles, no `uvrole`, no
    `union_rest_grd`, and the view is never `False` because of the number of non-`OfTy` fields.
- **What it fixes.**
  - (a) The union case of `vcleaf_view_gen`: whole-union copy reads and shares in a resolved
    view. With every valid field `lty_vcleaf`, `X = []` and the masks are `None`, so
    `rc = union_fchunks fbs`. The union's `bytes_frz` guard is then assembled from the union
    guard and the fields' guards. Their hidden bytes agree with `fbs` by a new and-agreement
    lemma (§2.4).
  - (b) R2b: `share_view_union` needs no restriction, so UP-d26's disjunct is deleted from
    `lty_no_opened`.
  - (c) V-a is not needed: there is no new `pctx_rleaf` conjunct.
- **A finding that holds whatever the view form (§3).** After a leaf below an unfolded union
  inside a resolved view is unblocked (`unblock_tctx_oplace_res`, place_res_ops.v:1165), the
  union's chunks in the new value are **stale**. The new value is built by `pctx_set`, and
  `union_put` keeps `x.1`. A whole-union read after that would claim stale chunks. The owned
  and `Uniq` unblocks avoid this by writing the final bytes into the chunks (`pctx_wset` →
  `pctx_bset`, `union_merge_at`). The resolved-view unblock must do the same (stage U3): a
  bytes-updating closer of `view_pctx_acc`, and the relation of the (unprinted)
  `unblock_tctx_oplace_res` changes. Without this, no design of the view can prove D17's view
  reads of unions.
- **Public changes**: all are pure weakenings (§5).
  - `lty_no_opened` loses UP-d26's disjunct.
  - `lty_vcleaf` gains a union constructor, and so does `lty_crleaf` (already planned for
    stage R).
  - The stage-R items already approved stay as they are (`lty_compb`, `lty_rlft` union case).
  - Nothing else printed changes (`view_union`, `uvrole`, `union_rest_grd`, `view_pctx_acc`,
    `unblock_tctx_oplace_res` are internal).
- **Estimate.** About 6–7.5 days for the view work (§6, stages U0–U5). Together with the rest
  of stage R (owned/`Uniq` reads, blocker 2: 1–2 days; `lty_compb`/`lty_rlft` fallout,
  `crleaf_copy_gen`, examples: about 2 days), D17 has about 9–11 days left.

## 1. The proposed view

```coq
(* ltype.v; replaces uvrole/uvchild/view_union. [Xs] are the exclusive bytes of the
   fields ([ults_excl lts]), passed by [lty_view] as [union_cnode] gets them. *)
Definition uvchild {𝔅} (oc: option (lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ))
    (p: lpat) (or: option (prfn 𝔅)) d g tid l : iProp Σ :=
  match oc, or with Some f, Some r' => f p r' d g tid l | _, _ => True end.

(* The chunks [rc] overlaid with the masks of the fields [rs] agree with [fbs] outside [X]
   (the form of [union_cpins] with the tree bytes replaced by [fbs] outside [X]). *)
Definition union_vpin UL {𝔅l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (X: list nat) fbs : Prop :=
  ∃ bπ: proph (list fbyte),
    (∀ π, union_fchunks UL 𝔅l (bπ π) = prfn_uchunks (UL:=UL) rc rs π) ∧
    (∀ π k, k ∉ X → bπ π !! k = fbs !! k).

(* The plain bytes of [fbs] outside [X]. *)
Definition ubytes_out l (X: list nat) fbs : iProp Σ :=
  [∗ list] k ↦ fb ∈ fbs, if decide (k ∈ X) then True else gfb (l +ₗ k) fb.

Definition view_union (κ: lft) (UL: union_layout) {𝔅l} (Xs: list (list nat))
    (cs: hlist (λ 𝔅, option (lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)) 𝔅l)
    (p: lpat) (r: prfn (unionₛ UL 𝔅l)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
  match r with
  | inl _ => False
  | inr (rc, rs) =>
      ⌜upat_p rs = hcmap (λ _ oc, bool_decide (is_Some oc)) cs⌝ ∗
      ∃ fbs, ⌜length fbs = union_size UL 𝔅l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔅l)) ∧
               union_vpin UL rc rs (union_excl UL 𝔅l Xs) fbs ∧
               uplain_out UL 𝔅l (upat_p rs) (union_excl UL 𝔅l Xs) fbs⌝ ∗
        (@[κ] &&{↑NllftG; g+1}&&> ubytes_out l (union_excl UL 𝔅l Xs) fbs) ∗
        [∗ list] j ∈ fin_enum (length 𝔅l),
          uvchild (cs +!! j) (pat_nth p j) (rs -!! j) d g tid (l +ₗ union_offset UL 𝔅l j)
  end%I.

(* lty_view, UnionLty case *)
| UnionLty UL tyl lts => λ m p,
    view_union κ UL (ults_excl lts)
      (hmap (λ _ ol, match ol with Some lt => Some (lty_view lt κ m) | None => None end) lts)
      (pat_sum p)
```

`uplain_out UL 𝔅l vm X fbs` says that every byte of `fbs` outside `X` is plain, except inside a
valid field that may embed cells (`¬ syn_nocell`). It is a pure fact, which the producer gets
from `union_frest` and from the fields' fancy bytes. The consumer needs it, because a label
`inl _` has no ownership (`gfb (inl _) = True`) and would not be tied by the guard. See §2.4
and §4 (cells).

Notes.
- **It owns nothing.** The guard and the pure facts are persistent. The children's views are as
  today; the only non-persistent parts are the borrows of the blocked leaves.
- **Why the whole bytes and not "the fields' guards plus a rest guard".** That variant
  (`union_rest_grd` generalized to the bytes outside all valid fields, with
  `bytes_frz_g_union_fold_all` assembling the union's guard from the fields' guards) does not
  tie `rc` inside the fields' ranges. The fields' views hide their bytes (`vbytes_grd` is
  `∃ fbs, G &&> vbytes_frz …`), so nothing relates `rc` to them. This is exactly the gap of the
  focus form. The union-level guard has to cover the fields' ranges too, at every byte where
  that is possible: every byte outside the exclusive bytes `X`, whose contents may change below
  a blocked leaf. The multi-entry fold is still used, in the consumer (§2.4).
- **`X` is computed** from the place types (`ults_excl lts`, the same `Xs` as `union_cnode`).
  So the consumer knows `X = []` when every valid field is `lty_vcleaf`. This requires the
  closers to keep `lty_excl` (§2.3), and the unblock to shrink `X` while updating the chunks
  (§3).
- **The pin in "prophecy form"** (`bπ`, as `union_cpins` with the tree bytes) is chosen so
  that the producer copies it from `union_cnode`. In `union_tpin` the tree bytes are `fbs`
  outside `X`. The consumer specializes it: with no prophetic leaf, `prfn_uchunks rc rs π = rc`.

## 2. Producers and consumers

| Site | Change | How | Effort |
|---|---|---|---|
| ltype.v `view_union`, `uvrole`, `uvchild`, `union_rest_grd` (+ `_later_mono`), `lty_view` | new form (§1); delete `uvrole`; `union_rest_grd` has no other user (grep), so delete it | — | 0.25 d (full rebuild from ltype.v) |
| ltype.v `lty_no_opened` | delete `((ults_nsome lts <=? 1) \|\| all OfTy) &&` | text | with the above |
| place_res_view.v `lty_view_depth_mono` | one branch | weaken the guard's laters | small |
| place_res_view.v `lty_view_guard_proph` (union, :785) | keep only today's focus branch (views of all valid fields, `view_pgrd_union`); the leaf branch goes | already written for all fields | small |
| place_res_view.v `lty_view_pgrd` / `lty_sbl` | `lty_sbl` (printed) unchanged; pgrd as above | — | small |
| place_res_view.v `share_view_union` (:1913) | one case, no second premise | §2.1 | 1 d |
| place_res_view.v :3241 (`lty_no_opened` → `share_view_stmt`) | drop the `Hmx` argument | — | trivial |
| place_res_ops.v `view_pctx_acc` (union case, :288–388) | one branch; the closer keeps `fbs`, the guard and the pin; delete the `pctx_uhole` premise | §2.2 | 0.5 d |
| place_res_ops.v `view_pctx_valid_pure`/`view_pctx_valid` (union case) | one branch (only `pctx_in`, `union_offset_bound`) | — | small |
| place_res_ops.v new bytes-updating closer, `unblock_tctx_oplace_res` | §3 | §3 | 1.5 d |
| place_res_ops.v `lty_vcleaf`/`lty_crleaf` union constructors, `vcleaf_view_gen` union case | §2.4 | §2.4 | 1.5–2 d |
| bytes_comb.v `gfbytes_and_agree` (new) | §2.4 | `and_own_discrete_ucmra` + `own_valid` | 0.25 d |
| place_read.v `wp_view_racc`, place_share.v `wp_view_sacc` | nothing (they call `vcleaf_view_shared`); `view_pctx_acc` callers prove the new closer premise `lty_excl lt' = lty_excl lt` | `done` (read: same `lt`; share: `OfTy`/`ShrBlocked`/vcleaf have `[]`) | small |
| place_union.v `tctx_(un)fold_vplace_shr_union`, `type_(un)fold_vplace_shr_union_instr` | **none**: they work on `ShrLty` places (shared-reference views, `place_pshr.v`), never on `view_union` (grep: `view_union` occurs only in ltype.v, place_res_ops.v, place_res_view.v) | — | 0 |
| `lty_shrinb`/`lty_shrin` (stage S), `shrin_share` | none (owned/`Uniq` shares; `lty_vcl` still excludes unions) | — | 0 |

### 2.1 `share_view_union` (producer)

Today (decision 53) there are two branches: the leaf share of the folded union (fold_all and
`gcells` from the fields), and the focus branch (the slots outside `i`, then the IH at
`γ :: bk` for every valid field). The new proof is the focus branch, with two changes:
- **The guard.** It now covers every byte outside `X = union_excl UL 𝔅l Xs` instead of the
  bytes outside field `i`. The slots outside `X` are `Some` (`uslots`, `elem_of_union_excl`).
  The proof applies `bkslots_grd_gfbytes` byte by byte (`k = 1`) and combines the single-byte
  guards with `guards_and_point` + `mown_and` (distinct locations). It could also be done in
  one go with a variant of `bkslots_issue` over a set of positions.
- **The pure facts** are taken out of the borrow first, as today: `length fbs`, the alignment,
  `union_vpin` (with `bπ := λ π, bt_bytes (tπ π)` from `union_cpins` and `union_tpin`), and
  `uplain_out` (from `union_frest` for the bytes no field covers, and from the cell-free
  fields' `ty_fbytes`).

The IH is applied to every valid field. The focus branch already does this for the siblings of
the focused field: `OfTy` fields through `share_view_ofty` at `bk`. A field with cells works at
any backend (decision 51 (2), `guards_bytes_frz_b`). The leaf branch (cells of the folded union
from fold_all) is deleted. Its fold lemmas stay, for the consumer and for C4 (F). The step
budget is unchanged: the children are already shared in parallel in the focus branch.

**R2b.** Nothing in this proof needs at most one non-`OfTy` field. So the second premise of
`share_view_union` and UP-d26's disjunct of `lty_no_opened` are deleted.

### 2.2 `view_pctx_acc`, union case

The proof has a single branch: take the view of field `i` out of the big separating conjunction
(the code of today's focus branch), then apply the IH. The closer puts back the same `fbs`, the
same guard and the same pin. For this to hold:
- **The pin after the change.** `rs` changes at entry `i` from `r` to `r'`. The pin
  (`prfn_uchunks`) depends on the masks of `r'`, so the closer needs the new hole's mask to
  equal the old one outside `X`. Every non-unblocking caller keeps the mask: a read keeps the
  hole; shares turn `OfTy` into `ShrBlocked`, both at `PlaceIn` refinements. So the closer gets
  the internal premise `lty_excl lt' = lty_excl lt ∧ (∀ π, prfn_bmask r' _ π = prfn_bmask r _ π)`.
  Alternatively it can be derived from a small lemma "a hole with the same `lty_excl` and no
  prophetic leaves has mask `None`". The unblock is the one caller that changes it, and it uses
  §3.
- **`X` after the change.** `X` is unchanged because `lty_excl lt' = lty_excl lt`, through
  `lty_excl_plug`.
- **The `pctx_uhole` premise is deleted.** A direct field of a union no longer has a role.
  `unblock_tctx_oplace_res` loses its `pctx_uhole K2 = false` premise (internal), and the
  passive-field special case of the proof (≈60 lines) goes.

### 2.3 `view_pctx_valid`

Only `pctx_in` is used. The union case becomes one branch.

### 2.4 The consumer: `vcleaf_view_gen`, union case (fixes D17's view reads and shares)

New constructors. The read constructor is planned as in the handover; the share constructor is
new:

```coq
| crleaf_union {𝔄l} UL (tyl: typel 𝔄l) lts : ultys_crleaf 𝔄l lts → lty_crleaf _ (UnionLty UL tyl lts)
| vcleaf_union {𝔄l} UL (tyl: typel 𝔄l) lts : ultys_vcleaf 𝔄l lts → lty_vcleaf _ (UnionLty UL tyl lts)
(* ultys_crleaf: nil; None; Some lt with syn_nozcell 𝔄 ∧ lty_crleaf 𝔄 lt
   ultys_vcleaf: nil; None; Some lt with syn_nocell 𝔄 ∧ lty_vcleaf 𝔄 lt *)
```

`crleaf_vcleaf_gen` needs `lty_crleaf 𝔄 lt → syn_nocell 𝔄` (the fold is `Copy`, hence `NoCell`).
That is a small new lemma by induction, or `syn_nocell` can be added to `ultys_crleaf` too.

Proof of the union case, at `lty_rfn (UnionLty …) y ζm q` (so `rc = y.1`, and `rs` holds the
`lty_rfn` of the fields at the entries of `y`):
1. `X = []`. New lemma `lty_vcleaf_excl : lty_vcleaf 𝔄 lt → lty_excl lt = []` (by induction;
   blocker 2 needs the same lemma for `lty_crleaf`). Then `ubytes_out l [] fbs = gfbytes l fbs`.
2. `rc = union_fchunks fbs`. With no prophetic leaf (`prfn_bmask (lty_rfn lt y' …) = None` for
   a vcleaf `lt`, a new lemma by induction), `prfn_uchunks rc rs π = rc`. From `union_vpin` with
   `X = []`, `bπ π = fbs`.
3. The fields. The IH (`vcleaf_view_gen` at `l +ₗ union_offset j`, valid range from the node's
   validity and `union_offset_bound`) gives `□ shr_view (κ ⊓ lty_rlft lt_j) ty_j y_j`, hence
   `∃ fbs_j`, a guard of `bytes_frz ty_j (l +ₗ offset_j) y_j fbs_j`, and `ty_shr`.
4. The guard. All guards are weakened to `G := @[κ ⊓ lty_rlft U]` (with
   `lty_rlft U = ⊓` of the valid children). Then the target `S_n := bytes_frz (lty_fold U) l y fbs`
   is built by iterating `guards_and_point` with point targets
   `S_k := gfbytes l fbs ∗ ⌜facts of fields < k at their slices of fbs⌝`. At each step,
   `S_k ∧ bytes_frz ty_k … fbs_k ⊢ S_{k+1}`:
   - the new lemma `gfbytes_and_agree : gfbytes l fbs ∧ gfbytes (l +ₗ o) fbs' ⊢
     ⌜∀ k, plain positions agree⌝`, proved with `and_own_discrete_ucmra` and `own_valid` (the
     heap byte elements agree at a location);
   - `fbs_k` is plain (cell-free field), and `fbs` is plain in field `k`'s range (`uplain_out`),
     so `fbs_k = list_slice offset_k size_k fbs`;
   - the pure facts of field `k` (`ty_fbytes`, fancy value) transfer to the slice.
   
   Finally `S_n ⊢ bytes_frz` by the pure fold `union_frepr_fold` (the pure part of
   `bytes_frz_g_union_fold_all`): the conditions on cells hold trivially, so `gcells` is
   `True`. The alignment is outside the guard (from the view) and goes back inside.
5. `ty_shr (union_ty …) y` is the separating conjunction of the valid fields' `ty_shr`
   (`union_ty_shr_lookup` / `union_gho_own_fin`-style), at the intersection, by `ty_shr_lft_mono`.

This also covers nested unions: an inner union is a field whose IH is this case. Zero-sized
fields are covered as well: empty slices.

## 3. Stale chunks after an unblock in a resolved view (needed for any view form)

- **The problem.** `unblock_tctx_oplace_res` (place_res_ops.v:1165) unblocks a `UniqBlocked`
  leaf at `K2` inside a resolved referent. Its relation is
  `x'.1.2 = pctx_set K x.1.2 (uniq_bor_set_current y (pctx_set K2 … (pctx_get K2 …y')))`, and
  `pctx_set` at `PUnionF` is `union_put`, which keeps `x.1`. So below a union (`K2 =
  PUnionF i (GPField …)`, reachable today, `pctx_uhole K2 = false`) the chunks keep the bytes
  from before the borrow. The leaf's new value and memory hold the final bytes.
- **Why it is harmless today.** The focus form does not tie `rc`. But a whole-union read
  (D17) would return the memory chunks while claiming `pctx_get K z'` with the stale `rc`.
  Today's leaf form ties `rc`, but it can never be reached after such an unblock. With any view
  that ties `rc` (this one, or V-b), the closer, which keeps `z`, cannot re-establish the tie.
- **How owned and `Uniq` mode do it.** `unblock_tctx_oplace` (place_own.v:784) and
  `unblock_tctx_vplace_deep` (place_puniq.v:1236) write the final bytes into the chunks with
  `pctx_wset` (`pctx_bset`, `union_merge_at` at `PUnionF`). The bytes are `oplace_blk_finb`,
  the `PlaceGhostB` of the leaf.
- **The fix (U3).**
  - The relation of `unblock_tctx_oplace_res` uses `pctx_bset K2 (pctx_set K2 …) 0
    (PlaceGhostB w ζi π)`, the same prophecy of the final bytes, available from the leaf's
    `PlaceGhost w ζi` (`Hpin` from the inheritance, as in the owned proof).
  - `view_pctx_acc` gets a second closer, for a hole whose old place type is exclusive (its range
    is in `X`). Its input is the new hole's view and a guard of its plain bytes at `fbs'`. Its
    output is the view at `pctx_rfn K (pctx_bset K z 0 fbs') …`. At each `PUnionF` step of the
    region it:
    - replaces `fbs` by `fbs` with the hole's range set to `fbs'`;
    - merges the two guards (`guards_and_point` + `mown_and`, distinct locations since the range
      was in `X`);
    - re-proves the pin: `union_merge_at` puts `fbs'` into `rc` exactly where the old mask was
      `Some`, and the new mask is `None`;
    - re-proves `uplain_out`: the new bytes are plain or in a cell field.
  - Pointer steps end the region: `pctx_bset` is the identity on a `PUniq` step, and at a `POwn`
    step it updates the box's recorded bytes, which `view_own` ignores. Elsewhere it is the old
    closer.
  - The unblock proof passes `fbs` (the bytes from the inheritance), the guard from
    `leaf_share_vview_at`, and `Hpin` for the relation.
- **Bonus.** The denotation of the view is then preserved by the unblock: the chunks overlaid
  with the old mask equal the new chunks at the actual `π`. That is what the resolution recorded
  (`lty_view_guard_proph`). Today, after such an unblock, the denotation's chunks change from
  "overlaid" to "stale"; nothing reads them, but it is a latent inconsistency worth removing.
- **Status: to confirm in U0** with an example before anything else (§6):
  `p: &mut U`, `U { a: (u32, u32), b: u32 }`, `r = &mut (*p).a.0`, resolve `p`, `*r = 5`,
  `end r`. Then the whole-union read `let c = *p` must see the new chunks. If U0 finds that the
  chunks are already updated somewhere else, U3 shrinks to the closer change.
- **Not a public change.** `unblock_tctx_oplace_res` and `view_pctx_acc` are not printed.
  examples/place_res.v uses the lemma; its spec obligations get `pctx_bset_nounion` (the
  identity on paths without union or box steps) or the new bytes.

## 4. Risks

- **Cells in views.** The union view's guard has no ownership of label bytes, so a cell field's
  labels in `rc` cannot be tied to its view. The design restricts the new union constructors to
  cell-free valid fields: `syn_nocell` in `ultys_vcleaf`, automatic for reads (`Copy` ⇒
  `NoCell`). Unions with cell fields still have views (the producer works with cells,
  decision 51 (2)); they cannot be read or shared as a whole in a view, which they cannot be
  today either. A later extension: a pure "labels of `rc` = labels of the fancy values of the
  entries" fact in the view.
- **Zero-sized cells.** These are excluded by `syn_nocell`. Zero-sized fields are covered.
- **Nested unions in views.** The inner union is a field (§2.4), and the producer works at
  `γ' :: γ :: bk` (decision 53). The masks lemma and `lty_vcleaf_excl` recurse through unions.
- **`inv` flag.** Unchanged: `false` at union fields. The view does not mention it.
- **Laters, credits, receipts.**
  - The union guard is at `g+1` laters, as `union_rest_grd` was and as `shr_view` needs.
  - The producer gets it after the same step as the slot guards (`bk_wf` one step later,
    decision 53).
  - The consumer combines guards at the same `g+1`.
  - The bytes-updating closer adds no credit: the guard merges are persistent combinations.
  - The unblock's receipt accounting is unchanged.
- **`gfbytes_and_agree`.** It is new, but it follows `mown_and`'s technique
  (`and_own_discrete_ucmra`). It needs points-to elements that agree at a location (the heap
  camera); check this in U1.
- **The masks lemma.** `prfn_bmask (lty_rfn lt y ζm q) = None` for a vcleaf `lt`.
  Shared-blocked leaves are refined `PlaceIn` (or their sval). Check `lty_rfn` of `ShrBlocked`
  and of a box (`(l', bs, r')`, the mask of the pointer cell).
- **The closer premise `lty_excl lt' = lty_excl lt` plus the masks.** If a caller outside
  read/share/unblock appears (grep found only these three), it must prove the premise.
- **Statement drift.** `view_union` occurs only in three files, so the full rebuild from ltype.v
  surfaces everything quickly with `make vos`.

## 5. Public changes (against memory-model `88dafd7e`, on top of S and R0)

| Printed item | Change | Weakening? |
|---|---|---|
| `lty_no_opened` | union case: `((ults_nsome lts <=? 1) \|\| all OfTy) && foldr …` → `foldr …` | yes (R2b; the give-up rules accept more referents) |
| `lty_vcleaf` | new constructor `vcleaf_union` (+ mutual `ultys_vcleaf`) | yes (`pctx_vcsleaf`, a premise, accepts more) |
| `lty_crleaf`, `lty_compb`, `lty_rlft` | as planned for stage R (decision 1 (a), approved): union constructor, `true`, intersection over the valid children | as recorded in the handover (the `lty_rlft` union case holds in every rule but is not a textual weakening) |
| `pctx_rleaf` | **no change** (V-a not needed) | — |
| `lty_sbl`, `lty_shrinb`, place_union.v view rules | no change | — |

Internal: `view_union` (new form), `uvrole` (deleted), `uvchild`, `union_rest_grd` (deleted),
`view_pctx_acc` (new closer premise, `pctx_uhole` premise deleted, second closer),
`unblock_tctx_oplace_res` (relation with `pctx_bset`, `pctx_uhole` premise deleted),
`share_view_union` (premise deleted). Nothing printed is strengthened.

## 6. Stages and estimate (all on `union-d17`; gate `make -j16 vos && make -j16 vok` per stage)

| Stage | Content | Estimate |
|---|---|---|
| U0 | Confirm the stale-chunk finding (§3) on the example, and the owned path (`pctx_wset`); check `lty_rfn` masks of vcleaf places; check the heap agreement for `gfbytes_and_agree` | 0.25 d |
| U1 | ltype.v: new `view_union`, `lty_view` case, delete `uvrole`/`union_rest_grd`; `lty_no_opened` (R2b); bytes_comb.v `gfbytes_and_agree`; full rebuild | 0.5 d |
| U2 | place_res_view.v: `lty_view_depth_mono`, `lty_view_guard_proph`, `share_view_union` (one case, guard outside `X`, pins), :3241 | 1–1.5 d |
| U3 | place_res_ops.v: `view_pctx_acc` (one branch, new premise, no `pctx_uhole`), `view_pctx_valid(_pure)`, the bytes-updating closer, `unblock_tctx_oplace_res` (relation, proof), examples/place_res.v | 2 d |
| U4 | stage R's view part: `lty_compb`/`lty_rlft` union cases (approved), `lty_crleaf`/`lty_vcleaf` union constructors and schemes, `crleaf_vcleaf_gen`, `lty_vcleaf_excl`, masks lemma, the union case of `vcleaf_view_gen` (§2.4); fallout in place_share.v/place_read.v | 1.5–2 d |
| U5 | examples: E4/E5 in views (`p: &mut U`, `x0 = &(*p).a.x.0; let c = (*p).a`; `p: &mut Box<U>`, `let c = **p`); unblock-then-read (§3); R2b give-up of a union with two non-`OfTy` valid fields (`&u.a.x.0` and `&u.b.0` alive, give-up of `&mut U`); manifest (`lty_no_opened`, `lty_vcleaf` descriptions, `!assumptions` lines) | 1 d (slow `Qed`s) |
| then | stage R's owned/`Uniq` part (blocker 2: `crleaf_bread_gen` exposes the tree bytes, the union case on `union_cnode`, `crleaf_copy_gen`), examples E4 in `Owned` mode | 1–2 d (+ ~1 d fallout/examples) |
| close | `make clean && make -j16`, `make interface`, `make interface-axioms`, `tools/unused_items.py`, statement-level interface diff; single merge of `union-d17` | 0.5 d |

The view work is about 6–7.5 days, and D17 has about 9–11 days left in total. The order: U0–U3
(the view) first, because they make R2b and the view reads possible; then U4, the owned/`Uniq`
part of R, and the examples. The owned/`Uniq` refactor (blocker 2) does not depend on the view
and can be done before or after U4. Doing it after U4 lets the two union cases of
`crleaf_bread_gen` and `vcleaf_view_gen` share their pure lemmas (`prfn_uchunks` with `None`
masks, `lty_crleaf` ⇒ `lty_excl = []`, the fold).

## 7. Decisions needed

1. Adopt the single form of §1 (replacing V-a/V-b). Recommended.
2. Fix the stale chunks of the resolved-view unblock (§3, U3), with the bytes-updating closer
   and the `pctx_bset` relation of `unblock_tctx_oplace_res` (internal). This is required for
   D17's whole-union reads in views. Alternative: no whole-union reads or shares in views,
   i.e. V-a, but still with R2b.
3. Restrict view reads and shares of whole unions to cell-free valid fields
   (`syn_nocell` in `ultys_vcleaf`; automatic for reads). Recommended now; the cells extension
   comes later.
4. Delete UP-d26's restriction from `lty_no_opened` in this branch (R2b). Recommended: it is a
   pure weakening, and an example is planned in U5.
