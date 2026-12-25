# Do we still need `btree`? (byte trees after exact bytes and exact unions)

Design evaluation only (no `.v` change). Branch `union-counting` at `dbdd6bd6` (mid C2, decision 27
open). Question (user): `btree` was introduced because of stale chunks; we have since moved away
from stale chunks; do we still need it, and can we get rid of it?

## 0. Summary

- **What we need is a byte state per region: its bytes and its marks. We do not need the tree
  part.** The kids (the trees of pointees, keyed by pointer offset) and the denotation that reads
  them (`prfn_den_bt`) were introduced for one reason: the refinement's box bytes and union chunks
  were stale, so the current pointee bytes could only come from a tree (§1). Exact bytes
  (`exact-bytes.md` I1/I2) and exact unions (P3) removed that reason. On every reachable state,
  `prfn_den_bt r t = prfn_den r` (`prfn_den_bt_exact`).
  - Today the **box kids** are only the way the exactness of a region reaches the pointees of its
    boxes (exact-bytes.md §9.7).
  - The **nested `&uniq` kids** are read by nothing. Only the dependency fact `prfn_bdep` threads
    through them.
- **The earlier simplification plan** was P7 (exact-bytes.md §9.7, followups-handover.md
  UPDATE 7, commit `60d14d05`). It was skipped as "not a simplification". The plan dropped the box
  kids but kept the denotation at the tree. Then the box case of the owned unblock still had to
  prove `prfn_den_b r' tπ' = prfn_den r'`, so it needed a new exactness conjunct in `own_bnode`,
  proved at about ten producers (1–1.5 days) and deleting almost nothing.
- **The new observation:** remove the denotation at the tree *together with* the kids. Every
  unblock equalizer, observation and body equation is then stated at `prfn_den r`. The box case
  then needs only the bytes pin that `own_bnode` already has
  (`bt_bytes (tπ' π) = prfn_breg r' bs π`). The union case needs only `union_cpins`' first clause,
  which `union_cnode` already has. So no exactness has to be transported, and the whole exactness
  layer (`prfn_bexact`, `ltype_bown_exact`, `prfn_bt_val`, the `prfn_den_bt_*`/`prfn_bexact_*`
  node laws) is deleted.
- **Recommendation: option (D)** (§3.4): the byte state is `{ bytes; marks }` with no kids, and the
  denotation is `prfn_den`.
  - About +300/−1,400 lines, 2–2.5 days gross. Net, about +1–1.5 days against the K1 route of
    decision 27: K1 is not needed, and the C2/C3 union change lemmas get simpler.
  - **No public statement change**: no manifest item mentions byte trees.
- **When:** now, inside C2, as a sub-stage before pctx_tree.v (§4). The downstream files are
  broken and being rewritten anyway, and the files already ported (ltype.v, lpath.v, bown_obs.v,
  bmask_plug.v) need only local edits.
- **Decision 27:** do not implement K1. Without kids, the union tree of a field is its bytes
  (plus marks), so the kid conflict goes away. One part of decision 27 does not depend on kids and
  stays: the mask-only disjunct of `hole_ucond` must be `ob = None ∧ ∀ π, mask r' = mask r`
  (§5).

## 1. History

### 1.1 Why the tree was introduced

- `union-followups.md` §2.2–§2.3 (T-1, commit `944bcc5d`, 2026-11-17). The body equation of a
  unique borrow states the controller as the denotation of its refinement at its byte state.
  - Then the denotation `prfn_den_bs` read a pointer node by `prfn_den` of the pointee. That
    denotation had **the stale chunks `s.1`** of any union unfolded inside the pointee.
  - The current bytes lived in another region: existential in `own_bnode` for a box, in the inner
    body for a nested `&uniq`.
  - Design: `btree := BT bytes kids`. At a pointer node, `prfn_den_bt` reads the pointee at the
    kid. A nested referent's tree is pinned in its ghost state (`lstate_t`, T-4), so that the
    outer body can read it.
- `box-bytes.md` §0 ("Conclusion: box bytes require T1"). Box refinements also kept **stale bytes**
  "from when the box was unfolded", so the denotation of a box had to read the current bytes from
  the kid.
- Implemented as box-bytes S1 = T1 (`b6f7eb09`, merged `42b1fd76`) and S4 (`90cf5566`, "nested
  trees pinned in the ghost state"). The marks `bt_rmk` were added later by exact-bytes design (B)
  for reserved leaves (§8.16–§8.18, `b528500b`).

### 1.2 What removed the reason

- **Exact bytes** (`exact-bytes.md`, merged `18e0d7b0`).
  - (I1) The recorded box bytes `bs` and union chunks `rc` are those of memory outside prophetic
    leaves.
  - (I2) The denotation of a region is `prfn_breg r' bs`.
  - `prfn_den` itself reads `prfn_breg` at boxes and `prfn_uchunks` at unions (lstate.v:468–500),
    and writes keep refinements in sync (`pctx_bset`).
  - §8.26 added `prfn_bexact`, `prfn_den_bt_exact` and `ltype_bown_exact`, so the tree of every
    place is exact.
  - The §8.26 *deviation* made `prfn_den_bt` at `uniq_borₛ` read `prfn_den r` instead of the kid.
    So the nested-borrow kids (the reason for T-4) have not been read since then.
- **P3 exact unions** (`exact-unions`): `prfn_sval` is exact, and stale union chunks are gone from
  shares.
- **Union counting** (`union-counting.md` §3.2) assumes that "at every other byte all trees are
  the constant `fbs`". That is true of bytes. The kids are the only thing that makes a field's
  tree more than its bytes, and they are what breaks decision 27.

### 1.3 The simplification plan that was dropped (P7)

`followups-handover.md` P7 = item 5: "drop the box kids from `prfn_den_bt`/`prfn_bexact` if a clear
simplification without public statement change". Result (exact-bytes.md §9.7, UPDATE 7): not done.
- It kept `prfn_den_bt` and only changed its box case to `prfn_den r`.
- The owned unblock's box case (ltype.v:8000–8030) gets from the pointee the equalizer
  `prfn_den_b r' tπ' :== vπ x`. It then needs `prfn_den_b r' tπ' = prfn_den r'`, i.e. the
  exactness of the pointee's tree, inside ltype.v, upstream of `ltype_bown_exact` (bown_obs.v).
- Fix considered: an exactness conjunct in `own_bnode` (as `uniq_bnode` has), proved at about ten
  producers (pctx_acc.v, pctx_tree.v, place_own.v, place_proj_cases.v, place_puniq.v,
  place_res_view.v, place_share_comp.v, slice_own_place.v). 1–1.5 days, and nothing deleted but one
  conjunct and one case.

The plan was costly because it removed the kids but kept a reader (the tree denotation) that
needed what the kids carried. Removing the reader as well makes that obligation disappear (§3.4).

## 2. What `btree` is used for today

`btree = BT { bt_bytes : list fbyte; bt_kids : list (nat * btree); bt_rmk : list (option fbyte) }`
(lstate.v:939).

| component | read by | essential? |
|---|---|---|
| `bt_bytes` of the root region | body equation (`bt_bytes (tπ π) = (wπ π).2.1`, `cpd_body`); `pbrel` observation (`ltype_bown_obs`); pins of blocked leaves (`prfn_bpins_t`); union chunks (`union_bchunks` in `prfn_den_bt`, `union_cpins`, `union_tpin`, `union_frest`); `bmask_plug.v`; writes/`hole_rpin`; lengths (`ltype_bown_len`) | **yes**. The root bytes of a region are not determined by its refinement: there are no recorded bytes at the root, padding is free, and labels come from the registry. |
| `bt_rmk` (marks) | `bmark_ok` in `own_bnode` and the `POwn` frame; `union_cpins` clause 2 (possibly unneeded, decision 22); `bt_fill`/`bt_mid`/`bt_app` composition; reserved leaves | **yes** (design (B) of exact-bytes §8.17). This is not tree structure: `bt_slice`/`bt_norm` already erase it. |
| box kids (`own_bnode`: `ptr_bcellb … tπ tπ'`, i.e. `tπ = bt_ptr ptrbytes tπ'`) | `prfn_den_bt` box case (kid bytes and kid denotation); `prfn_bexact` box conjunct; `prfn_bpins_t` box case; `prfn_bt_val`; `prfn_bdep` threading (bown_obs.v:1289–1293); the owned unblock box case (`ptr_bcell_kid`, ltype.v:8007, 8028); `ltype_bown_pin_gen`/`ltype_bown_exact` box cases (bown_obs.v:1632, 2230) | **no**. The kid's bytes are `prfn_breg r' bs` (`own_bnode` already pins this, outside the tree), and its denotation is `prfn_den r'` (exactness). They carry exactness from the root to the pointee (P7), and nothing else. |
| nested `&uniq` kids (`uniq_bnode`: `ptr_bcellb … tπ tπ'`) | only `prfn_bdep` threading (bown_obs.v:1280–1286, with `uniq_bnode`'s own `prfn_bdep r' tπ'`) | **no**. `prfn_den_bt`, `prfn_bexact` and `prfn_bpins_t` ignore them (§8.26 deviation). Resolved borrows keep the dummy kid `bt_leaf []`. |
| `prfn_den_bt`/`prfn_den_b` (the denotation at a tree) | body equation; unblock equalizers (`prfn_beqz`, 23 uses); `ltype_bown_obs`; `bt_agree`; `prfn_den_ok`; resolution (`prfn_den_b_dep`, `prfn_bt_val`, place_res_rslv.v:579) | **no**. It equals `prfn_den` on every exact tree, and all trees of places are exact. It remains only as the target of the equalizers, and that is what forces the exactness to be transported. |
| the tree in `lstate_t` (owner half) | `cpd_state` (`prfn_bdep`, `prfn_bexact`); `cpd_own_t`/`ltype_uown_t`; `own_uown_t` (pctx_acc.v:839) → `uniq_bnode`'s kid | **no** once the uniq kid is gone (optional stage L, §3.5) |

Per consumer named in the brief:
- **Lender fold** (`ltype_owned_bytes_unblock_gen`, `fat_bytes_unblock_fold(_m)`,
  `ltype_uniq_unblock_fold`). Each node's equalizer is built from its children's.
  - Stated at `prfn_den`, the box case is `((l', prfn_breg r' bs), prfn_den r')`, and the bytes pin
    of `own_bnode` gives `bt_bytes tπ'`.
  - The union case's chunk part is `prfn_uchunks rc rs`, which `union_cpins` (clause 1) gives as
    `union_fchunks (bt_bytes tπ)`. Its field part needs no slices (today it rewrites with
    `union_tpin` and `prfn_den_bt_norm`, ltype.v:7915–7919).
  - Struct, sum, slice, concat, as-slice and tail-struct cases need no slice laws, because
    `prfn_den` is structural.
  - The nested `&uniq` case drops its `prfn_den_bt_exact` step (ltype.v:7994).
- **Resolution** (place_resolve.v:182, 285; place_res_rslv.v:579–594, 680). It uses
  `prfn_den_bt_exact` and `prfn_bt_val` only to turn the tree denotation into `prfn_den`. Its
  dependency premise is already `prfn_den r ./ ζl` (`prfn_den_b_dep`). These uses become
  identities.
- **`prfn_bdep`.** It stays for the root region's byte state (bytes, marks). The pointer nodes'
  trees are their constant pointer bytes, so the box and uniq dependency cases become constants.
- **bmask/pins.** Masks are unaffected: box masks are already `None` (lstate.v:439), so a region
  ends at a pointer. `prfn_bpins_t` reads only `bt_bytes` and the box kid. Without the kid it is the
  old byte-level `prfn_bpins` with box case `True`. The pointee's pins are its own nodes' business,
  and they follow from `own_bnode`'s `prfn_breg` pin anyway.
- **Slices** (`tslice`, `bt_slice`, `bt_inkids`, `elems_tree`, `bt_concat`): only `bt_inkids`,
  `bt_sel`, `bt_shift`, `bt_ckids` and `bt_kid` are about kids. Slicing becomes `list_slice` of the
  bytes (marks are already erased by slicing).
- **Opened places** (`OpenedLty`): transparent, with the same bytes. Unaffected.
- **Nested `&uniq` referents.** The outer region holds the pointer bytes only. The referent's
  state is in its own body (`cpd_body`: bytes, pins, dependency). Its denotation is `prfn_den r'`,
  as today.

So the answer to "could the pointer node read the pointee's state from the pointee's own place
interpretation instead of a kid" is **yes, and it does not even need to read it**. The refinement
is exact, so `prfn_den r` already is the pointee's state. The pointee's node keeps its own byte
state with local pins (`own_bnode` already does; `uniq_bnode` and `cpd_body` too).

## 3. Candidates

### 3.1 (A) Flat `list fbyte` per region

Not possible as stated: the marks are a second per-position component that the bytes cannot hold
(they are the current bytes of reserved leaves, while `bt_bytes` has the byte prophecy there).
With the marks added this is (D).

### 3.2 (B) Denotation `prfn_den` only, keep the kids

- Replace `prfn_den_bt`/`prfn_den_b` by `prfn_den` in every statement, and delete exactness.
- The kids then become dead weight: nothing reads them, but every node constructor still builds
  them, and decision 27 still applies (`union_tpin`'s `bt_norm` compares in-kids).
- No reason to stop here.

### 3.3 (C) Drop the kids, keep the denotation at the tree (= P7, extended)

- `prfn_den_bt` at `boxₛ` reads `prfn_den r`, and `prfn_bexact` loses the box conjunct. As P7
  found, `own_bnode` needs `⌜∀ π, prfn_bexact r' (tπ' π) π⌝`, proved at about ten producers
  (with `ltype_bown_exact` and its validity premises).
- It solves decision 27, but it keeps the whole exactness layer, and every future node kind still
  needs `prfn_den_bt_*`/`prfn_bexact_*` laws.
- Estimate: P7's 1–1.5 days plus the kid deletion (about 1 day). More work than (D) and less gain.

### 3.4 (D) (rec) Byte state `{ bytes; marks }`, denotation `prfn_den`

**Definitions** (lstate.v, bytes_layout.v):
- `btree := BT { bt_bytes : list fbyte; bt_rmk : list (option fbyte) }`. Optionally rename it
  `bstate`; the rename is mechanical, about 250 occurrences, and should be a separate commit at the
  end, or skipped.
- `bt_leaf`, `bt_marks` unchanged. `bt_ptr bs _` becomes `bt_leaf bs` (then deleted). `bt_norm`
  and `bt_slice` lose the kid component. `bt_fill`, `bt_mid`, `bt_app`, `bt_concat` drop their kid
  lists.
- Delete `bt_kids`, `bt_sel`, `bt_shift`, `bt_inkids`, `bt_ckids`, `bt_kid`, and their laws
  (`omap_cons_bt`, `omap_concat_bt`, `bt_inkids_concat`, the kid parts of `bt_slice_fill_zip` and
  the other slice laws, `bt_kid_ptr`, `bt_kid_norm`).
- Delete `prfn_den_bt`, `prfn_den_b`, `prfn_bt_val`, `prfn_den_bt_val`, `prfn_bexact`,
  `prfn_den_bt_exact`, `prfn_den_bt_norm`, `prfn_den_b_inl`, `prfn_bexact_inl/_norm/_fields_in`,
  and (place_resolve.v) `prfn_den_bt_den_eq` and `prfn_den_b_dep`.
- `prfn_bpins_t r t` becomes a byte-level `prfn_bpins r (bt_bytes t)` with box case `True`, or
  keep the name with the box case `True`.
- `prfn_bok r tπ := prfn_bdep r tπ ∧ ∀ π, prfn_bpins_t r (tπ π) π` (the third conjunct goes).
- `bt_agree r tπ tπ' := ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)`; the `r` argument goes or
  stays unused. `prfn_den_ok r vπ bπ := ∀ π, vπ π = prfn_den r π`.

**Semantics** (ltype.v, uniq_util.v, lpath.v):
- `ptr_bcellb bk l l' pm tπ := ∃ bs, ⌜∀ π, tπ π = bt_leaf (inr <$> bs)⌝ ∗ ptr_vcell_atb bk l l' pm
  bs`. The kid argument goes, and so does `ptr_bcell_kid`.
- `own_bnodeb`: unchanged except for `ptr_bcellb`. The `∃ tπ'` with the `prfn_breg` bytes pin and
  `bmark_ok` stays: it is the pointee's own byte state. It is the same as `own_node` (Owned mode),
  which already has no kid.
- `uniq_bnodeb`: drops the kid, its `prfn_bdep r' tπ'` and its `prfn_bexact r' (tπ' π) π`. The
  child can stay at the pinned tree (`uown_t`) until stage L.
- `cpd_state γ p r tπ := ghost_var γ (1/2) (lstate_t p r tπ) ∗ ⌜prfn_bdep r tπ⌝`, and
  `cpd_own_t_exact`/`ltype_uown_t_exact` are deleted.
- `cpd_body`: `⌜∀ π, (wπ π).1 = prfn_den r π⌝`, with bytes `bt_bytes (tπ π) = (wπ π).2.1` and
  `prfn_bok r tπ` as today.
- `prfn_beqz r tπ x fbs := (λ π, (prfn_den r π, bt_bytes (tπ π))) :== (λ π, (vπ x π, fbs))`.
- `pctx_obgownb`'s `POwn` case: `ptr_bcellb bk l x.1.1 pm tπ`, with the pointee's frame at its own
  `tπ'`. The root tree no longer contains the hole across pointers.
- `union_tpin`: the slice of the bytes at each valid field is the field's bytes,
  `list_slice (union_offset j) (size j) (bt_bytes (tπ π)) = bt_bytes (tπs j π)`. There is no kid or
  `bt_norm` part.

**Lemma families:**
- **Deleted** (all internal):
  - pbrel_nodes.v: `prfn_den_bt_sum(_fill)`, `_union_fill`, `_slice_concat`, `_slice_app`,
    `_struct_fill`, `_tstruct_fill`, `_asslice`, `tslice_struct_fill`, `tslice_tstruct_fill(_tail)`,
    all `prfn_bexact_*_fill`, and the layout lemmas used only by them (`mty_tuple_field_valid`,
    `struct_field_valid`, `tstruct_field_valid`, `pall_offset_valid_sized`; check them first);
    about 450 lines.
  - bown_obs.v: `ltype_bown_exact` and `bown_exact_stmt` with its case lemmas (about 330 lines).
  - bytes_layout.v: the denotation, exactness and `bt_val` block and the kid laws (about 400
    lines).
  - ltype.v: `prfn_den_bt_union_inr`, `prfn_den_bt_arr_split`, and the slice rewriting in the
    node equalizers.
- **Simplified:**
  - `ltype_bown_obs`: `pbrel (prfn_den r π) (bt_bytes (tπ π))`. Its box case is as today (`pbrel`
    is shallow at pointers). Its union case uses `union_cpins` clause 1 for the chunks and
    `union_tpin` for the field slices.
  - `ltype_bown_dep`: the box and uniq cases are constant.
  - `ltype_bown_pin_gen`: the box case is `True`.
  - The unblock equalizers (§2, "Lender fold").
  - The change lemmas (pctx_tree.v, pctx_acc.v, pctx_retype.v). The pointer-step re-assembly
    `bt_ptr (bt_bytes (tπ π)) (tπ'' π)` (pctx_tree.v:1153, 1648, 1960; pctx_acc.v:1715, 2412, 2466;
    pctx_retype.v:396) becomes "the parent tree is unchanged".
  - Resolution: `prfn_bt_val` and the exactness steps go.
- **Statements that change form** (internal only): about 130 occurrences of `prfn_den_b r tπ`
  become `prfn_den r`, in ltype.v, bown_obs.v, uniq_util.v, pctx_acc.v, place_res_rslv.v,
  place_resolve.v, place_share_comp.v and place_puniq.v. Staging trick: first define
  `prfn_den_b r tπ := prfn_den r`, so that statements keep their form; rewrite the users; then
  delete the definition.

**What gets simpler:**
- Decision 27 disappears (§5). `union_tpin`/`union_tdep`/`union_cpins` speak about bytes (and
  marks) only.
- The `pctx_hasptr` exemption of `PctxUExcl` becomes trivially sound: a change below a pointer
  leaves the parent region's byte state literally unchanged, and box masks are `None`, so
  `union_cpins` and `union_msep` are unchanged too.
- Exactness no longer has to be maintained by anyone. P7's obstacle (§1.3) and the §8.26
  `prfn_bexact` obligations at `prfn_lconv`, `cpd_state_const`, slice/struct producers
  (slice_uniq_place.v:130, 325, place_shrblk_conv.v:71) go away.
- Every future node kind needs one fewer law family (no `prfn_den_bt_*`/`prfn_bexact_*` fill
  laws). That matters for the queued `elaborated_drop`, multi-variant `SumLty` and `MaybeMoved`
  nodes.

**Soundness and provability risks.** No soundness risk at the language level: the semantic
interpretation changes, but adequacy and the type soundness proof are generic in it, and no axiom
is added. The risks are about provability, and each is a fact that a node already records:
1. The union equalizer and observation need `union_cpins` clause 1 at the node's tree. It is in
   `union_cnode`, and in the `PUnionF` frame at the plugged refinement. Decision 22 says it is
   "what the exactness of the node needs", and now the equalizer needs it.
2. The folded union value's chunks must be `union_fchunks` of the returned bytes. Today's proof
   reaches the same point through `union_bchunks_fchunks` and `union_frest` (ltype.v:7908–7912).
   *(expected)*
3. Slice/concat/as-slice equalizers need small `prfn_den` laws for `slice_join`/`take`/`drop`/
   `arr_split`. They are pure and simpler than their `prfn_den_bt` versions, because they need no
   lengths.
4. Any place that relied on `prfn_den_b r tπ` differing from `prfn_den r` (a non-exact tree). None
   was found: exactness holds on all places by `cpd_state`/`ltype_bown_exact`, and the resolved
   referent's dummy kid is already ignored. The `res_upers`/`prfn_bfree` gap is about `prfn_den` of
   a resolved referent and is unchanged.
5. The pointee pins dropped from the outer `prfn_bok`. No consumer outside bown_obs.v reads them
   (place files use `prfn_bpins_t_in`/`_fields_in`/`_uin` only as producers). If one does, the
   `prfn_breg` pin gives them through a pure lemma.

**Estimate** (on union-counting, C2 sub-stage, §4):
- lstate.v, bytes_layout.v, pbrel_nodes.v, uniq_util.v: 0.5 day (mostly deletion).
- ltype.v (nodes, `prfn_beqz`, equalizers, `cpd_state`): 0.75–1 day.
- lpath.v, bown_obs.v, bmask_plug.v: 0.5 day.
- Downstream delta inside the C2/C3 ports (pctx_tree.v, pctx_acc.v, pctx_retype.v, place_*.v,
  about 15 `bt_ptr` sites and about 60 `prfn_den_b` sites): about +0.5 day. This is offset by not
  doing K1 (about 1 day) and by the simpler union change lemmas (no `bt_splice`, no kid-offset
  conditions).
- Total about +300/−1,400 lines, 2–2.5 days gross, about +1–1.5 days net.

### 3.5 Optional follow-ups (not needed for decision 27)

- **(L) The tree out of `lstate`.** After (D), the owner-side tree in `lstate_t` and `cpd_state`
  has one consumer left: `uniq_bnode`'s child at the pinned tree (`own_uown_t`). Give the child the
  existential form (`ltype_own_ogcp … (Uniq κ ξi)`), then:
  - `lstate_t p r tπ` becomes `lstate p r`;
  - `cpd_own_t`, `ltype_uown_t`, `cpd_own_t_dep` and `own_uown_t` go;
  - the T-4 re-ordering of the ghost updates in `cpd_rebody_gen` is no longer needed.
  About 46 uses in 9 files, 0.5–1 day, low risk. Do it after the union-counting merge, or skip it.
- **(P) Pins as a mask equation.** `prfn_bpins r bs π ↔ prfn_breg r bs π = bs`, which is
  roughly what the bmask machinery already expresses. It would unify pins with `bmask_plug.v`.
  Not evaluated in detail.

## 4. Interaction with union counting: when

- **(W1) (rec) Now, as a C2 sub-stage before pctx_tree.v**, on `union-counting`. This keeps the
  one-merge-at-the-end rule.
  - The built files (bytes_layout.v, lstate.v, pbrel_nodes.v, uniq_util.v, ltype.v, lpath.v,
    lty_wf.v, bown_obs.v, bmask_plug.v) get the changes of §3.4.
  - pctx_tree.v and everything downstream are already being rewritten. They get ported once, at
    the new byte state.
  - Gate: those files build (`make -j16 vos` and `vok` on them). Commit, push to `share`, then
    resume C2 step 3 with no K1.
- (W2) After the merge, with K1 now. K1 costs about 1 day, and `union_ksep`, `bt_splice` and the
  kid-offset condition would be deleted again later. The removal itself would then touch every
  file (examples included) at full build cost. About 3.5–4 days in total. Not recommended.
- (W3) On memory-model first, then merged into union-counting. That gives heavy conflicts in
  ltype.v, lpath.v, bown_obs.v and bmask_plug.v, which C1/C2 have rewritten (union nodes,
  backends). Not recommended.

## 5. Decision 27 in the meantime

- Its first case (*below a pointer with siblings*, `union { a: Box<T>, b: usize }`, change at
  `*u.a`) disappears with (D): the tree of `a` is its pointer bytes, which do not change.
- Its second case (the mask-only disjunct) loses its kid part ("the hole's tree gains kids").
  Its byte part stays and does not depend on kids: a write with valid overlapping siblings changes
  their bytes. So `hole_ucond`'s union-step condition is
  `PctxUExcl K ∨ (ob = None ∧ ∀ π, mask r' = mask r)`. C2 should check whether marks also need
  `∀ π, marks' = marks` there, together with the open question about `union_cpins` clause 2.
- Nothing is lost compared with K1. K1 would forbid unfolding a pointer field next to a valid
  overlapping sibling; (D) allows it, as union-places did.
- If the user prefers not to do (D) now, K1 remains the fallback, and §3.4 can be done after the
  merge (W2).

## 6. Public statement changes

None.
- `btree`, `prfn_den_bt`, `prfn_den_b`, `prfn_bexact`, `prfn_bpins_t`, `prfn_bok` and `lstate_t`
  are not manifest items. `design_docs/interface.md` does not mention them, and no rule statement
  in the manifest uses them.
- Only comments in examples mention `prfn_den_bt` (examples/union_box.v:14,
  examples/union_nested.v:13, examples/union_tail.v:16) and need rewording.
- The interface report is unchanged except for line numbers.

## 7. As implemented (C2 sub-stage, decision 28 of `union-counting-handover.md`)

Option (D) as in §3.4, with these differences (all internal):
- `btree` is a `Record` with `bt_bytes` and `bt_rmk`; it is not renamed. `bt_norm t` is
  `bt_leaf (bt_bytes t)` and `bt_slice o n t` is `bt_leaf (list_slice o n (bt_bytes t))` (both
  erase the marks, as before); `bt_ptr` is deleted (`ptr_bcellb` pins `bt_leaf (inr <$> bs)`).
- `uniq_node` (the `Owned` interpretation without a byte state) loses the same two facts as
  `uniq_bnodeb` (`prfn_bdep r' tπ'` and the exactness), so that `uniq_node_bown` still holds.
- `prfn_den_ok r vπ := ∀ π, vπ π = prfn_den r π` loses its bytes argument, `bt_agree` loses its
  refinement argument, and `prfn_place_b` its byte-state argument.
- `union_tpin`'s field clause is `fslice (union_offset j) (𝔅l !!ₗ j) (bt_bytes (tπ π)) =
  bt_bytes (tπs j π)`.
- No `prfn_den` law for `slice_join`/`take`/`drop` was needed: after `cbn [prfn_den]` the
  slice cases are `fmap`/`fmap_app`. The only new law is `prfn_den_arr_split`.
- `pbrel_tstruct_fill_den` is `pbrel_gstruct_fill_sized` at the denotation.
