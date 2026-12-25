# Multi-variant sum places (`SumAnyLty`): joining paths that opened different variants

Design pass (no implementation), on `memory-model` at a73f2b47. Paths are relative to
`src/lambda_verus/typing/` unless stated otherwise. Names in the sketches that do not exist yet
(new helpers): `hmax` (max over an `hlist`), `lty_noopen` (no `OpenedLty`), `it_size`, `hmap_hlookup`
(`hmap f l +!! i = f _ (l +!! i)`), `sumany_wf`, `sum_any_node`/`_bnode`, `view_sum_any`.

## 0. The request

Typing must be able to join control-flow paths that opened *different* variants of an enum. The
user asks for a new sum place type that, instead of one variant index, holds a place type for
*every* variant, each available only if the enum is in that variant. Examples:

1. `match e { Left((x, _)) => …, Right((_, y)) => … }`, then both arms continue at the same
   block. One arm moves `Left.0`, the other `Right.1`. After the join `e` is dropped. Drop
   elaboration drops `Left.1` or `Right.0`, depending on the variant.
2. The same, with `x`, `y` bound by mutable reference (`ref mut`). On each path a payload part is
   `UniqBlocked`. The paths join, the lifetime ends, and the place is unblocked again.

(In Rust an or-pattern must bind the same names. Read the examples as two arms whose MIR blocks
`goto` the same block. Example 2 binds the same name `x: &mut T` in both arms.)

## 1. Current state

### 1.1 `SumLty` and its refinement

- Constructor: `SumLty EL tyl i (lt: lty (𝔄l !!ₗ i)) : lty (enumₛ EL 𝔄l)` (ltype.v:330).
  - Pattern `PatSum (lty_pat lt)` (ltype.v:401; `PatSum` at lstate.v:756, `pat_sum` at :769).
  - Open tokens via `pat_sum` (ltype.v:490).
  - Folded type `enum_ty EL (hlist_set tyl i (lty_fold lt))` (ltype.v:529). Folding needs no
    side condition, and a strong write of the payload may change its type.
  - Refinement shape `RSAny` (ltype.v:553): the refinement is a dummy at another variant.
  - Value facts `lty_vin`: `psum_proj i x = Some y ∧ lty_vin lt y` (ltype.v:817).
- Refinement: `prfn_struct (enumₛ _ 𝔅l) = psum (λ 𝔅, place_rfn 𝔅 + prfn_struct 𝔅) 𝔅l`
  (lstate.v:187). The refinement already carries the variant. `prfn_sum i r = inr (pinj i r)`
  (lstate.v:602). `lty_rfn (SumLty _ _ i lt) x ζm q` is `prfn_sum i (lty_rfn lt y ζm (false :: q))`
  if `psum_proj i x = Some y`, and `prfn_dummy x` otherwise (lpath.v:153, lemma :245). The payload
  is always at the path `false :: q`, whatever the variant.
- Interpretations. All of them are `False` unless `psum_proj i s = Some r'`:
  - owned: `sum_node` = `enum_rest EL 𝔅l i l ∗ child r' … (l +ₗ enum_offset EL 𝔅l i)` (ltype.v:1662;
    `enum_rest` :1367, with `enum_rest_ok` from bytes_layout.v:278);
  - byte trees: `sum_bnode`, tree `bt_mid (inr <$> b1) tπ' (inr <$> b2)` (ltype.v:1903). This is
    the exact-bytes pin of the node. The masks `prfn_bmask` of an `enumₛ` refinement are computed
    from the refinement with `psum_at_offset` (lstate.v:338), so they follow the live variant;
  - views: `view_sum` with `enum_rest_grd` (ltype.v:2255), used by `lty_view` (:2316);
  - `ltype_own_ogcp`: in `Owned m` mode a `sum_node`; in `Uniq κ ξi` mode `cpd_own κ ξi (enum_ty …)
    p (λ p', sum_bnode …) ∗ utok …` (ltype.v:2633-2640). `ltype_obown` is at :2778.
- Reachability and well-formedness: `lty_uok`/`lty_bok` use `uk_in` (ltype.v:4846, :4870),
  `lty_wfg` at `wpos_child s (uk_in _)` (lty_wf.v:283), `lty_shrinb` (lty_wf.v:167),
  `lty_rok` (bown_obs.v:196).
- Receipts: `lty_nrc (SumLty _ _ _ lt) = lty_nrc lt` (lpath.v:533). This is a static count of
  the cumulative time receipts that the place element holds (`⧗`) for its blocked leaves.
- Context step: `PSum EL tyl i w K` plugs to `SumLty EL tyl i (pctx_plug K lt)` (lpath.v:670). `w`
  is the default payload value for `pctx_get` at other variants, guarded by `pctx_in`.

### 1.2 Unfolding, folding, case

- `type_case_oplace` (place_sum.v:131) reads the discriminant of an owned *leaf*
  `OfTy (enum_ty EL tyl)` (`wp_get_discr_frz`, place_sum.v:84, from the leaf's frozen bytes).
  Branch `i` gets `SumLty EL tyl i (OfTy (tyl +!! i))`. Variants: `type_case_vplace_deep`
  (place_deep.v:167, below `&uniq`), `type_case_oplace_res` (place_res.v:290), and the view
  rules `type_case_vplace_pshr_root`/`_pshr`/`type_case_oplace_pshr` (place_pshr.v:1409, :1524,
  :1594).
- Folding: `tctx_fold_oplace_sum` (place_sum.v:114) needs payload `OfTy (tyl +!! i)`.
  `vplace_conv_sum_fold` / `type_fold_vplace_sum_deep_instr` (place_deep.v:315, :352) do the
  same below `&uniq`. Both are instances of the hole-change lemma `tctx_oplace_change_bhole(_rel)`
  (place_own.v:250, :293). That lemma needs a byte-tree conversion `hole_bconv`
  (place_own.v:205) and equal `lty_fold`, `lty_size` and `lty_nrc`.
- There is no case rule on a `SumLty` (the variant is known statically) or on any compound enum
  place.

### 1.3 Joining paths

A continuation `k ◁cont{L', I', T'} trk` has one fixed context `T' vl`. `type_jump` (cont.v:21)
gets it from the jumping context by `tctx_extract_ctx E L (T' vl) T Tx trx` and resolves the
rest (`resolve_tctx`). `type_jump_ctx` (cont.v:53) needs the context exactly.
`typed_body_cctx_mono` (programs.v:62) only weakens the continuation set. So a join means that
every jumping path converts its context into the *same* `T'` through `tctx_incl` (type_context.v:162).

### 1.4 Where the examples fail today

Example 1, after the arms:
- path 0: `e ◁ₗown{n} SumLty EL tyl 0 (StructLty L0 +[Moved A; OfTy B])`;
- path 1: `e ◁ₗown{n} SumLty EL tyl 1 (StructLty L1 +[OfTy C; Moved D])`.

Example 2: `… 0 (StructLty L0 +[UniqBlocked T κ; OfTy U])` against
`… 1 (StructLty L1 +[OfTy V; UniqBlocked T κ])`.

The jump of one of the two paths fails in `tctx_extract_ctx`:
- No `tctx_incl` relates `SumLty … 1 _` to `SumLty … 0 _`. The interpretation of `SumLty … 0` at a
  value of variant 1 is `False` (`sum_node`, `psum_proj 0 s = None`).
- Neither path can fold back to `OfTy (enum_ty EL tyl)`. `tctx_fold_oplace_sum` needs an `OfTy`
  payload. `Moved` is never folded (`lty_uok`). `UniqBlocked` folds only after its lifetime ends,
  and κ must stay alive across the join in example 2.

Today the only workaround is to finish the work in each arm before the join: drop the rest of the
payload in example 1, end κ in example 2.

## 2. Proposed constructor

```coq
| SumAnyLty {𝔄l} (EL: enum_layout) (lts: hlist lty 𝔄l) : lty (enumₛ EL 𝔄l)
```

An enum of layout `EL` at *some* variant `j` (the variant of its value). Its payload has the
place type `lts +!! j`. The place types of the other variants are not owned. Interpretation:
"the node of variant `j` of the refinement".

### 2.1 Fixpoints (the static data)

| fixpoint | `SumAnyLty EL lts` | remark |
|---|---|---|
| `lty_fold` | `enum_ty EL (hmap (λ _ lt, lty_fold lt) lts)` | no `tyl`: every variant has a place type (D1) |
| `lty_core` | `SumAnyLty EL (hmap (λ _ lt, lty_core lt) lts)` | |
| `lty_pat` | `PatSum (PatStruct (hcmap (λ _ lt, lty_pat lt) lts))` | pattern of variant `j` = `pat_nth (pat_sum p) j`, no new `lpat` constructor (D2). `pat_blk_lfts`/`pat_okeys` concatenate over all variants (conservative) |
| `lty_otoks` | `[]` | well-formedness forbids `OpenedLty` in the components (D6) |
| `lty_rshape` | `RSStruct` | the refinement is always `inr (pinj j _)` |
| `lty_size`, `lty_align` | those of `enumₛ EL 𝔄l` | |
| `lty_nrc e mm` | `hmax (λ _ lt, lty_nrc lt e mm) lts` | max over variants (D4) |
| `lty_vin` | `λ x, let 'xinj j y := to_xsum x in lty_vin (lts +!! j) y` | the variant is not constrained |
| `lty_uok k` / `lty_bok k` | `HForall (lty_uok (uk_in k)) lts` (same for `bok`) | |
| `lty_wfg s` | `HForall (λ _ lt, lty_wfg (wpos_child s (uk_in (wp_uk s))) lt ∧ lty_sized lt ∧ lty_noopen lt) lts` | plus `False` below `Uniq`/views until stage S4 (D5) |
| `lty_forget` | `HForall (λ _ lt, lty_sized lt ∧ lty_forget lt) lts` | |
| `lty_shrinb`, `lty_sok`, `lty_cfacts` | `False` / `True` / `True` at first | a share of a whole partially moved or blocked enum is not Rust, see §3.9 |
| `lty_scnt` | `S (hmax lty_scnt lts)` | only once share is supported |
| `lty_mfreeb` | `false` at first | `drop_boxes` is a static program, see §3.8 (D11) |
| `lty_rok p` | on `inr s`: `let 'xinj j r' := to_xsum s in lty_rok (lts +!! j) (pat_nth (pat_sum p) j) r'` | |

### 2.2 Refinement

There is no change in lstate.v: the refinement is the existing `psum` of `prfn_struct (enumₛ …)`.

```coq
| SumAnyLty _ lts => λ x ζm q,
    let 'xinj j y := to_xsum x in prfn_sum j (lty_rfn (lts +!! j) y ζm (false :: q))
```

Key equation, used by every conversion:
`lty_rfn (SumAnyLty EL lts) (pinj j y) ζm q = lty_rfn (SumLty EL tyl j (lts +!! j)) (pinj j y) ζm q`
for any `tyl`. This holds because both put the payload at `false :: q`. Different variants share
paths in the blocking map `ζm`, but only the live variant's leaves are ever blocked on a given
execution, so lookups do not collide. The prophecy of a `&mut` whose referent contains a
`SumAnyLty` is unchanged: `prfn_den (prfn_sum j r') = pinj j (prfn_den r')` (`prfn_den_sum`,
lstate.v:607).

### 2.3 Interpretations

One generic node, the n-ary form of `sum_node` (ltype.v:1662):

```coq
Definition sum_any_node (EL: enum_layout) {𝔅l}
    (cs: hlist (λ 𝔅, prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
    (r: prfn (enumₛ EL 𝔅l)) d g tid l : iProp Σ :=
  match r with
  | inl _ => False
  | inr s => let 'xinj j r' := to_xsum s in
      enum_rest EL 𝔅l j l ∗ (cs +!! j) r' d g tid (l +ₗ enum_offset EL 𝔅l j)
  end.
```

with `sum_any_bnode` (byte trees, as `sum_bnode` at the live `j`: tree
`bt_mid (inr <$> b1) tπ' (inr <$> b2)`) and `view_sum_any` (as `view_sum`). The cases:

- `ltype_own_ogcp`, `Owned m`:
  `sum_any_node EL (hcmap (λ j lt, ltype_own_ogcp o c false lt (Owned m) (pat_nth (pat_sum p) j)) lts)`.
- `Uniq κ ξi` (stage S4):
  `cpd_own κ ξi (enum_ty EL (hmap lty_fold lts)) p (λ p', sum_any_bnode EL (… ltype_obown true false false lt 0 (pat_nth (pat_sum p') j) …)) ∗ utok o (SumAnyLty EL lts) p`.
  Until S4 this is `False`, and `lty_wfg` excludes the constructor below `UniqLty` and in views.
- `ltype_obown`: `sum_any_bnode` over the `ltype_obown` of the components.
- `lty_view` (S4): `view_sum_any κ EL (hcmap (λ j lt, lty_view lt κ m (pat_nth (pat_sum p) j)) lts)`.

**Core lemma (M1)**, in every mode and flag:

```coq
Lemma sumany_sum_own o c v m {EL 𝔄l} (lts: hlist lty 𝔄l) j r' p tπ d g tid l :
  ltype_obown o c v (SumAnyLty EL lts) m p (prfn_sum j r') tπ d g tid l ⊣⊢
  ltype_obown o c v (SumLty EL (hmap (λ _ lt, lty_fold lt) lts) j (lts +!! j)) m
    (PatSum (pat_nth (pat_sum p) j)) (prfn_sum j r') tπ d g tid l.
```

In `Owned` mode and at byte trees both sides unfold to the same `enum_rest` and component (by
`to_xsum_pinj`/`psum_proj_pinj`), on the same tree. In `Uniq` mode the bodies of `cpd_own` differ,
so the conversion is a body switch (stage S4, as `vplace_conv_sum_fold`). Every rule of §3 is
M1 plus an existing `SumLty` rule.

## 3. Rules

**Clarifications (user, approved with D1–D12).**
1. *Reading the discriminant while components are `Moved` or blocked.* The discriminant of a
   `SumAnyLty` can be read exactly when `sumany_discr` holds: at every variant, either no read of
   the discriminator overlaps the payload (`discr_rest`; tagged layouts always,
   `discr_rest_tagged`), or the payload is an intact `OfTy` leaf (whose frozen bytes are valid for
   the niche reads). The model forgets the bytes of `Moved` leaves and does not own those of
   blocked leaves, hence the condition. A possible future alternative: let `Moved` keep its
   frozen bytes (as rustc, whose moves do not change memory); then niche layouts could be read
   after partial moves too.
2. *Resolution* gives the conditional criterion `λ x π, let 'xinj j y := to_xsum x in Φs j y π`:
   "if the enum is at variant `j`, the criterion of component `j`" (`lty_resolve_sumany`).
3. *No context step into a component.* There is no `PSumAny`: reading, writing, borrowing or
   moving a component needs a case first (`type_case_oplace_sumany`, which gives
   `SumLty EL (F lts) i (lts +!! i)` in branch `i`) or the ghost case
   (`tctx_oplace_sumany_sum`). Only whole-node operations exist on a `SumAnyLty`: the join,
   the case, the elimination meta-rule and its corollaries, resolution, forgetting (and so a
   whole overwrite), the unblock meta-rule, and the elaborated drop.

`F lts := hmap (λ _ lt, lty_fold lt) lts`. `sumany_wf lts` is the component well-formedness of
§2.1. All rules are new; no existing statement changes (§6).

### 3.1 Introduction (the join rule)

```coq
Lemma tctx_oplace_sum_sumany {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
    (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) :
  F lts = hlist_set tyl i (lty_fold (lts +!! i)) →
  lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  (∀ j e mm, lty_nrc (lts +!! j) e mm ≤ lty_nrc (lts +!! i) e mm) →
  tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))]
                +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)] (λ post '-[x], post -[x]).
```

Proof: `tctx_oplace_change_bhole` with M1 (same tree, same refinement, so
`hole_cond_same_bytes`). It needs a variant of that lemma with `lty_nrc lt' ≤ lty_nrc lt`
(`cumulative_time_receipt_mono`, with a monotone `lty_nrc_plug_le`). The fold premise is closed
by `reflexivity` in examples: `F lts` computes to a concrete `hlist`.

The join of paths `SumLty EL tyl i lt_i` and `SumLty EL tyl j lt_j` is this rule on each path,
with the same `lts := (lt_i at i, lt_j at j, OfTy (tyl +!! k) elsewhere)`. Joining more than two
paths works the same way. (The components of non-reached variants are plain `OfTy`; no
"unreachable" place type is needed, D10.)

Receipt variant (D4, optional): `type_sum_sumany_instr`, the same conversion as a `typed_instr`
with program `Skip`. The step pays the missing receipts, so the nrc premise is dropped.

Also `tctx_oplace_ofty_sumany`: `OfTy (enum_ty EL tyl)` ⇒ `SumAnyLty EL (hmap OfTy tyl)` (from
`sum_ofty_bown_rfn`/`ofty_sum_bown`, place_sum.v:34/:57). Its converse is §3.3.

### 3.2 Elimination by case on the discriminant

```coq
Lemma type_case_oplace_sumany {EL 𝔄l 𝔄 𝔅l 𝔇} `{!Sized 𝔄} E L I (C: cctx 𝔇) p n
    (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K} (lts: hlist lty 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' → sumany_discr EL lts →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
     (p ◁ₗown{n} pctx_plug K (SumLty EL (F lts) i (lts +!! i)) +:: T) (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_expr K p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1.2) in (trl -!! i) post (x -:: cl)).
```

**Discriminant side condition (soundness flag F1).** `type_case_oplace` reads the discriminant
from the leaf's frozen bytes. A `SumAnyLty` node owns only `enum_rest` of the live variant plus
its payload place. If a reader of the discriminator (`discr_reads (enum_discr EL 𝔄l)`) lands in
the payload, as niches do, the payload bytes must be valid there (`enum_reads_def`,
bytes_layout.v:269). A `Moved` leaf owns arbitrary bytes (`moved_leaf`, ltype.v:2415). A
`DropBlocked`/`UniqBlocked` leaf does not own its bytes at all. Proposed condition (D3):

```coq
Definition discr_rest EL 𝔄l (j: fin (length 𝔄l)) : Prop :=   (* no reader overlaps payload j *)
  ∀ offset it, (offset, it) ∈ discr_reads (enum_discr EL 𝔄l) →
    offset + it_size it ≤ enum_offset EL 𝔄l j ∨ enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ offset.
Definition sumany_discr EL {𝔄l} (lts: hlist lty 𝔄l) : Prop :=
  ∀ j, discr_rest EL 𝔄l j ∨ lty_ofty (lts +!! j) = true.
```

Under `discr_rest`, `enum_rest_discr` (bytes_layout.v:284) gives the discriminant from `b1`/`b2`
alone, for any payload bytes. The new `wp_get_discr_rest` loads only from `enum_rest_at`. Tagged
layouts satisfy `discr_rest` for every variant, as does the layout of example 1. Niche layouts need
an intact payload (the `OfTy` disjunct, from its frozen bytes).

Rust matches what this design allows. After a partial move or while borrowed, an enum cannot be
re-matched in Rust, but drop elaboration does switch on it. rustc reads the tag after a move
because moves do not change memory. The model forgets the bytes of moved-out leaves, hence the
condition.

### 3.3 Folding back and other eliminations

- **Elimination meta-rule (M-incl).** A conversion from every variant to the same target lifts:
  ```coq
  Lemma tctx_incl_oplace_sumany_elim … (lts: hlist lty 𝔄l) (T: tctx 𝔅l) (T': tctx ℭl) trs :
    (∀ j, tctx_incl E L (p ◁ₗown{n} pctx_plug K (SumLty EL (F lts) j (lts +!! j)) +:: T) T' (trs j)) →
    tctx_incl E L (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts) +:: T) T'
      (λ post '(x -:: xl), let 'xinj j _ := to_xsum (pctx_get K x.1.2) in trs j post (x -:: xl)).
  ```
  Proof: open the element and take the variant `j` of the refinement. Rebuild the element at
  `SumLty … j` by M1 (receipts: `max ≥ nrc_j`) and apply hypothesis `j`. The *target* does not
  depend on `j`. This is not a single `tctx_incl` to a `SumLty`, whose index would depend on the
  value.
- **Fold** (derived): `tctx_fold_oplace_sumany`: `SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)` ⇒
  `OfTy (enum_ty EL tyl)`. It is M-incl with `tctx_fold_oplace_sum` in every variant. Folding
  compound components (structs inside variants) is M-incl with that fold composed after the
  struct fold.
- **Pointwise map (M-map).** For components that each convert in place:
  `(∀ j, tctx_incl +[… SumLty EL (F lts) j (lts +!! j)] +[… SumLty EL (F lts) j (lts' +!! j)] (trs j)) → F lts' = F lts → nrc premise → tctx_incl +[… SumAnyLty EL lts] +[… SumAnyLty EL lts'] (case on j)`.
  Proof: M-incl, then M1 back and §3.1 at `j`.
- **Ghost case from the specification** (D8): `tctx_oplace_sumany_sum`: `SumAnyLty EL lts` ⇒
  `SumLty EL (F lts) i (lts +!! i)` with transformer
  `λ post '-[x], λ mask π, (∃ y, pctx_get K x.1.2 = pinj i y) ∧ post -[x] mask π`. The pure fact
  comes from the observation by `proph_obs_sat`, as in gsp_typing.v:265. This gives back the
  statically known variant without a runtime read and without `sumany_discr`.

### 3.4 Unblocking (`unblock_tctx`)

A `UniqBlocked`/`ShrBlocked`/`DropBlocked` leaf inside a variant may be in a variant that is not
live. The unblock rules are per leaf at a context `K` (place_own.v:491, place_puniq.v:1313,
:2103, place_own.v:606), and there is no context step into a `SumAnyLty` (D: no `PSumAny`;
§7). So the rule is a meta-rule:

```coq
Lemma unblock_tctx_oplace_sumany {EL 𝔄l 𝔄 𝔄l1 𝔄l1'} p n α (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxOwnedPath K} (lts lts': hlist lty 𝔄l) (T: tctx 𝔄l1) (T': tctx 𝔄l1') E L f fs :
  F lts' = F lts →
  (∀ j e mm, lty_nrc (SumAnyLty EL lts') e mm + lty_nrc (lts +!! j) e mm ≤
             lty_nrc (SumAnyLty EL lts) e mm + lty_nrc (lts' +!! j) e mm) →
  (∀ j, unblock_tctx E L α +[p ◁ₗown{n} pctx_plug K (SumLty EL (F lts) j (lts +!! j))]
                           +[p ◁ₗown{n} pctx_plug K (SumLty EL (F lts) j (lts' +!! j))] (fs j)) →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts) +:: T)
                     (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts') +:: T')
    (λ π '(x -:: xl) '(x' -:: xl'),
       (let 'xinj j _ := to_xsum (pctx_get K x.1.2) in fs j π -[x] -[x']) ∧ f π xl xl').
```

The per-variant hypotheses are the existing leaf rules at `pctx_app K (PSum EL (F lts) j w K_j)`,
chained with `unblock_tctx_cons_just`/`unblock_tctx_nil`. A variant with nothing to unblock uses
`unblock_tctx_just`. The receipt premise holds by computation when the same lifetimes are blocked
in the same number of leaves in every variant, which is the case at a join. The unblocked value
depends on the variant through `fs j`, so the post-endlft specification is a case on the
variant. That is the expected verification condition.

### 3.5 Resolve, forget, write, move

- **Resolve** (`lty_resolve`, place_resolve.v:634, semantic):
  `(∀ j, lty_resolve E L (lts +!! j) (Φs j)) → lty_resolve E L (SumAnyLty EL lts) (λ x π, let 'xinj j y := to_xsum x in Φs j y π)`.
  `lty_omem_gen` (place_resolve.v:367) is static in `lt`. For `SumAnyLty` it is
  `∃ j, enum_rest EL 𝔄l j l ∗ (if lty_sized (lts +!! j) then lty_omem_gen M m (lts +!! j) PMThin (l +ₗ enum_offset EL 𝔄l j) else True)`.
  The `mem_cell` of the whole enum follows as for `SumLty`.
- **Forget** (`lty_forget`, lty_forget.v:39; `type_forget_place_instr`, place_forget.v:69):
  `SumAnyLty` is forgettable if every component is sized and forgettable. It becomes
  `Moved (enum_ty EL (F lts))`. The proof cases on the live variant, then follows the `SumLty`
  case (lty_forget.v:192, :313; place_forget_gen.v:89).
- **Write** (`pctx_wty`, which uses `lty_forget`): a whole overwrite of a `SumAnyLty` goes
  through forget, so `lty_forget` is the only change. That is Rust's `e = new` after a partial
  move, once the drop elaboration of the remaining parts has run. There is no write *into* a
  variant without a case (no context step).
- **Move**: `Moved` components arise only before the join, at `SumLty` paths with the existing
  `type_move_place_instr` (place_own.v:736) at `PSum`. Moving the whole `SumAnyLty` is not Rust
  (partially moved) and is not supported. Moving a component after a join needs a case (§3.2) or
  the ghost case (§3.3). `Moved` is owned-only (`ltype_own_ogcp`, ltype.v:2668), and so is the
  example-1 use of `SumAnyLty`.

### 3.6 Drop elaboration (`elaborated_drop.v`)

`EOpenEnum ts` already switches on the runtime discriminant (`edrop`, elaborated_drop.v:145). It
can take the new node directly. Add a constructor to `edt_ok` (elaborated_drop.v:428):

```coq
| edt_ok_enum_any {EL 𝔄l} (ts: hlist edt 𝔄l) (lts: hlist lty 𝔄l) :
    sumany_discr EL lts → (∀ i, edt_ok E L (ts +!! i) (lts +!! i)) →
    edt_ok E L (EOpenEnum (EL:=EL) ts) (SumAnyLty EL lts)
```

and `edrop_enum_any_stmt`. It is `edrop_enum_stmt` (elaborated_drop.v:716) with
`type_case_oplace_sumany` in place of `type_case_oplace`. Branch `i` is `edrop_variant_stmt`
(:657) at `SumLty EL (F lts) i (lts +!! i)`. It ends in
`Moved (enum_ty EL (hlist_set (F lts) i (lty_fold (lts +!! i))))`, which is
`Moved (lty_fold (SumAnyLty EL lts))` by `hlist_set_hlookup` (lstate.v:84) after
`hmap_hlookup`. `type_elaborated_drop` (elaborated_drop.v:973) is unchanged and covers the new
case. `edt_ok_enum` stays (D7). It needs no `sumany_discr`, because it reads from the leaf.

### 3.7 `DropBlocked`, `ShrBlocked`, `RsvBlocked` inside variants

These are allowed by `sumany_wf`. They are unblocked by §3.4 with the existing leaf rules.
`DropBlocked` appears inside a `SumLty` during the drop ladder, after the case of §3.6, never
inside a `SumAnyLty` unless a user program joins mid-drop. `ShrBlocked` in components comes from
`ref` bindings on the arms. Their shared references live in the joined context like `x` in
example 2. A `ShrBlocked` around a whole `SumAnyLty` (a share of the whole enum) is excluded at
first (`lty_shrinb = False`).

### 3.8 Boxes in components

`drop_boxes` (place_resolve.v:774) is a static program over `lt`. For `SumAnyLty` it would need
a runtime switch on the discriminant, which needs `sumany_discr`. First version (D11):
`lty_mfreeb (SumAnyLty _ _) = false`. Freeing the memory of a place with boxes inside a
`SumAnyLty` goes through the elaborated drop, which switches, or through the ghost case.

### 3.9 Share and views (deferred)

- Rust rejects `&e` on a partially moved or mutably borrowed `e`. Once unblocked, the place folds
  (§3.3) and the existing share rules apply. So `lty_shrinb`/`share_view_stmt`
  (place_res_view.v:1475) get no `SumAnyLty` case at first.
- Shared views (`ShrLty`) do not need `SumAnyLty` for joins: a view `SumLty i (OfTy _)` folds
  back on every path.
- A `SumAnyLty` inside a resolved `&uniq` referent (`ResUniqLty`) needs `lty_view` (S4).

## 4. Examples

`tyl := +[tup0; tup1]`, `tup0 := struct_ty L0 +[A; B]`, `tup1 := struct_ty L1 +[C; D]` (example
2: `+[T; U]` and `+[V; T]`), tagged layout `EL` (`discr_rest` holds for both variants). `K0 :=
PSum EL tyl 0 w0 (PField L0 +[] PHole +[OfTy B])`, `K1 := PSum EL tyl 1 w1 (PField L1 +[OfTy C] PHole +[])`.

### 4.1 Example 1: moves on the arms, drop after the join

```
letcont k [] := elaborated_drop t e kn ku in
case: GetDiscr e of
  [ x <- move e.Left.0;  …x…; jump k []
  | y <- move e.Right.1; …y…; jump k [] ]
```

| point | place type of `e` (`e ◁ₗown{n} _`) | rule |
|---|---|---|
| entry | `OfTy (enum_ty EL tyl)` | |
| arm 0 | `SumLty EL tyl 0 (OfTy tup0)` | `type_case_oplace` |
| | `SumLty EL tyl 0 (StructLty L0 +[OfTy A; OfTy B])` | `tctx_unfold_oplace_struct` at `PSum EL tyl 0 w0 PHole` |
| | `SumLty EL tyl 0 (StructLty L0 +[Moved A; OfTy B])`, `x ◁ᵥ A` | `type_move_place_instr` at `POwn n K0` |
| jump | `SumAnyLty EL lts` with `lts := +[StructLty L0 +[Moved A; OfTy B]; StructLty L1 +[OfTy C; Moved D]]` | **§3.1** at `i = 0`: `F lts = tyl` by `reflexivity`; nrc 0 everywhere |
| arm 1 | symmetric, `Moved D` at `Right.1` | §3.1 at `i = 1` |
| `k` | `SumAnyLty EL lts` | |

Drop tree `t := EOpenEnum +[EOpenStruct +[EDead; EStatic false dB]; EOpenStruct +[EStatic false dC; EDead]]`.
`edt_ok_enum_any` holds: variant 0 by `edt_ok_struct` with `edt_ok_dead` (`lty_forget (Moved A)`)
and `edt_ok_static_live` (`OfTy B`); variant 1 symmetric. The elaborated drop then runs:

1. `case: GetDiscr`: `type_case_oplace_sumany` reads the tag from `enum_rest` (`discr_rest`),
   since `Left.0` has no valid bytes.
2. Branch 0 is `SumLty EL tyl 0 (StructLty L0 +[Moved A; OfTy B])`:
   - `edrop_variant_stmt`, then the fields: `Left.0` is `EDead` and stays `Moved A`;
   - `Left.1` is lent to `dB` (`DropBlocked B α`), the call runs, `α` ends (`unblock_tctx_oplace_drop`),
     and `Left.1` becomes `Moved B`;
   - the struct node is forgotten, giving `SumLty … 0 (Moved tup0)`, then the sum node, giving
     `Moved (enum_ty EL tyl)`.
3. Branch 1 drops `Right.0` by `dC` the same way.

Both branches jump to `kn` with `e ◁ₗown{n} Moved (enum_ty EL tyl)`. That is
`Moved (lty_fold (SumAnyLty EL lts))`, as `type_elaborated_drop` states. The unwind paths use
`ku` as today.

### 4.2 Example 2: mutable borrows on the arms, unblock after the join

```
newlft κ;
letcont k [x] := ( *x := v; endlft κ; …e… ) in
case: GetDiscr e of
  [ x <- &uniq{κ} e.Left.0;  jump k [x]
  | x <- &uniq{κ} e.Right.1; jump k [x] ]
```

| point | context | rule |
|---|---|---|
| arm 0 | `e: SumLty EL tyl 0 (StructLty L0 +[OfTy T; OfTy U])` | case and struct unfold, as 4.1 |
| | `e: SumLty EL tyl 0 (StructLty L0 +[UniqBlocked T κ; OfTy U])`, `x ◁ᵥ &uniq{κ} T`; `ζm := (pctx_vpath (POwn n K0), ξ_x) :: ζm` | `type_borrow_place_instr` at `POwn n K0` |
| jump | `e ◁ₗown{n} SumAnyLty EL lts +:: x ◁ᵥ &uniq{κ} T +:: T0` with `lts := +[StructLty L0 +[UniqBlocked T κ; OfTy U]; StructLty L1 +[OfTy V; UniqBlocked T κ]]`, κ alive in `L'` | §3.1 at `i = 0`: nrc `S e` in both variants |
| arm 1 | symmetric (`Right.1`, path entry `(pctx_vpath (POwn n K1), ξ_x)`) | §3.1 at `i = 1` |
| `*x := v` | unchanged (`x` is a value element) | value write rules |
| `endlft κ` | resolve `x`: its final value is its current value | `type_endlft` (programs.v:296), `resolve_unblock_tctx` |
| | `e: SumAnyLty EL lts'` with `lts' := +[StructLty L0 +[OfTy T; OfTy U]; StructLty L1 +[OfTy V; OfTy T]]` | **§3.4**: variant 0 by `unblock_tctx_oplace` at `pctx_app K (PSum EL (F lts) 0 w0 (PField …))`, variant 1 likewise; receipt premise `0 + (S e) ≤ (S e) + 0` |
| | `e: OfTy (enum_ty EL tyl)` | **§3.3** M-incl: in each variant, `tctx_fold_oplace_struct` then `tctx_fold_oplace_sum` |

The unblock relation of §3.4 says: in variant 0, the value at `Left.0` is `oplace_blk_fin` of the
leaf, the final value of the prophecy at `blk_lookup ζm path0`; in variant 1, the same at
`Right.1`. The arms' borrow rule gives `blk_lookup ζm path_j = uniq_bor_ξi x` on path `j`, so the
continuation's specification states it per variant
(`∀ j, variant e = j → blk_lookup ζm path_j = ξ x`). Each jump discharges it, and after `endlft`
it gives `e = Left((v, u))` or `e = Right((v', v))`. The place type does not record the link
between the lender and `x`, as today; it is in the values and the specification.

Below a `&mut` (`match &mut *r { … }`, place `r ◁ₗ UniqLty (SumLty …) κr`) the same derivation needs
the `Uniq`-mode interpretation (S4).

## 5. Staged plan

| stage | content | files | estimate |
|---|---|---|---|
| S1 | constructor; every fixpoint and induction (≈40 fixpoints, ≈70 `lty_ind'` cases; `hlist` components follow `GStructLty`, case on the live variant follows `SumLty`); `sum_any_node`/`_bnode`; M1; `Uniq` and view interpretations `False` with the `lty_wfg` exclusion | ltype.v, lpath.v, lty_wf.v, bown_obs.v, lty_forget.v, place_forget_gen.v, place_resolve.v, place_share.v, place_res_view.v, place_res_ops.v, pctx_tree.v, place_fat.v, place_proj_rules.v | +1,400-2,200 lines, 5-7 days. Main risk: lemmas proved by induction that move a place from `Owned` to `Uniq` (whole reborrow); `lty_uok`/`lty_wfg` must make them vacuous |
| S2 | intro §3.1 (with the `≤`-receipt hole-change variant), `tctx_oplace_ofty_sumany`, M-incl, M-map, fold, ghost case; `discr_rest`, `wp_get_discr_rest`, `type_case_oplace_sumany`; unblock meta-rule §3.4; resolve and forget cases | place_own.v, place_sum.v (or new place_sum_any.v), bytes_layout.v, place_resolve.v, lty_forget.v | +900-1,300 lines, 3-4 days |
| S3 | `edt_ok_enum_any`, `edrop_enum_any_stmt`; examples 4.1 and 4.2 (new examples/sum_any.v); manifest entries and `!assumptions` lines, `make interface` and `make interface-axioms` | elaborated_drop.v, examples/, tools/interface/manifest.txt | +500-800 lines, 2-3 days |
| S4 (optional) | `Uniq`-mode node (`cpd_own` body switch, as `vplace_conv_sum_fold`), deep variants of §3.1-3.4 (`p ◁ₗ …` with `PUniq`), `lty_view`; then share of a whole `SumAnyLty` if wanted | ltype.v, place_deep.v, place_puniq.v, place_res_view.v | +1,200-2,000 lines, 4-6 days |

Total for S1-S3: about +2,800-4,300 lines, 10-14 days; S4 adds 4-6 days. One branch, one merge
into `memory-model` after the last approved stage.

## 6. Public statements

- No existing typing rule changes shape. All rules of §3 are new.
- The inductive `lty` gets a constructor. The definitions printed in the report that match on
  `lty` get a case: `lty_fold`, `lty_pat`, `lty_nrc`, `lty_rfn`, `lty_forget`, and the sigs line
  of the manifest. `edt_ok` gets a constructor.
- `lty_ind'` gets a hypothesis. It is internal and not in the manifest.
- New interface entries: §3.1, `tctx_oplace_ofty_sumany`, §3.2, the §3.3 eliminations and fold,
  §3.4, `edt_ok_enum_any` (through `print edt_ok`), and the examples. Fold and unfold go in the
  places section (§12).

## 7. Open decisions

- **D1 Constructor.**
  - (a) `SumAnyLty EL lts`, folded type computed from `lts`. **Recommended**: no redundancy,
    and strong writes inside variants are handled as in `SumLty`.
  - (b) `SumAnyLty EL tyl lts` with folded type `enum_ty EL tyl` and the well-formedness
    `∀ j, lty_fold lts_j = tyl_j`.
  - (c) Replace `SumLty` by one constructor with an optional known variant. This changes every
    `SumLty` statement and is excluded without approval.
- **D2 Pattern.** (a) Encode it as `PatSum (PatStruct ps)`: no `lpat` change, and
  `pat_blk_lfts`, `pat_okeys` and `lpat_ind'` are reused. **Recommended.** (b) A new `PatSumAny ps`.
- **D3 Discriminant for the case.**
  - (a) `sumany_discr`: per variant, no reader overlaps the payload, or the payload is an `OfTy`
    leaf. **Recommended.**
  - (b) Tagged layouts only (a global condition).
  - (c) Precise: the readers inside the payload land on leaves that keep valid frozen bytes
    (`OfTy`/`OfRes`/`ShrBlocked (OfTy _)`). Later, if niche enums with partial moves are needed.
- **D4 Receipts.** (a) `lty_nrc` = max over variants, a `≤` premise on §3.1 and §3.4, plus
  the `Skip` instruction variant of §3.1 for unequal counts. **Recommended.** (b) Sum over
  variants: then the intro needs zero receipts in non-live variants, which is worse.
- **D5 Modes.** (a) Owned places first (S1-S3). The `Uniq`/view interpretations are `False`,
  excluded by `lty_wfg`, until S4. **Recommended.** (b) All modes at once (+4-6 days in S1/S2,
  more risk).
- **D6 Opened nodes in components.** Forbid them (`lty_otoks = []`). **Recommended.** Joins
  inside opened subplaces are not a use case.
- **D7 Elaborated drop.** (a) A new `edt_ok_enum_any`, keeping `edt_ok_enum`. **Recommended.**
  (b) Rephrase `edt_ok_enum` through `tctx_oplace_ofty_sumany`. Its premise gains
  `sumany_discr`, which is trivial for `OfTy`. The statement changes, so it needs approval; no
  gain.
- **D8 Ghost case from the specification** (§3.3, `proph_obs_sat`). Include it. **Recommended**:
  cheap, and it gives back the variant known to the specification without a runtime read.
- **D9 Name.** `SumAnyLty` (the user's suggestion). Alternatives: `SumVarsLty`, `EnumLty`.
- **D10 Components of non-reached variants.** `OfTy (tyl +!! j)`, with no new "unreachable" place
  type. **Recommended.**
- **D11 Boxes inside components at resolve.** (a) `lty_mfreeb = false`, so the memory is freed
  after a case or a drop. **Recommended first.** (b) `drop_boxes` with a runtime switch (needs
  `sumany_discr`).
- **D12 Joins of the same variant in different states** (`Left.0` moved on one path only). These
  need rustc's drop flags, which a place type cannot express. Out of scope here; solved by
  maybe-moved places and drop flags ([design_docs/maybe-moved.md], example `match_drop_type`).

## 8. Soundness and provability flags

- **F1 Discriminant reads.** A case or an elaborated drop on a `SumAnyLty` whose live payload is
  moved out or blocked is unsound for niche layouts without D3. The memory model forgets the bytes
  of `Moved` leaves (`pad_cell`), and drop glue may overwrite the bytes of `DropBlocked` ones.
- **F2 Receipts are static.** The place element holds `⧗ (lty_nrc lt 0 0)` for a type that does
  not know the variant. Hence the max and the premises (D4). The premises are decidable and close
  by `lia`/`done`.
- **F3 Dependent matches.** Every new case matches `to_xsum` on a `psum` of refinements. This is
  already done for values (`enum_ty`, sum.v:27). It needs `to_xsum_pinj`-style rewriting lemmas
  for `prfn` (`psum` over `λ 𝔅, prfn 𝔅`); `to_xsum` is generic in `F` (util/fancy_lists.v:500).
- **F4 Patterns are conservative.** `pat_blk_lfts` counts the blocked lifetimes of all variants.
  Unblocking or folding a borrow whose body contains a `SumAnyLty` therefore waits for all of
  them. At a join they are the same lifetimes, so this costs nothing. It matters only in S4.
- **F5 No context step into a variant.** There is deliberately no `PSumAny`. A hole in a variant
  that is not live has no ownership, which breaks the hole/frame split of every `pctx` lemma
  (`vroot_bown_gplug_open_rfn`). All access goes through M1 and the existing `PSum` rules (the
  meta-rules of §3.3-3.4).
- **F6 Blocking-map paths.** All variants put the payload at `false :: q`. This keeps M1 an
  equality of refinements. It is sound because only live-variant leaves are blocked on a given
  execution (§2.2).
- **F7 Owned-to-`Uniq` lemmas (S1 risk).** Generic lemmas by induction on `lty` that reborrow a
  whole place (owned interpretation to `Uniq` body) must exclude `SumAnyLty` through their
  existing `lty_uok`/`lty_wfg` premises. If one has no such premise, S1 needs the S4 `Uniq`
  interpretation early. Check this during S1, before writing proofs.

## 9. Implementation notes and deviations

Implemented on branch `multi-variant-sum` (S1–S3; S4 deferred). Files: `ltype.v`, `lpath.v`,
`lty_wf.v`, `bown_obs.v`, `lty_forget.v`, `place_resolve.v`, `place_res_view.v` and the induction
lemmas elsewhere (S1); `place_sum_any.v` (S2); `elaborated_drop.v`, `examples/sum_any.v` (S3).

- **No opened nodes in the components (D6).** The interpretation of a component carries
  `⌜lty_otoks lt q = []⌝` at its pattern (so that `ltype_obown_split` holds for any pattern), and
  `lty_wfg` requires `lty_noopen lt := ∀ p, lty_otoks lt p = []` of every component (a
  definition, not a new fixpoint). `lty_wfg` has no `lty_sized` condition on the components
  (payloads of enums are sized). The `Uniq`-mode and view interpretations are `False`; the
  exclusion below unique borrows comes from `lty_uknode` (only `UNone`), and `lty_wfg` adds
  `wp_view s = false`. M1 is `sumany_sum_obown` (byte trees, every mode and flag), with the
  pure fact of the component: `obown (SumAnyLty EL lts) m p (prfn_sum j r') ⊣⊢
  ⌜lty_otoks (lts +!! j) (pat_nth (pat_sum p) j) = []⌝ ∗ obown (SumLty EL tyl j (lts +!! j)) m
  (PatSum (pat_nth (pat_sum p) j)) (prfn_sum j r')`, for any `tyl`.
- **Flag F7.** Every generic lemma that moves a place below a unique borrow has an
  `lty_uok`/`lty_bok` premise at a kind other than `UNone`, which `SumAnyLty` never satisfies;
  no `Uniq` interpretation was needed.
- **Fixpoints.** Recursive calls on the components go through `hmap`/`hcmap`;
  `lty_nrc (SumAnyLty _ lts) e mm = foldr max 0 (hcmap (λ _ lt, lty_nrc lt e mm) lts)`
  (`max_hlist_with` takes its function as a fixpoint argument, which the guard checker rejects);
  `lty_uok`/`lty_bok`/`lty_wfg`/`lty_forget` use `foldr and True (hcmap …)` (`foldr_and_hcmap`).
  `lty_vin (SumAnyLty _ _)` is `False` (no enum at any variant in views), not the case on the
  variant of §2.1. `lty_rshape` is `RSStruct`.
- **Memory at resolution.** `lty_omem_gen` of a `SumAnyLty` is `True` (as for the other places
  that are not freed, D11): resolution and forgetting leak the rest of the bytes and the boxes of
  the payload; a place is freed after a case or a drop.
- **Rules.** The join is `tctx_oplace_sum_sumany` with the premises of §3.1. The receipt variant
  with a `Skip` instruction (D4, optional) was not done (the examples have equal receipts). The
  pointwise map `tctx_oplace_sumany_map` and the unblock meta-rule `unblock_tctx_oplace_sumany`
  have an extra premise `lty_wf_to (pctx_pos (POwn n K)) (SumAnyLty EL lts) (SumAnyLty EL lts')`
  (the components of the other variants are not known to be well-formed otherwise;
  `lty_wf_to_sumany` proves it by components); the receipt premise of the map is
  `∀ j e mm, lty_nrc (SumAnyLty EL lts') e mm ≤ lty_nrc (lts' +!! j) e mm`. The unblock
  meta-rule is built from `unblock_tctx_oplace_sumany1` (the enum alone) and a new general
  combinator `unblock_tctx_cons` (the head element and the rest unblocked together). The core
  conversions are element-level lemmas (`oplace_elt_sum_sumany(_rc)`,
  `oplace_elt_sumany_sum(_rc)`, over `oplace_elt_change_bhole_rc`, which moves receipts in and
  out of the element). `wp_get_discr_oplace_sum` reads the discriminant of a sum place at the
  variant of its value.
- **Elaborated drop.** `edt_ok_enum_any` takes the default values `ws` of the variants, as
  `edt_ok_enum` (for the `PSum` steps of the branches).
- **Examples** (`examples/sum_any.v`, an `Either<(i32, Box<i32>), (Box<i32>, i32)>` at a tagged
  layout). Example 1 as §4.1 (the boxes of the variants dropped by a dangling drop glue).
  Example 2 creates `κ` with `Newlft` before the match and has no write `*x := v`; at the end of
  `κ` the relations of the per-variant unblockings are weakened to `True` (the specification of
  the example is `post ()`).
