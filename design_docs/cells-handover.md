# Cells stage (`cells`): handover

Branch `cells`, from `origin/main` (`2801a246`) and the audit `design_docs/cells-audit.md`
(`64af0e35`). Paths are relative to `src/lambda_verus/typing/`. The goal and the classes (E1, E2,
F, F-dep, C, N) are those of the audit, §0. Plan: audit §3, in the order S0, S1, S2 (Group A),
S3 (B-a), S6 (F-u), S7 (clean-ups O1–O5), the items 5–6 of the user's list (`mod_ty_copy`/`fix_copy`,
`type_size_of_instr`/`type_align_of_instr`), S8 (closing). Gate of each stage:
`make -j16 vos && make -j16 vok` (at most `-j8` while another worktree builds).

## 1. User decisions (2026-12-12)

- `syn_nozcell`/`NoZCell` counts as a `NoCell` premise: it must go from the (F) items.
- Group A (zero-sized cells): run the spike S1, then the implementer chooses A1 or A2 (A3 only as
  a fallback) and records the reasoning (§3).
- Group B: B-a: companion invalidation rules (I-c), (IL-c), node (I-c) for any field, with
  `PctxUExcl K` and the `ufield_forget`/`pctx_bset` spec of U-6, plus a cell-capable companion
  of the folded-level invalidation; the existing (I)/(IL) are unchanged. B-w is skipped. D15 is
  skipped.
- F-u: done (sharing a whole union while a field is shared, with fields that may have cells),
  after Group A.
- Clean-ups O1–O5: all done: O1 (`lty_crleaf` `syn_nozcell` premises), O2 (`PctxMoveOk` on the
  memcpy move and the forget), O3 (`uapart` option 2), O4 (D14: apartness only at label bytes),
  O5 (delete or generalize `type_mk_union_instr`/`type_store_own_ty_instr` where companions
  cover them; a rule is deleted only if it is derivable from a kept one).
- Borderline items confirmed as exceptions: `uapart` (E2, but O3 applies), (V) (E2), drops below
  union fields (E2), `type_transmute_instr` (E1).
- Remove the `NoCell` premises of `mod_ty_copy`/`fix_copy` and of
  `type_size_of_instr`/`type_align_of_instr`.

## 2. Status

| item | state |
|---|---|
| items 5–6: `type_size_of_instr`, `type_align_of_instr` | done (§4.1): premise deleted, conditional spec |
| items 5–6: `mod_ty_copy`, `fix_copy` | not possible as stated (§4.2): decision needed |
| O1 `lty_crleaf` | done (§4.3) |
| O2 `PctxMoveOk` | done (§4.4) |
| O5 `type_mk_union_instr` | done (§4.5): premise deleted, conditional spec |
| O5 `type_store_own_ty_instr` | done (§4.5): premise deleted, conditional spec |
| S1 spike (Group A) | done (§3): choice A1 |
| S0 targets | written as targets (§6), not as `.v` files (they do not type-check yet) |
| S2 (Group A) | done: (a′) (§3.2), core §4.8, `syn_nozcell` deleted and examples §4.9 |
| S3 (B-a) | (IL-c), (I-c) and the value layer done (§4.6); node (I-c) deferred (§4.6) |
| O3, O4 | deferred (§4.7): not premise weakenings |
| F-u | row 28 done with S2 (§4.9); row 32 on branch `cells-row32`: done by way (R) (§7.3): the union cases of `lty_vcl` and `uvcleafs_some` have no `syn_nocell` premise; examples `share_view_union_generic`, `share_view_union_struct_generic` |
| S8 closing | run on the S2 state (§4.10); to repeat at the end |

## 3. Group A spike (S1) and the choice

**Where the condition comes from.** `mown_and`/`mel_op_incl` (bytes_comb.v) turn the
conjunction of two compositions of camera elements into their separating conjunction when the
elements of the same component are at different locations. A cell's move right is the element
`MCell g k` (the excl-auth fragment `GmbHere k` at the key `g`, `mel_elem`). For two elements
with the same id `g`, validity forces the same location `k`; the lemma then needs `k ≠ k'`. A
cell of size 0 can be at the end of one range and the start of the next one, so two disjoint
ranges can both claim `MCell g k`, and then `own (MCell g k) ∧ own (MCell g k)` is *not*
`own (MCell g k) ∗ own (MCell g k)` (it may be one and the same resource). This is exactly what
`syn_nozcell_mcells` excludes; nothing weaker about locations can.

So any fix must ensure that the frozen bytes of two disjoint ranges never both contain an
exclusive element `MCell g k` of a zero-sized cell, or that the ids of their zero-sized cells
are known to differ.

**A2 (distinct ids as a pure fact) does not fit the rules.** The distinctness of the cell ids of
two parts is derivable only when both parts are owned at once, or one is owned and the guard of
the other can be opened. In `let a = &s.a; let b = &s.b; let r = &s;` the third rule combines
two guards whose bytes were frozen by two earlier rules: the fact would have to be recorded by
the second share and kept in the place type until the third. The place types (`lty`) and the
backends have no slot for facts relating siblings, and every rule that writes into a compound
with frozen parts (`pctx_wty`, memcpy, projections, unfolds) would have to re-establish it for the
new value (by opening the guards of the frozen siblings). That is a change of the place
semantics in every rule, not a local one.

**A1 (zero-sized cells own no element in the move rights of a value) is local to the cell
layer.** The lemmas that use the move right `gca γ l` of a cell (gmb_cells.v, gcont.v, pcell.v):

- `gcells`/`gcell_at` (gcont.v:141, :290), `gcont_cell`, `gcont_cell_inv` (gmb_cells.v:752, :763);
- the typed moves: `gopen_rec`, `gopen_fields`, `gtoks`, `gtoks_excl`, `reg_count`
  (gmb_cells.v:195–620: the moving tokens `gmb_moving` of the cells of a loaded value),
  `gtransit_close`, `wp_gcont_load_move`, `wp_gtransit_store(_c)`, `wp_gcont_move`,
  `wp_gcont_memcopy`, `gcont_forget(_open)`;
- the cell operations: `gcell_create`, `gcell_destroy`, `gcell_acc`, `gcell_share`,
  `gcell_freeze`, `gcell_share_frz`, `gcell_lend(_guarded, _pred)` (gmb_cells.v:776–900) and
  their users in pcell.v (the shared and the borrowed `PCell`, whose sharing predicate guards
  `gca γ l`);
- `gcells_repl`, `gcont_sub_acc`, `gcont_(c_)sub_view` (sub-accesses of the contents).

None of them needs the *location* of a zero-sized cell: its contents have no bytes
(`gfbytes l [] = True`), and the cells nested in zero-sized contents are zero-sized too. The
plan: the registry invariant `gcells_inv` owns the move right `gca γ k` of every registered
zero-sized cell (`k` fixed at `gcell_create`); `gcell_at l c` is `∃ γ, gcell_reg c.1.2 γ c.2`
(persistent) when `mty_size c.2 = 0`; the lemmas above take the move right of a zero-sized cell
from the registry invariant (it is opened already in `gcont_open`, `gcell_*`), and `gtoks` skips
zero-sized cells. A typed move or a copy of a zero-sized cell then moves no camera element; the
uniqueness of the cell is that of its permission (the `b` side, `PointsTo`), which is unchanged.
The shared `PCell` of a zero-sized cell guards the registry's `gca γ k` (an invariant gives a
guard of a timeless resource) instead of the one in the frozen bytes. Then
`mfp_bytes_frz` holds with no hypothesis (`frepr_mcells_bound` bounds every cell of nonzero size,
and the zero-sized ones contribute only persistent facts), `syn_nozcell_mcells` is not needed,
and `syn_nozcell`, `NoZCell`, `lty_enozcell` and the `syn_nozcell` conjuncts of rows 27, 29–31,
33–37 of the audit are deleted (premise deletions only).

**Choice: A1.** Reason: it is the only option that removes the premise without a new invariant
in the place types; its changes are below the typing layer (gcont.v, gmb_cells.v, pcell.v,
bytes_comb.v) and leave every typing-rule statement as it is except for the deleted premises.
Risk: the gmb protocol (guarded_bor.v) is generic; a zero-sized cell's `a` side kept in the
registry invariant must be compatible with `gmb_freeze`/`gmb_lend` (they take `gca` as an
argument, so the invariant's copy is passed through an invariant opening). A3 stays the
fallback.

### 3.1 Gap in the A1 plan (found 2026-12-12, before any code change)

The list above misses the cell operations that *consume* the move right: `gmb_acc` (used by
`gcell_acc`) and `gmb_destroy` (used by `gcell_destroy`, hence `type_pcell_into_inner_instr`,
pcell.v:613) take `gmb_a γ s` as an owned resource, and `gmb_acc` returns it only in its closer,
a later step. If the registry invariant owns the move right `gca γ k` of a zero-sized cell,
these lemmas would have to keep it out of the invariant across steps (acc) or forever
(destroy), and the guards of the shared `PCell` (`True &&{↑gcellsN}&&> gca γ k`, from the
invariant) need it to be always there. So A1 needs extra ghost state in the registry, e.g. per
zero-sized cell `gca γ k ∨ gmb_dead γ` with a persistent witness of the `GmbGone` state from
`gmb_destroy` (a new law of guarded_bor.v), and acc for zero-sized cells by a lend at a fresh
lifetime (`gcell_lend_pred` with `Φ fv' := ⌜fv' = fv⌝`): the contents of a zero-sized cell are
persistent under A1 (no bytes, only registrations of nested zero-sized cells), so they can be
read out of the lend and the lend ended. The shared guards then need the liveness of the cell
too (a guard of `gca γ k ∨ gmb_dead γ` plus a reason the cell is not dead). This is a change of
the generic protocol or a zero-sized bypass of it, not the local change estimated in §3.

A second, smaller point: `gcells_disj` (gcont.v), used by `gconts_c_union` (own.v) and
bytes_exact.v (`gcells_disj_list`, `gcells_disj_merge`, `frepr_union_l`), derives the
distinctness of the cells of separate contents from the exclusivity of `gca`. Without the move
rights of zero-sized cells it must be replaced by agreement: a cell in both contents has the same
registry entry (`gcell_reg_agree`), which is all `frepr_union_l` needs (`frepr_restrict`).

Decision needed (A'): (a) A1 with the registry state above (estimate 4–6 days: guarded_bor.v
witness of `GmbGone`, gcont.v/gmb_cells.v zero-sized cases of every operation, pcell.v);
(b) A2 (§3: a slot for sibling facts in the place types; larger); (c) A3 (structural
`syn_nozcell`, keeps a premise for a generic `T`). Not started; no `.v` file of Group A was
changed.

### 3.2 Decision A′ (2026-12-12): option (a′)

The user chose (a′): zero-sized cells' bytes own only the registration, and the points-to
permission holds both halves of the instance at a fixed dummy placement. This replaces the
A1 plan of §3 and the gap of §3.1. The design record (the evaluation, as approved):

**Verdict.** Sound and feasible, simpler than (a), with no change to guarded_bor.v. At size 0
the permission holds **both halves** of the GMB instance: the move right `gmb_a γ gcell_zloc`
at a fixed placement `gcell_zloc` and `gmb_b γ fv`. Every size-0 operation then uses a law that
already exists for "the owner of both sides": `gmb_acc` (read or update the contents in one
ghost step), `gmb_destroy` (into_inner), and `gmb_share`/`gmb_freeze` (borrow, from the guards
of both halves inside the permission's guard). The two problems of §3.1 go away: the move right
is never in an invariant or a registry.

Why the size-0 path closes: the contents of a zero-sized cell are persistent and independent
of the location: `gcont_c m l fv fbs` with `mty_size m = 0` is `gfbytes l [] ∗ ⌜frepr R m [] fv
∧ reg_wf R⌝ ∗ gcells l m fv`; `gfbytes l []` is `True`, and every cell nested in `fv` has size
0 (`frepr_mcells_bound` bounds every cell of nonzero size by `length fbs = 0`), so `gcells` is
only `gcell_reg` facts. The contents can be read at `gcell_zloc` and moved to any `l`.
`gmb_b` alone would not be enough: nobody could read the contents (the state invariant gives
them only with `gmb_a` or a guard of it) or update them (only `gmb_acc` and lends do that).
A fresh ghost variable instead of the instance at size 0 would be sound too, but needs a new
camera in `gcellsGS` and adequacy: not chosen.

Each use of the move right at size 0 (case split `decide (mty_size m = 0)` on the registered
type `m`, which is semantic, so it works for a generic `T` at `()`):

- `gcells` FVCell case, `gcell_at`, `gcont_cell(_inv)`: `gcell_mr γ m l` (the move right for
  nonzero sizes, `True` at size 0).
- moves (`gopen_rec` cell case): a zero-sized cell is not opened (no `gmb_move_tok`); the
  bytes are `[]`, and a value with `decode_value m [] = Some v` comes from the pure conjunct of
  `gcell_reg` (R1); the closer gives back the persistent registration. `gtoks`, `reg_count`,
  `gtransit_close`, `wp_gcont_*`, `gcont_forget(_open)`, `gcells_sub`, `gcells_repl`,
  `gcont_sub_acc`, `gcont_(c_)sub_view`: unchanged.
- `gcells_disj` no longer holds (two contents may share a zero-sized id); replaced by
  agreement (`gcells_agree`, `gcells_agree_list`, `gcells_agree_merge`: a cell in both has the
  same registry entry). Its 3 users only fed `frepr_union_l`, which takes the agreement.
- creation (`gcell_create`): `gmb_create_key` at the placement `gcell_thin_ptr m l` (= `gcell_zloc`
  at size 0); it returns the bytes `gcont l m (FVCell g)` and the permission `gcell_perm`.
- `gcell_destroy`, `gcell_acc`: through `gcell_perm` (both halves at size 0).
- `type_pcell_borrow_instr`: the guards of both halves come from the guard of the permission
  (`gcell_perm_guards`), freeze and share at `gcell_thin_ptr m l`, then the location rewrite
  (`gcont_c_thin_ptr`).
- `pcell_lend_uniq` (borrow_mut, store_sc, mcas): no lend at size 0; the size-0 branch uses
  `uniq_body_transform_bytes` with `fv y _ := (g, y)`, `fp v _ := (g, v)`, `fb := λ _, []`; the
  forward map runs `gmb_acc` and closes at once (persistent contents), the ghost back-map owns
  both halves and closes `gmb_acc` at the new contents; the statement of `pcell_lend_uniq` is
  unchanged.
- `type_pcell_load_sc_instr`: `wp_gcell_load_sc_shared_thin_ptr` at `gcell_thin_ptr m l`.
- `pcell_slice.v`, drops/forgets, the union layer: unchanged.
- `mown`/`mfp` (bytes_comb.v): the size-0 case of `mfp_gcell_at`/`mfpk_gcells` is persistent
  (no element); `mfp_bytes_frz` holds without hypothesis, so `syn_nozcell_mcells`,
  `syn_nozcell`, `NoZCell`, `nocell_nozcell` and the dependent premises are deleted.

Risks (from the evaluation): R1 decode fact (done: proved at creation by a deep opening that is
closed at once, `gcont_zst_decode`); R2 the size-0 lend through `uniq_body_transform_bytes`
(done; it needed the back-map of the transform lemmas to get `syn_pmeta y1 = syn_pmeta x'`,
a weaker premise of `uniq_gbody_map_dep`/`uniq_body_transform_(bdep|dep|bytes)`); R3 hidden
uses of cell-id distinctness (none found besides `gcells_disj`); R4 a zero-sized `PCell`
value's bytes are persistent (no rule duplicates a non-`Copy` value; uniqueness and contents
are in the permission); R5 the place-layer premise deletions (mechanical).

## 4. Done

### 4.1 `type_size_of_instr`, `type_align_of_instr` (minirust_ops.v)

The premise `` `{!NoCell 𝔄} `` is deleted. The value is read with `wp_val_own` (any value), and
the spec's hypothesis about the metadata value becomes conditional (as decision 2 of
union-counting-handover.md):

```coq
Lemma type_size_of_instr {𝔄} ls (ty: type 𝔄) p E L I :
  typed_instr E L I +[p ◁ᵥ ty] (UnOp (SizeOfOp ls) p) (λ v, +[v ◁ᵥ int_ty usize])
    (λ post '-[x], λ mask π, ∀ w, (syn_nocell 𝔄 → ty.(ty_val) x = Some w) → ∃ sz al,
      ls_size_align ls w = Some (sz, al) ∧ int_in_range usize sz ∧ post -[Z.of_nat sz] mask π).
```

(`type_align_of_instr` likewise, with `al`.) For a type without cells the hypothesis is the old
one, so the new rule implies the old one. The derived rules (`type_size_of_sized_instr`, …) are
unchanged.

### 4.2 `mod_ty_copy`, `fix_copy`: not possible as stated (decision needed)

`Copy ty` contains `NoCell 𝔄` (the field `copy_nocell`), so the conclusion of both instances
implies `NoCell` of the target.

- `fix_copy` without `NoCell 𝔄` is false: take `T := λ _, ty0` (constant, contractive) with
  `ty0: type 𝔄` and `𝔄` with a cell. No type of `𝔄` is `Copy`, so the hypothesis
  `∀ ty, Copy ty → Copy (T ty)` holds vacuously, and `Copy (fix_ty T)` would give `NoCell 𝔄`.
- `mod_ty_copy` without `NoCell 𝔅` needs `Isoₛ f g → syn_nocell 𝔄 → syn_nocell 𝔅`. `syn_nocell`
  is syntactic, and an isomorphism between two uninhabited types (e.g. `enumₛ _ []` and a struct
  with an uninhabited field and a zero-sized cell of the same layout) does not preserve it; so the
  premise cannot be derived in general.

In generic code both premises are solved by type-class search (`NoCell` of a struct of type
variables reduces to `NoCell` of the variables, which the `Copy` hypotheses give through the
`copy_nocell` hint). Options: (a) keep them (class N, as in the audit); (b) make `copy_nocell` a
semantic condition (every value has a MiniRust value) and prove that isomorphisms preserve it
(`mod_ty_copy` only; `fix_copy` stays false). Not changed.

### 4.3 O1: `lty_crleaf` (place_res_ops.v)

The `syn_nozcell` premises of `crleaf_struct`, `crleaf_asslice` and `ucrleafs_some` are deleted.
They follow from the `Copy` leaves: `crleaf_nocell_gen`, `lty_crleaf_nocell`,
`ltys_crleaf_nocell` (place_res_ops.v) and `forallb_nocell_nozcell` (bytes_comb.v). The users
(`crleaf_vknown_gen`, `crleaf_vcleaf_gen`, place_read.v `crleaf_copy_gen`, `crleaf_bread_gen`)
derive them; the examples compound_share.v, compound_view.v, compound_slice.v,
union_copy_read.v and union_res_view.v lose the corresponding `done`.

### 4.4 O2: `PctxMoveOk` on the memcpy move and the forget

`type_memcpy_move_place_instr` (place_memcpy.v) and `type_forget_place_instr` (place_forget.v)
take `` `{!PctxMoveOk K} `` (`PctxMoveNoCell K ∨ PctxUExcl K`) instead of
`` `{!PctxMoveNoCell K} ``, as `type_move_place_instr`. The forget accesses the hole exclusively
also when `PctxUExcl K` holds (`xb := negb (pctx_xseen K) || pctx_uexcl K`, as
`wp_vplace_macc`). New instance `pctx_move_ok_of_nocell : PctxMoveNoCell K → PctxMoveOk K`
(place_own.v) for the callers with a local `PctxMoveNoCell` hypothesis (elaborated_drop.v,
place_forget.v).

### 4.5 O5

- `type_mk_union_instr` (union_val.v) loses its premise `NoCell (𝔄l !!ₗ i)`; its spec becomes
  `post -[(if syn_nocell (𝔄l !!ₗ i) then ucanon UL 𝔄l i a else ucanon_f UL 𝔄l i a, ponly i (Some a))]`
  (for a field type without cells it is the old spec). The old proof is the local lemma
  `type_mk_union_nocell_instr`. It is not deleted: it is not derivable from
  `type_mk_union_cell_instr` by weakening (`ucanon_f = ucanon` needs `syn_val a = Some _`
  (`ucanon_f_val`), which comes from the ownership of the value, not from the spec).
- `type_store_own_ty_instr` (value_ctx.v) loses its premise `` `{!NoCell 𝔄} ``. The old
  pointee's bytes are forgotten (`bytes_own_forget`, its cells are moved out and leaked), the
  new value is stored with its cells in transit (`wp_val_cells_store_frz`), and the spec gets
  the bytes written by the store as for `type_write_place_instr`:

  ```coq
  Lemma type_store_own_ty_instr {𝔄} n (ty: type 𝔄) p q E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n ty; q ◁ᵥ ty] (Store Na1Ord (ty_mty ty) p q)
      (λ _, +[p ◁ᵥ own_ty n ty])
      (λ post '-[a; y], λ mask π, ∀ fb, (syn_nocell 𝔄 → syn_venc y = Some fb) →
        syn_sbytes y fb → post -[((a.1.1, fb), y)] mask π).
  ```

  The old spec was `∀ fb, syn_venc y = Some fb → post …`; the new one only adds hypotheses for
  a type without cells, so it implies the old one. (The canonical labels `fb = syn_cfbytes y`
  suggested in the plan are not what the store gives for a value with cells: the store writes
  `fb_mix (fv_fbytes m fv) (encode_value m v)`, which is why `syn_sbytes`, the notion of
  `type_write_place_instr`, is used.) `syn_sbytes` and `syn_sbytes_nocell` moved from
  place_own.v to value_ctx.v (all their users import value_ctx). The example box_bytes.v
  instantiates the new hypothesis at `u32`.

### 4.6 S3 (B-a): invalidating a field that may have cells (place_union.v)

Value layer (section `union_leaves`): `union_fval_forget` (pure: dropping the cell entry `j` of a
represented union value and replacing the bytes of field `j` by plain bytes keeps the other cell
entries, which are apart from field `j`), `gcells_forget_agree` (the deep opening `gopen_rec`
without the closer: plain bytes that keep the plain bytes, `fb_agree`), and
`bytes_frz_union_forget_field`: the frozen bytes of a union at `x` become those of
`(union_merge UL 𝔄l x.1 j fb, pset x.2 j None)` at `list_inserts (union_offset j) fb B`, with
`ufield_forget j x fb` (new public definition):

```coq
Definition ufield_forget {UL 𝔄l} (j: fin (length 𝔄l)) (y: ~~(unionₛ UL 𝔄l)) (fb: list fbyte) : Prop :=
  length fb = syn_bsize (𝔄l !!ₗ j) ∧
  match y.2 -!! j with
  | Some _ => (∃ bs, fb = inr <$> bs) ∧ ∀ k p b, y.1 !! k ≫= (.!! p) = Some (inr b) →
      union_merge UL 𝔄l y.1 j fb !! k ≫= (.!! p) = Some (inr b)
  | None => union_merge UL 𝔄l y.1 j fb = y.1
  end.
```

(the handover's sketch `fb = inr <$> bs` agreeing with the slice of `rc` is refined: at an
invalid entry the bytes are not changed, since another cell entry may overlap field `j`; the
agreement is stated on the chunks, the only bytes the value records.)

New rules (no existing statement changed):

- (IL-c) `type_union_invalidate_leaf_cell_vplace_instr` (and `_oplace_`, stated at `POwn n K`):
  `PctxNoShr K`, `PctxVRoot K`, `PctxUExcl K`, `lctx_lft_alive E L (pctx_lft K)`;
  `p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))` kept, instruction `Seq Skip Skip` (the ghost leaf
  access `vplace_leaf_acc`, no program step needed), spec
  `λ post '-[x], λ mask π, ∀ fb, ufield_forget j (pctx_get K x.1) fb → post -[(pctx_bset K
  (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 j fb, pset (pctx_get K x.1).2 j None))
  (union_offset UL 𝔄l j) fb, x.2)] mask π`.
- (I-c) `type_union_invalidate_cell_vplace_instr` (and `_oplace_`): the same premises and spec on
  `UnionLty UL tyl (uleaves tyl vm)`, which becomes `uleaves tyl (<[j:=false]> vm)` (fold, (IL-c)
  core, unfold in one instruction, as (W0)).
- I read "the folded-level companion" as (IL-c) (the companion of (IL) on the folded leaf).

Internal changes: `hole_union_fold` also returns the pattern facts (`upat_p`, `uapart`) of the
value; `vplace_at_change_hole_gen` (the conversion may establish a pure fact; the old lemma is its
instance); `union_ty_own_laterN_drop_at` (any chunks); `syn_fval_union_pset_none_val` (an entry
whose value has no cells; the old type-level lemma is derived).

Example `typing/examples/union_generic.v`: `gen_write_type` (`union U<T> { a: ManuallyDrop<T>,
b: u32 }`, generic `ty: type 𝔄`: `u.a = t; (IL-c) a; u.b = 5`) and `gen_borrow_type`
(`u.a = t; (U); (I-c) a; u.b = 5 (W0); &mut u.b; end; (F)`; an invalid field has no place, so
`&mut u.b` directly after `u.a = …` needs a validation of `b`, which needs known bytes).

Node (I-c) (`type_union_invalidate_node_vplace_instr` for a field that may have cells) is not
done. It is not a variant of the leaf proof: at a node the bytes of field `j` are stored in the
counting storage of the node (`bkslots`), so forgetting the cells changes the stored bytes. A
proof needs: exchange the slots of field `j` (count 1, since the other valid fields are apart
from a cell entry) to the backend below (`bkslots_exchange`), forget the cells there (only at
`bk = []`, where the bytes are points-to; below another storage the bytes are tokens and the
cells cannot be dropped without a recursion through the storages), return plain bytes
(`bkslots_return`) and retire them, re-establish `union_frest`/`union_tpin`/`union_cpins` at the
new stored bytes, and close the hole at a new tree (`ob = Some _`, `PctxUExcl K`). Estimate 2–3
days; decision: do it (perhaps only at `bk = []`, i.e. a node whose storage owns points-to
bytes), or leave node (I-c) out (fold the union first when possible).

### 4.7 O3, O4: recorded, not done

- O3 (`uapart` option 2): replacing the computed premise `uapart UL 𝔄l vm` of (U) by a value
  condition (apartness only of the valid entries whose values have cells) moves a premise into
  the spec (a spec precondition): not a premise deletion, and the node representation
  (`union_uofty_unfold_b`, the slots `uslots`) uses `uapart` of the types. It helps only concrete
  types (e.g. `Option<PCell<_>>` at `None`), not a generic `T`.
- O4 (D14): apartness only at label bytes in `union_fok` changes the definition of the union
  value (`union_fval`), i.e. the semantics of union values, and all its lemmas; not a premise
  weakening. Skipped (the audit recommends against it).

### 4.8 S2 (Group A, option (a′)): core done

Done (commit after `make -j16 vos && make -j16 vok`):

- gcont.v: `gcell_zloc` (fixed placement), `gcell_mr γ m l` (the move right held by the bytes:
  `gca γ l` at nonzero size, `True` at size 0), `gcell_perm γ m fv` (the permission: `gmb_b γ fv`,
  and `gca γ gcell_zloc` at size 0); `gcell_reg` has the pure conjunct
  `mty_size m = 0 → ∃ v, decode_value m [] = Some v` (`gcell_reg_zst`); `gcells` (FVCell case)
  and `gcell_at` use `gcell_mr`; `gcells_cell_in` gives the registry entry;
  `gcells_disj`/`gcells_disj_list` are replaced by `gcells_agree`/`gcells_agree_list` (common
  cells have the same entry), and `frepr_union_l` takes that agreement; new
  `gcells_zst_pers`, `gcont_c_zst_pers`, `gcont_c_zst_thin_ptr`, `gcont_zst_thin_ptr`;
  `frepr_mcells_bound` (and `Forall_concat_imap`, `Forall_concat_fmap`, `Forall_mshift`) moved
  here from bytes_comb.v.
- gmb_cells.v: `gopen_rec` does not open a zero-sized cell; `gcont_cell(_inv)` with
  `gcell_mr`; `gcont_zst_decode` (the decode fact, by a deep opening closed at once; needs
  `£ 1`); `gcell_create` (premise: the decode fact; returns `gcell_perm`; places a zero-sized
  instance at `gcell_zloc`), `gcell_destroy`, `gcell_acc` through `gcell_perm`; `gcell_thin_ptr`,
  `gcell_perm_guards`, `gcont_c_thin_ptr`, `wp_gcell_load_sc_shared_thin_ptr`.
- own.v (`gconts_c_union`), bytes_exact.v (`gcells_agree_merge`, `gcont_g_merge`, the tuple
  merge): agreement instead of disjointness.
- uniq_util.v: the ghost back-map of `uniq_gbody_map_dep`, `uniq_body_transform_bdep`,
  `uniq_body_transform_dep`, `uniq_body_transform_bytes` also gets `⌜syn_pmeta y1 = pm'⌝`
  (weaker premise; callers pptr.v, rptr.v, protocol_borrow.v, unsize_uniq.v ignore it).
- pcell.v: `cell_own`/`cell_shr` use `gcell_perm`; `cell_own_gmb_b` is now
  `cell_own_gcell_perm`; `vbytes_own_pcell_gca`, `guard_pcell_gca` take
  `mty_size (ty_vmty (pcell_ty lm) g) ≠ 0`; new `guard_pcell_mr`; `type_pcell_new_instr`,
  `type_pcell_from_own_instr` run `gcont_zst_decode` (one credit of the step);
  `pcell_lend_uniq` has a size-0 branch (no lend: `uniq_body_transform_bytes`, see §3.2);
  `type_pcell_load_sc_instr` reads at `gcell_thin_ptr`. pcell_borrow.v: `type_pcell_borrow_instr`
  freezes at `gcell_thin_ptr`. No typing-rule statement changed.
- bytes_comb.v: `mfp_gcell_at`/`mfp_gcells` have the footprint of the cells of nonzero size;
  `mfp_bytes_frz` and `mfp_bytes_frz_syn` hold without hypothesis; `mfpk_gcells` at size 0.
- place_read.v: `mfp_bytes_frz_g_syn` no longer uses `syn_nozcell_mcells` (its `syn_nozcell`
  premise is now unused).
- gmb_cells_tests.v: the decode premise of `gcell_create` (by computation).

### 4.9 S2 (a′) continued: `syn_nozcell` deleted

Decision (orchestrator, 2026-12-12): where `syn_nozcell` supplied sizedness
(`syn_nozcell_sized`), it is replaced by `syn_sized X` (a weakening: Rust has `Sized` there);
elsewhere it is deleted.

- bytes_comb.v: `syn_nozcell`, `NoZCell`, `syn_nocell_nozcell`, `nocell_nozcell`,
  `forallb_nocell_nozcell`, `mapM_fval_lookup`, `syn_nozcell_mcells`, `syn_nozcell_sized`,
  `forallb_nozcell_sized` deleted; new `forallb_nocell_sized`; the `forallb syn_nozcell 𝔄l`
  premises of `mfp_fields_bytes_frz`, `guards_fields_xfrz`, `bytes_xgrd_struct_r`,
  `bytes_grd_struct_r`, `bytes_grd_struct` deleted (none needs sizedness).
- The former `syn_nozcell` premise deleted (unused, or redundant with a `Sized` class premise)
  from: `mfp_bytes_frz_g_syn`
  (place_read.v); `bytes_grd_array_r`, `bytes_xgrd_array_r`, `bytes_grd_array_of_elems` (place_pshr.v;
  the lemma `forallb_replicate` deleted); `bytes_xgrd_sum_r`, `bytes_grd_sum_r`,
  `bytes_grd_array_pad` (place_res_ops.v); `vbytes_grd_tstruct_r` (both premises),
  `shr_view_tstruct_r` (the tail one; `Sized 𝔅` is a class premise) (place_share_comp.v);
  `type_shrblk_unfold_array_instr` (`Sized 𝔄` is a class premise); the constructor
  `pj_subslice_array` of `proj_ctx` (`Sized 𝔄` is a class premise).
- Replaced by `syn_sized` (the proofs use sizedness): `lty_shrinb` (struct fields, enum
  payload, union fields, `AsSliceLty` elements), `ltys_tshrin`, `lty_enozcell` renamed
  `lty_esized` (`lty_box_shrin_enozcell` → `lty_box_shrin_esized`), `lty_wfg`
  (`ShrBlocked`), `lty_vin`/`pctx_vin` (`AsArrayLty`/`PAsArray`: no `Sized` in the
  constructor), `lty_vcleaf` (struct, asslice, sbox, sum), `lty_scomp` (`scomp_slice`),
  `type_shrblk_unfold_struct_instr`, `type_share_vplace_noshr_fcomp`/`tcomp` and the internal
  lemmas of place_pshr.v, place_read.v, place_res_ops.v, place_share_comp.v, lty_wf.v.
- `grep -rn "nozcell\|NoZCell" src` finds nothing.
- Row 28 (F-u, `lty_shrinb` `UnionLty`) is done with this: the valid fields need only be
  sized (the share of unions already handles fields with cells, place_share_comp.v). Row 32
  (`lty_vcl`, `ultys_vcleaf`: `syn_nocell` of the valid fields, the view of a resolved `&mut`)
  remains (§5).
- examples/cells_share.v: `share_generic` (`struct S<T> { a: T, b: u32 }`, generic sized `ty`,
  `&*x` while `x.a` is shared), `share_union_generic` (`union U<T> { a: ManuallyDrop<T>, b: u32
  }` unfolded at `a`, `&*x` while `x.a` is shared), `unfold_generic` (the shared-blocked leaf
  of `S<T>` unfolded), `share_zst_cells` (`(PCell<()>, PCell<()>)` shared as a whole while a
  cell is shared), `zst_borrow`, `zst_borrow_mut`, `zst_replace` (`PCell<()>`).

### 4.10 Closing run on the S2 state (2026-12-12)

`make clean && make -j16`, `make -j16 vos && make -j16 vok`: clean; `make interface`,
`make interface-axioms`: no warning, axioms only `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`; `tools/unused_items.py`: 0 items;
`tools/interface/closure_check.py`: 0 missing. (After the build, one comment of ltype.v was
reflowed, same lines.) This run must be repeated after F-u and the remaining items.

Statement-level diff of design_docs/interface.md against origin/main, each tied to its
decision:

- `type_size_of_instr` (also `type_align_of_instr`): `NoCell 𝔄` deleted; the spec takes
  `syn_nocell 𝔄 → ty_val x = Some w` (user decision, items 5–6, §4.1).
- `type_store_own_ty_instr`: `NoCell 𝔄` deleted; spec `(syn_nocell 𝔄 → syn_venc y = Some fb)
  → syn_sbytes y fb → …` (O5, §4.5).
- `type_mk_union_instr`: `NoCell (𝔄l !!ₗ i)` deleted; the value is `ucanon` or `ucanon_f`
  by `syn_nocell` (O5, §4.5).
- `lty_crleaf` (`crleaf_struct`, `crleaf_asslice`, `ucrleafs_some`): `syn_nozcell` premises
  deleted (O1, §4.3).
- `type_memcpy_move_place_instr`, `type_forget_place_instr`: `PctxMoveNoCell` → `PctxMoveOk`
  (weaker, O2, §4.4).
- New rules `type_union_invalidate_cell_vplace_instr`,
  `type_union_invalidate_leaf_cell_vplace_instr` and the definition `ufield_forget` (S3 B-a,
  (I-c)/(IL-c), §4.6).
- `syn_nozcell` deleted and with it `NoZCell` (class note); `syn_nozcell` → `syn_sized` in
  `lty_shrinb` (struct fields, enum payload, union fields, `AsSliceLty` elements),
  `ltys_tshrin`, `lty_wfg` (`ShrBlocked`), `lty_vcleaf` (struct, asslice, sbox, sum), `lty_vin`
  (`AsArrayLty`), `scomp_slice`, `type_share_vplace_noshr_fcomp`,
  `type_shrblk_unfold_struct_instr`; `lty_enozcell` → `lty_esized`; the premise deleted from
  `type_shrblk_unfold_array_instr` and `pj_subslice_array` (`Sized` is a class premise there)
  (orchestrator decision, §4.9).
- New examples (manifest `!assumptions`): `cells_share.share_generic`, `share_union_generic`,
  `unfold_generic`, `share_zst_cells`, `zst_borrow`, `zst_borrow_mut`, `zst_replace` (§4.9).

## 5. Next steps (in order)

1. (Done: the state of §4 passes `make -j16 vos && make -j16 vok`.)
2. (Done: O5 `type_store_own_ty_instr`, §4.5; origin/main merged into `cells`.)
3. (Done: S2 (option (a′), §3.2): §4.8, §4.9.)
4. S3 (B-a): done except node (I-c) (§4.6). Original plan: (I-c), (IL-c), node (I-c) in place_union.v with `PctxUExcl K` and the spec of
   decision 4 (a) of union-counting-handover.md; the cell-capable companion of the folded-level
   invalidation. S3 does not depend on S2 and can go first while decision A' is open. Start
   with (IL-c), modelled on the proof of `type_write_union_field_instr` (U-6: the leaf access
   `wp_vplace_wacc_same`, the closer `Cl` at new bytes, `pctx_bset_set` for the record). The
   missing piece is in the value layer: `bytes_frz_union_forget_split` (place_union.v) and
   `bytes_frz_union_split_exact'` need `uothers_nocell i`; (IL-c) needs a split at field `j`
   that keeps the cells of the other valid entries in the rest (they are apart from `j`,
   `union_fok`), forgets those of `j` (`bytes_own_forget`, giving plain `bs` with `fb_agree`),
   and a fold of the rest with entry `j` at `None` and chunks `union_merge rc j (inr <$> bs)`.
   `ufield_forget UL 𝔄l j rc fb` is then: `fb = inr <$> bs` for some `bs` of the field's size
   that agrees with the plain bytes of the slice of `rc` at field `j`. (IL-c) needs a program
   step for the access (`pctx_vexpr K p`), unlike (I)/(IL)'s `Seq Skip Skip`, unless a ghost
   leaf access without WP is added.
4a. Node (I-c): deferred (§4.6). Plan if taken up: in place_union.v after
   `union_node_drop_ofty_b`, a cell version at `bk = []` (`bkslots_exchange`, `gcells_forget_agree`,
   `bkslots_return`, then the node facts at the new stored bytes) and a rule with `PctxUExcl K` and
   the (IL-c) spec through `vplace_conv` replaced by the closer at `ob = Some fb`.
5. F-u (audit §2.3): row 28 done by S2 (§4.9). Row 32 (`syn_nocell` of the valid fields in
   `lty_vcl` (lty_wf.v) and `uvcleafs_some` (place_res_ops.v), the view of a resolved `&mut`
   to an unfolded union): **blocked on a design decision** (found 2026-12-12, before any code
   change). The union case of `vcleaf_view_gen` must give the shared view of the union at its
   value `(rc, ys)`, i.e. frozen bytes `fbs` with `union_fchunks fbs = rc` (`Hrc`) and
   `frepr` of each valid field `j` at `list_slice (union_offset j) _ fbs`
   (`bytes_frz_g_union_fold_all`, which already accepts fields with cells and their
   `gcells`, given the apartness of the cell fields). The field gives its frozen bytes `fbj`
   (its node view). The plain bytes of `fbj` and `fbs` agree through the guards
   (`gfbytes_and_agree`), but a cell label has no ownership in the bytes (`gfb l (inl _) =
   True`, gcont.v), so nothing ties the labels of `fbs` (i.e. of the chunks `rc`) inside a
   valid field with cells to those of `fbj`: the facts of `view_union` (ltype.v:
   `union_vpin` (`fbs` are the chunks `prfn_uchunks rc rs`), `uplain_out` (plain outside the
   cell fields), `union_msep`) say nothing about the bytes inside a cell field. (The plan
   recorded here before, agreement "through `gfbytes` of the labels", does not work for that
   reason.)
   Options were (a) a pure fact in `view_union`, (b) an exception, (c) guards of the labels
   (evaluated, does not close the gap: labels own no location-exclusive resource).
   Decision (user, 2026-12-12): row 32 via (a2): a pure fact `B j` in `view_union`, for each
   valid known field `j` that may have cells: `∃ R fv, syn_fval (prfn_wit rj) = Some fv ∧
   frepr R (syn_mty (𝔅l !!ₗ j)) (list_slice (union_offset j) (size j) fbs) fv ∧ reg_wf R` (at the
   witness of the field's refinement, the field value in `vcleaf_view_gen`; a per-field known
   flag from `lty_vknown` in `lty_view` if needed).
   Implementation status (2026-12-12): not started, stopped on the estimate. The creation of
   `B j` in `share_view_union` needs the bytes of a known field to be the fancy bytes of its
   value, and nothing provides that today: `lty_sv`/`sv_bytes` (place_res_view.v:1366, 1494)
   only say that the bytes are constant outside the exclusive bytes, plain if the type has no
   cells, and guarded; the owned union node (`union_cnode`, ltype.v:2244) has no `frepr` fact
   of its fields. Two ways, both recursive over all place types:
   - a new conjunct of `sv_bytes`/`lty_sv` ("`lty_vknown lt` → the bytes `bt_bytes (bπ _)` are
     `frepr` of `syn_fval x`"), proved in each of the 39 `share_view_*` lemmas of
     place_res_view.v (`share_view_bstmt`, at the value `x`) and kept by the rules that use
     `lty_sv`;
   - or a separate extraction lemma from the owned predicate (`ltype_obownb … lt … (lty_rfn lt
     x) bπ ⊢ ⌜lty_vknown lt → frepr …⌝`), by the `lty` induction (leaves: `ty_fbytes`;
     structs, enums, unions, arrays, slices: composition of `frepr`; pointers: their bytes),
     taken out of each field's borrow in `share_view_union` before the field is shared.
   Then: the maintenance of `B` in the rules that re-form a union view after a field change
   (place_res_ops.v ≈952–1058, a cell analogue of `fbs_plain` in the hole facts,
   place_res_ops.v:129), the union case of `vcleaf_view_gen` (`frepr` from `B j`, `gcont_g`
   from the guards of the fields' `gcells`, `bytes_frz_g_union_fold_all`), and the deletion of
   `syn_nocell` from `lty_vcl` and `uvcleafs_some`. No public statement change is expected.
   Revised estimate: 6–9 days (the recursive `frepr` invariant is most of it).
6. O3 (`uapart` option 2), O4 (D14 in `union_fok`): deferred.
7. S8 closing (task list in the stage brief): see §4.10 for the run on the S2 state.

## 6. S0 target examples (to be added as example files when their stage lands)

- Generic union (S3): `union U<T> { a: ManuallyDrop<T>, b: u32 }`; `u.a = ManuallyDrop::new(t);
  u.b = 5;` (needs (I-c) of `a` before the write, since B-w is skipped), `u.a = …; &mut u.b`, and
  invalidate-then-borrow; field types `[T; u32]` with `T` a type variable.
- Generic struct share (S2): `struct S<T> { a: T, b: u32 }`; `let r = &s.a; let q = &s;` and the
  unfold `&s.a` after `&s`; `Option<T>` shared inside `match &x { Some(ref a) => … }`; slice
  patterns on `[T; n]` and `&[T]`.
- Union share (F-u): `let r = unsafe { &u.value }; let s = &u;` with `u: MaybeUninit<T>`.
- `size_of_val`/`align_of_val` with a generic metadata type: covered by §4.1.

## 7. Row 32 (branch `cells-row32`, from `origin/main` `5e12a457`)

Decision (user, 2026-12-12): F-u row 32 via (a2), way (ii) (an extraction lemma), estimate
6–9 days accepted. Stop and report if a public statement would gain a premise or a stronger
spec, or if the estimate grows well past 9 days. Status: the tree is rebuilt on the branch
(`make -j16`); no `.v` change yet.

Steps (in order):

1. Extraction lemma (new, in bown_obs.v or a new file after it): by the `lty` induction
   (`lty_ind'`) over the byte-indexed owned interpretation (`ltype_obownb`, ltype.v ≈3040),
   `ltype_obownb bk … lt m p (lty_rfn lt x ζm q) bπ d g tid l ⊢ ⌜lty_vknown lt → ∀ π, ∃ R fv,
   syn_fval x = Some fv ∧ frepr R (syn_mty 𝔄) (bt_bytes (bπ π)) fv ∧ reg_wf R⌝` (or at
   `inhabitant` and with the constancy of the bytes outside the exclusive ones). The cases are
   those of `lty_vknown` (ltype.v:2141): the leaves `OfTy`, `UniqBlocked`, `RsvBlocked`,
   `ShrBlocked` (sized), `OwnPtrLty` (pointer bytes), structs (`frepr_tuple_iff`), unions
   (`union_frepr_fold`, bytes_exact.v), arrays/slices (`ArrayLty`, `ConcatLty`, `AsSliceLty`).
   `SumLty` and `UniqLty` are not known (no prophecy issue). Check first, on paper, the
   blocked leaves: whether the bytes of a `UniqBlocked`/`RsvBlocked` leaf in the owned
   predicate are the fancy bytes of the place value `x` (if they are not, restrict `B j` to
   places without such leaves, or condition it on a new flag; a restriction of the union
   case of `lty_vcleaf` is a statement change of an internal definition only, but report it).
   Found (reading, 2026-12-12): `UniqBlocked ty _` and `RsvBlocked ty _ _` have the same owned
   interpretation as `OfTy ty` (`leaf_own`/`gleaf_own`, ltype.v ≈3040–3061), so their bytes
   are those of a leaf at the place value; what the blocking pattern (`lpat`) changes in
   `leaf_owned_s` (ltype.v:2516) at a blocked position, and whether the value of a
   `UniqBlocked` leaf is the current one, is the first thing to check.
2. `B j` in `view_union` (ltype.v:2725): for each valid field `j` with refinement `rj` that is
   known (a per-field flag from `lty_vknown` of the child in `lty_view`, ltype.v:2779, if the
   global `nu` is not enough) and may have cells: `∃ R fv, syn_fval (prfn_wit rj) = Some fv ∧
   frepr R (syn_mty (𝔅l !!ₗ j)) (list_slice (union_offset j) (size j) fbs) fv ∧ reg_wf R`.
3. Creation in `share_view_union` (place_res_view.v:2497): take the extraction fact out of
   each field's borrow before the parallel share (`llftl_bor_guarded_pers`, as for `Hf`), with
   `FB` = the node's byte state (`Hsl`: the slice of `bt_bytes (bπ π)` at `j` is the field's
   bytes; `Hcov`: `FB` is the byte state outside `X`).
4. Keep `B` in the rules that re-form a union view (place_res_ops.v ≈952–1058; the other uses
   of `view_union` only destruct it: place_res_ops.v 522–533, 1357–1374, 2800–2811,
   place_res_view.v 309, 802, 3978, place_share_comp.v 522–525): a cell analogue of
   `fbs_plain` in the hole facts (`hole_vsame`, place_res_ops.v:129): `lty_vknown lt →
   frepr … fb (wit …)` for the new bytes of the hole.
5. The union case of `vcleaf_view_gen` (place_res_ops.v, "An unfolded union …"): `frepr` of
   the slice from `B j` (with `prfn_wit (lty_rfn lt y_j …) = y_j`), the `gcells` of the fields
   from the guards of their frozen bytes (the `false` component, `mfpk_bytes_frz_g`, combined
   with `guards_and_pure_list` as now), the apartness of the cell fields from `uapart` (the
   node) or `union_fok`, then `bytes_frz_g_union_fold_all` (bytes_exact.v:1252, which already
   accepts cells). Delete `syn_nocell` from `lty_vcl` (lty_wf.v:165) and `uvcleafs_some`
   (place_res_ops.v:1845) and from `vcleaf_view_gen`'s union statement (`HForall … syn_nocell
   𝔅 ∧ vcleaf_vstmt κ lt`).
6. Example: `fn f<T>(x: &mut U<T>) { let r = &x.a; let s = &*x; … }` with `union U<T> { a:
   ManuallyDrop<T>, b: u32 }` (generic `ty`), at the resolved `&mut` (as the union examples
   of union_res_view.v), with an `!assumptions` line.
7. S8 closing (as §4.10) and the handover (§2, the statement diff, §5).

### 7.1 Status on `cells-row32`

**Check of the blocked leaves (step 1, first item).** The bytes of a `UniqBlocked`/`RsvBlocked`
leaf are not the fancy bytes of the place value: outside the core interpretation (`c = false`,
the mode of `share_view_union`) the leaf is `uniq_blocked_owned_b` (uniq_util.v), whose byte
state `bπ` is prophetic (`⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩`, `place_rfn_bdep`), with no
`frepr` fact and no constancy; the refinement is `PlaceGhost x _` (`lty_rfn`), so the witness
`x` says nothing about the bytes. The "same interpretation as `OfTy`" of `leaf_own`/`gleaf_own`
holds only in the core interpretation. So `B j` must exclude places with such leaves: it is
conditioned on `lty_fknown` (below), which has no blocked or reserved leaves (an internal
definition; `lty_vcleaf` has no such leaves either, so no public statement is affected).

**Second finding: shared-blocked leaves.** The bytes of a shared-blocked leaf
(`shr_blocked_owned_bb`) and of a shared-blocked compound place (`shr_zsview`) are tied to their
value only through a guard at the sharing lifetime `α` (`bytes_xgrd (llft_alive α) …`), not by
a pure fact, and the owned predicate does not hold `α`. So the extraction gives the fact under
a guard at `lty_blft lt` (the intersection of the sharing lifetimes), and `B j` in
`view_union` is a guarded pure fact (a guard at the lifetime of the view's byte guard,
`κ ⊓ ults_blft lts`), not a pure conjunct. This is enough for the union case of
`vcleaf_view_gen`, which builds a guard at `κ ⊓ κu` anyway (`guards_and_pure_list`). (The
alternative, a pure `frepr` fact in `shr_blocked_owned_bb` and `shrblk_bown`, would need new
proofs at every creation of a shared-blocked node.)

**Step 1: done** (typing/bown_frepr.v, new, after bown_obs.v):

- `prfn_sval_pmeta`, `prfn_sval_fval`: a shared value of a refinement has the metadata and the
  fancy value of its witness.
- `reg_merge`, `greg R fv` (the persistent registry facts `gcell_reg` of the cells of `fv` at
  their entries in `R`), `gcells_greg`, `greg_agree`, `greg_merge_list`: registries of parts put
  in a common registry (needed since `frepr` of a compound value uses one registry).
- `guards_pers_intro`, `guards_pers_weaken`, `guards_pers_list`, `lft_foldr_incl`.
- `lty_fknown` (Prop): `OfTy`, `ShrBlocked` (leaf or compound, any contents), `OwnPtrLty`,
  `GStructLty _ false` of sized `lty_fknown` fields, `UnionLty` of sized `lty_fknown` valid
  fields. **To move to ltype.v** (before `lty_view`, which must pass the per-field flags to
  `view_union`); it is defined in bown_frepr.v now only to avoid a rebuild of everything.
- `bfrepr r tπ`: `∃ R fv, reg_wf R ∧ syn_fval (prfn_wit r) = Some fv ∧ (∀ π, frepr R (syn_mty 𝔄)
  (bt_bytes (tπ π)) fv) ∧ (masks of r are None) ∗ greg R fv`.
- `ltype_bown_frepr`: `syn_sized 𝔄 → lty_fknown lt → ltype_obownb bk o false false iv lt m
  (lty_pat lt) (lty_rfn lt x ζm q) tπ d g tid l ⊢ @[lty_blft lt] &&{↑NllftG; 1}&&> bfrepr
  (lty_rfn lt x ζm q) tπ` (by `lty_ind'`; leaves from `bkfrz`, shared-blocked nodes from their
  guards and `prfn_sval_fval`, boxes from `ptr_vbytes`, structs `ffrepr_struct`, unions
  `uentry_frepr_union` with `union_frepr_fold`). Proved for all cases of `lty_fknown`.

**Not yet covered by `lty_fknown`:** `AsSliceLty`/`ArrayLty`/`ConcatLty` (needed: a union field
of `lty_vcleaf` can be `vcleaf_asslice`, and `uvcleafs_some` must keep only its other premises).
Extend `lty_fknown` (`AsSliceLty _ _ lt' => lty_fknown lt'`, `ArrayLty _ lt' => lty_fknown lt'`,
`ConcatLty l r _ => lty_fknown l ∧ lty_fknown r`, with sized elements) and add the three cases
(bytes: `elems_tree`, the `frepr` of an array from its elements; model on the `SliceLty`/
`ArrayLty`/`AsSliceLty` cases of `ltype_bown_obs_gen`). `SumLty` is not needed (`lty_vknown`
is false on it, so it is never a field of `uvcleafs_some`).

**Gap in step 4 (found 2026-12-12, before any change of step 2).** A per-field fact `B j`
(conditioned on `lty_fknown` of the field) cannot be kept by the second closer of
`view_pctx_acc_gen` (new bytes `fb`, `hole_bok`, place_res_ops.v, the `PUnionF` case). Its
only producer is the unblock of a unique-blocked leaf in a view (`unblock_tctx_oplace_res`, with
a general `K2`, so the hole can be inside a field). Example: a valid field `i` that is a struct
`{a: UniqBlocked _ _, b: OfTy ty_c}` (`ty_c` with cells). Before the unblock the field is not
`lty_fknown`, so the view has no `B i`. After the unblock it is `{a: OfTy _, b: OfTy ty_c}`,
which is `lty_fknown`, so `B i` is needed: `frepr` of the whole slice of the union bytes `fbs`
at `i`. The closer knows `frepr` of the new bytes of `a` (the producer can give it). For `b` it
knows nothing: its view gives its own frozen bytes, tied to `fbs` only at the plain bytes (the
gap of §5 item 5). The flag is computed from the place type, and the new field cannot be told
apart from a field that was never blocked, so the flag cannot exclude this case. The first
closer (`hole_vsame`, same bytes) has no such problem: its producers are `hole_vsame_refl` and
`hole_vsame_nil` (new hole `SumLty`/`SumAnyLty`/`ShrLty`, not `lty_fknown`), and it only needs
`lty_fknown lt' → lty_fknown lt` and the fancy value of the witness to be unchanged.

Ways out:
- (R) Recursive invariant: instead of one fact per field, `view_union` keeps, for each valid
  field, a persistent tree of facts on the slice of `fbs` (guarded at `κ ⊓ β`). It holds a
  `bfrepr`-like fact (with `greg`, needed to merge registries) at each leaf `OfTy`,
  `ShrBlocked`, `OwnPtrLty`, plain padding at struct nodes, the chunk, plain-rest and apartness
  facts at nested union nodes, and the facts of the elements at array and slice nodes; blocked
  and other leaves hold `True`. Needed: pure-plus-`greg` composition lemmas (struct, union,
  array, slice, concat, as-slice) giving the whole `frepr` of a `lty_fknown` node; the extraction
  from the owned predicate for every place type (a generalization of `ltype_bown_frepr_gen`);
  two plug lemmas through every `pctx` step (same bytes; bytes written by `pctx_bset`); a cell
  analogue of `fbs_plain` in `hole_bok` (`lty_fknown lt' → frepr` of `fb` at the witness of
  `r'`, which the unblock gives from the frozen bytes of the leaf). No public statement change.
  Estimate: 8–9 more days (10–11 in total), past the accepted 9.
- (L) Leaf-rooted fields only: `B j` only for valid fields whose place type is `OfTy _` or
  `ShrBlocked _ _` (one `frepr` fact each, from `ltype_bown_frepr`, which already covers both).
  The closers keep it: a `pctx` cannot enter a `ShrBlocked` node (`PctxNoShr`), a nonempty
  path makes the new field compound (flag false), and with the empty path the new hole is
  `OfTy` (unblock: the `hole_bok` analogue above), the same hole (`hole_vsame_refl`) or not
  leaf-rooted (`hole_vsame_nil`). Public effect: in `lty_vcl` and `uvcleafs_some`,
  `syn_nocell 𝔄` becomes `syn_nocell 𝔄 ∨ (the field is OfTy or ShrBlocked)` (a weaker premise;
  `syn_nocell` is not deleted). Covers the target `union U<T> { a: ManuallyDrop<T>, b: u32 }`
  with `&x.a` then `&*x`; compound fields with cells (structs, arrays) stay an exception. The
  array/slice cases of `lty_fknown` (below) are not needed. Estimate: 3–4 more days.
- (b) Keep row 32 as an exception (no further work; the step-1 file can stay or go).

**Next steps (2–7 of §7), with what the step-1 work showed (for the per-field plan; see the gap above):**

2. Move `lty_fknown` to ltype.v. `view_union` gets the flags (e.g. a list `ks` from
   `hcmap (λ _ ol, match ol with Some lt => ... lty_fknown lt ...)`, or a predicate on fields)
   and the conjunct `@[κ ⊓ β] &&{↑NllftG; g+1}&&> ⌜∀ j rj, rs -!! j = Some rj → (flag j) →
   ∃ R fv, reg_wf R ∧ syn_fval (prfn_wit rj) = Some fv ∧ frepr R (syn_mty (𝔅l !!ₗ j))
   (list_slice (union_offset j) (syn_bsize (𝔅l !!ₗ j)) fbs) fv⌝` (a separate conjunct, so that the
   destructs of `view_union` only gain a pattern). Uses of `view_union`: ltype.v (2),
   place_res_ops.v (12), place_res_view.v (4), place_share_comp.v (2).
3. `share_view_union`: before `bor_big_sepL_share`, open the borrow of the fields
   (`llftl_bor_acc_guarded`), apply `ltype_bown_frepr` to each valid known field (at
   `γ :: bk`, pattern `lty_pat lt` by `Hp`; sizedness `Hsj` as in the proof), keep the
   persistent guards, close; then `B` at `FB` from `Hsl` (`slice FB = bt_bytes (tπs j inhabitant)`)
   and `ults_blft_incl`.
4. The field-change rules (place_res_ops.v ≈952–1058): keep `B` for the unchanged fields; for
   the field `i`: in the `hole_bok` closer (new bytes `fb`), a cell analogue of `fbs_plain`
   (`lty_fknown lt' → ∃ R fv, frepr R … fb fv ∧ fval (wit r') = fv`), under a guard or pure; in
   the `hole_vsame` closer (same bytes, same denotation), the witness may change: add to
   `hole_vsame` that `lty_fknown` of the new hole implies that of the old one and that the fancy
   value of the witness is unchanged, or drop `B i` when the flag of the new field is false.
   Check every producer of `hole_vsame`/`hole_bok` (place_read.v, place_res_case.v,
   place_share.v, place_res_ops.v): if one cannot give the new fact without a new premise on a
   public rule, stop (statement change).
5. Union case of `vcleaf_view_gen`: `B j` for each valid field (flag from a lemma `lty_vcleaf lt
   → lty_vknown lt → syn_sized 𝔅 → lty_fknown lt`; sizedness of the fields from
   `ptr_valid_range_Sized` as in `share_view_union`, since `syn_nocell` no longer gives it),
   `syn_fval (prfn_wit (lty_rfn lt yj ζm q)) = syn_fval yj` for `lty_vcleaf` (e.g. by
   `lty_vcleaf lt → lty_shrin lt` and `lty_rfn_wit`), the `gcells` of the fields from their
   frozen-byte guards (combine as `place_share_comp.v` ≈1520–1555: `guards_big_sepL_mfp` with
   the apartness of the cell fields, which `view_union` lacks: add `uapart (upat_p rs)` to the
   pure facts of `view_union`, created from `Hap` of `union_cnode` in `share_view_union`), then
   `bytes_frz_g_union_fold_all`. Delete `syn_nocell` from `lty_vcl` and `uvcleafs_some`.
6. Example and 7. closing as in §7.

### 7.2 Way (L) on `cells-row32`, and the next steps of way (R)

**Done (way (L)), built with `make -j16`:**

- ltype.v: `greg` (moved from bown_frepr.v), `lbfrepr r fb` (the bytes `fb` represent the fancy
  value of `prfn_wit r` at `syn_vmty (prfn_wit r)`, with `greg`), `lty_bfacts lt` (the byte
  facts of a place: `lbfrepr` at `OfTy`/`ShrBlocked`, `True` elsewhere; a plain `Definition`,
  the leaf case of the (R) tree), `ubfacts UL bfs rs fbs` (the byte facts of the valid fields
  that may have cells, `syn_nocell = false`, at their slices of `fbs`). `view_union` has a new
  argument `bfs` (`lty_view` passes `hmap … lty_bfacts … lts`), the pure fact
  `uapart UL 𝔅l (upat_p rs)` and the guard `@[κ ⊓ β] &&{↑NllftG; g+1}&&> ubfacts UL bfs rs fbs`.
- bown_frepr.v: `bfrepr_lbfrepr`, `ltype_bown_bfacts` (the byte facts of an owned place at its
  bytes, under the guard at `lty_blft lt`; by cases on `lt`, from `ltype_bown_frepr`).
- place_res_view.v, `share_view_union`: the byte facts are taken out of the borrow of the fields
  before the parallel share (`llftl_bor_acc_guarded`, under `▷`, stripped by the step update
  with `step_fupdN_later_wand`), and `uapart` from `union_cnode`.
- place_res_ops.v: `hole_vsame` has the conjunct `∀ fb, lty_bfacts lt r fb ⊢ lty_bfacts lt' r' fb`
  (`hole_vsame_nil` gets the premise `lty_bfacts lt' = λ _ _, True`); the second closer of
  `view_pctx_acc_gen`/`view_pctx_acc` has the premise
  `@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> lty_bfacts lt' r' fb` (given by
  `unblock_tctx_oplace_res` from the frozen bytes of the leaf); helpers `ubentry`,
  `ubfacts_lookup`, `ubfacts_change` (a field changes, the other fields with cells are apart
  from it), `lty_bfacts_plug_same`, `lty_bfacts_plug_bset`, `lty_bfacts_plug_noreg` (proved by
  `destruct K`: a non-empty context has `True` facts in (L)), `guards_pers_wand`,
  `guards_pers_trans_wand`, `guards_pers_and_wand`, `upat_p_lookup_true`; the union case of
  `vcleaf_view_gen`: a field without cells as before (plain agreement), a field with cells
  (a leaf, `lty_bleaf`) by its byte facts (`lty_vcleaf_bleaf_wit`), the move rights of its cells
  from its frozen-byte guard (choice `big_sepL_plist_choice`, `guards_big_sepL_mfp` with the
  apartness), then `bytes_frz_g_union_fold_all`. `mfp_bytes_frz_g_syn` moved from place_read.v.
- Public: `lty_bleaf` (lty_wf.v, new, in the manifest); the union premise of `lty_vcl` and of
  `uvcleafs_some` is `syn_nocell 𝔅 ∨ lty_bleaf lt` (was `syn_nocell 𝔅`). Example
  `cells_share.share_view_union_generic` (`!assumptions`).

**Way (R), done (§7.3); the plan it followed:**

1. ltype.v: `lty_bfacts` becomes a `Fixpoint` (the tree): `lbfrepr` at `OfTy`, `ShrBlocked`,
   `OwnPtrLty` (the pointer bytes); at `GStructLty L false lts` the plain padding
   (`¬ in_field` bytes of `fb` plain, as in `frepr_tuple_iff`) and the facts of the fields at
   their slices (`struct_goffsets`); at `UnionLty` the facts needed by `union_frepr_fold`
   (`union_fchunks UL 𝔅l fb = rc` when the masks are `None`, plain bytes outside the valid
   fields, `uapart`) and the nested `ubfacts`; at `ArrayLty`/`ConcatLty`/`AsSliceLty` the facts
   of the elements; `True` elsewhere (`SumLty`, `UniqLty`, blocked leaves, …). Keep
   `hole_vsame_nil`'s premise (`SumLty`, `SumAnyLty`, `ShrLty` stay `True`).
   Note: `lbfrepr` of a box: check that `syn_fval` of the box witness depends only on its
   location and the metadata of the pointee (the closers below a box keep `prfn_pmeta`, and
   `pctx_bset` at `POwn` keeps the location).
2. Composition lemma: `lty_vcleaf lt → lty_vknown lt → syn_sized 𝔄 → lty_bfacts lt r fb ⊢
   lbfrepr r fb` (struct: `greg_merge_list` and `frepr_tuple_iff`, as `ffrepr_struct`; union:
   as `uentry_frepr_union`; arrays: as the array cases of `ltype_bown_obs_gen`).
3. `ltype_bown_bfacts` by `lty_ind'` for every place (generalising `ltype_bown_frepr_gen`; the
   tree facts at `bt_bytes (tπ inhabitant)`, the struct padding from `struct_vpad_atb_ok`, the
   union node facts from `union_cnode`).
4. `lty_bfacts_plug_same`/`_bset`/`_noreg` by induction on `K` (add premises as needed: they
   are internal; the callers in `view_pctx_acc_gen` have `PctxSwf`, `prfn_pmeta r' = prfn_pmeta r`,
   `hole_bok`, the region facts of `pctx_hfits_valid`). For `_bset` at a nested union: the
   chunks after `union_merge_at` are `union_fchunks` of the inserted bytes (as `union_vpin_bset`).
5. The union case of `vcleaf_view_gen`: every field with cells by its byte facts and step 2;
   the field without cells as now. Delete `lty_bleaf` (and its manifest entry) and the
   disjunction from `lty_vcl`, `uvcleafs_some`, `vcleaf_view_gen` (4th component),
   and the premise in the uses of `uvcleafs_some` (union_copy_read.v `[by left|…]`,
   cells_share.v `[by right|…]`).
6. Example g: `union V<T> { a: ManuallyDrop<(T, u32)>, b: u32 }`, `&x.a.0` then `&*x` at the
   resolved `&mut` (`UnionLty … +[Some (StructLty … +[ShrBlocked (OfTy ty) β; OfTy u32t]); None]`).
7. Closing (§4.10) and the statement diff.

### 7.3 Way (R) on `cells-row32`

**The recursive byte facts** (ltype.v, before `view_union`): `lty_bfacts lt r F` is a `Fixpoint`:

- `OfTy` (sized): `pbfrepr r F` (`lbfrepr` but `True` at a prophetic refinement `PlaceProph`);
  `ShrBlocked lt' _` (sized): `pbfrepr` if `lty_ofty lt'`, else `lbfrepr`; `OwnPtrLty`: `lbfrepr`.
  `lbfrepr r F` now also says that the masks of `r` are `None`.
- `GStructLty L false lts` (sized fields): `struct_bfacts`: plain padding (`¬ in_field`) and
  `fields_bfacts` (the facts of each field at its slice, offsets `struct_goffsets L false`).
- `UnionLty`: `False` at a constant refinement (`inl`, where the node is not owned); at
  `inr (rc, rs)`: `⌜ubpure UL rc rs F⌝ ∗ ufields_bfacts` — `ubpure`: the shape of the chunks
  (`length rc`, the length of each chunk is that of its slice of `F`), the chunks are the bytes
  of `F` at every position where no valid field has a mask (`uunmasked`, at every `π`), the bytes
  that no valid field covers are plain, `union_msep`, `uapart`; `ufields_bfacts`: the facts of
  every valid field of a sized type at its slice (all fields, also those without cells: the
  bytes written by a plug at the field `i` are disjoint from the ranges of the other valid fields,
  by `union_msep` and the mask of the old hole, `hole_bok`).
- `ArrayLty n lt'` (sized elements): `⌜length (prfn_list r) = n⌝` and the facts of the elements
  at their slices; `ConcatLty l r px` (sized elements): `concat_bfacts` (as `concat_node`, the
  parts at `slice_join (lty_rshape _) (take/drop …)` and `take/drop (k * size) F`);
  `AsSliceLty`: the facts of the slice place at `inr (parray_to_list rs)`.
- `True` elsewhere (`SumLty`, `UniqLty`, blocked leaves, …).

**Extraction** (bown_frepr.v, `ltype_bown_bfacts_gen` by `lty_ind'`): for any refinement `r` and
any `v` (`v → ¬ syn_sized`), at a valid range of the size of the witness, the owned predicate
gives `@[lty_blft lt] &&{↑NllftG; 1}&&> lty_bfacts lt r (bt_bytes (tπ inhabitant))`. The lengths
of the byte trees of struct fields and array elements come from `ltype_bown_len`.

**Composition** (place_res_ops.v, `vcleaf_bfacts_gen` by `lty_vcleaf_comb`): a known
(`lty_vknown`) place of `lty_vcleaf` at `lty_rfn lt y` and bytes `F` of its size: `lty_bfacts ⊢
lbfrepr` (struct: `ffrepr_at` and `ffrepr_at_struct`; union: `uentry_lbfrepr_union` from
`union_frepr_fold`; slices: `sfrepr`, `sfrepr_app`, `sfrepr_elems`, `sfrepr_array`). With
`vcleaf_rfn_fval_gen` (the witness has the fancy value of `y`) it gives `φ j` in the union case of
`vcleaf_view_gen` for every field that may have cells.

**Plugs** (place_res_ops.v): `lty_bfacts_plug_same` (same bytes, same masks, denotation and
metadata of the hole), `lty_bfacts_plug_bset` (the new bytes of the hole in the region; the old
hole has a mask at every byte, the new one none), `lty_bfacts_plug_noreg` (below a pointer), by
induction on `K`.

**Statement diff of `design_docs/interface.md` against `origin/main`** (besides locations and the
header): `uvcleafs_some` loses its premise `syn_nocell 𝔄`, and the union case of `lty_vcl` loses
its conjunct `syn_nocell 𝔅` (premise weakenings only); `lty_bleaf` is deleted (it was only on
the branch). New example `cells_share.share_view_union_struct_generic` (`!assumptions`).

**Closing on this state:** `make clean && make -j16`, `make -j16 vos && make -j16 vok`, `make interface`
(no warnings), `make interface-axioms` (243 theorems: `functional_extensionality_dep`,
`eq_rect_eq`, `classic`), `tools/unused_items.py` 0 items, `closure_check.py` 0 missing. Internal
changes: `hole_bok` takes the old refinement and requires a mask at every byte of the old hole
(the unblock gives it, `PlaceGhost`); `lbfrepr` includes that the masks are `None`;
`ltype_bown_bfacts` takes a valid range.

**Next steps:** none for row 32 (merge of `cells-row32` into `cells` when the user decides).
