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
| S2 (Group A, A1) | not started: the A1 plan of §3 has a gap (§3.1), decision needed |
| S3 (B-a), F-u, O3, O4 | not started (§5) |
| S8 closing | not started |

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

## 5. Next steps (in order)

1. (Done: the state of §4 passes `make -j16 vos && make -j16 vok`.)
2. (Done: O5 `type_store_own_ty_instr`, §4.5; origin/main merged into `cells`.)
3. S2 (A1), §3, after decision A' (§3.1): gcont.v/gmb_cells.v first (registry owns the move rights of zero-sized cells,
   `gcell_at` persistent at size 0), then pcell.v, then bytes_comb.v (`mfp_bytes_frz` without
   hypothesis; delete `syn_nozcell`, `NoZCell`, `syn_nozcell_mcells`, `mfp_bytes_frz_syn`'s
   premise), then the place layer (delete the premises of audit rows 27, 29–31, 33–36 and
   `lty_enozcell`).
4. S3 (B-a): (I-c), (IL-c), node (I-c) in place_union.v with `PctxUExcl K` and the spec of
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
5. F-u (audit §2.3), after S2.
6. O3 (`uapart` option 2), O4 (D14 in `union_fok`).
7. S8 closing (task list in the stage brief).

## 6. S0 target examples (to be added as example files when their stage lands)

- Generic union (S3): `union U<T> { a: ManuallyDrop<T>, b: u32 }`; `u.a = ManuallyDrop::new(t);
  u.b = 5;` (needs (I-c) of `a` before the write, since B-w is skipped), `u.a = …; &mut u.b`, and
  invalidate-then-borrow; field types `[T; u32]` with `T` a type variable.
- Generic struct share (S2): `struct S<T> { a: T, b: u32 }`; `let r = &s.a; let q = &s;` and the
  unfold `&s.a` after `&s`; `Option<T>` shared inside `match &x { Some(ref a) => … }`; slice
  patterns on `[T; n]` and `&[T]`.
- Union share (F-u): `let r = unsafe { &u.value }; let s = &u;` with `u: MaybeUninit<T>`.
- `size_of_val`/`align_of_val` with a generic metadata type: covered by §4.1.
