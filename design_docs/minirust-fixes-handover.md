# MiniRust-conformance fixes: handover (branches `minirust-fixes`, `minirust-fixes-2`)

## Part 2 (branch `minirust-fixes-2`, from `origin/main` at `0683a609`)

### User decisions (2026-12-16)

- B1 → (a)+(b): (a) a safe-pointer `mty` (references and boxes) whose typed load and
  transmute steps run MiniRust's pointer validity check (`check_ptr`: non-null, aligned,
  dereferenceable in a live allocation for the pointee size, inhabited pointee as MiniRust
  requires); and (b) a liveness premise on the read, move, memcpy and call rules that the
  lifetimes of the copied or moved type are alive, with a validity lemma that discharges the
  check of (a). These new premises on printed rules are approved. Once done,
  `typing/examples/dangling_ref_load.v` (the B1 evidence) must no longer type-check: it is
  deleted.
- B2 → (b): the state records the alignment of each allocation, with a persistent alignment
  token; `Free` checks it; `type_new_bytes_instr` gets the premise `Nat.divide a n`
  (approved).
- B4 → `val_cmp` (pointer cases) and `ExposeOp` are stuck on addresses outside `usize` (no
  wrapping of `OffsetOp`); the `PtrOffset` row of `minirust-ops.md` is amended.
- B5 → (a): `PEDeref` carries the alignment of the root pointee, with a check step
  (MiniRust's `Place.aligned`).
- GetDiscr: in-bounds offset check (the load at `OffsetInbOp`), with a contiguity invariant
  in `heap_freeable_rel` that makes the liveness of `[l, l + off)` cheap for the readers.
- Calling convention: after B1, the composite rules of the design below (callee prologue =
  `storage_live` + strong write; caller rule = read + `type_letcall` + write), matching
  MiniRust's argument passing and return, with an example.

Order: B4, GetDiscr, B2, B5, B1, calling convention.

Further user decisions (2026-12-16, second round):
- B2 typing: the alignment argument of the freeable part of a box is static for sized
  pointees (as `own_blk` for the size), to avoid rewriting `ty_vmty_sized` at every frame;
  the value-dependent alignment only for unsized/dyn pointees (`own_al`).
- The box-free fix (`type_delete_own_uninit_instr` and `drop_box_fn` free with
  `box_align_expr lm p`, `AlignOfOp` of the metadata) is confirmed.
- `Nat.divide a n` on `type_storage_live_instr` is confirmed.
- GetDiscr → option (i): extend B2's per-allocation record to (base, size, align) and add a
  persistent witness "l is inside its allocation", carried by `enum_rest_at`/`enum_rest_atb`,
  so that the three rest discriminant readers can prove the in-bounds offset step; no printed
  statement change.
- Batch edits of `.v` files (scripts) are allowed, but only when no make is running.

Further user decisions (2026-12-16, third round):
- Approved: fix the alignment in the printed drop programs, `drop_boxes` and the unsized root
  drops (behind `type_drop_oplace_fat_instr`, `type_drop_oplace_fat_deep_instr`): an
  `align_expr 𝔄 e` (`#(syn_align 𝔄)` for a sized pointee, otherwise `AlignOfOp` of the loaded
  metadata), a `root_align_expr`, and `wp_align_of_pm`.
- GetDiscr → option (i'): the heap points-to `↦b` and the cell bytes carry a persistent
  witness `loc_in_alloc l` (the location is in its allocation), so that every discriminant
  reader (owned, frozen, rest) can prove the in-bounds offset step; no printed statement
  change expected.
- B5 confirmed: `PEDeref` carries a layout strategy and checks the root alignment with
  `AlignOfOp` of the metadata (MiniRust's deref alignment), static for sized pointees.

User decision (2026-12-17):
- Zero-sized discriminator reads → option (a): `discr_uniform_pbb` (printed) requires
  `0 < int_size it` for every read of a discriminator (MiniRust's `IntType` well-formedness;
  approved definition change). If it forces a typing-rule premise, stop and report.

User decisions (2026-12-17, second round):
- B5 uses the closer MiniRust encoding: place evaluation returns `(ptr, aligned)`, with
  `aligned` computed at each `PEDeref` (`AlignOfOp` of the metadata for a `dyn` pointee,
  static for a sized one), kept by the projections, checked by `Load`, `Store` and
  `GetDiscr` (stuck if false) and ignored by address-of (MiniRust's `Place.aligned`). No
  "check the last dereference" flag on `pe_addr`, `pe_ptr`, `pe_wp` (this replaces the flag
  design of the analysis below).
- The alignment and vtable fact for dereferences is a separate internal fact (option (ii) of
  the analysis below: next to `ty_vvalid` and `oroot_ok`, not a strengthening of them); no
  printed change.
- B5, B1 and the calling convention move to a follow-up branch (this branch closes with B4,
  B2 and GetDiscr), staged, each stage built and committed:
  1. the internal alignment and vtable fact of references, boxes and the place pointer nodes;
  2. B1 (b): the liveness premises on the read, move, memcpy and call rules;
  3. B5 with the closer encoding above;
  4. B1 (a): the pointer check (safe-pointer `mty`), the type law and the validity lemma;
     then delete `typing/examples/dangling_ref_load.v`;
  5. the calling convention.

### Status (part 2)

| Item | Status |
|---|---|
| B4 | done (see below) |
| GetDiscr | done (see "GetDiscr (i'): done" below) |
| B5, B1, calling convention | not in this branch: moved to a follow-up branch, staged as in the user decisions of 2026-12-17 (second round); scope analysis below ("B5 and B1: what the proofs need") |
| B2 | done (see below), with the alignment fix of the drop programs (third round, 1.) |

### B5 and B1: what the proofs need (analysis, nothing implemented)

B5 (`PEDeref` with a layout strategy and an alignment check) and B1 (a) (the safe-pointer
`mty`) both need the typing to know, at every dereference of a place and at every typed load
of a reference or a box, facts about the referent that today exist only inside its guarded
or borrowed bytes.

Programs (B5), the natural form:
- `PEDeref (k: meta_kind) (ols: option lay_strategy) (q: place_expr)`; `PEAt e` gets `None`
  (no check: the root is a local, MiniRust's `Local` place is `aligned: true`), the pointer
  steps of `pctx_place` get `Some (lm_strategy (syn_meta 𝔄'))`. The check is
  `assume (aligned (ptr_addr k "f") al)` with `al` = `#al` for `LSSized _ al`, otherwise
  `UnOp (AlignOfOp ls) (Proj 1 "f")` (a new pure `bin_op` for "aligned", or `ExposeOp` and
  `IRem`).
- MiniRust checks `Place.aligned` only at accesses: `AddrOf` of a misaligned place is
  defined. So `pe_ptr` must not check its last dereference, but its inner loads must check
  theirs; since `pe_ptr (PEField off MKThin q) = pe_addr q +ₗ off`, the two programs need a
  flag "check the last dereference" (`pe_addr`: true, `pe_ptr`: false at the top, true for
  the inner places that are loaded), and `pe_wp` the same flag for the obligation.

Proofs (B5): `pe_wp` at `PEDeref k (Some ls) q` (with the flag) must show
`loc_aligned l al` for the referent `l` and, for `ls_dyn ls`, own the vtable points-to
(`AlignOfOp LSDyn` reads the vtable, `wp_vt_align`). The invariants of the place pointer
steps (`pctx_ptrs`, `pctx_bptrs`, `pctx_vbptrs`, the guards of `place_pshr.v`) give today:
- `POwn`: the alignment only for an unsized pointee (`oroot_ok`); the vtable only inside
  `▷^m oroot_fr` (not in `pctx_ptrs`);
- `PUniq`: the alignment only if the referent is not the hole (`pctx_holeb K = false →
  loc_aligned …`, from the compound facts `cpd_meta`); no vtable;
- `PShr`, `PResUniq`: neither.
The alignment of the referent of `&shr`, `&uniq` is only in its guarded bytes
(`vbytes_grd`, `vbytes_shr`, inside `uniq_body`), and the vtables of a `&dyn`/`&mut dyn`
referent only in the referent's ownership (`syn_vts` of a pointer is empty). So B5 needs a
new persistent fact "the referent is aligned to `mty_align (ty_vmty ty x)` and the vtables of
the metadata are owned" in the ownership, persistent and sharing predicates of `shr_ty`,
`uniq_ty`, `own_ty`, in the place nodes (`own_node`/`oroot_ok`, `uniq_node`, the shared and
resolved views) and in the four `pctx_*ptrs` invariants, proved at every place that creates
these (borrows and reborrows of places, unsizing, the raw-pointer conversions of `pptr.v`,
`rptr.v`, `gsp_*`, `gmb_*`, `pcell*`, allocation of boxes, the retypings of `pctx_retype.v`),
and used by every `pe_wp` proof at a dereference (183 uses of `pe_wp` in 10 files;
`ty_vvalid` has 310 uses, `oroot_ok` 150). Two forms: strengthen the printed `ty_vvalid` and
`oroot_ok` (definition changes; the spec of `typed_pptr_borrow_mut_slice` mentions
`ty_vvalid`, so its precondition would get stronger unless restated), or a parallel internal
fact next to them (no printed change).

B1 (a) needs, for the generic read, move and memcpy rules (`Load (ty_mty ty)` for any `ty`),
that the safe pointers inside any value of any type pass `check_ptr` in the current heap when
the lifetimes of the type are alive: a new law of every type (a field of the type record, or
a class), proved for every type (the reference types from their guards and the new
alignment fact; the other types structurally), plus the premise (b) on the rules. The
alignment part is the fact of B5.

Staging: superseded by the user decisions of 2026-12-17 (second round) above (B1 (b) before
B5; B5 with the `(ptr, aligned)` encoding instead of the flag on `pe_addr`/`pe_ptr`/`pe_wp`;
the internal fact, option (ii)).

### Next steps (follow-up branch, from `origin/main` after this branch is merged)

1. The internal persistent alignment and vtable fact of references, boxes and the place
   pointer nodes (no printed change).
2. B1 (b): liveness premises (`lctx_lft_alive E L (ty_lft ty)`) on the read, move, memcpy and
   call rules (approved premises).
3. B5: place evaluation returns `(ptr, aligned)`; `aligned` computed at `PEDeref`, kept by
   projections, checked by `Load`/`Store`/`GetDiscr`, ignored by address-of.
4. B1 (a): the safe-pointer `mty` with `check_ptr` at typed loads and transmutes, the type law
   and the validity lemma; delete `typing/examples/dangling_ref_load.v`.
5. The calling convention (design below).

### B2 (done)

- `lang/lang.v`: `state` gets `st_align : gmap block nat` (never shrunk); `alloc_ok` requires
  `st_align !! l.1 = None` (a block is allocated once), `fresh_block` avoids `dom st_align`
  (`fresh_block_align`); `AllocS` records `<[l.1 := Z.to_nat a]>`; `FreeS` checks
  `st_align !! l.1 = Some (Z.to_nat a)` (replacing `loc_aligned l a`).
- `lang/heap.v`: ghost map `heap_align_name` in `heap_ctx`, persistent token
  `alloc_align l a`, `heap_align_lookup`; `heap_alloc_bytes` returns the token.
  `lang/lifting.v`: `wp_alloc_bytes` returns `alloc_align l (Z.to_nat a)`, `wp_free_bytes`
  takes it. `lang/adequacy.v`, `typing/soundness.v`, `lang/lib/new_delete.v`, `storage.v`,
  `spawn.v`: adapted. `lang/minirust.v`: `uninit_align_divide`.
- `typing/freeable_util.v`: `freeable_sz n sz al l` carries `alloc_align l al` (non-empty
  case). `typing/own.v`: `own_al ty x` (static `ty_align ty` for a sized pointee, `mty_align
  (ty_vmty ty x)` otherwise; `own_al_vmty`, `own_al_nodyn`, …) is the alignment of the
  freeable part of `own_ty`; `typing/ltype.v`: `syn_malign 𝔄 pm` likewise in `oroot_fr`,
  `oroot_frm`; the retypings keep it (`oroot_okm_retype_sized`, `pctx_root_layout`,
  `syn_malign_ulm`).
- Printed: `type_new_bytes_instr`, `type_new_bytes`, `type_storage_live_instr` get
  `Nat.divide a n` (approved). Language fixes in printed programs (approved):
  `type_delete_own_uninit_instr`, `drop_box_fn` free with `box_align_expr lm p`;
  `drop_boxes` frees the pointee of a box at `align_expr 𝔄 e` (`#(syn_align 𝔄)` for a sized
  pointee, `AlignOfOp` of the loaded metadata otherwise), the unsized root drops
  (`type_drop_oplace_fat_instr`, `type_drop_oplace_fat_deep_instr`) at `root_align_expr 𝔄 p`
  (`AlignOfOp` of the metadata of the root pointer); `wp_align_of_pm` (`typing/lpath.v`).
  For slices and structs with a slice tail the value is the static alignment, so only trait
  objects change behaviour. The examples of `typing/examples/box_free.v` are updated.

### GetDiscr (i'): done

- Option (a) for zero-sized reads: `discr_uniform_pbb` (`lang/minirust.v`, printed) requires
  `0 < int_size it` for every read (`discr_uniform_pb_branch` has the extra conjunct,
  `discr_uniform_pb_reads_pos`); the tagged and null-niche layouts satisfy it. No typing rule
  changed.
- `discr_expr` (`lang/lang.v`, printed) loads each branch at
  `BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt off))`.
- `lang/lifting.v`: `heap_ctx_offset_inb` (from `loc_in_alloc l` and non-empty bytes at
  `l +ₗ off`), `wp_offset_inb_bytes`, `wp_offset_inb_guarded` (one opening of the guard).
- `lang/proofmode.v`: the generic readers take the loads at the in-bounds offset;
  `discr_reads_pos` (`discr_reads_pos_enum` from `mty_wf`); `wp_load_na_inb`,
  `wp_load_na_inb_guarded` (`£(3 * d)`: the offset step and the guarded load);
  `wp_get_discr` gets the premise `loc_in_alloc l`, `wp_get_discr_guarded` the premise
  `loc_in_alloc l` and `£(3 * dg * n)`, `wp_get_discr_frozen` `loc_in_alloc l`;
  `wp_discr_expr_frozen` takes `discr_reads_pos d` and its accessor gives `loc_in_alloc l`
  for a read of positive size; it pays the offset step with a second
  `wp_persistent_time_receipt`. `lang/minirust_tests.v`: the witness from the points-to.
- Backends (`typing/bytes_backend.v`): a byte at a backend `γ :: bk` and a stored slot
  (`bkslot … (Some n)`) carry `loc_in_alloc` of their location, so that every byte gives the
  witness at every backend (`bkb_in_alloc`, `bkfbytes_in_alloc`); this is needed because the
  rest of an enum at a backend is made from the bytes of the whole enum by an equivalence
  (`bkfrz_sum`, `ofty_sum_bown`), without a step.
- The rest of an enum (`enum_rest_at`, `enum_rest_atb`, `enum_rest`) carries
  `enum_wit EL 𝔅l l := ⌜enum_size EL 𝔅l ≠ 0⌝ → loc_in_alloc l` (`typing/bytes_exact.v`:
  `enum_wit_bkfbytes`, `enum_wit_gfbytes`, `enum_wit_read`, `enum_rest_at_wit`;
  `typing/place_sum_any.v`: `enum_rest_atb_wit`); `wp_get_discr_rest` gets the premise
  `enum_wit EL 𝔄l l`. The readers of fancy bytes take the witness from the bytes read
  (`gfbytes_read_wit`).
- No printed typing rule changed.

### GetDiscr (i'): implementation plan (history)

State: step 1 done (see the commit "GetDiscr step 1"): the allocation map. `heap_align_name`
now maps a block to `(alignment, base address)`; the existential of `heap_ctx` is the pair
`hF` of the freeable map `hF.1` and this map `hF.2` (so the rebuilds of `heap_ctx` in
`lang/lifting.v` are unchanged), with `heap_allocs_ok σ hF.2` in `heap_freeable_rel`
(`(λ p, p.1) <$> hF.2 = st_align`; a live byte of a block is at or after its base, and the base
byte of a block with a live byte is live). `alloc_align l a := ∃ z, l.1 ↪□ (a, z)`;
`loc_in_alloc l := ∃ a z, l.1 ↪□ (a, z) ∗ ⌜z ≤ l.2⌝` (persistent, `loc_in_alloc_shift`);
`heap_ctx_offset_alive` (from `loc_in_alloc l` and a byte at `l +ₗ n`, `0 ≤ n`, the bytes of
`[l, l + n]` are live: the premise of the step of `OffsetInbOp`). `heap_alloc_bytes` makes the
entry `(al, l.2)`.

Step 2 done (commit "GetDiscr step 2"): `l ↦b bs := heap_mapsto_stw (RSt 0) l bs`, where
`heap_mapsto_stw st l bs := heap_mapsto_st_vec st l bs ∗ heap_wit l bs` and `heap_wit l bs` is
`loc_in_alloc l` for `bs ≠ []` (`heap_wit_app`, `heap_wit_length`, `heap_wit_shift`); the
read/write protocols of `bytes_ctx` (`bytes_ctx_read_begin`/`_end`, `_write_begin`/`_end`,
`_lookup_1`) work on `heap_mapsto_stw`, so the intermediate states keep the witness;
`heap_mapsto_bytes_stw` (renamed from `heap_mapsto_bytes_st_vec`),
`heap_mapsto_bytes_in_alloc`; `heap_alloc_bytes` makes the witness from the new entry of the
allocation map. Cells: `gfb l (inl _) := loc_in_alloc l` (`typing/gcont.v`;
`gfbytes_cells` now needs `cs ≠ []` and gives `loc_in_alloc l`, `gfbytes_in_alloc`,
`gfb_in_alloc`); `gcell_wit m l` (the witness for a cell of nonzero size) is an argument of
`gcont_cell` and a result of `gcont_cell_inv`, `gcont_wit` (`typing/gmb_cells.v`);
`vbytes_own_pcell_gca` is `vbytes_own ∗-∗ gmb_a γ l ∗ loc_in_alloc l` (`typing/pcell.v`). No
printed statement changed.

### Zero-sized reads (decided 2026-12-17: option (a))

VerusBelt's `IntType` allows `int_size it = 0`, and the well-formedness of a discriminator
(`discr_uniform_pbb`, printed) only requires `off + int_size it ≤ sz` for each read; a tagger
entry may also be zero-sized (`tagger_wf` with `int_in_range` at modulus 1). MiniRust has no
such reads: `IntType::check_wf` requires a power-of-two size (at least one byte,
`spec/lang/well-formed.md`). For a zero-sized read at `off > 0`, the step of
`BinOp OffsetInbOp #l #off` needs `[l, l + off)` live, but the reader may own no live byte at
or after `l + off - 1`: e.g. an enum whose bytes before `off` are all cell bytes (only a
witness, no liveness) or a blocked payload (the rest readers). With a read of positive size
the read byte at `l + off` is a plain byte held by the reader, so `loc_in_alloc l` and
`heap_ctx_offset_alive` give the liveness, for every reader. Options:
- (a) language fix: `0 < int_size it` for every read of a discriminator in
  `discr_uniform_pbb` (MiniRust's `IntType` well-formedness; printed definition change, no
  typing rule change expected: `enum_lay` falls back to the tagged layout, whose tag has a
  positive size).
- (b) program variant: `discr_expr` loads a zero-sized read at `l +ₗ off` without the
  in-bounds check (a deviation only for integer types MiniRust rejects).
Then the remaining steps (plan below) are mechanical: `discr_expr` at `OffsetInbOp`,
`wp_offset_inb` with `heap_ctx_offset_alive`, the generic readers of `lang/proofmode.v` with
the loads at `OffsetInbOp` and a premise `loc_in_alloc l` (for a non-empty enum) on
`wp_get_discr`/`wp_get_discr_guarded` (the frozen readers can pay the extra step with a second
use of the time receipt, `wp_persistent_time_receipt`), and `enum_rest_at`/`enum_rest_atb`
carrying the witness.

- `lang/heap.v`: a persistent ghost map `heap_base_name : block → Z` (the base address of
  each allocation), its authority in `heap_ctx` next to that of `heap_align_name`, keyed by
  the existential of `heap_ctx` (the freeable map and the base map together, so that the
  rebuilds of `heap_ctx` in `lang/lifting.v` are unchanged), with the pure invariant: every
  live byte of a block is at or after its base, and if a block has a live byte its base byte
  is live (with the contiguity `mem_blocks_ok`, a live byte at `l + off` then makes
  `[base, l + off]` live). `loc_in_alloc l := ∃ z, l.1 ↪□ z ∗ ⌜z ≤ l.2⌝` (persistent, and
  monotone: `loc_in_alloc l → 0 ≤ i → loc_in_alloc (l +ₗ i)`). `l ↦b bs` becomes the bytes
  plus `loc_in_alloc l` when `bs ≠ []` (the split/combine laws keep it by monotonicity);
  `heap_alloc_bytes` makes the base entry.
- `lang/lang.v`: `discr_expr` loads each branch at `BinOp OffsetInbOp #l #off`
  (language fix, approved in the first round).
- `lang/lifting.v`: `wp_offset_inb` (the step of `OffsetInbOp` from `loc_in_alloc l` and a
  byte at `l + off`), owned and guarded variants of the load at an in-bounds offset.
- `lang/proofmode.v`: the generic readers (`wp_discr_expr_gen`, `_rel`, `_frozen`, …) take
  the loads at `OffsetInbOp`; `wp_get_discr`, `wp_get_discr_guarded` get `loc_in_alloc l`
  (and the guarded one one more opening per read). Callers: `typing/bytes_layout.v`,
  `place_sum.v`, `place_sum_any.v`, `place_res_case.v`, `view_discr.v`,
  `lang/minirust_tests.v`.
- Fancy bytes: `gfb l (inl _) := loc_in_alloc l` (`typing/gcont.v`), so that the bytes of
  an enum give `loc_in_alloc l` whatever its first byte; `enum_rest_at`/`enum_rest_atb`
  carry it for the rest readers.

### GetDiscr (history: option (i) did not cover the readers of fancy bytes)

User decision (2026-12-16): option (i) below. Finding when starting it (nothing implemented):
option (i) relies on "the owned and frozen readers have all the bytes of the enum", which
does not hold for fancy bytes. `gfbytes l fbs` (`typing/gcont.v`) owns a points-to only for
the plain bytes: `gfb l (inl _) = True` for a byte of a cell (its bytes are with the cell's
permission). The readers `wp_get_discr_fbytes`, `wp_discr_expr_fbytes_frozen`
(`typing/bytes_layout.v`), `wp_get_discr_bkfbytes`/`wp_get_discr_frz` (`typing/place_sum.v`),
`wp_get_discr_cbytes` (`typing/ltype.v`), and the readers of `place_deep.v`/`place_res.v` read
fancy bytes. For an enum whose bytes before a read offset are all cell bytes (a payload at
offset 0 that contains a cell, read after it, e.g. a tag after a `PCell` payload), no owned
plain byte is at or before `l`, so neither the contiguity (`mem_blocks_ok`) nor a witness
built from the bytes of the enum shows that `[l, l + off)` is live; the persistent witness
`loc_in_alloc l` would have to come from elsewhere for these readers too. Also, a witness can
only be read from `heap_ctx` (the state interpretation), i.e. inside a step, while
`enum_rest_at` is made by ghost updates (place unfolding), so (i) needs the witness to be
carried by the points-to itself or by the resources it is made from.

Possible ways forward (design decision needed):
- (i') carry the witness in the heap points-to: `l ↦b [b]` also gives `loc_in_alloc l`
  (made at `Alloc`, kept by the split/combine laws of `lang/heap.v`), and give the fancy byte
  of a cell a witness too (`gfb l (inl _) := loc_in_alloc l`, made where a cell is created
  from plain bytes, `PCellFromOwn`, and kept by the fancy-bytes laws); then every reader of a
  non-empty enum has the witness for `l`, and `enum_rest_at` carries it. Larger than (i):
  `lang/heap.v` and the fancy-bytes layer (`gcont.v`, `bytes_*`), no printed statement change
  expected.
- (ii) or (iii) of the list below.

The step `OffsetInbOp #l #off` needs `[l, l + off)` live when the branch is read. With the
contiguity of blocks (`mem_blocks_ok`), a reader needs a live byte at an address `≤ l` of the
block of `l` besides the bytes it reads. The owned and frozen readers have all the bytes of
the enum (`wp_get_discr_fbytes`, `wp_get_discr_bkfbytes`, `wp_discr_expr_fbytes_frozen`,
`wp_get_discr_frz`, the shared views), so they are fine. The **rest readers** are not:
`wp_get_discr_rest` (`typing/place_sum_any.v`), `wp_discr_expr_rest_grd`
(`typing/place_res_case.v`) and `wp_discr_expr_rest_view` (`typing/view_discr.v`) own (through
a guard) only the bytes `b1` before the payload and `b2` after it, and `discr_rest` (printed,
premise of `sumany_discr`, `type_case_vplace_res_view_sumany`, …) allows a read after the
payload. If the payload is at offset 0 (`enum_off EL 𝔄l j = 0`, so `b1 = []`), not empty, and
blocked (a borrowed payload owns no bytes), no resource shows that the byte at `l` is live, so
the offset step cannot be proved (it is live, but the bytes are with the lender). Options:

- (i) a persistent allocation witness: extend the record of B2 to the range of each allocation
  (`st_align` becomes `(base, size, align)`), with the invariant that a block is live on
  exactly its range or not at all; from any live byte at `l` one gets a persistent
  `loc_in_alloc l` (`l` is at or after the base of its allocation), which `enum_rest_at` /
  `enum_rest_atb` carry (they are made from the bytes of a whole enum, where the byte at `l`
  is owned when the enum is not zero-sized). Then a read of `b2` plus the witness gives the
  liveness of `[l, l + off)`. No printed statement changes; the work is in the 13 files that
  make or use `enum_rest_at`.
- (ii) a premise in `discr_rest` (printed): no read after a non-empty payload at offset 0.
  Smaller, but a spec change; tagged layouts are not affected.
- (iii) keep the documented deviation (no in-bounds check in `discr_expr`).

### B4 (done)

`lang/minirust_ops.v`: `addr_cmp l1 l2` compares the addresses of two pointers and is `None`
(stuck) unless both are in the range of `usize`; `val_cmp` uses it for thin pointers and for
the addresses of wide pointers, `meta_cmp` for vtable pointers; `un_op_eval ExposeOp` is
`None` on an address out of range. `lang/heap.v`: `heap_freeable_rel` gets `mem_blocks_ok`
(every allocated byte is at a valid address, and the bytes of a block are contiguous; the
second half is the contiguity invariant for GetDiscr), `heap_ctx_ptr_valid`; `wp_eq_loc` gets
the validity of its pointers from their bytes. The pure steps of pointer comparisons
(`pure_ptr_ord`, `pure_ptr_eq`, `pure_ptr_ne`, `pure_wptr_ord`) need valid pointers
(`ptr_valid`, which `ptr_ty`/`rptr_ty` values are); the typing rules are unchanged.


Branch `minirust-fixes`, from `origin/main` at `940c8a28`. The items are those of
`design_docs/minirust-audit.md` (B1–B5 and the D-new items). Paths `lang/…`, `typing/…` are
relative to `src/lambda_verus/`.

## Status per item

| Item | Status |
|---|---|
| B1 (validity of safe pointers) | **confirmed**: `typing/examples/dangling_ref_load.v` types a program that copies a `&shr{κ} i32` out of a box after `κ` has ended and the referent has been freed. The fix needs a decision (options below). |
| `array_repeat` citation | done |
| GetDiscr in-bounds offsets | not done: needs a proof refactor of the discriminant readers (design below) |
| B3 (`isize::MAX` allocation sizes) | done |
| B4 (wrapping in `BinOpOffset`) | not done: wrapping changes the result of every field projection (design and alternative below) |
| `IntWithOverflow` result type | done |
| `TransmuteOp` premise | done |
| B5 (place alignment at the deref) | not done: needs a design choice (options below) |
| B2 (`Free` alignment) | not done: needs a design choice (options below) |
| `storage_live` / `storage_dead` | done: `lang/lib/storage.v`, `typing/storage.v`, example `typing/examples/storage.v` |
| MiniRust calling convention | not done (design below) |
| Docs | done: `minirust-ops.md` (fixes, remaining deviations), interface section "Translation to MiniRust" (manifest) |

## B1: the derivation

`dangling_ref_load_type` (`typing/examples/dangling_ref_load.v`, built, no axioms beyond the
accepted ones): `x: Box<i32>` is shared at a fresh `κ` (`type_share_place_instr`), the reference
is written into `b: Box<&'a i32>` (`type_write_place_instr`, strong update), `κ` ends
(`type_endlft`, unblocking `x`; the leaf `OfTy (&shr{κ} i32)` of `b` stays), `x` is freed
(`type_drop_oplace_instr`), and `*b` is copied (`type_read_place_instr` with
`lty_rleaf_ofty`: `κs = static`, so only the path to the box must be alive). The copy is
`Load MPtr`, which VerusBelt defines (`decode_ptr`: non-null only). In MiniRust the typed load
at `&i32` runs `check_ptr`, and the allocation is dead: UB.

### Options for the fix (decision needed)

- (a) **Semantics: a safe-pointer `mty`.** A constructor (e.g. `MRef (ls: lay_strategy)`, or a
  flag on `MPtr`) whose load (`LoadNa2S`, `LoadScS`), `TransmuteOp` and place `Deref` run
  MiniRust's `check_ptr`: dereferenceable in `σ` for the pointee size, aligned, inhabited, size
  `≤ isize::MAX`. `decode_value` is state-independent, so the check is a new state premise of the
  load steps. Printed statements: `mty`, `val_wf`, `head_step` (load steps), `un_op_eval`
  (transmute), `ty_mty` of `&shr`, `&uniq`, `own_ty`; and, as a consequence, the read, move and
  memcpy rules of every type that contains a reference need its lifetimes alive (moves too:
  a move is a typed load). Raw pointers stay `MPtr` (and could then be nullable).
- (b) **Typing: liveness premise plus a validity lemma.** The semantics stays. The read, move
  and memcpy rules (and the value uses whose MiniRust image is a load: arguments of calls,
  `let` copies) get the premise that the lifetimes of the copied type are alive
  (`lctx_lft_alive E L (ty_lft ty)`, Rust's liveness), and a lemma states that a value of a type
  with live lifetimes satisfies `check_ptr` in the current heap. Printed statements: the premise
  on `type_read_place_instr`, `type_move_place_instr`, the memcpy rules, `type_letcall*`; the new
  lemma. The soundness argument w.r.t. MiniRust is then the lemma plus the translation
  (interface "Translation to MiniRust").
- (c) **Variant of (b) through `lty_rleaf`:** `lty_rleaf_ofty ty : lty_rleaf (OfTy ty) ty
  (ty_lft ty)` instead of `static`; the existing premise `lctx_lft_alive E L (pctx_lft K ⊓ κs)`
  of the read rules then covers copies, without a new premise on them. Moves and value uses
  still need (b)'s premise.

## Not done items: designs

### GetDiscr in-bounds offsets

MiniRust reads each discriminator branch through `ptr_offset_inbounds(place.ptr, offset)`
(`spec/lang/step/expressions.md`, `GetDiscriminant`). The faithful fix is to load at
`BinOp OffsetInbOp #l #off` in `discr_expr`, so that only the branches on the path are checked.
The step of `OffsetInbOp` needs `signed_deref (loc_alive σ) l off`, i.e. the bytes `[l, l+off)`
live at that step. Every reader of a discriminant must then show it: `wp_get_discr`,
`wp_get_discr_guarded`, `wp_discr_expr_frozen` (`lang/proofmode.v`), the readers of
`typing/bytes_layout.v`, `place_sum.v`, `place_sum_any.v`, `ltype.v`, `place_pshr.v` (shared
views) and `place_deep.v`/`place_res.v`. The owned readers have the bytes; the guarded and
frozen ones must open their guard for the extra atomic step. A cheaper argument for all of them:
add the contiguity of blocks to `heap_freeable_rel` (the freeable map of a block is
`inter a n`, true since only `AllocS`/`FreeS` change it); then `l` and `l + off` live imply
`[l, l + off]` live, and each reader needs only the byte at `l` besides the read bytes. Printed
statements: `discr_expr` (language-semantics fix); no typing rule changes expected.

### B4: wrapping in `BinOpOffset`

`BinOpOffset` returning `(l.1, int_wrap usize (l.2 + z))` changes `pure_offset`, which every
field and slice projection uses (`pe_wp` of `typing/place_expr.v`, `PEField`: the continuation
receives `l +ₗ off`; about 130 uses of `pe_wp` in `pctx_acc.v`, `place_pshr.v`, `pctx_tree.v`,
`place_fat.v`, …, plus `place_resolve.v`, `lpath.v`, `slice.v`). Each would need the validity of
`l +ₗ off` (`0 ≤ l.2 + off < 2^64`) to rewrite the wrapped address back. Alternative (also
suggested in the audit, much smaller): keep `+ₗ` unwrapped and make `val_cmp` (pointer cases)
and `ExposeOp` stuck on an address out of range (`ptr_valid`); VerusBelt is then more UB than
MiniRust for such pointers, and the deviation row in `minirust-ops.md` is exact. The typed
comparison and expose rules take `ptr_ty`/`rptr_ty` values, which are valid (`val_wf MPtr`).

### B5: place alignment at the deref

MiniRust's `Place.aligned` is decided at `Deref` from the alignment of the root pointee type and
checked at every access of the place or of a projection (accesses are at alignment 1). Options:
(a) give `PEDeref` the root alignment (`PEDeref k al q`) and an alignment check step
(`assume (aligned …)`-like) in `pe_addr`; all `pe_*` proofs and the typing of the deref get the
alignment of the root, which the ownership of references and boxes gives (raw-pointer
permissions need it as a premise); (b) document the translation: a VerusBelt field access is
MiniRust's raw pointer arithmetic (`+ₗ`) followed by a `Deref` at the field type, which has
exactly VerusBelt's per-access alignment check (and the documented `+ₗ` instead of
`ptr_offset_inbounds`). (b) changes no statement.

### B2: `Free` checks the allocation's alignment

The only typed counterexample found comes from `uninit_align n a = 1` when `a ∤ n`
(`type_new_bytes_instr`); the strong-update and subtyping rules keep the alignment
(`pctx_wty_retype`: `ty_align ty' = syn_align 𝔅`; `syn_bincl`). Options: (a) record the
alignment of each block in the state, check it in `FreeS`, and carry it in the freeable
permission (`†{q}l…n` gets an alignment; 364 occurrences) and in `own_ty`; (b) record it in the
state and give a persistent ghost token `l` allocated at `a` at allocation, which the box
ownership carries with `a = ty_align ty`; `type_new_bytes_instr` gets the natural premise
`Nat.divide a n` (then `ty_align (↯{a} n) = a`). Both change `head_step` (`FreeS`, `AllocS`) and
the state.

### MiniRust calling convention

Not done. It can be a composite rule over the primitive call; the plan:

- Callee prologue (MiniRust's `create_frame`): `let: x := storage_live n a in x <-{m} arg;; e`
  for each argument (the store at the caller type resets padding), and the return local
  `storage_live` of the return type. A rule `type_arg_local`: from `arg ◁ᵥ ty` to
  `x ◁ₗown{n} OfTy ty` (`type_storage_live_instr`, `tctx_own_to_oplace`, the strong write
  `pctx_wty_strong` from `↯{a} n`; it needs `syn_kind` of `ty` equal to that of `uninitₛ`, which
  holds for the sized kinds).
- Caller side (`eval_argument`, `Call`, return): `let: a := !ᶜ{m} p in letcall: r := f [a] in
  dst <-{m'} r` composed from `type_read_place_instr` (or the move rule), `type_letcall` and
  `type_write_place_instr`; the deinitialization of the return place
  (`prepare_for_inplace_passing`) is unobservable, since the callee cannot reach the return
  place (no `InPlace` arguments in VerusBelt).
- Semantically, for typed values the convention is the identity on values
  (`decode_encode_value`: a stored and reloaded well-formed value is unchanged), so `BetaS`'s
  substitution is the MiniRust behaviour; the composite rule makes the loads and stores
  explicit. Its statement should wait for the B1 decision, since the argument loads are the
  loads that B1 is about.

## Interface statement changes (vs `origin/main`)

Language-semantics fixes (approved):
- `head_step`: `AllocS`, `AllocOomS` gain `int_in_range isize n`.
- `un_op_eval`: `TransmuteOp m1 m2` also requires `decode_value m1 (encode_value m1 v) = Some v`.
- New definitions: `int_ovf_layout`; `storage_live`, `storage_dead` (translation section).

New natural premises from approved fixes:
- `type_new_bytes_instr` (and `type_new_bytes`): `int_in_range isize n`.
- `spawn_type`: `int_in_range isize (Z.of_nat (mty_align (syn_mty 𝔅) + mty_size (syn_mty 𝔅)))`
  (the allocation of the join handle).
- `type_int_ovf_instr`: the layout parameter `Ls` is replaced by `int_ovf_layout it` (a
  specialization required by the fix of the result type).

New rules: `type_storage_live_instr`, `type_storage_dead_instr`; example
`lrust.typing.examples.storage.local_int_type`.

Part 2 (branch `minirust-fixes-2`, regenerated at the closing; final statement diff of
`design_docs/interface.md` vs `origin/main`, locations and line links ignored):
- `head_step`, `AllocS`: the new state records the alignment of the block,
  `<[l.1 := Z.to_nat a]> σ.(st_align)` — language fix (approved, B2).
- `head_step`, `FreeS`: `loc_aligned l (Z.to_nat a)` replaced by
  `σ.(st_align) !! l.1 = Some (Z.to_nat a)`, and its comment — language fix (approved, B2).
- `head_step`, the other steps that build a `State` (lock, unlock, the `Load`/`Store`/memcpy
  steps, CAS, `FnAlloc`, `VtAlloc`): the new field `σ.(st_align)` passed through — language
  fix (approved, B2; no behaviour change).
- `state`: new field `st_align : gmap block nat`; `σ_map` passes it through — language fix
  (approved, B2).
- `alloc_ok`: new conjunct `σ.(st_align) !! l.1 = None` — language fix (approved, B2).
- `lrust_adequacy`, `type_soundness`, `type_soundness_closed`, `type_soundness_machine`,
  `type_soundness_machine_closed`: the initial state `State ∅ false ∅ ∅` (the new field) —
  language fix (approved, B2; no change of meaning).
- New entry `addr_cmp` (comparison of two addresses, `None` outside `usize`); `meta_cmp`
  and `val_cmp` compare pointer addresses with it — language fix (approved, B4).
- `un_op_eval`, `ExposeOp`: stuck outside `usize` — language fix (approved, B4).
- `discr_expr`: each branch loads at `BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt off))`
  instead of `l +ₗ off` — approved program change (GetDiscr).
- `discr_uniform_pbb`: new conjunct `0 < int_size it` for every branch — approved definition
  change (GetDiscr, option (a)).
- `type_new_bytes_instr`, `type_storage_live_instr`: new premise `Nat.divide a n` — approved
  premise (B2).
- `type_drop_oplace_fat_instr`, `type_drop_oplace_fat_deep_instr`: free with
  `root_align_expr 𝔄 p` instead of `#(lty_align lt)` — approved program change (B2, third
  round); new entry `root_align_expr` — approved definition change (its definition).
- `drop_boxes`: free with `align_expr 𝔄' e` instead of `#(lty_align lt')` — approved program
  change; new entry `align_expr` — approved definition change (its definition).
- `type_delete_own_uninit_instr`, `drop_box_fn`: free with `box_align_expr lm p` instead of
  `#(lm_align (`lm))` — approved program change; new entry `box_align_expr` — approved
  definition change (its notation).
- The four new entries (`addr_cmp`, `align_expr`, `box_align_expr`, `root_align_expr`) were
  added to the manifest at the closing (closure check). New rules: none.

Weakenings: none.

Not in the interface: `dangling_ref_load_type` (the B1 counterexample; it should stop typing
once B1 is fixed); `wp_alloc_bytes`, `wp_new`, `wp_own_ty_new`, `spawn_spec` (premise
`int_in_range isize`), `transmute_eval`, `int_in_range_isize_small`, `wp_storage_live`,
`wp_storage_dead`.

## Checks (closing)

Part 2 (`minirust-fixes-2`, 2026-12-17, at `58e097d9` plus the closing commit): `origin/main`
already merged (no move). `make clean && make -j16`: clean; `make -j16 vos`, `make -j16
vok`: clean (nothing left to do after the full `.vo` build); `make interface` with
`MINIRUST_SRC`: no warnings; `make interface-axioms`: only `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (291 theorems);
`tools/unused_items.py`: 0 items; `tools/interface/closure_check.py`: 0 missing (after adding
`addr_cmp`, `align_expr`, `box_align_expr`, `root_align_expr` to the manifest); no private
paths.

Part 1:

`origin/main` had not moved (`940c8a28`). `make clean && make -j16`: clean; `make -j16 vos`,
`make -j16 vok`: clean; `make interface` with `MINIRUST_SRC`: no warnings; `make
interface-axioms`: only `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (291 theorems); `tools/unused_items.py`: 0 items;
`tools/interface/closure_check.py`: 0 missing; no private paths.

## Commits

See `git log origin/main..minirust-fixes`.
