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

### Status (part 2)

| Item | Status |
|---|---|
| B4 | done (see below) |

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

Weakenings: none.

Not in the interface: `dangling_ref_load_type` (the B1 counterexample; it should stop typing
once B1 is fixed); `wp_alloc_bytes`, `wp_new`, `wp_own_ty_new`, `spawn_spec` (premise
`int_in_range isize`), `transmute_eval`, `int_in_range_isize_small`, `wp_storage_live`,
`wp_storage_dead`.

## Checks (closing)

`origin/main` had not moved (`940c8a28`). `make clean && make -j16`: clean; `make -j16 vos`,
`make -j16 vok`: clean; `make interface` with `MINIRUST_SRC`: no warnings; `make
interface-axioms`: only `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (291 theorems); `tools/unused_items.py`: 0 items;
`tools/interface/closure_check.py`: 0 missing; no private paths.

## Commits

See `git log origin/main..minirust-fixes`.
