# Liveness of referents: design (byte liveness split)

Status: design pass, nothing implemented. The goal is that `check_ptr` checks safe pointers
exactly as MiniRust does: dereferenceability and the `isize::MAX` size bound for every
reference and every box. Today only boxes and shared references to `Freeze` pointees get
those checks. Background: `minirust-fixes-handover.md` (part 4, decisions 5 to 8;
"Checkpoint C: open decision" of the fourth session; the fifth and sixth sessions) and
`minirust-ops.md` (row "Safe-pointer validity at loads", B1 (a)).

Summary. Two places can hold the evidence that a referent is live. The first is the bytes:
the points-to is split into a contents part and a liveness part (option A). This does not
work. A standard byte has to carry its full liveness part, and two parties must hold the
evidence at the same time: a lent cell and its `&PCell`, or a reborrowed `&mut` and its
blocked parent (§2.1). The second is the reference itself: every reference keeps a guard,
at its lifetime, of a share of its allocation's liveness token (option B). The token is the
freeable permission, which already exists. The shares are lent by the owners of the
allocations (owned place nodes, locals, boxes); every other reference composes the guard of
the reference it is derived from. B removes the deviations of decisions 6 to 8 and leaves
the cells (`gcont.v`, `gmb_cells.v`) unchanged. The share is per allocation (B-alloc): a
fraction of the block's freeable with no offsets, plus the allocation's extent, which the
ghost allocation map gains. A per-byte variant (B-byte) needs a new resource algebra and a
lend per range. The main cost of B is a ledger at the owned nodes: their pending lends,
keyed by the blocked lifetimes of the node's pattern. A small option C gives only the size
bound, through a persistent in-bounds fact.

## 1. The problem

### 1.1 What MiniRust checks

MiniRust's `check_ptr` (`spec/lang/representation.md`) checks every safe pointer (a reference
of either mutability or a box, `PtrType::safe_pointee`) as follows. Its size (`compute_size`)
is at most `isize::MAX`. It is non-null and aligned. Its pointee is inhabited. It is
dereferenceable for that size: `Memory::dereferenceable`, `check_ptr` of `spec/mem/basic.md`,
which succeeds for size 0 and otherwise requires provenance, a live allocation and the range
in bounds. Freeze-ness plays no part (MiniRust uses `PointeeInfo.freeze` only for aliasing).

### 1.2 What VerusBelt checks

`check_ptr` and `check_safe_ptr` (`lang/lang.v`, printed):
- `PTBox pi`: `check_safe_ptr σ true pi l meta`: all the checks;
- `PTRef Immutable pi`: `check_safe_ptr σ pi.(pi_freeze) pi l meta`: dereferenceability and the
  size bound only for `Freeze` pointees (decisions 6, 7);
- `PTRef Mutable pi`: `check_safe_ptr σ false pi l meta`: never (decision 8).

These are the three deviations (in `minirust-ops.md`: "mutable references, and references
to non-`Freeze` pointees, are not checked for dereferenceability or the size bound"). They
also show up in these places:
- `pointee_info.pi_freeze` and `syn_freeze`, and the third argument of `syn_pointee` (all
  printed). They exist only for this deviation: the decided design of stage 4 (item 1) had no
  `freeze` field.
- `mty_nsafe` (printed): it counts only the shared references to `Freeze` pointees, because
  only their check needs a guard opening. Through `mty_nsafe`, the same split shows up in
  `syn_iso_nsafe` (the field of `Isoₛ`) and in the premise `mty_nsafe (ty_mty ty) = 0 ∨
  lctx_lft_alive E L (ty_lft ty)` of `type_udrop_move_instr`.
- The law `ty_check` (internal). `shr_ty` opens the guard of its referent's bytes (with
  `lguards_open_two_simultaneously`) and uses `vbytes_frz_alive`, `syn_freeze_cells` and
  `heap_ctx_block_isize`. `uniq_ty` and `uniq_drop_ty` use only persistent facts
  (`ty_vvalid`, `vptr_ok`, `syn_inhabited`). `own_ty` uses `freeable_sz_alive`.
- The `PTBox`/`PTRef` asymmetry of `check_ptr` (decision 7, (a')) comes only from where the
  evidence is. A box owns the freeable of its block (`freeable_sz`, `typing/freeable_util.v`),
  and `freeable_sz_alive` shows the whole value live whatever its contents. A reference owns
  no such thing.

### 1.3 The root cause

The model has these witnesses of liveness:
- the byte points-to `l ↦b bs` (`lang/heap.v`): `bheap` agrees with `st_mem`, so an owned or
  guarded byte is live;
- the freeable `†{q} l…n` (`heap_freeable`; camera `gmapUR block (prodR fracR (gmapR Z (exclR
  unitO)))`): a fraction per block with exclusive offsets. `heap_freeable_rel` makes the
  offsets of the authoritative entry exactly the live bytes of the block, and `FreeS` needs
  `†{1} l…n` (`heap_freeable_rel_free_mem`) together with all the bytes (`heap_free_bytes`);
- `thin_ptr_in_alloc l` (persistent): the allocation exists and its base is at or before
  `l`. It gives no upper bound and does not show liveness: an allocation keeps its entry
  after it is freed (blocks are never reused, `alloc_ok`).

A reference's ownership gives one of these for each byte of its referent only when the
referent is plain and directly owned. That fails in three situations:
1. **Cell bytes in the referent.** In the parent's fancy bytes a cell byte is
   `gfb l (inl _) := thin_ptr_in_alloc l` (`typing/gcont.v`). The byte itself is in the
   cell's GMB instance (in the global `gcells_inv` while idle, frozen or shared), and while
   the contents are lent (`gcell_lend`, `PCell::borrow_mut`) it is in a lifetime-logic borrow
   at another lifetime. `heap_ctx_offset_alive` (contiguity) covers a cell byte only when a
   plain byte of the same referent comes after it. So `&PCell<i32>` or `&[PCell<u8>]` has no
   witness at all.
2. **Blocked root of a unique borrow.** A `&uniq{κ}` value may be in any state of its body,
   including `PatUniqBlocked α` (`uniq_blocked_root`, `typing/uniq_util.v`). There the bytes
   are owned by the reborrow at `α`, and the root has only `[†α] ={lazyB}=∗ … rfbytes_at …`.
   This holds whatever the pointee (also for `Freeze`), and the value can be loaded in this
   state.
3. **The size bound** comes from liveness: two live bytes of one block span at most
   `isize::MAX` (`mem_blocks_ok`, `heap_ctx_block_isize`). So it fails exactly where 1 and 2
   fail. Without liveness, `ty_vvalid` (`ptr_valid_range`) gives only `sz < usize::MAX`.

`&shr` to a `Freeze` pointee works: its bytes are under a guard of `@[κ]` (`vbytes_grd`)
whatever the lender does, and they are plain (`syn_freeze_cells`). Boxes work through the
freeable. `uniq_drop_ty` has its bytes in a full borrow, so it fails only because of 1. It
has the pointer type `PTRef Mutable`, so it is not checked anyway.

### 1.4 Deviations that liveness does not cause (they stay)

- **The erasure in cells** (`cell_sm`, `cell_meta`: the contents' MiniRust type with
  `mty_erase`). Decision 5 and plan (F) follow from it: the registry stores erased types
  (`frepr_cell`, `gcell_reg g γ (mty_erase m)`, `gcells_erase`). The reason is ownership, not
  liveness. The value of a `PCell<T>` is an id. The contents' ownership (the `&T` inside a
  `PCell<&T>`, with its `ty_vvalid`, `vptr_ok` and its own liveness) is in the permission
  `cell_points_to_ty`, which may be elsewhere or in another thread. A typed move of the cell
  could not check the inner pointer even with every byte provably live: it does not know
  that the pointer is non-null or aligned. So `mty_erase` in cells and the documented
  deviation ("the MiniRust type of a cell erases the safe pointers of the contents") stay,
  and so do the uses of `mty_erase` in `subtype.v`, `bytes_layout.v`, `pcell.v`,
  `pcell_slice.v`, `fvalue.v`.
- **`MaybeUninit`** (`uninit_lmₛ`) does not use `mty_erase`: its metadata is `uninit_meta`,
  with `pad_mty` (`lang/minirust.v`). That is faithful (MiniRust's `MaybeUninit` is a union),
  and nothing changes there.
- `lang/lib/spawn.v` loads the joined result at `mty_erase m` because the library does not
  track the result's validity. Unrelated.
- The boxes of the list encoding are checked at their zero-sized syntactic pointee.
  Unrelated.
- The pointer loads inside place programs (`ptr_load_expr` at the raw pointer type,
  decided-design item 5) are unrelated, but B would make them possible later: every pointer
  frame would then have the evidence.
- MiniRust also checks the vtable in the metadata of a raw pointer (the comment of
  `check_ptr`). Unrelated.
- The zero-sized-element gap of `slice-followup-handover.md` (per-element rules need
  `0 < syn_bsize 𝔄`, because the length bound comes from `ptr_valid_range` of the bytes) is
  unrelated. For zero-sized elements the bound must come from the metadata (`pm_valid`), not
  from memory, and none of the options here gives a length bound for zero-sized elements.

## 2. Options

The design space has two axes. One is *where the evidence lives*: with the bytes (A), or
with the reference, lent by the owner of the allocation (B). The other is the
*granularity* of the evidence: per byte or per allocation. Option C is a partial variant;
option D changes nothing.

### 2.1 Option A: liveness in the bytes (rejected)

The idea is a second per-byte ghost map, with `l ↦b b ⊣⊢ l ↦c b ∗ l ↦a`: a contents part
(the existing `gmap_view` fragment, which still shows liveness through `bheap`) and an
exclusive liveness part. `AllocS` gives both, and `FreeS` needs both for every byte of the
block. A cell's parent keeps the liveness part: `gfb l (inl _) := thin_ptr_in_alloc l ∗
l ↦a`. The cell instance's contents (`gcont_c`) hold only the contents parts, and
`gcell_create` and `gtransit` split and join them locally. This handles idle, frozen and
shared cells: the guard of the referent's fancy bytes now covers `l ↦a`.

It fails in two places. In both, *two* parties need evidence for the same byte at the same
time, and one of them must hold the byte in its standard form.
- **Lends (L3).** `PCell::borrow_mut` turns `&{κ} (∃ fv, gcont l m fv)` (from `gcell_lend`)
  into a standard `&uniq{κ} ty`, whose body (`uniq_gbody`, `leaf_contents`, `rfbytes_at`,
  `bytes_own`) holds standard bytes `gfb (inr b) = l ↦b [b]`, which include `l ↦a`. That part
  is in the cell's parent, under the share guard of the `&PCell` holder, so it cannot be
  owned by the lent body.
- **Reborrows.** The reborrow's body holds the standard bytes, `l ↦a` included. The blocked
  parent (`uniq_blocked_root`) keeps nothing.

Fractional variants do not help. If `l ↦b b := l ↦c b ∗ l ↦a{1}`, the standard byte needs
the whole fraction. If `l ↦b b := l ↦c b ∗ ∃ q, l ↦a{q}`, `FreeS` cannot learn that the
fractions it holds add up to 1. A count in the bytes (`l ↦c{n}`, with `n` outstanding tokens)
makes the lent and reborrowed bodies non-standard. Keeping the standard bytes contents-only,
with all liveness parts at the owner of the allocation, is option B. Conclusion: A removes
at most the `&shr`-to-non-`Freeze` deviation for cells that are not lent, and it changes
`gcont.v`/`gmb_cells.v`. Not recommended.

### 2.2 Option B: shares held by references, lent by the owners (recommended)

#### The ghost resource (B-alloc)

- **Block-live share** (proposed name `blk_live b q`): the fragment of the freeable with a
  fraction and no offsets, `†{q} (b, _)…0` (`heap_freeable l q 0`; `inter l.2 0 = ∅`). It
  uses the existing camera. `heap_freeable_op_eq` with `n' = 0` gives
  `†{q1 + q2} l…n ⊣⊢ †{q1} l…n ∗ blk_live l.1 q2`, so any holder of a freeable can split off
  a share, and `FreeS` still needs the whole `†{1} l…n`, so it needs every share back.
- **Allocation extent.** The ghost allocation map (`heap_align_name`, `hF.2 : gmap block
  (nat * Z)`, the alignment and the base) also records the size: `(nat * Z * nat)`. `AllocS`
  writes `n` (`heap_alloc_bytes`, `heap_freeable_rel_init_mem`), and `heap_allocs_ok` gains:
  if `M !! b = Some (a, z, n)` and a byte of `b` is live, then the live bytes of `b` are
  exactly `[z, z + n)`. This holds because blocks are allocated and freed whole and never
  reused. A new persistent witness (proposed name `alloc_ext l n`):
  `∃ a z N, l.1 ↪[heap_align_name]□ (a, z, N) ∗ ⌜z ≤ l.2 ∧ l.2 + n ≤ z + N⌝`.
  `heap_wit l bs` (inside `↦b`) becomes `alloc_ext l (length bs)` for non-empty `bs`, and
  `gfb l (inl _)` (a cell byte) becomes `alloc_ext l 1`. Both are persistent, split and join
  along ranges (`heap_wit_app`, a new join lemma) and shift only within the range.
  `thin_ptr_in_alloc_shift` (6 uses in 3 files) goes, or is restricted to the range.
- **Laws** (heap.v, internal):
  - `heap_ctx σ -∗ blk_live l.1 q -∗ alloc_ext l n -∗ ⌜dereferenceable σ l n⌝` (from the
    authoritative freeable entry, `heap_freeable_rel` and the new part of `heap_allocs_ok`);
  - `alloc_ext l n -∗ ⌜int_in_range isize n⌝` (`AllocS` requires `int_in_range isize n`).
    This is the size bound, with no liveness and no `heap_ctx`.
- `heap_ctx` changes only in `heap_freeable_rel`/`heap_allocs_ok` (internal; `heap_ctx` is not
  printed). `AllocS` and `FreeS` (printed `head_step`) do not change.

#### What a reference holds

A new persistent conjunct, next to `vptr_ok` (proposed name `ref_live`):

    ref_live κ l n := ⌜n = 0⌝ ∨ alloc_ext l n ∗ ∃ q, @[κ] &&{↑NllftG}&&> blk_live l.1 q

with `n = ty_vsize ty x` (the value-dependent size, so slices and trait objects are
covered). Its laws, all persistent:
- shortening: `κ' ⊑ κ -∗ ref_live κ l n -∗ ref_live κ' l n` (guard composition);
- sub-ranges: `0 ≤ o → o + n' ≤ n → ref_live κ l n -∗ ref_live κ (l +ₗ o) n'`;
- from a guard of any freeable: `G &&> †{q} l…k` gives `G &&> ∃ q', blk_live l.1 q'`
  (split the fraction in half, `guards_weaken_rhs_sep_l`).

It is added to `shr_ty` (`st_gho`, after `vptr_ok`), to `uniq_ty` and `uniq_drop_ty`
(outside the body, like `vptr_ok`), and, as `∃ q, @[κ] &&> blk_live l.1 q`, to the sharing
predicate of `own_ty`. That last part comes from the borrow of the box's ownership, which
contains its freeable. Because `ref_live` is outside the bodies, **the state of a body does
not matter**: blocked roots (`PatUniqBlocked`), opened, unfolded and compound bodies all keep
it. The place nodes that already carry `vptr_ok` carry it the same way (the stage-1 list:
`uniq_node`, `uniq_bnodeb`, `res_bnodeb`, `res_node`, `view_uniq`, `uniq_nval`, `uniq_rnval`,
`res_nval`, and the shared nodes).

#### Where the shares come from

A reference created by a *derivation* composes the guard of the reference it comes from (no
new resource):
- reborrows `&mut *r`, `&*r`, two-phase reservations, field and element projections (a
  sub-range), splits (`split_at`, `PConcatL`/`PConcatR`), `as_slice`, unsizing (the dynamic
  size is that of the concrete referent);
- the cell borrows: `PCell::borrow` (`type_pcell_borrow_instr`) and `PCell::borrow_mut`
  (`type_pcell_borrow_mut_instr`, through `gcell_lend`) give references at the `&PCell`'s
  `κ` into the same block. **A lent cell needs nothing of its own**: the lent `&uniq{κ} ty`
  gets the `&PCell`'s share, and the `&PCell` keeps it;
- the shared place rules (`place_pshr.v`, `PShr` frames): the frame's `&shr` value has
  `ref_live`;
- places under a `PUniq` frame: the frame's `&uniq` value has `ref_live`;
- the raw-pointer conversions (`pptr.v`): `points_to_ty ty = tracked_ty (own_ty …)` is a box,
  whose sharing predicate holds the share (above).

A reference created by a **borrow of an owned place** (the nearest pointer frame above the
hole is a `GPOwn` frame: a local (`PLocal`), a box, or a box inside a body) needs a new
share. The frame holds the block's freeable (`▷^m (oroot_frm …)` in `pctx_obgownb`;
`oroot_fr` in `own_node`/`own_bnodeb`). The borrow rule splits off `blk_live b ε` and lends it
with `llftl_borrow_shared` (`▷ P ={E}=∗ (@[κ] &&{↑NllftG}&&> ▷ P) ∗ ([†κ] ={E}=∗ ▷ P)`).
The reference gets the guard. **The node keeps the inheritance.**

The **ledger** (proposed name `own_lent b Λ`): an owned node holds, for each lifetime `κ` of
a finite set `Λ`, one pending lend: the inheritance `[†κ] ={↑Nllft}=∗ ▷ blk_live b ε_κ` and
the guard `@[κ] &&> ▷ blk_live b ε_κ`. The guard is kept so that every later borrow at the
same `κ` copies it: one lend per lifetime, not per borrow, so column forms and multi-borrow
rules pay nothing per element. The freeable of the node is `oroot_frm` minus the lent
fractions. The invariant is `Λ ⊆ pat_blk_lfts p`, with `p` the node's pattern. Then:
- a borrow at `κ` adds `κ` to the blocked lifetimes and lends, unless `κ ∈ Λ` already;
- an unblock at `κ` (which has `[†κ]`) redeems the `κ`-lend when `κ` leaves the pattern's
  blocked lifetimes. It may redeem as soon as it has `[†κ]`;
- a node with no blocked lifetimes (`pat_blk_lfts p = []`, the folded `own_ty`, the delete
  and drop rules) has `Λ = ∅` and the whole freeable.

The opened lifetimes (`pat_okeys`, `utok`, `lft_open` in `typing/ltype.v`) set the
precedent: there, too, nodes hold resources keyed by the lifetimes of their pattern. Risk to
check first: every operation that removes a blocked lifetime from a pattern must have
`[†κ]` (unblocks have it; the forget and resolve rules, `place_forget*.v` and
`place_resolve.v`, must be audited).

#### The law and `check_ptr`

`ty_check` for `shr_ty`, `uniq_ty` and `uniq_drop_ty`: compose `G &&> @[ty_lft ty]` with the
guard of `ref_live` (`κ ∈ ty_lft`), open it (the share is timeless: at most `▷^(S g)` and
`◇`, as the law already allows), and apply the laws above to get `dereferenceable` and the
size bound. There is no `Freeze` case split, and `lguards_open_two_simultaneously` on the
bytes is no longer needed. `own_ty` is unchanged. `mty_nsafe` counts every `PTRef`, of either
mutability and with any pointee, because every reference's check now opens a guard. Boxes
are still not counted (their freeable is owned). The load sites already pay `£ (S g)` once
(decision 13) and already have `lctx_lft_alive E L (ty_lft ty)` (decisions 12, 15 and stage
2).

The printed definitions become:

    Definition check_safe_ptr σ pi l meta : Prop :=
      ∃ sz al, ls_size_align (vtable_lookup σ) pi.(pi_layout) meta = Some (sz, al) ∧
        int_in_range isize (Z.of_nat sz) ∧ l.2 ≠ 0 ∧ thin_ptr_aligned l al ∧
        pi.(pi_inhabited) = true ∧ dereferenceable σ l sz.
    Definition check_ptr σ pt l meta : Prop :=
      match pt with
      | PTBox pi | PTRef _ pi => check_safe_ptr σ pi l meta
      | PTVTablePtr => is_Some (vtable_lookup σ l)
      | PTRaw _ | PTFnPtr => True
      end.

These are MiniRust's checks of safe pointers, with no dependence on mutability or
`Freeze`-ness and no `PTBox`/`PTRef` asymmetry.

#### The cases asked about

| Situation | Under B |
|---|---|
| Reborrow of `&mut` (blocked parent) | the child composes the parent's guard; the parent's `ref_live` is outside its body, so it survives `PatUniqBlocked` |
| Lent cell (`PCell::borrow_mut`) | the lent `&uniq` composes the `&PCell`'s guard; cells, GMB instances and `gcont` are unchanged |
| `&PCell<T>`, `&[PCell<u8>]` (all cells) | the share is per allocation, so it needs no plain byte; the in-bounds fact comes from `gfb (inl _) = alloc_ext l 1` at creation |
| Unions | a value of a union type checks nothing (MiniRust); references into union fields are sub-ranges; references *to* unions are ordinary |
| `MaybeUninit` | values check nothing (`pad_mty`, faithful); references to uninitialized memory are ordinary (the bytes are allocated) |
| Dyn tails, trait objects | `n = ty_vsize`, the vtable's size; `ConstructWideOp` (unsizing) gets the concrete referent's `ref_live`, which has the same size |
| Slices and column forms | slice references carry `ref_live` for the whole slice, element references for their element range; borrows of many elements at one `κ` from an owned array share one lend; references stored in elements (stage 8) carry their own |
| Zero-sized referents | `ref_live κ l 0` holds (left disjunct): no lend, no allocation needed (dangling ZST references) |
| Boxes | unchanged (owned freeable); `&*b` and `&mut *b` lend from the box's `GPOwn` frame |

#### B-byte: per-byte shares

The variant has per-offset fractions: the freeable camera becomes `gmapUR block (gmapR Z
fracR)`, a reference's share is `[∗ list] i ↦ _ ∈ range, †{ε} (l +ₗ i)`, `FreeS` needs
every offset at `1`, and no extent or `alloc_ext` is needed. Its costs: a new camera and new
`freeable_sz`/`freeable_util.v` laws, and a lend per (lifetime, range), because borrows of
different fields at one `κ` need different ranges. The ledger is then keyed by blocked
leaves rather than by lifetimes. Its one gain, no extent record, is smaller than the
ledger's extra cost. Lending the whole block's range per lifetime would make it B-alloc
with more bookkeeping. Not recommended.

### 2.3 Option C: only the size bound

This is the extent and `alloc_ext` part of B, without shares or ledger. References carry the
persistent `alloc_ext l (ty_vsize ty x)` (or `True` for size 0), with the stage-1 `vptr_ok`
plumbing. It is established at creation from `heap_wit` or `gfb (inl _)`, and kept by
sub-ranges at derivations. The law gives `int_in_range isize sz` for every reference.
Printed: `check_safe_ptr` checks the size bound always, and `full` guards only
`dereferenceable`. This removes decision 7 and the size-bound part of decision 8;
dereferenceability keeps the deviation. Option C is also stage 1 of B.

### 2.4 Option D: nothing

Keep the documented deviation.

## 3. Printed impact

| Item | B (alloc or byte) | C | D |
|---|---|---|---|
| `check_safe_ptr` | `full` removed, full checks always | size bound outside `full` | — |
| `check_ptr` | one case for `PTBox pi \| PTRef _ pi`; comment says "as MiniRust" | comment | — |
| `mty_nsafe` | every `PTRef` counted; new description | — | — |
| `pointee_info` (`pi_freeze`), `syn_freeze`, `syn_pointee` | unused by `check_ptr`: keep or remove (decision 4) | — | — |
| `type_unsize_pcell_shr_instr` | new premise `lctx_lft_alive E L κ` (a weakening: its `ConstructWideOp` check of `&PCell<[T]>` opens the guard); the other unsizing rules of references already have it | — | — |
| `type_transmute_instr` uses | targets containing `&mut` or non-`Freeze` `&` no longer pass "the check in every heap" (its uses, in `typing/minirust_ops.v`, target only integers, Booleans and raw pointers) | — | — |
| `minirust-ops.md` | the deviation bullet removed | rewritten (dereferenceability only) | — |
| `mty_erase`, `cell_sm`, `cell_meta`, `frepr`, `lm_wfb`, `syn_mty` | unchanged (§1.4) | unchanged | — |
| `heap_ctx`, `heap_freeable`, `gfb`, `heap_wit`, `↦b`, `AllocS`, `FreeS` | `heap_ctx` and the ghost state are internal; `head_step` unchanged | same | — |
| typing rules otherwise | none expected: the creation proofs are internal; the load rules already have the liveness premises | none | — |

Existing approvals:
- The goal ("`check_ptr` becomes exactly MiniRust's", the queue entry of 2026-12-21) covers
  the direction, not the printed text. The changes to `check_safe_ptr`, `check_ptr` and
  `mty_nsafe` (and the removal of `pi_freeze`, if chosen) need approval. They undo the
  approved stage-4 forms of decisions 6, 7 and 8.
- Decisions 12 and 15 (liveness premises on the load and cell load rules) and decision 13
  (the law's shape and credits) already cover the law's needs. New `lctx_lft_alive` premises
  are weakenings, of the kind each stage-4 closing listed as "a weakening".
- Decisions 5 and 6 (cell erasure, plan (F)) stay as they are, with no reopening.

## 4. Effort and stages

On one branch, merged once at the end:
1. **Heap** (`lang/heap.v`, `typing/freeable_util.v`): the size in the allocation map,
   `alloc_ext`, `heap_wit` with the range, `blk_live` and its laws, the new part of
   `heap_allocs_ok`, kept by `AllocS`, `FreeS` and the steps that keep the domain.
   `gfb (inl _)`, and the users of `thin_ptr_in_alloc` (41 uses in 9 files) and
   `heap_wit`. About 1 to 2 sessions.
2. **Size bound (option C)**: `alloc_ext` in `shr_ty`, `uniq_ty`, `uniq_drop_ty` and the
   reference nodes, using the `vptr_ok` plumbing (`vptr_ok` has 128 uses in 27 files); the
   law's size bound for every reference; the printed `check_safe_ptr` with the size bound
   outside `full`. About 2 to 3 sessions. This stage is usable on its own if B stops here.
3. **`ref_live`**: the guard part, the creation proofs by derivation (reborrows,
   projections, unsizing, splits, slices and columns, pcell borrows, the `own_ty` sharing
   predicate, pptr). About 2 to 4 sessions.
4. **The ledger at owned nodes**: `own_node`, `own_bnodeb`, `own_nval`, the `GPOwn` frame of
   `pctx_obgownb`, `oroot_frm`/`oroot_fr` (13 and 29 uses), the borrow rules at owned places
   (`place_share*.v`, `place_puniq.v`, `place_fat.v`, `place_proj_rules.v`, the slice and
   column files), and the unblock lemmas (113, most in `ltype.v` and the `slice_*unblock*.v`
   files). First the audit of the pattern-changing operations (forget, resolve). About 4 to
   8 sessions. This is the largest stage and the main risk.
5. **Law and printed**: `ty_check` for the references, `mty_nsafe`, `check_ptr`,
   `check_safe_ptr`, decision 4, `type_unsize_pcell_shr_instr`, `minirust-ops.md`, the
   manifest, and the closing (statement diff, `closure_check.py`, axioms). About 1 to 2
   sessions.

Total for B: about 10 to 19 sessions, comparable to stage 4. C alone (stages 1 and 2, then
5 reduced): about 4 to 6.

## 5. Decisions

1. **Approach.** (a) B-alloc: shares of the freeable held by references, lent by owned
   nodes, plus the extent record. (b) B-byte: per-offset fractional freeable, lend per range.
   (c) C: size bound only. (d) D: nothing. (A is rejected, §2.1.) **Recommendation: (a)**,
   with C as its stage 2, so that the work can stop after stage 2 with a partial result.
2. **What counts as evidence.** (a) Only `blk_live` shares (uniform: every reference from an
   owned place lends). (b) A share or a guarded plain byte of the block, so that `&shr` to a
   `Freeze` referent needs no lend. **Recommendation: (a)**: the borrow rules are generic
   in the type, so they need the lend anyway, and (b) only adds a case split.
3. **The ledger.** (a) Per owned node, keyed by the blocked lifetimes of its pattern
   (`Λ ⊆ pat_blk_lfts p`, one lend per lifetime). (b) Per blocked leaf: the share returns
   with the bytes' inheritance and is passed up through the frames to the `GPOwn` node,
   which needs an exact sum of outstanding fractions. **Recommendation: (a)**.
4. **`pi_freeze` / `syn_freeze`** (printed, unused by `check_ptr` after B). (a) Keep them, as
   MiniRust's `PointeeInfo.freeze`, used only for aliasing there. (b) Remove them, which
   reverts the printed part of decision 6 and returns to item 1 of the stage-4 decided design
   ("no `unsafe_cells`, `freeze`, `unpin`"). **Recommendation: (b)**.
5. **`mty_nsafe`.** (a) Count every `PTRef` (the references whose check opens a guard).
   (b) Drop `mty_nsafe` and make the liveness premise unconditional. That changes
   `type_udrop_move_instr` and `syn_iso_nsafe`, and `drop_box.v` would need the premise.
   **Recommendation: (a)**.
6. **New `lctx_lft_alive` premises** found during the implementation (known now:
   `type_unsize_pcell_shr_instr`). (a) Approve the class: weakenings by a liveness premise on
   the lifetime of a reference that a rule constructs or loads. (b) Bring each one back.
   **Recommendation: (a)**.
7. **Cell erasure** (`cell_sm`, `cell_meta`, the registry at erased types). (a) Keep it, with
   its deviation, as an ownership matter (§1.4). (b) Open a separate design for checking the
   contents of cells at moves. **Recommendation: (a)**: a move does not have the permission.
8. **The pointer loads of place programs** (`ptr_load_expr`, unchecked). (a) Leave them
   out of this work. (b) Check them at their pointer types, using the evidence B provides at
   every pointer frame. **Recommendation: (a)**, possibly as a later item.
