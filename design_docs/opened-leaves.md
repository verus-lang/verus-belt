# Opened places below unique borrows (`OpenedLty`)

Status: implemented (stages C′1–C′3 of `design_docs/opened-lty-nested-plan.md`), branch
`opened-lty`, 2026-11-15. This note describes the design as built; the plan keeps the history,
the alternatives and the decisions (N1–N15).

References: `typing/…` is `src/lambda_verus/typing/…`.

## 1. What it gives

A subplace `lt` of the referent of a unique borrow (possibly nested, below fields, enum payloads,
union fields, slice elements, boxes) is *opened*: it becomes `OpenedLty lt (lty_fold lt) κo κl`.
While it is open:
- its contents are at an owned position for the lenders: a value can be moved out
  (`Moved ty`, `type_move_vplace_opened_instr`, `type_memcpy_move_vplace_opened_instr`), written
  back (`pctx_wty_moved`), reborrowed or shared (the generic access), and retyped (N7,
  `type_change_opened_vplace_instr`);
- the siblings and the enclosing borrows are ordinary places (weak updates keep working);
- closing (`type_close_vplace_instr`) needs contents of the folded type again, foldable at
  the position (blocked leaves allowed, N5 (a)).

The whole referent `x: &mut T` is opened too (`type_open_vplace_uniq_instr`,
`type_close_vplace_uniq_instr`), also for an unsized `T` (N13: `&mut [T]`).

## 2. Counting

Opening issues the open tokens `κl` of the lifetime context (`lctx_lft_alive_count`,
`typing/lft_contexts.v`; the counts of the local lifetimes go up, `L ⇝ L'`). `lft_open κo κl`
(`typing/lft_count.v`) is the tokens and the guard `open_toks κl &&> @[κo]`. `κo` is included in
every enclosing borrow lifetime (`κo ⊑ pctx_blft K`). Closing gives the tokens back
(`llctx_release`). While the counts are positive, the lifetimes cannot be ended (`type_endlft`
needs count 0).

## 3. The node

`OpenedLty lt ty κo κl : lty 𝔄` (`typing/ltype.v`) has the index of its contents, the folded type
`ty` (its own: N7), the refinement of its contents (transparent), and the pattern
`PatOpened κo κl (lty_pat lt)` (`typing/lstate.v`; `pat_blk_lfts` adds `κo`).

Interpretation (`ltype_own_gcp`, `ltype_bown`), transparent for the flag of a fat position:
- `Owned m`: `opened_node`: `lft_open κo κl ∗` the contents at the same flag, refinement,
  location and byte state (the core: `opened_cnode`, the tokens of the place type);
- `Uniq κ ξi` (the whole referent): a compound body `cpd_own κ ξi ty p` whose node is the opened
  node over the contents at `Owned 0` at a fat position. The refinement stays unstructured
  (`inl`): this is the one compound node at a leaf refinement.

The lender fold-back of a body state with an opened node is vacuous: `pat_ok κp` gives
`κo ⊑ κp`, and the tokens with `[†κp]` give `False` (`lft_open_dead`; `opened_bnode_dead`). The leaf
view of a body (`leaf_contents`) at an opened state is vacuous in the same way:
`norm_pat κ (PatOpened κo _ _) (inl _) = PatBlocked κo`, whose inheritance holds the tokens
(`opened_leaf_contents`, `cpd_contents_opened`).

Byte prophecies: the byte state of the node is that of its contents; a moved-out leaf keeps the
byte witness of its old value (`moved_wit`, N15 (a)), so every body state stays `pbrel`-related
(`lty_bok`, `ltype_bown_obs`).

## 4. Contexts and positions

`POpened ty κo κl K` (`typing/lpath.v`) is transparent for the value, the path, the location, the
kind (the contents are in `Owned` mode; below `PUniq` directly: `Owned 0`), the fat flag
(`pctx_hfat`, `pctx_fat`), and the position kind. `pctx_uopen K` records that the hole is in the
contents of an opened node below the innermost `PUniq`: there the closers of the generic
accesses need the new hole only byte-observable (`lty_hok`), so `Moved` is accepted. Well-formed
places (`lty_wf`, `typing/lty_wf.v`) have opened nodes only below a unique borrow
(`wp_uk ≠ UNone`), not in a view and not in the contents of another opened node. An opened node
is not shared, given up, or resolved (`lty_nblkin`, N4). `pctx_owned` (owned paths) excludes
`POpened`.

Below a shared reference, the tail paths go through no opened node (`pctx_sfat`,
`typing/place_fat.v`; the folded type of an opened node is its own).

## 5. Rules (`typing/place_opened.v`)

All are instances of `type_change_vplace_ctx_instr` (a conversion of the hole with a change of
the lifetime context; the blocked lifetimes of the new pattern are included in all enclosing
borrow lifetimes):
- `type_open_vplace_instr` / `type_close_vplace_instr`: a subplace that is not the whole
  referent (`pctx_uend K = None`); `vplace_conv_open` / `vplace_conv_close`;
- `type_open_vplace_uniq_instr` / `type_close_vplace_uniq_instr`: the whole referent
  (`pctx_uend K = Some κ`, the leaf `OfTy ty`, any `ty`); `cpd_open_uniq` / `cpd_close_uniq`
  re-body the borrow between its leaf body and the compound body of the opened node;
- `type_change_opened_vplace_instr` (N7): the contents of an opened node change for contents of
  another folded type (`opened_conv`: same refinement, an `Owned` conversion; e.g.
  `opened_conv_moved`);
- `type_move_vplace_opened_instr`, `type_memcpy_move_vplace_opened_instr`: moves out of the
  contents (`wp_vplace_macc_uniq`). Where the moved-out leaf may be is one computed
  condition, `PctxMovable K` (`pctx_movable K = pctx_gmovable K true`, `typing/lpath.v`): no
  shared reference or resolved borrow on the path, and every unique borrow on the path is
  followed, deeper, by an opened node before the hole (the hole is on an owned path, or in
  opened contents below the innermost unique borrow). It replaced the premises
  `PctxNoShr K` and `lty_wf_to (pctx_pos K) (OfTy ty) (Moved ty)` (2026-11-17), and is
  equivalent to them at a well-formed sized leaf (`pctx_movable_equiv`, `typing/lty_wf.v`;
  `pctx_movable_wf_to` is the direction the rules use). The positions excluded by
  `lty_wf_to` but not by `PctxMovable` (a struct tail `UTail`, a whole slice part `UESl` /
  `wp_part`) cannot hold a sized `OfTy` leaf in a well-formed place, so the condition does
  not mention them. The move rules require the enclosing unique borrow lifetimes alive
  (`lctx_lft_alive E L (pctx_blft K)`), which the access opens; the types' lifetimes are not
  needed (`κ ⊑ ty_lft ty` of the uniq node). Why this premise remains is in
  `design_docs/move-no-alive.md`.

- `type_forget_place_instr` (`typing/place_forget.v`): any place that owns its bytes
  (`lty_fg`: no blocked, shared-blocked or reserved-blocked leaf and no lent padding outside
  the pointees of its pointers; no slice places), at a position a leaf can be moved out of
  (`PctxMovable K`), becomes `Moved (lty_fold lt)`; its ghost ownership is leaked (the
  pointees and referents of its pointers, the open tokens of its opened nodes), nothing is
  resolved. The bytes are kept as plain bytes (the cells are dropped, which needs
  `gcells_ctx` and a credit: a `Seq Skip Skip` instruction); the moved-out leaf gets a new
  value with a byte witness (`ltype_own_fg`: a value related to the current bytes; the old
  value may have none, e.g. at a union whose field was rewritten). On an owned path without
  sums, `type_forget_oplace_uninit_instr` gives an uninitialized leaf of the size and
  alignment instead (retyping the context); in opened contents this is impossible (their type
  is that of the folded type of the node). There are no ghost (`vplace_ghost`) versions:
  `vplace_ghost` has no `gcells_ctx`.

## 6. Examples (`typing/examples/opened.v`)

1. the whole referent of `&mut i32`: open, move out, write, close;
2. a field `p.1` of `&mut (i32, i32)`: open, move out, write, close; also a memcpy-move of the
   opened field into a moved-out box (`memcpy_move_field`);
3. `( **q).1` of `&mut &mut (i32, i32)`, at `κ' ⊓ κ` (both counts bumped);
4. the payload of `&mut Option<i32>` at `Some`;
5. the element of a one-element slice (`PElem`);
6. a live reborrow inside the opened field, closed with the blocked leaf (N5 (a));
- a union field (`PUnion`): open, move out, close;
- an unsized whole referent `&mut [i32]`: open and close (N13);
- N7: a moved-out field retyped inside the opened node.

## 7. Limits

- The whole referent is opened and closed only as a leaf (`OfTy ty`); its contents are changed
  through the generic access below `PUniq κ (POpened …)`.
- N7 is a conversion at the opened node itself (its folded type is fixed), not a relaxation of the
  fold premise of the generic closers; changing the type of a leaf deep inside the contents is a
  conversion of the opened node's contents (`opened_conv`), which is stated for the whole contents.
- `type_move_place_instr` (owned paths) and `type_move_vplace_opened_instr` stay separate rules
  (N8 (a)); likewise for memcpy-move.
