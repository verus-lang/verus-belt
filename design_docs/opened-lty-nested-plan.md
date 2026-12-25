# Opening `OfTy` leaves below intact unique borrows (`OpenedLty`, nested) — design plan

Design pass, 2026-11-13. VerusBelt read at branch `byteproph-p0`, HEAD `ad39c6f`. I only read the
repository; another agent is working there. **No repository file was changed.** The scratch
check is in `verus-belt-notes/olty-nested-scratch/opened_dead.v`, compiled against the
repository's `.vo` files.

User request (2026-11-13): "Have an agent build a design plan for OpenedLty where: you can apply
the open rule to any OfTy which is under a UniqTy, possibly nested (in structs, enums, or arrays).
(No need to open anything that isn't an OfTy)".

User facts taken as given:
- the number of `Skip`s is irrelevant;
- slices need `Sized` elements;
- standard axioms are fine;
- superseded code is deleted eagerly.

Tags:
- **(checked)**: verified in this pass, by reading the code or by the scratch file;
- **(expected)**: believed from reading definitions and statements, to be confirmed at the start
  of the stage that relies on it.

References without a directory:
- `typing/…` is `src/lambda_verus/typing/…`;
- `util/…` and `lifetime/…` are under `src/lambda_verus/`;
- `design_docs/…` is in the repository.

Related notes:
- the previous plan: `verus-belt-notes/opened-lty-plan.md` ("prev §n");
- the RefinedRust review: `verus-belt-notes/refinedrust-opened-ltype.md` ("RR review §n").

---

## Implementation status

Stage A (prerequisite) is done on branch `opened-lty`; see the status section of
`opened-lty-plan.md`. Changes that affect this plan:
- `lft_open_dead κo xl κ E` and `lft_open_dead_later` are in `typing/lft_count.v`, proved
  directly from `llftl_not_own_end` (not via `basically_dead_alive_false`).
- `lctx_lft_alive` now takes `lcnt_ctx` (the judgments over `(E, L)` assume it as a
  separate premise `lcnt_ctx -∗` right after `llft_ctx -∗`); §1.1's "while tokens are out, `lctx_lft_alive E L κ`
  still holds" is true (the counter guards the deposited copy, `open_count_guard`).
- Every statement over a lifetime context (premise `elctx_interp E`) assumes
  `llft_ctx -∗ lcnt_ctx -∗`; the other semantic lemmas assume `llft_ctx` only (rule in
  `opened-lty-plan.md`, stage A, deviation 2). The bundle `lft_ctx` of the first version
  of stage A was removed (2026-11-14).
- This plan predates the byte prophecies (P2′, adb32a5) and the deletion of
  `proph_idx_bor_gen_acc`. Its claims were re-checked against the code at the start of stage
  C′ (2026-11-14, branch `opened-lty`, HEAD a20c3f0); see "Re-check against the byte
  prophecies" below. **One claim fails and needs a decision (N15); stage C′ is stopped
  before any code change.**
- User decisions for C′ (2026-11-14): N6 = (b) open any foldable subplace; N13 = support
  unsized (open the whole referent `UniqLty (OfTy (slice_ty t))` to
  `UniqLty (OpenedLty … (slice_ty t) …)`, at a fat position); the other N-decisions as
  recommended.

### Re-check against the byte prophecies (P2′), 2026-11-14

What changed in the code since this plan was written:
- The nodes of `cpd_own` are byte-indexed: `cpd_contents`/`cpd_body` take the byte state
  `bπ := λ π, (wπ π).2.1` of the controller (uniq_util.v:1141–1155), the Uniq-mode cases of
  `ltype_own_gcp` use `ltype_bown false v lt 0` for their children (ltype.v:1614–1720), and
  `cpd_body` stores `⌜prfn_bdep r bπ⌝`. An `OpenedLty` therefore needs a case in **both**
  `ltype_own_gcp` (Owned) and `ltype_bown` (inside bodies): `lft_open κo κl ∗ child` in each,
  at the same byte state (transparent, as §2.7 says), and a case in `ltype_own_bown`
  (ltype.v:2128), `ltype_bown_obs_gen` (bown_obs.v:542) and `ltype_bown_dep_gen`
  (bown_obs.v:755). `opened_node` (§2.3) takes a `bπ` argument.
- `cpd_rebody_gen` (pctx_acc.v:772) and so every closer of the generic access
  (`pctx_gcloser`, pctx_acc.v:850, premise `⌜lty_rok lt' p' r'⌝`) must give, for the **whole
  new body**, `⟨π, pbrel (prfn_den r' π) (bπ' π)⟩` and `prfn_bdep r' bπ'`. They get it from
  `ltype_bown_obs` (bown_obs.v:679), which assumes `lty_uok k lt` with `k ≠ UNone`.
- The leaf view of a body (`leaf_contents` → `rblocked_owned`, uniq_util.v:850) holds the
  observation `⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩` **outside** its inheritance. So at an
  opened state the leaf view is not vacuous by `lft_open_dead` alone (§1.2's
  `lft_open_rblocked_owned` no longer suffices): it also needs the `pbrel` observation of the
  contents. That observation is the persistent one that the re-body produces anyway, so this
  part is only extra work, if the contents have one (see N15).
- The reason: the controller's constraint is `pc_cstr x c := cell_smeta c = cell_pmeta x ∧
  cell_brel …` with `cell_brel` = `pbrel c.1 c.2.1 ∨ ¬ cbrel_inh pm` (uniq_cmra.v:84–117), a
  constraint of the prophecy variable, checked at every controller update (`pc_upd`). The
  value and the byte state of **every** state of every body must be `pbrel`-related.
- Unchanged and still present: `lft_open`, `lft_open_dead(_later)` (lft_count.v:48, 111,
  120), `pat_ok`/`pat_blk_lfts`/`norm_pat`, `pctx_gukpos` (lpath.v:694),
  `proph_idx_bor_gen_acc_rebody_guarded` (proph_bor.v:454), `uniq_gbody_triv_open`
  (uniq_util.v:1649), `cpd_unfold_uniq_gen` (ltype.v:5633), `cpd_contents_eager_fat`
  (ltype.v:5577), `ltype_owned_unblock_fold` (ltype.v:5559), `uniq_node_unblock_fold`
  (ltype.v:5783), `leaf_contents_unblock` (uniq_util.v:982).

**The claim that fails.** §0.4, §2.4 and §2.7 say that the contents of an opened node are at an
owned position (`lty_uok UNone`), so that `Moved` (and anything owned) may sit there, and that
byte prophecies need "only one transparent case". This is false since P2′: the body state
containing the opened node must still satisfy `pbrel` between its denotation and its byte
state, and a `Moved` leaf has junk bytes. `moved_bleaf` (ltype.v:748) is
`∃ bs, ⌜∀ π, bπ π = inr <$> bs⌝ ∗ l ↦b bs ∗ …`: plain bytes, unrelated to the refinement
(after a move of a value with cells, e.g. a `pcell`, they cannot even be related, since
`pbrel` of `pcellₛ` needs `inl` cells; after the union rule R1 the value `w` is junk).
`ltype_bown_obs_gen` excludes `Moved` through `lty_uok` (bown_obs.v:548). So with the plan as
written, after `let t = *x` inside an opened node, no closer could re-body the borrow: the
moves, i.e. examples 1–5 of §3.8, are impossible. Same-index type changes (N7), blocked
leaves (N5) and `OwnPtrLty` contents keep `pbrel` (it is a relation of the syntactic type;
`pbrel_repr`), so they are not affected.

- **N15. How a body with a moved-out leaf inside an opened node keeps `pbrel`.**
  - (a) **A moved-out leaf keeps a byte witness.** `Moved ty` at refinement `inl (PlaceIn x)`
    stores a constant list `fbs` with `⟨π, pbrel (vπ x π) fbs⟩` (the bytes the value had
    when it was moved out), in `moved_leaf` and `moved_bleaf`; in byte mode its byte state is
    the witness `λ _, fbs`, not the memory (the memory stays `l ↦b bs` as today). Then
    `ltype_bown_obs`/`_dep` get a `Moved` case and no longer need `lty_uok` there; the
    composed byte state of a body differs from the memory only at moved-out leaves, which
    only occur inside opened nodes, never folded by a lender (vacuous, `lft_open_dead`) and
    never resolved (`lty_nopen`, N4). Producers: the moves (`wp_vplace_macc`,
    `type_move_place_instr`, memcpy-move) get the witness from the moved bytes
    (`bytes_own` → `pbrel_repr`), also for values with cells (the witness is the old fancy
    bytes, a list, not memory). **Public change**: the union rule R1
    (`type_unfold_vplace_union_moved_instr`, place_union.v:363), whose junk value `w` has no
    bytes, needs a premise `∀ π, pbrel (vπ w π) fbs` for some `fbs` (a pure side condition;
    for integer fields `cbrel_inh_int`-like), or R1/R4 move to a separate junk leaf. Cost:
    about +250–400 lines (4 files use `moved_leaf`), no change to the byte-prophecy design.
  - (b) **Virtual bytes at the opened node.** The node keeps its own byte state, with its
    own `pbrel` witness, decoupled from the bytes of its contents. Each closer below
    `POpened` must rebuild the witness from the contents, which needs (a)'s witness at
    moved-out leaves anyway, plus a `pctx`-level "replace the bytes of the hole" lemma for
    `pbrel`. Strictly more work than (a).
  - (c) **No moved-out leaves inside opened nodes.** The contents must keep `pbrel`
    (`lty_uok UIn`-like, with only the blocked-lifetime and same-index-type relaxations).
    No code change for bytes, but no moves out of `&mut` (examples 1–5 lost); opening then
    only serves type changes (N7) and closing with blocked leaves (N5).
  - (d) Exempt opened states from `cell_brel`: unsound for the purpose of byte prophecies
    (the constraint is per variable and permanent; a lender would lose `pbrel` of the final
    value). Not an option.

  **Recommended: (a)**, with the R1 premise (option "R1 premise" rather than a new junk leaf:
  R1 is below no unique borrow, and the premise is pure).

### N15 (a): implemented (2026-11-14, branch `opened-lty`)

- **Witness.** `moved_wit lr fbs := ∀ π, pbrel (place_rfn_den lr π) fbs` (typing/ltype.v), a
  pure fact (stronger than the observation; every producer has it purely). `moved_leaf` gains
  `⌜∃ fbs, moved_wit lr fbs⌝`; `moved_bleaf` is `∃ bs fbs, ⌜∀ π, bπ π = fbs⌝ ∗ ⌜moved_wit lr fbs⌝ ∗
  (l ↦b bs ∗ ⌜length bs = ty_bsize ty⌝) ∗ …`: in byte mode the byte state is the witness, the
  memory stays plain bytes. `moved_leaf_bown` (the equivalence) is unchanged in statement.
- **Byte observation.** New `lty_bknode`/`lty_bok` (typing/ltype.v, next to `lty_uok`): as
  `lty_uok`, but a moved-out leaf is allowed at `UNone`/`UIn`/`URoot`; `lty_uok_bok`.
  `ltype_bown_obs` and `ltype_bown_obs_keep` take `lty_bok` (callers pass `lty_uok_bok`);
  `ltype_bown_obs_gen` has a real `Moved` case (from the witness); `ltype_bown_dep` already
  had one (the byte state is constant). `ltype_bown_uin_sized` takes `lty_bknode UIn`.
  `lty_uok` is unchanged (it is the lender's fold condition; `Moved` stays excluded there).
  The closers' premise is relaxed in C′1, where `POpened` makes it reachable: below an
  opened node the hole must be `lty_bok` at its byte position, not `lty_uok`.
- **Producers.** `wp_vplace_macc` (hence `type_move_place_instr` and
  `type_memcpy_move_place_instr`) takes the witness from the moved bytes (`cbytes_moved_wit`,
  typing/uniq_util.v: `cbytes ty x l ⊢ ⌜∃ fbs, ∀ π, pbrel (vπ x π) fbs⌝`, from
  `bytes_own_frz` and `bytes_frz_pbrel`; values with cells included, the witness is their
  fancy bytes). No rule statement changes.
- **Union R1: the premise option** (not a separate junk leaf).
  `type_unfold_vplace_union_moved_instr`/`_oplace_` (and `vplace_conv_union_unfold_moved`,
  `union_ofty_unfold_moved_own`) gain `(∃ fbs, ∀ π, pbrel (vπ w π) fbs)` for the junk value
  `w`. In typing/examples/union.v: `pbrel_int` for `0: u32`, and a computation for
  `[0; 0; 0; 0]: B`. R4 is unchanged (it consumes a moved-out leaf).

### C′1: implementation notes (in progress, 2026-11-14, branch `opened-lty`)

Deviations from §2–§3 found while implementing (none changes the plan's semantics):
- **Positions inside an opened node.** The plan put the contents at `UNone` (`pctx_gukpos`
  of `POpened` = `UNone`). Since P2′ + N15 the closers below `POpened` must still get the
  byte observation of the whole new body, which needs the *position* of the hole (sizes,
  struct tails, union fields). So `pctx_gukpos` passes through `POpened`, and a separate
  flag records that the hole is in opened contents below the innermost `PUniq`:
  `pctx_gopen`/`pctx_uopen` (typing/lpath.v), `wp_op` in `wpos` (typing/lty_wf.v, with
  `wpos_open`, `wpos_uniq`). The closer premise of the generic accesses
  (`pctx_gcloser`, `pctx_vcloser`, `pctx_vfcloser`) is now `lty_hok K lt'` :=
  `lty_gok (pctx_uopen K) (pctx_ukpos K) lt'` where `lty_gok b k := if b then lty_bok k
  else lty_uok k` (`lty_bok`: N15's byte-observable places); it is `lty_uok (pctx_ukpos K)`
  outside opened nodes (`lty_hok_uok`), and `solve_huok` derives it from `lty_wf`
  (`lty_hok_hole_of_wf`). `lty_wfg` checks `lty_wknode s lt` (the moved-out leaf is
  `lty_bknode` at `wp_op` positions, every other node `lty_uknode`).
- `lty_uok k (OpenedLty lt …) := lty_uknode k _ ∧ lty_bok k lt` and `lty_bok` is transparent
  through `OpenedLty` (mutual fixpoints in typing/ltype.v). `lty_uknode` of `OpenedLty`:
  `True` at `UIn`/`URoot`, `lty_esized` at `UTail`, `False` at `UESl`.
- **Core interpretation.** `ltype_own_gcp true` (the core) does not depend on the pattern
  (`ltype_own_gcp_true_owned_pat`), so its opened node takes the tokens from the place type
  (`opened_cnode κo κl`); the ordinary one takes them from the pattern (`opened_node`).
- Transparent cases: `lty_fatb`, `lty_sshape`, `lty_pmok`, `lty_nblk`, `lty_nrc`,
  `lty_rfn`, `lty_rok`, `pctx_fat`, `pctx_hfat`, `pctx_sstep` (now a fixpoint),
  `pctx_rpmeta`, `pctx_gown` (holds the tokens), `pctx_path` (same path).
  `pctx_nonempty`, `pctx_ntail`, `pctx_lft_hole`, `pctx_nosum` are `False` at `POpened`;
  `pctx_ulft`/`pctx_alv` add the folded type of the contents, as `PConcatR`.
- `ltype_own_ginl_sized` (lpath.v) now concludes `syn_sized 𝔄 ∨ v = true` (its only use
  needs no more; `OpenedLty` of an unsized leaf at a fat position is not a leaf).
- `ltype_bown_uin_sized` takes `lty_bok UIn lt` (an opened node is sized by its contents).
- **C′1a (constructors) builds cleanly** (2026-11-15). Further deviations made to get there:
  - `lty_sshape (OpenedLty …) := False`; a new `lty_rsshape` (through opened nodes) carries the
    refinement lengths (`lty_rfn_rsshape`, `length_lty_rfn_rsshape`), and
    `ltype_own_inr_sshape_gen` concludes `lty_rsshape` (coordinator's choice (ii)).
  - `lty_nblkin (OpenedLty …) := false`: a place with an opened node is neither shared (the
    share rules need `lty_nblkin`) nor given up/dropped (`lty_nblkref`): this is N4, with no
    separate `lty_nopen`.
  - `lty_vin`, `lty_view` are `False` at `OpenedLty`, `pctx_vin` at `POpened` (no opened node
    in a view).
  - The `Owned`-mode opened node is at a position that is not fat (its contents are
    interpreted with `v = false`, `lty_fatb` is `false`, `pctx_hfat (POpened K) v =
    pctx_hfat K false`, `pctx_fat` stops at `POpened`), and it records `⌜syn_sized 𝔄⌝` next
    to its tokens (`opened_node … := (lft_open κo κl ∗ ⌜syn_sized 𝔄⌝) ∗ child`). Unsized
    opened places (N13) are the whole referent, in `Uniq` mode (C′2).
  - `lty_uknode UTail (OpenedLty …) := False` (no opened tail of a struct with an unsized tail).
  - `wpos_in` (place_res_view.v) also requires `wp_op = false`.
- **C′1b (rules) builds cleanly** (typing/place_opened.v, typing/examples/opened.v):
  - `type_change_vplace_ctx_instr`: `type_change_vplace_instr` with a lifetime-context change
    (`L ⊢ L1 ∗ Rin`, `L1 ∗ Rout ⊢ L'`, a conversion `vplace_conv_r` consuming `Rin` and
    producing `Rout`), and a new pattern whose blocked lifetimes are `[]` or `[α]` with
    `α ⊑ pctx_blft K`.
  - `type_open_vplace_instr` / `type_close_vplace_instr` (open any subplace `lt` without blocked
    leaves, N6 (b); close back to `lt`). Restrictions of this step: the hole is not the whole
    referent (`pctx_uend K = None`, C′2), and `lt` has no blocked leaves (closing with blocked
    leaves, N5 (a), is not done yet).
  - `type_move_vplace_opened_instr` (N8 (a): a separate rule; `type_move_place_instr` is kept).
  - Writes into a moved-out leaf in opened contents: `pctx_wty_moved` has no premise again;
    `wp_vplace_wacc` uses the new `wp_vplace_wacc_moved` when the context is below a unique
    borrow.
  - Example 2 of §3.8 (open `p.1`, move out, write, close), instruction by instruction.
  - Examples 3 (nested `&mut &mut`, `κo = κ' ⊓ κ`, both counts bumped) and 5 (slice element
    through `PElem`): the open step.
- **Remaining** (next sessions):
  - C′1: example 4 (enum payload, `PSum`); close with blocked leaves (N5 (a): the pattern
    obligation of the closer from the old `PatOpened` state); `type_move_place_instr` /
    memcpy-move unification (N8 (b)) if wanted.
  - C′2 (whole referent, unsized, N13): give `OpenedLty` a `Uniq`-mode case
    (`cpd_own κ ξi ty p (λ p', opened_bnode (ltype_bown false true lt' 0) p')` at a leaf
    refinement), drop `pctx_acc_uniq_opened`/`vroot_own_uniq_opened`, the `inl` exception of
    `cpd_contents_eager_fat`/`ltype_own_snode_inl` (vacuous by `opened_bnode_dead`),
    `cpd_open_uniq`/`cpd_close_uniq` (from `cpd_unfold_uniq_gen`/`struct_ofty_fold_uniq`), the
    `pctx_uend K = Some κ` cases of the open/close rules, `norm_pat` of `PatOpened` at `inl`,
    and example 1. The `Owned`-mode opened node stays sized (`⌜syn_sized 𝔄⌝` in the node).
  - C′3: unions (`PUnion` is already transparent; an example), N7 (same-index type changes:
    relax the closers' fold premise below `POpened`), memcpy-move generalization, design doc
    `design_docs/opened-leaves.md`.
- Staging: in this first step the whole referent is not openable (`OpenedLty` is `False` in
  `Uniq` mode, `pctx_acc_uniq_opened`, `vroot_own_uniq_opened`), and `pctx_wty_moved` has a
  premise `pctx_uopen K = false` (writes into moved-out leaves inside opened contents need a
  generic `Moved` access, next step).

### C′2 and C′3: implementation notes (done, 2026-11-15, branch `opened-lty`)

The design as built is described in `design_docs/opened-leaves.md`. Deviations from the plan:
- **The opened node is transparent for the fat flag** (C′1 had it at a non-fat position, sized,
  with `⌜syn_sized 𝔄⌝` in the node). Needed so that the `Uniq`-mode case is the generic compound
  form `cpd_own κ ξi ty p (ltype_bown false true (OpenedLty …) 0)` with unsized contents at a fat
  position (N13). `opened_node`/`opened_bnode` no longer record sizedness; `lty_fatb`,
  `pctx_fat`, `pctx_hfat`, `pctx_gown` are transparent at `POpened`; `pctx_nonempty (POpened …)`
  holds; `OpenedLty` is `lty_is_cpd`. `pctx_acc_uniq_opened`, `vroot_own_uniq_opened` are deleted
  (the generic `pctx_acc_uniq_cpd` / `vroot_acc_uniq_cpd` cover `PUniq κ (POpened …)`).
- **The leaf view at an opened state.** `norm_pat κ (PatOpened κo _ _) (inl _) := PatBlocked κo`
  (the plan's "norm_pat case"): the inheritance of that blocked leaf view is vacuous with the
  tokens (`opened_leaf_contents`); at a structured refinement the leaf view is blocked at `κp`, also
  vacuous (`cpd_contents_opened`). `lty_uok_uin_fatb` takes `lty_openedb lt = false`
  (`lty_openedb` is now global, in `typing/ltype.v`).
- `cpd_open_uniq` / `cpd_close_uniq` are in `typing/place_opened.v` (whole referent as a leaf
  only; the contents are reached through the generic access below `PUniq κ (POpened …)`).
- **Owned paths**: `pctx_owned (POpened …) = false` (there is no opened node below no unique
  borrow); `pctx_owned_of_w` takes the well-formedness of the place; `pctx_owned_of_unone`
  takes `pctx_gopen K b = false`. Below a shared reference the tail paths are `pctx_sfat`
  (no opened node): `shr_view_fat`, `type_share_vplace_shr_tail` (public premise changed from
  `pctx_fat K2 true` to `pctx_sfat K2`), `pctx_stail`. `lctx_lft_alive_pctx_ulft_fat` takes
  `PctxOwnedPath K`.
- The open/close rules no longer need `Sized 𝔅`; they take `pctx_hnsl K`. The blocked-lifetime
  condition of `type_change_vplace_ctx_instr` is `Forall (λ α, lctx_lft_incl E L1 α (pctx_blft K))
  (pat_blk_lfts (lty_pat lt'))`; `type_close_vplace_instr` takes it for `lt` (N5 (a): closing with
  blocked leaves). `type_open_vplace_uniq_instr` also takes `lctx_lft_incl E L' κo κ`.
- **N7** is a conversion at the opened node (`type_change_opened_vplace_instr`, `opened_conv`),
  not a relaxation of the closers' fold premise (that premise is passed down through every step
  of the access and would need a new flag in `pctx_gacc_stmt`): the folded type of an opened node
  is its own, so a conversion of its contents is a same-fold change of the hole.
- memcpy-move: a separate rule `type_memcpy_move_vplace_opened_instr` (as N8 (a)).
- Examples: 1 (whole referent), 4 (enum payload), 6 (close with a live reborrow), a union field,
  N13 (open/close `&mut [i32]`), N7 (retyping a moved-out field), in
  `typing/examples/opened.v`.

---

## 0. Summary

1. **The central idea.** An opened leaf is a new *state* of the innermost enclosing borrow body,
   `PatOpened κo κl p`. It sits next to `PatBlocked α`. The body still holds the leaf's
   contents, at `Owned 0`, inside its node, together with the **open tokens**
   `lft_open κo κl` for a lifetime `κo` included in every enclosing borrow lifetime. The borrow
   is never opened in the lifetime-logic sense, and nothing is moved out of the body.
2. **Why this works with intact borrows.** Every state of a body must be foldable back for the
   lender once `κp` (the pattern lifetime) is dead (`pat_ok`, `lty_uok`). For an opened state
   this obligation is *vacuous*: `pat_ok κp (PatOpened κo …)` gives `κo ⊑ κp`, and the tokens in
   the body guard `@[κo]`. So `[†κp]` together with the tokens gives `False`. The key lemma
   (§1.2, checked in scratch) is a two-line consequence of `basically_dead_alive_false`
   (uniq_util.v:205) and the stage-A guard `open_toks κl &&{↑NllftG}&&> @[κo]`. **No new
   counting-protocol state is needed.** No persistent witness and no "cancelled" state are
   needed either. Closing takes the tokens out of the body at the same moment as it changes the
   state back, under the ordinary body accessor.
3. **Patterns stay Σ-independent.** `PatOpened κo κl p` carries only a lifetime, a list of
   lifetime-context keys and the contents' pattern. The iProp parts (the tokens and the
   contents) are in the node interpretation, which is already Σ-dependent. No closer is stored
   anywhere.
4. **Place type.** `OpenedLty (lt: lty 𝔄) (ty: type 𝔄) (κo: lft) (κl: list lkey) : lty 𝔄`.
   It is a one-child compound node:
   - same index as the closed leaf;
   - its fold is `ty`, whatever `lt` is;
   - its refinement is the contents' refinement (transparent);
   - its pattern is `PatOpened κo κl (lty_pat lt)`.

   Its context step is `POpened ty κo κl K`. The contents are at an owned position (`UNone`,
   `lty_uok UNone`). So `Moved`, same-index type changes, unfolded compounds and blocked leaves
   are all allowed inside, and none of them is ever folded by a lender.
5. **Nesting.** We need `κo ⊑ κp` for *every* enclosing body, by the nested membership
   condition `pat_blk_lfts` (lstate.v:489), which goes through `PatUniq`. So
   `κo := pctx_blft K`, the intersection of all enclosing borrow lifetimes (pctx_acc.v:153), or
   any `κo` included in it. Opening below `&uniq{κ'} &uniq{κ}` therefore bumps the elements of
   both `κ'` and `κ`. Bumping only `κ` would be unsound: the `κ'`-lender could not fold the
   inner referent (§2.4).
6. **Rules.** Both are spec-identity, `Skip`, with an `L`-changing judgment (stage A,
   `typed_ctx_instr`):
   - `type_open_leaf_instr`: `K[OfTy ty] ⇝ K[OpenedLty (OfTy ty) ty κo κl]`, which bumps
     `L ⇝ L'`;
   - `type_close_instr`: `K[OpenedLty lt ty κo κl] ⇝ K[lt]` for any `lt` with `lty_fold lt = ty`
     that is foldable at the position (`lty_uok (pctx_ukpos K) lt`). It releases `L ⇝ L'`.
     Closing therefore allows blocked leaves below. This is RR's `CoreableLtype` for free,
     because blocked leaves are already first-class states of the body.
7. **Accessing the contents.** It goes through the existing generic access `pctx_acc`
   (pctx_acc.v:1206), with one new step case. Reads, same-type writes, writes into `Moved`,
   borrows, shares, conversions and unblocking work with no new statements. The new pieces are:
   - a move rule below `&uniq` for holes at `pctx_ukpos K = UNone`;
   - optionally, same-index strong writes (`pctx_wty_strong_same`), which need the generic
     closer's fold premise relaxed below `POpened` (decision N7).
8. **Prophecies.** The outer borrow's state always holds the current contents (they are in the
   body). Its prophecy is unaffected: it is only fixed at resolution. Resolution, give-up and
   drop-resolution of a borrow whose referent contains an opened node are forbidden by a new
   `lty_nopen` premise next to `lty_nblkref`. This exclusion is about usefulness, not soundness
   (§2.6). Byte prophecies (B3) need only one transparent case, because the opened bytes stay
   in the body's region (§2.7).
9. **Enums, arrays, unions, boxes, slices.**
   - Enums: open a payload leaf (`PSum`). The fold is unchanged, since
     `lty_fold (OpenedLty _ ty _ _) = ty`.
   - Arrays: open an element through `PElem` (always `ArrayLty 1`, lpath.v:532/557). Slices are
     split first (sized elements).
   - Unions: `PUnion` works like `PSum`. It is nearly free, and it gives R1/R4 (moved fields)
     below `&uniq` inside an opened union leaf.
   - Boxes inside a referent work through `POwn` with no extra work.
10. **Versus the previous plan.** The previous plan put `OpenedLty` only on owned paths,
    because "an opened state cannot be unblocked to the core at the end of the outer lifetime"
    (prev §2.2). Storing the tokens in the state removes that obstacle. The previous `OpenedLty`
    (a node of index `uniq_borₛ 𝔄`, holding a closer obtained from `proph_idx_bor_gen_acc`) is
    superseded. That accessor has also been deleted upstream since
    (constrained-prophecies.md §11 "Deleted"), so the old stage C would need a different
    accessor anyway. The root case of the old plan is now `UniqLty (OpenedLty (OfTy ty) ty κ κl) κ`.
    Stage A (counting) and stage B (`Send` for `local_inv_ty`) are **unchanged**.
11. **Versus RefinedRust.** RR bubbles openings up to the owned root and wraps every enclosing
    `MutLtype` in an `OpenedLtype` that holds its own tokens and a stored closer. Here the
    enclosing borrows stay intact and are only re-bodied. Weak updates of siblings keep working
    while a leaf is open (RR forbids weak updates through Opened). There is no stratification
    and no `Cpre` (VerusBelt has no `ex_plain_t`).
12. **Size.** About 3,000–4,000 lines (stage C', in three sub-stages, §4), on top of stage A
    (1,000–1,300). The main risks are:
    - the extra case in every `lty`/`pctx` fixpoint and induction (comparable to the
      `UnionFieldLty` addition, unions.md §9 U3);
    - the whole-referent case (a compound node at a leaf refinement).

    Sequence it after byte-prophecies P2 (same files).
13. Decisions N1–N14 are in §5. The load-bearing ones:
    - N1 (contents in the body);
    - N3 (`κo ⊑ pctx_blft K`, bump all);
    - N4 (no resolution while open);
    - N5 (general close).

---

## 1. Counting permissions: what is reused, and the key lemma

### 1.1 Reused from the previous plan (stage A), unchanged

From prev §1:
- `open_count x n`, `open_tok x` and `open_toks κl` over keys `lkey := lft * list lft`;
- the persistent `lcnt_ctx`, a separate context next to `llft_ctx`/`proph_ctx`/`uniq_ctx`
  (user decision O2), with `llctx_interp` keeping its `Timeless` instance;
- the laws `open_count_issue`, `open_tok_guard`, `open_count_guard` and `open_count_withdraw`;
- the bundle

  ```coq
  Definition lft_open (κ: lft) (κl: list lkey) : iProp Σ :=
    open_toks κl ∗ □ (open_toks κl &&{↑NllftG}&&> @[κ]).
  ```
- `lctx_lft_alive_count E L κ κl L'` (bump; an entailment `L ⊢ E -∗ L' ∗ lft_open κ κl`);
- `llctx_release L κl L'` (`L ∗ open_toks κl ⊢ L'`);
- `typed_ctx_instr` (the instruction judgment with an output `L'`).

`type_endlft` keeps its statement: the head element at count 0, as before.

One consequence matters here (prev §1.6): while tokens are out, `lctx_lft_alive E L κ` still
holds, because the counter guards the stored copy. So the instruction that **closes** an opened
leaf gets the aliveness of every enclosing borrow from `L`, as every access below `&uniq` does
today. The opened leaf does not need to carry a liveness witness for its own use. The tokens are
there only to keep the lifetime from ending.

### 1.2 The key lemma (checked, abstract form)

`verus-belt-notes/olty-nested-scratch/opened_dead.v` compiles against the repository's `.vo`
files **(checked)**. It states the lemma with `lft_open_a G κo := G ∗ □(G &&{↑NllftG}&&> @[κo])`,
which is `lft_open κo κl` once `G := open_toks κl`:

```coq
Lemma lft_open_dead G κo κ E : ↑NllftG ⊆ E →
  lft_open_a G κo -∗ κo ⊑ κ -∗ [†κ] ={E}=∗ False.
(* proof: basically_dead_alive_false (uniq_util.v:205) with basically_dead κo := ∃ κ', κo ⊑ κ' ∗ [†κ'] *)

Lemma lft_open_dead_later G κo κ E : Timeless G → ↑NllftG ⊆ E →
  ▷ lft_open_a G κo -∗ κo ⊑ κ -∗ [†κ] -∗ £1 ={E}=∗ False.

(* an opened leaf is a (vacuous) blocked leaf at κo: *)
Lemma lft_open_blocked_owned G κo m ty lr tid l :
  lft_open_a G κo -∗ blocked_owned m ty κo lr tid l.             (* uniq_util.v:642 *)
Lemma lft_open_rblocked_owned G κo ty pm lr tid l :
  lft_open_a G κo -∗ rblocked_owned ty pm κo lr tid l.           (* uniq_util.v:705 *)
```

In the repository the lemma becomes `lft_open_dead κo κl κ E` in the stage-A file
`typing/lft_count.v`, next to `lft_open`.

**Why it gives "κ dead ⇒ the leaf is closed".** The tokens themselves, not a persistent fact, are
stored in the body while the state is `PatOpened`:
- As long as any token for `x` exists anywhere (here, inside a lifetime-logic borrow), the
  storage protocol keeps the deposited copy of `@[κ0]` (counting.v's invariant, prev §1.7). The
  element can then never be withdrawn and ended (`open_count_withdraw` needs count 0).
- So the parts of a body where `[†κp]` is assumed (the lender's inheritance, the leaf view, the
  nested fold) can never coexist with an opened state. `lft_open_dead` is the local form of
  this fact: it is what those parts use.

**Why not a persistent witness or a "cancelled" protocol state.** The body must be able to leave
the opened state (at close) and later be folded at `[†κp]` for real. A persistent fact "a token
for `κ` is outstanding" cannot be revoked at close, so it would make every *later* state vacuous
too, which is false once the leaf is closed and `κ` ends. A cancellable witness (an epoch `ι`
plus a protocol state "ι cancelled") would work, but it needs more protocol state. It would also
need the body to prove "ι not cancelled while my state is `PatOpened ι`", which is exactly what
holding the tokens gives for free. The pinned state (`ghost_var γ (1/2) (lstate p r)`, owner and
body halves) already makes "state `PatOpened`" and "tokens in the body" change together.

**Masks and laters.** The unblocking lemmas run at `lazyB`/`lazyE`, which contain `↑NllftG`
(`lazyB_NllftG`, `lazyE_NllftG`; `pat_ok_dead`, uniq_util.v:175, uses the same). Body contents
are under `▷` and inside the lazy update of `cpd_contents` (uniq_util.v:985). They are stripped
by the same credits and guards that already strip them for blocked leaves. `open_toks` is
timeless (`own_ref_timeless`, prev §1.1, checked earlier). The guard is persistent, though
probably not timeless, so it is stripped with the same later credit **(expected)**.

### 1.3 Nothing else in the protocol

- No new counter law.
- Bumps and releases are the stage-A ones.
- The same key may be bumped several times: for several opened leaves, or for an
  `ArrayLty n (OpenedLty …)` joined from `n` opened elements (§3.7). Each bump is one token set.

---

## 2. The design

### 2.1 Where things are (`UniqLty (StructLty L +[OfTy t; OfTy u]) κ`, open `u`)

Today (ltype.v:1355–1373, `ltype_own_uniq_cpd` ltype.v:3490), the Uniq-mode struct is
`cpd_own κ ξi (struct_ty …) p node r` (ltype.v:975). It consists of:
- the borrow token;
- the owner's half of the pinned ghost variable `ghost_var γ (1/2) (lstate p r)`;
- `cpd_tok`;
- the persistent borrow `proph_idx_bor_gen κ … (cpd_gbody κp γf ty pm node)` (ltype.v:937).

The body is `cpd_body … ∨ (cpd_tok ∗ uniq_gbody …)`. Its states are `(p, r)` with `pat_ok κp p`,
and its contents are `cpd_contents = lazy(node p r) ∧ leaf_contents κp ty pm p r`
(uniq_util.v:985–997). Both fields are inside the body, at `Owned 0` (`fields_node`).

After opening `u`:
- the place type is `UniqLty (StructLty L +[OfTy t; OpenedLty (OfTy u) u κo κl]) κ`;
- the state is `(PatStruct [PatLeaf; PatOpened κo κl PatLeaf], r)`, with `r` unchanged (the
  refinement is transparent);
- the node's `u` field is `lft_open κo κl ∗ (the leaf u at Owned 0)`;
- the leaf view (`leaf_contents` at the structured refinement is `PatBlocked κp`,
  `norm_pat` lstate.v:505) is the inheritance `[†κp] ={lazyB}=∗ …`. Built from the same
  resources (`∧`), it is vacuous by `lft_open_dead`, with `κo ⊑ κp` taken from `pat_ok`.

The owner's resources are unchanged in shape (the same `cpd_own`, at the new state). The opener
holds **nothing extra**: no contents, no tokens, no closer.

### 2.2 The pattern (`typing/lstate.v`)

```coq
Inductive lpat := … | PatOpened (κo: lft) (κl: list lkey) (p: lpat).   (* lkey moves here or to a base file *)

Definition pat_opened (p: lpat) : lpat := match p with PatOpened _ _ p' => p' | _ => PatLeaf end.

Fixpoint pat_blk_lfts (p: lpat) : list lft := … | PatOpened κo _ p' => κo :: pat_blk_lfts p'.   (* N14 *)

(* a leaf view sees an opened leaf as blocked at κo *)
Definition norm_pat (κ: lft) {𝔄} (p: lpat) (r: prfn 𝔄) : lpat :=
  match r with
  | inl _ => match p with PatOpened κo _ _ => PatBlocked κo | _ => p end
  | inr _ => PatBlocked κ
  end.
```

- `pat_ok_norm` (uniq_util.v:793) gets the `PatOpened` case: `pat_ok κ (PatOpened κo …)` gives
  `κo ⊑ κ`, which gives `pat_ok κ (PatBlocked κo)`.
- The `inl` normalization is only needed for the whole-referent case (§2.5): an opened leaf at
  a leaf refinement.

### 2.3 The place type and its interpretation (`typing/ltype.v`)

```coq
| OpenedLty {𝔄} (lt: lty 𝔄) (ty: type 𝔄) (κo: lft) (κl: list lkey) : lty 𝔄
```

Structural functions, one case each:

| function | case |
|---|---|
| `lty_core` (:199) | `OpenedLty (lty_core lt) ty κo κl` (pointwise; the contents' blocked leaves become unblocked) |
| `lty_pat` (:219) | `PatOpened κo κl (lty_pat lt)` |
| `lty_fold` (:244) | `ty` (fixed: the contents never affect the enclosing folds) |
| `lty_lfts` (:269) | `ty_lfts ty ++ lty_lfts lt` |
| `lty_feq` (:395) | `True` (no fold equation: the contents are not folded) |
| `lty_vin` (:412) | `lty_vin lt` |
| `lty_view` (:1132), `lty_vown` (:1477) | `False` (no shared view of an opened node; no value root) |
| `lty_is_cpd` (:3317) | `True` |
| `lty_nblkin` (:3337) | `lty_nblkin lt` |
| `lty_uknode` (:3387) | at `UIn`/`URoot` as `OfTy`; `False` at `UTail`/`UESl` (sized) |
| `lty_uok` (:3424) | `lty_uknode k _ ∧ lty_uok UNone lt` |
| `lty_size` | `syn_bsize 𝔄` (as every node) |
| `lty_freeb` | `false` |
| new `lty_nopen` | `false` at `OpenedLty`; recursive elsewhere, including below `UniqLty` |
| `lty_ind'` (:332) | one more hypothesis |

The interpretation:

```coq
Definition opened_node {𝔄} (child: lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ)
    (p: lpat) (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
  match p with
  | PatOpened κo κl p' => lft_open κo κl ∗ child p' r d g tid l   (* tokens of the PATTERN *)
  | _ => False
  end.

(* in ltype_own_gcp (ltype.v:1333) *)
| OpenedLty lt' ty _ _ => λ k,
    match k with
    | Owned m   => opened_node (ltype_own_gcp c v lt' (Owned m))
    | Uniq κ ξi => cpd_own κ ξi ty (* p *) ·
                     (opened_node (ltype_own_gcp false v lt' (Owned 0)))   (* the whole referent, §2.5 *)
    end
```

Notes:
- **The tokens come from the pattern, not from the place type.** This is the precedent of
  `blocked_owned m ty α`, which takes `α` from `PatBlocked α` (uniq_util.v:666). The lender's
  unblocking lemmas are generic in the pinned pattern. With the pattern's data, `pat_ok κp p`
  gives `κo ⊑ κp` directly, and no agreement between the node function and the pattern is
  needed.
- The place type's `κo κl` are what the rules use. `lty_pat` makes the two agree for every
  reachable state.
- Depth and time receipts: the node adds none. It is transparent, like `SumLty`'s payload.

### 2.4 The lender fold-back is vacuous (every state stays foldable)

These are the lemmas that fold a body state back at `[†κ]` given `pat_ok κ p`. They are proved
by induction on `lt` under `lty_uok`:
- `leaf_owned_unblock` (uniq_util.v:766);
- `leaf_contents_unblock(_at)` (uniq_util.v:863, 879);
- `owned_bytes_unblock` / `ltype_owned_bytes_unblock_gen` (ltype.v:3679, 4258);
- `ltype_owned_unblock_fold` (ltype.v:4530);
- `cpd_contents_eager_fat` (ltype.v:4547);
- `leaf_uniq_unblock` (ltype.v:~3540);
- `uniq_node_unblock_fold` (ltype.v:4816).

Each gets the case: the `OpenedLty` node at pattern `PatOpened κo κl p'`. From `pat_ok κ p`, take
`κo ⊑ κ`. Then `lft_open_dead` with `[†κ]` gives `False`. At other patterns the node is `False`.

The contents' `lty_uok UNone lt'` is never used. This is why `Moved` (and anything owned) may sit
there.

**Nesting.** Take `UniqLty (UniqLty (StructLty [OfTy t; OpenedLty …]) κ) κ'`. The `κ'`-body
contains the inner `cpd_own κ`. The `κ'`-lender's fold (`uniq_node_unblock_fold`) folds the inner
compound place *at the outer pattern lifetime* `κ'p`, through the nested membership condition. It
reaches the opened node with `[†κ'p]` and `pat_ok κ'p (PatUniq (PatStruct [_; PatOpened κo …]))`,
hence `κo ⊑ κ'p`. So `κo` must be included in `κ'` as well, which is why `κo ⊑ pctx_blft K`
(N3). With `κo := κ` only, the fold would face `[†κ'p]`, live tokens for `κ`, and arbitrary
(e.g. `Moved`) contents. It could not produce the folded inner borrow. The tokens are physically
in the innermost body (the `κ`-body). The `κ'`-level fold reaches them inside its lazy update,
under the guard of `ty_lft (&uniq{κ} …) ⊑ κ`. The recursive case of `uniq_node_unblock_fold`
already opens the inner body there **(expected: the same induction)**.

### 2.5 The whole referent (`x: &mut T` with `T` a leaf type)

Here `K = K₀ ++ PUniq κ PHole` and the hole is `OfTy ty` in `Uniq κ ξi` mode
(`ofty_uniq` → `uniq_body`, ltype.v:467; uniq_util.v:1046). Opening turns the leaf borrow into
a compound borrow whose node is `opened_node`, at the **leaf refinement**
`inl (PlaceIn x)`:
- `cpd_meta` is fine for `inl`.
- The leaf view is `leaf_contents κp ty pm (PatOpened κo κl PatLeaf) (inl lr)`, normalized to
  `PatBlocked κo` (§2.2). Its `rblocked_owned ty pm κo lr` is `lft_open_rblocked_owned`
  (vacuous).
- New lemma `cpd_open_uniq`: as `cpd_unfold_uniq_gen` (ltype.v:4672), but at an `inl`
  refinement and with `pat_blk_lfts = [κo]`. It uses `proph_idx_bor_gen_acc_rebody_guarded`
  from `uniq_gbody` to `cpd_gbody`, `uniq_gbody_triv_open`, and the ghost-variable update to
  `lstate (PatOpened κo κl PatLeaf) (inl (PlaceIn x))`.
- The reverse is `cpd_close_uniq`, as `struct_ofty_fold_uniq` (give up `cpd_tok`, back to the
  trivial leaf state). It also extracts the tokens.
- **Exception to an existing invariant.** "A compound node is `False` at a leaf refinement"
  (`by destruct lt` in `cpd_contents_eager_fat`, ltype.v:4547; `ltype_own_snode_inl`) now has
  one exception, `OpenedLty`. Each such use gets the vacuous case of §2.4.

This case subsumes the previous plan entirely: the opened `&uniq` root is
`UniqLty (OpenedLty (OfTy ty) ty κ κl) κ`, and the borrow is never opened.

### 2.6 Prophecies and the outer borrow's denotation

- The contents stay in the body. Every access below `&uniq` re-bodies (`cpd_rebody_gen`,
  pctx_acc.v:761) and updates the pinned state to the new refinement. So the body's state
  refinement always equals the owner's: the current contents.
- The prophetic current value `wπ` of the outer borrow therefore includes the opened contents'
  current value. If the contents are `Moved`, that value is the irrelevant value `Moved` keeps
  (`lty_rfn (Moved _) = PlaceIn x`, lpath.v:189).
- The outer borrow's *final* value (`uniq_bor_future`) is fixed only when it is resolved. Closing
  is a weak update of the body, so the prophecy relation between borrow and lender is untouched.
- **Resolution while open (N4).**
  - Resolving or giving up the outer borrow while a leaf is open is *sound*. Its prophecy would
    be fixed to the current denotation, including junk at a `Moved` leaf, and the lender would
    never get the body back.
  - But the tokens would stay in the body forever. The bumped counts (including the function's
    `ϝ`, a parent of every local element) would never return to 0, and the function could never
    return. It is a typing dead end.
  - So `lty_nopen lt = true` is added next to `lty_nblkref`, in three places:
    - `type_giveup_vplace_uniq_instr` (place_res_rslv.v:677);
    - `tctx_drop_vplace_uniq` (place_resolve.v:129);
    - the `UniqLty` cases of `pctx_res` (partial resolution).
- **Why not a "closing value" prophecy.** A fresh variable `ζ` for the closing value, with the
  outer state at `PlaceGhost x ζ` as a reborrow has, would make give-up while open meaningful
  (prev RR review §5.2). But closing would then have to resolve `ζ` without touching the body,
  so the contents would have to live outside it. That is design N1 (b), rejected in §2.10.

### 2.7 Byte prophecies (B3)

byte-prophecies.md §5 adds a byte state `bπ` existential in the bodies and a byte-indexed
`ltype_bown` that mirrors the Owned cases of `ltype_own_gcp`.
- `ltype_bown` of `OpenedLty`: the tokens, plus the child's `ltype_bown` at the same `bπ`
  (transparent bytes). The contents are in the body region, so the flat byte state (B5 (a)) is
  unaffected.
- The strengthened fold-back (`owned_bytes_unblock` returning exact bytes, `blocked_owned_b`
  returning the byte equalizer) is vacuous at `PatOpened`, as in §2.4.
- With N1 (b) (contents outside the body) the body's region would have a hole whose bytes it
  cannot state. The B3 invariant "every body keeps its controller's bytes equal to its contents"
  would need an exception. This is another reason for N1 (a).

### 2.8 Borrows below the opened leaf, and closing with blocked parts

- Inside the contents (an owned position), reborrows and shares are the existing rules through
  the generic access. They leave `Blocked α` / `ShrBlocked α` leaves.
- `α ⊑ pctx_blft K`, which includes every enclosing borrow (`pat_ok_blft`, pctx_acc.v:458). With
  `pat_blk_lfts (PatOpened κo κl p') = κo :: pat_blk_lfts p'` (N14), these lifetimes satisfy the
  enclosing `pat_ok` as today.
- Ending such an `α` unblocks through the generic access across `POpened`. Its element is not
  bumped (only the elements for `κo`'s lifetimes and their parents are).
- **Closing with blocked parts (N5 (a)).** The close rule replaces `OpenedLty lt ty κo κl` by
  `lt` itself when `lty_fold lt = ty` and `lty_uok (pctx_ukpos K) lt`. Blocked leaves in `lt`
  then become ordinary blocked leaves of the enclosing body. Their `pat_ok` already holds (N14).
  This is RR's `CoreableLtype` with its "blocked stuff ends before κ" condition
  (program_rules.v:1270, RR review §3.3). Here it is not a new rule, because a body state with
  blocked leaves is the normal case. `Moved` cannot be closed (`lty_uknode` at `UIn`/`URoot`).
  A different type `ty' ≠ ty` cannot be closed either (fold mismatch) and must be converted
  first.

### 2.9 Enums, arrays, slices, unions, boxes

- **Enums.** `SumLty EL tyl i (OpenedLty (OfTy t) t κo κl)`:
  - the fold `enum_ty EL (hlist_set tyl i (lty_fold _))` (ltype.v:250) is unchanged;
  - the payload refinement `prfn_sum i r'` is transparent;
  - the variant is fixed, as for any `SumLty`.

  Changing the variant below `&uniq` is a write of the whole enum leaf (already weak). An enum
  leaf can itself be opened and then unfolded in owned mode inside. RR's "Variant 2" (enum.v:330,
  tag and payload written separately) does not apply: VerusBelt has no separate tag place.
- **Arrays.** `PElem w K` always plugs into `ArrayLty 1` (lpath.v:532, 557), so opening element
  `j` is: split (slice rules, `type_vplace_slice_split_*`), open at the `PElem` hole, then close
  and join.
  - Joining two opened 1-arrays with the same `κo κl` gives `ArrayLty 2 (OpenedLty …)`. That is
    consistent: two token sets, one per element, through `pat_nth` of
    `PatStruct (replicate n _)` (ltype.v:231). It is closed per element after a split (N10).
  - `SliceLty ty` (sized elements) is split into `ArrayLty`/`ConcatLty` first.
- **Unions (extension; the user listed structs, enums and arrays).**
  - `UnionFieldLty UL tyl i (OpenedLty (OfTy f) …)` is exactly the `SumLty` shape (one child at
    an offset, `hlist_set` fold, ltype.v:279).
  - It gives `Moved` union fields below `&uniq` inside an opened node. unions.md §5.5 lists
    "R1/R4 below `&uniq`: not available" because `Moved` is not foldable at `UIn`. Inside an
    opened union *leaf* they become available, since the contents are owned.
  - Cost: one case per function (mirroring `PSum`). Recommended (N9).
- **Boxes inside a referent.** `UniqLty (OwnPtrLty n (OfTy t)) κ`, opening the pointee at
  `PUniq κ (POwn n PHole)` (Owned 1, fat but sized), works through the generic access with no
  extra case.

### 2.10 Alternative considered and rejected: contents outside the body (N1 (b))

The candidate in the brief ("the body holds an inheritance; the place's owner holds the contents
at owned mode") is the `PatBlocked` analogy with the contents moved to the owner. I worked it
out and it is strictly worse:
- **A pin relaxation.** The owner's refinement at the opened position would change with every
  owned write, while the body's pinned state must not. That needs `cpd_own` to pin
  `∃ r0, ⌜prfn_oeq p r0 r⌝ ∗ ghost_var γ (1/2) (lstate p r0)` ("equal except at opened
  positions").
- **A new out-of-body fixpoint.** `ltype_out` would collect the opened contents of a Uniq-mode
  compound, with a second access route ("PUniq bridged by POpened") that does not open the body.
  Even so, the address computation would still have to open bodies to load pointers on the
  path.
- **A B3 exception** (§2.7).
- **No closer is needed in either design**, so the out-of-body design buys nothing. Its only
  advantage, access to the contents without `κ` alive, is irrelevant: every access path already
  needs the path lifetimes alive (`pctx_alv`).

---

## 3. Rules and the access layer

### 3.1 The context step (`typing/lpath.v`)

```coq
| POpened {𝔅 𝔄} (ty: type 𝔄) (κo: lft) (κl: list lkey) (K: pctx 𝔅 𝔄) : pctx 𝔅 𝔄
```

| function | case |
|---|---|
| `pctx_plug` | `OpenedLty (pctx_plug K lt) ty κo κl` |
| `pctx_get`/`pctx_set` | through (identity on the value) |
| `pctx_path` | `q` (transparent, so open and close do not move `blk_map` entries) |
| `pctx_offset`/`pctx_thin_ptr`/`pctx_mode`/`pctx_vexpr`/`pctx_ptrs`/`pctx_dlev` | through (no pointer, offset 0) |
| `pctx_kind` (pctx_acc.v:53) | `pctx_kind K (Owned (kind_laters k)) x`, as `GPField`; at a `Uniq` node (whole referent) the child is `Owned 0` |
| `pctx_gukpos` (lpath.v:694) | `UNone`: the contents are never folded by a lender |
| `pctx_ulft`, `pctx_ulfts`, `pctx_alv`, `pctx_blft`, `pctx_slft`, `pctx_salv`, `pctx_vlft` | through |
| `pctx_owned`, `pctx_ownedw`, `pctx_noshr(w)`, `pctx_uok`, `pctx_swf`, `pctx_tpmok` | through |
| `pctx_nosum` | `false`, which excludes `pctx_wty_strong` (index-changing) |
| `pctx_root`/`pctx_retype`/`pctx_reset` (lpath.v:3132) | drop the step, as for `PSum` (lpath.v:3137); unreachable under `pctx_nosum` |
| `pctx_gpos` (lty_wf.v) | `wpos_child s UNone` |
| `pctx_rleaf`, `pctx_vsleaf`, the resolution functions | through, or `False` where views are concerned |

### 3.2 Well-formedness (`typing/lty_wf.v`, `lty_wfg` :55)

```coq
| OpenedLty lt' _ _ _ =>
    wp_uk s ≠ UNone ∧ ¬ wp_view s ∧ ¬ wp_res s ∧ Sized 𝔄 ∧ lty_wfg (wpos_child s UNone) lt'
```

Plus `lty_uknode` (§2.3). So an `OpenedLty` exists only strictly inside a borrow referent (not in
an owned place, not inside other opened contents, not in a view), and its contents are an owned
position. rule-simplification.md's invariant "nothing is moved out from under `&mut`" becomes
"... except inside an opened node".

### 3.3 The access case (`typing/pctx_acc.v`)

`pctx_acc_opened`: the access through `POpened`, mirroring `pctx_acc_sum` (:929):
- split `lft_open κo κl` off the node, as a frame;
- recurse into the child;
- the closer re-adds the tokens, at pattern `PatOpened κo κl (pctx_pat K' p')`.

The generic closer's premise `lty_uok (pctx_ukpos K) lt'` is `lty_uok UNone`, which is trivial
below `POpened`, so `Moved` holes are accepted. About 80 lines **(expected)**.

The existing `pctx_acc_uniq_cpd` (:1060) handles the enclosing `PUniq`s unchanged, together with
`cpd_eager_plug` and the vacuous `cpd_contents_eager_fat` case. At a `PUniq κ PHole` whole
referent, the `Uniq`-mode node is the cpd form of §2.5.

### 3.4 Open

```coq
Lemma type_open_leaf_instr {𝔅 𝔄} `{!Sized 𝔅} E L L' I p (K: pctx 𝔅 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔅) κo κl :
  pctx_ukpos K ≠ UNone →                         (* the leaf is in a borrow referent *)
  lctx_lft_incl E L κo (pctx_blft K) →            (* N3; default κo := pctx_blft K *)
  lctx_lft_alive_count E L κo κl L' →             (* bump (stage A) *)
  lctx_lft_alive E L (pctx_alv K (OfTy ty)) →     (* to access the hole *)
  typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] Skip
    L' I (λ _, +[p ◁ₗ pctx_plug K (OpenedLty (OfTy ty) ty κo κl)])
    (λ post '-[x], post -[x]).
```

Proof sketch:
1. Bump: `L ⊢ L' ∗ lft_open κo κl`, an entailment.
2. Access the hole with `pctx_acc` at `G :=` a `make_guarded` half of `L'`. `L'` still guards
   every path lifetime (prev §1.6).
3. New hole:
   - **Owned hole** (inside a compound body): `lft_open ∗ leaf ⊢ opened_node … (PatOpened κo κl
     PatLeaf)`, trivially. The closer's premises:
     - fold `ty = ty`, sizes equal;
     - `lty_uok (pctx_ukpos K) (OpenedLty …)` by `lty_uknode`;
     - refinement unchanged (so the reservation, `pmeta` and the D-CP1 observation are `[//]`,
       sized);
     - the new pattern satisfies `[∗ list] κ ∈ pctx_ulfts K, pat_ok κ _` by `pat_ok_blft` with
       `κo ⊑ pctx_blft K`.
   - **Uniq hole** (`pctx_uend K = Some κ`, the whole referent): `cpd_open_uniq` (§2.5).
4. `wf`: `lty_wf_plug_change` with the `OpenedLty` case of §3.2.

### 3.5 Close

```coq
Lemma type_close_instr {𝔅 𝔄} `{!Sized 𝔅} E L L' I p (K: pctx 𝔅 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) (ty: type 𝔅) κo κl :
  lty_fold lt = ty → lty_uok (pctx_ukpos K) lt → lty_wf_at (pctx_pos K) lt →  (* N5 (a) *)
  llctx_release L κl L' →
  lctx_lft_alive E L (pctx_alv K (OpenedLty lt ty κo κl)) →
  typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (OpenedLty lt ty κo κl)] Skip
    L' I (λ _, +[p ◁ₗ pctx_plug K lt])
    (λ post '-[x], post -[x]).
```

The v1 instance is `lt = OfTy ty`. The general form costs nothing extra.

Proof sketch:
1. Access the hole (the `OpenedLty` node) with `pctx_acc`, aliveness from `L` (counts ≥ 1 still
   guard).
2. Destructure `opened_node` at its pattern: `lft_open κo κl` and the child at `pat_opened p`.
   Keep `open_toks κl` in the closer's frame `R`.
3. New hole `lt`, at pattern `lty_pat lt`:
   - fold and size equal; `lty_uok` from the premise;
   - refinement unchanged (transparent), so the observation is `[//]`;
   - pattern change: `pat_ok κ (lty_pat lt)` for each enclosing `κ` follows from
     `pat_ok κ (PatOpened κo κl (lty_pat lt))` (N14), which the old body state carried.
     In v1 (`OfTy`) it is `PatLeaf`, trivially.
4. Whole referent: `cpd_close_uniq` (§2.5).
5. After the closer: `llctx_release_sound : L ∗ open_toks κl ⊢ L'`.

### 3.6 Operating on the contents

Through the generic access, no new statements are needed for:
- `type_read_place_instr` (place_read.v:973);
- `type_write_place_instr` (place_write.v:365) with `pctx_wty_same` or `pctx_wty_moved` (a
  `Moved` hole at an owned position);
- borrow and share (`type_borrow_place_instr`, `type_share_place_instr`);
- conversions with an unchanged fold (`type_change_vplace_instr`, place_puniq.v:138);
- unfold and fold of structs, enums and unions;
- the unblocking of leaves inside the contents.

New:
- **Move below `&uniq`, at an owned hole.**

  ```coq
  Lemma type_move_place_uniq_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx 𝔅 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔅) :
    pctx_ukpos K = UNone → lctx_lft_alive E L (pctx_alv K (OfTy ty)) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (!ᵐ{(ty_mty ty)} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ ty; p ◁ₗ pctx_plug K (Moved ty)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  ```

  The proof is `type_read_place_instr`'s generic access plus `wp_bytes_own_move` (as
  `type_move_place_instr`, place_own.v:364). The new hole is `Moved ty`: same fold, same size,
  `lty_uok UNone`, same pattern. It could replace `type_move_place_instr`, whose `PctxOwnedPath`
  paths have `pctx_ukpos = UNone` too. That would be one rule with a slightly heavier proof
  (decision N8 (b) of style, minor). memcpy-move (`type_memcpy_move_place_instr`,
  place_memcpy.v:148) gets the same generalization of its `PctxOwnedPath Ks`.
- **Same-index type changes inside (N7).**
  - The constructor `pctx_wty_strong_same (ty ty': type 𝔅) : pctx_ukpos K = UNone →
    ty_bsize ty' = ty_bsize ty → ty_align ty' = ty_align ty → pctx_wty K (OfTy ty) ty' K
    (pctx_set K)`, and its `Moved` analogue.
  - The generic closer's premise `⌜lty_fold lt' = lty_fold lt⌝` (pctx_acc.v:829) becomes
    `⌜pctx_ukpos K = UNone ∨ lty_fold lt' = lty_fold lt⌝`. The same change applies to
    `type_change_vplace_instr`'s `lty_fold lt' = lty_fold lt` (place_puniq.v:141), so that
    converting back to `OfTy ty` before closing is possible.
  - This is sound because the only nodes whose interpretation mentions a hole's fold are those
    between the hole and the innermost `PUniq` (`cpd_own`'s `ty`, `uniq_node`'s
    `lty_fold lt'`), and `POpened` absorbs the fold (`lty_fold (OpenedLty _ ty _ _) = ty`).
  - The existing index-changing `pctx_wty_strong` stays stopped by `pctx_nosum (POpened …) =
    false`.

### 3.7 Exclusions

- `lty_nopen` in give-up, drop-resolution and partial resolution (§2.6).
- No sharing of a place whose shared part contains an opened node (`lty_view = False`).
- No reborrow of a referent that contains one. It cannot be folded to `OfTy` (fold rules need
  `OfTy` leaves), as in Rust (E0505/E0507-like).
- Closing an `ArrayLty n (OpenedLty …)` with `n > 1` is done per element (split first), or by a
  multi-release (N10).
- Dropping a tctx element with an opened node (weakening) is allowed and sound: the tokens leak
  and the counts stay positive (prev §1.7 "Leaks").

### 3.8 Examples (stage C')

1. `fn f(x: &mut T) { let t = *x; …; *x = t2; }`:
   - open at `PUniq κ PHole`;
   - move at `PUniq κ (POpened T κo κl PHole)`;
   - write (`pctx_wty_moved`);
   - close.
2. `fn g(p: &mut (A, B)) { let b = p.1; p.0 = a2; p.1 = b2; }`: a weak write to the sibling
   while `p.1` is open.
3. `fn h(q: &mut &mut (A, B))`: open `(**q).1` at `κo = κ' ⊓ κ`, which bumps both; move,
   write, close.
4. An enum payload: `SumLty` with `Some` at variant 1; open the payload, move it out and back,
   close.
5. An array element: split, open at `PElem`, move and write, close, join.
6. Close with a live reborrow below:
   - open `u: (C, D)`;
   - move `u.1` out and back;
   - reborrow `&mut u.0` at `α`;
   - close to `StructLty [Blocked C α; OfTy D]` (fold `(C, D)`).

   N5 (a).

---

## 4. Soundness sketches

- **Open.**
  - The bump is an entailment. The tokens are issued (`open_count_issue`), and the stored copy
    of each element stays deposited.
  - The tokens go into the body node, under the pinned state `PatOpened κo κl _`, set by the
    ordinary re-body.
  - The new state's leaf view is vacuous (`lft_open_rblocked_owned`, checked).
  - `pat_ok` holds for every enclosing body because `κo ⊑ pctx_blft K ⊑ κ` for each enclosing `κ`
    (`pctx_blft_incl`, pctx_acc.v:446).
- **Close.** The access opens the bodies with `L`'s guard. The counters still guard the stored
  copies, so the path lifetimes are alive. It then changes the state back to `lty_pat lt` with
  the contents in the node (re-body), and takes the tokens out. `llctx_release` returns them.
  At the end there is no token in the body, and the new state is an ordinary foldable state
  (`lty_uok` premise).
- **End of an outer lifetime.**
  - Every element whose lifetime is part of `κo` (and its parents) has count ≥ 1 while the
    state is opened. `type_endlft` needs count 0 at the head element, so it cannot end any of
    them (syntactic).
  - Semantically, the stored `@[κ0]` of each such element cannot be withdrawn while a token
    exists, so `[†κo]` is unreachable.
  - Elements not bumped can be ended freely; atoms are exclusive (prev §1.6).
- **Lender fold-back.** Every state of every body must provide the leaf view and be unblockable
  at `[†κp]`. Opened states do so vacuously, by `lft_open_dead` with `κo ⊑ κp` from `pat_ok`
  (§2.4). Nested lenders reach the same case through the nested membership condition. This is
  the only place where the "contents can be anything" freedom is paid for, and it is paid by
  the tokens.
- **Give-up / resolution.**
  - Excluded by `lty_nopen` (§2.6).
  - Without the exclusion it would still be sound: the prophecy would be fixed to a denotation
    that includes the current (possibly junk) contents, and the lender would never get the body
    back, since `κ` never ends. It is only useless.
- **Unrelated `endlft α`** (blocked leaves inside the contents): the existing unblock through the
  access, with one more step case.
- **Leaks**: as in prev §1.7.
- **Byte prophecies**: §2.7.

---

## 5. Comparison

### 5.1 With the previous plan (`opened-lty-plan.md`)

| | previous plan (stage C/D) | this plan (C') |
|---|---|---|
| where | only along owned paths, the opened root `&uniq` itself; nested only by explicit bubbling (open outer, then inner) | any `OfTy` leaf in any intact referent, any nesting depth |
| node | `OpenedLty lt ty κ κl : lty (uniq_borₛ 𝔄)`, replacing the `UniqLty` node | `OpenedLty lt ty κo κl : lty 𝔄`, replacing the leaf |
| borrow | opened (lifetime-logic accessor at `G := open_toks κl`); closer stored in the node | never opened; its state is `PatOpened`; tokens stored in the body |
| accessor | `proph_idx_bor_gen_acc` (proph_bor.v:771), since deleted upstream (constrained-prophecies.md §11) | the existing re-body accessor (`cpd_rebody_gen`) only |
| contents | owned by the node (box-pointee position) | in the body, at `Owned 0`, at an owned position (`UNone`) |
| rules below | the existing `PctxOwnedPath` rules via `POpened` counted as owned | the generic access; new move rule at `pctx_ukpos = UNone` |
| closing with blocked leaves | stage D (Coreable-like, high risk) | the same close rule (N5 (a)) |
| user O7 (b) (open any compound `UniqLty lt κ`) | required compound open plus Coreable close | superseded by the new scope ("no need to open anything that isn't an OfTy"); N6 says it would be nearly free here |

Superseded and to be deleted from the plan: prev §2 entirely, stage C/D, decisions O5–O8 and
O12. Stage A (§1 there) and stage B (§3, `Send` for `local_inv_ty`) stand unchanged. Section 1.3
here adds only `lft_open_dead`.

### 5.2 `Send` for `local_inv_ty`

**Nothing changes.**
- It uses the same stage-A tokens. They are held in `local_closer_ty`, outside any borrow, and
  opened with `llftl_bor_idx_acc_guarded` (lifetime/lifetime_full.v:2007, still present,
  checked) at `G := open_toks κl`.
- The two uses share the protocol and `lctx_lft_alive_count` / `llctx_release`.
- An opened local invariant and an opened leaf can coexist. Each holds its own token sets, and
  bumping the same key twice is fine.

### 5.3 With RefinedRust (RR review)

| | RefinedRust `OpenedLtype` at `Uniq` | VerusBelt C' |
|---|---|---|
| nesting below an intact `&mut` | no: strong updates bubble to the owned root; each enclosing `MutLtype` becomes Opened (references.v:979, RR review §2.3, §4.7) | yes: the enclosing borrows stay intact and are re-bodied |
| tokens | each Opened node keeps `llft_elt_toks κs` in its closer, returned by `Cpost` | one token set for `κo = ⊓` path lifetimes, *in the innermost body's state* |
| contents | owned at `Owned false`, outside the borrow; closer in a `logical_step` | in the body, at an owned position; no closer |
| why the lender is safe | the borrow is open; the lifetime cannot end (tokens) | the borrow is closed in an opened state, whose fold-back is vacuous (tokens) |
| weak updates of siblings while open | no (program_rules.v:1739) | yes (the referent is an ordinary body) |
| closing | stratification, `Cpre` by `prove_with_subtype`, `CoreableLtype` if blocked | an explicit rule; blocked leaves allowed (ordinary body states) |
| invariants (`ex_plain_t`) | yes (`Cpre`/`Cpost` iProps) | not needed (no such type; same-index conversions with pure obligations, N7) |
| arrays | no strong contexts below arrays (arrays.v:1758) | `PElem` on 1-element arrays |
| enums | "not flexible enough" (enum.v:316–320) | payload leaves; the variant fixed |

---

## 6. Staged plan

Each sub-stage ends with a clean build and a commit (memory: commit after a clean build).

**Prerequisite: stage A** (prev §4), 1,000–1,300 lines. It touches `lft_contexts.v`,
`programs.v`, `function.v` and `soundness.v`, not the place layer, so it can proceed in parallel
with byte prophecies. Add `lft_open_dead` (§1.2) to its `lft_count.v`.

**Stage B** (`local_inv_ty` `Send`) is independent, unchanged.

**Stage C'1: the node, the step, the access, open and close inside compound referents.**
About 1,800–2,400 lines. Risk: medium-high (breadth). Files:
- `lstate.v`: `PatOpened`, `pat_opened`, `pat_blk_lfts`, `norm_pat`; about 50 lines.
- `ltype.v`:
  - the constructor, `opened_node`, every fixpoint and `lty_ind'`;
  - the vacuous cases of the 7 fold-back lemmas (§2.4);
  - `lty_nopen`;
  - about 700–900 lines in total. The `UnionFieldLty` addition is the reference: "a case in
    every definition and lemma that has a `SumLty`/`PSum` case" (unions.md §9 U3).
- `uniq_util.v`: the `norm_pat` and leaf-view cases; about 50 lines.
- `lpath.v`: `POpened` and every `pctx_*` function and plug law; about 400–600 lines.
- `lty_wf.v`: about 100–150 lines.
- `pctx_acc.v`: the function cases, `pctx_acc_opened`; about 150 lines.
- `place_*.v`: fixpoint cases; `lty_nopen` premises; about 150 lines.
- New `typing/place_opened.v`: `type_open_leaf_instr`, `type_close_instr` (Owned-hole case),
  `type_move_place_uniq_instr`; about 400 lines.
- Examples 2, 3, 4, 6 in a new `examples/opened.v`.

**Stage C'2: the whole referent.** About 400–600 lines. Risk: medium-high:
- `cpd_open_uniq` / `cpd_close_uniq`;
- the `inl`-refinement exception (§2.5);
- the Uniq-hole cases of open and close;
- example 1.

**Stage C'3: arrays, unions, same-index changes.** About 500–900 lines. Risk: medium:
- `PElem` example 5 (no new code expected beyond cases);
- `PUnion` cases (N9);
- N7: the relaxed fold premise in `pctx_gcloser`/`pctx_acc`/`type_change_vplace_instr`,
  `pctx_wty_strong_same`;
- the generalized memcpy-move;
- regenerate `design_docs/interface.md`; a design doc `design_docs/opened-leaves.md`.

**Total C'**: about 2,700–3,900 lines (I say 3,000–4,000 to allow for proof friction).

**Sequencing with byte prophecies.** P0–P2 are in progress on the same files: `ltype.v`
(`ltype_bown`), `uniq_util.v` (blocked leaves with byte equalizers) and `pctx_acc.v` (closers).
- Start C'1 after P2 has merged, and add the `OpenedLty` case to `ltype_bown` then (§2.7). This
  is decision N12.
- If C' goes first, B3 gains one more transparent case.

**Risks.**
1. The breadth of the new constructor and step (mechanical but large).
2. The whole-referent compound at a leaf refinement (C'2).
3. The relaxed fold premise (C'3): it touches the central closer statement.
4. Timeless/later bookkeeping of the guard inside bodies (§1.2), *(expected)* fine.
5. Stage A's own risks (the keyed protocol mixin, prev O1).

---

## 7. Decisions for the user

- **N1. Where the opened contents live.**
  - (a) in the body, with the tokens (§2.1);
  - (b) with the owner, outside the body, as the brief's candidate (§2.10).

  **Recommended: (a).** It needs no pin relaxation, no second access route and no B3
  exception, and it uses one accessor.
- **N2. Data of the pattern.**
  - (a) `PatOpened κo κl p`; the node interpretation takes the tokens' data from the pattern;
  - (b) `PatOpened p`, with `κo κl` only in the place type.

  **Recommended: (a).** The lender's lemmas are generic in the pinned pattern and need `κo ⊑ κp`
  from `pat_ok`. This is the `PatBlocked α` precedent.
- **N3. Which lifetime the tokens guard.**
  - (a) any `κo` with `lctx_lft_incl E L κo (pctx_blft K)`, bumping the elements for `κo`; the
    default is `κo := pctx_blft K`, all enclosing borrows;
  - (b) exactly `pctx_blft K`;
  - (c) only the innermost borrow's lifetime. This is unsound for nesting (§2.4), so it is not
    an option.

  **Recommended: (a).** For instance `κo := ϝ` bumps only the function's element when every
  path lifetime outlives `ϝ` (the parameters' borrows).
- **N4. Resolution or give-up of a borrow with an opened node in its referent.**
  - (a) forbid (`lty_nopen`);
  - (b) allow (sound, but a dead end);
  - (c) a closing-value prophecy (needs N1 (b)).

  **Recommended: (a).**
- **N5. Closing.**
  - (a) `OpenedLty lt ty κo κl ⇝ lt` for any foldable `lt` with `lty_fold lt = ty` (blocked
    leaves allowed);
  - (b) only from `OfTy ty`.

  **Recommended: (a).** It is the same proof; it covers the `get_unchecked_mut` pattern.
- **N6. Opening.**
  - (a) only `OfTy ty` leaves (the user's scope);
  - (b) any foldable subplace `lt` (`lt ⇝ OpenedLty lt (lty_fold lt) …`), at the same proof
    cost inside compound referents (and C'2 for the whole referent).

  **Recommended: (a) as asked.** (b) only if an example needs it.
- **N7. Same-index type changes inside an opened node.**
  - (a) support them, by relaxing the generic closer's fold premise to
    `pctx_ukpos K = UNone ∨ lty_fold lt' = lty_fold lt`, with `pctx_wty_strong_same`;
  - (b) not in C' (only `Moved` and same-type writes).

  **Recommended: (a), in C'3.** The brief lists "type-changing writes with same syn type allowed
  below".
- **N8. Moves below `&uniq`.**
  - (a) a new `type_move_place_uniq_instr` for `pctx_ukpos K = UNone`, keeping
    `type_move_place_instr`;
  - (b) replace `type_move_place_instr` by it (one rule; heavier proof for owned paths).

  **Recommended: (b)** (eager deletion), if the generic-access proof is not slower to apply.
  Otherwise (a).
- **N9. Unions.**
  - (a) include `PUnion`/`UnionFieldLty` cases (it mirrors `PSum`; it gives `Moved` union
    fields below `&uniq` inside an opened node);
  - (b) leave them for later.

  **Recommended: (a).**
- **N10. Opened elements in arrays of more than one element** (from joins).
  - (a) allowed, closed per element after a split;
  - (b) forbidden by `lty_wf`;
  - (c) a multi-release close.

  **Recommended: (a).**
- **N11. The previous plan.** Delete prev §2, stage C/D and O5–O8/O12, and point the plan to
  this document. Stage A and stage B stand. **Recommended: yes.**
- **N12. Order.** Stage A now (it is independent of byte prophecies). C' after byte-prophecies P2
  has merged. B whenever. **Recommended: yes.**
- **N13. Placement.**
  - (a) `OpenedLty` only strictly inside borrow referents, not in views, resolved positions or
    opened contents, `Sized`;
  - (b) also allow it at owned positions (meaningless there).

  **Recommended: (a).**
- **N14. Blocked lifetimes of an opened pattern.**
  - (a) `κo :: pat_blk_lfts p` (the contents' blocked leaves also count);
  - (b) `[κo]` only (inside, reborrows need not be included in the enclosing lifetimes).

  **Recommended: (a).** It matches Rust and `pctx_blft`, and it is what makes the general close
  (N5 (a)) need no extra `pat_ok` premise.

---

## 8. Checked and expected

**Checked:**
- `lft_open_dead`, `lft_open_dead_later`, `lft_open_blocked_owned` and `lft_open_rblocked_owned`
  compile (abstract form, `olty-nested-scratch/opened_dead.v`).
- The definitions cited, read in this pass:
  - `cpd_own`, `cpd_gbody`, `cpd_body`, `cpd_contents`, `uniq_gbody`, `leaf_node`,
    `leaf_contents`;
  - `pat_ok`, `pat_blk_lfts`, `norm_pat`, `ltype_own_gcp` (Uniq compound cases), `lty_uok`,
    `lty_uknode`, `lty_wfg`;
  - `pctx_blft`, `pctx_blft_incl`, `pat_ok_blft`, `pctx_gcloser`, `cpd_rebody_gen`;
  - `pctx_wty`, `type_write_place_instr`, `type_move_place_instr`, `type_giveup_vplace_uniq_instr`,
    `tctx_drop_vplace_uniq`, `type_endlft`, `cpd_unfold_uniq_gen`, `PElem` (1-element arrays),
    and `pctx_retype` (the `PSum` precedent).
- `proph_idx_bor_gen_acc` no longer exists (util/proph_bor.v has `_rsv_acc` :122, `_tok_acc`
  :154, `_acc_rebody_rsv` :176, `_rsv_acc_rebody_ext` :254).
- `llftl_bor_idx_acc_guarded` (lifetime_full.v:2007) still exists.

**Expected:**
- the vacuous cases in each fold-back induction, including the later and guard bookkeeping
  inside bodies;
- `cpd_open_uniq`/`cpd_close_uniq` and the `inl` exception;
- the relaxed fold premise (N7);
- the sizes;
- that no other rule silently relies on "nothing owned-only below `PUniq`" beyond those found
  (`lty_uok`/`lty_wf` should catch them as proof failures).

## 9. Resolution in opened contents (branch `resolve-opened`)

Principle: below an opened node one can do what one can do in an owned place. Resolution and
overwriting a resolved leaf now work there.

- **Position.** A resolved leaf `OfRes ty` is well-formed in the contents of an opened node at a
  position that is not fat (`lty_wknode`, `lty_bknode`: kinds `UNone`, `UIn`, `URoot`), as a
  moved-out leaf. Its byte-mode interpretation was already `res_bleaf` (the frozen bytes of its
  value and its resolved ownership); its byte observation (`ltype_bown_obs_gen`) is
  `bytes_frz_pbrel`, the same as for an unblocked leaf, so the lender's final bytes are related to
  the value as for `OfTy ty`. Closing still requires contents of the folded type (`OfTy ty`
  after the write), so a resolved leaf is never folded back for a lender.
- **Rule.** `type_resolve_place_instr` takes `PctxMovable K` instead of `PctxOwnedPath K`
  (`pctx_owned_movable`). `pctx_res` has a third constructor, `pctx_res_open K`: `lty_res` at the
  hole, which is in `Owned` mode there (`pctx_kind_owned`, `pctx_gmovable_uend`), reached by the
  access to the hole (`vroot_acc_gen`); it takes `S k` steps (the first gives the later credits of
  the access) and needs `lctx_lft_alive E L (pctx_alv K lt)`, and that the new place type keeps
  the folded type, the refinement and the blocked lifetimes (the closer of the access). The
  owned constructor `pctx_res_own n K` now carries `PctxOwnedPath K` (the old rule required it of
  the whole context), so every old use of the rule is still one.
- **Write.** `pctx_wty_res ty : pctx_wty K (OfRes ty) ty K (pctx_set K)`, `lty_wres_res` (nothing
  to resolve: the value was resolved; its resolved ownership is dropped), on owned paths and in
  opened contents (`wp_vplace_wacc_res`).
- **Read.** `type_read_place_instr` reads a resolved leaf of a `ResOwn` type wherever it is
  well-formed: on an owned path as before (`wp_vplace_racc_ores`), in opened contents through the
  access to the hole (`wp_vplace_racc_noshr`, whose premise is now `lty_nores lt ∨ pctx_uend K =
  None`; `pctx_uend_res`). The lemmas `lty_wfg_ofres_uniq` and `pctx_owned_of_ofres` (no resolved
  leaf below a unique borrow) no longer hold and are deleted; `lty_wfg_ofres_inv` gives
  `wp_resok s` (owned part, or opened contents at `UIn`/`URoot`).
- **Example.** `examples/resolve_opened.v`: `&mut i32` opened, resolved, written, closed; and
  the field `p.1` of `p: &mut (i32, i32)` likewise.
