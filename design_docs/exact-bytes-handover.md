# Brief: VerusBelt "exact bytes", stages S2–S5 (one WIP chain, then ONE clean full build), then S6

You continue an implementation in progress. Read these first, completely:
- `~/verus-belt/verus-belt-tools/AGENT-WORKFLOW.md` (build procedure, §8 waiting,
  §10 no edits while make runs, §11 comment style: comments describe the code as it is, no
  references to stages/decisions/plans/history, §12 interface scope).
- The design doc `design_docs/exact-bytes.md` in the worktree (sections 2–4, 7.3).

## Worktree and rules
- Work ONLY in `~/verus-belt-exactbytes`, branch `exact-bytes`.
  Never touch memory-model, the main checkout, other worktrees, or untracked user files.
- Commit with explicit paths (never `git add -A`/`git add .`, never build artefacts); push to
  `share` only (`git push share exact-bytes`), never `origin`. WIP commits that do not build are
  fine if labeled `WIP (does not build): ...`; push at least every few hours.
- `eval $(opam env --switch=verusbelt --set-switch)` first. One make target at a time; never edit
  `.v` files while make runs; never kill make/coqc you did not start; never `pkill -f` with a
  pattern contained in your own command line. Full build: `make -j8` (about 40 min).
  Use `coq-goals FILE LINE` (`~/verus-belt-tools/coq-goals`) and `.vos`
  builds while iterating.
- Accepted axioms only (eq_rect_eq, funext, Classical_Prop.classic). No `Admitted`/`admit` in
  the commit that ends the chain.
- The user approved the doc's recommendations E-1..E-10 (a) and the public shape changes listed
  in §3.4 "Shape changes". Any OTHER public statement change (beyond weaker premises / more
  precise posts) needs approval: STOP and report with options. If a statement turns out
  unprovable, STOP and report; do not weaken silently.
- Delete superseded code eagerly when it becomes unused (S6 will delete the doc's list).

## Practical tips (learned the hard way)
- Never pipe `make` into `head` (SIGPIPE kills make silently); write the log to a file and grep it.
- Background shells need `eval $(opam env --switch=verusbelt --set-switch)` in the same command.
- `make -k -j8 > /tmp/LOG 2>&1` then `grep -B1 -A8 '^Error' /tmp/LOG`. A full rebuild after a
  change in lstate.v/ltype.v takes 10–40 min; single files with `make path/F.vo`.
- `/tmp/eb/coqt.sh FILE` compiles a scratch file against the worktree's built .vo files.

## What is already done (S1, committed as 4f3587d on exact-bytes, pushed)
In `typing/lstate.v` (read it): layout offsets moved there (`enum_ly`, `enum_offsets`,
`struct_offsets`, `tstruct_goffsets`, `struct_goffsets`); `psum_at_offset`; and the masks:
- `prfn_bmask r n π : list (option fbyte)` — for a region of `n` bytes of refinement `r`,
  `Some b` at the positions of its prophetic leaves (`PlaceProph _ _ fb`, fitted: `fit n (fb π)`),
  `None` elsewhere; children at their layout offsets (struct fields at `fslot u r'`, i.e. the
  tail of an unsized struct at the size of its value); pointers (box, uniq) end the region.
  Struct/slice nodes are `fill_fields (zip offsets masks) (replicate n None)`, enum/union
  `bmask_at o mask (replicate n None)` (= `list_inserts`).
- `bover mk bs`, `prfn_breg r bs π := bover (prfn_bmask r (length bs) π) bs`,
  `uover chs rc o mk`, `prfn_uchunks rc s π`.
- `prfn_den` box case: `((l', prfn_breg r' bs π), prfn_den r' π)`; union case:
  `(prfn_uchunks s.1 s.2 π, psum_ponly …)`. Laws: `length_prfn_bmask`, `bover_none`,
  `uover_none`, `prfn_breg_length`, `prfn_den_union`, `prfn_den_box`; in bytes_layout.v
  `prfn_sval_bmask`, `fill_fields_none`, `list_inserts_replicate_none`.
In `typing/lpath.v`: `pctx_in_region`, `pctx_hole_offset`, `pctx_bset K x o fb`, `pctx_bget K n x`,
`pctx_wset`, `pctx_bset_length`, `pctx_get_bset`.
Drafts of pure lemmas you will need (tested against an earlier copy; adapt names):
`/tmp/eb/t2/Blaws.v` (`bover_inserts`, `bover_fill_fields`), `/tmp/eb/t2/Bdep.v`
(`prfn_bmask_dep`: the mask depends only on reserved variables — needed for `prfn_bdep`-style
facts), `/tmp/eb/bl_bexact.v` (`prfn_bexact`, `prfn_den_bt_exact`, for bytes_layout.v).

## Design to implement (decisions already taken; record any deviation in the doc's final
"Deviations" section, which you create at the end of design_docs/exact-bytes.md)
1. Pins (S2), in `typing/ltype.v` and `typing/pctx_acc.v`:
   - `own_node`: child at a tree, `∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = prfn_breg r' bs π⌝ ∗ child r' tπ' …`;
     `ltype_own_ogcp (OwnPtrLty n lt') (Owned m)` uses `ltype_obown o c true lt' (m+1) (pat_own p)` as child.
     `own_bnode` gets the same pin (so `ltype_own_bown` stays an equivalence).
   - `union_node`/`union_bnode`: the field at a tree with
     `∀ π, union_merge UL 𝔅l s.1 i (bt_bytes (tπ' π)) = prfn_uchunks s.1 s.2 π`
     (chunk-relative: a union does not record its padding; `urest_ok` stays).
     `ltype_own_ogcp (UnionFieldLty …) (Owned m)` uses `ltype_obown` as child.
   - `vroot_own (OwnPtrLty …)` and `own_nval`/`lty_vown`: pointee at a tree with the pin.
   - F1: `moved_bleaf`/`moved_leaf` require `moved_wit` only in bodies (`o = true`); check every
     o=false caller of `ltype_bown_obs(_keep/_gen)` can't meet a `Moved` leaf (they come from
     `lty_uok`), adjust the lemma's hypotheses if needed (internal lemma).
   - F2: normalize `PlaceGhostB x₀` to `syn_vbsize x₀` (sized: unchanged up to `syn_vbsize_sized`)
     if the pin at a blocked unsized tail/pointee needs it; else record why not.
   - Exactness: `prfn_bexact` + `prfn_den_bt_exact` (bytes_layout.v), `prfn_bok` gets
     `∀ π, prfn_bexact r (tπ π) π`; nested unique borrows: carry exactness of the referent tree
     outside the laters in `uniq_bnode`/`uniq_node` (next to `prfn_bdep`) and/or in `cpd_state`,
     so that `ltype_bown_exact : ltype_obown … r tπ … ⊢ ⌜∀ π, prfn_bexact r (tπ π) π⌝` holds.
2. Accessor at trees (S3). Recommended abstraction (it keeps proofs local):
   `ltype_own_at o c v lt m p r fb …` := `∃ tπ, ltype_obown … r tπ … ∗ ⌜∀π, bt_bytes (tπ π) = prfn_breg r fb π⌝`
   ("the place at its recorded bytes fb"), with per-node equivalences (struct/tstruct, sum,
   union — where the union pin becomes a pure fact on (rc, fb) —, box child = pointer bytes are fb,
   slices, opened, leaves, ShrBlocked compound). Then:
   - `ltype_own_gplug` (15 files use it, all on the pointee of the root box) gets a bytes form:
     hole at `ltype_own_at … (hole bytes)` ∗ a frame that only reads the root bytes outside the hole,
     so that closing at `pctx_bset K x 0 fb` with a new hole at `fb` is frame-preserving.
   - `pctx_gcloser`/`pctx_vcloser`/`pctx_vfcloser`/`vplace_wcloser` take the new hole bytes `fb`
     (hole given back in bytes form in Owned kind) and close the root at `pctx_bset K x 0 fb`.
   - The accesses provide the old hole bytes `fbh` with `⌜pctx_bset K x 0 fbh = x⌝`: this is a
     SEMANTIC fact (from the pins), not a pure law — `pctx_bset K x 0 (bget)` is not the identity
     in general because a union's chunks and the enclosing box's bytes are both recorded
     (their agreement comes from the two pins, F6). Holes in Uniq kind (whole referent) need no bytes.
   - The mask plug law you will need (pure, by induction on K, needs only
     "hole slot fits in each ancestor's child slot" bounds and sibling-slot disjointness; note
     `list_inserts s (list_inserts h Z C) B = list_inserts (s+h) Z (list_inserts s C B)` needs only
     `h + |Z| ≤ |C|`): mask of `pctx_rfn K x' r'` = `list_inserts (pctx_hole_offset K x) (mask r') (mask of pctx_rfn K x r)`;
     masks do not read bytes/chunks, so `pctx_bset` does not change them.
3. Conversions (S4): `vplace_conv` and variants take/return the hole in bytes form with the same
   bytes (`vplace_bconv` for R4, which changes bytes). The generic `type_change_vplace*` rules build on them.
4. Keep every public rule statement unchanged in S2–S4 (S5 changes the approved ones). If
   keeping a statement unchanged is impossible before S5, say so in your report.

## Report (via your final message)
Commits (hashes), build time, what is done, what remains, any deviation from the doc, any
blocker or design question (with options and a recommendation), and an honest estimate of the
remaining work. If you run low on context, commit+push WIP and write a precise handover note
(what file/lemma you were in, what is next) in your report.


## UPDATE (user decisions after the first S2 attempt) — these override the text above
- A first agent did WIP commit `ebfc4b4` (on top of S1 `4f3587d`): `prfn_bexact`/`prfn_den_bt_exact`
  in bytes_layout.v; `lookup_bover`/`bover_inserts`/`bover_fill_fields` in lstate.v; pins in
  `own_node`/`own_bnode` and `union_node`/`union_bnode` (`ufield_ok`, `ufield_pin`); tree-level
  depth-monotonicity lemmas and `ltype_own_owned_split` derived from `ltype_obown_split`.
  ltype.v compiles up to about line 4451 (`bt_bytes (y ?M)` not found). Its notes are in
  design_docs/exact-bytes.md §8.2 — read them. General recipe it found: for each broken
  `ltype_own_ogcp` induction lemma, prove the `ltype_obown` (tree) form and derive the other via
  `ltype_own_bown`.
- **F1 decision (APPROVED public change):** the doc's "moved_wit only at o = true" is unsound
  (`ltype_obown_split` relates o=false and o=true). Instead `moved_wit` STAYS UNCONDITIONAL, and R1
  (`type_unfold_{v,o}place_union_moved_instr`) keeps its premises and program (`Seq Skip Skip`);
  its post additionally records a byte witness of the junk value:
  `∀ fb, (∀ π, pbrel (vπ w π) fb) → post -[(<x with union_put i … w, with fb merged into the union's
  chunks at union_offset i, and the union's new bytes written into the enclosing boxes up to the nearest
  pointer via pctx_bset>, x.2)]`. Helper names are yours. Record it in the doc's §8.
- **Closers:** the "keep"/"write" modes of §8.2 (keep closes at x itself with the new hole's tree bytes
  = old tree bytes overlaid with the new mask and old prophetic positions still prophetic; write closes at
  `pctx_bset K x 0 fb`) need no approval. Do not rely on `pctx_bset K x 0 fbh = x` as a semantic fact.
- **Staging:** S2–S5 land as ONE WIP chain on `exact-bytes`, ending in a single clean full build (push
  labeled WIP commits regularly). S5 = the approved rule statement changes of doc §3.2/§3.4 (writes,
  memcpys, U-6, R3, R4, R1 above, folds exact, Blocked unblocks with `vplace_blk_finb`, resolution without
  `lty_bfree`) and the examples (use `tyapply`/`tyexact`; Skip counts never matter; slices need Sized
  elements). After the clean build of S2–S5, continue with S6 (deletions of doc §5.1: lty_bfree/prfn_bfree,
  lty_nounion/prfn_nounion, beq/≈ᵦ/bx_erase/syn_nobox, prfn_sden, box_refold, res_upers premise, `_b`/`_beq`
  forms; `lty_shrinb false` with boxes/unions; exact shared values) ending in a clean full build.
- Any further public statement shape change beyond the approved list, or any flag turning out false:
  STOP and report with options.
- Do NOT do the merge into memory-model; stop after S6 (or earlier if blocked) and report.

## UPDATE 2 (second agent's handover, HEAD d8a9da6) — read design_docs/exact-bytes.md §8.3 first
- S2 mostly in place; `make -j8` succeeds at HEAD but with 7 admitted proofs marked `WIP-S3/S4/S5`
  (`grep -n WIP-S src/lambda_verus/typing/*.v`): lpath.v `ltype_own_gplug` box+union cases (S3),
  pctx_acc.v `pctx_acc_own`, `pctx_acc_union` (S3), slice_own_place.v `ownptr_fat_conv` (S4),
  place_share_comp.v box case of `cunblk_vown_gen` (S4), place_union.v `union_ofty_unfold_moved_own`
  (S5; false as stated — must take a witness fb of w, then R1 changes as approved).
- F2 done (PlaceGhostB normalized to syn_vbsize; bfit kept for examples/union.v).
- S2 leftovers: pins in vroot_own/own_nval/lty_vown; prfn_bok with prfn_bexact; ltype_bown_exact;
  pure tree-length lemma (needs `length fbs = syn_vbsize x` in rshr_blocked_owned_b and its producers).
- S3 plan (refined in §8.3): `ltype_own_at`; mask plug law by induction on K (list lemmas already in
  lpath.v: list_inserts_twice, list_lookup_inserts_out, list_inserts_comm, fill_fields_replace);
  tree-form gplug with frame-change lemmas; `pctx_gcloser` with `ob: option (list fbyte)`
  (None = keep, Some fb = write), step lemmas, vroot_acc_*, vplace closers.
- Scratch helpers in /tmp/eb: mkpre.sh, chk.sh/chk1.sh (check line ranges of ltype.v fast), timefile.sh.

## UPDATE 3 (third agent's handover, HEAD 97aeaa6) — read doc §8.4 first
- New file typing/bmask_plug.v (in _CoqProject, builds, no admits): `prfn_bmask_plug` (mask plug law),
  `pctx_hslot`, `pctx_hfits`, `pctx_hfits_valid` (from ptr_valid_range of the region), `pctx_rfn_bset`,
  `pctx_hole_offset_bset`, pin maintenance `bpin_write/bpin_keep/upin_write/upin_keep`, `bmask_incl`.
  Nothing imports it yet; the rest is as at d8a9da6 (7 admits marked WIP-S3/S4/S5).
- Rule out pathological types by VALIDITY (ptr_valid_range of the region), not by changing lty_wf.
- `ltype_own_gplug` is false as stated with pins: replace it by a tree-level open lemma + closing wand
  (frame at trees); its callers need tree-form hole conversions.
- Next steps, in order: (1) `ltype_bown_len` (tree length = syn_vbsize of witness; strengthen rblk_owned_b,
  rshr_blocked_owned_b, shrblk_facts at unsized compound, check res_bleaf; update producers);
  (2) tree-level open/close replacing ltype_own_gplug; (3) tree-level pctx_gacc_stmt/pctx_gcloser with
  ob mode (keep/write), the 12 step lemmas, vroot_acc_*, vcloser/vfcloser/wcloser; (4) root pins in
  vroot_own/own_nval/lty_vown; (5) S4; (6) S5, clean build, S6.

## UPDATE 4 (fourth agent's handover, HEAD 46efa13) — read doc §8.5 first
- Done: `ltype_bown_len` (bown_obs.v, needs only ptr_valid_range at the value size); exact lengths in
  shr_blocked_owned_b, rshr_blocked_owned_b, rblk_owned_b, prfn_blen; tree-byte plug lemmas
  bt_fill_replace/bt_mid_replace/bt_app_replace_l/r/bt_ptr_replace and `ltype_own_at` with laws
  (own_node_at, ltype_own_at_own, ltype_own_at_len, ltype_obown_at) in bmask_plug.v.
- Still 7 admits (WIP-S3/S4/S5). Next: STEP 2 = tree-level frame `pctx_obgown` + equivalence
  `ltype_obown (plug) tπ ⊣⊢ ∃ tπh, hole ∗ frame`, keep/write frame-change lemmas, port the ~37
  `ltype_own_gplug` uses; then steps (3)–(6) of UPDATE 3.

## UPDATE 5 (fifth agent's handover, HEAD 488f1e8) — read doc §8.6 first
- New file typing/pctx_tree.v (no admits): tree-level frame `pctx_obgown`, open/close
  (`ltype_obown_gplug_open/close`, `ltype_obown_plug_hole`, `pctx_obgown_self`), frame change
  `pctx_obgown_change` (keep ob=None / write ob=Some fb), Owned-level API (`pctx_obgownx`,
  `ltype_own_gplug_open/close`, `pctx_obgownx_change`, frame facts, `wp_pctx_bexpr`...).
- Ported to it: place_own.v, place_fat.v, place_sum.v (their keep conditions admitted, WIP-S4/S5).
- 14 WIP-S admits now (`grep -n WIP-S src/lambda_verus/typing/*.v`). Builds (make -k -j8 ok).
- Next, in order: (1) port remaining ltype_own_gplug callers (place_read, place_share, uniq_drop,
  place_res_ops, place_res_rslv, place_share_comp; retyping ones place_res, place_write, place_forget,
  place_forget_gen need a retype form of pctx_obgown_change), delete ltype_own_gplug; (2) a
  "same tree bytes and same masks" variant of pctx_obgown_change for S4 conversions; (3) UPDATE 3 steps
  (3)–(6): tree-level pctx_gcloser + step lemmas, root pins vroot_own/own_nval/lty_vown, S4, S5,
  clean build, S6.

## UPDATE 6 (user decision on the uninit forget rules, after HEAD 65192c2)
- Option (a) APPROVED: `type_forget_oplace_uninit_instr`, `type_forget_oplace_uninit_gen_instr`
  (and internal `tctx_oplace_moved_uninit`) get the R4-shaped post
  `∀ bs, length bs = … → post -[(pctx_bset (POwn n (pctx_retype K _)) (…reset…) 0 (inr <$> bs), …)]`,
  exact for cell-free places (add an exact cell-free corollary if cheap). Record in doc §8.
- This handover file is now committed at design_docs/exact-bytes-handover.md; use and update THIS
  copy (not /tmp/eb/brief_s2.md). Drafts and scratch helpers are under design_docs/exact-bytes-drafts/
  (not built). /tmp/eb may disappear.
- Remaining items: last ltype_own_gplug caller (forget_gen) then delete ltype_own_gplug; tree-level
  pctx_gcloser (keep/write) + 12 step lemmas + vroot_acc_* + pctx_vcloser/vfcloser/vplace_wcloser; root
  pins in vroot_own/own_nval/lty_vown; S4; S5 incl. R1 and the forget rules; single clean build; S6.

## UPDATE 7 (seventh agent's handover) — read doc §8.8 first
- Done: forget rules with the approved R4-shaped posts (option (a)), both sized and general, and
  the internal `tctx_oplace_moved_uninit`, all without admits; examples place_forget.v/drop_box.v
  updated. Write-mode retyping in pctx_retype.v (`pctx_obgown_retype_gen`, `hole_rcond`,
  `ltype_obown_gplug_close_retype`, `ltype_obown_ofty_plain`). `ltype_own_gplug` deleted.
- Full `make -k -j8` succeeds (24 min) with 16 admitted lemmas (17 `WIP-S` markers:
  `grep -n WIP-S src/lambda_verus/typing/*.v`).
- Next, in order: (1) tree-level `pctx_gcloser`/`pctx_gacc_res` with an `ob` (keep/write) mode:
  the access gives the hole at its tree `tπh` when its kind is `Owned` (Uniq kind: no bytes), the
  closer takes the new hole at a tree with `hole_cond ob` and closes at `pctx_xset K x ob`; then the
  12 step lemmas (`pctx_acc_own`, `pctx_acc_union` are the admitted ones), `vroot_acc_*`,
  `pctx_vcloser`/`pctx_vfcloser`/`vplace_wcloser`; (2) root pins in `vroot_own`/`own_nval`/
  `lty_vown` (the forget posts already write the root bytes); (3) S4 conversions at trees
  (`pctx_obgown_change_same`); (4) S5 incl. the write rules (place_write.v: use
  `pctx_obgown_retype_gen` / `pctx_obgownx_change` with `ob = Some fb`, fb the frozen bytes of the
  stored value) and R1; clean build; S6.

## UPDATE 8 (eighth agent's handover) — read doc §8.9 first
- Done: the tree-level accessor (pctx_acc.v): `pctx_gacc_stmt`/`pctx_gacc_res`/`pctx_gcloser` with
  `ob` (keep/write), `hole_bown`/`hole_ok`/`pctx_rbytes`, pointer cells at their bytes
  (`pctx_bptrs`), all step lemmas proven (`pctx_acc_own` and `pctx_acc_union` are no longer admitted),
  `vroot_bacc_*` and `pctx_vbcloser`/`pctx_vbacc_res` proven. `PctxNoRef` generalizes the frame lemmas.
- One admitted bridge `pctx_vbacc_res_fres` (old Owned-level closer from the tree-level one) keeps the
  ~16 caller files (grep `vroot_acc\|pctx_vcloser\|pctx_vfcloser\|vplace_wcloser`) unchanged.
- Next, in order: (1) port the callers of `vroot_acc*`/`pctx_vacc_(f)res` to `vroot_bacc*`/
  `pctx_vbacc_res` (they need a wp lemma for `pctx_vbptrs`: copy `pctx_vptrs_pe_wp`/`pctx_ptrs_pe_wp`
  with `ptr_vcell_at` — `pctx_ptrs_bptrs`/`pctx_bptrs_ptrs` exist — and the sized/non-fat variants
  of `vroot_acc`), giving their new holes at trees (`hole_cond None` for reads/moves/shares, `Some fb`
  for writes); then delete the bridge and the old closers; (2) root pins in `vroot_own`/`own_nval`/
  `lty_vown` (the closers already close at `pctx_vrfn K (pctx_xset K x ob)`); (3) S4; (4) S5; clean
  build; S6.
- Scratch helpers used: /tmp/eb/w/{chk.sh,chkt.sh,chkt2.sh,mkpre.sh} (Pre modules of pctx_acc.v
  prefixes; copies in design_docs/exact-bytes-drafts/ are the older ones).

## UPDATE 9 (ninth agent's handover) — read doc §8.10 first
- Done: `hole_cond None` also accepts same bytes and masks (`hole_same`, `hole_cond_same`); tools for
  callers at byte trees (cells at bytes `wp_pctx_vbptrs*`, sized `vroot_bacc*`, `ltype_obown_sized`);
  ported to `vroot_bacc*`: place_share.v, place_read.v (`wp_vplace_racc_noshr`), place_two_phase.v,
  place_puniq.v borrows (`pctx_beval` at bytes). The bridge `pctx_vbacc_res_fres` (WIP-S3) stays for
  the callers listed in §8.10. Scratch helper for closer calls: design_docs/exact-bytes-drafts/port.py
  (`port_call`: adds `None tπh'` and the `hole_ok` premise/goal).
- Next, in order: (1) mechanical callers left: place_pshr.v:875, place_forget.v:295, the Uniq-mode
  unblock place_puniq.v ~1799 and the ShrBlocked one ~1909 (Uniq parts); (2) tree-level
  `crleaf_read_gen` (place_read.v) for `vroot_acc_cpd(_fat)` and place_share_comp.v; (3) S4: conversions
  (`vplace_conv*`, `fhole_conv`) at trees, then their callers (place_opened, place_slice_uniq,
  place_puniq:183, place_fat, place_deep sums, place_res_rslv) and the WIP-S4 admits; (4) S5: writes
  (`vplace_leaf_acc`/`wp_vplace_wacc` in write mode, `Some fb`), Blocked unblocks (`vplace_blk_finb`),
  R1; delete the bridge and the old closers (`pctx_vacc_(f)res`, `pctx_vcloser`, `pctx_vfcloser`,
  `vroot_acc*`); root pins; clean build; S6.

## UPDATE 10 (tenth agent's handover) — read doc §8.11 first
- Done (no new admits; 13 admitted lemmas left, `grep -n WIP-S src/lambda_verus/typing/*.v`):
  the mechanical callers (place_pshr.v, place_forget.v `type_forget_place_instr` via
  `ltype_obown_fgw`, place_puniq.v Uniq-mode Blocked unblock and the shared-blocked unblock), the
  compound accesses at trees (place_read.v `vroot_bacc_cpd(_fat)`, `crleaf_bread_gen`; all callers
  in place_read.v/place_share_comp.v ported; the old `vroot_acc_cpd*`, `pctx_vccloser*`,
  `crleaf_read_gen` deleted), the compound unblocks at trees (`cunblk_bown_gen`; the two admits of
  place_share_comp.v are gone), and the start of S4 for owned roots (place_own.v `hole_bconv`,
  `tctx_oplace_change_bhole(_rel)`; structs, boxes, sums, resolved leaves ported).
- Left on the bridge `pctx_vbacc_res_fres`: the vplace conversions (`vplace_conv`, `vplace_conv_pre`,
  `vplace_sconv`, `vplace_conv_gen`, `vplace_conv_r`: place_puniq.v `vplace_ghost_change_pre`,
  place_slice_uniq.v, place_opened.v, place_fat.v, place_deep.v), place_res_rslv.v, the writes
  (place_write.v/place_memcpy.v/place_union.v), the Owned-mode Blocked unblocks (place_puniq.v ~1036,
  place_own.v `unblock_tctx_oplace`/~402: S5 `vplace_blk_finb`).
- Next, in order:
  (1) S4 owned roots: `fhole_conv` (slice_own_place.v) at trees — define it on `ltype_obown`
      with the new tree under `hole_cond None` (as `hole_bconv`), prove `ownptr_fat_conv` at trees
      (the box pin is kept by `pctx_obgown_change_same`/`pctx_obgown_change` at `K2`), port
      `tctx_oplace_own_slice_{un,}fold` and place_fat.v `tctx_oplace_change_fhole`/
      `vplace_ghost_oplace_fhole` (admits 1204/1244) with the tstruct/tail/slice instances; then delete
      the old `tctx_oplace_change_hole(_rel)` (place_own.v admits 126/168); `type_case_oplace`
      (place_sum.v:141: read the discriminant from `bytes_frz` keeping its bytes) and place_res.v
      (244/342).
  (2) S4 value roots: redefine `vplace_conv`/`vplace_conv_pre`/`vplace_sconv`/`vplace_conv_gen`/
      `vplace_conv_r` with the hole as `hole_bown false vf … tπh` and the new tree `tπh'` given before
      the token VS together with `⌜hole_ok (pctx_kind K (Owned 0) x) None r r' tπh tπh'⌝` (the closer
      `pctx_vbcloser_gen` takes `tπh'` up front); port the ~49 instances (Uniq-only ones need nothing
      in Owned mode; the Owned branches reuse the `hole_bconv` instances of (1)) and the generic rules
      (`vroot_bacc_gen` instead of `vroot_acc_gen`).
  (3) S5 (writes, `vplace_blk_finb` unblocks, R1), then delete the bridge and the old closers
      (`pctx_vacc_(f)res`, `pctx_vcloser`, `pctx_vfcloser`, `vroot_acc*`), root pins, clean build, S6.
- Full `make -k -j8` after the last change: about 14 min (incremental from place_own.v).

## UPDATE 11 (eleventh agent's handover) — read doc §8.12–§8.13 first
- Done (S4 for owned roots complete; 5 admitted lemmas left, `grep -n WIP-S src/lambda_verus/typing/*.v`:
  the bridge `pctx_vbacc_res_fres` (pctx_acc.v), `unblock_tctx_oplace` (place_own.v, S5),
  place_res_rslv.v resolution (S5), R1 place_union.v (S5), place_write.v (S5)):
  `fhole_conv` and `ownptr_fat_conv` at trees with all instances, `tctx_oplace_change_fhole`/
  `vplace_ghost_oplace_fhole`, `type_case_oplace`, `type_case_oplace_res`,
  `type_oplace_res_uniq_to_shr_instr`; old `tctx_oplace_change_hole(_rel)` and `ownptr_slice_own` deleted.
- S4 for value roots started with transitional `b` names (place_puniq.v): `vplace_bconv_pre`/
  `vplace_bconv`/`vplace_bsconv`, `vplace_bconv_sized`, `vplace_bconv(_pre)_of_uniq` (an old
  conversion is a tree one in Uniq mode), generic `vplace_ghost_bchange(_pre)`,
  `type_change_vplace_b(pre_)instr` (no bridge). Ported: struct, uniq (Owned), box (Owned) instances.
- Next, in order:
  (1) port the remaining `vplace_conv*` instances and their rules to the `b` forms (grep
      `vplace_ghost_change\b\|vplace_ghost_change_pre\|type_change_vplace_instr\|type_change_vplace_pre_instr\|vplace_conv_sized`):
      place_puniq.v (`vplace_ghost_change_pre` users), place_fat.v (`vplace_conv_own_fat`: Owned branch
      = `ownptr_fat_conv` at trees, `vplace_conv_uniq_fhole` and the tstruct uniq ones via `_of_uniq`),
      place_opened.v (`vplace_conv_r`), place_slice_uniq.v (`vplace_conv_gen`), slice_uniq_place.v,
      place_pshr.v, place_union.v, place_shrblk_conv.v, place_deep.v, place_proj_cases.v (rest).
      Recipe: Uniq-only instance → wrap with `vplace_bconv_of_uniq`; Owned branch → destruct the
      tree of the hole first, give `tπh'` with `hole_cond_same_bytes` (bytes from the leaf/node
      equations, masks by `cbn`/`prfn_bmask_inl`/`prfn_bmask_fields_in`), build the new tree from the
      frozen bytes (as `vplace_bconv_own_unfold`). The `_gen`/`_r` variants need `b` copies too.
  (2) delete the old definitions/rules and the bridge `pctx_vbacc_res_fres` (and `vroot_acc*`,
      `pctx_vacc_(f)res`, `pctx_vcloser`, `pctx_vfcloser` once unused), rename the `b` forms to the
      old names (examples use `type_change_vplace_instr`).
  (3) S5 (writes, `vplace_blk_finb` unblocks, R1), root pins, single clean build, S6.
- Full `make -k -j8` after a change in place_own.v: about 14 min.

## UPDATE 12 (twelfth agent's handover) — read doc §8.14 first
- Done (no new admits; still the 5 admitted lemmas of UPDATE 11; full `make -k -j8` clean apart from them, 17 min): S4 for value roots, except R1/R4.
  `vplace_conv_gen` and `vplace_conv_r` are redefined in place at byte trees (with their rules);
  `vhole_conv`, `uniq_hole_conv_slice/_asslice`, `opened_conv` take tree-level `Owned`
  conversions; sub-slice conversions at trees in place_slice.v (old Owned-level ones deleted);
  all remaining `vplace_conv` instances ported or wrapped (`vplace_bconv_of_uniq`);
  `type_case_vplace_deep` and the fat shares of place_fat.v moved off the bridge.
- Old forms still used: `vplace_conv`/`vplace_conv_sized` by the Uniq-only instances (through
  `vplace_bconv_of_uniq`), `vplace_conv_pre`/`type_change_vplace_pre_instr` by R1,
  `vplace_conv`/`type_change_vplace_instr` by R4; the bridge `pctx_vbacc_res_fres` (through
  `vroot_acc*`/`pctx_vcloser`/`pctx_vfcloser`) by `vplace_leaf_acc` (place_deep.v), the writes
  (place_write.v `wp_vplace_wacc*`, place_memcpy.v, place_union.v U-6), `unblock_tctx_oplace`
  (place_own.v) and place_res_rslv.v.
- Next, in order (all S5):
  (1) writes: F3 is done — `wp_val_cells_store_frz` (value_ctx.v, via `wp_gtransit_store_c` in
      gmb_cells.v) returns the frozen bytes `fb` of the stored value with
      `fv_cells fv = [] → fb = syn_cfbytes y`; use it in `wp_write_place`; then
      `vplace_wcloser` takes `fb` (`bytes_frz`) and closes at `pctx_bset K' (f x y') 0 fb` (write
      mode `Some fb`, `pctx_obgown_retype_gen`/`pctx_obgownx_change`), `vplace_leaf_acc` on
      `vroot_bacc`, `type_write_place_instr` post of §3.2.1, memcpy, U-6;
  (2) R3 exact (`union_ofty_fold_bown_m` can also return `union_merge rc i fb = rc` from the
      field pin with an empty mask, `uover_none`), R1 (`vplace_bconv_pre` with the witness in the
      chunks), R4 (`vplace_bconv` variant with new bytes, write mode); the 8 example uses of
      `type_fold_{v,o}place_union_instr`;
  (3) Blocked unblocks with `vplace_blk_finb`, resolution without `lty_bfree`, root pins,
      `prfn_bok`/`ltype_bown_exact`, exact box folds; examples; then delete the bridge, `vroot_acc*`,
      `pctx_vacc_(f)res`, `pctx_vcloser`, `pctx_vfcloser`, rename the `b` forms back (keep the old
      `vplace_conv` as the Uniq-mode form under another name, e.g. `vplace_uconv`); single clean
      full build; S6.

## UPDATE 13 (thirteenth agent's handover) — read doc §8.15 first
- Done: writes at byte trees (place_deep.v `vplace_leaf_acc` on `vroot_bacc`; place_write.v
  `vplace_wcloser` with `fb`/`bytes_frz`, `wp_vplace_wacc_*` without admits,
  `type_write_place_instr` with the §3.2.1 post, `type_write_place_nocell_instr`, `syn_sbytes`);
  `type_write_proj_instr`; memcpy (both rules, `∀ fb, syn_vfbytes_ok … →` + `pctx_bset`, WITHOUT
  E-9); U-6 in the approved shape with one admitted step (WIP-S5, see §8.15); R3 exact.
- FLAG (reported, awaiting decision): E-9 is false for reserved-blocked sources in a box region
  (§8.15). Options: (a) E-9 only for source leaves without byte prophecies (e.g. premise
  `lty_nrsv lt`, or `lt` an `OfTy`/`OfRes` leaf); (b) drop E-9. Recommendation (a).
- Build: `make -k -j8` (46 min from place_deep.v): every non-example file builds; 25 example files
  fail (`grep '^File' LOG`), all from the changed posts. Admitted: the bridge (pctx_acc.v),
  `unblock_tctx_oplace`, place_res_rslv.v, R1 (`union_ofty_unfold_moved_own`), U-6 (one step).
- Examples are NOT updated yet (they still use the old posts of the write/memcpy/R3/U-6 rules):
  most writes of cell-free values can switch to `type_write_place_nocell_instr` (exact post with
  `syn_cfbytes`); do the examples once, after the other S5 statement changes.
- Next, in order: U-6 admitted step (frozen-bytes union fold + record agreement lemma, which also
  serves E-9 (a)); R1 (witness in the chunks), R4 (write-mode conversion: a `vplace_bconv` variant
  with `ob = Some fb` and its generic rule); Blocked unblocks with `vplace_blk_finb`
  (`unblock_tctx_oplace` admit); resolution without `lty_bfree` (place_res_rslv.v admit); root pins;
  `prfn_bok`/`ltype_bown_exact`; exact box folds; examples; delete bridge/old closers; rename `b`
  forms; clean build; S6.

## UPDATE 14 (user direction on E-9 / reserved-blocked leaves, after HEAD fff411f)
User (verbatim): "A reserved-blocked place should keep the original bytes. They shouldn't be updated
to the prophecized value until the reservation phase ends."
- An `RsvBlocked ty κ κ'` leaf is NOT a prophetic-bytes leaf for the pins/recorded bytes: during the
  reservation its memory is frozen (shared at κ') and its byte state / tree slice is the original
  (current, frozen) bytes, which the enclosing box/union records exactly. Only at the activation
  (`unblock_tctx_vplace_rsv_deep` etc.: RsvBlocked → Blocked) does the leaf switch to the prophetic byte
  state, like a Blocked leaf.
- Separate if needed the bytes used by the pins (current memory) from the prophetic denotation of the
  value (`prfn_den` may keep the final-value prophecy for the leaf's value). Check carefully what the
  denotation of the BYTES at an RsvBlocked leaf must be for resolution of enclosing places while the
  reservation is live, and for the switch at activation.
- Then E-9 must hold unconditionally for memcpy sources: implement `pctx_bget Ks xs.1 = Some fb'' → fb = fb''`.
- Rework `rblk_owned_b`, the RsvBlocked case of `prfn_bmask` (the refinement of RsvBlocked may need a
  distinct form, e.g. the byte part constant at the current bytes), and the reservation activation.
- If unsound, or if a public statement shape would change beyond the approved list (e.g. the relation of
  `unblock_tctx_vplace_rsv_deep`, or the two-phase borrow rules): STOP and report with options.
- Pending with the user (no change needed now): confirmation that the conversion premises restated at
  byte trees (fhole_conv, vhole_conv, opened_conv, uniq_hole_conv_slice/_asslice, vplace_conv_gen,
  vplace_conv_r, tctx_oplace_change_fhole premise) are acceptable.
- After this: continue UPDATE 13's remaining list (U-6 step, R1, R4, unblocks, resolution, root pins,
  exactness, exact box folds, examples, delete bridge/old forms, clean build, S6).

## UPDATE 15 (fifteenth agent, stopped for a decision on UPDATE 14) — read doc §8.16 first
- User approval recorded (doc §8.16): the conversion premises restated at byte trees (fhole_conv,
  vhole_conv, opened_conv, uniq_hole_conv_slice/_asslice, vplace_conv_gen, vplace_conv_r, the
  tctx_oplace_change_fhole premise) are APPROVED.
- No .v change; the tree is as at fff411f (5 admitted lemmas, 25 example files not updated).
- Findings (§8.16): (1) the denotation (`prfn_den`/`prfn_den_bt`) at a reserved leaf must keep the
  final byte prophecy (resolution of an enclosing `&mut` over a box with a live reservation becomes
  possible once `lty_bfree` is dropped); only the recorded bytes (pins) can be the current ones.
  (2) Today the masks cannot tell `RsvBlocked` from `Blocked` (same refinement `PlaceGhost`); two
  designs: (A) new refinement `PlaceRsv` with mask `None` and the tree at the current bytes, with the
  final bytes overlaid in `prfn_den`, `prfn_den_bt`, `ltype_bown_obs` and the unique-body
  controllers; (B, recommended) same refinement and tree bytes, the current bytes as a kid marker in
  the leaf's tree and a second pin conjunct `prfn_rpin` (recorded bytes = marker) maintained by the
  frame changes. Neither changes a public statement. (3) E-9 also needs the hole-bytes/`pctx_bget`
  frame lemma (shared with the U-6 admitted step), exact guarded bytes from `wp_vplace_racc`, and
  exact guarded bytes in the shared-blocked leaves (`shr_blocked_owned_b`, `rshr_blocked_owned_b`,
  `shr_zsview`; today existential).
- Awaiting: choice (A)/(B) (and confirmation that finding 1 matches the user's intent). Then:
  the chosen design, E-9 in the memcpy posts, and UPDATE 13's remaining list.

## UPDATE 16 (user decisions on §8.16, after HEAD 5fe53a4)
- (1) CONFIRMED finding 1: reserved leaves keep their current (original, frozen) bytes in the recorded
  bytes and the pins, while the denotation (`prfn_den`) uses the byte prophecy; no new resolution premise.
- (2) Design (B) APPROVED: same refinement; the reserved leaf's byte tree carries the current bytes as a
  marker (`BT fb [(0, bt_leaf cur)]`), and the box/union pins get the second condition that the recorded
  bytes at that slot equal the marker. Record in §8.
- Then E-9's remaining steps (frame lemma `pctx_bget K n x = Some (hole bytes)` for holes without byte
  prophecies — also closes the U-6 step —, exact read-access bytes, exact shrblk guards, the Copy check),
  and E-9 unconditionally in both memcpy posts; then the rest of S5 (R1, R4, Blocked unblocks with
  vplace_blk_finb, resolution without lty_bfree, root pins, prfn_bok/ltype_bown_exact, exact box folds,
  examples), cleanup (delete bridge/old closers/old forms, rename `b` forms), single clean full build with
  no admits, S6. Merge steps are done by the coordinating agent, not by you.

## UPDATE 17 (seventeenth agent's handover) — read doc §8.17 first
- Design (B) started (doc §8.17 records the definitions and the plan):
  - bytes_layout.v: `bt_mark`, `place_rfn_rmark`, `prfn_rmark r t n` (marks of the current bytes of
    reserved leaves, at the slices/slots of `prfn_den_bt`/`prfn_bmask`; `None` at pointers),
    `bmark_ok mk bs := bover mk bs = bs`; laws `prfn_rmark_inl`, `length_prfn_rmark`,
    `prfn_rmark_norm`, `prfn_rmark_nokids`, `bmark_ok_none`.
  - ltype.v: `rsv_bleaf` (tree `BT bπ [(0, bt_leaf cur)]`), used by `ltype_obown (RsvBlocked …)`
    outside the core (`c = false`); laws `rsv_bleaf_ex`, `rsv_bleaf_bytes`; bown_obs.v:
    `rsv_bleaf_leaf`, `rsv_leaf_bown_obs`, `rsv_rleaf_bown_obs`, `rsv_bleaf_dep`, `rsv_bleaf_pin`.
    `ltype_bown_leafb` is now an entailment to a byte-state leaf (same bytes).
  - Second pin `∀ π, bmark_ok (prfn_rmark r' (tπ' π) (length bs)) bs` in `own_node`, `own_bnode`
    (right after the first pin) and in the POwn step of `pctx_obgown`; box unfoldings of a leaf
    prove it with `prfn_rmark_inl; apply bmark_ok_none`.
- NEW admits, marked `WIP-B` (grep `WIP-B`): the re-establishment of the second pin in
  `pctx_obgown_ochange`, `pctx_obgown_change_same` (pctx_tree.v), `pctx_obgown_retype_gen`
  (pctx_retype.v), and the non-region `pctx_acc_own` (pctx_acc.v: the closer must also return the
  marks of the new tree). These need (doc §8.17 "Maintenance"): (1) the change lemmas return the
  marks equation of the new region tree; for that the GPField step of the frame needs the lengths
  of all field trees and the disjointness of all field slots (from validity at
  `ltype_obown_gplug_open`), and per-constructor mark laws (`prfn_rmark` of `bt_fill`/`bt_mid`/
  `bt_app`/`bt_concat` via `tslice_struct_fill`, `tslice_tstruct_fill(_tail)`, `tslice_mid`,
  `bt_slice_app_l/r`, `bt_slice_concat_uniform` + `prfn_rmark_norm`); (2) a self lemma (the hole's
  marks are in the region's marks, like `pctx_obgown_self`); (3) `hole_rpin ob r r' tπh tπh'` as a
  conjunct of `hole_cond` and `hole_rcond`, with helpers for callers (same tree; new tree without
  kids: `prfn_rmark_nokids`; new tree without prophetic leaves: a support lemma "marks only at
  mask positions" to write); (4) `pctx_rbytes` (closer output) extended with the marks.
- Done in (B): the two-phase creations build the marker tree `BT (PlaceGhostB y ζi) [(0, bt_leaf fbs)]`
  (`fbs` = the frozen bytes of the OfTy leaf); the activation drops it (`rsv_blocked_weaken_hbown`
  now returns a tree of the same bytes; keep mode by `hole_same`). Not done: the guard of
  `vbytes_frz ty l x cur` for E-9 (ii) is not in `rsv_bleaf` yet (add it: created from `fbs`).
- Build state: every non-example file builds (with the WIP-B admits and the 5 older admits:
  `grep -n 'WIP-S\|WIP-B' src/lambda_verus/typing/*.v`); examples as at fff411f (not updated; 3 of
  them — resolve_opened, place_moved, opened — hit the 45-min coqc timeout instead of failing fast,
  check whether that predates this chain). Full `make -k -j8`: about 46 min.
- Then E-9 (frame lemma (i), exact read bytes (ii), exact shrblk guards (iii), Copy check (iv)),
  E-9 in both memcpy posts, the rest of S5, cleanup, clean build, S6 (unchanged from UPDATE 16).

## UPDATE 18 (coordinator note after HEAD 3830480)
- §8.17 says unions get no second pin. The user's direction (UPDATE 14/16) was that the enclosing box AND
  union record the reserved leaf's current bytes exactly, and design (B) as approved puts the second
  condition on box and union pins. Add the union second pin too (chunk-level, analogous to `bmark_ok` via
  `uover`-style overlay of the marks), unless it is infeasible — then STOP and report with options.

## UPDATE 19 (nineteenth agent's handover) — read doc §8.18 first
- Done: the four WIP-B admits are proven (pctx_tree.v `pctx_obgown_ochange`, `pctx_obgown_change_same`;
  pctx_retype.v `pctx_obgown_retype_gen`; pctx_acc.v `pctx_acc_own`), and the union second pin
  (UPDATE 18: `umark_ok`, in `union_node`/`union_bnode`/PUnion frame step). Representation deviation
  (doc §8.18): the marks are a positional third component of byte trees (`bt_rmk`, read by
  `bt_marks`), not a kid; `prfn_rmark` is deleted. Hole conditions carry `hole_rpin`; closers return
  the marks (`pctx_rbytes` = bytes ∧ `pctx_rmarks`). Callers fixed with the helpers of §8.18
  (`hole_rpin_leaf`/`_ptr`/`_nomarks`/`_same_marks`/`_create`, `ltype_obown_ofty_nomarks`,
  `ownptr_bown_nomarks`, `slice_bown_nomarks`).
- Admits left: only the 5 older WIP-S ones (`grep -n 'WIP-S\|WIP-B' src/lambda_verus/typing/*.v`).
- The three examples that hit the 45-min timeout (resolve_opened, place_moved, opened) are identical to
  memory-model, where they build; the timeouts come from the changed rule posts of this chain (e.g.
  `apply (type_write_place_instr …)` against the new post), i.e. they are part of updating the examples.
- Next, unchanged: rsv_bleaf guard of `vbytes_frz ty l x cur` (E-9 (ii): add a guard argument to
  `rsv_bleaf`, created from the frozen bytes `fbs` at the two-phase creation), E-9 (i)–(iv) and E-9 in
  both memcpy posts, the rest of S5 (R1, R4, Blocked unblocks with `vplace_blk_finb`, resolution without
  `lty_bfree`, root pins, `prfn_bok`/`ltype_bown_exact`, exact box folds, examples), cleanup, the single
  clean build, S6. Scratch: /tmp/eb/m/seq.sh builds the non-example files in _CoqProject order and stops
  at the first error.

## UPDATE 20 (twentieth agent's handover) — read doc §8.19 first
- Decision taken (internal, no statement change): the ROOT PINS come first, because E-9 (sources in
  the region of the root box of a value-rooted place), the U-6 step, the exact box folds and the
  `vplace_blk_finb` unblocks all need the bytes of the root box to be pinned, and they were not:
  `vroot_own (OwnPtrLty …)` and `oplace_own` (`p ◁ₗown{n} …`) held the pointee as
  `ltype_vown true (Owned 1)` and ignored the root bytes `bs`.
- Done (commits f0f2f29 and the next one): `vroot_bown` (ltype.v), used by `vroot_own` (pctx_acc.v)
  and `oplace_own` (vplace.v); `bpins_change` (pctx_tree.v, the box step of `pctx_obgown_ochange`
  now uses it), `bpins_hole_cond` (pctx_acc.v); the root API (pctx_acc.v, doc §8.19);
  `vroot_bacc_own` proven with the pins; ported: vplace.v (`tctx_vplace_unfold_own`, fold),
  place_ghost.v (`vplace_at_own`), place_own.v (`tctx_own_to_oplace_gen`, `tctx_oplace_to_own`,
  `tctx_oplace_change_bhole_rel`, `unblock_tctx_oplace` — its WIP-S5 admit unchanged), place_sum.v.
- Build state: WIP, does NOT build. Files up to place_own.v/place_sum.v in _CoqProject order build
  (`/tmp/eb/m/seq.sh` builds in order and stops at the first error); the rest of typing/ is not
  checked yet. Admits: the same 5 WIP-S ones.
- Next, in order:
  (1) a root RETYPE close: extract the pin re-establishment of the box step of
      `pctx_obgown_retype_gen` (pctx_retype.v ~294–370) into a pure `bpins_retype` (as
      `bpins_change`), then `vroot_bown_gplug_close_retype` (root counterpart of
      `ltype_obown_gplug_close_retype` / `ltype_own_gplug_close_retype`, closing at
      `vroot_xbytes K x ob bs`), and `vroot_bframe_hfat_pm`,
      `vroot_bframe_hfat_okm_root` (compose with `vroot_bframe_x`, as `vroot_bframe_in`).
  (2) port the remaining root sites (grep `ltype_own_gplug_open\|ltype_own_gplug_close\|
      pctx_obgownx\|ltype_vown\|vplace_at_own\|vroot_own_own` in place_fat.v, place_forget.v,
      place_forget_gen.v, place_read.v, place_res.v, place_res_ops.v, place_res_rslv.v,
      place_share.v, place_share_comp.v, place_write.v, uniq_drop.v). Recipe (see place_own.v,
      place_sum.v): `rewrite /ltype_vown lty_pat_plug lty_rfn_plug` → `rewrite lty_rfn_plug`;
      `ltype_own_gplug_open(_len/_pm)` → `vroot_bown_gplug_open(_rfn)` (pattern "(H & Rest & %Hlh)");
      `pctx_obgownx_*` facts → `vroot_bframe_*`; `wp_pctx_expr_bmask`/`wp_pctx_bexpr` →
      `wp_vroot_bframe_expr` (one argument fewer: no `m`, no `q`, plus `bs`);
      `pctx_obgownx_change … None` → `vroot_bframe_change` (+ `rewrite vroot_xbytes_none`), in write
      mode the root bytes become `vroot_xbytes K x (Some fb) bs` (= `(pctx_xset (POwn n K) …).1.2`,
      `vroot_xbytes_xset`), which is what the write/forget posts already state;
      `ltype_own_gplug_close` → `vroot_bown_gplug_close`; `vroot_own_own_intro` now takes a
      `vroot_bown` (pins at the bytes of the box value); generic conversions stated on
      `ltype_vown` of the pointee (place_share_comp.v ~2394, place_res_rslv.v ~115) need tree
      versions or a `vroot_bown` wrapper (same tree bytes and marks keep the pins).
  (3) then UPDATE 19's list: rsv_bleaf guard, E-9 (i)–(iv) (the frame lemma (i) is now provable at
      roots: from `vroot_bframe`'s pins with `pctx_obgown_self`/`_mself` and the mask plug law, as in
      `bpins_hole_cond`; through unique borrows from the body pins), E-9 in both memcpy posts, U-6
      step, R1/R4 (write-mode conversions `vplace_bconv` with `ob`), `vplace_blk_finb` unblocks,
      resolution without `lty_bfree`, `prfn_bok`/`ltype_bown_exact`, exact box folds (now direct
      from the root pins), examples, cleanup, single clean build, S6.

## UPDATE 21 (twenty-first agent's handover) — read doc §8.19 first
- Done: (1) the root retype close (`bpins_retype`, pctx_retype.v, now also used by the box step of
  `pctx_obgown_retype_gen`; `vroot_bown_gplug_close_retype`, its sized keep form
  `vroot_own_gplug_close_retype`, `vroot_xbytes_some`, pctx_acc.v; `vroot_bframe_hfat_pm`,
  place_fat.v; `vroot_bframe_hfat_okm_root`, place_forget_gen.v). (2) Every root site is ported;
  ALL non-example typing files build again. (3) Blocked unblocks write the final bytes
  (approved shape #3): `vplace_blk_finb`/`oplace_blk_finb` (vplace.v); `unblock_tctx_oplace`
  (its admit is gone), `unblock_tctx_vplace_deep` (now on `vroot_bacc_gen`), `unblock_tctx_oplace_deep`.
  (4) `wp_vplace_macc` (moves) on `vroot_bacc_olft`.
- Admitted (5): the bridge `pctx_vbacc_res_fres` (pctx_acc.v, WIP-S3; its last users are
  `vplace_ghost_change_pre` (place_puniq.v, used by R1) and the Uniq branch of place_res_rslv.v
  ~823), place_res_rslv.v ~785 (WIP-S5, see decision (b)), place_union.v R1 (~177) and the U-6 step
  (~586), place_resolve.v `type_uninit_oplace_instr` (WIP-R, decision (a)).
- Awaiting decisions (doc §8.19):
  (a) `type_uninit_oplace_instr`: the post keeps the old root bytes, false with cells; recommended:
      the forget-shaped post `∀ bs, length bs = n → post -[(((x.1.1.1, inr <$> bs), ()), [])]`.
  (b) `lty_res` (place_res_rslv.v): its field `lty_res_upd` is at the `Owned` level
      (`ltype_vown`), so the owned-root resolution cannot give the new hole at a tree with the old
      bytes (`hole_cond None`). Options: restate `lty_res_upd` at byte trees (∀ tπ, … ⊢ … ∃ tπ',
      ⌜hole_cond None …⌝ ∗ …, as the approved conversion premises of UPDATE 15), recommended; or a
      separate tree-level judgement for the owned-root rule only.
- Examples: not updated (they also need the new relations of the unblocks).
- Next: the two decisions; R1 with `vplace_bconv_pre`, then delete the bridge and the old closers;
  then UPDATE 19's list (rsv_bleaf guard, E-9 (i)–(iv) and in both memcpy posts, U-6 step, R4,
  resolution without `lty_bfree`, `prfn_bok`/`ltype_bown_exact`, exact box folds, examples,
  cleanup), the single clean build, S6.
- Building: the top Makefile forwards EACH target to its own `make -f Makefile.coq` and runs them
  in parallel (several coqc on the same file); build several targets with one
  `make -f Makefile.coq -k -j8 T1.vo T2.vo …` (list of the 124 non-example typing targets:
  `grep "typing/" _CoqProject | grep -v examples | grep "\.v$" | sed 's/\.v$/.vo/'`). A rebuild of
  typing/ from pctx_tree.v takes about 25 min (from ltype.v longer).
- Cleanup left for the next ltype.v change: `gblocked_fire` (ltype.v) is unused now.

## UPDATE 22 (user decisions after HEAD fe095bb0)
- (a) APPROVED option 1: `type_uninit_oplace_instr` post becomes
  `∀ bs, length bs = n → post -[(((x.1.1.1, inr <$> bs), ()), [])]`; update examples/place_moved.v.
- (b) APPROVED option 1: restate `lty_res_upd` at byte trees, returning a tree with the same bytes.
- ACCEPTED: the positional reserved marker (`btree := BT bytes kids rmk`).
- Record these in doc §8. Then continue: R1 + delete bridge/old closers; E-9 unconditional in both memcpy
  posts; U-6 step and R4; resolution without lty_bfree, exactness lemmas, exact box folds; the 25 example
  files; cleanup; single clean full build with no admits; S6. (Merge steps are done by the coordinator.)

## UPDATE 23 (twenty-third agent's handover) — read doc §8.20 first
- Done (recorded in doc §8.20): decision (a) `type_uninit_oplace_instr` with the forget-shaped post
  (proof complete); decision (b) `lty_res_upd` at byte trees (new pure fields `lty_res_wit`,
  `lty_res_bmask`; instances re-proven, statements unchanged); `type_resolve_place_instr` without
  admit and off the bridge; the agreement lemma `pctx_obgown_agree` (pctx_tree.v) and its root form
  `vroot_bframe_agree` (pctx_acc.v): for a hole without byte prophecies whose tree has the bytes `B`,
  `pctx_bset K x 0 B = x` and `pctx_bset K x o fb = pctx_bset K x 0 (list_inserts o fb B)`.
- Admitted (3): the bridge `pctx_vbacc_res_fres` (pctx_acc.v; its ONLY user left is
  `vplace_ghost_change_pre`, place_puniq.v ~183, used by `type_change_vplace_pre_instr` (R1) and,
  through `vplace_ghost_change`/`type_change_vplace_instr`, by R4); R1 `union_ofty_unfold_moved_own`
  (place_union.v ~177); the U-6 step (place_union.v ~586).
- Examples: not updated (place_moved.v also needs the new `type_uninit_oplace_instr` post).
- Next, in order:
  (1) R1 (approved post, shape as U-6: `∀ fb, (∀ π, pbrel (vπ w π) fb) → post -[(pctx_bset K
      (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 i fb, (union_put i _ w).2)) (union_offset UL 𝔄l i)
      fb, x.2)]`). Recipe: R1 is on owned paths, so prove it like case 2 of
      `type_resolve_place_instr` (place_res_rslv.v): open the root with `vroot_bown_gplug_open_rfn`,
      get `B` (the frozen bytes of the `OfTy` union leaf, `ltype_obown_sized` + `bleaf`/`ofty_rel_b`)
      and the agreement from `vroot_bframe_agree` (mask of `inl (PlaceIn _)` is `None`:
      `prfn_bmask_inl`), convert the hole at trees (new lemma: from `bytes_frz union l x B` with
      `uall_nocell x`, split as `cbytes_union_moved_unfold` does into the rest `b1`, `b2` and plain
      field bytes; the new tree `bt_mid (inr <$> b1) (bt_leaf fb) (inr <$> b2)` = `list_inserts offset fb B`;
      the field pin `union_merge (union_merge rc i fb) i fb = uover … None`; `moved_bleaf` with the
      memory of the field), close with `vroot_bframe_change … (Some (list_inserts offset fb B))`
      (`hole_ocond (Some _)`: mask `None`, `prfn_breg`; `hole_rpin` by `bmark_ok_none`) and
      `vroot_bown_gplug_close`, and rewrite the value with the second conjunct of
      `vroot_bframe_agree` and `pctx_bset_set` (place_own.v). The vplace rule needs `K = POwn n K'`
      (PctxOwnedPath + PctxVRoot): state the core for `POwn n K'` and derive both rules.
  (2) R4 the same way (write mode, `Some (union fbytes)`; its post is approved with `pctx_bset … 0`).
  (3) Then delete `vplace_conv(_pre)`, `vplace_ghost_change(_pre)`, `type_change_vplace(_pre)_instr`
      (old forms) or keep the Uniq-only form under another name, the bridge, `vroot_acc*`,
      `pctx_vacc_(f)res`, `pctx_vcloser`, `pctx_vfcloser`; rename the `b` forms back.
  (4) U-6 step: needs the agreement at the hole of `wp_vplace_wacc_same` (value roots, possibly below
      unique borrows): extend the access result (`pctx_vbacc_res_gen`, Owned kind) with the
      agreement fact, proven per step lemma (the body frames of unique borrows have the same pins);
      for owned paths `vroot_bframe_agree` suffices. Same lemma serves E-9 (memcpy sources).
  (5) UPDATE 19's remaining list (rsv_bleaf guard, E-9 (ii)–(iv), resolution without `lty_bfree`,
      `prfn_bok`/`ltype_bown_exact`, exact box folds), the 25 examples, cleanup, clean build, S6.
- Build: `/tmp/eb_build.sh LOG` (make -f Makefile.coq -k -j8 over the 124 non-example typing targets;
  zsh does not split `$T`, hence the script). Full non-example rebuild from pctx_acc.v: 23 min.

## UPDATE 24 (twenty-fourth agent's handover) — read doc §8.21 first
- Done (commit 43a7711b, recorded in §8.21): R1 and R4 at byte trees (writing conversions at the
  hole of an owned path: `hole_wconv`, `tctx_oplace_change_whole`, `tctx_vplace_change_whole`,
  `typed_instr_skip2_incl`, place_union.v); the old conversion forms, the bridge, `vroot_acc*`,
  `pctx_vacc_(f)res`, `pctx_vcloser`, `pctx_vfcloser` deleted, the `b` forms renamed back (the
  `Uniq`-mode `ltype_own`-level form is `vplace_uconv`); the agreement of the records through the
  value-root accesses (`pctx_bagree`, `hole_agree` in `pctx_gacc_res`/`pctx_uacc_res`/
  `pctx_vbacc_res_gen`; consumers destructure one more pure conjunct, `%Hagr`); `vplace_leaf_acc`
  and `wp_vplace_wacc_same` give the leaf at its frozen bytes with the agreement; the U-6 step is
  proven.
- **No `Admitted`/`admit` left in any non-example file** (`grep -n "Admitted\|admit\." src/lambda_verus/typing/*.v`).
  All 124 non-example typing targets build. Examples: not updated (25 files; also R1/R4 posts changed).
- Statement changes this round (all in the approved list): R1 post (approved shape); R4 post with
  `pctx_bset … (union_offset UL 𝔄l i) (inr <$> bs)` instead of the doc's undefined
  `pctx_bset … 0 (union_fbytes u'.1)` (deviation of form, §8.21 — FLAG for the coordinator).
  Internal: `vplace_leaf_acc`, `wp_vplace_wacc_same` give `∃ B, ⌜…pctx_bagree K x₀ B⌝ ∗ bytes_frz …`
  instead of `cbytes`.
- Next, in order:
  (1) E-9 in both memcpy posts (`pctx_bget Ks n xs.1 = Some fb'' → fb = fb''`, n = `syn_bsize 𝔅`):
      needs (a) a pure lemma `pctx_bagree K x B → (bounds) → pctx_bget K (length B) x = Some fb'' →
      fb'' = B` (bounds from `pctx_hfits_valid`); (b) for the move rule, that the copied frozen bytes
      are the source's frozen bytes: `wp_gcont_memcopy` reopens the cells (`gcont_open`) and the
      destination's frozen bytes are existential — a `gcont_c`-level memcopy keeping `fbs` is
      needed in gmb_cells.v (check that cell ids do not depend on the location); `wp_vplace_macc`
      then gives the leaf at its frozen bytes with the agreement (as `vplace_leaf_acc`);
      (c) for the copy rule, the read access at exact guarded bytes and the shrblk/rsv guards
      (§8.16 finding 3 (ii)–(iv), rsv_bleaf guard).
  (2) resolution without `lty_bfree`; `prfn_bok`/`ltype_bown_exact`; exact box folds;
  (3) the 25 examples (tyapply/tyexact; R1/R4/U-6/memcpy/writes/unblocks/folds posts);
  (4) cleanup (`gblocked_fire` unused, `ltype_vown_uend` maybe unused), single clean full `make -j8`;
      then S6.
- Build: `/tmp/eb_build.sh LOG` (script content in UPDATE 23). Full non-example rebuild from
  pctx_acc.v: about 19 min. Note: a `perl -pi` over all files touches every mtime and forces a
  full rebuild — restrict such edits to the files that change.

## UPDATE 25 (twenty-fifth agent's handover) — read doc §8.22 first
- Done (recorded in §8.22): `pctx_bagree` has a third conjunct (the nearest box above a hole without
  byte prophecies records its bytes: `pctx_bget K (length B) x = Some fb'' → fb'' = B`); moves keep
  the frozen bytes (`gcont_c_open`, `wp_gcont_c_memcopy`, `wp_bytes_frz_memcopy` in place_memcpy.v;
  `wp_vplace_macc` gives `∃ B, ⌜pctx_bagree K x₀ B⌝ ∗ bytes_frz ty l _ B`); **E-9 in
  `type_memcpy_move_place_instr`**; **exact box folds** (all rules of §3.2.10, `box_refold` deleted,
  `pctx_meq` box case); examples/place_own.v updated and builds. examples/array.v: proof text
  updated (all its proofs pass under coq-goals up to their last relational step), but the file
  hits the 45-min coqc timeout, like place_moved/opened/resolve_opened: find the runaway step or
  `Qed` (probably an `apply`/`eapply` of a rule against the new post, cf. UPDATE 19) first.
- No `Admitted`/`admit` in any non-example file; all 124 non-example targets build (rebuild from
  vplace.v: 990 s).
- Examples: 30 files still fail (`/tmp/eb25/ex_build.sh LOG`, COQC_TIMEOUT=1200, 1239 s; place_moved,
  opened, resolve_opened hit the timeout): box_bytes box_slice box_slice_whole drop_box gsp_arena list
  new pcell_borrows place_deep place_forget place_proj place_res slice slice_borrow slice_field
  slice_index slice_nested sp_mutex tstruct two_phase union union_box union_cells union_nested
  uniq_deep_proj uniq_shr_blocked uniq_slice_whole + the 3 timeouts. Recipes (see the diffs of
  examples/place_own.v, array.v): write posts add `∀ fb, syn_sbytes b fb →` (`intros _ fb _`);
  unblock relations are `(Hx & _ & Hfin & _)` with `x'.1 = pctx_wset …` (`rewrite /pctx_wset /= in
  Hx; injection Hx as …`); folds have no `fb` binder any more (a spec `∀ fb, post ((l, fb), …)`
  closes by `apply Hspec`). Iterate on copies: `/tmp/eb25/cg.sh /tmp/eb25/ex/F.v LINE` (coq-goals
  with REPO set; a few seconds per example prefix).
- Not done, next in order:
  (1) E-9 in `type_memcpy_copy_place_instr`: (a) `vplace_rcont` with the guard at exact bytes
      (`G2 &&> bytes_frz ty l y B` with `∀ fb'', pctx_bget K n x = Some fb'' → fb'' = B`) instead
      of `bytes_grd`; producers in `wp_vplace_racc*`: OfTy leaves (`bytes_grd_refl` at their frozen
      bytes, `hole_agree`), below `PShr` (`pctx_bget` is `None`), opened/resolved cases;
      (b) exact guards in `shr_blocked_owned_b`, `rshr_blocked_owned_b`, `shr_zsview` (ltype.v,
      full rebuild) and their producers (share creation, `shrblk_leaf_fold`, compound unblocks);
      (c) the `rsv_bleaf` guard of `vbytes_frz ty l x cur`; (d) destination: for a `NoCell` value
      the frozen bytes of copied plain bytes are `inr <$> bs` (`bytes_frz_plain`).
  (2) resolution without `lty_bfree`; `prfn_bok`/`ltype_bown_exact`.
  (3) the remaining examples; cleanup (`gblocked_fire`, `ownptr_ofty_fold_own` in ltype.v unused,
      `ltype_vown_uend` maybe); single clean full `make -j8`; S6.

## UPDATE 26 (twenty-sixth agent's handover) — read doc §8.23 first
- BUILD: the whole tree builds with NO `Admitted`/`admit` (HEAD after this update): `make -j8`
  rebuilt everything from bytes_layout.v in 2161 s (all theory files built; 9 examples failed),
  those 9 examples were then fixed (no theory change) and `make -j8` finished with exit 0 in 331 s.
  `make interface`/`make interface-axioms` not run in this round.
- Done: ALL example files updated to the new posts (the 4 timeouts were local lemmas stated at
  the old write/memcpy posts; `apply` of a rule at a different post unfolds without end — restate
  the local lemma's post instead); example spec changes recorded in §8.23 (box_bytes `keep_type`,
  union.v ×3, union_box.v ×2, union_nested.v `store3_type`, tail_box.v ×1, tstruct_proj.v ×3); cleanup: `gblocked_fire`,
  `ownptr_ofty_fold_own`, `ltype_vown_uend` deleted.
- FLAG (awaiting decision, §8.23): E-9 for `type_memcpy_copy_place_instr` is not provable for
  reserved sources (the shared view of a reservation guards an unknown state of the prophetic
  borrow, not `cur`). Options (a) pin the bytes in leaf states of `uniq_gbody`, (b) restructure the
  two-phase creation, (c) E-9 only for non-reserved sources (`lty_nrsv lt →`, public),
  (d) no E-9 for the copy rule. Recommendation (c). Whatever the choice, E-9 for the other sources
  needs exact guards in the shared-blocked leaves/compounds (list in §8.23).
- Finding (§8.23, internal): `ltype_bown_exact` needs exactness conjuncts outside the laters
  (nested unique borrows, `cpd_state`, `shrblk_facts`) and a kid tree in `res_bnode` (resolved
  unique borrows in opened contents); plan there. A first `prfn_bok` change was reverted
  (bytes_layout.v content unchanged, mtime touched).
- Next, in order: the E-9 decision and its implementation; resolution without `lty_bfree`
  (plan §8.23); S6.
- Scripts: `/tmp/eb26/chk.sh NAME` (whole example under coq-goals, output /tmp/eb26/chk/NAME.out;
  pass = only the trailing "requires an open proof"), `/tmp/eb26/batch.sh N1 N2 …` (4 in parallel),
  `/tmp/eb26/tm.sh FILE TIMEOUT OUT` (coqc -time of a copy: the last printed sentence before a hang
  locates a runaway step).

## UPDATE 27 (user decision after HEAD 1486792c)
- E-9 for `type_memcpy_copy_place_instr`: option (c) APPROVED — E-9 only for sources without reserved
  leaves, as the conjunct `lty_nrsv lt → ∀ fb'', pctx_bget … = Some fb'' → fb = fb''` (move rule unchanged).
  Implement it, including the exact byte guards for the other sources (shared-blocked leaves, compound
  share, compound reads). Record in §8.
- The §8.23 example-spec changes and the R4 field-offset deviation were reported to the user (no objection).
- Then: resolution without lty_bfree (per §8.23 plan, no public change); S6 (doc §5.1 deletions:
  lty_bfree/prfn_bfree, lty_nounion/prfn_nounion, beq/≈ᵦ/bx_erase/syn_nobox, prfn_sden, res_upers premise,
  `_b`/`_beq` forms, prfn_sval equation, lty_shrinb false with boxes/unions; exact shared values);
  `make interface` (fix manifest names for deleted/renamed items), `make interface-axioms` (must pass);
  tools/unused_items.py (delete new orphans that are not manifest items); then `make clean && make -j8`
  from scratch, clean. The MERGE into memory-model is done by the coordinating agent, not by you.

## UPDATE 28 (twenty-eighth agent, stopped for a decision) — read doc §8.24 first
- No .v change; the tree is as at 17e773c1 (whole tree builds, no admits).
- FLAG (§8.24): E-9 option (c) for `type_memcpy_copy_place_instr` is not provable for leaf
  sources read through the VIEW of a resolved unique borrow inside a box region of the referent
  (`pctx_bget` goes through `PResUniq`; views record no bytes). Options: (A) add `pctx_nores Ks →`
  to the conjunct (recommended); (B) `pctx_bget` = `None` below `PResUniq`; (C) exact views (large).
- Note (§8.24): the existing `lty_nrsv` also excludes compound nodes, so the approved conjunct
  needs no exact compound reads; the shared-blocked leaf still needs the exact guard
  (`shr_blocked_owned_b`), hence exact compound shares for `shrblk_leaf_fold`.
- After the decision: E-9 (c) as decided; resolution without `lty_bfree` (§8.23 plan); S6; make
  interface / interface-axioms; tools/unused_items.py; `make clean && make -j8`.

## UPDATE 29 (user decision after HEAD 925cf086)
- Option (d): NO E-9 in `type_memcpy_copy_place_instr` (its post stays `∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb → post …`);
  E-9 stays in `type_memcpy_move_place_instr` as implemented. No shared-blocked exact-guard work is needed
  for E-9. Record in §8.
- Then: resolution without lty_bfree (§8.23 plan, no public change); S6 (doc §5.1 deletions, approved);
  `make interface` (fix the manifest for deleted/renamed items); `make interface-axioms` (must pass);
  `tools/unused_items.py` (delete new non-manifest orphans); `make clean && make -j8` from scratch, clean.
  The merge into memory-model is done by the coordinating agent.

## UPDATE 30 (thirtieth agent, stopped for a decision) — read doc §8.28 first
- HEAD on `exact-bytes` (pushed to `share`): the theory builds from `bytes_layout.v` through
  `place_root.v`; three files still fail (`slice_uniq_place.v`, `place_proj_cases.v`,
  `place_fat.v`) and with them `place_union.v`, `place_share_comp.v`, `place_proj*.v`,
  `place_forget_gen.v`, `drop_box.v` and the examples. No admits anywhere.
- FLAG (§8.28): the exactness invariant must be re-established at every closer of a compound
  body. Four closers have the region's validity and are done; the three *place-type conversions
  of the whole referent of a unique borrow* have no validity in the invariant (`uniq_body` and
  `cpd_meta` record the metadata, its validity and the alignment only). Options in §8.28:
  (1) add `ptr_valid_range lh (syn_vbsize (pctx_get K x))` to `vplace_conv`/`vplace_conv_gen`/
  `vplace_conv_r` (+ the internal `vplace_uconv`, `uniq_hole_conv`), supplied by the callers from
  `pctx_vptrs_valid` — RECOMMENDED, but a public statement change to three manifest items;
  (2) an exactness transfer in `fhole_conv` (public) and the internal conversion premises — the
  box case probably needs (1) anyway; (3) close the body at the state's tree (no public change,
  covers only two of the three sites); (4) drop the exactness from `cpd_state`/`prfn_bok` and
  derive the resolution's observation at the resolution sites (moves the obligation to every
  producer of a nested-borrow node, against the §8.26 deviation).
- S6 (§8.27) is otherwise done, with one approved-list item KEPT as a gap: `res_upers` keeps its
  `⌜prfn_bfree r'⌝` premise (§8.26, §8.27): the producers no longer need it, but
  `unblock_tctx_oplace_res` does, since an unblock inside a resolved referent changes `prfn_den`
  of the referent at an unfolded union and its relation does not write the final bytes (the
  approved shape change #3 of §3.2.8).
- Internal changes made for the exactness: `ltype_bown_obs_keep` takes the validity premise;
  `prfn_lconv` (place_shrblk_conv.v) carries the exactness at any tree; `prfn_bexact_fields_in`,
  `tstruct_fplace_bexact`, `uover_some`, `union_merge_unfold`, the node laws of pbrel_nodes.v.
- Done besides: the manifest (tools/interface/manifest.txt) is updated for the deleted and
  reworded items. NOT done: examples/union.v still uses `tctx_drop_vplace_uniq_b` (the patch
  script /tmp/eb30/p_unionex.py rewrites its two specs to the `uover` form — an example spec
  change to record), `make interface`, `make interface-axioms`, `tools/unused_items.py`,
  `make clean && make -j8`.

## UPDATE 31 (user decision after HEAD d24c74e5)
- Option (1) of §8.28 APPROVED: add `ptr_valid_range lh (syn_vbsize (pctx_get K x))` as a hypothesis of
  `vplace_conv`, `vplace_conv_gen`, `vplace_conv_r` (and internal counterparts); callers supply it from the
  access's pointer cells. Record in §8.
- The /tmp/eb30 helpers and the examples/union.v patch (p_unionex.py) are now committed in
  design_docs/exact-bytes-drafts/eb30/ — use those copies.
- Then: the three conversion sites; examples/union.v (record the get_a_mut_type / get_su_a_mut_type spec
  change in §8 with old/new text); `make interface`; `make interface-axioms` (must pass);
  `tools/unused_items.py`; timed `make clean && make -j8`. The merge is done by the coordinating agent.

## UPDATE 32 (thirty-second agent's handover) — read doc §8.29 first
- Done: UPDATE 31's approval recorded (doc §8.29); `ptr_valid_range lh (syn_vbsize (pctx_get K x))`
  is a hypothesis of `vplace_conv` (via `vplace_conv_pre`), `vplace_conv_gen`, `vplace_conv_r` and
  of the internal `vplace_uconv`, `vplace_usconv`, `vplace_sconv`, `uniq_hole_conv`; the generic
  rules supply it with `pctx_vbptrs_hvalid` (place_puniq.v); the three conversion sites of §8.28
  are proven; the files that had not been rebuilt since S6 (place_proj_cases.v, place_union.v,
  place_share_comp.v, place_fat.v and nine examples) are adapted (proof scripts only);
  examples/union.v at `tctx_drop_vplace_uniq` with the recorded spec change of
  `get_a_mut_type`/`get_su_a_mut_type` (`uover`) and updated `!assumptions` descriptions.
- `make interface` (no manifest warning), `make interface-axioms` (139 checks, pass),
  `tools/unused_items.py` (149 orphans deleted, none left), `make clean && make -j8` from scratch:
  exit 0 in 2818 s, no admits. Not merged into memory-model (the coordinator does it).
- Remaining gaps: as in doc §8.29 ("Remaining gaps").
