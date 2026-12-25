# MiniRust-conformance fixes: handover (branches `minirust-fixes`, `minirust-fixes-2`, `minirust-fixes-3`, `minirust-fixes-4`)

## Part 4 (branch `minirust-fixes-4`, from `origin/main` at `71f7c31b`): stage 4 (B1 (a))

The decided design is "Stage 4: decided design" of part 3 below. Checkpoints:

| Checkpoint | Status |
|---|---|
| A: `MPtr (pt : ptr_type)`, wide pointers as pointer values (no tuples), every pointer at a raw pointer type | done (clean `make -j16 vos`/`vok`) |
| B: the per-type pointer types (`PTRef`, `PTBox`, `PTFnPtr`, `PTVTablePtr`, `PTRaw`), `syn_inhabited`, the erasure in cells and uninitialized memory | done (clean `make -j16`, `vos`, `vok`; see "Checkpoint B", "… second session", "… third session") |
| C: `check_value` at the typed loads (`LoadScS`, `LoadNa2S`, `MCAS`), the law as a field of `type` | done (decisions 7–15; see "Checkpoint C: ninth session" to "… thirteenth session") |
| D: the checks at `TransmuteOp`, `MemCopy` and `ConstructWideOp pt` | done (see "Checkpoint D: fourteenth session") |
| closing | done: stage 4 complete (see "Part 4: closing" below) |

### User decisions (2026-12-21)

1. `uniq_drop_ty` gets its own syntactic type, mapping to `PTRef Mutable`.
2. `ConstructWideOp` mirrors MiniRust's `ConstructWidePointer(ptr_ty)`: it takes the target
   `ptr_type` and runs the same validity check as the typed loads on its result
   (state-reading for safe pointer types); the unsizing rules discharge it (referent
   ownership, `vptr_ok`, vtable points-to, slice length). Their printed programs gain the
   pointer-type argument (approved).
3. Subtyping: `tctx_subtype_val` (internal) gets the premise
   `mty_erase (ty_mty ty') = mty_erase (ty_mty ty)` instead of equality, with a new lemma
   that `frepr` is invariant under `mty_erase` (`fvalue.v`).
4. (confirmed later on 2026-12-21) The drop specifications (`drop_spec`, `drop_unwind_spec`,
   `drop_box_spec`, `edrop_fp`, `elaborated_drop`, the example
   `examples/elaborated_drop_cell.v`) take `uniq_dropₛ …` instead of `at_thin_ptrₛ …` (an
   approved printed change).
5. (confirmed later on 2026-12-21) Plan (F) of "Checkpoint B: second session": the cell
   registry stores erased types (`frepr_cell` requires `R !! g = Some (mty_erase m, cs)`; the
   `FVCell` case of `gcells`/`gcell_at` uses `gcell_reg g γ (mty_erase m)`; `gcell_create`
   registers at `mty_erase m`).
6. (2026-12-21, the blocker of "Checkpoint C: open decision") Referents with cells: option
   (1). `pointee_info` gets MiniRust's `PointeeInfo.freeze` as `pi_freeze`, computed
   structurally from the pointee (false iff it contains a cell); `check_ptr` checks
   `dereferenceable` only when `pi_freeze = true`; the other checks (non-null, aligned, size
   at most `isize::MAX`, inhabited, vtable) always apply. The printed changes to
   `pointee_info`, `syn_pointee` and `check_value` are approved; the deviation is documented
   in `minirust-ops.md` (MiniRust requires dereferenceability also for references to
   non-`Freeze` types, and uses `freeze` only for aliasing). Option (2) (split the ownership
   of a byte into a liveness part and a contents part) is queued separately as a follow-up,
   not part of this branch. Internal: the law takes the later credits
   `£ (mty_nsafe (ty_mty ty) * S g)` as proposed; the load sites pay them from their
   budgets.
7. (2026-12-21, the open decision of "Checkpoint C: fifth session") The size bound
   (`size ≤ isize::MAX`): option (a'). `check_ptr` checks it only when `pi_freeze = true`
   (like `dereferenceable`), except for `PTBox`, which always gets the full check (the
   freeable of a box shows that the whole block is live). The printed `check_ptr` treats
   `PTBox` separately (approved). The deviation (dereferenceability and the size bound are
   not checked for references to non-`Freeze` pointees) is documented in `minirust-ops.md`;
   the queued follow-up (the split of the ownership of a byte) would remove it and is not
   part of this branch.
8. (2026-12-21, the open decision of "Checkpoint C: sixth session") Mutable references:
   option (A). `check_ptr` checks dereferenceability and the size bound only for `PTBox`
   (always) and for `PTRef Immutable` with `pi_freeze = true`, not for `PTRef Mutable` (any
   pointee); the other checks (non-null, aligned, inhabited, vtable) always apply. The
   printed change to `check_ptr` (it depends on the mutability) is approved; the deviation is
   documented in `minirust-ops.md` ("mutable references, and references to non-`Freeze`
   pointees, are not checked for dereferenceability or the size bound"). `mty_nsafe` counts
   only the shared references whose check needs a guard opening; the `uniq_ty` /
   `uniq_drop_ty` proofs need no borrow opening. The byte-ownership-split follow-up (queued
   separately, not part of this branch) would remove these deviations.
9. (2026-12-21, open decision 1 of "Checkpoint C: seventh session") `mod_ty`: option (a). A
   new field of `Isoₛ` (printed, approved): the check at `syn_mty 𝔄` implies the check at
   `syn_mty 𝔅` along the iso (`syn_iso_check`), and `mty_nsafe (syn_mty 𝔄) ≤ mty_nsafe
   (syn_mty 𝔅)` (`syn_iso_nsafe`); proved for `isoₛ_id_id`, `isoₛ_compose`, `sum_list_isoₛ`.
10. (2026-12-21, open decision 2 of "Checkpoint C: seventh session") Option (V1): `vtable_ptr_ty`
   gets its own syntactic type (as `uniq_dropₛ` in decision 1); `vtableₛ` and its
   `at_thin_ptr_pt` case are deleted. The printed changes to `syn_type`, `at_thin_ptr_pt`, `syn_meta`
   and the type of `vtable_ptr_ty` are approved.
11. (2026-12-21, the open decision of "Checkpoint C: eighth session") Option (G2):
   `gstruct_of` takes the field types `tyl : typel 𝔄l` (with the predicates of
   `fields_ty tyl`) instead of an arbitrary `type (Π! 𝔄l)`. The printed changes to the
   header of `gstruct_of` and the body of `struct_ty` (`gstruct_of L u tyl`) are approved;
   the instances of `typing/struct.v` are restated.

12. (2026-12-22, the open decision of "Checkpoint C: ninth session") Option (L1).
   `type_load_own_ty_copy_instr` and `type_load_shr_ty_copy_instr` get the premise
   `lctx_lft_alive E L (ty_lft ty)` (printed, approved; their uses in the examples get one
   more `solve_typing` goal). The law `ty_check` (and `st_check`) needs the guard of
   `@[ty_lft ty]` only when `mty_nsafe (syn_mty 𝔄) ≠ 0` (the premise
   `⌜mty_nsafe (syn_mty 𝔄) ≠ 0⌝ → G &&{↑NllftG}&&> @[…]`). `type_udrop_move_instr` gets the
   premise `mty_nsafe (ty_mty ty) = 0 ∨ lctx_lft_alive E L (ty_lft ty)` (printed, approved);
   `typing/drop_box.v` discharges the left disjunct by computation (`by left`). The printed
   `gt_check` field of `ghost_type` is confirmed.

13. (2026-12-22, the open decision of "Checkpoint C: tenth session") Option (K1). The law
   `ty_check` (and `st_check`) takes no credits and gives `▷^(S g) ◇ ⌜check_value σ (syn_mty
   𝔄) v⌝`, handing back `G`, `heap_ctx σ` and the ownership (`pt_check`, `gt_check` are
   unchanged: they need no later). The shared reference to a `Freeze` referent opens the
   guard of its bytes with `lguards_open_two_simultaneously` (closed at once, without laters,
   as in `guards_and_pers_with_excl`); the persistent liveness fact is derived under the
   laters without consuming the bytes or `heap_ctx σ`; the facts of the fields of a struct,
   of a payload and along an iso combine under the same laters. Each load site pays `£ (S
   g)` once. Internal only; it replaces the credit part of decision 6.

14. (2026-12-22, open decision 1 of "Checkpoint C: eleventh session") Option (C1). The law
   (`ty_check`, `st_check`, `pt_check`, and the printed `gt_check`) is stated over fancy
   values: for `syn_fval x = Some fv` and any MiniRust value `v` with `fv_agree (syn_mty 𝔄)
   fv v`, the check of `v` (instead of `syn_val x = Some v`). `fv_agree m fv v`
   (`lang/fvalue.v`, printed) is structural: a cell agrees with any value, a tuple field by
   field, a variant by its tag and payload, a union with any value, any other fancy value is
   `fv_lift v` (`fv_agree_refl`: `fv_agree m (fv_lift v) v`). A new lemma `frepr_fv_agree`
   proves it from `frepr` for the bytes of a typed move (`gcont_open` gives it, and so
   `wp_gcont_load_move` / `wp_bytes_own_move`). The field `syn_iso_check` of `Isoₛ` changes
   form accordingly (approved printed change).
15. (2026-12-22, open decision 2 of "Checkpoint C: eleventh session") Option (P1).
   `type_pcell_load_sc_instr` and `type_pcell_mcas_instr` get the premise `lctx_lft_alive E
   L (ty_lft ty)` (printed, approved; they have no uses in the examples).

### Part 4: closing (2026-12-23)

Stage 4 complete. Checks at `242ba92f` plus the closing commit (which changes only the manifest
and the generated reports): `make -j16 vos`, `make -j16 vok`: clean; every `.vo` rebuilt
(one target per `make`): clean; no `Admitted`/`admit`; `MINIRUST_SRC=~/minirust make
interface-axioms` (which also regenerates the reports): no warnings, axioms only
`functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (293
theorems); `tools/interface/closure_check.py`: 0 missing (after adding `dereferenceable` and
`mty_nsafe` to the manifest); no private paths. Not merged into `main`.

Printed-statement changes of the whole branch vs `origin/main` (`design_docs/interface.md`,
compared item by item, locations ignored), each approved or a weakening:
- Decided design item 1 (2026-12-20; `MPtr (pt : ptr_type)`, wide pointers as pointer
  values): `Value` (`VWPtr`), `ptr_vmeta`, `mty`, `ptr_type`, `mutability`, `pointee_info`,
  `pt_kind`, `ls_kind`, `mty_size`, `pt_size`, `mty_align`, `mty_wf`, `mty_wfb`, `val_wf`,
  `encode_value`, `encode_pval`, `decode_value`, `decode_pval`, `null_niche_wf`, `value_le`,
  `mty_used`, `mty_pbytes`, `pt_pbytes`, `FValue`, `fv_lift`, `fv_unlift`, `meta_cmp`,
  `val_cmp`, `un_op_eval` (`ThinPtrOp`/`MetaOp` on `VWPtr`), `vmeta_val`, `val_vmeta`,
  `ptr_mty`, `ptr_value`, removed `fat_mty`, `vtable_fat_mty`; the programs that take the thin
  pointer or the metadata of a wide pointer with `UnOp ThinPtrOp`/`UnOp MetaOp` instead of
  `Proj 0`/`Proj 1`, or build wide pointers with `ConstructWideOp` (raw in place programs):
  `pe_place_a`, `pe_place_p`, `ptr_addr`, `widen`, `sub_ptr`, `px_cnt`, `px_expr`,
  `slice_elem`, `size_expr`, `align_expr`, `root_size_expr`, `root_align_expr`,
  `type_slice_len_instr`, `type_slice_len_own_instr`, `type_slice_len_uniq_instr`,
  `type_delete_own_slice_instr`, `type_rptr_len_instr`, `type_delete_own_tstruct_instr`,
  `type_transmute_ptr_int_instr`, `type_transmute_int_ptr_instr` (`ptr_mty MKThin` for the
  old `MPtr`).
- Decided design item 2 and decisions 1, 10 (the per-type pointer types, `uniq_dropₛ`,
  `vtable_ptrₛ`): `syn_type`, `inh_syn_type`, `proph_interp_of_syn_type`,
  `abstracted_syn_type`, `indep_interp_of_syn_type`, `ξl`, `syn_abstract`, `vπ`, `syn_val`,
  `pbrel`, `syn_meta`, `syn_pointee`, `lm_pointee_ls`, `kind_ls`, `at_thin_ptr_pt`,
  `uniq_drop_ty`, `vtable_ptr_ty`, `drop_box_fn` (the box loaded at its `PTBox` type).
- Decided design item 3: `syn_inhabited`. Decisions 6, 7, 8: `pointee_info` (`pi_freeze`),
  `syn_freeze`, `dereferenceable`, `check_safe_ptr`, `check_ptr`.
- Decided design item 5 (the checks): `head_step` (`LoadScS`, `LoadNa2S`, `MCasFailS`,
  `MCasSucS`, `MCasStuckS`, `UnOpS`, `MemCopyNa2S` and their comments), `check_value`,
  `un_op_check`, `bytes_check`; decision 2: `bin_op` (`ConstructWideOp (pt : ptr_type)`),
  `bin_op_eval` (`BinOpWide` checks), `syn_ptr_type` and the programs of the unsizing rules
  (`type_unsize_shr_gen_instr`, `type_unsize_own_gen_instr`, `type_unsize_uniq_gen_instr`,
  `type_unsize_shr_instr`, `type_unsize_shr_path_instr`, `type_unsize_own_instr`,
  `type_unsize_own_path_instr`, `type_unsize_uniq_instr`, `type_unsize_rptr_instr`,
  `type_unsize_dyn_own_instr`, `type_unsize_dyn_shr_instr`, `type_unsize_pcell_own_instr`,
  `type_unsize_pcell_shr_instr`).
- Decided design item 6 and decision 5 (erasure in cells): `mty_erase`, `cell_sm`,
  `cell_meta`, `lm_wfb`, `frepr`.
- Decisions 9, 13, 14 (the law): `Isoₛ` (`syn_iso_check`, `syn_iso_nsafe`), `ghost_type`
  (`gt_check`), `fv_agree`, `mty_nsafe`.
- Decision 4: `drop_spec`, `drop_unwind_spec`, `drop_box_spec`. Decision 11: `gstruct_of`,
  `gstruct_ty`. Decision 12: `type_load_own_ty_copy_instr`, `type_load_shr_ty_copy_instr`,
  `type_udrop_move_instr`. Decision 15: `type_pcell_load_sc_instr`, `type_pcell_mcas_instr`.
- Weakenings (new premises only): `type_transmute_instr` (the values of the target type pass
  the check in every heap); `type_unsize_shr_gen_instr`, `type_unsize_shr_instr`,
  `type_unsize_shr_path_instr` (the lifetimes of the result type alive, besides their
  approved program change).

Open items after stage 4: none on this branch. Queued separately: the split of the ownership
of a byte into liveness and contents (it would remove the deviations of decisions 6–8).

### Checkpoint D: fourteenth session (2026-12-23): transmutes, byte copies, wide pointers

Done:
- `head_step` (`lang/lang.v`): `UnOpS` requires `un_op_check σ op v'` (a transmutation
  checks its result at the target type, MiniRust's `transmute`; the other unary operators
  need nothing); `MemCopyNa2S` requires `bytes_check σ m bs2` (the value of the copied
  bytes, if they decode at `m`, passes `check_value`); the binary operator is
  `ConstructWideOp (pt : ptr_type)` (decision 2) and `BinOpWide` requires `check_value σ
  (MPtr pt) (VWPtr l vm)`. The unused `bin_op_eval_state` (state-independence of
  `bin_op_eval`, no longer true) is deleted.
- WP lemmas (`lang/lifting.v`): `pure_un_op` gets the premise `∀ σ, un_op_check σ op v'`
  (solved by `done` for the operators other than transmutations); `pure_wide_len`,
  `pure_wide_vtable` at `ConstructWideOp (PTRaw k)`; the closures `bytes_check_upd`
  (`bytes_check_upd_pure`, `bytes_check_upd_of`); `wp_construct_wide_chk`;
  `wp_memcopy_chk`, `wp_memcopy_guarded_gen_chk` (closures), `wp_memcopy`,
  `wp_memcopy_guarded_gen`, `wp_memcopy_guarded` (pure premises).
- Place programs (`place_expr.v`, `lpath.v`): the wide pointers of places are raw
  (`ConstructWideOp (PTRaw k)`; `widen` takes the metadata kind of the field).
- Typing: `syn_ptr_type 𝔄` (`prophecy/syn_type.v`, printed) is the pointer type of a
  syntactic type of pointers, the argument of `ConstructWideOp` in the unsizing rules (their
  printed programs, decision 2) and in the examples' programs. `wp_construct_wide_ty`
  (`value_ctx.v`) discharges the check from the law `ty_check` of the result type. The
  unsizing rules (`unsize.v`, `unsize_uniq.v`, `dyn_rules.v`, `pcell_slice.v`, `rptr.v` at
  `PTRaw MKLen`) build the ownership of the result before the step and check it; the shared
  unsizings of a generic pointee (`type_unsize_shr_gen_instr`,
  `type_unsize_shr_path_gen_instr`, and their slice instances `type_unsize_shr_instr`,
  `type_unsize_shr_path_instr`) get the premises `lctx_lft_alive E L κ` and
  `lctx_lft_alive E L (ty_lft ty')` (`ty_lft ty` for the slice instances): the check of a
  shared reference to a `Freeze` pointee opens the guard of the referent (as decision 12 for
  the copies; a printed weakening). The trait-object and cell unsizings need no premise
  (their pointees are not `Freeze`: no guard), nor the boxes and unique borrows.
- Transmutes (`typing/minirust_ops.v`): `type_un_op_instr` (local) gets the premise that the
  values of the result type pass the check; `type_transmute_instr` gets the premise `∀ σ y
  w, ty2.(ty_val) y = Some w → check_value σ (ty_mty ty2) w` (a printed weakening; its
  instances discharge it: integers, Booleans, raw pointers).
- Byte copies (`place_memcpy.v`): `gcont_c_open` also gives the agreement `fv_agree`;
  `wp_gcont_c_memcopy`, `wp_bytes_frz_memcopy`, `wp_bkfrz_memcopy_nocell` take closures
  for the check; `type_memcpy_copy_place_instr` and `type_memcpy_move_place_instr` discharge
  it from the law with their existing premise `lctx_lft_alive E L (ty_lft ty)` (the credits
  `£ (S g)` from the first step); `wp_gcont_memcopy` (`gmb_cells.v`, used by the tests)
  takes a pure premise.
- Choice (no decision needed, documented in `minirust-ops.md`): `bytes_check` checks the
  copied bytes only if they decode at the type of the copy; the copy stays a verbatim byte
  copy (no new UB for bytes that do not decode, unlike MiniRust's typed copy).
  Superseded (user decision 2026-12-23, branch `memcpy-untyped`): `MemCopy` models MIR's
  `CopyNonOverlapping` as an untyped copy of abstract bytes; `bytes_check`, its closures and
  the `_chk` copy lemmas are removed (`minirust-ops.md`, section on `CopyNonOverlapping`),
  and the memcpy rules lose their premise `lctx_lft_alive E L (ty_lft ty)`.
- Docs: `minirust-ops.md` (the `ConstructWidePointer` and `Transmute` rows, the B1 (a) text
  and the byte-copy deviation; the old trait-object deviation (4) is removed); the manifest
  (the "Value variables" note, `un_op_check`, `bytes_check`, `syn_ptr_type`, the comment of
  `check_value`).

### Checkpoint C: thirteenth session (2026-12-22): the checks at the typed loads done

Done (committed after a clean `make -j16 vos`/`vok`):
- `head_step`: `LoadScS`, `LoadNa2S`, `MCasFailS`, `MCasSucS`, `MCasStuckS` require
  `check_value σ m v` of the loaded (current) value (`lang/lang.v`); `check_value_triv`
  moved to `lang/lang.v`, with `check_value_raw`, `val_noptr`, `check_value_noptr` and the
  tactic `solve_check_value_triv` (raw pointers, erased types, values without pointers).
- WP lemmas (`lang/lifting.v`): the closure `check_upd E m v P Q` (run in the heap of the
  checking step), `check_upd_pure`; `wp_load_sc_chk`, `wp_load_na_chk`, `wp_mcas_chk` (with
  `P`), `wp_load_na_guarded_ex_chk`, `wp_load_na_guarded_gen_chk`, `wp_load_na_guarded_chk`
  (closures with `P = True`, the guard handed back next to `Q`); the old lemmas take the
  pure premise `∀ σ, check_value σ m v`. `typing/gmb_cells.v`: `wp_gcont_load_move` (a
  closure for any value that agrees with the fancy value, `gcont_open` gives the agreement),
  `wp_gcont_mcas_sub` and `wp_load_sc_guarded_gen_chk`, `wp_gcell_load_sc_shared_thin_ptr` take
  closures; the other sub-value lemmas a pure premise. `place_ghost.v`: `pkg_credits2` (two
  packages from one `⧗(S (S D))`). `type.v`: `ty_check_upd`, `ty_check_upd_val` (the closure
  from the law, a guard of the lifetimes and `£ (S g)`).
- The typed load sites: `type_load_own_ty_copy_instr` (`value_ctx.v`),
  `wp_shr_ty_load`/`type_load_shr_ty_copy_instr` (`shr_bor.v`), `type_pcell_load_sc_instr`
  and `type_pcell_mcas_instr` (`pcell.v`; the MCAS gets the credits of the contents from the
  receipt `⧖(S di max gi)` of the borrowed contents and a third `⧗1` of
  `wp_cumulative_time_receipt_linear`), `type_move_place_instr` and `wp_bkfrz_load_nocell`
  (`place_own.v`), `type_udrop_move_instr` (`uniq_drop.v`; the guard only when `mty_nsafe ≠
  0`), `wp_read_place` and the shared-root read `type_read_vplace_pshr_root_local_instr`
  (`place_read.v`; both get the internal premise `lctx_lft_alive E L (ty_lft ty)`, passed
  by the internal rules `read_proj_unf_instr`, `type_read_shr_root_ctx(_sized)_instr` of
  `place_proj_rules.v` from the printed `type_read_proj_instr`, and by `drop_flag.v`); the
  raw-pointer and integer loads (`lpath.v`, `place_resolve.v`, `pctx_tree.v`,
  `place_pshr.v`, `bytes_layout.v`, `place_sum.v`, `place_sum_any.v`, `proofmode.v`) by
  `solve_check_value_triv`. `wp_own_ty_load` (`own.v`, used by `examples/own.v`) and the
  test lemma `wp_store_load` (`minirust_tests.v`) take the pure premise.
- `lang/lib/spawn.v`: the join loads the result at `mty_erase m` (the library does not
  track the validity of the result; documented in `minirust-ops.md`).
- `minirust-ops.md`: the deviations of B1 (a); the manifest prints `check_value`,
  `check_ptr`, `check_safe_ptr`, `fv_agree`.

Next: checkpoint D (`TransmuteOp`, `MemCopy`, `ConstructWideOp (pt : ptr_type)`); the
docs still open: the "Translation to MiniRust" note of the manifest (value variables and
typed loads now run `check_value`), the `ConstructWidePointer` row of `minirust-ops.md`
(after D); then the closing checks (`vos`/`vok`, `Print Assumptions`, the interface and its
closure check, the classification of the printed changes).

### Checkpoint C: twelfth session (2026-12-22): decisions 14 and 15 done

Done (committed after a clean `make -j16 vos`/`vok`):
- Decision 14: `fv_agree` (`lang/fvalue.v`) with `fv_agree_tuple`, `fv_agree_enum`,
  `fv_agree_refl`, and `frepr_fv_agree` (bytes that keep the plain bytes of represented fancy
  bytes decode to a value that agrees with the fancy value); `gcont_open` gives
  `⌜fv_agree m fv v⌝` for the loaded value. The law fields `ty_check`, `st_check`,
  `pt_check`, `gt_check` (`typing/type.v`) take `fv` and `v` with `syn_fval x = Some fv` and
  `fv_agree (syn_mty 𝔄) fv v`. New internal lemmas `fv_agree_check` (a value that agrees with
  `fv_lift w` passes the check if `w` does), `syn_fval_agree_nocell` (for a type without
  cells, reduce to the MiniRust value); the tactic `solve_check_agree` (used by
  `solve_ty_check_triv`, `solve_pt_check_triv`, `solve_gt_check_triv`). `syn_iso_check` of
  `Isoₛ` is `syn_fval (f x) = Some fv' → fv_agree (syn_mty 𝔅) fv' w → ∃ fv v, syn_fval x =
  Some fv ∧ fv_agree (syn_mty 𝔄) fv v ∧ (check_value σ (syn_mty 𝔄) v → check_value σ
  (syn_mty 𝔅) w)` (one source value per target value, so that `mod_ty` runs the law of the
  inner type once); proved for `isoₛ_id_id`, `isoₛ_compose`, `sum_list_isoₛ`, the iso of
  `uninit_plus_struct`. Law proofs restated: `fields_ty_check` (`Forall3 fv_agree` over the
  fields; new `Forall3_lookup_intro`, `fv_agree_struct_mty`), `gstruct_of`, `enum_ty` (new
  `enum_mty_variant_agree`), `mod_ty`, `fix_ty`/`Tn'`, the pointer types (`own_ty`, `shr_ty`,
  `uniq_ty`, `uniq_drop_ty`, `vtable_ptr_ty` via `syn_fval_agree_nocell`), `uninit`, `slice_ty`.
- `pcell_ty lm` (internal, the body is not printed): its ownership has the pure fact
  `lm_erased (`lm)` (`mty_erase (lm_mty lm) = lm_mty lm`; `lm_erased_cell_meta`,
  `lm_erased_syn_wlm`): the law of a cell holds for any value that agrees with `FVCell g`
  only if the MiniRust type of the cell is erased, which holds for every cell of the
  development (`syn_wlm 𝔄`) but not for `pcellₛ lm` with an arbitrary `lm`.
- Decision 15: the premises on `type_pcell_load_sc_instr` and `type_pcell_mcas_instr` (not
  used yet by the proofs).

Next: the `head_step` premises, the WP lemmas and the load sites (the plan of the eleventh
session; the helpers `ty_check_upd`/`ty_check_upd_val` build the closure from the law).

### Checkpoint C: eleventh session (2026-12-22): decision 13 done; two open decisions (values with cells at typed moves; the cell load rules)

Done (committed after a clean `make -j16 vos`/`vok`):
- Decision 13: `ty_check`/`st_check` (`typing/type.v`) take no credits and give
  `(▷^(S g) ◇ ⌜check_value σ (syn_mty 𝔄) v⌝) ∗ G ∗ heap_ctx σ ∗ …`. New internal lemmas
  `laterN_except_0_pure_intro`, `laterN_except_0_pure_mono`, `laterN_except_0_pure_sep`
  (`typing/type.v`, before `solve_ty_check_triv`). Proofs redone: `shr_ty` (`shr_bor.v`: the
  guard of the bytes opened with `lguards_open_two_simultaneously` and closed at once; the
  liveness under the laters by a persistent `iAssert`), `fields_ty_check`/`gstruct_of`
  (`struct.v`), `enum_ty` (`sum.v`), `mod_ty`, `fix_ty` (`Tn'`), `own_ty`, `uniq_ty`,
  `uniq_drop_ty`, `uninit`, `spawn.v`, the coercions of `type.v` and the tactic
  `solve_ty_check_triv`.

Not done: the `head_step` premises, the WP lemmas, the load sites (a draft of the
`head_step` premises and of the WP lemmas with a check closure is described below; it is not
committed). Planned shape (internal): `check_upd E m v P Q := ∀ σ, P -∗ heap_ctx σ ={E}=∗
⌜check_value σ m v⌝ ∗ heap_ctx σ ∗ Q` (`lang/lifting.v`), run by the WP lemmas in the heap of
the checking step (`LoadScS`, `LoadNa2S`); `_chk` variants of `wp_load_sc`, `wp_load_na`,
`wp_load_na_guarded_ex`, `wp_load_na_guarded_gen` take the closure, and the existing lemmas
take the pure premise `∀ σ, check_value σ m v` (raw pointers, erased types and
`check_value_triv`: a new tactic `solve_check_value_triv`); a typed load site builds the
closure from the law and `£ (S g)` (e.g. `wp_read_place` gets a second package of credits
from the same `⧗(S (S D))`, by `cumulative_persistent_time_receipt_get_credits` on each
`⧗1`).

Open decision 1 (blocks the typed moves; printed impact in some options): values with cells
at typed moves. The moves of a value of any type (with cells: `wp_bytes_own_move` of `value_ctx.v`, through
`wp_gcont_load_move` of `gmb_cells.v`, used by `type_move_place_instr` (`place_own.v`) and
`type_udrop_move_instr` (`uniq_drop.v`), both with the program `!ᵐ{ty_mty ty} …`) are typed loads at
`ty_mty ty`, so `LoadNa2S` with its check needs `check_value σ (ty_mty ty) v` for the loaded
value `v`. The law gives the check only for `syn_val x = Some v`, and `syn_val` is `None` on
every value with a cell (`pcellₛ` has no MiniRust value; the structs, enums, unions with a cell
field inherit `None`). So for a type with a cell and a safe pointer outside the cell, e.g. a
struct `(&'a i32, PCell<u8>)`, the law says nothing, and the check of the pointer field cannot
be proved at the move (the value in transit is only related to its fancy value by
`gtransit`: `∀ w0, fv = fv_lift w0 → v = w0`). Options:
- (C1) The law over fancy values: `ty_fval x = Some fv → fv_agree (syn_mty 𝔄) fv v → …
  ▷^(S g) ◇ ⌜check_value σ (syn_mty 𝔄) v⌝`, with a structural `fv_agree m fv v` (the
  MiniRust value `v` is `fv` outside its cells; any value at a cell, whose MiniRust type is
  erased, so its check is trivial); `fv_agree m (fv_lift w) v ↔ v = w`. The moves prove
  `fv_agree` from the representation (a new lemma: the bytes `fbs` with `frepr R m fbs fv`,
  decoded after the cells are read, `decode_value m (fb_mix … bs) = Some v`, agree with `fv`;
  by induction on `frepr`), carried by `gtransit`. All the law proofs are restated over
  `syn_fval` (`gstruct_of`, `enum_ty`, unions, `pcell` (trivial), `slice`). Printed: decision
  9's field `syn_iso_check` of `Isoₛ` becomes its `fv_agree` form (`syn_fval` along the
  iso), and `fv_agree` is printed with it.
- (C2) The MiniRust type of a type with cells erases all its safe pointers (as the cells
  themselves, decision 6): `syn_meta` of a struct, enum or union with a cell field is erased
  (a printed change to `syn_meta`/`syn_mty`). A documented deviation: MiniRust checks the
  pointers outside the cells of such values at a typed copy or move.
- (C3) The move rules of types with cells load at `mty_erase (ty_mty ty)` (printed programs of
  `type_move_place_instr`, `type_udrop_move_instr` and the value moves; the same deviation as
  (C2), only at moves).
Recommendation: (C1) (faithful to MiniRust; one printed field changed in form, and the law
stays internal), or (C2) if the smaller change is preferred.

Open decision 2 (printed premises): the cell load rules have no liveness premise for the
lifetimes of the loaded type, which the law needs when `mty_nsafe (ty_mty ty) ≠ 0` (the
situation of decision 12): `type_pcell_load_sc_instr` (copy out of a cell through its
permission, `Load ScOrd (ty_mty ty)`) and `type_pcell_mcas_instr` (the failing and the
succeeding `MCAS` check the current contents, at `ty_mty ty`). Options:
- (P1) the premise `lctx_lft_alive E L (ty_lft ty)` on both rules (printed; their uses in the
  examples, e.g. `pcell_example.v`, get one more `solve_typing` goal), as (L1) of decision 12;
- (P2) the premise `mty_nsafe (ty_mty ty) = 0 ∨ lctx_lft_alive E L (ty_lft ty)` (as
  `type_udrop_move_instr`).
Recommendation: (P1).

### Checkpoint C: tenth session (2026-12-22): decision 12 done; open decision (the credits of the law)

Done (clean `make -j16 vos`/`vok`, committed):
- Decision 12: `ty_check`/`st_check` (`typing/type.v`) take
  `⌜mty_nsafe (syn_mty 𝔄) ≠ 0⌝ → G &&{↑NllftG}&&> @[ty_lft]`; the proofs that use the guard
  derive the premise (`shr_ty`: `mty_nsafe` is 1 for a `Freeze` referent; `fields_ty_check`
  (its guard premise is conditional on the sum over the fields), `gstruct_of`, `enum_ty`,
  `mod_ty` (`syn_iso_nsafe`), `fix_ty`/`Tn'`). The premises of the three printed rules and
  their uses (`drop_box.v`, the examples `array.v`, `box_slice.v`, `get_snd.v`,
  `pcell_compound.v`, `pcell_example.v`, `pcell_move.v`, `pcell_parts.v`, `pcell_tail.v`,
  `slice.v`, `tstruct_place.v`, `two_phase.v`, `uniq_shr_blocked.v`). The new premises are
  not used by the proofs yet (the load sites use them).

Open decision (blocks the load sites; no printed impact): the credits of the law cannot be paid
at the load sites. The law takes `£ (mty_nsafe (syn_mty 𝔄) * S g)` (decision 6, internal),
and the load sites would pay them from their budgets. These budgets are fixed per step: a typed
load is one step (`LoadScS`) or two (`Na1`/`Na2`), and the credits available at a load site
come from the time receipts, `£ (advance_credits D)` with `advance_credits D = 10 D² + 10 D +
10` (`pkg_credits`, `wp_persistent_time_receipt`), where `D` is the depth of the place or the
value (`g ≤ D`). `mty_nsafe` is not bounded by the depth: a struct of `N` shared references to
`i32` (a `Copy` type, depth 1 as a value) has `mty_nsafe = N`, and needs `2 N` credits, more
than the `30` of `advance_credits 1` once `N > 15`. So the decided law cannot be used by the
typed read and load rules for such types. Options:
- (K1) The law gives the check under laters instead of taking credits:
  `… -∗ G -∗ heap_ctx σ -∗ ty_gho_own x d g tid ={E}=∗ ▷^(S g) ◇ ⌜check_value σ (syn_mty 𝔄) v⌝
  ∗ G ∗ heap_ctx σ ∗ ty_gho_own x d g tid` (no credits). For a shared reference to a `Freeze`
  pointee, the guard of its bytes (`g+1` laters) is opened with the simultaneous opening of
  the guarding library (`lguards_open_two_simultaneously`, whose closing needs no later, as in
  `guards_and_pers_with_excl`); the persistent `▷^(g+1) ◇ ⌜live bytes⌝` is derived from the
  opened bytes and `heap_ctx σ` without consuming them, and the guard is closed at once. The
  facts of the fields of a struct, of a payload, along an iso, combine under the same laters.
  The load site pays `£ (S g)` once (`lc_fupd_elim_laterN`), which every budget has
  (`advance_credits D ≥ S D`). `mty_nsafe` then only decides whether the guard of the
  lifetimes is needed (decision 12). Internal only (the law is not printed); it replaces the
  internal credit part of decision 6.
- (K2) Keep the credits; the typed read and load rules get a printed premise bounding
  `mty_nsafe (ty_mty ty)` by the budget of their depth (restrictive, and the depth is not
  known in the rules' statements).
- (K3) Keep the credits; the programs of the read and load rules take extra steps (e.g. a
  `Skip` per shared reference) to get more credits (printed programs change).
Recommendation: (K1).

### Checkpoint C: ninth session (2026-12-22): decision 11 and the law `ty_check` done; open decision (load rules without the liveness premise)

Done:
- Decision 11 (commit `8208d586`, clean `make -j16 vos`/`vok`): `gstruct_of L u (tyl: typel 𝔄l)`
  has the predicates of `fields_ty tyl`; `gstruct_ty L u tyl := gstruct_of L u tyl`; the
  notation `struct_of` and the `struct_of_*` instances are deleted; `struct_copy`,
  `struct_send`, `struct_sync`, `struct_res_own`, `struct_resolve`, `struct_type_ne`,
  `struct_type_contractive` are proved from the `fields_*` instances.
- The law (clean `make -j16 vos`/`vok`): the field `ty_check` of `type` (last field): from
  `llft_ctx`, `G &&{↑NllftG}&&> @[ty_lft ty]`, `G`, `£ (mty_nsafe (syn_mty 𝔄) * S g)`,
  `heap_ctx σ` and `ty_gho_own x d g tid`, for `syn_val x = Some v`, an update at
  `E ⊇ ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN` gives `⌜check_value σ (syn_mty 𝔄) v⌝` and gives
  back `G`, `heap_ctx σ` and the ownership. `st_check` of `simple_type` (the same from the
  persistent `st_gho`), `pt_check` of `plain_type` (an entailment `pt_gho x tid -∗ heap_ctx σ
  -∗ ⌜check_value …⌝`), `gt_check` of `ghost_type` (pure; `ghost_type` is printed in full,
  so this is a printed change, the decided form of "Checkpoint C: sixth session").
  Tactics `solve_ty_check_triv`, `solve_pt_check_triv`, `solve_gt_check_triv` (with
  `check_value_triv`: no pointer, tuple or enum in the MiniRust type, or a value that is
  none of those). Proofs: `shr_ty` (a `Freeze` referent: the guard of `shr_ty_own` composed
  with `G`, opened with `£ (S g)`, `vbytes_frz_alive`; then `check_safe_ptr_intro`; the
  function-pointer and join-handle cases of `at_thin_ptr_pt` by `at_thin_ptr_pt_cases`), `own_ty`
  (`freeable_sz_alive`, moved to `typing/freeable_util.v` with the bound inside), `uniq_ty`
  and `uniq_drop_ty` (outside the borrow; `uniq_drop_ty`'s ownership and resolved
  ownership get `vptr_ok x.1 x.2` next to `ty_vvalid`, internal, given by its two
  constructors from the alignment of the bytes), `vtable_ptr_ty` (`heap_vtable_lookup`),
  `gstruct_of` (`fields_ty_check`, `gstruct_mty_cases`, `check_value_struct_mty`,
  `mty_nsafe_struct_mty`), `enum_ty` (`enum_mty_variant`), `mod_ty` (decision 9's fields),
  `Tn'`/`fix_ty` (limit preservation); the other types by the tactics (`uninit`,
  `ptr_ty`, `rptr_ty`, `fn_ptr_ty`, `join_handle` by a case on the value).
  New internal lemmas: `heap_ctx_deref`, `heap_ctx_bytes_alive` (`lang/heap.v`),
  `check_value_ptr_value`, `check_safe_ptr_intro` (`typing/type.v`).
- Not yet: the premises of `head_step`, the WP lemmas and the load sites (and so
  `check_value` and the new lemmas are still unused by the semantics).

Open decision (blocks the load sites; printed impact): three printed load rules have no
liveness premise for the lifetimes of the loaded type, which the law needs (the guard of
`@[ty_lft ty]`, for the shared references to `Freeze` pointees in the loaded value):
`type_load_own_ty_copy_instr` (copy out of a box), `type_load_shr_ty_copy_instr` (copy out
of a shared reference: only `κ` is known alive, not the lifetimes of `ty`; the sharing
predicate of `ty` at `κ` does not record `κ ⊑ ty_lft ty`), `type_udrop_move_instr` (move
out of a droppable borrow). The read and move rules of places got the premise
`lctx_lft_alive E L (ty_lft ty)` in stage 2 (B1 (b)); these three did not. For
`type_udrop_move_instr` the premise cannot be discharged at its uses in `typing/drop_box.v`
(the drop of a box of a type whose lifetimes may be dead, `may_dangle`: the moved value is a
`box_ty ty`, whose check needs no token). Options:
- (L1) the premise `lctx_lft_alive E L (ty_lft ty)` on the two copy rules (printed; their
  uses in the examples, e.g. `get_snd.v`, `array.v`, `box_slice.v`, `pcell_compound.v`, get
  one more `solve_typing` goal); and for `type_udrop_move_instr` the law in a weaker form,
  where the guard of `@[ty_lft ty]` is needed only if `mty_nsafe (syn_mty 𝔄) ≠ 0` (the only
  checks that open a guard are those of shared references to `Freeze` pointees, which
  `mty_nsafe` counts), with the premise `mty_nsafe (ty_mty ty) = 0 ∨ lctx_lft_alive E L
  (ty_lft ty)` on `type_udrop_move_instr` (printed; `drop_box.v` discharges the left
  disjunct by computation for `box_ty`).
- (L2) as (L1) for the copy rules; `type_udrop_move_instr` keeps no premise but is stated
  only for `ty` with `mty_nsafe (ty_mty ty) = 0` (printed premise) and a separate rule with
  the liveness premise for the other types.
- (L3) the premise on all three rules, and `drop_box.v` moves the box out with a dedicated
  rule for boxes (internal or printed).
Recommendation: (L1).

### Checkpoint C: eighth session (2026-12-21): decisions 9 and 10 done; open decision (structs of a generic product type)

Done (clean `make -j16 vos` and `vok`, committed):
- Decision 9: `Isoₛ` (`prophecy/syn_type.v`) has the fields `syn_iso_check σ x` (if every
  MiniRust value of `x` passes `check_value σ (syn_mty 𝔄)`, every MiniRust value of
  `f ~~$ₛ x` passes `check_value σ (syn_mty 𝔅)`) and `syn_iso_nsafe` (`mty_nsafe (syn_mty 𝔄)
  ≤ mty_nsafe (syn_mty 𝔅)`); proved for `isoₛ_id_id`, `isoₛ_compose`, `sum_list_isoₛ`
  (`examples/list.v`: both are boxes at the same location, the zero-sized pointee of
  `rlistₛ 𝔄` needs only the non-null address of the box's check) and the inline iso of
  `uninit_plus_struct` (`typing/uninit.v`: a struct of padding fields, nothing to check).
- Decision 10: the constructor `vtableₛ` of `syn_type` is replaced by `vtable_ptrₛ`, the
  syntactic type of `vtable_ptr_ty` (its refinement is that of `at_thin_ptrₛ unitₛ`, `thin_ptr * ()`, so
  the printed rules of `typing/dyn_rules.v`, with `(l, ())`, are unchanged):
  `syn_meta vtable_ptrₛ = plain_meta (MPtr PTVTablePtr)`, `syn_val` is `ptr_val x.1 PMThin`,
  `pbrel` decodes at `MPtr PTVTablePtr` (the new cases of the printed fixpoints
  `indep_interp_of_syn_type`, `proph_interp_of_syn_type`, `abstracted_syn_type`, `syn_val`
  and `pbrel` are consequences of the new constructor); the `vtableₛ` case of
  `at_thin_ptr_pt` is deleted (an `at_thin_ptrₛ 𝔄` is a function pointer, a raw pointer of a join
  handle or a shared reference). `vtable_ptr_ty : type vtable_ptrₛ` (`typing/dyn.v`). New lemma
  `syn_val_vtable_ptr` (`typing/bytes_layout.v`), used by `dyn_rules.v`.
- `ls_size_align_lm_vtable` moved from `typing/lpath.v` to `lang/minirust_ops.v` (after
  `ls_size_align_lm`), so that the law of `type.v` can use it.

Open decision (blocks the law field `ty_check`; printed impact): structs of a generic
product type. `gstruct_of L u (ty : type (Π! 𝔄l)) : type (gstructₛ L u 𝔄l)` (printed)
takes any type of the logical product `Π! 𝔄l`, whose MiniRust type is zero-sized
(`zst_mty`), so the law of `ty` in the decided form (`check_value σ (ty_mty ty) v` for
`ty_val x = Some v`, with `£ (mty_nsafe (ty_mty ty) * S g)`) says nothing about the
components: a `type (Π! [at_thin_ptrₛ unitₛ])` whose ownership is `True` satisfies it, and its
`gstruct_of` is a struct with an unbacked shared reference, whose check (dereferenceability)
does not hold. So the law of `gstruct_of` is unprovable in the decided form (all other type
literals are fine: `enum_ty` and the unions take a list of types, `fields_cons_ty` is a
product). Options:
- (G1) The law states a structural check of the syntactic value instead: `syn_check σ x`
  (internal definition by recursion on `𝔄`: for `Π! 𝔄l` and `gstructₛ L u 𝔄l` the
  conjunction of the checks of the components, otherwise `∀ v, syn_val x = Some v →
  check_value σ (syn_mty 𝔄) v`), with the credits `£ (syn_nsafe 𝔄 * S g)` (`syn_nsafe`: the
  sum over the components of a product or a struct, otherwise `mty_nsafe (syn_mty 𝔄)`); a
  lemma gives `check_value σ (syn_mty 𝔄) v` from `syn_check σ x` and `syn_val x = Some v`
  (structs: the fields of `struct_mty` are the `syn_mty` of the components), so the load
  sites are unchanged. `mod_ty` must then carry the component checks along an iso of
  products (e.g. the swap `Π! [𝔄; 𝔅] ↔ Π! [𝔅; 𝔄]`, which satisfies the approved
  `syn_iso_check` trivially: both are zero-sized). Printed: the fields of decision 9 become `syn_iso_check σ x :
  syn_check σ x → syn_check σ (f ~~$ₛ x)` and `syn_iso_nsafe : syn_nsafe 𝔄 ≤ syn_nsafe 𝔅`
  (for types that are not products or structs they are the approved statements), and
  `syn_check`, `syn_nsafe` are printed with them. The law's credits differ from decision 6
  (`mty_nsafe (ty_mty ty)`) for products and structs.
- (G2) `gstruct_of` takes the list of the field types (`tyl : typel 𝔄l`) instead of a type of
  `Π! 𝔄l`, with the ownership, persistent predicate and sharing of `fields_ty tyl` (printed:
  the header of `gstruct_of` and the body of `struct_ty`, `gstruct_of L u (fields_ty tyl)` →
  `gstruct_of L u tyl`; `gstruct_of` and `struct_of` are used only in `typing/struct.v`, whose
  `struct_of` instances (`Copy`, `Send`, `Sync`, `ResOwn`, `resolve`, the non-expansiveness)
  are restated for `tyl`). The law and decision 9 stay as decided: nothing then reads the
  components of a product type, whose own law is the trivial check of a zero-sized type.
Recommendation: (G2) (smaller, and it keeps the decided law, credits and decision 9).

### Checkpoint B (in progress)

- `lang/minirust.v`: `mty_erase` (every pointer type to `PTRaw` of its metadata kind) with
  `fields_erase`, `vars_erase`, `mty_erase_tuple`/`_enum`/`_union`, `mty_size_erase`,
  `mty_align_erase`, `mty_pbytes_erase`, `vars_pb_erase`, `fields_disjoint_erase`,
  `mty_wf_erase`, `mty_erase_idem`, `mty_erase_sl`, `mty_erase_array`, `mty_erase_never`,
  `tail_sized_layout_erase`, `zip_fmap_erase`, `sl_hwf_erase`, `encode_value_erase`,
  `decode_value_erase`. Cells erase (decision 6): `cell_sm m := SM (mty_erase m) …`, the head
  fields of `cell_meta (LMTail …)` are erased, `lm_wfb` of a tail requires erased head fields;
  `lm_vmty_cell_meta` (now: `lm_hasdyn lm = false →` the erased type) and `lm_mty_cell_meta`
  state the erasure. Uninitialized memory needs nothing: `uninit_meta` is padding
  (`pad_mty`), without pointers.
- `lang/minirust_ops.v`: `kind_ls`, `lm_pointee_ls` (MiniRust's `PointeeInfo.layout`:
  `lm_strategy`, except that an invalid type gets the empty layout of its metadata kind, so
  that the pointer kinds stay those of `syn_kind`), `ls_kind_pointee`, `lm_pointee_ls_valid`.
- `prophecy/syn_type.v`: new syntactic type `vtableₛ` (the pointee of `vtable_ptr_ty`, a unit
  refinement); `syn_inhabited` (decision 3) and `syn_inhabited_of`; `syn_pointee`;
  `at_thin_ptr_pt` (`exec_funₛ` → `PTFnPtr`, `join_handleₛ` → `PTRaw MKThin`, `vtableₛ` →
  `PTVTablePtr`, otherwise `PTRef Immutable`); `syn_meta`: `at_thin_ptrₛ 𝔄` → `MPtr (at_thin_ptr_pt …)`,
  `uniq_borₛ 𝔄` → `PTRef Mutable`, `boxₛ 𝔄` → `PTBox` (the layout of `𝔄`); `pt_kind_pointee`,
  `pt_kind_box_pointee`, `pt_kind_at_thin_ptr`, `decode_value_ptr`, `syn_decode_at_thin_ptr`,
  `syn_decode_uniq_bor`, `syn_decode_box`; `ptr_val_wf` takes any pointer type of the kind.
- `typing/dyn.v`: `vtable_ptr_ty : type (at_thin_ptrₛ vtableₛ)`. `typing/uniq_cmra.v`: one more
  branch in two `destruct` patterns of `syn_type`.
- Open decision: `uniq_drop_ty` (`type (at_thin_ptrₛ 𝔄)`, the same syntactic type as `&shr`) gets
  `PTRef Immutable`, not `PTRef Mutable` as decided (MiniRust's `check_ptr` does not depend on
  the mutability, so the check is the same). `PTRef Mutable` needs a syntactic type of its own
  for `uniq_drop_ty` (a new `syn_type` constructor with the refinement of `at_thin_ptrₛ`).

Build state of checkpoint B (work in progress, not committed: the worktree has the edits,
and `~/vb-scratch/minirust-fixes-4-wip.patch` is `git diff` against the checkpoint A commit):
`make -k -j16 vos` is clean; `make -k -j16 vok` fails in 17 files (first errors):
`bytes_layout.v` 34 (`syn_mty_at_thin_ptr`: `syn_mty (at_thin_ptrₛ 𝔄) = ptr_mty (syn_kind 𝔄)` is no
longer true; restate it with `mty_erase`, and give `syn_pbytes`/`syn_bsize` lemmas for the
three pointer types: they depend only on `syn_kind`), `pbrel_nodes.v` 310 and `pcell.v` 193,
`pcell_slice.v` 40 (the cell metadata is erased: `lm_mty_cell_meta`/`lm_vmty_cell_meta` now
give `mty_erase`), `lty_forget.v` 133, `place_sum_any.v` 674, `view_discr.v` 285,
`pctx_xacc.v` 422, `bown_obs.v` 1505, `place_resolve.v` 469, `place_res.v` 209,
`place_forget_gen.v` 82, `lpath.v` 4357 (`pctx_root_layout`), `slice_subtype.v` 189,
`uniq_drop.v` 73 (all: sizes, possible bytes or decodings of pointer types that were
`ptr_mty (syn_kind 𝔄)` by computation; the lemmas above fix them), `examples/niche.v` 34
(`null_niche_mtys`: state the null niche with `null_niche_wf pt` and `el_wf_layouts`),
`examples/list.v` 91. The examples whose programs load or store boxes and references at
`ptr_mty MKThin` (`!ᵐ{ptr_mty MKThin}`, `<-{ptr_mty MKThin}`, `Load Na1Ord (ptr_mty MKThin)`
of a value of the type; written by checkpoint A from `MPtr`) must use the MiniRust type of the
type (`syn_mty (boxₛ 𝔄)` etc., the program of the rule); `vok` of 11 files ran into the
45-minute `coqc-timeout` (slow unification failures, presumably all from this mismatch):
`drop_box.v` and the examples `array.v`, `array_move_reassign.v`, `box_conv.v`,
`box_free.v`, `fn_ptr.v`, `get_snd.v`, `place_moved.v`, `place_own.v`, `place_res.v`,
`polonius.v`. Iterate on these with `coq-goals` first (not with `vok`).

Finding (needs a choice, internal statements only): `tctx_subtype_val` (`subtype.v`, not
printed) requires `ty_mty ty' = ty_mty ty`; with pointee-dependent pointer types, its uses
`tctx_subtype_own_ty`/`tctx_subtype_shr_ty` (boxes and references of a subtype whose
syntactic type differs) no longer have equal MiniRust types. Options: (i) weaken the premise
to `mty_erase (ty_mty ty') = mty_erase (ty_mty ty)` (needs `frepr` invariant under
`mty_erase`, a new lemma in `fvalue.v`); (ii) prove the equality from the subtyping for sized
pointees (equal size and alignment from `subtype`, and `syn_inhabited_of` for both).

Next steps: finish checkpoint B (the lemmas above; the subtyping finding; the examples'
programs; `make -j16 vos && make -j16 vok`; commit, push), then checkpoint C: `check_value σ m
v` (lang.v, `dereferenceable`, `check_ptr`: safe pointers only, size by `ls_size_align
(vtable_lookup σ)`, `int_in_range isize`, alignment, inhabited, `dereferenceable`; stand-alone
vtable pointers: `vtable_lookup`; raw pointers: nothing, the existing deviation for vtables),
premises of `LoadScS`, `LoadNa2S`, `MCasFailS`, `MCasSucS`, `MCasStuckS`; the WP lemmas
(`wp_load_sc`, `wp_load_na`, the guarded ones, `wp_mcas`) take the check as a premise (free
for an `mty` without safe pointers, `mty_erase m = m`); the law field of `type` and its
proofs; then D (`TransmuteOp` as a state-reading step, `MemCopy`'s check of `m`), docs and
closing.

### Checkpoint B: second session (2026-12-21)

Done in the worktree (not committed; `git diff` saved as described in "Session state" below):
- Decision 1: new syntactic type `uniq_dropₛ 𝔄` (last constructor of `syn_type`; the value of
  `at_thin_ptrₛ 𝔄`, `syn_meta` `PTRef Mutable`), in every fixpoint and proof over `syn_type`
  (`syn_type.v`, `prophecy.v` `syn_indep`, `pbrel.v`, `uniq_cmra.v`); `uniq_drop_ty : type
  (uniq_dropₛ 𝔄)`; the drop specifications take it: `drop_spec`, `drop_unwind_spec`,
  `drop_box_spec : fn_spec [uniq_dropₛ …]` (`drop_box.v`), `edrop_fp`, `elaborated_drop`
  (`elaborated_drop.v`), `examples/elaborated_drop_cell.v` (printed: the argument type of
  these specifications, a consequence of decision 1). New lemmas `syn_decode_uniq_drop`,
  `syn_val_uniq_drop_gen`, `syn_align_uniq_drop` (`syn_bytes_uniq_drop_gen` was deleted in the
  third session: unused).
- `bytes_layout.v`: `syn_mty_at_thin_ptr`/`_box` (and new `_uniq_bor`, `_uniq_drop`) state
  `mty_erase (syn_mty …) = ptr_mty (syn_kind 𝔄)`; new `syn_bsize_*`, `syn_pbytes_*` of the
  four pointer types; `syn_bytes_*_gen` go through `syn_decode_*`; new `syn_bincl_erase`
  (types without cells whose MiniRust types are equal up to `mty_erase`), used by
  `syn_bincl_at_thin_ptr_map`/`syn_bincl_box_map` (`syn_bincl_same` needs equal types).
- Decision 3: `tctx_subtype_val` has the premise `mty_erase (ty_mty ty') = mty_erase (ty_mty
  ty)`; its proof goes through the new `val_cells_bincl` (`subtype.v`), which needs only
  `val_wf_erase` (new, `minirust.v`), `decode_value_erase` and `syn_bincl` (the bytes and the
  cells of the value come from `syn_bincl f`, not from an `frepr` lemma); callers
  `tctx_subtype_own_ty`/`_shr_ty`, `tctx_subtype_shr_slice`, `tctx_fn_ptr_subtype`.
- `pbrel_nodes.v` (pointer cases through `syn_pbytes_*`, cell case), `bytes_layout.v`
  `syn_pbytes_sound` (cell case).
- Examples whose programs moved/wrote boxes, references and function pointers at
  `ptr_mty MKThin` now use the type's MiniRust type (`syn_mty bxₛ`, `ty_mty boxt`, …):
  `array.v`, `array_move_reassign.v`, `box_conv.v`, `box_free.v`, `place_moved.v`,
  `place_own.v`, `polonius.v`, `fn_ptr.v`, `get_snd.v`. The pointer loads inside place
  expressions (`Load Na1Ord (ptr_mty MKThin) (pe_addr (PEAt "b"))`) stay raw.

Finding (blocks `pcell.v`; internal, no printed impact): with the erased cell metadata, a
cell is no longer registered at the type of its contents. The registry of the cells
(`gcell_reg g γ m`), the representation (`frepr_cell`: `R !! g = Some (m, cs)`) and the
cells of contents (`gcells`) compare MiniRust types exactly, so the bytes of a new cell
(`gcont l (cell type) (FVCell g)`, `type_pcell_new_instr`) and the contents of the cell (at
the type of the contents) no longer fit (`pcell_vmty`: the cell type is `mty_erase` of the
contents type, except for a trait object). Chosen fix (F): the registry stores erased types:
`frepr_cell` requires `R !! g = Some (mty_erase m, cs)`, the `FVCell` case of `gcells` (and
`gcell_at`) is `gcell_reg g γ (mty_erase m)`, `gcell_create` registers at `mty_erase m`. Then
`frepr R (mty_erase m) fbs fv ↔ frepr R m fbs fv` (the `frepr` lemma of decision 3, in
`fvalue.v`), and `gcells`, `gcont_c`, `gcont` are invariant under `mty_erase` without side
conditions; `pcell.v` relates the cell and its contents by `mty_erase (cell type) = mty_erase
(contents type)`. Rejected: (D) keep exact registry types and convert at the cell boundary
under a side condition "the cells of `fv` are at erased types of `m`" (needs a lemma over
every syntactic type, also at the value-dependent types of unsized values); (B) compare the
types up to erasure in `frepr_cell`/`gcells` (breaks the agreement of `frepr`'s registry
with the global registry, `greg`).

Started (F): `lang/fvalue.v` has the new `frepr_cell` (`R !! g = Some (mty_erase m, cs)`),
`mty_used_erase`, `in_field_erase`, `frepr_erase_1`, `frepr_erase_2`, `frepr_erase`
(checked with `coq-goals` on the whole file, against the `.vo` files before the change;
nothing above it is rebuilt yet).

Session state (end of the second session): the worktree has all the edits above (26 files,
not committed); `git diff` against `efb0816c` is `~/vb-scratch/minirust-fixes-4-wip-c.patch`.
No make is running. The `.vo` files on disk were built before the `fvalue.v` change (a
consistent set up to the failures below, usable with `coq-goals`); the last full
`make -k -j16` (before `fvalue.v`) failed in `pcell.v` 193 (the finding above), `lpath.v`
4357 (`pctx_root_layout`: the pointer cases of `syn_layout` no longer compute to
`ptr_mty (syn_kind _)`; use `syn_bsize_at_thin_ptr`/`_box`/`_uniq_bor`, `syn_align_*` and
`pctx_root_kind`) and `examples/list.v` 53 and 91 (the zero-sized list boxes: `syn_mty`
of the box is no longer `ptr_mty MKThin` by computation); everything depending on `pcell.v`
or `lpath.v` was not compiled.

Next steps:
1. (F) in `typing/gcont.v`: the `FVCell` case of `gcells` and `gcell_at` with
   `gcell_reg g γ (mty_erase m)`; `gcells_erase` (via `gcells_mcells` and an `mcells`
   lemma: `mcells (mty_erase m) fv` has the erased types of `mcells m fv`), `gcont_c_erase`,
   `gcont_erase`; `gmb_cells.v`: `gcont_cell`, `gcont_cell_inv`, `gcell_create` (register at
   `mty_erase m`); `pcell.v`: `gcell_pers g γ m` at `mty_erase m`, `pcell_vmty` restated as
   `mty_erase (ty_vmty (pcell_ty (syn_wlm 𝔄)) g) = mty_erase (ty_vmty ty x)` (with
   `pcell_vsize`, `pcell_align` for the sizes), the uses of `Hvm` through `gcont_erase`;
   `pcell_mty` likewise; then `pcell_slice.v`, `pcell_borrow.v`; then every proof that
   inverts `frepr_cell` or uses the `FVCell` case of `gcells` (the cell type is now
   `mty_erase m`: `mty_size_erase`, `mty_erase_idem`).
2. `lpath.v` 4357, `examples/list.v`, `examples/niche.v` (`null_niche_mtys`), then the other
   files of the vok list of the first session (`lty_forget.v` 133, `place_sum_any.v` 674,
   `view_discr.v` 285, `pctx_xacc.v` 422, `bown_obs.v` 1505, `place_resolve.v` 469,
   `place_res.v` 209, `place_forget_gen.v` 82, `slice_subtype.v`, `uniq_drop.v` 73,
   `pcell_slice.v` 40), and the timeouts (`drop_box.v` and the examples; the examples'
   programs are fixed as listed above, `place_res.v` 62 still loads a box at
   `ptr_mty MKThin` inside a drop: check the rule it uses).
3. `make -k -j16` until clean, `make -j16 vos && make -j16 vok`, commit checkpoint B, push;
   then checkpoints C and D (decision 2 for `ConstructWideOp`).

### Checkpoint B: third session (2026-12-21)

Plan (F) (user decision 5) is implemented:
- `typing/gcont.v`: the `FVCell` case of `gcells` and `gcell_at` is
  `gcell_reg g γ (mty_erase m) ∗ gcell_mr γ m l` (`m` the sub-type at the position of the
  cell); new `mty_erase_never_inv`, `gcell_mr_erase`, `gcells_erase`, `gcont_c_erase`,
  `gcont_erase` (`gcells`, `gcont_c`, `gcont` at `mty_erase m` are those at `m`).
- `typing/gmb_cells.v`: `gcont_cell`, `gcont_cell_inv`, `gcell_destroy`, `gcell_acc` take or
  give `gcell_reg g γ (mty_erase m)` and `gmb_inv (gcont_c (mty_erase m)) γ`;
  `gcell_create` registers at `mty_erase m` (the instance invariant is at
  `gcont_c (mty_erase m)`); the deep opening (`gopen_rec`) converts at the cell boundary; the
  shared loads `wp_gcell_load_na_shared`, `wp_gcell_load_sc_shared`,
  `wp_gcell_load_sc_shared_thin_ptr` take the instance at `gcont_c (mty_erase m)`. The other
  instance lemmas (`gcell_share`, `gcell_freeze`, `gcell_share_frz`, the lends) stay generic
  in the instance type (their callers pass `mty_erase m` and rewrite with `gcont_c_erase`
  inside the guards).
- `typing/pcell.v`: `gcell_pers g γ m := gcell_reg g γ (mty_erase m) ∗ gmb_inv (gcont_c
  (mty_erase m)) γ ∗ …`, `gcell_pers_agree` gives `mty_erase m = mty_erase m'`; new
  `gcell_pers_erase_eq`, `gcell_pers_erase`, `gcont_erase_eq`,
  `lm_vmty_cell_meta_erase`, `pcell_valign`, `pcell_size`, `mty_nfields_erase`;
  `pcell_vmty` states `mty_erase (ty_vmty (pcell_ty …) g) = mty_erase (ty_vmty ty x)`,
  `pcell_mty` and `pcell_vmty_sized` give `mty_erase (ty_mty ty)`; `pcell_pmeta_sized` is
  deleted (unused).
- `typing/pcell_slice.v` (`syn_vmty_pcell_slice`/`_sized`/`_array` at the erased contents
  type), `typing/pcell_borrow.v`, `typing/bytes_comb.v` (the registry witnesses of
  `mfp_gcell_at`/`mfpk_gcells`), `typing/gmb_cells_tests.v` (the cell types are given
  explicitly: `mty_erase ?m` does not unify with a computed type).
- `typing/drop_box.v`: `drop_box_fn lm` loads the box at `ty_mty (box_ty (uninit lm))` (the
  type of the rule it uses, `type_udrop_move_instr`), not at `ptr_mty (lm_kind lm)` (printed
  program: the MiniRust type of a box is now `PTBox`, like the example programs of the
  second session); this was the 45-minute timeout of `drop_box.v`.
- `examples/place_res.v`: after the unique borrow is re-read as a shared reference, the
  offsets, size and alignment of the struct `XL Xl` are no longer convertible with those of
  the retyped struct (`at_thin_ptrₛ` and `uniq_borₛ` have different MiniRust types, equal layouts);
  the proof rewrites them with `struct_offset_layout`/`struct_size_layout`/`struct_lay_layout`
  (the program is unchanged; this was the timeout of the example). `typing/place_res.v`:
  new `syn_layout_at_thin_ptr_uniq_bor`; `typing/place_resolve.v`: `ptr_vcell_mem_bytes_at_thin_ptr`
  became `ptr_vcell_mem_bytes_box` (all its uses are boxes).
- Sizes of pointer types (no longer `ptr_mty (syn_kind 𝔄)` by computation), through
  `syn_bsize_at_thin_ptr`/`_box`/`_uniq_bor`/`_uniq_drop`, `syn_align_*`, `syn_pbytes_*`:
  `prophecy/pbrel.v`, `typing/lpath.v` (`pctx_root_layout`, `pctx_size_retype`),
  `lty_forget.v`, `place_sum_any.v`, `view_discr.v`, `place_resolve.v`,
  `place_forget_gen.v`, `bown_obs.v`; `examples/list.v` (`syn_bincl_sum_to_list` through
  `syn_bincl_erase`); `examples/niche.v` (`null_niche_mtys` replaced by `null_niche_el_wf`,
  through `null_niche_wf pt`; the same for boxes).

- Interface manifest (`tools/interface/manifest.txt`): the entries `fat_mty`, `vtable_fat_mty`
  (deleted in checkpoint A) are removed; new printed entries for the definitions that the
  printed statements of checkpoints A and B use (`closure_check.py`): `ptr_vmeta`,
  `ptr_type`, `mutability`, `pointee_info`, `pt_kind`, `ls_kind`, `pt_size`, `encode_pval`,
  `decode_pval`, `vmeta_val`, `val_vmeta`, `pt_pbytes`, `mty_erase`, `lm_pointee_ls`,
  `kind_ls`, `syn_pointee`, `syn_inhabited`, `at_thin_ptr_pt`; `ptr_mty`, `ptr_val` with new
  descriptions.

State at the end of the third session: checkpoint B is committed (clean `make -k -j16` of
all `.vo` files, `vos`/`vok` up to date, no `Admitted`); `make interface` without warnings,
`tools/unused_items.py` 0 items, `tools/interface/closure_check.py` 0 missing. The
statement diff of `interface.md` against `origin/main` (checkpoints A and B) is in
"Interface statement changes" at the closing. Next: checkpoint C (as in "Checkpoint B (in
progress)", next steps), then D, the docs and the closing.

### Checkpoint C: seventh session (2026-12-21): two open decisions (the law of `mod_ty`, referents of syntactic type `vtableₛ`)

Done (clean `make -j16`, committed): decision 8 recorded; `lang/lang.v` has the draft of the
sixth session with `check_ptr` per decision 8 (`PTRef Immutable pi`: `check_safe_ptr σ
pi.(pi_freeze)`, `PTRef Mutable`: `check_safe_ptr σ false`) and `mty_nsafe` counting only
`PTRef Immutable pi` with `pi_freeze = true`. Not yet used by `head_step` (so
`tools/unused_items.py` will list them until the premises are added).

Open decisions (block the law field `ty_check`; both have printed impact):
1. `mod_ty` (`<{f; fⁱ}> ty : type 𝔅` from `ty : type 𝔄`). Its law needs the check of
   `syn_val y` at `syn_mty 𝔅` from the check of `syn_val (fⁱ y)` at `syn_mty 𝔄` (the law of
   `ty`), and the credits `mty_nsafe (syn_mty 𝔄) ≤ mty_nsafe (syn_mty 𝔅)`. `Isoₛ` (printed)
   only relates bytes (`syn_iso_bytes`, `syn_bincl`), not pointer types: e.g. an iso between
   `at_thin_ptrₛ unitₛ` and `at_thin_ptrₛ vtableₛ` satisfies all fields of `Isoₛ`, and `mod_ty` of a
   shared reference along it would be a `type (at_thin_ptrₛ vtableₛ)` whose check
   (`vtable_lookup σ l`) does not follow. The one non-trivial instance,
   `sum_list_isoₛ` (`examples/list.v`, `boxₛ (list_sumₛ 𝔄)` vs `rlistₛ 𝔄 = boxₛ (listₛ …)`),
   has different `PTBox` pointees (the `list_sumₛ` layout vs the zero-sized `listₛ`); the
   check of the former implies that of the latter. Options: (a) a new field of `Isoₛ`
   (printed): for every `σ` and `y` with `syn_val y = Some v`, the check of `syn_val (fⁱ y)`
   at `syn_mty 𝔄` implies `check_value σ (syn_mty 𝔅) v`, and `mty_nsafe (syn_mty 𝔄) ≤
   mty_nsafe (syn_mty 𝔅)` (instances: `isoₛ_id_id`, `isoₛ_compose`, `sum_list_isoₛ`);
   (b) a separate class as a premise of `mod_ty` (printed: `mod_ty` and its rules get the
   premise); (c) `Isoₛ` requires `syn_mty 𝔄 = syn_mty 𝔅` up to the pointees of boxes
   (does not cover a general iso, stronger than needed). Recommendation: (a).
2. Referents of syntactic type `vtableₛ`. `at_thin_ptr_pt vtableₛ = PTVTablePtr`, so `&shr ty` for
   any `ty : type vtableₛ` has the MiniRust type of a stand-alone vtable pointer and its
   check is `is_Some (vtable_lookup σ l)`, which the ownership of `shr_ty` does not give (the
   referent is zero-sized; `vtable_ptr_ty` owns the vtable through `vtable_impl`, `&shr` does not).
   The law of `shr_ty` is generic in `ty`, so it is unprovable for such a `ty` (none is
   defined today, but `type` does not exclude one; with `mod_ty` also not excludable by a
   law of `type`). Options: (V1) `vtable_ptr_ty` gets its own syntactic type (a new `syn_type`
   constructor with the refinement of `at_thin_ptrₛ vtableₛ`, as `uniq_dropₛ` in decision 1;
   `vtableₛ` and the `vtableₛ` case of `at_thin_ptr_pt` are deleted; printed: `syn_type`,
   `at_thin_ptr_pt`, `syn_meta`, `vtable_ptr_ty`'s type); (V2) no check for `PTVTablePtr` (printed:
   `check_ptr`; a further documented deviation). Recommendation: (V1). (`exec_funₛ` and
   `join_handleₛ` referents are not affected: their checks are `True`.)

Facts for the law (from this session's reading): all type records use `ty_meta := syn_meta
_`, `ty_val := syn_val`, so the law is about `syn_mty 𝔄` and `syn_val x`; the record
literals of `type` are in about 20 files (27 sites), plus the `simple_type`s (`shr_ty`,
`ghost.v`, `pcell.v`), the `plain_type`s (`int.v`, `fn_ptr.v`, `vtable_ptr_ty` in `dyn.v`) and the
`ghost_type`s (`ghost.v`-like instances in `gsp_typing.v`, `gsp_uniq.v`, `protocol.v`, `ra.v`,
the examples `gsp_arena.v`, `sp_mutex.v`). `vtable_ptr_ty` is a `plain_type` whose check needs the
heap (`vtable_impl` owns `x.1 ↦ᵛᵗ …`, `heap_vtable_lookup`), so the field of `plain_type` is an
entailment `pt_gho x tid -∗ heap_ctx σ -∗ ⌜check_value σ (syn_mty 𝔄) v⌝` rather than a pure
fact; the field of `ghost_type` can be pure. `shr_ty`: `ty_vvalid` (non-null) and
`vptr_ok` (alignment, vtables of the metadata) are outside the guard, so a non-`Freeze`
referent needs no credits; `ls_size_align_lm_vtable` is in `typing/lpath.v`, downstream of
`type.v`, and must move (or a variant be proved) before the law. The WP lemmas: the state
interpretation is `heap_ctx σ ∗ time_interp`, available at the WP mask before each step
(`LoadNa2S` is the second step of `wp_load_na`).

### Checkpoint C: sixth session (2026-12-21): open decision (mutable references)

Recorded decision 7 (the size bound, option (a')). Work in progress (not committed; the
worktree is at `82c95f65` plus this handover; `~/vb-scratch/minirust-fixes-4-wip-h.patch` is
the `git diff` of `lang/lang.v`, checked with `coq-goals` up to its last lemma):
- `lang/lang.v`, after `thin_ptr_alive`: `dereferenceable σ l n` (`∀ i, 0 ≤ i < n → thin_ptr_alive σ
  (l +ₗ i)`); `check_safe_ptr σ full pi l meta` (`ls_size_align (vtable_lookup σ) pi_layout meta =
  Some (sz, al)`, `l.2 ≠ 0`, `thin_ptr_aligned l al`, `pi_inhabited = true`, and with `full`:
  `int_in_range isize sz` and `dereferenceable σ l sz`); `check_ptr σ pt l meta` (`PTBox`:
  `full = true`; `PTRef _ pi`: `full = pi_freeze`; `PTVTablePtr`: `is_Some (vtable_lookup σ l)`;
  raw and function pointers: `True`); `check_value σ m v` (structural; nested `fix` over the
  fields and over the variants, `check_value_tuple`, `check_value_enum`); `mty_nsafe`
  (references outside indirection: sum over fields, maximum over variants; `mty_nsafe_tuple`,
  `mty_nsafe_enum_le`); `check_value_erase` (`check_value σ (mty_erase m) v`),
  `mty_nsafe_erase`. Not yet: the premises in `head_step`.

Open decision (blocks the law for `uniq_ty`; printed impact): dereferenceability (and, by
decision 7, the size bound) of the referent of `&uniq{κ} ty` is not provable from the
ownership of the borrow when the root of the referent is blocked by a reborrow. The ownership
of `uniq_ty` (`uniq_body`, `uniq_gbody`, `leaf_contents`, `leaf_root_b`, `typing/uniq_util.v`)
allows any pattern `p` with `pat_ok κp p`, and for `p = PatUniqBlocked α` the root is
`uniq_blocked_root`: the bytes of the referent are only available after `[†α]`
(`[†α] ={lazyB}=∗ ∃ fv fbs, rfbytes_at …`), while they are owned by the reborrow at `α`. A
value of `&uniq` in this state can be loaded (its ownership is that of the type, at any
pattern), so the law cannot give `dereferenceable σ l sz` for it, also for a `Freeze` pointee.
(The other checks hold: `ty_vvalid` gives non-null, `vptr_ok` alignment and the vtables, and
`syn_inhabited_of` inhabitedness; they are outside the borrow, so `uniq_ty` would need neither
a borrow opening nor credits.) `&shr` is not affected (its bytes are under a guard of `@[κ]`,
for any state of the lender), boxes are not affected (the freeable), and `uniq_drop_ty` is
not affected (a full borrow of `udrop_body`, whose disjuncts both own the bytes; but it has the
same pointer type `PTRef Mutable` as `&uniq`). Options:
- (A) `check_ptr` checks dereferenceability and the size bound for `PTBox`, and for
  `PTRef Immutable pi` with `pi_freeze = true`, not for `PTRef Mutable` (printed: `check_ptr`
  depends on the mutability, which MiniRust's `check_ptr` does not; the documented deviation
  becomes "mutable references and references to non-`Freeze` pointees are not checked for
  dereferenceability and the size bound"). `mty_nsafe` then counts only shared references.
- (B) Keep the check for `&mut` of `Freeze` pointees and change the model so that a blocked
  root keeps a liveness witness of its bytes: the split of the ownership of a byte into a
  liveness part and a contents part (the queued follow-up, option (2) of decision 6), with
  `uniq_blocked_root` keeping the liveness part. Not part of this branch; the `&uniq` part of
  checkpoint C would wait for it.
Recommendation: (A) now; the follow-up (B) would remove the deviation together with the one
for non-`Freeze` pointees.

Plan after the decision (unchanged otherwise): the law field `ty_check` of `type` (from
`ty_gho_own x d g tid`, `llft_ctx`, `G &&{↑NllftG}&&> @[ty_lft ty]`, `G`, `£ (mty_nsafe (ty_mty
ty) * S g)` and `heap_ctx σ`, for `ty_val x = Some v`, an update at `E ⊇ ↑Nllft ∪ ↑prophN ∪
↑uniqN ∪ ↑gmbN` gives `⌜check_value σ (ty_mty ty) v⌝` and gives back the rest), of
`simple_type` (persistent `st_gho`), pure fields of `plain_type` and `ghost_type`; first
commit the field with its proofs (the definitions of `lang.v` unused by `head_step`), then the
premises of `head_step`, the WP lemmas and the load sites. Ingredients found: `&shr`:
compose `G` with the guard of `shr_ty_own` (`vbytes_grd (llft_alive κ) (↑NllftG) (g+1)`),
open it with `£ (S g)`, `syn_freeze_cells` and `frepr_plain_of_nocells` (plain fancy bytes,
`gfbytes_bytes`), `bytes_ctx_lookup` (live bytes), `heap_ctx_block_isize` (the bound),
`ls_size_align_lm_vtable` with `heap_vtable_lookup` (size and alignment); boxes: `vbytes_frz` is
owned outside the later, the freeable shows the block live; `uniq_drop_ty`: one opening of
the full borrow (timeless bytes).

### Checkpoint C: fifth session (2026-12-21): part 1 done, open decision

Done (clean `make -j16 vos` and `vok`, committed):
- Decision 6: `lang/minirust.v`: `pointee_info` has `pi_freeze` (MiniRust's
  `PointeeInfo.freeze`). `prophecy/syn_type.v`: `syn_freeze 𝔄` (structural: `false` for
  `pcellₛ` and `dynₛ`, a struct, an enum or a union is `Freeze` if all its fields are, a slice
  if its element is, every other syntactic type is `Freeze`, pointers and boxes whatever their
  pointee); `syn_pointee lm inh frz`, the pointer cases of `syn_meta` pass `syn_freeze 𝔄`;
  `syn_freeze_cells` (the fancy value of a `Freeze` type embeds no cells, so its fancy bytes
  are plain, `frepr_plain_of_nocells`). Manifest: `syn_freeze`, new descriptions of
  `pointee_info`, `syn_pointee`.
- `lang/heap.v` (internal): `mem_blocks_ok` has a third part, the live bytes of a block span at
  most `isize::MAX` addresses (`int_in_range isize (j - i + 1)` for live `(b, i)`, `(b, j)`,
  `i ≤ j`); it is kept by `AllocS` (`heap_alloc_bytes`, `heap_freeable_rel_init_mem` take
  `int_in_range isize n`), `FreeS` and the steps that keep the domain;
  `heap_ctx_block_isize`. With it, a dereferenceable referent (the `Freeze` case of the law)
  has a size of at most `isize::MAX`.
- `syn_freeze_cells` and `heap_ctx_block_isize` are not used yet (the law uses them).

Open decision (blocks the definition of `check_ptr`, printed): the size bound
`int_in_range isize sz` of `check_ptr` (decided to apply always) is not provable for a
reference to a non-`Freeze` pointee (`&shr`, `&uniq`, `uniq_drop` of a type with cells).
With `Freeze`, the referent's bytes are plain and live, and `heap_ctx_block_isize` bounds the
size. With cells, the only witness of a cell byte in the referent's fancy bytes is
`thin_ptr_in_alloc l` (the allocation exists and its base is at or before `l`;
`gfbytes_cells l cs ⊣⊢ thin_ptr_in_alloc l`, `thin_ptr_in_alloc_shift` for any non-negative shift), and
`ty_vvalid` (`ptr_valid_range l sz`: `l.2 + sz < 2^64`) gives only `sz < usize::MAX`. So a
`&PCell<[u8; N]>` or `&[PCell<u8>]` value with a size above `isize::MAX` is not excluded by
its ownership. Boxes are not affected (the freeable shows that the whole block is live, also
with cells). Options:
- (a) `check_ptr` checks the size bound, like `dereferenceable`, only when `pi_freeze = true`
  (printed: the definition of `check_ptr`; the documented deviation becomes "references and
  boxes to non-`Freeze` pointees are checked for non-null, alignment, inhabitedness and the
  vtable, not for dereferenceability and the size bound"). (a') as (a), but boxes always get
  the full check (the freeable proves it): printed, `check_ptr` distinguishes `PTBox`.
- (b) keep the bound for every pointee: references carry `int_in_range isize (ty_vsize ty x)`
  in their ownership (internal: a new conjunct of `shr_ty`, `uniq_ty`, `uniq_drop_ty`, or of
  `ty_vvalid`); every rule that makes a reference must establish it (borrows of places, whose
  bound must come from the allocation of the place's root through the place layer; reborrows,
  unsizing, slice splitting, the conversions from raw pointers, `pcell_slice.v`): a large
  internal change, without printed impact if it stays in the ownership.
- (c) a memory-model change: the ghost allocation record gets the size of the allocation, and
  the cell bytes' witness bounds the location from above; this breaks `thin_ptr_in_alloc_shift`
  and `gfbytes_cells` and is part of the queued follow-up option (2) (the liveness part of a
  byte), which would also give back dereferenceability.
Recommendation: (a) now (or (a') for boxes), and the size bound for non-`Freeze` referents
together with dereferenceability in the follow-up (2).

### Checkpoint C: open decision (2026-12-21, fourth session; nothing implemented)

Planned formulation (not started):
- `lang.v`, after `vtable_lookup`: `dereferenceable σ l n := ∀ i, 0 ≤ i < n → thin_ptr_alive σ (l +ₗ i)`
  (MiniRust's `check_ptr` of `mem/basic.md`: nothing for `n = 0`; VerusBelt frees whole
  blocks, so live bytes are in a live allocation); `check_ptr σ pt l meta` (safe pointee:
  `ls_size_align (vtable_lookup σ) pi_layout meta = Some (sz, al)`, `int_in_range isize sz`,
  `l.2 ≠ 0`, `thin_ptr_aligned l al`, `pi_inhabited = true`, `dereferenceable σ l sz`;
  `PTVTablePtr`: `is_Some (vtable_lookup σ l)`; raw and function pointers: nothing);
  `check_value σ m v` structural over `m` and `v` (pointers: `check_ptr` at the metadata value
  `vmeta_val`; tuples: each field; enums: the variant's payload; unions, integers, Booleans:
  nothing); `check_value σ (mty_erase m) v` holds for all `v`.
- Premises of `LoadScS`, `LoadNa2S` (`check_value σ m v`), `MCasFailS` (`v`), `MCasSucS`,
  `MCasStuckS` (`v1`); the WP lemmas take `P ∗ (∀ σ, heap_ctx σ -∗ P ={E}=∗ ⌜check_value σ m v⌝ ∗
  heap_ctx σ ∗ P)` (used at the reading step) and give back `P`; the existing lemmas keep a pure
  premise `∀ σ, check_value σ m v` (discharged by `mty_erase m = m`).
- The law (a field of `type`, and of `simple_type`; a pure field of `plain_type` and
  `ghost_type`): from `ty_gho_own x d g tid`, `G` with `G &&{↑NllftG}&&> @[ty_lft ty]`,
  `£ (mty_nsafe (ty_mty ty) * S g)` and `heap_ctx σ`, an update at `E` gives
  `⌜check_value σ (ty_mty ty) v⌝` and gives back everything else. The credits are needed:
  the logic has later credits, so `BiFUpdPlainly` (`fupd_plain_keep_l`, `fupd_plain_mask`) is
  not available, and a pure fact of guarded bytes (the `g+1` laters of `shr_ty_own`) needs
  `£ (g+1)` per safe pointer; `mty_nsafe` (the number of safe pointers outside indirection:
  sum over fields, maximum over variants, times the length of an array, 0 for unions)
  bounds them. Boxes need no credits (`own_ty_gho_alive`: the freeable), unique borrows one
  borrow opening (timeless bytes), vtables the persistent vtable points-to (`vptr_ok`).

Blocker (needs a decision; printed impact for some options): `dereferenceable` of the
referent of `&shr`/`&uniq` is not provable when the referent has cells. The bytes of a cell
in the referent's fancy bytes (`gfb l (inl _) := thin_ptr_in_alloc l`, `typing/gcont.v`) own only
the allocation witness: the byte itself is in the cell's GMB instance, and while the cell's
contents are lent (`gcell_lend`: `&PCell` and a borrowed permission give `&mut` of the
contents) they are inside a lifetime-logic borrow of another lifetime. `heap_ctx_offset_alive`
(contiguity) covers a cell byte only if a plain byte of the same referent comes after it, so
e.g. `&PCell<i32>` (all bytes cells) has no liveness witness at all. Options:
1. MiniRust's `PointeeInfo.freeze` in `pointee_info` (`pi_freeze`, false when the pointee has
   cells outside indirection), and VerusBelt's `check_ptr` checks `dereferenceable` only for
   `pi_freeze = true` (the other checks stay): printed (`pointee_info`, `syn_pointee`,
   `check_value`), a documented deviation (references to types with cells are not checked for
   dereferenceability).
2. A memory-model change without printed impact: split the ownership of a byte into a
   liveness part (required by `FreeS`'s ghost update) and a contents part; the parent's cell
   bytes keep the liveness part (`gfb l (inl _) := thin_ptr_in_alloc l ∗ l ↦alive`), the GMB
   contents own the contents part. Faithful, but a large internal refactor of `heap.v`,
   `gcont.v`, `gmb_cells.v` (cell creation, moves, `gtransit`, destruction).
3. As 2 only for referents with at least one plain byte (the allocation size in the ghost
   allocation map, so that one live byte proves the whole allocation live), with 1 for the
   others: no simpler than 1.
Dropping `dereferenceable` from the check would not fix B1 (the dangling-reference load).

### Checkpoint A (done)

- `lang/minirust.v`: `meta_kind`, `struct_layout`, `lay_strategy` (moved from
  `minirust_ops.v`) are defined before `mty`; new `ls_kind`, `mutability`, `pointee_info`
  (`pi_layout`, `pi_inhabited`), `ptr_type` (`PTRef`, `PTBox`, `PTRaw`, `PTFnPtr`,
  `PTVTablePtr`), `pt_kind`, `pt_safe_pointee`, `pt_size`, `pt_pbytes`; `mty`'s constructor
  `MPtr (pt : ptr_type)` (countable through `encode_nat`); the value `VWPtr l m` with
  `ptr_vmeta = VMLen n | VMVtable vtable` (MiniRust's `PointerMeta`), `FVWPtr` in `fvalue.v`;
  `encode_pval`/`decode_pval` (the thin pointer, then a `usize` or a thin vtable pointer);
  `val_wf` has one case per metadata kind (`VPtr_wf`, `VWPtr_len_wf`, `VWPtr_vtable_wf`);
  `null_niche_wf pt` for any thin `pt`.
- `lang/minirust_ops.v`: `ThinPtrOp`/`MetaOp` on `VWPtr`, `vmeta_val`/`val_vmeta`,
  `meta_cmp` on `ptr_vmeta`; `lang/lang.v`: the binary operator `ConstructWideOp`
  (`BinOpWide`: a thin pointer and a metadata value, unchecked); `lang/lifting.v`:
  `pure_wide_len`, `pure_wide_vtable`, `pure_thin_ptr`, `pure_thin_wptr`, `pure_meta_thin`,
  `pure_meta_len`, `pure_meta_vtable`.
- `prophecy/syn_type.v`: `fat_mty`, `vtable_fat_mty` deleted; `ptr_mty k := MPtr (PTRaw k)`;
  `ptr_value` gives `VWPtr` for wide pointers.
- Place programs (`place_expr.v`, `lpath.v`): the thin pointer of a wide pointer is
  `UnOp ThinPtrOp`, its metadata `UnOp MetaOp`, and the wide pointers of places are built by
  `ConstructWideOp` (`widen`, `sub_ptr`, `PESubL`, `PEUnsize`); the place pairs `(ptr,
  aligned)` stay tuples. Typing rules: `Proj 1 p`/`Proj 0 p` of a wide pointer become
  `UnOp MetaOp p`/`UnOp ThinPtrOp p` (`slice.v`, `slice_uniq.v`, `tstruct.v`, `rptr.v`,
  `place_resolve.v`, `lpath.v`), `MkTuple [p; q]` of an unsizing becomes
  `BinOp ConstructWideOp p q` (`rptr.v`, `unsize.v`, `unsize_uniq.v`, `pcell_slice.v`,
  `dyn_rules.v`); the examples accordingly.


## Part 3 (branch `minirust-fixes-3`, from `origin/main` after part 2)

Stages (see "Next steps" of part 2): 1 the internal alignment and vtable fact; 2 B1 (b);
3 B5; 4 B1 (a); 5 the calling convention.

### User decisions (2026-12-18)

- Creating `&shr` to a place needs the alignment of the place → option (b) of the open point
  below: an alignment lemma on the place nodes (the compound nodes record their alignment:
  `struct_vpad_ok`, the enum and union nodes, the pointer cells), with (a) (an alignment lemma
  along the path, from the `vptr_ok` of the pointer steps and the offsets of fields, payloads,
  union fields and slice elements) as the fallback only where a node does not record it.
  Applied at the open sites (`place_share_comp.v`, the two calls of `shr_bor_own_intro`; the
  nine calls of `shr_bor_gho_of_view` in `place_fat.v`; the one in `place_share.v`).
- `coq-goals` may be used on this worktree.

User decisions (2026-12-18, second round):
- Path alignment, option (a), is accepted at every `&shr`-creation site (the node lemma (b) is
  not needed).
- `view_pctx_acc` gets the internal hypothesis `prfn_pmeta r = syn_pmeta (pctx_get K x)`
  (candidate 1 of the open problem below), discharged by its callers via `lty_rfn_pmeta`;
  internal only.

User decisions (2026-12-18, third round):
- The call rules (`type_call`, `type_letcall`, `type_letcall_ptr`, `type_letcall_dyn_*`) get
  no liveness premise (option 1 of "Stage 2" below): the arguments are checked where they are
  loaded, by the read and move rules; stage 5 composes those with the call.
- B5 check placement → option (a): a program wrapper (e.g. `let: "p" := pe_place p in if
  aligned then <access> else stuck`), no `head_step` change. The programs inside the printed
  access rules (reads, writes, `GetDiscr`/case, memcpy, …) change accordingly (approved).
  Place evaluation yields `(ptr, aligned)`, with `aligned` computed at each `PEDeref`
  (`AlignOfOp` of the metadata for `dyn`, static for sized), kept by the projections;
  address-of ignores it. The printed section "Translation to MiniRust" is updated.

User decision (2026-12-18, fourth round):
- `aligned` is computed by option (1) of "Stage 3 (B5): open decision": a new pure binary
  operator `AlignedOp` with `bin_op_eval σ AlignedOp (VPtr l) (VInt a)
  (VBool (bool_decide (a | l.2)))` (MiniRust's `is_aligned`), an approved change to the
  printed `bin_op`, `bin_op_eval` and the `BinOpS` step.

User decisions (2026-12-19):
1. `type_case_oplace_pshr` keeps its printed oplace program (`pctx_expr K2 (Load Na1Ord MPtr
   (pctx_expr K p))`, root `PEAt p`, no check: MiniRust's `Local`) and is proved directly from
   the owned root (e.g. through the root-generic `wp_pshr_open*` lemmas), not by reduction to
   the vplace rule.
2. (Replaced by the decision of 2026-12-19, second round, below.) Example programs are written
   with the notations (`pe_check`, `pe_then`, `pe_deref_*`), not as fully unfolded terms.

User decision (2026-12-19, second round; replaces decision 2 above):
- Example programs are written with place expressions behind a short notation, not with place
  contexts (`pctx_*`) and not with unfolded `pe_check`/`pe_then` terms: e.g. `x.1` is
  `pe_addr (PEField offset k (PEAt "x"))` through short notations for the root, the field and the
  dereference, with the roots exactly as the applied rules state them (`PEAt` for the oplace
  programs of an owned local, `PEPtr`/`PEVal` for the vplace programs, `PEDeref` steps for
  pointer dereferences), so that the program of the rule and the program of the example are
  syntactically the same after the structural reduction of `pctx_place`. This applies to every
  example that states access programs (the raw `"x" +ₗ #offset` / `Load …` forms), including the
  16 that timed out, the 7 that failed and `box_slice.v`.

User decision (2026-12-19, third round; part of stage 3):
- An oplace is again a special case of a vplace, option (a): a distinct place-context step for
  the local's own allocation (a new `pctx` constructor, e.g. `PLocal n K`, or a flag on `POwn`
  marking the root step, whichever touches less), whose `pctx_place` is the unchecked
  dereference `PEDeref MKThin None …` (MiniRust's `Local`, `PEAt`); the ordinary `POwn` steps
  (real `Box` dereferences, below the root) stay checked (`PEPtr`). Stop and report if the
  choice has significant printed consequences beyond adding the constructor or flag to `pctx`
  and its printed functions.
- An equation like `pctx_vexpr_own` (`pctx_expr K p = pctx_vexpr (<local step> K) p`) is
  restored; `type_case_oplace_pshr` is reduced to the vplace rule again, with its oplace program
  unchanged except that the inner dereference of the loaded `&shr` pointer is the checked
  `PEPtr` (orchestrator choice: a real reference dereference is checked).
- The general rules and the examples on owned locals use the local step, so that accesses to
  locals evaluate with the unchecked root; in the place notation of the examples, a local is
  rooted with the unchecked local root.
3. `PELocal e` is redefined as an already-evaluated place `[ptr; aligned]`
   (`pe_place_a (PELocal e) := e`), so that the projection rules can split at the re-rooting
   again; first check the impact on the vplace/value-root programs (a separate value-root
   constructor, e.g. `PEVal e`, may keep them clean); stop and report if the impact on
   printed statements beyond `place_expr`/`pe_place_a`/`pe_wp` is large.
4. `aligned` as planned (static for sized types and slices; `AlignOfOp` of `UnOp MetaOp`
   otherwise; `lm_tvalid` from the valid ranges) is accepted.

User decisions (2026-12-19, fourth round; open points of the ninth session):
- A. Rules on owned places: the local step `PLocal` (unchecked root) for the drop-flag rules,
  `edrop` and the oplace case rules; the flag as a parameter (`GPOwn b n K` in the printed
  statements) for `type_borrow_droppable_place_instr` / `type_borrow_droppable_box_instr`,
  which serve both locals and boxes.
- B. The local step's kind is `PEDeref (syn_kind 𝔄') None` (equals `PEAt` for a sized local):
  accepted.
- C. Runtime indices in place programs (`box_slice.v` etc.): option (i), `px_expr`/`px_cnt`
  use the path expression itself, so a program `b[i]` with a variable index is the rule's
  program after substitution (an approved printed change).

User decision (2026-12-20):
- Closedness for decision C → option (1) of the tenth session's finding: the printed `lty_wf`
  requires the paths of `ConcatLty` (and of the other slice steps carrying a path expression)
  to be closed, an approved strengthening of a printed definition; it is proved at the
  creation sites (the paths in type contexts are evaluated values).

### Status (part 3)

| Stage | Status |
|---|---|
| 1: internal alignment and vtable fact | done (commit `ac9a55d9`, full `make -j16` clean) |
| 2: B1 (b) liveness premises | done for the read, move, memcpy and projection read rules; the call rules get none (user decision, third round) |
| 3: B5 | done (twelfth session, see "Stage 3 (B5): twelfth session"; full `make -j16` clean) |
| 4: B1 (a) | decided (2026-12-20), to be implemented on a follow-up branch, see "Stage 4: decided design" |
| 5: calling convention | done (thirteenth session, see "Stage 5 (calling convention): done"; full `make -j16` clean) |
| closing | done (2026-12-20, see "Checks (closing)" and "Interface statement changes"); not merged into `main` |

Stage 2 scope (measured): the read, move and memcpy rules (`type_read_place_instr`,
`type_move_place_instr` in `place_own.v`, `type_memcpy_copy_place_instr`,
`type_memcpy_move_place_instr` in `place_memcpy.v`) and the call rules (`type_letcall` in
`function.v`, `type_letcall_ptr` in `fn_ptr.v`, `type_letcall_dyn_shr`/`_uniq` in
`dyn_rules.v`) are used about 200 times in about 65 example files; each use gets the new
premise `lctx_lft_alive E L (ty_lft ty)` (the projection read rules of
`place_proj_rules.v` too, if they count as reads).

### Stage 2 (B1 (b): liveness premises)

Done: the premise `lctx_lft_alive E L (ty_lft ty)` on
- `type_read_place_instr` (`place_read.v`, after `Copy ty`), `type_move_place_instr`
  (`place_own.v`, its only premise), `type_memcpy_copy_place_instr` (after `Copy ty`),
  `type_memcpy_move_place_instr` (last), in `place_memcpy.v`;
- the projection reads of `place_proj_rules.v` (they copy values): `type_read_proj_instr`,
  `type_read_proj_ushrblk_instr`, `type_read_proj_ushrblk_exact_instr` (after `Copy ty`), and
  the internal `read_proj_shr_instr`, `type_read_shr_root_ctx_instr`,
  `type_read_shr_root_ctx_sized_instr`, which pass it to `type_read_place_instr`.
The proofs do not use it yet (the semantics is unchanged until stage 4). All 196 uses in the
examples are discharged by `solve_typing` (scripted edit: one more `solve_typing` goal).
`typing/examples/dangling_ref_load.v` no longer type-checks (the read of `*b` needs `κ`
alive after `κ` has ended) and is deleted (removed from `_CoqProject`).

Not done: the validity lemma (a value of a type whose lifetimes are alive passes
`check_ptr`) needs the pointer check of stage 4, and comes with it.

Call rules (decided, option 1: no premise; user decision 2026-12-18, third round): `lctx_lft_alive E L (tyl_lft (fp x).(fp_ityl))` on
`type_call`/`type_letcall` cannot be discharged by the calls of dangling drop functions
(`FPlive`, `may_dangle`): `drop_box_glue_fn` (`typing/drop_box.v`, the call of the drop
function of a generic `ty` through `&uniq_droppable{κ} ty`) and
`examples/dangle.v` (`drop_box_ref_after_type`, an argument of type
`&uniq_droppable{κ} (box_ty (&shr{α} i32t))` with nothing known about `α`). MiniRust checks
only the outer pointer of an argument (a shallow validity), which there needs only `κ`.
For functions with the implied bounds (`FP`), the premise is already implied by the existing
ones: `fp_E` contains `ϝ ⊑ₑ α` for every lifetime `α` of the argument types, and the call
proves it from `ϝ ⊑ₑ κ` for the local lifetimes `κ` of `L`, which are alive. Candidates:
(1) no premise on the call rules (the argument values are loaded by the read and move rules,
which have it, and the calling convention of stage 5 composes them); (2) the premise on the
live lifetimes of the function (`κs` for `FPlive E κs …`, `tyl_lft ityl` for `FP`), a new
definition on `fn_params`.

### Stage 3 (B5): open decision (2026-12-18, nothing implemented)

The language has no operator that compares the address of a pointer with an alignment
without other conditions, so computing `aligned` needs one of:
1. A new pure binary operator, e.g. `AlignedOp`: `bin_op_eval σ AlignedOp (VPtr l) (VInt a)
   (VBool (bool_decide (a | l.2)))` (MiniRust's `Align::is_aligned(ptr.thin_pointer.addr)`
   in `eval_place` of `Deref`). The printed `bin_op` and `bin_op_eval` change: one more
   constructor, and one more case of the `BinOpS` step. No other proof obligation.
2. Existing operators: `UnOp ExposeOp` of the pointer, `IRem` by the alignment, compared with
   `0`. There is no change to the language, but `ExposeOp` is stuck outside `usize`
   (B4), so every dereference in `pe_wp` must also prove `int_in_range usize l.2` of the
   referent. `vptr_okm` does not contain that fact, so adding it means another sweep of the
   creation sites of `vptr_ok`, as in stage 1. Also, in MiniRust `ExposeOp` is
   `PointerExposeProvenance`, which has an effect, so the translation would not be literal.
3. `OffsetFromOp false false` from a literal null pointer (`int_wrap isize l.2`), then `IRem`
   (`isize`). There is no change to the language and no range fact is needed, but the
   alignment must be a power of two of at most `isize::MAX` (from `mty_align_pow2`, and from
   the vtable for `dyn`, where `vtable_mapsto` does not record it). The program is also not a
   readable translation.
Recommendation: 1. Under the decision "no `head_step` change", option 1 adds a `BinOpS` case,
so it needs the user's approval.

Implementation plan (the same for 1–3; only `wp_aligned_expr` differs):
- `PEDeref k (ols: option lay_strategy) q`. `PEAt e` gets `None`; the pointer steps of
  `pctx_place` get `Some (lm_strategy (syn_meta 𝔄'))`.
- Two unchecked mutual programs with the existing structure, `pe_place_a p` (thin address)
  and `pe_place_p p` (pointer), each to `MkTuple [_; aligned]`. `aligned` is set at
  `PEDeref _ (Some ls) _` by `aligned_expr` (an alignment of `#al` for `LSSized`/`LSSlice`,
  otherwise `AlignOfOp ls` of the metadata), `#true` at `None`, and kept by the projections.
- `pe_addr p := let: "p" := pe_place_a p in if: Proj 1 "p" then Proj 0 "p" else stuck`: the
  checked address, used by every access (`Load`, `Store`, `GetDiscr`, `MemCopy`) and by the
  inner loads of `PEDeref`, as MiniRust's `Load {source}` does.
  `pe_ptr p := Proj 0 (pe_place_p p)`: address-of, which ignores `aligned`.
  So the printed rules that mention `pctx_vexpr`/`pctx_expr` keep their text; only the
  printed definitions `place_expr`, `pe_addr`, `pe_ptr`, `pctx_place` change.
- `pe_wp` keeps the flag `m` (metadata needed) and gets the obligation at each
  `PEDeref _ (Some ls) _`: `vptr_okm`-style alignment of the referent, `pm_vtable_own pm` for
  `dyn`, and for `dyn`/tail layouts the `lm_valid` of the layout (for `wp_align_of_pm`). The
  same obligation is used for address-of (typed code has `vptr_ok` at every pointer step).

### Stage 3 (B5): plan (not started)

Scope (measured): `pe_addr` 97 uses in 17 files, `pe_ptr` 71/10, `pe_wp` 65/6,
`pctx_vexpr` 291/71, `pctx_vptr` 172/37, `pctx_expr` 117/19, `pctx_place` 96/11.
- Syntax: `PEDeref k (ols: option lay_strategy) q`: `None` for the root (`PEAt e`, MiniRust's
  `Local` place, `aligned: true`), `Some (lm_strategy (syn_meta 𝔄'))` at the pointer steps of
  `pctx_place`.
- Programs: one evaluation `pe_place p` to `MkTuple [ptr; aligned]` (the pointer of `pe_ptr`
  and a boolean); `aligned` is computed at each `PEDeref` with `Some ls` (`#al` compared with
  the address for `LSSized`/`LSSlice`, `AlignOfOp ls` of the metadata for `LSDyn`/`LSTail`),
  kept by the projections; `pe_addr`/`pe_ptr` become `Proj 0` of it (and the thin pointer);
  the accesses (the typed `Load`, `Store`, `GetDiscr` of the place rules) run
  `let: "p" := pe_place p in if aligned then <access at Proj 0 "p"> else stuck`; address-of
  ignores it. To decide when starting: the check as a program wrapper (no `head_step`
  change; the access steps keep their own alignment check) or as new head steps of
  `Load`/`Store`/`GetDiscr` on a place value.
- Proofs: `pe_wp` gets the obligation at each `PEDeref` with `Some ls`: `thin_ptr_aligned l al`
  of the referent and, for a trait-object pointee, the vtable points-to of the metadata
  (`AlignOfOp LSDyn` reads it, `wp_vtable_align`); both come from `vptr_ok` (stage 1: in the
  four `pctx_*ptrs` invariants, the guards `ptr_sgrd` and the nodes). Raw-pointer
  permissions (`pptr.v`, `rptr.v`, `gsp_*`, `gmb_*`) need it as a premise or from their
  points-to.
- Printed changes (approved by the B5 decision): `place_expr`, `pe_addr`, `pe_ptr`,
  `pctx_place`, the programs of the read, write, memcpy and discriminant rules, and the
  section "Translation to MiniRust".

### Stage 3 (B5): implementation (in progress, 2026-12-18, fifth session)

State at the end of the fifth session: nothing of stage 3 but this handover is committed; the
work is in the worktree and in the patch `minirust-fixes-3-wip-stage3.patch` of the scratch
directory (`git apply` on `ec805713`). Built with `make` (every file up to them):
`place_pshr.vo`, `place_read.vo` (and `place_puniq.vo`, `place_res*.vo`, `place_slice.vo`);
`place_share.v` fails at `share_wp_sized` (line ~436, see the first finding below); the
files after it are not built. `tools/interface/manifest.txt` has the new "Places and
accesses" paragraph of the translation and entries for `pe_align`, `pe_aligned`,
`pe_place_a`; not yet generated.

Done:
- `lang.v`: `AlignedOp`, `BinOpAligned` (`bool_decide (a | l.2)`, the instance
  `Z_divide_dec`), `bin_op_eval_state`; `lifting.v`: `pure_aligned`.
- `place_expr.v`: `PEDeref k (ols: option lay_strategy) q`; `PEAt e := PEDeref MKThin None
  (PELocal e)`; `PEPtr 𝔄 r := PEDeref (syn_kind 𝔄) (Some (lm_strategy (syn_meta 𝔄))) r` (the
  pointer steps of `pctx_place`). The programs: `pe_place_a`/`pe_place_p` (mutual) evaluate a
  place to `MkTuple [address or pointer; aligned]`; `pe_aligned k ols d` is `#true` for `None`
  and `BinOp AlignedOp (ptr_addr k d) (pe_align ls d)` for `Some ls`, where `pe_align` is the
  static `#al` of `LSSized`/`LSSlice` and `UnOp (AlignOfOp ls) (UnOp MetaOp d)` otherwise
  (MiniRust's `compute_align` of the metadata, `GetMetadata`); the notations `pe_deref_a`,
  `pe_deref_p` (the dereference, `let: "d" := …`), `pe_then e e'` (a projection `e'` of
  `Proj 0 "a"`, the flag kept), `pe_check e` (`let: "p" := e in if: Proj 1 "p" then Proj 0
  "p" else stuck_term`). `pe_addr p := pe_check (pe_place_a p)`, `pe_ptr p := Proj 0
  (pe_place_p p)`; the inner loads use `pe_check (pe_place_a q)`. `pe_wp` keeps its form; at
  `PEDeref k (Some ls) q` the postcondition of the root/load WP also has `pe_dok E k ls l pm`
  (a WP that `pe_aligned` evaluates to `#true`). `wp_pe_place` (both programs, flag `true`),
  `wp_pe_addr`, `wp_pe_ptr` (same statements as before), `pe_dokm` (`True` for `None`).
- `lpath.v`: `pctx_place` uses `PEPtr`; `pctx_place_cong`/`gcong` on `pe_place_a`/`_p`;
  `pctx_place_deref_load`, `pe_addr_deref_load`, `pctx_vroot_load` (below a pointer step,
  the root place `q` is the root value `Load (pe_addr q)`), `pctx_vrkind`; the rebase lemmas
  at non-pointer steps are deleted (they are false: the flag of the root is not `true`):
  `pe_addr_rebase`, `pe_ptr_rebase`, `pctx_expr_rebase`, the step lemmas of `pctx_expr` and
  their hint database, `pctx_vexpr_own`/`_res`/`_res_sized`. New statements:
  `pctx_expr_app`, `pctx_vexpr_app`, `pctx_vptr_app` (split before a pointer step: the rest
  is `pctx_vexpr K2 (Load … (pctx_expr K1 e))`), `pctx_expr_vroot`, `pctx_ptr_vroot`,
  `pctx_vptr_sized` (the pointer to a sized hole is `Proj 0 (pe_place_a …)`, the address
  before the check), `pctx_ctx`/`pctx_ctx_eq` on `pe_place_a`/`_p` (with `deref_ctx`,
  `field_ctx`, `concatl_ctx`, `concatr_ctx`, closedness instances), `proj_place_actx` etc.
  with `pe_check_ctx`. The obligation: `wp_align_of_meta`, `wp_pe_align_meta`,
  `vptr_okm_dok`, `vptr_ok_dok` (from `vptr_okm` and `lm_tvalid`, the validity of struct
  tails), `syn_msize_tvalid`, `syn_vbsize_tvalid`, `lm_valid_tvalid`, `wp_pctx_expr_hole`.
- `pctx_tree.v`, `pctx_acc.v`: the pointer steps discharge `pe_dok` from `vptr_ok` and the
  valid range; `wp_vroot_bframe_ptr` takes `vptr_ok l x` and `lm_tvalid`.
- `place_pshr.v` (edited, being built): the guards' pointer steps; `wp_pshr_hole` and
  `wp_pshr_open_root_gen` over a root `PEDeref k ols (PELocal e)` with `pe_dokm` in the
  premise (the latter gives `vptr_ok x.1 x.2` and `lm_tvalid` to its premise);
  `ptr_root_place 𝔄 e := PEPtr 𝔄 (PELocal e)`; `wp_pshr_open_root_thin`, `pctx_expr_thin_root`,
  `pctx_expr_ptr_root`, `pctx_expr_val`, `pctx_expr_not_val` deleted; the printed programs
  of `type_case_vplace_pshr_root` (`pctx_vexpr (PShr κ K2) p`), `type_case_vplace_pshr`
  (`pctx_vexpr (pctx_app K (PShr κ K2)) p`) and `type_case_oplace_pshr`
  (`pctx_vexpr (pctx_app (POwn n K) (PShr κ K2)) p`, the vplace program of the box: an
  oplace program `pctx_expr K p` has no check at its root, MiniRust's `Local`) change.

Done since (same session, not yet built): `pe_wp_thin` (a thin place: metadata `PMThin`,
any flag), `wp_pctx_vbptr_sized` (`pctx_acc.v`: the pointer to a sized hole, `pctx_vptr`,
which is now the unchecked address and not `pctx_vexpr`), `pctx_beval_vptr` (`place_puniq.v`)
uses it; `wp_pctx_sexpr` (`place_pshr.v`) takes a root place `r` with a `pe_wp` premise;
`wp_view_racc` (`place_read.v`) and `wp_view_sacc` (`place_share.v`) likewise (their composite
cases compose `wp_pctx_sexpr` of `PShr κ' K2` at the root `pctx_place K1 r` with
`pctx_sguards_pe_wp` of `K1`); their callers below a resolved unique borrow give the root
`PEPtr 𝔅 (PELocal (Load … (pctx_vexpr (POwn n K1) p)))` (the obligation from the `vptr_ok` of
the resolved node) or `PEPtr 𝔅 (PELocal p)`; `wp_vplace_racc_pshr_root_at` over a root
`PEDeref k ols (PELocal ea)` (the address root of the projection rule
`type_read_vplace_pshr_root_addr_instr` is `MKThin`, `None`); `elaborated_drop.v` uses
`PEPtr`.

Findings that shape the rest:
- For a sized hole `pctx_vptr K p` (address-of) and `pctx_vexpr K p` (access) are no longer the
  same program (`pctx_vptr_sized`: `Proj 0 (pe_place_a …)`, no check). The share and borrow
  rules of sized places reduced `pctx_vptr` to `pctx_vexpr` lemmas (`share_wp_sized`,
  `pctx_beval_sized`); they need the pointer variant of each address lemma (as
  `wp_pctx_vbptr_sized`, from `pe_wp_thin`). Plan: `pe_prog b p := if b then pe_ptr p else
  pe_addr p` and `wp_pe_prog b : (b → pe_kind p = MKThin) → pe_wp false E p (λ l _, Φ #l) -∗
  WP pe_prog b p {{ Φ }}` (`wp_pe_ptr`, `pe_wp_thin`) in `place_expr.v`; the WP lemmas that end
  in `wp_pe_addr` (`wp_pshr_hole`, `wp_pshr_open_root_gen`, `wp_pshr_open`, `wp_view_sacc`,
  `share_vplace_pshr_root_at`, …) conclude `WP pe_prog b …` for a flag `b` with that
  hypothesis (from `pctx_place_kind_thin`), and `share_wp_b` of a sized hole is proved at both
  flags.
- The projection rules (`place_proj_rules.v`) evaluate the part `K` to a value and the part
  `K'` from it (`fill (pctx_pctx K') v`, re-rooted at the new reference `PShr α K'`/`PUniq α
  K'` with `pctx_beval_uniq_root`, `pctx_vexpr_shr_actx`). The projection program
  `pe_addr (proj_place K K' p)` now evaluates `K` to the tuple `[ptr; aligned]` and continues
  with `pctx_ctx K'` on the tuple; the re-rooted programs have one more dereference (the
  new reference, with its `pe_aligned`), so they are not the same program, and a WP of the
  longer program does not give the WP of the shorter one (pure steps go the other way). The
  `K'` part must be proved for the tuple root directly (e.g. the rules at the root of the
  new reference over a root place whose evaluation is the tuple, through the `pe_wp`-level
  lemmas generic in the root), and the `K` part must give the tuple
  (`pe_place_a`/`pe_place_p`, e.g. a variant of `pctx_beval` whose result is
  `pe_tupv w`).
- An oplace program `pctx_expr K p` (root `PEAt p`, MiniRust's `Local`) and the vplace
  program `pctx_vexpr (POwn n K) p` (a dereference of the box, checked) are different now;
  `type_case_oplace_pshr` therefore states the vplace program (printed change);
  `place_write.v` (line ~504) uses `wp_vroot_bframe_ptr` instead of `pctx_vexpr_own`.

Technique for the rest: a WP lemma on `pctx_expr K e` whose callers split the place at a
pointer step takes a root place `r` (`pe_nonlocal r`) with the premise
`pe_wp false E r (λ l0 _, ⌜l0 = l⌝ ∗ R)` and the program `pe_addr (pctx_place K r)`;
composite places are composed with `pctx_place_app` at the `pe_wp` level (the step lemmas
`pctx_sguards_pe_wp`, `pctx_bptrs_pe_wp`, `pctx_obgown_pe_wp_gen` are generic in the root).
Still to do: `place_read.v`, `place_share.v`, `place_res_case.v`, `place_fat.v`,
`place_write.v`, `place_proj_rules.v` (the projection programs evaluate the part of `K` to
the tuple of its place, `pctx_ctx`), `place_puniq.v` (`pctx_beval`), `elaborated_drop.v`
(`PEPtr`), the files they break, the examples (52 lemmas state concrete programs of places;
`simpl` unfolds the new programs), the "Translation to MiniRust" section, and the manifest
entries of the new definitions.

### Stage 3 (B5): sixth session (2026-12-19)

The work is still uncommitted: worktree plus the patch `minirust-fixes-3-wip-stage3b.patch`
of the scratch directory (`git apply` on the commit of this handover update; it contains the whole stage-3 work, it
replaces `minirust-fixes-3-wip-stage3.patch`).

Decision 3 (`PELocal`), as implemented (`place_expr.v`):
- `PELocal e` is an evaluated place: `pe_place_a (PELocal e) = pe_place_p (PELocal e) = e`;
  `pe_wp m E (PELocal e) Φ := WP e {{ v, ∃ l pm, ⌜v = pe_tupv (if m then ptr_value l pm else
  VPtr l)⌝ ∗ Φ l pm }}` (the flag `m` of `pe_wp` now says which of the two programs evaluates
  the place: the pointer for `m`, the address otherwise).
- The former value root is the new constructor `PEVal e` (a pointer value dereferenced
  without a load: `pe_load k a (PEVal e) = e`); `PEAt e := PEDeref MKThin None (PEVal e)`.
  All existing roots (`pctx_vexpr`, `pctx_vptr`, `proj_place`, `ptr_root_place`, the drop
  programs of `elaborated_drop.v`) are `PEVal` (a rename; the programs do not change).
  Printed impact beyond `place_expr`/`pe_place_a`/`pe_wp`: the text `PELocal` → `PEVal` in
  the printed definitions `pe_load`, `pctx_vexpr`, `pctx_vptr`, `proj_place` and in the
  printed drop programs (`edrop` of `drop_box`-like entries); no program changes.
- `pe_nonval` (renamed from `pe_nonlocal`, same meaning: not a value root) and `pe_val_dec`;
  `pe_mfree p` (no `PELocal` reached through the steps that keep the metadata: the evaluation
  does not depend on the flag). `pe_wp_flag_le` takes `pe_mfree p`; the root-generic step
  lemmas (`pctx_bptrs_pe_wp`, `pctx_ptrs_pe_wp`, `pctx_obgown_pe_wp(_gen)`,
  `pctx_sguards_pe_wp`, `wp_pctx_sexpr(_b)`, `wp_view_racc`'s and `wp_view_sacc`'s root) take
  `pe_nonval r ∧ pe_mfree r`. `pe_wp_thin` excludes a `PELocal` place itself.
- `lpath.v`: `pctx_place_reroot` (the split of a place at the hole of `K`: the rest `K'` rooted
  at `PELocal` of the evaluation of the hole of `K`, of its pointer if `pctx_mflag K' b`),
  `pctx_place_nonlocal`, `pctx_place_mfree`, `pctx_place_prog_sized`, `pctx_vprog`,
  `pctx_vprog_app`.
- `pe_prog b p := if b then pe_ptr p else pe_addr p` and `wp_pe_prog` (`place_expr.v`).

Sized shares at both flags: `share_wp_sized` is deleted; `type_share_vplace_noshr`,
`type_share_vplace_pshr_root`, `type_share_vplace_pshr`, `type_share_vplace_res`,
`type_share_vplace_res_root` conclude `share_wp` (both flags) through the `pe_prog` variants
`wp_pctx_vbptrs_prog` (`pctx_acc.v`), `wp_pctx_sexpr_b`, and the flag `b` (with the
hypothesis `b → pe_kind (…) = MKThin`, as first pure premise) of `wp_pshr_hole`,
`wp_pshr_open_root_gen`, `wp_pshr_open` (`place_pshr.v`), `share_vplace_pshr_root_at`,
`wp_view_sacc` (`place_share.v`). Still `share_wp_b false`: `place_fat.v` (line ~1152 and the
dispatcher `share_place_wp`, which still calls `share_wp_sized`) and `place_share_comp.v`
(~1755, ~2716).

Build frontier: built with `make` (every file up to them): `place_pshr.vo`, `place_read.vo`,
`place_share.vo` (`type_share_vplace_pshr_root_addr_instr` evaluates `pctx_ptr K2 #l` as
`pe_prog true`, flag `b = true` of `share_vplace_pshr_root_at`). The files after them are not
built.

Remaining (in order): `place_fat.v` (the call of
`wp_pshr_open_root_gen` at ~911 still lacks the `ols` argument; the sized shares and the
dispatcher), `place_share_comp.v`; `place_res_case.v` (`type_case_oplace_pshr`: restore the
printed oplace program and prove it from the owned root, decision 1), `place_write.v`,
`place_proj_rules.v` (with `pctx_place_reroot`: the `K'` part at the root `PELocal` of the
evaluated tuple, through the root-generic lemmas at their exact flags), `elaborated_drop.v`,
the examples (decision 2: notations), the "Translation to MiniRust" section and the manifest
entries (`pe_prog` is internal; `PEVal` is part of `place_expr`), then the full build.

### Stage 3 (B5): seventh session (2026-12-19)

The work is still uncommitted: worktree plus the patch `minirust-fixes-3-wip-stage3c.patch` of
the scratch directory (`git apply` on the commit of this handover update; it contains the whole
stage-3 work and replaces `minirust-fixes-3-wip-stage3b.patch`).

Done in this session (built with `make`, every file up to them, see "Build frontier"):
- `slice_own_place.v`: `oslice_elem_ctx_vexpr` states the new program with the notations
  (`pe_check (pe_then (pe_deref_a MKLen (Some …) vp) (Proj 0 "a" +ₗ vi * #sz))`); the
  examples that rewrite with it (`box_slice.v` `Kel_vexpr`, …) must be updated with it.
- `place_share_comp.v`: `share_wp_u b` (a flag, program `pe_prog b (pctx_place K (PEVal p))`);
  `type_share_vplace_noshr_ucomp`/`_shrblk_ucpd` take `b`; `type_share_vplace_noshr_comp`,
  `type_share_vplace_noshr_shrblk_cpd` conclude `share_wp` (both flags);
  `type_share_ctx_u_instr` takes `share_wp_u false`.
- `place_fat.v`: `share_wp_sized` is no longer called (the sized branch of `share_place_wp`
  uses `share_wp` everywhere; `type_share_vplace_noshr_blk` at both flags);
  `wp_shr_vptr_fat`, `wp_shr_vb_fat`, `wp_shr_vb_rtail` take the obligation `pe_dok` of the
  dereference of the shared reference in the WP of its value (callers: from `vptr_ok` and
  the validity of the root view); `pctx_ptr_shr_load`, `pctx_expr_shr_load`, `wp_shr_b_fat`,
  `wp_shr_b_rtail` deleted (the vroot cases use `wp_shr_vb_*` with the loaded value).
  The whole pointee of a box: `pctx_vb_box` is now `pe_prog b (PEPtr ℭ (PEVal (Load …
  (pctx_vexpr K e))))` (the box is dereferenced with its flag `aligned`);
  `share_vplace_pbox_root_at` (with `ols`, `pe_dokm` in the premise), the box roots and
  `type_share_vplace_pbox_root_addr_instr` (`pe_ptr (PEPtr 𝔅 (PEVal (Load … (pctx_expr K2
  #l))))`) follow.
- `place_pshr.v`: `wp_shr_box_vb` concludes `WP pe_prog b (PEPtr 𝔄 (PEVal (Load … e)))` (the
  obligation `pe_dok` from the `vptr_ok` of the box and the validity of the pointee view);
  `pctx_vbspec K1 e ea` (the address program of the cell of the hole, as `wp_pctx_vbptrs`),
  `pctx_vbspec_own_at` (the oplace address `pctx_expr K e` below a box of a sized pointee),
  `wp_pshr_open_val_gen` and `wp_pshr_open_gen` (any address program `ea` with
  `pctx_vbspec`, the dereference with `ols = None` or the layout of the referent);
  `wp_pshr_open_val`, `wp_pshr_open` are their instances; `type_case_vplace_pshr_gen`
  (internal) and its instances `type_case_vplace_pshr` (printed statement unchanged) and
  `type_case_oplace_pshr`, whose printed oplace program is restored
  (`pctx_expr K2 (Load Na1Ord MPtr (pctx_expr K p))`, decision 1: proved from the owned root,
  `ea = pctx_expr K p`, `ols = None`).
- `place_res_case.v`: `wp_view_case_ofty`, `wp_view_case_sumany` and `view_case` over a root
  place `r` (`pe_wp` premise, program `pe_addr (pctx_place K r)`), as `wp_view_racc`; the root
  rules `type_case_vplace_res_view_gen` (root `PEPtr 𝔅 (PEVal p)`; the value-root branch of
  the time receipt is deleted: `pe_addr` is never a value) and
  `type_case_oplace_res_view_gen` (root `PEPtr 𝔅 (PEVal (Load … (pctx_vexpr (POwn n K1)
  p)))`), as in `place_read.v`.
- `place_write.v` (~504): `wp_vroot_bframe_ptr` on `pctx_vexpr (POwn n K) p`.

Finding (mfree): every use of `pe_wp_flag_le` (pctx_acc.v, pctx_tree.v, place_pshr.v) is at
equal flags (as booleans, given the hypotheses of the step: at `PHole`, `b → c`). So
`pe_mfree` and `pe_wp_flag_le` can be replaced by `pe_wp_flag_eq` (`m1 = m2`), and the
root-generic step lemmas then accept a `PELocal` root at its exact flag (the premise
`pe_nonval r ∧ pe_mfree r` becomes `pe_nonval r`). A script for the textual part is in the
scratch directory (`minirust-fixes-3-mfree.py`, not applied; the side goals `m2 → m1` of the
uses become `m1 = m2` and need their proofs checked). This is
what `place_proj_rules.v` needs for the `K'` part rooted at the evaluated tuple
(`pctx_place_reroot`).

Open problem (place_proj_rules.v), design to choose: the `K` part of a projection program
`fill (pctx_ctx K' b ++ [final]) Y` evaluates `Y = pe_place_p/a (pctx_place K (PEVal p))` to the
tuple `pe_tupv w`, inside the share or borrow of the hole of `K` (`share_place_wp`,
`borrow_place_wp`), whose programs are `pe_prog b …` (`Proj 0 Y`, `pe_check Y`). A WP of those
does not give a WP of `Y` (`wp_bind_inv` gives `WP Y {{ v, WP pe_check v {{ Φ }} }}`, and the
shape of `v` cannot be extracted without stepping). Options:
(A) a result wrapper `F: val → val` (or a flag `t`) on `pctx_beval`/`pctx_bevalP`/`borrow_wp`
  (three borrow lemmas use the result once, `iSplit; [done|]`) and on `share_wp_b` (about 30
  share lemmas; their address lemmas `wp_pctx_vbptrs_prog`, `wp_pshr_open(_gen)`,
  `wp_pshr_hole`, `wp_shr_vb_fat`, `wp_shr_vb_rtail`, `wp_shr_box_vb`, … would get a variant
  evaluating `pe_place_a/p` to the tuple through `wp_pe_place`);
(B) the share and borrow lemmas stated at the `pe_wp` level (any continuation), from which both
  `pe_prog b` and the tuple follow (`wp_pe_addr`, `wp_pe_ptr`, `wp_pe_place`); a larger
  rewrite of the same lemmas.
The `K'` part (the root rules at the new reference: `pctx_beval_uniq_root`,
`type_share_shr_root_ctx_instr`, `type_read_shr_root_ctx_instr`) is then proved at the root
`PELocal (of_val (pe_tupv w))` through the root-generic step lemmas (after the mfree change).

Build frontier: built with `make`: every file up to `place_share_comp.vo` (with the new
`place_pshr.v`); `place_fat.v`, `place_res_case.v`, `place_write.v` check completely with
`coq-goals` against those (not yet built with `make`). Not done: `place_proj_rules.v` (above),
`elaborated_drop.v` (adapted textually in the sixth session, not built), the files they break,
the examples (decision 2: notations; `box_slice.v` and the other users of
`oslice_elem_ctx_vexpr`/`slice_elem` as an access address), the "Translation to MiniRust"
section (the manifest paragraph "Places and accesses" is written) and the manifest entries,
then the full build.

### Stage 3 (B5): eighth session (2026-12-19)

The work is still uncommitted: worktree plus the patch `minirust-fixes-3-wip-stage3d.patch` of the
scratch directory (`git apply` on the commit of this handover update; it contains the whole
stage-3 work and replaces `minirust-fixes-3-wip-stage3c.patch`).

Orchestrator choices (internal proof structure, no printed change):
- `pe_mfree` and `pe_wp_flag_le` are deleted; every use is at equal flags and goes through
  `pe_wp_flag_eq` (`m1 = m2`). The side goals are equalities of booleans; two needed an argument
  beyond the hypotheses of the step (a struct-tail field: `bool_decide` of a thin kind is
  `false`; a left part at `EndLength` on a tail path: `pctx_mflag_mok` with `pctx_fat_mok`, the
  address there does not need the metadata). The root-generic step lemmas take `pe_nonval r`
  only, so they accept an evaluated root (`PELocal`) at its exact flag.
- `place_proj_rules.v` via option (A): a result flag `t` (`pe_eval t b p`: `pe_prog b p` for
  `t = false`, the evaluation `pe_place_p`/`pe_place_a` to the pair for `t = true`; result
  `pe_tres t b l pm`) on `pctx_beval`, `pctx_bevalP`, `borrow_wp` and `share_wp_b` (and
  `share_wp_u`); `share_wp` is `∀ t b`. The address lemmas (`wp_pctx_vbptrs_prog`,
  `wp_pctx_vbb`, `wp_pctx_sexpr_b`, `wp_pshr_hole(_gen)`, `wp_pshr_open_root_gen`,
  `wp_pshr_open(_gen)`, `wp_view_sacc`, `wp_shr_box_vb`, `wp_shr_vb_fat(_gen)`,
  `wp_shr_vb_rtail(_gen)`) conclude `WP pe_eval t b …` (`wp_pe_eval`, `wp_pe_eval_thin`).
- The second part of a projection (`K'`) is rooted at `PELocal (pe_tres true m l pm)` (the
  evaluated pair of the first part; `pe_addr_local`, `pe_ptr_local`, `pctx_place_reroot`): the
  root rules at a shared reference are generic in the root place `r` (premise
  `pe_wp … r (λ l0 pm0, ⌜l0 = x.1 ∧ …⌝)`: `share_vplace_pshr_root_at`,
  `share_vplace_pbox_root_at`, `share_vplace_shr_tail_root_at`,
  `share_vplace_shr_rtail_root_at`, `wp_vplace_racc_pshr_root_at`, `wp_pshr_open_root_gen`,
  `wp_pshr_hole_gen`); the root `PELocal` is discharged by `pe_wp_local_tup`. The typed
  instructions of the second part: `type_share_root_local_instr` (wrapper),
  `type_share_vplace_pshr_root_local_instr`, `type_share_vplace_pbox_root_local_instr`,
  `type_share_vplace_shr_tail_root_local_instr`, `type_share_vplace_shr_rtail_root_local_instr`,
  `type_read_vplace_pshr_root_local_instr`; borrows: `pctx_beval_uniq_root` (the program
  `pe_ptr (pctx_place K' (PELocal …))`).

Further internal changes: `pe_wp_fupd` (an update in the postcondition of `pe_wp`),
`wp_pe_eval_thin` accepts an evaluated root (its premise is only `b → pe_kind p = MKThin`;
`pctx_place_nonlocal`, `pctx_vprog`, `wp_pe_prog`, `wp_pctx_vbptr_sized`, `wp_shr_vptr_fat`,
`pctx_vptr_uniq_pctx` are deleted), `pe_eval_deref_load`, `pctx_vprog_app` on `pe_eval`,
`pctx_mflag_mok`, `pctx_mflag_andc`, `pctx_mflag_thin`, `pctx_fat_mflag_false`,
`pctx_place_prog_sized` (one conjunct), `oslice_elem_ctx_vptr`. The old `*_root_addr_instr`
lemmas are replaced by the `*_root_local_instr` ones; `type_read_shr_root_ctx_instr` and
`type_share_shr_root_ctx_instr` lose their unused hypotheses (`pctx_lnend`, the `rtail` flag,
the liveness of the type for the read). No printed statement changes in this session.

Build frontier: built with `make` (every file up to them): `place_proj_rules.vo`,
`place_fat.vo`, `place_share_comp.vo`, `place_share.vo`, `place_read.vo`, `place_pshr.vo`,
`place_puniq.vo`, `place_write.vo`, `pctx_acc.vo`, `pctx_tree.vo`, `lpath.vo`, `place_expr.vo`. Not
yet rebuilt against them (they were queued behind the examples in a `make -k -j16` of
everything): among others `place_res_case.v`, `place_sum_any_deep.v`, `tstruct_fields.v`,
`uniq_drop.v`, `drop_box.v`, `dyn_rules.v`, `gsp_uniq.v`, `elaborated_drop.v`.

Finding (examples): the examples whose programs are written in raw syntax (e.g.
`place_own.v`: `&ᵘ ("x" +ₗ #(struct_offset PL Pl 1))`, `!ᶜ{…} ("x" +ₗ #…)`) relied on these
being definitionally the programs of the place rules (`pctx_vptr`, `pctx_vexpr`); they are
not any more (the owned root is dereferenced with its flag `aligned` and checked), and
`tylet (eapply (type_…_place_instr …))` then does not fail but runs until the 45-minute
guard (`coqc-timeout`) kills the file: in the full build, `place_own.v`, `get_first.v`,
`get_some_first.v`, `niche.v`, `place_deep.v`, `place_res.v`, `uniq_partial.v`,
`place_moved.v`, `new.v`, `place_struct.v`, `array_move_reassign.v`, `pcell_move.v`,
`place_forget.v`, `polonius.v`, `storage.v`, `union.v` ran for 40 minutes. So not only the
52 lemmas that state programs, but every example program that accesses a place must be
rewritten with the new place programs (decision 2: with the notations `pe_check`, `pe_then`,
`pe_deref_*`, e.g. `&ᵘ (Proj 0 (pe_then (pe_deref_a MKThin (Some (lm_strategy (syn_meta
Pₛ))) "x") (Proj 0 "a" +ₗ #(struct_offset PL Pl 1))))`); a check that each example program is the
place program (e.g. `rewrite -K_vptr` first, as `box_slice.v` does) avoids the runaway
unification. Failing quickly (stated programs): `box_bytes.v`, `slice_borrow.v`,
`slice_index.v`, `slice_field.v`, `uniq_giveup.v`, `uniq_slice_whole.v`, `slice_nested.v`.
The examples are not done:
the lemmas that state concrete programs of places (`K…_vexpr`, `K…_vptr`) and the programs
of the examples that use them must be restated with the new programs, written with the
notations (decision 2). Example (`box_slice.v`, done in the worktree, not yet built): a local
notation `elem b i := pe_then (pe_deref_a MKLen (Some (lm_strategy (syn_meta Sₛ))) b)
(Proj 0 "a" +ₗ i * #(syn_bsize i32ₛ))`, the accesses `pe_check (elem "b" "i")`, the borrows
`Proj 0 (elem "b" "i")`, `Kel_vexpr`/`Kel_vptr` from `oslice_elem_ctx_vexpr`/`_vptr`. For a
pointer step at the root (`Kb κ := PUniq κ (POwn 4 PHole)`): `pctx_vexpr (Kb κ) vb =
pe_check (pe_deref_a MKThin (Some (lm_strategy (syn_meta u32ₛ))) (Load Na1Ord MPtr (pe_check
(pe_deref_a MKThin (Some (lm_strategy (syn_meta (boxₛ u32ₛ)))) vb))))`.

### Stage 3 (B5): ninth session (2026-12-19)

The work is still uncommitted: worktree plus the patch `minirust-fixes-3-wip-stage3f.patch` of the
scratch directory (`git apply` on the commit of this handover update; it contains the whole
stage-3 work and replaces `minirust-fixes-3-wip-stage3e.patch`).

Done:
- `uniq_drop.v`: the two borrow rules take the pointer to the hole from `wp_pctx_vbptrs_prog`
  (`pe_eval false true`, the unchecked pointer) instead of `pctx_vptr_sized` + `wp_pctx_vbptrs`;
  `uniq_drop.vo` builds.
- `drop_box.v` does not build against the new programs: `drop_box_glue_fn` writes `&ᵘ "bx"` for
  the borrow of the referent of the box (`type_borrow_droppable_place_instr` at `POwn _ PHole`),
  which is no longer the program of the rule (the root is dereferenced with its flag `aligned`);
  the unification does not fail but runs until the 45-minute guard (as the examples of the
  eighth session). It needs a place program (`&ᵘ (pe_ptr …)`), as the examples.
- Place expressions in example programs (decision of the second round): `place_expr.v` gets
  `pe_subst` (the substitution in the roots of a place) with `pe_place_subst`, `pe_addr_subst`,
  `pe_ptr_subst` (a substitution commutes with the place programs: the lengths of slice steps
  are evaluated paths, so only the roots contain variables), and the short notations
  `p .*{𝔄}` (`PEPtr 𝔄 p`), `p .[offset]` (`PEField offset MKThin p`), `p .[offset; k]`, `p .as[i]`
  (`PEDowncast i p`); `tyapply.v` (imported by the examples, `drop_box.v`,
  `elaborated_drop.v`) makes `pe_addr`, `pe_ptr` `simpl never` and defines `pe_simpl_subst`
  (`simpl_subst`, then the substitution into the places). Example: `x.1` of a local `x` is
  `pe_addr ((PEAt "x") .[struct_offset PL Pl 1])` (with the local step, see below); the
  referent of a box value `b` is `(PEVal "b") .*{𝔅}`.
- Finding (`box_slice.v`): an index place `b[i]` cannot be written as a place expression of the
  program with the variable `"i"`: its length step `VariableLength p` is evaluated at the
  construction of the program (`px_expr`/`px_cnt` take `eval_path p`, `#0` for a variable), so
  the program of `PESubR (VariableLength "i") …` does not contain `"i"` and is not the program
  of the rule after the substitution. Options: (i) `px_expr`/`px_cnt` take the path `p` itself
  as the expression (it evaluates to the same value, `wp_eval_path`), a printed change of
  `px_cnt`/`px_expr`; (ii) keep the program of `box_slice.v` written with `pe_check`/`pe_then`
  (the form of `oslice_elem_ctx_vexpr`), an exception to the decision.
- The local step (decision of the third round), first part: the constructor `POwn` of `pctx` is
  now `GPOwn (b: bool) n K` with the notations `POwn n K := GPOwn false n K` (a box) and
  `PLocal n K := GPOwn true n K` (the allocation of a local), as `GPField`/`PField`; the flag
  only changes `pctx_place` (and the evaluation contexts `pctx_ctx`): the step is
  `PEDeref (syn_kind 𝔄') (if b then None else Some (lm_strategy (syn_meta 𝔄'))) r`, i.e.
  unchecked for a local (`PEAt` for a sized local; the kind of the referent is kept, so an
  unsized referent stays a fat pointer), checked for a box (`PEPtr`). All the other functions
  on `pctx` ignore the flag (their arms are `GPOwn _ n K`; `pctx_app`, `pctx_retype`,
  `pctx_meq` keep it); the instances `pctx_swf_own`, `pctx_no_shr_own`, `pctx_owned_path_own`,
  `pctx_sized_own`, `pctx_vroot_own` are generic in it. New: `pctx_vexpr_own`, `pctx_vptr_own`
  (`pctx_vexpr (PLocal n K) e = pctx_expr K e` for a sized local). Constructor or flag: the flag
  touches less (the inductions over `pctx` keep their cases; the intro patterns get one more
  name; a new constructor would add a case to every function and induction).
- The obligations of the dereferences at a `GPOwn` step go through `pe_dokm_own` (`lpath.v`:
  none for a local) with `pe_dokm_intro`; the shared tactic lines of the pointer steps try the
  checked form first (`(iSplitR; [… vptr_ok_dok …|]) || (iApply (pe_dokm_intro …); …)`).

Build frontier: `place_expr.vo`, `lpath.vo`, `lty_wf.vo`, `bown_obs.vo`, `bmask_plug.vo`,
`pctx_tree.vo`, `pctx_retype.vo` build with the flag. `pctx_acc.v` ran away (killed by the
45-minute guard); a temporary `Set Default Timeout 150.` located the loop at line 3983,
`by apply vroot_bacc_own` in the `GPOwn` case of `vroot_bacc_m`: the lemma was stated for
`POwn n K` (flag `false`), and `apply` of a lemma at `POwn` in a case at `GPOwn b` does not fail
but unfolds until the guard. So every lemma stated at `POwn n K` that is applied in a case of an
induction or destruct over `pctx` must be generalized to `GPOwn b n K` (in `pctx_acc.v`:
`xset_own_fst`, `vroot_bacc_own`, `pctx_acc_own`, `pctx_gacc_own_reg`, `hole_agree_own_reg`,
`hole_agree_own_noreg`, `xset_own_noreg`; `pctx_acc.vo` then builds, in 5 minutes); the same pattern is
expected in the files after it (a runaway is found fast with the temporary timeout, which must
not be committed); everything after it is not rebuilt. `drop_box.v` (and so
`elaborated_drop.v`) needs its program rewritten (above); do not build it before.

Next steps (in order):
1. Finish the flag through the library (`make -k -j16 src/lambda_verus/typing/place_proj_rules.vo`,
   then the files after it): the remaining intro patterns name the flag `?`; proofs that write
   `POwn n' K` inside a `GPOwn` case need the flag named (as in `pctx_retype.v`); the pointer
   step obligations as above.
2. The rules on owned locals at the local step (decision, third round): `type_dflag_read_instr`,
   `type_dflag_write_instr`, `type_if_dflag(_known)`, `dflag_set` (`drop_flag.v`),
   `type_if_maybe_moved`, `tctx_maybe_moved_intro` (`maybe_moved.v`), the drop programs of
   `elaborated_drop.v` (`edrop`: the root `PLocal n K`, the flag locals `PEAt f`; the boxes of
   `EOpenBox` stay `PEPtr`), `type_case_oplace_res_view(_sumany)` (`place_res_case.v`),
   `type_borrow_droppable_place_instr`/`_box_instr` (`uniq_drop.v`, see the open point);
   `type_case_oplace_pshr` reduced to `type_case_vplace_pshr` at `PLocal n K` with the program
   `pctx_vexpr (PShr κ K2) (Load Na1Ord MPtr (pctx_expr K p))` (`pctx_vexpr_app`,
   `pctx_vexpr_own`). The statements about `POwn n K` used by their proofs are generalized to
   `GPOwn b n K` as needed.
3. `drop_box.v`: the program of `drop_box_glue_fn` with a place (`&ᵘ (pe_ptr ((PEVal "bx") .*{𝔄}))`
   for the box, or the local step, by the open point).
4. The examples (scripts for 13 of the 16 that timed out are drafted, see below), with the local
   root `PEAt "x"` (rule contexts `PLocal n K`) for the locals and `(PEVal "b") .*{𝔅}`
   (`POwn n K`) for the boxes; then `box_slice.v` (open point), the "Translation to MiniRust"
   section, the manifest entries (`pe_subst` is internal; the notations are not printed), the
   full build, the commit of stage 3.

Example scripts: `minirust-fixes-3-conv/` in the scratch directory (`conv.py`, `batch1.py`–`batch3.py`
for `place_own`, `get_first`, `uniq_partial`, `get_some_first`, `place_struct`, `place_res`,
`place_deep`, `new`, `place_moved`, `storage`; `gpown.py`, `intro.py`, `lpath_flag.py` are the
applied library scripts). They were written before the local step: they root every owned
place at the checked box root `(PEVal "x") .*{𝔄}`; for locals the root becomes `PEAt "x"` and
the rule contexts `PLocal n K`.

Open points (design, printed impact):
- Oplaces model both locals and boxes: `tctx_own_to_oplace` turns any box value into an oplace
  (`p ◁ₗown{n} …`), e.g. the arguments `x: (i32, i32)` of `set_snd` (a local) and
  `b: Box<(Box<i32>, i32)>` of `box_pair` (a box, whose dereference MiniRust checks), and the
  drop glue `drop_box_glue_fn` borrows the referent of a box with
  `type_borrow_droppable_place_instr`, the rule that `edrop` uses for the dropped local. The
  rules generic in `K` serve both (the user picks `PLocal` or `POwn`); the rules stated with an
  explicit root step (the drop flags, the drop programs, the borrow-droppable rules, the case
  rules on oplaces) need either the local step only (then a box at the root of such a rule is
  dereferenced without the check) or the flag as a parameter (`GPOwn b n K` in their printed
  statements). Proposal: the local step for the drop flags, `edrop` and the oplace case rules
  (their roots are locals); the flag as a parameter for the two borrow-droppable rules (used
  for locals by `edrop` and for boxes by `drop_box_glue_fn`).
- The local step is `PEDeref (syn_kind 𝔄') None` rather than `PEDeref MKThin None`: the kind of
  the referent is kept, so that an unsized referent (a box of a slice at the root of an oplace,
  `box_slice.v`) still has its fat pointer; for a sized local it is `PEAt`.
- `box_slice.v`: see the finding on index places above.

### Stage 3 (B5): tenth session (2026-12-19)

The work is still uncommitted: worktree plus the patch `minirust-fixes-3-wip-stage3h.patch` of the
scratch directory (`git apply` on the commit of this handover update; it contains the whole
stage-3 work and replaces `minirust-fixes-3-wip-stage3g.patch`). The user decisions A–C of the
fourth round are recorded above.

Done:
- The flag through the library (after `pctx_acc.vo`): intro patterns (`place_own.v`); the
  lemmas applied inside `GPOwn` cases are generalized to `GPOwn b n K` (or to `GPOwn ob n K`
  where `b` is taken by the result flag of `share_wp`): `wp_vroot_bframe_gptr` (with
  `wp_vroot_bframe_ptr` its `b = false` case), `wp_vplace_wacc_own` (`place_write.v`),
  `wp_vplace_racc_res`, `pctx_read_split` (`place_read.v`), `type_share_vplace_res`
  (`place_share.v`), `pctx_lown_split`, `pctx_sbox_split`, `pctx_stail_split`, `pctx_vb_box`,
  `share_vplace_pbox_root_at`, `type_share_vplace_shr_box_root`,
  `type_share_vplace_pbox_root_local_instr`, `type_share_vplace_shr_box_vroot`,
  `type_share_vplace_shr_box` (`place_fat.v`), `wp_shr_box_vb` (`place_pshr.v`; the box below a
  shared reference may be a local step), `pctx_vbspec_own_at`; the pointer-step obligations
  `rewrite Hk` before `pe_dokm_intro` (`place_pshr.v`). Runaways located with the temporary
  timeout in a `/tmp` copy (`coq-goals` on the copy): `place_read.v` (the `GPOwn` case of the
  read access), `elaborated_drop.v` (see below).
- Decision A: the local step `PLocal` in the programs and contexts of `type_dflag_read_instr`,
  `type_dflag_write_instr`, `wp_if_dflag`, `type_if_dflag(_known)` (`drop_flag.v`; `dflag_set`
  keeps `POwn`, the flag is ignored by `pctx_set`), `type_if_maybe_moved` (`maybe_moved.v`, its
  program only), the oplace case rules of `place_res_case.v` (`type_case_oplace_res_view_gen`,
  `type_case_oplace_res_view(_sumany)`: every `POwn n` there is `PLocal n`), `edrop` (the root of
  `elaborated_drop` is `PEDeref (syn_kind 𝔄) None (PEVal p)`, the flag read `pe_addr (PEAt f)`,
  the typing lemmas at `PLocal n K`; the boxes of `EOpenBox` stay `POwn`/`PEPtr`); the flag as a
  parameter `(b: bool)` (after `p`) of `type_borrow_droppable_place_instr`,
  `type_borrow_droppable_box_instr` and `lty_wf_plug_drop_blocked` (`uniq_drop.v`; printed
  statements at `GPOwn b n K`).
- `type_case_oplace_pshr`: program `pctx_vexpr (PShr κ K2) (Load Na1Ord MPtr (pctx_expr K p))`
  (the loaded `&shr` dereferenced with the check), proved by `type_case_vplace_pshr_gen` at
  `PLocal n K` with `ols = Some _`.
- `drop_box.v`: `drop_box_glue_fn` borrows `&ᵘ (pe_ptr ((PEVal "bx") .*{𝔄}))` (the box step,
  `b = false`); `drop_box.vo` builds.
- `tyapply.v` (imports `function.v` now; used by the examples, `drop_box.v`,
  `elaborated_drop.v`): `subst` is `simpl never`, its W-reification (`simpl_subst`) fails on
  folded places, and `simpl` unfolds a place program below a `subst`; so `pe_simpl_subst`, on a
  goal with places (otherwise it is `simpl_subst`), unfolds `subst_v`, `subst_plv`, `subst'` and
  computes each outermost substitution apart, in an equation (`remember`, `push_subst_in`: one
  step of `subst` at a time, `subst_step`, `subst_step_eq`, the name conditions decided by
  `eval_subst_conds_in`, `pe_ptr_subst`/`pe_addr_subst` at the places, `is_closed_nil_subst` at
  the values; no `simpl`: a `simpl` of the whole goal, or even of the equation, ran away in
  `get_some_first.v`). A `Closed` hint `solve_closed_pe` (only for terms that contain
  `pe_ptr`/`pe_addr`) substitutes the same way, abstracts the places and the values, computes
  `is_closed` around them and closes the places by `pe_ptr_closed`/`pe_addr_closed` (without the
  guard it ran `vm_compute` on abstract contexts: the runaway of `elaborated_drop.v`).
- Examples rewritten with the place notations and built: `place_own.v` (`set_snd`: the local
  `x` at `PEAt "x"`/`PLocal`; `box_pair`: the box `b` at `(PEVal "b") .*{_}`/`POwn`),
  `place_struct.v`, `storage.v` (locals), `place_moved.v` (a box), `get_first.v`,
  `uniq_partial.v`, `get_some_first.v` (references). Scripts: `c_place_own.py`,
  `c_batch_local.py` in `minirust-fixes-3-conv/`.
- Manifest: the paragraph "Places and accesses" (boxes, references and raw pointers checked, the
  local step unchecked), "Locals" (rooted at the local step), the entries `pctx` (the flag of
  `GPOwn`), `pe_load` and `proj_place` (`PEVal`).

Build frontier: built up to `elaborated_drop.vo` (with `drop_box.vo`, `place_proj_rules.vo`,
`place_fat.vo`, `place_share.vo`, `place_read.vo`, `uniq_drop.vo` and the files before them) and
the seven examples above; the rest of the library (e.g. `place_res_case.v`, `drop_flag.v`,
`maybe_moved.v`, `place_sum_any_deep.v`, `dyn_rules.v`, `gsp_uniq.v`) and the other examples are
not rebuilt.

Finding (decision C, stop-and-report): with `px_cnt (VariableLength p) := p` and `px_expr` the
path itself, the place programs contain the paths of the slice steps, so they are closed only if
the paths are: `pe_closed` must include the paths and `pctx_place_closed` needs the closedness of
the paths of `K`, at about 100 sites (`pctx_vexpr_closed`, `pctx_vptr_closed`, `pe_addr_closed`,
… in 25 files, used for `skips`, `wp_let` and the closures of `edrop`). The rules get it only from
the ownership (`px_ok` in `pctx_in`, below borrows only through the accessors), not before the
first steps. Options: (1) `lty_wf` (printed) requires the paths of `ConcatLty` to be closed (then
`lty_wf (pctx_plug K lt)`, available at every site from `vplace_own_open`, gives them; the
conversions to a `ConcatLty` prove it from the ownership of the index path); (2) an internal
predicate carried by `vplace_own` beside `lty_wf` (every closing site, about 65, re-establishes
it); (3) keep the evaluated length (option (ii) of the ninth session: the index programs of
`box_slice.v` stay written with `pe_check`/`pe_then`). C is not implemented; `box_slice.v`
keeps its `pe_check`/`pe_then` program.

Next steps (in order):
1. `make -k -j16` of the library and the examples, to list the examples that fail or time out
   (each new runaway: a `/tmp` copy with `Set Default Timeout 150.` and `coq-goals`).
2. The examples with the place notations: locals at `PEAt "x"` with `PLocal n K` in the rule
   contexts, boxes at `(PEVal "b") .*{𝔅}` with `POwn n K` (by the Rust types in their comments:
   an argument `x: (i32, i32)` is a local, `b: Box<…>` a box), references at `(PEVal "r") .*{𝔄}`;
   the drafts `c_place_own.py`, `c_batch_local.py` (with the local roots) and `batch1.py`–`batch3.py`
   (box roots everywhere; to be adapted) are in `minirust-fixes-3-conv/`; the examples that call
   `type_borrow_droppable_place_instr` (`dangle.v`, `examples/drop_box.v`) get the flag `true`.
3. C after the user's choice of the closedness option; the "Translation to MiniRust" paragraph
   for the index places; the full build; the commit of stage 3.

### Stage 3 (B5): eleventh session (2026-12-20)

The work is still uncommitted: worktree plus the patch `minirust-fixes-3-wip-stage3j.patch` of the
scratch directory (`git apply` on the commit of this handover update; it contains the whole
stage-3 work and replaces `minirust-fixes-3-wip-stage3i.patch`). The user decision on the
closedness of C (2026-12-20) is recorded above.

Done (decision C, option (i) with closedness option (1)):
- `px_cnt (VariableLength p) := p` and `px_expr (VariableLength p) sz := p * #sz`
  (`place_expr.v`): the place programs evaluate the path itself (`wp_px_cnt`, `wp_px_expr` by
  `wp_eval_path`). `eval_path`, `wp_eval_path`, `eval_path_closed` moved to a section on
  `lrustGS` (`type_context.v`), so that `place_expr.v` can use them.
- `px_closed px` (`ltype.v`, printed): the path of a `VariableLength` is closed;
  `px_ok_closed`. The printed `lty_wknode` (part of `lty_wfg`, so of `lty_wf`) requires it at
  every `ConcatLty` node (the approved strengthening). Consequences, all internal:
  `pctx_pclosed K` (`lpath.v`, the paths of the slice steps of `K`; `pctx_pclosed_of_wf(g)` in
  `lty_wf.v`, `pctx_pclosed_app`), `pctx_mokb` also requires `px_closed` at the slice steps
  (`pctx_mok_pclosed`; the producers of `pe_wp` take the closedness from it),
  `lty_dclosed lt` (`place_resolve.v`, from `lty_wfg_dclosed`) for `drop_boxes_closed`,
  `fields_drop_closed`, `elems_drop_closed`, `wp_drop_boxes` (no longer instances).
- `pe_closed` includes the paths; `pe_pclosed p` (paths only); `pctx_place_closed` is
  `pe_closed X (pctx_place K r) ↔ pctx_pclosed K ∧ pe_closed X r`; `pctx_expr_closed`,
  `pctx_vexpr_closed`, `pctx_vptr_closed` (and `_gen`) take `pctx_pclosed K`; the callers take
  it from the `lty_wf` of the place (`pctx_pclosed_of_wf _ _ Hwf`), the projection rules from
  `typed_instr_vplace_closed` / `typed_instr_idx_closed` (`place_proj_base.v`: the place is
  well-formed and the index paths evaluate) with `proj_unf_pclosed`, `proj_ctx_pclosed`.
  `type_share_root_local_instr` takes the closedness of its program under the `lty_wf` of the
  place; `type_borrow_of_wp` likewise.
- The evaluation contexts of the slice steps (`concatl_ctx`, `concatr_ctx`) decide the
  closedness of the path (junk otherwise); `pctx_ctx_eq` and the equations built on it
  (`pctx_actx_eq_gen`, `pctx_pctx_eq`, `pctx_place_reroot`, `proj_place_actx`,
  `proj_place_pctx`, `pe_addr_local`, `pe_ptr_local`, `pctx_vexpr_shr_actx`, …) take
  `pctx_pclosed`.
- `pe_wp` carries `⌜px_closed px⌝` at the slice steps, so `wp_pe_place` (and `wp_pe_addr`,
  `wp_pe_ptr`, `wp_pe_eval(_thin)`) need no closedness premise (a `Rec` is a value only when
  closed, so the programs need it before the evaluation of the root).
- Substitution: `pe_subst` substitutes into the paths (`px_subst`); `pe_place_subst`,
  `pe_addr_subst`, `pe_ptr_subst` hold under `pe_subst_ok x p` (the variable is not one of the
  variables `"a"`, `"f"` bound around the paths, or the paths are closed); `tyapply.v`
  discharges it (`solve_pe_subst_ok`); `solve_closed_pe` closes the paths of a place.
- Creation sites of `ConcatLty`: `lty_wfg_slice_split` takes `px_closed px`;
  `tctx_vplace_shr_change_gen` (`place_slice.v`) takes its well-formedness premise under the
  pure fact `Q xl` of the consumed elements (`∀ xl, Q xl → lty_wf_to …`; the split at a path
  gets the closedness from `px_ok`, `px_ok_closed`); its callers (`place_slice.v`,
  `place_union.v`, `place_proj_rules.v`, `place_shrblk_conv.v`) intro the two arguments.
- `oslice_elem_ctx_vexpr`, `oslice_elem_ctx_vptr` (`slice_own_place.v`): proofs adapted (the
  program contains the path `of_val vi`).

Build frontier: built with the changes: `place_expr.vo`, `lpath.vo`, `lty_wf.vo`, `pctx_tree.vo`,
`pctx_acc.vo`, `pctx_xacc.vo`, `vplace.vo`, `place_puniq.vo`, `place_pshr.vo`, `place_write.vo`,
`place_deep.vo`, `place_res.vo`, `place_resolve.vo`, `place_slice.vo`, `place_slice_uniq.vo`,
`place_res_ops.vo`, `place_sum_any.vo`, `slice_own_place.vo`, `tyapply.vo` and the files they
depend on; checked to the end by `coq-goals`: `place_read.v`, `place_proj_base.v`; not
rebuilt: `place_fat.v`, `place_share.v`, `place_proj_cases.v` and the files after them
(`place_proj.v`, `place_proj_rules.v`, `place_share_comp.v`, `uniq_drop.v`, `drop_box.v`,
`elaborated_drop.v`, …) and all examples.

Finding: a full `make -k -j16` with the examples spends 45 minutes in
`examples/pcell_move.v` (killed by the guard; 46 s before stage 3): it is one of the examples
whose access programs are not rewritten yet. Build the library by explicit targets until the
examples are rewritten.

Next steps (in order):
1. `vplace_ghost_change_hole` (`place_proj_cases.v`, and `vplace_ghost_change_gen` of
   `place_slice_uniq.v` if needed): the well-formedness premise under `Q xl` as for
   `tctx_vplace_shr_change_gen` (in the proof, `have {}Hto := Hto xl Hq` after `HQ`); in the 15
   callers, intro the two arguments in the well-formedness bullet; the index cases
   (`lty_wfg_slice_split` at `VariableLength pi`, lines ~204, 252, 618, 664 of
   `place_proj_cases.v`) take `px_closed` from the `px_ok` in `Q`.
2. `make -k -j16 src/lambda_verus/typing/elaborated_drop.vo`, then the other library targets
   (one per command), fixing the remaining sites by the patterns above
   (`pctx_pclosed_of_wf _ _ Hwf`, `typed_instr_vplace_closed`, …); delete helpers that end up
   unused (e.g. `pctx_mok_place_pclosed`, `pctx_place_pclosed_intro`, `pctx_place_pclosed`).
3. `box_slice.v` with place notations: the element `b[i]` is
   `PEElem (PESubL (ConstLength 1) (PESubR (VariableLength "i") (syn_bsize i32ₛ) ((PEVal "b") .*{Sₛ})))`
   (the place of `oslice_elem_ctx 0 i32t _ vi` at `PEVal vb` after the substitution), read
   with `pe_addr`, borrowed with `pe_ptr`; `Kel_vexpr`/`Kel_vptr` become equations to these
   places (or are dropped if the rule programs unify directly); then
   `oslice_elem_ctx_vexpr`/`_vptr` are deleted if unused.
4. The other examples (about 50 state raw access programs; scripts in
   `minirust-fixes-3-conv/`), as in the tenth session's step 2; then the "Translation to
   MiniRust" paragraph for index places (the path is evaluated in the program), the manifest
   (`px_closed`), the full build, the commit of stage 3.

### Stage 3 (B5): twelfth session (2026-12-20)

Done:
- `vplace_ghost_change_gen` (`place_slice_uniq.v`), `vplace_ghost_change_hole`,
  `ghost_change_vplace_shr_ctx` (`place_proj_cases.v`) take their well-formedness premise under
  the pure fact `Q xl` (as `tctx_vplace_shr_change_gen`); the printed
  `type_change_vplace_gen_instr` and `type_change_vplace_shr_ctx_instr` keep their statements
  (unconditional premise); the index cases take `px_closed` from `px_ok_closed`.
- `pe_wp_rtail`, `wp_shr_vb_rtail(_gen)`, `share_vplace_shr_rtail_root_at` (`place_fat.v`) take
  `pctx_pclosed K2`; `lty_wfg_proj_view(_gen)` (`place_proj.v`) takes the closedness of the index
  paths (`idx_pxok_closed`); `typed_instr_vplace_closed_mid` (`place_proj_rules.v`: an element
  between the place and the index elements); `typed_body_oplace_pclosed` (`elaborated_drop.v`:
  the closedness of the slice steps of an owned place, from its well-formedness), used by the
  `edrop_*_stmt` proofs.
- `solve_closed_pe` (`tyapply.v`) closes roots that contain places (`solve_closed_pe_root`).
- Manifest: `px_closed`; the "Translation to MiniRust" sentence on index places.
- `tctx_vplace_shr_change_gen` (printed) keeps its statement; the callers use the internal
  `tctx_vplace_shr_change_q` (the well-formedness premise under `Q xl`).
- All examples rewritten with the place notations (about 100 files): locals at `PEAt "x"` with
  `PLocal n K`, boxes and references at `(PEVal "b") .*{𝔅}`; index places with
  `PEElem (PESubL (ConstLength 1) (PESubR (VariableLength "i") …))`; helper equations
  `Kel_vexpr` etc. state the place expressions. Pitfalls: a bare `simpl` on a goal with places
  runs away (`cbn [pctx_plug happ]`); `0%fin` inside a `%E` place gives an anomaly (write `0`);
  `pe_simpl_subst` unfolds `pctx_vexpr`/`pctx_vptr` left in programs with substituted
  variables. `examples/pcell_borrows.v` has a slow `Qed` (more than 10 minutes; within the
  build guard).
- Unused items deleted (`tools/unused_items.py --delete`, 46 items: the step equations of the
  old programs, `tstruct_field`/`tstruct_elem`, `oslice_elem_ctx_vexpr`/`_vptr`, …).
- Full `make -j16` clean; `make interface` without warnings; closure check 0 missing; unused
  items 0. Stage 3 committed (`863395ee`).

Next steps (in order): stage 4 (B1 (a): the safe-pointer `mty` with `check_ptr`, see "B1: the
derivation", option (a), and "B5 and B1: what the proofs need"); stage 5 (the calling
convention); the closing (merge `origin/main` if it moved, `make clean && make -j16`,
`make -j16 vos && make -j16 vok`, `make interface` without warnings, `make interface-axioms`,
`tools/unused_items.py`, `tools/interface/closure_check.py`, the private-path grep, the
statement diff of `interface.md` against `origin/main` in this handover, `minirust-ops.md`).

### Stage 5 (calling convention): done (2026-12-20, thirteenth session)

New file `typing/call_conv.v` (after `storage.v`), two composite rules over the primitive call
(new rules, in the manifest's "Functions" section):
- `type_arg_local` (callee side, MiniRust's `create_frame` for one argument):
  `let: xb := storage_live n a in pe_addr (PEAt xb) <-{ty_mty ty} va;; e` turns
  `va ◁ᵥ ty` into the owned local `vx ◁ₗown{n} OfTy ty` (`type_storage_live_instr`,
  `tctx_own_to_oplace`, the strong write `pctx_wty_strong` from `↯{a} n`); premises: the
  layout of the local is that of `ty` (`ty_bsize ty = n`, `ty_align ty = a`, a sized type,
  `syn_kind 𝔄 = MKThin`) and those of `storage_live`.
- `type_letcall_place` (caller side, one argument): `let: "_a" := !ᶜ{ty_mty ty} (pctx_vexpr K p)
  in letcall: "_v" := vf ["_a"] in pctx_vexpr Kd d <-{ty_mty oty} "_v";; e`, composed from
  `type_read_place_instr` (with its liveness premise), `type_letcall` and
  `type_write_place_instr`; the premises are those of the three rules, plus
  `(fp x).(fp_ityl) = +[ty]` and the closedness of the paths and of `e`
  (`pctx_pclosed`, new manifest entry for the closure).
- The callee's return local is an ordinary local (`type_storage_live_instr`, a write, at the
  return a read and `type_storage_dead_instr`); the deinitialization of the caller's return
  place (`prepare_for_inplace_passing`) is not modeled (unobservable: no `InPlace`
  arguments).
- Example `typing/examples/call_conv.v`: `id_f_type` (the callee `fn id(x: i32) -> i32 { x }`
  with its return local and its argument local) and `call_id_type` (`z = f(y)` between two
  locals); `!assumptions` entries in the manifest. The "Translation to MiniRust" paragraph
  "Calls" names the two rules.
- Pitfall: `iApply` of a rule with an unresolved `Closed` premise (a class) and evars in the
  program makes the typeclass search run away (minutes); give the closedness proof
  explicitly (`type_let'` with a `have Hc : Closed …`), and bring the type context into the
  syntactic form `T1 h++ T` (`typed_body_tctx_incl` with `tctx_incl_refl` or an extraction)
  before `type_let'`.

### Stage 4 (B1 (a)): formulation choices (2026-12-20, thirteenth session; nothing implemented)

The approved design ("B1: the derivation", option (a)) leaves choices with printed impact. Facts
measured for them:
- `mty` (`lang/minirust.v`) is defined before `lay_strategy` (`lang/minirust_ops.v`) and
  `struct_layout`; the MiniRust type of a reference or a box is
  `syn_meta (at_thin_ptrₛ 𝔄 | uniq_borₛ 𝔄 | boxₛ 𝔄) = plain_meta (ptr_mty (syn_kind 𝔄))`
  (`prophecy/syn_type.v`), 62 uses of `ptr_mty` in 18 files; every other use goes through
  `syn_mty`/`ty_mty` generically.
- `at_thin_ptrₛ` is also the syntactic type of `fn_ptr_ty` (a function pointer, MiniRust's `FnPtr`,
  not a safe pointer), `vtable_ptr_ty` (a stand-alone vtable pointer, `at_thin_ptrₛ unitₛ`),
  `join_handle` and `uniq_drop_ty`, besides `shr_ty`.
- The pointee of a box is not always laid out as its syntactic type: `own_ty n ty` has its
  block size `n` as a parameter, and the list encoding of `typing/examples/list.v` boxes
  `listₛ …`, whose `syn_meta` is the zero-sized default (the node layout is in the
  `n` of the box and the conversions `list_to_sumₛ`/`sum_to_listₛ` to `boxₛ (list_sumₛ …)`).
- Iris side: a check of the referent in the current heap is not persistent, so the law needs
  the lifetime tokens and the heap interpretation at the load step; the referent of `&shr` is
  inside `vbytes_grd` (a guard of the bytes at `κ`), that of `&uniq` inside a borrow
  (`uniq_body`), that of a box in the box's ownership; `type` has 37 defining files,
  212 `Program Definition … : type`, and the existing law `ty_gho_pers_vtable` is discharged by a
  tactic for the types without metadata (`solve_vtable_nil`) and by `limit_preserving` for
  `fix_ty`.
- `MemCopy` (the memcpy rules) is a verbatim byte copy, no decode: MiniRust's assignment
  `*a = *b` is a typed load (with `check_value`) and store.

Choices:
1. The constructor. (a) `MRef (m : mty) (ls : lay_strategy) (inh : bool)`: `m` the
   representation (`ptr_mty k`), so that `decode_value`, `encode_value`, `mty_size`,
   `mty_align`, `mty_pbytes`, `mty_wf`, `val_wf` delegate structurally to `m`; `ls`, `inh`
   MiniRust's `PointeeInfo` (layout, inhabited). Needs `struct_layout` and `lay_strategy`
   moved before `mty` (printed locations only). (b) a flag on `MPtr` (changes every `MPtr`,
   and fat pointers are tuples, so the check would have to sit on the tuple).
2. Where the pointee information comes from. (a) `syn_meta 𝔄` of the pointee
   (`lm_strategy`, a new `syn_inhabited 𝔄`): the MiniRust type of `&T`/`Box<T>` then depends
   on `T`'s layout; boxes whose syntactic pointee is not their layout (the list encoding,
   `own_ty n` with `n` larger than the pointee) are checked at the syntactic layout (weaker
   than MiniRust there, a documented deviation); `fn_ptr_ty`/`vtable_ptr_ty` would need their own
   syntactic type (or keep `ptr_mty`, i.e. no check, as MiniRust's `FnPtr`/`VTablePtr`).
   (b) only the kind (`MRef k`) and the check at the size and alignment of the value's
   metadata given by the type (needs a function from the type, not from `mty`): not
   expressible in `head_step` without the pointee layout.
3. "Inhabited". (a) `inh := syn_inhabited 𝔄`, a new structural function (false for an enum
   without variants, a struct/tuple/array of positive length with an uninhabited field,
   true otherwise, e.g. for `MaybeUninit`/`uninit_lmₛ` and references), with the lemma
   `~~𝔄 → syn_inhabited 𝔄 = true` (`psum [] = ∅`), so the typed law needs no new type law
   for it; (b) no inhabitedness check (a documented deviation: VerusBelt is less UB than
   MiniRust for `&!` values, which no typed program has).
4. Where the law lives. (a) a new field of `type` (e.g. `ty_check_ok`: the ownership of a
   value, the tokens of `ty_lft`, the heap interpretation ⊢ the check of `ty_val x` at
   `ty_mty`), discharged by a tactic for the types whose `syn_mty` has no `MRef` and proved
   for `shr_ty`, `uniq_ty`, `own_ty`, `uniq_drop_ty`, `join_handle` and the structural types
   (products, structs, enums, arrays, `mod_ty`, `fix_ty` by limit preservation); the cells
   (`pcellₛ lm`, `uninit_lmₛ lm`) need it for `lm` of a reference layout (their values are
   uninitialized or ids: the check must be vacuous there, see 6). (b) a class
   `TyCheckOk ty` as a new premise of the read, move and memcpy rules (printed premises,
   weaker rules, instances per type). (c) a separate typed lemma per rule family, no record
   change (each read/move/memcpy proof does the case split itself; not generic in `ty`).
5. Which loads check. (a) all loads at an `mty` with `MRef` (`LoadScS`, `LoadNa2S`, the
   failing and stuck `MCAS` steps) plus `TransmuteOp` to such an `mty` (a new state-reading
   step like `UnOpVtableS`, since `un_op_eval` is pure) and, per the approved text, the place
   `Deref` (`PEDeref` with a dereferenceability check, and the pointer loads of the place
   programs, `ptr_load_expr`/`ptr_mty`, at the safe `mty`): the place layer (183 `pe_wp`
   uses, the guards of `place_pshr.v`) must then prove the check at each pointer step;
   (b) only the typed loads of values (`!ᶜ`, `!ᵐ` at `ty_mty`) and transmutes, the place
   pointer loads staying at `ptr_mty` (a documented deviation: a place through a dangling
   reference without an access, e.g. `&raw const (*r).f`, is UB in MiniRust and not in
   VerusBelt); (c) as (b), plus `MemCopy` checks its bytes at `m` (MiniRust's typed copy).
6. Cells and uninitialized memory whose layout is that of a reference: `syn_meta (pcellₛ lm) =
   lm`, so with 2 (a) their `mty` contains `MRef`; their loads (moves of a `PCell<&T>`) would
   check a value the cell type does not own. Options: (a) erase `MRef` in the `mty` of cells
   and uninit (`mty_erase_ref`, a printed definition change of `syn_meta`); (b) require the
   law only for `NoCell` types and keep the cell moves on `MemCopy`.

Also in the thirteenth session: `examples/uniq_shr_blocked.v`, `share_slice_whole_index`: the local
`p` at the local step `PLocal 16` instead of `POwn 16` (commit `451d182c`).

Next steps (in order, superseded by "Stage 4: decided design": stage 4 moves to a follow-up branch): the decisions on stage 4 above, then stage 4; the closing (merge
`origin/main` if it moved, `make clean && make -j16`, `make -j16 vos && make -j16 vok`, `make
interface` without warnings, `make interface-axioms`, `tools/unused_items.py`,
`tools/interface/closure_check.py`, the private-path grep, the statement diff of `interface.md`
against `origin/main` in this handover, `minirust-ops.md`: B1 and B5 fixed, deviations).

### Stage 4: decided design (user decisions of 2026-12-20; follow-up branch)

Stage 4 is not part of this branch: it is implemented on a follow-up branch from `origin/main`
after this branch is merged. The user decided the choices of "Stage 4 (B1 (a)): formulation
choices" as follows.
1. The constructor mirrors MiniRust's `PtrType` (`spec/lang/types.md`): `MPtr (pt : ptr_type)`
   with
   `ptr_type = PTRef (mutbl) (pointee : pointee_info) | PTBox (pointee : pointee_info) |
   PTRaw (meta_kind) | PTFnPtr | PTVTablePtr` and `pointee_info = {layout : lay_strategy;
   inhabited : bool}` (no `unsafe_cells`, `freeze`, `unpin`). Wide pointers are no longer
   tuples: the metadata is part of the pointer value of `MPtr` (as MiniRust's
   `PointerMeta`), and `ConstructWidePointer` becomes the construction of such a value.
2. The syntactic types: `shr_ty` → `PTRef Shared`, `uniq_ty` → `PTRef Mut`, `own_ty` →
   `PTBox` with the layout of `T` (not the block size `n`), `rptr` → `PTRaw`, `fn_ptr_ty` →
   `PTFnPtr`, `vtable_ptr_ty` → `PTVTablePtr` (by their own syntactic types or a per-type choice),
   `uniq_drop_ty` → `PTRef Mut`, `join_handle` → `PTRaw`. The boxes of the list encoding
   (`typing/examples/list.v`, a zero-sized syntactic pointee) are checked at that syntactic
   layout: a weaker check than MiniRust's, documented.
3. Inhabitedness: a structural `syn_inhabited 𝔄` (false for an enum without variants and for a
   struct, tuple or array of positive length with an uninhabited field; true otherwise), with
   the lemma `~~𝔄 → syn_inhabited 𝔄 = true`, so the law needs no new type law for it.
4. The law is a new field of `type` (the ownership of a value, the tokens of `ty_lft` and the
   heap interpretation give the check of `ty_val x` at `ty_mty`), discharged by a tactic for
   the types without safe pointers in their `mty` and proved for the pointer types and the
   structural types (`fix_ty` by limit preservation).
5. Checks run at the typed value loads (`!ᶜ`, `!ᵐ` at `ty_mty`), at `TransmuteOp` to an
   `mty` with a safe pointer, and at `MemCopy` (MiniRust's typed copy). The pointer loads
   inside place programs (`ptr_load_expr` at the raw pointer type) stay unchecked: a
   documented deviation (a place through a dangling reference without an access, e.g.
   `&raw const (*r).f`, is UB in MiniRust and not in VerusBelt).
6. The `mty` of cells and of uninitialized memory erases the safe-pointer type (e.g. to `PTRaw`).
   For cells this is a documented deviation: MiniRust's `UnsafeCell` is transparent, so a move
   of a `PCell<&T>` would check the pointer there. For `MaybeUninit` (`uninit_lmₛ`) it is
   faithful (MiniRust's `MaybeUninit` is a union, whose loads check nothing).

### Stage 1 (done: the internal alignment and vtable fact)

The fact: `vptr_okm 𝔄 l pm := ⌜thin_ptr_aligned l (mty_align (lm_vmty (syn_meta 𝔄) pm))⌝ ∗
pm_vtable_own pm` and `vptr_ok l x := vptr_okm 𝔄 l (syn_pmeta x)` (`typing/type.v`, next to
`ty_vvalid`; persistent, timeless; `vptr_ok_sized`, `vptr_ok_Sized`, `vptr_ok_sized_eq`,
`vptr_ok_pmeta`, `vptr_ok_aligned`, `vptr_ok_vtable`, `vptr_ok_intro`). It is a separate conjunct
right after `⌜ty_vvalid …⌝` (or `⌜oroot_ok …⌝`); no printed definition changes.

Done so far (edited; the build is being fixed file by file with `make -k`):
- types: `shr_ty` (`st_gho`), `uniq_ty` (all four predicates), `own_ty` (all four: in the
  freeable group of `ty_gho_own`/`ty_gho_res`, after the pure part of `ty_gho_pers`, after
  `⌜ty_vvalid⌝` in `ty_shr`); lemmas `shr_ty_gho_vptr_ok`, `uniq_ty_gho_vptr_ok`,
  `own_ty_gho_vptr_ok`, `vptr_ok_zst` (`shr_bor.v`); `own_ty_gho_intro` takes it;
- nodes (`ltype.v`): `uniq_node`, `own_node`, `uniq_bnodeb`, `own_bnodeb`, `res_bnodeb`,
  `res_node`, `view_uniq`, `view_own`, `uniq_nval`, `uniq_rnval`, `own_nval`, `res_nval`;
  the `POwn` frame of `pctx_obgownb` (`lpath.v`, `vptr_okm` at `pctx_rpmeta`);
- `uniq_util.v`: `uniq_body_transform_bdep` and `uniq_body_transform_bytes` take an extra
  `Rx: iProp Σ` produced by the callback and returned (the pointer conversions of `pptr.v`,
  `rptr.v` export the `vptr_ok` of the pointee of the `points_to_ty` from inside the borrow);
- fixed: `own.v`, `value_ctx.v`, `subtype.v`, `ra.v`, `local_inv.v`, `atomic_inv.v`,
  `protocol.v`, `pptr.v`, `rptr.v`, `pcell.v`, `pcell_borrow.v` (partly), `bown_obs.v`,
  `examples/own.v`, `ltype.v`.

Done since (second session):
- `pctx_acc.v`: the four invariants `pctx_ptrs`, `pctx_bptrs`, `pctx_vptrs`, `pctx_vbptrs`
  carry `vptr_ok` of the referent at every pointer step (`POwn`, `PUniq`, `PShr`,
  `PResUniq`), as a separate conjunct after the pure facts; the partial alignment facts
  (`syn_sized 𝔄' ∨ thin_ptr_aligned …` at `POwn`, `pctx_holeb K = false → thin_ptr_aligned …` at
  `PUniq`) and the alignment conjunct of `pctx_uacc_res` are deleted (`oroot_ok_falign`
  deleted); new `vptr_ok_salign` (static alignment from `vptr_ok`) and `vptr_ok_pmeta_wand`;
  the root `vroot_own` of an owned pointer carries `vptr_ok` (`vroot_own_own_eq`,
  `vroot_own_own_intro` take it);
- `pctx_retype.v`: `vptr_okm_malign`, `vptr_okm_malign_eq` (the alignment of `vptr_okm` is
  `syn_malign`, kept by the retyping);
- `vplace.v`: `oplace_own` carries `vptr_ok l x₀`; `place_ghost.v`: `vplace_at_own` too;
- `place_pshr.v`: `ptr_sgrd` carries `vptr_okm 𝔄' l' pm` at the metadata of the guard;
- `place_shr.v`: `shr_bor_own_intro` takes `thin_ptr_aligned l (ty_align ty)`;
- `place_puniq.v`: `uniq_ofty_unfold_bown` takes `vptr_ok l' x`; new `pctx_ptrs_uend_vptr`,
  `pctx_vbptrs_uend_vptr` (the whole referent of the last unique borrow); the mutable borrow
  of a leaf takes the alignment from the frozen bytes (`bytes_frz_aligned`), that of a tail
  hole from `vbytes_frz` and the vtables from the ghost ownership (`ty_gho_own_pm_vtable`);
- `place_pshr.v`: `shr_bor_gho_of_view` takes `vptr_ok l y`;
- fixed: `pctx_tree.v`, `pcell_borrow.v`, `pctx_retype.v`, `pctx_acc.v`, `pctx_xacc.v`,
  `vplace.v`, `place_ghost.v`, `place_own.v`, `place_shr.v`, `place_resolve.v`,
  `place_puniq.v`, `place_pshr.v`, `place_write.v`, `place_res.v`; edited and not yet
  checked: `place_read.v`, `place_res_case.v`, `place_share.v`, `place_share_comp.v` (`pctx_ptrs_ltail_aligned`, `pctx_vptrs_ltail_aligned` from
  `vptr_ok_salign`), `place_res_ops.v`, `place_proj_cases.v`, `uniq_drop.v`,
  `slice_uniq_place.v`, `dyn_rules.v`, `unsize_uniq.v`, and the `oplace_own` destructs
  (`… %Hvr & Vp & %Hle & Fr & Own`) in `place_fat.v`, `place_forget.v`,
  `place_forget_gen.v`, `place_res.v`, `place_sum_any.v`, `slice_own_place.v`.

Build frontier: `make -k -j16` passes up to `place_res.v`; it fails in `place_res_view.v`
line 263 (an `iFrame` of `ptr_vgrd` in a view node: one more conjunct) and `slice.v` line 81
(`vbytes_grd_sized` after the `shr_ty` change); the files after them are not compiled yet.

Open point (sharing a place): the ownership of `shr_ty` now contains `vptr_ok l x`, so a rule
that creates `&shr` to a place must prove that the location of the place is aligned. The
leaf case (`place_share.v`, `type_share_vplace_*`) takes it from the frozen bytes of the leaf
(`bkfrz_aligned`). The two compound cases of `place_share_comp.v` (the calls of
`shr_bor_own_intro` near lines 1731 and 2603: a compound hole shared as a whole) and the nine
calls of `shr_bor_gho_of_view` in `place_fat.v` (a shared reference to a subplace of a shared
place, from its shared view) and one in `place_share.v` have no alignment at hand yet. Candidates: (a) an alignment lemma along the path
(`pctx_vbptrs K n x bss -∗ ⌜thin_ptr_aligned (pctx_vloc K n x) (syn_align 𝔅)⌝` for a sized hole,
from `vptr_ok` at the pointer steps and the alignment of fields, payloads, union fields and
slice elements; the fields of a struct with a trait-object tail need the value-dependent
alignment); (b) an alignment lemma of the nodes (compound nodes record their alignment:
`struct_vpad_ok`, the enum and union nodes, the pointer cells); (c) opening the guard of the
shared bytes (`bytes_grd_aligned`, with a lifetime token and later credits).

Third session (2026-12-18): the alignment of shared places.
- Fixed: `place_res_view.v` (the depth and guard lemmas of `view_uniq`/`view_own`; the shares of
  owned and unique-borrow nodes extract `vptr_ok` from the borrow), `slice.v` (the element of a
  shared slice: `vptr_ok_slice`, the element offset is a multiple of the alignment),
  `pcell_slice.v`, `unsize.v` (`unsize_vptr_ok`), `slice_subtype.v`, `rptr.v`, `unsize_uniq.v`,
  `slice_own_place.v` (the `POwn` frame).
- New (`slice_ty.v`): `vptr_ok_slice`. New (`pctx_acc.v`): `vptr_ok_nodyn`,
  `ty_vvalid_lm_valid`, `gstruct_vbsize_lm_valid`, `thin_ptr_aligned_tstruct_tail` (moved from
  `place_share_comp.v`), `thin_ptr_aligned_gfield` (a field of an aligned struct of a valid layout:
  the head fields of a struct with a trait-object tail need the validity of the layout, which
  the valid range of the struct gives), `syn_align_slice_or`, `thin_ptr_aligned_slice_shift`,
  `pctx_ptrs_aligned` (path alignment of an owned path from an aligned root at a valid range),
  `pctx_vptrs_aligned`.
- `place_pshr.v`: `ptr_sgrd` also records the valid range of the referent
  (`ptr_valid_range l' (syn_vbsize z)`); `pctx_ralign`; `shr_pctx_view` takes the alignment
  of the root (`pctx_ralign K l`: none below a pointer step) and gives that of the hole;
  `wp_pshr_hole`, `wp_pshr_open_root_gen`, `wp_pshr_open_root(_thin)`, `wp_pshr_open` give the
  alignment of the hole in their pure facts; `wp_pshr_open_val` gives `vptr_ok` of the
  referent; `pctx_sguards_aligned` (path alignment from the guards).
- `place_share_comp.v`: `pctx_vbptrs_aligned`, `tstruct_vtable_invalid`, `vptr_ok_fat` (a tail
  path keeps `vptr_ok`; a trait-object hole is the root), `pctx_ptrs_ltail_vptr`,
  `pctx_vbptrs_ltail_vptr`; the two compound shares take the alignment from
  `pctx_vbptrs_aligned`.
- `place_fat.v`: `vptr_ok_rtail`; the nine sites (tail paths below a shared reference:
  `vptr_ok_nodyn`/`pctx_fat_aligned`, `vptr_ok_rtail`; the pointee of a box: the `vptr_ok` of
  the sharing of the box; blocked holes: `pctx_vbptrs_aligned`, `pctx_vbptrs_uend_vptr`,
  `pctx_vbptrs_ltail_vptr`).
- `place_share.v`: the sites below a shared reference take the alignment from
  `wp_pshr_open(_root_gen)`; `wp_view_sacc` takes the alignment of the root and gives that of
  the hole (from `pctx_sguards_aligned` or `shr_pctx_view`); the resolved roots give it from
  `vptr_ok` of their nodes.

Frontier at the end of the third session (work-in-progress patch
`minirust-fixes-3-wip-stage1d.patch` in the scratch directory; nothing committed): checked
with `coq-goals` or built: `pctx_acc.v`, `place_pshr.v`, `place_res_view.v`, `dyn_rules.v`
(`vtable_impl_vptr_ok`; the unsizings to `dyn`, the calls through `&dyn`/`&mut dyn` take the
alignment of the concrete value from the value-dependent alignment of the trait object),
`place_res_rslv.v`, `place_sum_any.v`, `view_discr.v`; edited, not yet built:
`place_raw.v`, `slice_own_place.v` (second lemma), `place_share.v`, `place_share_comp.v`,
`place_fat.v`; failing: `place_res_ops.v` line ~1391 (`view_pctx_acc`, the `ptr_sgrd` of
the `view_own`/`view_uniq` steps) and `place_forget.v` line 245 (not looked at).

Open problem (`view_pctx_acc`): `ptr_sgrd` now records `ptr_valid_range l' (syn_vbsize z)` of
the value `z` of the referent (needed by `pctx_sguards_aligned` for the validity of the
layouts of the structs below the pointer, `thin_ptr_aligned_gfield`). `shr_pctx_view` has it (the
`ty_vvalid` of the sharing of the pointer), but the view nodes of `view_pctx_acc` record the
range of the refinement of the referent (`oroot_ok`/`ty_vvalid` at
`prfn_wit (pctx_rfn K x.2 …)`), which is that of `x.2` only with
`prfn_pmeta r = syn_pmeta (pctx_get K x)` (`pctx_rfn_vbsize`), not a hypothesis of
`view_pctx_acc`. Candidates: (1) add that hypothesis to `view_pctx_acc` (its callers in
`wp_view_sacc` have `lty_rfn` refinements, `lty_rfn_pmeta`); (2) record in `ptr_sgrd` the range
at the metadata `pm` (`syn_msize 𝔄' pm`) and state `pctx_sguards_aligned` with ranges at
metadata; (3) drop the range from `ptr_sgrd` and take, in `wp_view_sacc` (sized holes below
no shared reference), the alignment from `pctx_ptrs_aligned` of the owned path instead.

On the user decision (b): the nodes at these sites do not all record their alignment (a
shared-blocked leaf records it only inside its guard; array, slice and concatenation nodes and
the type-level shared views do not record it), so every site uses the path lemmas (a); a node
lemma (b) would only duplicate them where it applies (struct, enum, union and pointer nodes).

Typical fixes: one more conjunct in destruct patterns of the edited nodes, frames and types
(`Vp` spatial when a later `iFrame` must pick it up, `#Vp` when it is needed in several
subgoals); `iFrame "… Vp"`; `vptr_ok_pmeta`/`vptr_ok_pmeta_wand` when the value changes at the
same metadata; `vptr_ok_zst` for zero-sized referents; `vptr_ok_Sized` for sized referents.

Fourth session (2026-12-18): stage 1 finished.
- `view_pctx_acc_gen`, `view_pctx_acc` and `view_pctx_no_opened` (`place_res_ops.v`) take the
  hypothesis `prfn_pmeta r = syn_pmeta (pctx_get K x)` (user decision, candidate 1 of the open
  problem above); the `ptr_sgrd` of the `view_own`/`view_uniq` steps takes the range of the
  referent from `pctx_rfn_vbsize`. The callers discharge it with `prfn_pmeta_syn_sized` (sized
  holes), `prfn_pmeta_inl` (shared and blocked leaves at `PlaceIn`/`PlaceGhost` of
  `pctx_get`) or `lty_rfn_pmeta` (`OfTy`/`SumAnyLty` leaves). The second closer still has its
  own (now redundant) copy of the hypothesis; it can be dropped (one external caller,
  `place_res_ops.v`, the unblock of a unique borrow).
- New (`place_share_comp.v`): `pctx_hfat_ltail` (below no shared reference and no whole
  referent of a unique borrow, a hole at a fat position from the last pointer is at a fat
  position of the root or on a tail path), `pctx_cfat_falign`, `pctx_vbptrs_falign_vptr`
  (the hole of a `pctx_falign` position has `vptr_ok`: `pctx_vbptrs_uend_vptr` or
  `pctx_vbptrs_ltail_vptr`), used by the fat compound shares (`type_share_vplace_noshr_tcomp`,
  `type_share_vplace_noshr_shrblk_fcpd`); the slice compound share takes it from
  `vptr_ok_slice`. `shr_bor_own_vintro` (`place_root.v`) takes `vptr_ok l x`.
- Fixed: `place_res_ops.v`, `place_forget.v`, `place_forget_gen.v`, `uniq_drop.v`,
  `place_read.v`, `place_res_case.v`, `place_share.v`, `slice_uniq_place.v`, `drop_box.v`,
  `place_root.v`, `place_share_comp.v`, `place_fat.v`.
- Pitfall: `rewrite vptr_ok_Sized` (or `vptr_ok_sized`, `vptr_ok_nodyn`) without arguments
  rewrites the first `vptr_ok` it finds, which can be a hypothesis of the proof-mode context;
  give the location (`rewrite (vptr_ok_sized l x)`) or use `iEval (rewrite vptr_ok_Sized)`.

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
  in `heap_freeable_rel` that makes the liveness of `[l, l + offset)` cheap for the readers.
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
  witness `thin_ptr_in_alloc l` (the location is in its allocation), so that every discriminant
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
  theirs; since `pe_ptr (PEField offset MKThin q) = pe_addr q +ₗ offset`, the two programs need a
  flag "check the last dereference" (`pe_addr`: true, `pe_ptr`: false at the top, true for
  the inner places that are loaded), and `pe_wp` the same flag for the obligation.

Proofs (B5): `pe_wp` at `PEDeref k (Some ls) q` (with the flag) must show
`thin_ptr_aligned l al` for the referent `l` and, for `ls_dyn ls`, own the vtable points-to
(`AlignOfOp LSDyn` reads the vtable, `wp_vtable_align`). The invariants of the place pointer
steps (`pctx_ptrs`, `pctx_bptrs`, `pctx_vbptrs`, the guards of `place_pshr.v`) give today:
- `POwn`: the alignment only for an unsized pointee (`oroot_ok`); the vtable only inside
  `▷^m oroot_fr` (not in `pctx_ptrs`);
- `PUniq`: the alignment only if the referent is not the hole (`pctx_holeb K = false →
  thin_ptr_aligned …`, from the compound facts `cpd_meta`); no vtable;
- `PShr`, `PResUniq`: neither.
The alignment of the referent of `&shr`, `&uniq` is only in its guarded bytes
(`vbytes_grd`, `vbytes_shr`, inside `uniq_body`), and the vtables of a `&dyn`/`&mut dyn`
referent only in the referent's ownership (`syn_vtables` of a pointer is empty). So B5 needs a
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
  `st_align !! l.1 = Some (Z.to_nat a)` (replacing `thin_ptr_aligned l a`).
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
  `BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))`.
- `lang/lifting.v`: `heap_ctx_offset_inb` (from `thin_ptr_in_alloc l` and non-empty bytes at
  `l +ₗ offset`), `wp_offset_inb_bytes`, `wp_offset_inb_guarded` (one opening of the guard).
- `lang/proofmode.v`: the generic readers take the loads at the in-bounds offset;
  `discr_reads_pos` (`discr_reads_pos_enum` from `mty_wf`); `wp_load_na_inb`,
  `wp_load_na_inb_guarded` (`£(3 * d)`: the offset step and the guarded load);
  `wp_get_discr` gets the premise `thin_ptr_in_alloc l`, `wp_get_discr_guarded` the premise
  `thin_ptr_in_alloc l` and `£(3 * dg * n)`, `wp_get_discr_frozen` `thin_ptr_in_alloc l`;
  `wp_discr_expr_frozen` takes `discr_reads_pos d` and its accessor gives `thin_ptr_in_alloc l`
  for a read of positive size; it pays the offset step with a second
  `wp_persistent_time_receipt`. `lang/minirust_tests.v`: the witness from the points-to.
- Backends (`typing/bytes_backend.v`): a byte at a backend `γ :: bk` and a stored slot
  (`bkslot … (Some n)`) carry `thin_ptr_in_alloc` of their location, so that every byte gives the
  witness at every backend (`bkb_in_alloc`, `bkfbytes_in_alloc`); this is needed because the
  rest of an enum at a backend is made from the bytes of the whole enum by an equivalence
  (`bkfrz_sum`, `ofty_sum_bown`), without a step.
- The rest of an enum (`enum_rest_at`, `enum_rest_atb`, `enum_rest`) carries
  `enum_wit EL 𝔅l l := ⌜enum_size EL 𝔅l ≠ 0⌝ → thin_ptr_in_alloc l` (`typing/bytes_exact.v`:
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
`thin_ptr_in_alloc l := ∃ a z, l.1 ↪□ (a, z) ∗ ⌜z ≤ l.2⌝` (persistent, `thin_ptr_in_alloc_shift`);
`heap_ctx_offset_alive` (from `thin_ptr_in_alloc l` and a byte at `l +ₗ n`, `0 ≤ n`, the bytes of
`[l, l + n]` are live: the premise of the step of `OffsetInbOp`). `heap_alloc_bytes` makes the
entry `(al, l.2)`.

Step 2 done (commit "GetDiscr step 2"): `l ↦b bs := heap_mapsto_stw (RSt 0) l bs`, where
`heap_mapsto_stw st l bs := heap_mapsto_st_vec st l bs ∗ heap_wit l bs` and `heap_wit l bs` is
`thin_ptr_in_alloc l` for `bs ≠ []` (`heap_wit_app`, `heap_wit_length`, `heap_wit_shift`); the
read/write protocols of `bytes_ctx` (`bytes_ctx_read_begin`/`_end`, `_write_begin`/`_end`,
`_lookup_1`) work on `heap_mapsto_stw`, so the intermediate states keep the witness;
`heap_mapsto_bytes_stw` (renamed from `heap_mapsto_bytes_st_vec`),
`heap_mapsto_bytes_in_alloc`; `heap_alloc_bytes` makes the witness from the new entry of the
allocation map. Cells: `gfb l (inl _) := thin_ptr_in_alloc l` (`typing/gcont.v`;
`gfbytes_cells` now needs `cs ≠ []` and gives `thin_ptr_in_alloc l`, `gfbytes_in_alloc`,
`gfb_in_alloc`); `gcell_wit m l` (the witness for a cell of nonzero size) is an argument of
`gcont_cell` and a result of `gcont_cell_inv`, `gcont_wit` (`typing/gmb_cells.v`);
`vbytes_own_pcell_gca` is `vbytes_own ∗-∗ gmb_a γ l ∗ thin_ptr_in_alloc l` (`typing/pcell.v`). No
printed statement changed.

### Zero-sized reads (decided 2026-12-17: option (a))

VerusBelt's `IntType` allows `int_size it = 0`, and the well-formedness of a discriminator
(`discr_uniform_pbb`, printed) only requires `offset + int_size it ≤ sz` for each read; a tagger
entry may also be zero-sized (`tagger_wf` with `int_in_range` at modulus 1). MiniRust has no
such reads: `IntType::check_wf` requires a power-of-two size (at least one byte,
`spec/lang/well-formed.md`). For a zero-sized read at `offset > 0`, the step of
`BinOp OffsetInbOp #l #offset` needs `[l, l + offset)` live, but the reader may own no live byte at
or after `l + offset - 1`: e.g. an enum whose bytes before `offset` are all cell bytes (only a
witness, no liveness) or a blocked payload (the rest readers). With a read of positive size
the read byte at `l + offset` is a plain byte held by the reader, so `thin_ptr_in_alloc l` and
`heap_ctx_offset_alive` give the liveness, for every reader. Options:
- (a) language fix: `0 < int_size it` for every read of a discriminator in
  `discr_uniform_pbb` (MiniRust's `IntType` well-formedness; printed definition change, no
  typing rule change expected: `enum_lay` falls back to the tagged layout, whose tag has a
  positive size).
- (b) program variant: `discr_expr` loads a zero-sized read at `l +ₗ offset` without the
  in-bounds check (a deviation only for integer types MiniRust rejects).
Then the remaining steps (plan below) are mechanical: `discr_expr` at `OffsetInbOp`,
`wp_offset_inb` with `heap_ctx_offset_alive`, the generic readers of `lang/proofmode.v` with
the loads at `OffsetInbOp` and a premise `thin_ptr_in_alloc l` (for a non-empty enum) on
`wp_get_discr`/`wp_get_discr_guarded` (the frozen readers can pay the extra step with a second
use of the time receipt, `wp_persistent_time_receipt`), and `enum_rest_at`/`enum_rest_atb`
carrying the witness.

- `lang/heap.v`: a persistent ghost map `heap_base_name : block → Z` (the base address of
  each allocation), its authority in `heap_ctx` next to that of `heap_align_name`, keyed by
  the existential of `heap_ctx` (the freeable map and the base map together, so that the
  rebuilds of `heap_ctx` in `lang/lifting.v` are unchanged), with the pure invariant: every
  live byte of a block is at or after its base, and if a block has a live byte its base byte
  is live (with the contiguity `mem_blocks_ok`, a live byte at `l + offset` then makes
  `[base, l + offset]` live). `thin_ptr_in_alloc l := ∃ z, l.1 ↪□ z ∗ ⌜z ≤ l.2⌝` (persistent, and
  monotone: `thin_ptr_in_alloc l → 0 ≤ i → thin_ptr_in_alloc (l +ₗ i)`). `l ↦b bs` becomes the bytes
  plus `thin_ptr_in_alloc l` when `bs ≠ []` (the split/combine laws keep it by monotonicity);
  `heap_alloc_bytes` makes the base entry.
- `lang/lang.v`: `discr_expr` loads each branch at `BinOp OffsetInbOp #l #offset`
  (language fix, approved in the first round).
- `lang/lifting.v`: `wp_offset_inb` (the step of `OffsetInbOp` from `thin_ptr_in_alloc l` and a
  byte at `l + offset`), owned and guarded variants of the load at an in-bounds offset.
- `lang/proofmode.v`: the generic readers (`wp_discr_expr_gen`, `_rel`, `_frozen`, …) take
  the loads at `OffsetInbOp`; `wp_get_discr`, `wp_get_discr_guarded` get `thin_ptr_in_alloc l`
  (and the guarded one one more opening per read). Callers: `typing/bytes_layout.v`,
  `place_sum.v`, `place_sum_any.v`, `place_res_case.v`, `view_discr.v`,
  `lang/minirust_tests.v`.
- Fancy bytes: `gfb l (inl _) := thin_ptr_in_alloc l` (`typing/gcont.v`), so that the bytes of
  an enum give `thin_ptr_in_alloc l` whatever its first byte; `enum_rest_at`/`enum_rest_atb`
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
built from the bytes of the enum shows that `[l, l + offset)` is live; the persistent witness
`thin_ptr_in_alloc l` would have to come from elsewhere for these readers too. Also, a witness can
only be read from `heap_ctx` (the state interpretation), i.e. inside a step, while
`enum_rest_at` is made by ghost updates (place unfolding), so (i) needs the witness to be
carried by the points-to itself or by the resources it is made from.

Possible ways forward (design decision needed):
- (i') carry the witness in the heap points-to: `l ↦b [b]` also gives `thin_ptr_in_alloc l`
  (made at `Alloc`, kept by the split/combine laws of `lang/heap.v`), and give the fancy byte
  of a cell a witness too (`gfb l (inl _) := thin_ptr_in_alloc l`, made where a cell is created
  from plain bytes, `PCellFromOwn`, and kept by the fancy-bytes laws); then every reader of a
  non-empty enum has the witness for `l`, and `enum_rest_at` carries it. Larger than (i):
  `lang/heap.v` and the fancy-bytes layer (`gcont.v`, `bytes_*`), no printed statement change
  expected.
- (ii) or (iii) of the list below.

The step `OffsetInbOp #l #offset` needs `[l, l + offset)` live when the branch is read. With the
contiguity of blocks (`mem_blocks_ok`), a reader needs a live byte at an address `≤ l` of the
block of `l` besides the bytes it reads. The owned and frozen readers have all the bytes of
the enum (`wp_get_discr_fbytes`, `wp_get_discr_bkfbytes`, `wp_discr_expr_fbytes_frozen`,
`wp_get_discr_frz`, the shared views), so they are fine. The **rest readers** are not:
`wp_get_discr_rest` (`typing/place_sum_any.v`), `wp_discr_expr_rest_grd`
(`typing/place_res_case.v`) and `wp_discr_expr_rest_view` (`typing/view_discr.v`) own (through
a guard) only the bytes `b1` before the payload and `b2` after it, and `discr_rest` (printed,
premise of `sumany_discr`, `type_case_vplace_res_view_sumany`, …) allows a read after the
payload. If the payload is at offset 0 (`enum_offset EL 𝔄l j = 0`, so `b1 = []`), not empty, and
blocked (a borrowed payload owns no bytes), no resource shows that the byte at `l` is live, so
the offset step cannot be proved (it is live, but the bytes are with the lender). Options:

- (i) a persistent allocation witness: extend the record of B2 to the range of each allocation
  (`st_align` becomes `(base, size, align)`), with the invariant that a block is live on
  exactly its range or not at all; from any live byte at `l` one gets a persistent
  `thin_ptr_in_alloc l` (`l` is at or after the base of its allocation), which `enum_rest_at` /
  `enum_rest_atb` carry (they are made from the bytes of a whole enum, where the byte at `l`
  is owned when the enum is not zero-sized). Then a read of `b2` plus the witness gives the
  liveness of `[l, l + offset)`. No printed statement changes; the work is in the 13 files that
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
second half is the contiguity invariant for GetDiscr), `heap_ctx_ptr_valid`; `wp_eq_thin_ptr` gets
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
`BinOp OffsetInbOp #l #offset` in `discr_expr`, so that only the branches on the path are checked.
The step of `OffsetInbOp` needs `signed_deref (thin_ptr_alive σ) l offset`, i.e. the bytes `[l, l+offset)`
live at that step. Every reader of a discriminant must then show it: `wp_get_discr`,
`wp_get_discr_guarded`, `wp_discr_expr_frozen` (`lang/proofmode.v`), the readers of
`typing/bytes_layout.v`, `place_sum.v`, `place_sum_any.v`, `ltype.v`, `place_pshr.v` (shared
views) and `place_deep.v`/`place_res.v`. The owned readers have the bytes; the guarded and
frozen ones must open their guard for the extra atomic step. A cheaper argument for all of them:
add the contiguity of blocks to `heap_freeable_rel` (the freeable map of a block is
`inter a n`, true since only `AllocS`/`FreeS` change it); then `l` and `l + offset` live imply
`[l, l + offset]` live, and each reader needs only the byte at `l` besides the read bytes. Printed
statements: `discr_expr` (language-semantics fix); no typing rule changes expected.

### B4: wrapping in `BinOpOffset`

`BinOpOffset` returning `(l.1, int_wrap usize (l.2 + z))` changes `pure_offset`, which every
field and slice projection uses (`pe_wp` of `typing/place_expr.v`, `PEField`: the continuation
receives `l +ₗ offset`; about 130 uses of `pe_wp` in `pctx_acc.v`, `place_pshr.v`, `pctx_tree.v`,
`place_fat.v`, …, plus `place_resolve.v`, `lpath.v`, `slice.v`). Each would need the validity of
`l +ₗ offset` (`0 ≤ l.2 + offset < 2^64`) to rewrite the wrapped address back. Alternative (also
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
- New definitions: `int_overflow_layout`; `storage_live`, `storage_dead` (translation section).

New natural premises from approved fixes:
- `type_new_bytes_instr` (and `type_new_bytes`): `int_in_range isize n`.
- `spawn_type`: `int_in_range isize (Z.of_nat (mty_align (syn_mty 𝔅) + mty_size (syn_mty 𝔅)))`
  (the allocation of the join handle).
- `type_int_overflow_instr`: the layout parameter `Ls` is replaced by `int_overflow_layout it` (a
  specialization required by the fix of the result type).

New rules: `type_storage_live_instr`, `type_storage_dead_instr`; example
`lrust.typing.examples.storage.local_int_type`.

Part 2 (branch `minirust-fixes-2`, regenerated at the closing; final statement diff of
`design_docs/interface.md` vs `origin/main`, locations and line links ignored):
- `head_step`, `AllocS`: the new state records the alignment of the block,
  `<[l.1 := Z.to_nat a]> σ.(st_align)` — language fix (approved, B2).
- `head_step`, `FreeS`: `thin_ptr_aligned l (Z.to_nat a)` replaced by
  `σ.(st_align) !! l.1 = Some (Z.to_nat a)`, and its comment — language fix (approved, B2).
- `head_step`, the other steps that build a `State` (lock, unlock, the `Load`/`Store`/memcpy
  steps, CAS, `FnAlloc`, `VtableAlloc`): the new field `σ.(st_align)` passed through — language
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
- `discr_expr`: each branch loads at `BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))`
  instead of `l +ₗ offset` — approved program change (GetDiscr).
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

Part 3 (branch `minirust-fixes-3`, regenerated at the closing; final statement diff of
`design_docs/interface.md` vs `origin/main`, locations, line links and the status block
ignored; 86 changed entries, 16 new entries, no removed entries):
- `bin_op`: new constructor `AlignedOp`; `bin_op_eval`: new case `BinOpAligned l a`,
  `bin_op_eval σ AlignedOp (VPtr l) (VInt a) (VBool (bool_decide (a | l.2)))` (MiniRust's
  `is_aligned`) — language fix (approved, B5, fourth round of 2026-12-18).
- `place_expr`: `PELocal e` is an evaluated place (the pair `[ptr; aligned]`); new value root
  `PEVal e`; `PEDeref k ols p` with the layout `ols : option lay_strategy` of the referent
  (`None` for the root of a place at an address) — language fix (approved, B5; third round of
  2026-12-19, decision 3).
- `pe_addr` (now `pe_check (pe_place_a p)`, the checked address), `pe_ptr` (now
  `Proj 0 (pe_place_p p)`, address-of ignores `aligned`), `pe_kind` (the new constructor and
  argument), `pe_load` (`PEVal` instead of `PELocal`) — approved definition change (B5).
- New entries `pe_place_a`, `pe_place_p` (the evaluation of a place to `[ptr; aligned]`),
  `pe_aligned`, `pe_align` (the flag at a dereference: static for sized types and slices,
  `AlignOfOp` of the metadata otherwise), `PEAt` (`PEDeref MKThin None (PELocal e)`), `PEPtr`
  (`PEDeref (syn_kind 𝔄) (Some (lm_strategy (syn_meta 𝔄)))`), and the notations
  `pe_deref_a`, `pe_deref_p`, `pe_then`, `pe_check` — approved definition change (B5; their
  definitions).
- `px_cnt`, `px_expr`: a `VariableLength p` index uses the path expression `p` itself (no
  `eval_path`) — approved definition change (fourth round of 2026-12-19, C (i)).
- `lty_wknode` (the well-formedness `lty_wf` of the nodes), `ConcatLty`: new conjunct
  `px_closed px`; new entry `px_closed` — approved definition change (strengthening of
  `lty_wf`, decision of 2026-12-20).
- `pctx`: `POwn n K` replaced by `GPOwn (b : bool) n K`, with the new entries `POwn n K`
  (`b = false`, a box, checked) and `PLocal n K` (`b = true`, the allocation of a local,
  MiniRust's `Local`, unchecked); `pctx_place` maps `GPOwn b` to `PEDeref (syn_kind 𝔄') None`
  for `b = true` and to the checked `PEPtr 𝔄'` otherwise, and the reference steps to
  `PEPtr` — approved definition change (third round of 2026-12-19, option (a); B. of the
  fourth round).
- The functions over `pctx` with the `GPOwn _ _ K` pattern instead of `POwn _ K` (no change of
  meaning): `pctx_stail`, `pctx_sbox`, `pctx_lown`, `pctx_plug`, `pctx_get`, `pctx_in_region`,
  `pctx_hole_offset`, `pctx_bset`, `pctx_bget`, `pctx_fopen`, `pctx_blft`, `pctx_slft`,
  `pctx_lft'`, `pctx_rleaf`, `pctx_hnsl`, `PctxVRoot`, `pctx_no_sum`, `pctx_no_shr`,
  `pctx_owned`, `pctx_xseen` (also its description), `pctx_vsleaf`, `pctx_sleaf`, `pctx_hfat`,
  `pctx_hinv`, `pctx_ltail`, `pctx_gmovable`, `pctx_feq`, `pctx_meq`, `pctx_agree`,
  `pctx_dlev`, `pctx_root`, `pctx_swf`, `pctx_uexcl`, `pctx_ulfts`, `pctx_vlft`, `pctx_hasptr`,
  `pctx_gpos`, `pctx_thin_ptr`, `pctx_path`, `pctx_set`, `pctx_app`, `pctx_vpath`, `pctx_in`,
  `pctx_mode`, `pctx_uend`, `pctx_gopen`, `pctx_gukpos`, `pctx_reset`, `pctx_retype` —
  approved definition change (the constructor of the local step).
- `pctx_vexpr`, `pctx_vptr`, `proj_place`: rooted at `PEVal e` instead of `PELocal e` —
  approved definition change (B5).
- `lty_esized`: description only (no statement change).
- `type_read_place_instr`, `type_move_place_instr`, `type_memcpy_copy_place_instr`,
  `type_memcpy_move_place_instr`, `type_read_proj_instr`, `type_read_proj_ushrblk_instr`,
  `type_read_proj_ushrblk_exact_instr`: new premise `lctx_lft_alive E L (ty_lft ty)` —
  approved premise (B1 (b)).
- `type_dflag_read_instr`, `type_dflag_write_instr`, `type_if_dflag`, `type_if_dflag_known`,
  `type_if_maybe_moved`: the flag local at `PLocal 1` instead of `POwn 1` — approved program
  change (fourth round of 2026-12-19, A).
- `type_case_oplace_res_view`, `type_case_oplace_res_view_sumany`: `PLocal n` instead of
  `POwn n` (program, lifetime premise, postcondition) — approved program change (A).
- `type_case_vplace_pshr`: program `pctx_vexpr (pctx_app K (PShr κ K2)) p` instead of
  `pctx_expr K2 (Load Na1Ord MPtr (pctx_vexpr K p))` (the dereference of the shared
  reference checked) — approved program change (B5).
- `type_borrow_droppable_place_instr`, `type_borrow_droppable_box_instr`: the flag as a
  parameter, `GPOwn b n K` instead of `POwn n K` — approved program change (A); a
  generalization (the old statement is the case `b = false`).
- `edrop`: the pointer step at `PEPtr 𝔅 r`, the flag read at `pe_addr (PEAt f)`;
  `elaborated_drop`: root `PEDeref (syn_kind 𝔄) None (PEVal p)`; `drop_box_glue_fn`:
  `&ᵘ (pe_ptr ((PEVal "bx") .*{𝔄}))` instead of `&ᵘ "bx"` — approved program change (B5,
  A).
- Section "Translation to MiniRust": the locals rooted at the local step `PLocal` (the
  unchecked dereference), the paragraph on places and accesses (`aligned`, `pe_check`, index
  places) and the paragraph "Calls" — approved (B5, stage 5).
- New rules: `type_arg_local`, `type_letcall_place` (stage 5, calling convention); new entry
  `pctx_pclosed` (a definition used by `type_letcall_place`).

Weakenings: none (the new premises are the approved B1 (b) premises; every other statement
change is a program or definition change of the approved fixes).

## Checks (closing)

Part 3 (`minirust-fixes-3`, 2026-12-20, at `3978a2e5` plus the closing commit; stages 1, 2,
3 and 5, stage 4 on a follow-up branch): `origin/main` had not moved (`87a37cbd`, already
merged). `make clean && make -j16`: clean; `make -j16 vos`, `make -j16 vok`: clean (nothing
left to do after the full `.vo` build); `make interface` with `MINIRUST_SRC`: no warnings;
`make interface-axioms`: only `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (293 theorems); `tools/unused_items.py`: 0 items;
`tools/interface/closure_check.py`: 0 missing; no private paths.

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
