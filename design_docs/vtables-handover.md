# Trait objects and vtables: handover

Branch `vtables` (from `main` efaaa3d1). Design: `vtables.md` (refreshed 2026-12-13; §2.1 lists
the changes of the refresh, §13 the staged plan). This file records the state of each stage
and the next steps, so that the work can be continued from a clean commit.

## Status per stage

| stage | status |
|---|---|
| 0 refresh of `vtables.md` | done (commit "vtables.md: refresh against main …") |
| 1 language | done (commit "vtables stage 1: …"; full `make -j16` green) |
| 2 syntactic type | done (commit "vtables stage 2: …"; full `make -j16` green) |
| 3 semantic type | done (commit "vtables stage 3: …"; full `make -j16` green); `dyn_subtype` moved to D8 (`vtables.md` §11) |
| 4 `&shr` / `Box` rules | done: parts 1-5 (part 5: the fat roots, "Fat roots (stage 4, part 5)"; full `make -j16` green) |
| 6 examples, docs | in part: `typing/examples/dyn.v` (with `boxed_area`, the method call through a `Box<dyn>`, and `boxed_mut`, `&mut *b` for `b: Box<dyn>`; `sum2` in the branch `vtables-followups`), manifest entries, `minirust-ops.md` rows (see "Stage 6 (part 1)") |
| 5 `&mut dyn` calls | done in the branch `vtables-followups` (decision (A), user 2026-12-15, `vtables.md` §11; "Stage 5: what it contains") |
| dyn tails | not in this branch (user, 2026-12-15, `vtables.md` §11): the stage-2 restriction stays; branch `dyn-tails` with value-dependent tail offsets (option (a) below), state and updated plan in `dyn-tails-handover.md` |
| D8 `&mut T → &mut dyn` | postponed (user, 2026-12-15, `vtables.md` §11); the pins exist (stage 4 part 2); `dyn_subtype` done (part 3) |

## Stage 1: what it contains

- `lang/minirust.v`: `PMVtable vtable m`, `MKVtable`, `pm_kind` as a match; `LMDyn` with its cases
  (`lm_align`/`lm_mty` = 1 / `never_mty 1`, `lm_kind = MKVtable`, `lm_vmty LMDyn (PMVtable _ m) =
  vtable_mty m`, `cell_meta LMDyn = uninit_meta LMDyn = LMInvalid MKVtable`, `lm_wf` true, `lm_wfb`
  false); `lm_hasdyn` (a trait object or a struct with a trait-object tail), the premise of
  `lm_vmty_align`, `lm_vmty_cell_meta`, `lm_vmty_size_uninit_meta`; `vtable_mty`, `vtable_mty_wf`;
  `pad_mty` moved before `lm_vmty`.
- `lang/minirust_ops.v`: `VtableSizeOp`, `VtableAlignOp`, `VtableMethodOp i`; `vtable`; `vtable_op_eval`,
  `vtable_op_eval_un_op`; `meta_cmp` on vtable pointers; `pm_mval (PMVtable vtable _) = VPtr vtable`;
  `ls_size_align_lm` with `lm_hasdyn lm = false`.
- `lang/fvalue.v`: `FVDyn vtable m fv` (no `frepr` case; `fv_cells` passes through,
  `fv_unlift` is `None`), `fv_top`.
- `lang/lang.v`: `fn_entry` (`FEFn` / `FEVtable`), `st_fns : gmap block (Z * fn_entry)`,
  `VtableAlloc sz al e` (+ context, subst, closedness, `expr_beq`), `vtable_lookup`, `VtableAllocS`,
  `VtableAllocOomS`, `UnOpVtableS`; `FnLoadS` on `FEFn`.
- `lang/heap.v`: `l ↦ᵛᵗ vtable`, `heap_fe_alloc`/`heap_fn_alloc`/`heap_vtable_alloc`,
  `heap_fe_lookup`/`heap_vtable_lookup`, `heap_fe_valid`/`heap_vtable_valid`, `heap_fe_addr_ne`.
- `lang/lifting.v`: `wp_vtable_alloc`, `wp_vtable_op`, `wp_vtable_size`, `wp_vtable_align`, `wp_vtable_method`.
- `lang/tactics.v`, `lang/adequacy.v`: the new expression and entry type.
- `prophecy/pbrel.v`: `ptr_val_Some` with the new case.
- `typing/`: `gcont.v` (induction patterns), `type.v` (`pm_valid (PMVtable vtable _) = ptr_valid vtable`,
  `ptr_val_vvalid`), `bytes_layout.v` (`ptr_vbytes_valid`), `uninit_lm.v` (`uninit_of`,
  `syn_pmeta_uninit_of`, `uninit_meta_vmty_decode` and `lm_valid_uninit_meta` with
  `lm_hasdyn lm = false`), `pcell.v`, `pbrel_nodes.v`, `ltype.v` (`syn_msize_vmty`,
  `ls_size_align_msize`), `place_forget_gen.v`, `uniq_drop.v` (`syn_meta_nodyn` at the
  restricted lemmas), `place_expr.v`: a place expression of kind `MKVtable` is wide like one of
  kind `MKLen` (`ptr_addr`, `pe_ptr` of a `PEField` tail, `pe_wp`: the tests `k = MKLen`
  became `k ≠ MKThin`, and the metadata of a tail field is kept for both wide kinds).
- `prophecy/syn_type.v`: `vtable_fat_mty`, `ptr_mty` / `ptr_value` / `ptr_val` cases,
  `vtable_fat_mty_wf`, `ptr_mty_wf`; `pm_vtable_invalid` (the metadata of the invalid types of kind
  `MKVtable`: `ulm_pmeta MKVtable`, `pcell_pmeta MKVtable`); `gtail_meta` of a trait-object tail is
  `LMInvalid MKVtable`; `lm_wfb_nodyn`, `gtail_meta_nodyn`, `syn_meta_nodyn` (no syntactic type
  has `LMDyn` yet), `syn_pmeta_vtable`.

`syn_meta_nodyn` and `syn_pmeta_vtable` hold only until `dynₛ` exists: stage 2 replaces their uses
(`syn_vmty_align`, `ty_vmty_align`, `syn_meta_tstruct`, `syn_vmty_tstruct`,
`syn_pmeta_uninit_of`, `cell_id_pmeta`, `pbrel_nodes.v`) by the value-dependent alignment and
by premises on internal lemmas, as planned in `vtables.md` §5, §13.

## Findings of stage 1 (recorded in `vtables.md` §2.1, §4, §5)

- A transparent `frepr` case for `FVDyn` makes fancy values non-canonical (the statements of
  `fv_nocells_lift`, `frepr_never`, `syn_fval_nocells_lift` and their callers only hold up to
  the removal of tags at every depth). So `FVDyn` has no byte representation; the pointee-level
  byte predicates will use `fv_top` (stage 2).
- `syn_ulm` (uninitialized memory of the layout of any type) and `syn_wlm` (a cell of any
  type) are total: for `LMDyn` they are invalid types (`LMInvalid MKVtable`) with the metadata
  `pm_vtable_invalid`. When `dynₛ` exists, `syn_pmeta_uninit_of` (used by the printed rule
  `type_forget_oplace_uninit_gen_instr`) fails for a trait object; it is not reached before
  trait objects are owned places (stage 4), which then needs either an uninitialized layout of
  a trait object with the metadata as value (`ulm_car MKVtable = thin_ptr * mty`, and a tagged fancy
  value), or the exclusion of trait objects from that rule (an extra premise of a printed rule:
  to be approved).

## Stage 1: the place and typing sites

- A struct tail of either wide kind keeps the metadata of the struct: `pctx_mflag`, the field
  steps of `pctx_field_pm`, `deref_actx` / `field_pctx` and the tests of `pctx_acc.v`,
  `pctx_tree.v`, `place_pshr.v` are by `≠ MKThin` (as `place_expr.v`).
- `ptr_value_inj` gives the address only (the ghost MiniRust type of `PMVtable` is not part of the
  value).
- The lemmas restricted to `lm_hasdyn lm = false` (`lm_vmty_align`, `lm_vmty_cell_meta`,
  `lm_vmty_size_uninit_meta`, `ls_size_align_lm`) are used at syntactic types through
  `syn_meta_nodyn`, or at `wf_ulm` through `lm_hasdyn_uninit_meta`.
- Language tests: `lang/minirust_tests.v`, section `vtable_tests` and the stuck lookups after it.

## Stage 2: what it contains

Decisions (user, 2026-12-14, recorded in `vtables.md` §11): forget of a `Box<dyn>` place (a)
and `PCell<dyn>` supported (B); no printed typing rule gets a premise excluding trait
objects.

- `lang/minirust.v`: `LMDyn (u : bool)` (`u`: uninitialized memory of the layout of a trait
  object, `uninit_meta (LMDyn _) = LMDyn true`, MiniRust type `pad_mty (vtable_mty m)`);
  `cell_meta (LMDyn u) = LMDyn u` and `lm_wfb (LMDyn _) = true` (`PCell<dyn>`); `lm_wf` of a
  struct with a tail requires a tail that is unsized and not a trait object
  (`lm_sized tm || lm_hasdyn tm = false`), so no well-formed metadata (also of `uninit_lmₛ`,
  `pcellₛ`) has a trait-object tail; `lm_vmty_cell_meta`, `lm_vmty_size_uninit_meta`,
  `lm_valid_uninit_meta`, `uninit_meta_vmty_decode` without premise; `lm_vmty_align` and
  `ls_size_align_lm` keep `lm_hasdyn lm = false`; `Countable` instances for `IntType`, `discr`,
  `mty` (through `gen_tree`).
- `lang/fvalue.v`: `fv_tag`, `fv_top` lemmas, `fv_nodyn`.
- `prophecy/syn_type.v`: `dynₛ 𝔐` everywhere; the value is
  `(thin_ptr * mty) * FValue * (nat * nat) * ~~𝔐` (metadata, concrete fancy value, depth of the
  concrete ownership, model; `vtables.md` §11 findings); `ulm_car MKVtable = thin_ptr * mty`;
  `pcell_key g : nat * (thin_ptr * mty)` (decoded from the id), `pcell_slice_len`, `pcell_vtable`,
  `pcell_key_fresh`, `pcell_pmeta MKVtable` from `pcell_vtable`; `syn_kind_nodyn`, `syn_sized_nodyn`,
  `lm_kind_vtable_invalid`, `syn_fval_top_valid`, `syn_meta_hasdyn`, `tstruct_valid_nodyn`,
  `ulm_fval_lift`; `syn_meta_tstruct`, `syn_vmty_tstruct`, `syn_vmty_align` with
  `lm_hasdyn (syn_meta 𝔗) = false`.
- `typing/own.v`: `vbytes_own` / `vbytes_frz` at `fv_top` and at the value-dependent
  alignment; `*_nodyn` forms. `typing/type.v`: `ty_vmty_align` (premise),
  `ty_align_vmty_aligned` (the static alignment follows from the value-dependent one).
- Cells: `typing/pcell.v` (`cell_id` also records the metadata of a trait object,
  `cell_key`, `cell_id_key`; `cell_own` / `cell_shr` at `fv_top`; the PCell rules unchanged),
  `typing/gmb_cells.v` (`gcell_create` at a key), `typing/gmb_uniq.v` (`gmb_lend_uniq`: the
  instance holds `fv_top` of the fancy value; its test assumes a contents type that is not a
  trait object).
- `typing/drop_box.v`: `box_size_expr lm e` is `if: #(lm_isvt lm) then #0 else …` (a box of
  uninitialized memory of the layout of a trait object is leaked).
- `typing/unsize.v`: the class `Unsize` has the field `unsize_kind : syn_kind 𝔄' = MKLen`.
- Adapted proofs: `tstruct_ty.v`, `tstruct_fields.v`, `pbrel_nodes.v` (`pbrel_vlen_ok` includes
  the absence of a trait object), `bown_obs.v`, `bmask_plug.v`, `lpath.v`, `pctx_tree.v`,
  `place_res_view.v`, `place_share_comp.v`, `place_resolve.v`, `place_forget_gen.v`,
  `place_res_ops.v`, `place_opened.v`, `place_pshr.v`, `place_memcpy.v`, `pctx_retype.v`,
  `ltype.v` (`syn_msize` of `dynₛ`), `uniq_drop.v`, `unsize_uniq.v`, `pcell_slice.v`,
  `pcell_borrow.v`, `lty_forget.v`.

`oroot_ok` / `oroot_okm` are unchanged: trait objects become owned roots in stage 4, where
their disjunct with the value-dependent alignment is added.

## Stage 3: what it contains

`typing/dyn.v`: `recv`, `recv_synty`, `recv_arg`, `recv_view`; `method_sig` (`MSig`),
`trait_spec` (`TraitSpec`), `recv_ty`, `impl_fn` (with `impl_fn_send`), `vtable_impl` (persistent,
`vtable_impl_tid`), `vtable_ptr_ty` (plain, `Copy`, `Send`, `Sync`, resolve); `markers`; `dyn_match`,
`dyn_impl`, `dyn_wit` (with `dyn_wit_mono`, `dyn_wit_tid`); `dyn_ty` and all the laws of the
type record (`ty_share` through the borrow of the existential, `ty_share_res`,
`ty_shr_guard_proph` through the view morphism); `dyn_send`, `dyn_sync`, `dyn_resolve`; the
accessors `dyn_vtable`, `dyn_mty`, `dyn_fv`, `dyn_depth`, `dyn_model` and `dyn_pmeta`, `dyn_fval`,
`dyn_vπ`, `dyn_ty_own`, `dyn_ty_shr` (the last four are for stage 4; `unused_items.py` lists
them until then).

## Stage 4 (part 2): what it contains

Decisions of 2026-12-14 (recorded in `vtables.md` §11): D8 (a), `box_size_expr` without a
leak, `ls_size_align_msize`, dyn tails supported, D4 switched to (b).

- **D4 (b)** (`lang/minirust_ops.v`): `lay_strategy` has `LSDyn`; `ls_size_align vtl ls meta`
  takes the vtable lookup; `no_vtables`, `ls_dyn`, `ls_size_align_no_vtables`,
  `ls_size_align_nodyn`, `ls_size_align_mono`, `vtable_op_eval_mono`, `ls_dyn_strategy`;
  `un_op_eval` evaluates `SizeOfOp` / `AlignOfOp` with `no_vtables`, `vtable_op_eval` evaluates
  them with the lookup when `ls_dyn`; `lm_strategy (LMDyn _) = LSDyn`; `VtableSizeOp` /
  `VtableAlignOp` removed. `lang/lifting.v`: `wp_vtable_op` (the lookup of one vtable),
  `wp_vtable_size` / `wp_vtable_align` at `SizeOfOp LSDyn` / `AlignOfOp LSDyn`. Typing sites:
  `typing/minirust_ops.v` (the printed `type_size_of_instr` & co. state `ls_size_align
  no_vtables`), `ltype.v` (`ls_size_align_msize` for any lookup, premise kept),
  `place_resolve.v`, `drop_box.v`, `dyn.v`; tests in `lang/minirust_tests.v`.
- **The pin registry** (D8 (a)): `typing/gcont.v` has `vtpin_key`, `vtpin_arg`, `vtpinN`, the
  ghost map `vtpin_name` and the saved predicates in `gcellsGS`, `vtpin_inv` / `vtpin_ctx`;
  `gcells_ctx` is now `inv gcellsN gcells_inv ∗ vtpin_ctx` (the three openings in
  `gmb_cells.v` and the one in `place_memcpy.v` destruct it). `lang/lifting.v`:
  `wp_vtable_alloc_inv` (the allocation with a registry keyed by blocks, opened at the step).
- `typing/dyn.v`: `ty_preds` (the four predicates of a type on `vtpin_arg`), `ty_preds_eq`,
  `vtable_pin`, `vtable_pin_synty`, `vtable_pin_agree`, `vtable_pin_own`; `vtable_impl` includes the pin; the
  ownership and the resolved ownership of `dyn_ty` hold the concrete ones under a later, the
  persistent predicate the concrete one under a later; the ownership requires
  `S (S d₀) ≤ d` (its `ty_share` takes two steps with the borrow open: the later of the
  borrow and that of the ownership, before the concrete persistent predicate is available);
  `impl_fn_ptrs`, `wp_impl_fn_ptrs`, `type_vtable_alloc_instr` (allocates the pin).

Findings:
- The two-step depth of the trait-object ownership means the unsizing rules raise the depth
  by two: one step gives `⧗ (S (S d))` (`wp_cumulative_time_receipt_linear`), hence `⧖` of
  `d + S (S d)`, so this costs no extra program step.
- `&T → &dyn` needs `is_Some (ty_fval xc)` for `dyn_match`; for `&shr` it is only known
  behind the guard of the bytes. Options: a precondition `is_Some (ty.(ty_fval) a.2)` in the
  specification of `type_unsize_dyn_shr_instr` (extracted by `proph_obs_sat`), or a weaker
  `dyn_match`. Not yet decided (a new rule; the box rule has the bytes, so no such
  precondition).
- `box_size_expr` without the dyn branch needs the vtable points-to at the metadata of
  uninitialized trait-object memory: planned in the ownership of `uninit lm` (a persistent
  `vtable ↦ᵛᵗ VTable (mty_size m) (mty_align m) _` for each trait-object metadata of the value),
  to be checked against the rules that create uninitialized memory of any layout.

## Stage 4 (part 3): what it contains

`typing/dyn_rules.v` (new; the rules of `typing/dyn.v` moved there):
- `dyn_of ty vw vtable dd xc` (the value of the trait object of an impl, the concrete value owned
  at the depth `dd`), `dyn_of_match`, `dyn_vmty`, `dyn_vbytes_frz` (the bytes of a trait object
  are those of its concrete value, at a matching witness), `dyn_impl_vtable`.
- `type_align_of_val_dyn_instr` (`AlignOfOp LSDyn`).
- `type_unsize_dyn_own_instr` (`Box<T> → Box<dyn Tr + α>`, `MkTuple [p; q]` with the vtable
  pointer `q`): premises `n = ty_bsize ty`, `lctx_lft_incl E L α (ty_lft ty)`,
  `elctx_sat E L (ty_E ty)`, the markers; the depth is raised by two at the `MkTuple` step
  (`wp_cumulative_time_receipt_linear`, then `cumulative_persistent_time_receipt`).
- `type_delete_own_dyn_instr` (`delete [SizeOfOp LSDyn (MetaOp p); AlignOfOp LSDyn (MetaOp p);
  ThinPtrOp p]`): the later of the box is stripped with a credit of the `MetaOp` step, which
  gives the vtable; the bytes are forgotten (`bytes_own_forget`).
- `letcalldyn: b := p .{ i } ql in e` (notation: `let: "_p" := p in let: "_m" := VtableMethodOp i
  (MetaOp "_p") in let: "_s" := ThinPtrOp "_p" in letcallptr: b := "_m" ("_s" :: ql) in e`)
  and `type_letcall_dyn_shr`: the method of index `i` must be `MSig RShr 𝔄l 𝔅 ityl oty spec`
  (so that `spec` takes the model of the receiver without a cast); the implied bounds are those
  of the signature at `Self = dyn Tr + α` (`fp_E (FP (λ ϝ, [ϝ ⊑ₑ κ]) (&shr{κ} (dyn_ty Tr α mk)
  +:: ityl κ) (oty κ) AtomicClosed) ϝ`, as in `type_letcall_ptr`); the proof opens the sharing
  predicate (Coq-level `ℭ`, `ty`, `vw`, `xc`), steps the three `let`s (closedness and
  substitution lemmas of the notation), loads the function, weakens the external context of the
  concrete function type to the dyn-level one at the Iris level (`Weak`: `ty_E ty` and
  `κ ⊑ ty_lft ty` come from `dyn_impl`, through `κ ⊑ α`), and applies `type_letcall` at the
  concrete receiver `&shr{κ} ty`.

`typing/dyn.v`: `dyn_subtype` (D8 with the pins: `lctx_lft_incl E L β α`, markers
`mk_send mk' → mk_send mk`, `mk_sync mk' → mk_sync mk`; the way back of the ownership is at the
original witness, through `vtable_pin_synty` / `vtable_pin_agree` / `vtable_pin_own`); the unused helpers
`dyn_fval`, `dyn_ty_own`, `dyn_ty_shr` deleted (`dyn_pmeta`, `dyn_vπ` are used).

Findings of part 3:
- The depth of the concrete ownership is in the value of a trait object, and a box only knows
  it at runtime: `type_unsize_dyn_own_instr` chooses it, so its specification is
  `∀ dd, post -[(a.1, dyn_of ty vw v.1 dd a.2)]` (as the location chosen by `VtableAlloc`).
- `align_of_val` of a trait object: an alignment has no bound in `mty_wf`, so the result being
  a `usize` is a precondition of `type_align_of_val_dyn_instr` (as the premise
  `int_in_range usize al` of `type_align_of_sized_instr`). (`size_of_val` gets its bound from
  `ty_vvalid`.)
- **`box_size_expr` without the dyn branch is blocked on a design choice** (not implemented):
  the plan puts `vtable ↦ᵛᵗ VTable (mty_size m) (mty_align m) _` in the ownership of `uninit lm`
  for a trait-object metadata `PMVtable vtable m`. The printed `type_forget_oplace_uninit_gen_instr`
  creates `uninit (syn_ulm 𝔅)` from a place of any semantic type `ty : type 𝔅`, and for
  `syn_kind 𝔅 = MKVtable` the ownership of an arbitrary `ty` (not `dyn_ty`) does not give the
  vtable. Options: (a) a new law of the `type` record (the ownership of a value with a
  trait-object metadata owns its vtable; trivial for kinds other than `MKVtable`, but every
  `Program Definition` of a type gets an obligation); (b) the vtable in the ownership of the
  pointer instead of the pointee: `own_ty` and the owned place roots own `vtable ↦ᵛᵗ …` of an
  `MKVtable` metadata (`Box<T> → Box<dyn>` provides it; the destructuring of `own_ty` changes
  everywhere); (c) keep the leak of `uninit` boxes of the layout of a trait object (status quo);
  (d) a premise excluding trait objects on the forget rule (against the standing principle).
- `ls_size_align_msize`: its premise `syn_kind 𝔄 ≠ MKVtable` cannot be dropped with the same
  conclusion: for a trait object the alignment is the vtable's (`mty_align m`), not
  `syn_align (dynₛ 𝔐) = 1`, and the size and the alignment exist only at a lookup that has the
  vtable. A statement for every type changes the conclusion to the value-dependent alignment
  `mty_align (lm_vmty (syn_meta 𝔄) pm)` (equal to `syn_align 𝔄` without trait objects,
  `lm_vmty_align`) and adds a premise on the lookup for `PMVtable vtable m` (`vtl vtable = Some (VTable
  (mty_size (vtable_mty m)) (mty_align (vtable_mty m)) _)`). Not done: it is a different printed
  conclusion; the lemma is kept with its premise (the user's 2026-12-14 decision allows that).
- `&mut T → &mut dyn` (D8): `uniq_body_transform_bdep` relates the old prophecy to the new one
  by a function `fp`; the decided specification `view (fut a) = (fut b).2` is a relation, so
  the rule needs a relational variant of the transform (the old variable constrained by the
  relation) — the same kind of generalization as stage 5. Not started.
- Third option for `&T → &dyn` (finding 2 of part 2), evaluated: the rule takes the premise
  `lctx_lft_alive E L κ` (natural: Rust uses a reference only while its lifetime is alive), and
  at the `MkTuple` step opens the guard of the pointee's bytes: `lctx_lft_alive` gives
  `llctx_interp L &&{↑NllftG}&&> @[κ]`, the reference's ownership at depth `S d` has
  `@[κ] &&{↑NllftG; S d + 1}&&> vbytes_frz ty l x fbs`; the `S d + 1` laters are paid with the
  credits of the step (`wp_persistent_time_receipt`: `£ (advance_credits (S d))`), and the
  pure `ty.(ty_fval) x = Some fv` is extracted before closing (L is given back). This works:
  no precondition in the specification, `dyn_match` unchanged, no extra program step. Costs:
  the premise (the rule is not usable at a lifetime that is not known to be alive, e.g. under
  a dead or unknown lifetime), and the credits of the `MkTuple` step (the depth of the
  reference is not raised: the sharing predicate of `dyn_ty` quantifies over smaller depths,
  so the depth component of the value can be fixed, e.g. `(0, 0)`, and the specification needs
  no `∀ dd`). The other two options: a precondition `is_Some (ty.(ty_fval) a.2)` costs a
  specification obligation at each use (dischargeable only from the value, since `ty_fval` is
  `syn_fval`); a weaker `dyn_match` changes the stage-3 definitions and the method-call proof
  (the concrete bytes would no longer give `bytes_frz ty`).

## Stage 4 (part 4): what it contains

User decisions of 2026-12-14 (second batch) are recorded in `vtables.md` §11.
- `type_unsize_dyn_shr_instr` (`typing/dyn_rules.v`): done as decided (premise
  `lctx_lft_alive E L κ`, guard opened at the `MkTuple` step with the credits of
  `wp_persistent_time_receipt`, `vbytes_grd_fval`; value `dyn_of ty vw vtable (0, 0) xc`); checked
  with `coq-goals`.
- The vtable law (option (a)), as implemented: `syn_vtables x` (`prophecy/syn_type.v`: the
  trait-object metadata of a value outside pointers: trait objects, uninitialized memory and
  cells of a trait-object layout, and the fields of `Π!` / `gstructₛ` values), `vtable_own`,
  `syn_vtable_own`, `pm_vtable_own` (`typing/type.v`; `vtable_own (vtable, m)` includes `mty_wf m`); the law
  `ty_gho_pers_vtable : ty_gho_pers x d g tid -∗ syn_vtable_own x` (last field of `type`),
  `ty_gho_own_vtable`, `ty_gho_res_vtable`; `st_gho_vtable` (field of `simple_type`), `pt_novts`,
  `gt_novts` (fields of `plain_type`, `ghost_type`), `syn_iso_vtables` (field of `Isoₛ`, for
  `mod_ty`); `solve_vtable_nil` for the vacuous obligations. Real proofs: `dyn_ty`, `uninit` (its
  ownership is now `syn_vtable_own x`), `pcell_ty` (its ownership has `∗ syn_vtable_own g`; PCell::new
  of any contents gets it from the contents, `syn_vtables_pmeta`, `syn_vtable_own_pmeta`),
  `fields_cons_ty`, `gstruct_of`, `mod_ty`, `fix_ty`/`Tn'`. The formulation through `syn_vtables`
  (instead of a premise `syn_kind 𝔄 = MKVtable`) makes `gstruct_of` a pass-through: a struct
  type is built from an arbitrary type of its fields (`Π!`, kind `MKThin`), whose law then
  carries the vtable of the tail.
- `box_size_expr lm e` is the plain `SizeOfOp (lm_strategy lm)` of the metadata; `lm_isvt`
  deleted; `type_delete_own_uninit_instr` reads the size of a trait-object layout from the
  vtable owned by the uninitialized memory (`wp_vtable_size`; for now `LMDyn` only: a dyn tail
  is not yet `lm_wf`).
- The vtable law and the new fields `st_gho_vtable`, `pt_novts`, `gt_novts`, `syn_iso_vtables` are
  confirmed by the user (`vtables.md` §11). Sites that produced `True` for uninitialized
  memory now show `syn_vtable_own` (discharged by `rewrite /= /syn_vtable_own /=` or
  `uninit_vtable_own_nodyn`).

## Stage 6 (part 1): what it contains

- `typing/examples/dyn.v`: the trait `Shape` with one method `area(&self) -> u32` over the
  model `u32ₛ` (the area; `vtables.md` §10 uses `(w, h)`, needed only for `scale(&mut self)`
  of stage 5), two impls on `u32t` (`sq_vw : s ↦ s * s`, and `idₛ` for `struct Len(u32)`
  represented by its field), `total` (two `type_letcall_dyn_shr`), `two` (two
  `type_vtable_alloc_instr`, two `type_unsize_dyn_shr_instr`, a call of `total`: result
  `x * x + y`) and `boxed` (`type_unsize_dyn_own_instr`, `type_delete_own_dyn_instr`). Not
  done: `sum2` and any method call through a `Box<dyn>` (needs `&*b` at a trait-object
  root, the fat roots); the `Rect` struct impl (a struct read through `&shr` works as in
  `examples/function.v`; left out for size).
- Manifest: a subsection "Trait objects" (printed `pm_vtables`, `syn_vtables`, `vtable_own`,
  `syn_vtable_own`, `recv`, `recv_arg`, `method_sig`, `trait_spec`, `markers`, `dyn_of`; the
  types `impl_fn`, `vtable_ptr_ty`, `dyn_ty`; the rules), `vtable_ptr_copy`, `vtable_ptr_send`,
  `dyn_send`, `vtable_ptr_sync`, `dyn_sync` in the instance groups, `!assumptions` lines for
  `two_type` and `boxed_type`.
- `minirust-ops.md`: the rows `VTablePointer`, `VTableMethodLookup`, `ComputeSize` /
  `ComputeAlign`, `ConstructWidePointer`, and the deviations of trait objects.

## Fat roots (stage 4, part 5): what it contains

User decision of 2026-12-14 (recorded in `vtables.md` §11): nested `Box<dyn>` places by option
(b), no restriction of `lty_mfreeb`.
- The unsized disjunct of `oroot_ok` / `oroot_okm` (printed `oroot_ok`) is for every kind other
  than `MKThin`, with the value-dependent alignment `mty_align (syn_vmty x)` (resp.
  `mty_align (lm_vmty (syn_meta 𝔄) pm)`) instead of the static `syn_align 𝔄`
  (`lm_vmty_aligned` gives the static one, `lm_vmty_aligned_nodyn` the converse without trait
  objects). The premises `syn_sized 𝔄 ∨ syn_kind 𝔄 = MKLen` of the box/place rules and
  invariants (the list of the first attempt) became `syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin`
  (weaker), as `pctx_shr_bor_ok` (ltail case), `pctx_uniq_bor_ok`, `type_share_vplace_fat_*`,
  `borrow_wp_fat`, `type_two_phase_borrow_vplace_fat_instr`, `type_drop_oplace_fat_instr`,
  `type_drop_oplace_fat_deep_instr` (`syn_kind 𝔄 = MKLen` → `≠ MKThin`).
- The vtable is in the own-node facts: `oroot_fr n x l` / `oroot_frm 𝔄 n pm l` are
  `freeable_sz … ∗ ▷ pm_vtable_own pm` (the vtable one later below the block, as the ownership of
  the pointee in `own_ty`; it comes from `ty_gho_own_pm_vtable` at `oroot_own_ty_frz_inv`). Both
  are `Typeclasses Opaque` (the later of the vtable is kept when laters are stripped from a
  context); `oroot_fr_sized`, `oroot_fr_slice` are `⊣⊢`; `oroot_frm_sized` and `uninit_own_nodyn` deleted (unused).
  `syn_vtables_pmeta`, `syn_vtable_own_pmeta` moved to `type.v`.
- `size_expr` loads the metadata at `ptr_mty (syn_kind 𝔄)` (the trait-object case); the size
  is computed by `wp_size_of_pm` (`lpath.v`: from the length, or the vtable through
  `ls_size_align_lm_vtable` and `wp_vtable_op`; the vtable is passed with the pointer, under the
  later stripped at the load, `wp_ptr_vload_pm`). `wp_drop_boxes` and
  `type_drop_oplace_fat_gen` use it; `lty_mfreeb` is unchanged.
- `type_forget_oplace_uninit_gen_instr` (unchanged statement) at a trait-object hole: the
  alignment from the root facts, the vtable of the new uninitialized leaf from the own-node
  facts (`pctx_own_hfat_vtable`, `vroot_bframe_hfat_vtable_root`: at the laters of the hole).
  `ltype_obown_ofty_plain` takes values that are MiniRust values tagged by the metadata
  (`fv_tag`).
- Printed statements changed (all weakenings of premises or the trait-object case of a
  definition): `oroot_ok` (kind `≠ MKThin`, value-dependent alignment), `pctx_shr_bor_ok`,
  `pctx_uniq_bor_ok`, `size_expr` (the load at `ptr_mty (syn_kind 𝔄)`), the premises of
  `tctx_own_to_oplace_gen`, `type_unfold_vplace_own_any_instr`, `type_drop_oplace_fat_instr`
  (and of the other rules listed above); a new `!assumptions` line for `boxed_area_type`.
- `typing/examples/dyn.v`: `boxed_area` (`b.area()` for `b: Box<dyn Shape>`:
  `tctx_own_to_oplace_gen`, `type_share_place_instr` at `POwn 0 PHole`, `type_letcall_dyn_shr`,
  `unblock_tctx_oplace_shr`, `type_delete_own_dyn_instr`).

## Dyn tails: blocked on a design choice (not started)

Decided (user, 2026-12-15, `vtables.md` §11): option (a), in a follow-up branch; this branch
keeps the stage-2 restriction.

The offset of the unsized tail of a struct is static everywhere below the language:
`tstruct_goffsets L 𝔄l` ends with `hl_tail_offset (struct_hlay L …) (syn_align 𝔗)` (`bytes_layout.v`),
used by the ownership of `gstructₛ` values with a tail (`tstruct_ty.v`, `tstruct_fields.v`), by
`struct_goffset` / `struct_goffsets` of the place layer (`GPField` frames, `pctx_thin_ptr`, `pctx_vexpr`,
`lty_omem`, the struct unfold/fold rules) and by the place programs. For a slice tail this is
MiniRust's offset (the alignment of a slice is static). For a trait-object tail, MiniRust's
`PlaceExpr::Field` (`spec/lang/step/expressions.md`, `eval_place` of `Field`) computes the tail
offset as `sized_head_layout.tail_offset(compute_align(tail layout, metadata))`, i.e. from the
alignment in the vtable, while `syn_align (dynₛ 𝔐) = 1`; the value-dependent MiniRust type of
such a struct (`lm_vmty` of `LMTail`) already uses the dynamic alignment. Undoing the stage-2
restriction of `lm_wf` / `lm_wfb` / `gtail_meta` therefore makes the struct type with a
trait-object tail and every struct place rule with an unsized tail wrong unless the tail offset
becomes value-dependent. Options:
- (a) value-dependent tail offsets: `tstruct_goffsets` / `struct_goffset` take the metadata of the
  value (`hl_tail_offset H (mty_align (lm_vmty tm pm))`), threaded through the bytes layer, the
  struct types and the place layer (the `GPField` frames already carry the metadata through
  `pctx_rpmeta`); the place programs of a dyn tail compute the offset at run time
  (`AlignOfOp` of the vtable, as MiniRust); large refactor of `bytes_layout.v`,
  `tstruct_*.v`, `lpath.v`, `pctx_*.v`, `place_*.v`;
- (b) dyn tails at the layout and type level only (layouts, `SizeOfOp` through `LSTail`,
  uninitialized memory and cells, the struct type with a dyn tail, `Box<S>`/`&S`, unsizing),
  with no place projections into such a struct (its value is shared/borrowed/moved whole); the
  struct type's ownership still needs (a)'s value-dependent offset for its tail field, but the
  place layer would not;
- (c) keep the stage-2 restriction (no dyn tails; D5 as originally decided).

## Stage 5: what it contains (branch `vtables-followups`)

Decision (user, 2026-12-15, `vtables.md` §11): option (A) below; D8 postponed.
- `util/proph_bor.v`: `proph_idx_bor_gen_map` lets the payload transformation choose the
  current value `y` of the new borrow and return a resource `R y` to the caller (its only use
  is `uniq_body_transform_gen`).
- `typing/uniq_util.v`: `uniq_gbody_map_dep`: the old value `fv` may depend on the depths of
  the final new value; `uniq_prvar_val_irrel`; `uniq_body_transform_gen` (any old type: the two
  metadata equalities are premises `Hfpm`, `Hfvm`; the new current value `x'` is chosen by the
  payload conversion, at the metadata `pm'`, with `R x'`; `x'0` types the new variable);
  `uniq_body_transform_bdep` is its sized, fixed-value instance (statement unchanged).
- `typing/dyn.v`: `view_proph_inj` (`∀ xc, ∃ gp, ∀ π, gp (vw $ₛ vπ xc π) = vπ xc π`),
  `view_proph_inj_noproph` (every view of a type whose values have no prophecy variable),
  `tr_uniq`, `tr_uniq_lookup`; `dyn_impl` has the last conjunct
  `⌜tr_uniq Tr → view_proph_inj vw⌝` (condition (A)).
- `typing/dyn_rules.v`: the premise `tr_uniq Tr → view_proph_inj vw` of
  `type_unsize_dyn_own_instr`, `type_unsize_dyn_shr_instr`; `type_letcall_dyn_uniq`. Its
  proof: the `MetaOp` step gives the receipts (two for the depth bump of the way back, one for
  two credits); a first opening of the borrow (`uniq_body_acc_lazy`, forced with a credit)
  gives the impl (`ℭ`, `ty`, `vw` at the Coq level, from `dyn_impl`) and closes it unchanged;
  `uniq_body_transform_gen` then forces the payload again, takes its witness (same `ℭ`, `vw`
  by the pin, ownership at `ty` by `vtable_pin_own`) as the new current value, and the way back is
  `dyn_of ty vw vtable (d1, g1)` of the final concrete value at the depth `(S (S d1), g1)`; the
  method is called at `&uniq{κ} ty` (`type_letcall`, the implied bounds weakened as in
  `type_letcall_dyn_shr`). Premises beyond those of `type_letcall_dyn_shr`:
  `lctx_lft_alive E L κ`. Specification: `∀ fut, fut π = (uniq_bor_future r π).2 → spec …
  (dyn_model (uniq_bor_current r), fut) al mask π` (the final model of the trait object and
  the view of the final concrete value agree at the observed `π` only, so the specification
  cannot be stated at the function `λ π, (uniq_bor_future r π).2`).
- `typing/examples/dyn.v`: the trait `Scale` (`scale(&mut self, k)` over the model `(w, h)`,
  `u32ₛ * u32ₛ`), the impl `sq_scale_f` on `u32t` with the view `sq2_vw : s ↦ (s, s)`
  (prophecy-injective by `view_proph_inj_noproph`), `grow` (`b.scale(2)` for
  `b: &mut dyn Scale`, `!assumptions` line) and `boxed_scale` (`Box<u32> → Box<dyn Scale>`,
  `&mut *d`, `d.scale(3)`, free; `!assumptions` line). The `Shape` unsizings discharge the
  new premise by `view_proph_inj_noproph`.

Finding: the original plan ("the existing transform with the unsized generalization") missed
two points: the new current value must be the witness found when the borrow is opened (not a
value fixed before), and the trait object's value records the depth of the concrete value,
whose ownership needs two more steps; both are handled by `uniq_body_transform_gen`.

## Branch `vtables-followups`: state (2026-12-15)

- Task 1 (stage 5): done, commit "vtables stage 5: …"; `origin/main` (2a689dc7, a workflow
  change only) merged.
- Task 2 (sharing the whole pointee of a box below a shared reference): done, commits
  "vtables follow-ups: share the whole pointee of a box …", "… examples sum2 …", "… comments …".
  - `typing/place_fat.v`: `pctx_lown` (a path ending at the whole pointee of an owned pointer,
    `pctx_lown_split`), `pctx_sbox` (such a path below the first shared reference,
    `pctx_sbox_split`), the new disjunct `(if syn_kind 𝔅 is MKThin then false else true) &&
    pctx_sbox K` of `pctx_shr_bor_ok` (a weakening); `pctx_vb_box` (the pointer or the address of
    the pointee: the box loaded from the address of its hole); `share_vplace_pbox_root_at` (the
    root case, root pointer of kind `k` from `ea`, as `share_vplace_pshr_root_at`),
    `type_share_vplace_shr_box_root`, `type_share_vplace_shr_box_vroot` (below `K1`, via
    `wp_pshr_open`), `type_share_vplace_shr_box` (both), its case in `share_place_wp`;
    `type_share_vplace_pbox_root_addr_instr` (from the address of the root, for
    `type_share_shr_root_ctx_instr`, whose new case `pctx_lown K'` it is); `pctx_lnend_app_l`.
  - `typing/place_pshr.v`: `wp_shr_box_vb`: from the shared view of a box, its guarded load
    (`2 * (g + 1)` credits) and the shared view of its pointee at the metadata of the box (one
    credit); the credits come from the spare `4 * (D + 1)` of `pshr_cred_step`. The address of
    the box is computed by the unchanged `wp_pshr_open_root_gen` / `wp_pshr_open` (the box is
    a sized hole), so no fat variant of these was needed.
  - `pctx_app_assoc` moved from `place_proj.v` to `lpath.v`; `pctx_slft_app` (`place_read.v`,
    not printed) lost its unneeded premise `pctx_no_shr K1`.
  - Examples: `examples/dyn.v` `sum2` (`xs[0].area() + xs[1].area()` for
    `xs: &[Box<dyn Shape>; 2]`: `&xs[i]` by `type_share_proj_instr` at `[PjConstIndex i]`, the
    reference viewed as `ShrLty (OwnPtrLty 0 (OfTy shape_ty)) κ`, `&**` by
    `type_share_place_instr` at `PShr κ (POwn 0 PHole)`, then `type_letcall_dyn_shr`);
    `examples/slice.v` `shr_box_len` (`(&**b).len()` for `b: &Box<[i32]>`); `!assumptions`
    lines for both. Both examples use the root case with `K2 = PHole`; the case below `K1`
    and nonempty `K2` are proved but not exercised by an example. `&**xs[i]` in one share at
    `PShr κ (Kxs i (POwn 0 PHole))` would need `pj_own` of `proj_ctx` for an unsized pointee at
    the end of the projections (it requires `Sized`); not done.
- Closing checks (after task 2; `origin/main` 2a689dc7 already merged): `make clean && make
  -j16`: green. `make -j16 vos && make -j16 vok`: green. `MINIRUST_SRC=~/minirust make
  interface`: no warnings. `make interface-axioms`: only `functional_extensionality_dep`,
  `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic` (256 theorems).
  `tools/unused_items.py`: 0 items. `tools/interface/closure_check.py`: 0 missing. The
  private-path grep: nothing.
- Printed statements against `origin/main` 2a689dc7 (`iface_stmt_diff.py`): none removed.
  Added: `tr_uniq`, `view_proph_inj`, `view_proph_inj_noproph`, `type_letcall_dyn_uniq`
  (new, stage 5), `pctx_lown`, `pctx_sbox` (new, task 2). Changed:
  `type_unsize_dyn_own_instr`, `type_unsize_dyn_shr_instr` (approved (A): the premise
  `tr_uniq Tr → view_proph_inj vw`); `pctx_shr_bor_ok` (weakening: the disjunct
  `pctx_sbox`). The printed rules with the premise `pctx_shr_bor_ok` (`type_share_place_instr`,
  `type_share_proj_instr`) are unchanged as text and weaker through it.

## Dyn tails, option (a): plan and estimate (2026-12-15, not implemented)

Re-checked against `main` b61c1700 on 2026-12-24: `dyn-tails-handover.md` (updated plan,
decisions T1–T5).

Goal: structs whose unsized tail is a trait object (`struct S { x: u32, y: dyn Tr }`), with
the tail offset computed from the metadata as MiniRust's `eval_place` of `Field`
(`spec/lang/step/expressions.md`: `sized_head_layout.tail_offset(compute_align(tail, meta))`).

**What is static today.** `PEField (offset: nat) k p` (`lang`: `place_expr`, `pe_addr`, `pe_ptr`)
has a constant offset; `tstruct_goffsets L 𝔄l` (`typing/lstate.v`) ends with
`hl_tail_offset (struct_hlay L …) (syn_align 𝔗)`, `tstruct_toffset` (`typing/tstruct_ty.v`) is the
same; `struct_goffset` / `struct_goffsets` (`typing/bytes_layout.v`, `lstate.v`) read them. These are
used in 20 files (about 100 uses of `struct_goffset`, 120 of `struct_goffsets`, 55 of
`tstruct_goffsets`, 23 of `tstruct_toffset`). `lm_vmty` of `LMTail` already uses the dynamic
alignment, so the bytes of a struct value and the static offsets disagree only for a trait
object tail (`syn_align (dynₛ 𝔐) = 1`), which the stage-2 restriction excludes
(`lm_wf`, `lm_wfb`, `gtail_meta`).

**Plan (stages, each built clean).**
1. Language (`lang/minirust.v`, `typing/place_expr.v`, `lang/lifting.v`): a place expression
   whose offset is computed at run time, `PETailField (H: struct_layout) k p` with address
   `pe_ptr p` offset by `align_up (sl_size H) (AlignOfOp LSDyn (MetaOp (pe_ptr p)))` (or a
   general `PEFieldDyn` taking an offset expression), its `pe_wp` (one vtable lookup,
   `wp_vtable_align`), closedness and substitution. Printed: `place_expr`, `pe_addr`, `pe_ptr`,
   `pe_kind` get a new constructor case (new language, no existing case changes).
2. Bytes layer: `tstruct_goffsets L 𝔄l pm` / `struct_goffset L u 𝔄l pm j` take the metadata of the
   value (`hl_tail_offset H (mty_align (lm_vmty tm pm))` for the tail), with
   `tstruct_goffsets_nodyn : lm_hasdyn tm = false → tstruct_goffsets L 𝔄l pm = tstruct_goffsets L 𝔄l`
   (so slice tails keep their proofs through one rewrite); `tstruct_toffset` likewise;
   `vbytes_frz_tstruct_*`, `fields_bytes_*`, `pbrel_tstruct_tail` (`bytes_layout.v`,
   `bytes_exact.v`, `pbrel_nodes.v`, `tstruct_ty.v`, `tstruct_fields.v`). Undo the stage-2
   restriction (`lm_wf`, `lm_wfb`, `gtail_meta`), then `syn_meta_tstruct`, `syn_vmty_tstruct`,
   `tstruct_valid_nodyn`, `ls_size_align_lm` (the `LMTail` recursion into `LSDyn` exists, D4 (b)).
3. Place layer: `pctx_hole_offset`, `pctx_thin_ptr`, `pctx_vexpr`, `pctx_place` (a dyn tail field
   becomes `PETailField`), `GPField` frames (`pctx_rpmeta` already carries the metadata),
   `lty_omem`, the struct unfold/fold rules and their programs: `lpath.v`, `ltype.v`,
   `lstate.v`, `pctx_acc.v`, `pctx_tree.v`, `pctx_xacc.v`, `pctx_retype.v`, `bown_obs.v`,
   `place_fat.v`, `place_pshr.v`, `place_share_comp.v`, `place_res_view.v`, `place_res_ops.v`,
   `place_resolve.v`, `place_forget_gen.v`, `elaborated_drop.v` (`drop_boxes` computes the tail
   address at run time). The run-time offset needs the vtable points-to at the evaluation of
   the place: available for owned roots (`oroot_fr`, `pm_vtable_own`), to be added to the nodes of
   unique borrows and shared references (their facts or `ty_gho_pers_vtable` of the referent).
4. Rules and examples: `size_of_val` / `align_of_val` of a struct with a dyn tail (through
   `LMTail`), unsizing `Box<S<T>>` / `&S<T>` to `S<dyn Tr>` (a new `Unsize`-like rule whose
   `unsize_kind` is `MKVtable`), the method call on the tail field (`&s.y` then
   `type_letcall_dyn_shr`), free of `Box<S<dyn Tr>>`; examples `struct S { x: u32, y: dyn Shape }`.

**Printed statements that change.**
- New constructor cases: `place_expr`, `pe_addr`, `pe_ptr`, `pe_kind`, `pctx_place`
  (definitions; new language).
- Definitions with a metadata argument: `struct_goffset`, `struct_goffsets`, `tstruct_goffsets`,
  `pctx_hole_offset`, `drop_boxes` (and `tstruct_toffset` if printed): the same values for every
  metadata without a trait object (a lemma), so not a weakening of any rule; but each printed
  statement that mentions them gets the extra argument (e.g. the field rules that state an
  offset).
- `lm_wf`, `lm_wfb`, `gtail_meta`: the restriction removed (more well-formed metadata; a
  weakening of the premises that use them).
- `Unsize` (`unsize_kind : syn_kind 𝔄' = MKLen`): relaxed to `≠ MKThin` or a second class for
  dyn tails (a weakening).
- `ls_size_align_msize` keeps its premise (or is restated, decision of 2026-12-14).
- Rule statements of the struct place rules: unchanged where they are stated through
  `pctx_plug` / `pctx_vexpr` (the programs change inside the definitions); premises
  `syn_kind 𝔄 ≠ MKThin` already cover trait objects.

**Risks.**
- The constant offsets are used as `#offset` in many proof scripts (`wp_pe_*`, `+ₗ` arithmetic,
  `pctx_ptrs_pe_wp`); a run-time offset adds a state-reading step (a vtable lookup) to place
  evaluation, which changes the step counts and the credit bookkeeping of the place programs
  (`skips`, `lty_num_skips` do not count place evaluation, but the WP lemmas assume pure
  evaluation of `PEField`).
- The vtable must be owned where the place is evaluated: for unique borrows and shared
  references this is a new fact of their nodes (a change of `uniq_node` / `shr` views), or the
  run-time offset is only supported below owned roots at first.
- Universe and performance: `struct_goffset` with a dependent metadata may slow the conversions
  in `ltype.v` / `lpath.v` (the slowest files).
- Projections into the head fields need no change in principle (their offsets are static),
  but the shared proofs of `GPField` handle all fields uniformly.

**Estimate.** Stage 1: 1–2 days; stage 2: 3–5 days; stage 3: 2–3 weeks (about 20 files,
many large); stage 4: 3–5 days. Total about 4–5 weeks of agent work (8–12 sessions of the
size of the stage-4 parts of the branch `vtables`). A cheaper first step is option (b) of
"Dyn tails" above (layouts, the struct type and whole-value operations, no projections into a
struct with a dyn tail), about 1–1.5 weeks, which needs the bytes-layer part of stage 2 only.

## Stage 5 and D8: the design choice (2026-12-15; decided: stage 5 (A), D8 postponed)

Both rules replace a unique borrow by one at another type whose final value is not a function
with a left inverse of the old one; the unique-borrow layer cannot do that today.

**Stage 5 (`type_letcall_dyn_uniq`).** The call turns `a: &uniq{κ} (dyn Tr + α)` (variable
`ξ`) into `b: &uniq{κ} ty` (fresh variable `ζ`) for the concrete impl `ty`, `vw` (known at the
Coq level from the persistent part of the trait object and its vtable, as in
`type_letcall_dyn_shr`; the pin gives the ownership of the payload's witness at `ty`,
`vtable_pin_own`). `uniq_body_transform_bdep` resolves `ξ := fp ζ` with
`fp c = ((vtable, m), vw $ₛ c)`; generalizing its `Sized 𝔄` to an unsized old type is routine
(the two uses are metadata equalities, `sem_pmeta (fp v bs) = syn_pmeta x` and
`syn_pmeta (fv y bs) = syn_pmeta x`, which hold at `dyn_of`). The obstacle is
`uniq_gbody_map_dep` (`Rel`): when the old (dyn) body gets back the final concrete value `y1`,
its refinement needs the equalizer `fp ∘ ζ :== fp ∘ vπ y1` from `ζ :== vπ y1`, which is
`proph_eqz_constr_refl` with a left inverse of `fp` on the values of `vπ y1`
(`∃ gp, ∀ π, gp (vw $ₛ vπ y1 π) = vπ y1 π`). This is not a proof artefact: the user of the
dyn-level equalizer resolves only the variables of the model (`vw` may drop prophecy variables
of the concrete value, e.g. `vw = fst` on `(u32, &mut u32)`), while `ζ` can only be resolved
with the tokens of all the variables of `vπ y1`. If `ζ` is leaked (never resolved), nothing
fixes `π ζ`, so `ξ = fp (π ζ)` cannot be matched with the given-back value.
- (A) *Prophecy-injective views*: an impl of a trait with an `&mut self` method requires
  `∀ xc, ∃ gp, ∀ π, gp (vw $ₛ vπ xc π) = vπ xc π` (a pure premise of the impl, in `dyn_impl`
  or `vtable_impl`, possibly only for traits that have an `RUniq` method). It holds for every view
  at a type whose values carry no prophecy variable (integers, structs of them, boxes of
  them: all the examples of §10) and for every injective view. Then stage 5 is the existing
  transform with the unsized generalization. Cost: a new restriction in the printed
  `dyn_ty` (through `dyn_impl`), weaker than the injectivity the user rejected for D8 (b).
- (B) Relational prophecy constraints (see D8 below): does not help stage 5, since the
  constraint would have to be on the old variable `ξ` relative to `ζ`, and resolving `ξ` then
  needs `ζ` resolved, i.e. the same tokens.
- (C) No `&mut dyn` method calls (only `&self` methods through `&mut dyn`, by sharing).

**D8 (`&mut T → &mut dyn`, specification `view (fut a) = (fut b).2`).** Here the old variable
`ξ` (concrete) would need `fut a` as a function of the dyn final value `((vtable, m), model)`,
which does not exist (no `unview`). Neither the current layer nor (A) gives it. What would
work: (B) a relational constraint in `prophecy/prophecy.v` (today constraints are unary,
`proph_constr ξ (P: pv_ty ξ → Prop)`): strengthen the constraint of the old variable `ξ`
(whose token the old body keeps, unresolved) by the relation to the new variable `ζ`, and
resolve `ξ` at the end of the new borrow (the lender has the tokens of the concrete value:
first `ζ :== vπ y_dyn` at the target `vw ∘ wπ`, then `ξ := wπ` with the constraint checked).
The variant of `proph_idx_bor_gen_map` that keeps the old variable unresolved and gives its
token to the old body (refinement `PlaceGhost`, given back by `proph_eqz_token`) and the model
of relational constraints (`proph_cinv`, inhabitedness, resolution) are a large change of
`prophecy.v`, `uniq_cmra.v` and `uniq_util.v`. Moreover the inhabitedness of the constraint
`vw (π ξ) = (π ζ).2` needs `(π ζ).2` in the range of `vw`, which the prophecy layer cannot know
(`ζ` is resolved by generic code, e.g. `uniq_resolve`, and `pc_cstr` is a pure function of the
syntactic value, which does not contain the pinned view). So (B) gives only the conditional
specification `(∃ c, vw c = (fut b).2) → view (fut a) = (fut b).2` (unconditional for surjective
views), unless the trait object's constraint can mention its impl.

Decision needed: stage 5 by (A) or (C); D8 by (B) with the conditional specification, or
postponed.

## Next steps

1. Stage 5: done (branch `vtables-followups`). D8: postponed (user, 2026-12-15).
2. Follow-ups (user, 2026-12-15, `vtables.md` §11): dyn tails, with value-dependent tail
   offsets (option (a) of "Dyn tails: blocked on a design choice"), not started; sharing the
   whole pointee of a box below a shared reference (`&**xs[i]`, `&**b` for `b: &Box<[i32]>`,
   `sum2` of `vtables.md` §10): done in the branch `vtables-followups` (task 2).

## Closing checks (2026-12-15, after the merge of `origin/main` 2b3dc144)

`make clean && make -j16`: green. `make -j16 vos && make -j16 vok`: nothing left to do after
the full `.vo` build. `MINIRUST_SRC=~/minirust make interface`: no warnings.
`make interface-axioms`: only `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`,
`Classical_Prop.classic` (252 theorems). `tools/unused_items.py`: 0 items.
`tools/interface/closure_check.py`: 0 missing. The private-path grep: nothing. Stage 5 and D8
are not done (see "Stage 5 and D8: blocked on a design choice"); a later stage needs another
merge of `main` and these checks again.

## Printed statements against `origin/main` (2026-12-15, after the merge of `main` 2b3dc144)

`~/vb-scratch/iface_stmt_diff.py` of `interface.md` (`origin/main` 2b3dc144 against this branch
after the merge): no statement removed, 43 added, 77 changed. Every change is one of the
following.
- **New rules and definitions (43)**: the trait-object section (`pm_vtables`, `syn_vtables`, `vtable_own`,
  `syn_vtable_own`, `recv`, `recv_arg`, `recv_synty`, `recv_view`, `recv_ty`, `method_sig`,
  `trait_spec`, `impl_fn`, `impl_fn_ptrs`, `vtable_ptr_ty`, `markers`, `dyn_ty`, `dyn_mty`,
  `dyn_model`, `dyn_of`, `type_vtable_alloc_instr`, `type_unsize_dyn_own_instr`,
  `type_unsize_dyn_shr_instr`, `type_size_of_val_dyn_instr`, `type_align_of_val_dyn_instr`,
  `type_delete_own_dyn_instr`, `type_letcall_dyn_shr`, `dyn_subtype`, `dyn_resolve`); the
  language and layout items of stages 1-2 (`vtable`, `fn_entry`, `vtable_lookup`, `vtable_op_eval`,
  `no_vtables`, `ls_dyn`, `lm_hasdyn`, `vtable_fat_mty`, `vtable_mty`, `fv_tag`, `fv_top`, `ulm_fval`,
  `pcell_key`, `pcell_vtable`); `FP` (newly printed, unchanged).
- **New constructor cases** (the trait-object constructors `VtableAlloc`, `VtableMethodOp`, `PMVtable`,
  `MKVtable`, `LMDyn`, `FVDyn`, `dynₛ`, `LSDyn`, `FEVtable`): `expr`, `head_step`, `un_op`,
  `un_op_eval`, `subst`, `is_closed`, `state` (the function heap holds `fn_entry`),
  `meta_cmp`, `ptr_meta`, `meta_kind`, `pm_kind`, `pm_mval`, `pm_valid`, `layout_meta`,
  `lm_align`, `lm_kind`, `lm_mty`, `lm_vmty`, `lm_strategy`, `lm_wfb`, `lm_wfb_nc`,
  `cell_meta`, `uninit_meta`, `lay_strategy`, `ls_size_align` (also the vtable lookup, D4 (b)),
  `FValue`, `fv_cells`, `fv_unlift`, `syn_type` and its fixpoints and functions
  (`indep_interp_of_syn_type`, `proph_interp_of_syn_type`, `inh_syn_type`, `inh_syn_type'`,
  `abstracted_syn_type`, `syn_abstract`, `syn_kind`, `syn_meta`, `syn_pmeta`, `sem_pmeta`,
  `syn_val`, `syn_fval`, `syn_vbsize`, `syn_vfbytes_ok`, `syn_msize`, `syn_nocell`, `vπ`,
  `ξl`, `pbrel`), `ptr_mty`, `ptr_value`, `ptr_val`, `gtail_meta` (a trait-object tail is
  `LMInvalid MKVtable`), `ulm_car`, `ulm_pmeta`, `ulm_val`, `uninit_of`, `pcell_pmeta`,
  `pcell_slice_len` (through `pcell_key`), `place_expr`, `pe_ptr`, `ptr_addr` (the tests
  `k = MKLen` became `k ≠ MKThin`), `size_expr` (the load at `ptr_mty (syn_kind 𝔄)`).
- **Weakenings** (premises `syn_kind 𝔄 = MKLen` became `syn_kind 𝔄 ≠ MKThin`, stage 4
  part 5): `tctx_own_to_oplace_gen`, `tctx_unfold_oplace_own`,
  `type_unfold_vplace_own_any_instr`, `type_drop_oplace_fat_instr`,
  `type_drop_oplace_fat_deep_instr`, `pctx_shr_bor_ok` (ltail case), `pctx_uniq_bor_ok`,
  `oroot_ok` (every kind other than `MKThin`, at the value-dependent alignment; decision
  "nested `Box<dyn>` places (b)").
- **User-approved changes** (`vtables.md` §11): `ls_size_align_msize` (premise
  `syn_kind 𝔄 ≠ MKVtable`; decision 2026-12-14, kept twice); `type_size_of_instr`,
  `type_size_of_tail_instr` (stated at `ls_size_align no_vtables`, D4 (b)); `box_size_expr`
  (the plain `SizeOfOp` of the layout, "`box_size_expr` without the dyn branch", option (a));
  `Unsize` (field `unsize_kind`); `Isoₛ` (field `syn_iso_vtables`) and `ghost_type` (field
  `gt_novts`): the fields of the vtable law (third batch of 2026-12-14).

## D8 (the impl pinned by its vtable): decided (a), see `vtables.md` §11

Needed for `&mut T → &mut dyn` (D8) and for `dyn_subtype` (stage 3 finding). Options:
- (a) Pin at `VtableAlloc` (recommended): `type_vtable_alloc_instr` allocates, at the location of the
  new vtable, a persistent ghost agreement on the impl: the syntactic type `ℭ` and the view
  `vw` exactly (a discrete ghost map keyed by the vtable location, `ℭ` and `vw` packed in a
  `sigT`), and the semantic type `ty` through a saved predicate of its ownership, sharing and
  persistent predicates (`saved_pred` over `laterO`, agreement under a later). `vtable_impl`
  includes the pin; two pins of the same vtable agree: `ℭ` and `vw` equal, the predicates of
  `ty` equal under a later. The dyn ownership then puts the concrete ownership under a later
  (allowed by its depth `S d₀ ≤ d`), so that the backward wands (`type_incl`, the end of the
  borrow of `&mut T → &mut dyn`) can use the agreement. Rust's vtables are per impl, so a
  vtable determines its impl.
- (b) Pin at unsizing: a fresh ghost name in the value of the trait object (a sixth component
  of `~~(dynₛ 𝔐)`), allocated by the unsizing rules, with the same agreement. It does not
  depend on how vtables are allocated, but changes the syntactic type again and keeps a
  ghost name in values that are compared by their bytes.
- (c) No pinning: no `&mut T → &mut dyn` from a concrete lender and no `dyn_subtype` (D8 (a)
  of the original options).

## Open point: printed statements changed by stage 2

- `ls_size_align_msize` (printed) has the new premise `syn_kind 𝔄 ≠ MKVtable`: its conclusion is
  false for a trait object (`lm_strategy (LMDyn _)` is the dummy `LSSized 0 1`, stuck at a
  vtable pointer; the size of a trait object is `VtableSizeOp`). Its uses are at slices
  (`PMLen`). To be confirmed by the user (alternatives: state it for `syn_kind 𝔄 = MKLen`, or
  drop it from the interface).
- `box_size_expr` (printed) is `#0` for the layout of a trait object: a box of uninitialized
  memory of such a layout is leaked by `type_delete_own_uninit_instr` (statement unchanged).
- The class `Unsize` has the new field `unsize_kind : syn_kind 𝔄' = MKLen` (both instances
  satisfy it).
