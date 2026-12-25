# Trait objects and vtables (design, 2026-11-22; refreshed 2026-12-13)

Status: **being implemented** on the branch `vtables` (see `vtables-handover.md` for the state
of each stage); decisions recorded in §11. Written on 2026-11-22 and refreshed on 2026-12-13
against `main` (after the union counting, cells, byte prophecies, `EndLength`, the moved flags
and `MaybeMoved`, the atomic invariants and the view-level sum rules): names and line numbers
are those of that `main`, and §2.1 lists the material changes of the refresh. Paths are
relative to `src/lambda_verus/`, MiniRust paths to the `spec/` directory of the MiniRust
repository. Claims marked *(expected)* are about proofs that were not attempted.

Background: `function-pointers.md` (the function heap, `fn_ptr_ty`, `type_letcall_ptr`),
`layout-meta-and-slices.md` (`layout_meta`, fat pointers, §11 tails, T5), `box-bytes.md`
(pointee bytes in `Box<T>`), `constrained-prophecies.md` (prophecies fixed to a metadata),
`minirust-ops.md` (`VTablePointer`, `VTableMethodLookup` blocked).

## 0. Summary

- **Machine.** Vtables are zero-sized allocations in the existing function heap. Its entries
  become a sum, `FEFn f | FEVtable vtable`, so functions and vtables share one disjointness invariant
  (`fns_ok`, MiniRust's `overlaps`). A vtable is `VTable size align methods`, where the methods
  are function pointers. Three things are added:
  - a new instruction `VtableAlloc sz al e`, made like `&ᶠ`;
  - three state-reading unary operators, `VtableSizeOp`, `VtableAlignOp` and `VtableMethodOp i`
    (MiniRust's `ComputeSize` / `ComputeAlign` on a trait object, and `VTableMethodLookup`);
  - a persistent points-to `l ↦ᵛᵗ vtable`.
- **Metadata and values.** These are new constructors:
  - `meta_kind MKVtable`, with the wide pointer `(MPtr, MPtr)` as its MiniRust type;
  - `ptr_meta PMVtable vtable m`: the vtable pointer, plus a *ghost* MiniRust type `m` of the concrete
    pointee, which is not part of the runtime value;
  - `layout_meta LMDyn`, whose value-dependent type is `m`;
  - `FValue FVDyn vtable m fv`: the fancy value of a trait object, the concrete one tagged with
    its metadata, so that, as for every type, the fancy value determines the metadata.
- **The syntactic type** is `dynₛ 𝔐`, where `𝔐` is the **model type** of the trait (D1 (b),
  Verus-style). Its independent value is `((vtable, m), fv, model)`; its prophetic value is
  `((vtable, m), model)`. A trait is a Coq record of method signatures whose specifications are
  stated on the model (D2). An impl is a type `ty : type ℭ` with a view morphism `ℭ →ₛ 𝔐`.
- **The semantic type** `dyn_ty Tr α mk` (`dyn Tr + 'α`, plus the marker traits `mk`) owns its
  value as follows:

      ∃ ℭ (ty: type ℭ) (vw: ℭ →ₛ 𝔐) xc, vtable_impl Tr ty vw vtable ∗ impl facts ∗ ⌜x matches xc⌝ ∗ ty_gho_own ty xc

  This is an Iris existential over Iris types; no ghost state is needed.
- **Rules.** The rules are:
  - vtable creation `type_vtable_alloc_instr`;
  - unsizing `&T → &dyn`, `Box<T> → Box<dyn>` (`MkTuple [p; vtable]`);
  - method calls through `&dyn` with a hidden `Self` (`type_letcall_dyn_shr`): the rule opens
    the existential inside its proof and calls the concrete method through `fn_ptr_ty`;
  - `size_of_val` / `align_of_val`, the free of a `Box<dyn>`, `Send` / `Sync`, and the
    lifetime subtyping of `dyn Tr + 'a`;
  - `Box<dyn>` as an owned place whose root is an opaque leaf (`&*b`, `&mut *b`).
- **Hard parts.** These need decisions:
  - calls through `&mut dyn` need a dependent variant of `uniq_body_transform_dep` (the new
    type is only known after opening the payload);
  - `&mut T → &mut dyn` needs the vtable to *pin* its impl, which means impredicative ghost
    state (D8); it relates the lender's final value to the final model by
    `view (fut a) = (fut b).2` (§11).
- **Estimate:** about 5,000 lines in six stages plus D8 (§13); stage 1 needs a full rebuild.

## 1. MiniRust's model

- **Program-level traits and vtables.** `Program.traits : Map<TraitName, Set<TraitMethodName>>`
  and `Program.vtables : Map<VTableName, VTable>` (`lang/syntax.md:465-468`).
  `VTable { trait_name, size, align, cells, methods: Map<TraitMethodName, FnName> }`
  (`lang/syntax.md:535-549`).
- **Trait names include the markers.** A `TraitName` "depends on the defined methods and the
  marker traits" (`mem/pointer.md:141-143`). So `dyn Tr + Send` is a different trait name from
  `dyn Tr`.
- **Well-formedness of a program** (`lang/well-formed.md:893-901`):
  - the size of a vtable is a multiple of its alignment;
  - its cells are well formed;
  - its method set is exactly its trait's.
- **Allocation.** At machine start, each vtable gets
  `mem.allocate(AllocationKind::VTable, Size::ZERO, Align::ONE)` (`lang/machine.md:167-171`),
  stored in `vtable_ptrs` (`lang/machine.md:45-46`). These allocations are never freed: the leak
  check accepts them (`mem/basic.md:291`; `mem/interface.md:69-70`).
- **Type and layout.**
  - The type is `Type::TraitObject(trait_name)` (`lang/types.md:90-91`).
  - Its layout is `LayoutStrategy::TraitObject(trait_name)` (`lang/types.md:177`,
    `mem/pointer.md:98-100`).
  - Its meta kind is `PointerMetaKind::VTablePointer(trait_name)` (`lang/types.md:186`,
    `mem/pointer.md:147-151`).
  - Its cells are `UnsafeCellStrategy::TraitObject`, "looked up in the VTable"
    (`mem/pointer.md:119-120`).
- **Size and alignment.** `compute_size_and_align` takes a vtable lookup. For a trait object it
  returns the vtable's `size` and `align` (`lang/types.md:259-276`, `lang/machine.md:372-393`).
- **Metadata.**
  - `PointerMeta::VTablePointer(ThinPointer)` (`mem/pointer.md:37-43`).
  - As a value, the metadata is a `Value::Ptr` of type `PtrType::VTablePtr(trait_name)`
    (`lang/representation.md:144-153`, `182-198`).
  - A wide pointer is the pair (thin raw pointer, metadata), both pointer-sized
    (`as_wide_pair`, `lang/representation.md:155-176`).
- **No values.** `decode` and `encode` of `TraitObject` panic (`lang/representation.md:450-457`),
  and so does `check_value` (`:574`). A trait object only exists behind a pointer.
- **Validity of the metadata.** It is state-dependent:
  - `check_ptr_metadata` (`lang/representation.md:490-503`) calls `check_ptr` with
    `VTablePtr`;
  - `check_ptr` (`:505-537`) then requires `vtable_from_ptr` to succeed and the vtable's trait to
    be the expected one (`:529-534`);
  - for a safe pointer, the size and alignment come from the vtable (`:512-513`).
- **Constants and operators.**
  - `Constant::VTablePointer(name)` (`lang/syntax.md:91-92`); its type must be
    `VTablePtr(vtable.trait_name)` (`lang/well-formed.md:310-315`).
  - `GetMetadata` (`lang/step/operators.md:114-123`).
  - `ComputeSize` / `ComputeAlign` (`:131-141`).
  - `VTableMethodLookup(method)` (`lang/syntax.md:130-133`; `operators.md:153-165`):
    `fn_ptrs[vtable.methods[method]]`.
  - `ConstructWidePointer` runs `check_value` on the result (`operators.md:461-474`).
  - Wide pointers are compared by the address of the vtable (`operators.md:347`).
- **Dynamic calls.** "Dynamic dispatch is represented with the callee being the result of
  `VTableMethodLookup(GetMetadata(self))`, and the `self` argument appropriately cast to a thin
  pointer type" (`lang/syntax.md:351-352`).
- **Places.**
  - `Deref` checks dereferenceability at the size computed from the vtable
    (`lang/step/expressions.md:245-262`).
  - A struct tail's offset uses `compute_align` of the tail's metadata (`:275-281`). This is the
    only place where a dyn *tail* matters.
- **Drop.** There is no drop in a vtable. A frontend lowers the drop glue to calls, and
  `Deallocate` takes runtime size and alignment.

## 2. VerusBelt today

- **State.** `Record state := State { st_mem; st_lock; st_fns : gmap block (Z * val) }`
  (`lang/lang.v:173-177`).
- **Function allocations.**
  - `FnAllocS` / `FnAllocOomS` / `FnLoadS` (`lang/lang.v:652-664`).
  - `alloc_ok` avoids function blocks and addresses (`lang/lang.v:355-358`); `fn_addr_ok`,
    `block_unused` (`:363-370`).
  - `fns_ok` (`lang/heap.v:72-77`) is polymorphic in the entry. `l ↦ᶠ f` (`fn_mapsto`,
    `lang/heap.v:1276-1283`); `heap_fn_alloc` (`:1293`), `heap_fn_addr_ne` (`:1330`),
    `heap_fn_data_ne` (`:1342`); `wp_fn_alloc` (`lang/lifting.v:734`).
- **Unary operators.** `UnOpS` evaluates the pure `un_op_eval` (`lang/lang.v:603-605`,
  `lang/minirust_ops.v:287-321`). `lay_strategy` has no trait objects: "Trait objects (vtables)
  are not supported" (`lang/minirust_ops.v:253`). `meta_cmp` compares only `VInt` lengths
  (`:171`). `pure_un_op` (`lang/lifting.v:406`).
- **Metadata.**
  - `ptr_meta := PMThin | PMLen n`, `meta_kind := MKThin | MKLen`, `pm_kind`
    (`lang/minirust.v:3396-3404`).
  - `layout_meta := LMSized | LMSlice | LMTail | LMInvalid` (`:3420`); `lm_align` (`:3476`) is
    value-independent; `lm_vmty` (`:3512`), `lm_vmty_align` (`:3521`) states that the alignment
    of the value-dependent MiniRust type is `lm_align`. `cell_meta` (`:3532`), `lm_wf` /
    `lm_wfb` (`:3560-3570`), `lm_wfb_nc` and `ulm_wfb` (the uninitialized layouts,
    `:3723-3740`).
  - `lm_valid`, `pm_mval`, `ls_size_align_lm` (`lang/minirust_ops.v:338-344`).
- **Fancy values** (`lang/fvalue.v`): `FValue` (`:22`, with `FVCell` and `FVUnion`),
  `fv_cells` (`:67`), `fv_unlift` (`:77`), `frepr` (`:182`), `fv_sub` (`:227`). Several
  functions on fancy values end in a wildcard case (`fv_cells`, `gcells` of `typing/gcont.v:202`),
  which a new constructor would silently fall into.
- **Syntactic types** (`prophecy/syn_type.v`; 30 constructors, `:14-41`):
  - `indep_interp_of_syn_type` (`:118`), `abstracted_syn_type` (`:193`), `syn_type_beq`
    (`:229`), `inh_syn_type'` (`:276`), `syn_abstract` (`:665`);
  - `syn_kind` (`:822`), `syn_pmeta` (`:862`); `fat_mty`, `ptr_mty` (`:873-874`, `if k is
    MKLen then fat_mty else MPtr`), `ptr_value`, `ptr_val` (`:876-880`);
  - `slice_meta` (`:889`), `gtail_meta` (`:910`), `syn_meta` (`:935`), `syn_val` (`:1038`),
    `syn_fval` (`:1070`), `syn_nocell` (`:1111`); `syn_unsized` (`:1190`, the four kinds of
    unsized types); `sem_pmeta` (`:1291`), `sem_pmeta_vπ` (`:1302`), `syn_vmty_align`
    (`:1374`); `mcells` (`:2332`).
  - **`syn_fval_pmeta`** (`:1088`): values with the same fancy value have the same metadata.
    The unique borrows rely on it (`ty_vmty_fval`, `typing/own.v:912`).
  - Morphisms `𝔄 →ₛ 𝔅` commute with `vπ` and preserve `ξl` (`syn_type_morphism_commutes`,
    `syn_type_morphism_ξl`, `:2120-2122`).
  - `rptrₛ k` (raw pointers of every kind) has the carrier `thin_ptr * ptr_meta` (`:146`), whatever
    the kind.
- **Byte prophecies** (`prophecy/pbrel.v`): `pbrel` (`:124`) by structural recursion on the
  syntactic type, `pbrel_repr` (`:323`); `cbrel_inh` (`typing/uniq_cmra.v:83`) and
  `cbrel_inh_pbrel` (`typing/uniq_util.v:1483`).
- **The `type` record** (`typing/type.v:599`) fixes the metadata, the MiniRust value and the
  fancy value from the syntactic type (`ty_meta_eq`, `ty_val_eq`, `ty_fval_eq`). Besides the
  ownership, the persistent and the sharing predicates it has the *resolved ownership*
  `ty_gho_res` with the laws `ty_gho_res_of_own`, `ty_gho_pers_of_res` and `ty_share_res`.
  - `ty_vmty_align` (`:797`), `pm_valid` (`:806`), `ty_vvalid` (`:813`); `Sized` (`:882`).
  - `Send` / `Sync` are tid-independence classes; `resolve_just` resolves any type with `True`.
- **Pointee bytes.** A pointer owns its pointee's bytes at the value-dependent MiniRust type
  (`vbytes_own` / `vbytes_frz`, `typing/own.v:842-849`), aligned to the *static* `ty_align ty`;
  `vbytes_own_aligned` (`:878`). `own_ty` (`:1059`) owns `vbytes_frz` at exactly the box bytes,
  a freeable block `own_blk` (`:1034`; the value-dependent size for an unsized pointee) and the
  validity `ty_vvalid`.
- **Unsizing.**
  - `Unsize ty ty' n f` (`typing/unsize.v:24-34`) is stated for a length `PMLen n`, the *same*
    static alignment (`unsize_align`) and equal ownership (`⊣⊢`).
  - The unique-borrow version is `UnsizeUniq` (`typing/unsize_uniq.v:26-36`), built on
    `uniq_body_transform_dep` (`typing/uniq_util.v:1926`), itself an instance of
    `uniq_body_transform_bdep` (`:1857`). Both need `Sized` of the old type.
- **Function pointers.** `fn_ptr_ty` (`typing/fn_ptr.v:33`), `type_fn_alloc_instr` (`:93`),
  `type_letcall_ptr` (`:169`). The function type is `fn u fp spec` (`typing/function.v:125`):
  `u` says whether it may unwind, `fp : A → fn_params 𝔄l 𝔅` (`FPg E ityl oty atomic_state
  live`, `:49`) is parameterized by the caller-chosen `x : A` (lifetimes), and the
  specification `fn_spec 𝔄l 𝔅 ℭ` (`:96`) takes the function value first. `type_call_iris'`
  (`:250`) is the Iris-level call, which also takes the invariant context
  (`InvCtx Il ϝ' (fp_atomic_state (fp x))`).
- **Fat roots of owned places.**
  - `tctx_own_to_oplace_gen` (`typing/place_own.v:347`) requires
    `syn_sized 𝔄 ∨ syn_kind 𝔄 = MKLen`; the same condition is on `place_own.v:668,711`,
    `place_proj_cases.v:910-1021`, `place_puniq.v:992` and the invariants of `lpath.v:3076,3106`,
    `pctx_tree.v:2317`, `pctx_acc.v:3099`.
  - `oroot_ok` (`typing/ltype.v:1633`) and `oroot_okm` (`:5219`) use the static `syn_align 𝔄`.
  - There are about 70 tests of a kind (`= MKLen`, `is MKLen`, …) in the development
    (`grep -rn -E "= MKLen|is MKLen"`). Those written `if k is MKLen then … else …` would treat
    `MKVtable` as thin without a type error (`ptr_mty`, `ulm_car`, `pm_kind`, the place expressions
    of `lpath.v:3591-3593`, `place_fat.v:782`, `place_puniq.v:2068`); they are audited in stage 1.
- **No `bor_exists`.** There is no `bor_exists` lemma. `llftl_bor_acc_guarded`
  (`lifetime/lifetime_full.v:2113-2121`) opens a borrow and closes it at another proposition,
  which derives it.

What is missing:
- a vtable store;
- the vtable meta kind;
- a dyn layout, syntactic type and semantic type;
- unsizing to dyn, method calls, `Box<dyn>` free, markers;
- dyn tails (T5, `layout-meta-and-slices.md`), which stay excluded.

### 2.1 Material changes of the 2026-12-13 refresh

- **Resolved ownership.** `dyn_ty` defines `ty_gho_res` as the existential over the impl with
  the concrete `ty_gho_res`, and proves `ty_share_res` from the concrete law at the witness
  (no borrow is opened: the resolved ownership is held, so the witness is fixed directly).
- **Function types.** `impl_fn` (§6.2) uses the current `fn false (λ κ, FP …)` with the
  receiver lifetime as the parameter `A := lft` and the atomic state `AtomicClosed`; its
  specification takes the function value first (`fn_spec … ()`). The call rule (§7.3) has the
  shape of the current `type_letcall_ptr` (the invariant context `InvCtx Il ϝ' AtomicClosed`,
  `lctx_ictx_alive`, the lifetime parameter chosen by the rule).
- **Fancy values.** `FVDyn` needs explicit pass-through cases in every function on fancy
  values that ends in a wildcard (`fv_cells`, `gcells`, `mcells`, the cell lemmas of
  `typing/gcont.v` and `typing/bytes_*.v`), not only in `frepr`.
- **Raw pointers.** `rptrₛ MKVtable` exists as soon as `MKVtable` does (the carrier `thin_ptr * ptr_meta` is
  kind-independent). It gets no typing rules (raw dyn pointers stay out of scope, D5), but the
  generic lemmas of `typing/rptr.v` must hold for it.
- **Uninitialized layouts and cells** (superseded in stage 2 by the decisions of §11: the
  uninitialized layout of a trait object keeps its metadata, and `PCell<dyn>` is supported).
  `uninit_meta LMDyn = cell_meta LMDyn = LMInvalid MKVtable`:
  the uninitialized memory of the layout of a trait object and a cell of a trait object are
  invalid types (no values). Their pointers have the kind `MKVtable` with a dummy metadata
  (`ulm_pmeta MKVtable`, `pcell_pmeta MKVtable`), so the kind laws (`syn_kind_pmeta`) hold. As a
  consequence the lemmas relating a metadata to its uninitialized or cell metadata
  (`lm_vmty_size_uninit_meta`, `lm_vmty_cell_meta`) get the premise `lm_kind lm ≠ MKVtable`, and
  forgetting the contents of a `Box<dyn>` place into uninitialized memory of its layout
  (`type_forget_oplace_uninit_gen_instr`, `syn_pmeta_uninit_of`) is not available for a trait
  object; this is revisited when trait objects become owned places (stage 4, §7.5).
- **`syn_unsized`** gains a fifth case (`dynₛ 𝔐`); `syn_vsized (dynₛ 𝔐) = true`.
- **Unique borrows.** The byte prophecies are now stored in cells (`uniq_cell`, `pc_cstr`),
  and the transform lemma to generalize in stage 5 is `uniq_body_transform_bdep`
  (`typing/uniq_util.v:1857`), from which `uniq_body_transform_dep` is derived.
- **Box bytes.** There is no `BoxEq` / `syn_beq` any more; §9 is adjusted.
- **D8** is now planned (the decision of §11), after stage 5.

## 3. Layer 1: machine state, operations, WP

### 3.1 Vtables in the function heap (D3)

    Record vtable := VTable { vtable_size : nat; vtable_align : nat; vtable_methods : list thin_ptr }.
    Inductive fn_entry := FEFn (f : val) | FEVtable (vtable : vtable).
    (* st_fns : gmap block (Z * fn_entry) *)

- `FnAllocS` inserts `FEFn`. `FnLoadS` requires `Some (l.2, FEFn f)`.
- `fn_addrs_free`, `fn_addr_ok`, `block_unused` and `fns_ok` are unchanged: they ignore the
  entry. So a vtable address is valid, distinct from every function and vtable address, and
  not inside a data allocation; data allocations avoid it. This is MiniRust's `overlaps` for
  all zero-sized allocations together (the same reasoning as `function-pointers.md` §3.1).
- The methods are **function pointers**, as in MiniRust (`methods: Map<_, FnName>`, looked up in
  `fn_ptrs`). They are indexed by position (deviation: no `TraitMethodName`).

### 3.2 Expressions and steps

    | VtableAlloc (sz al : nat) (e : expr)                       (* context VtableAllocCtx sz al *)

    | VtableAllocS sz al ms b a σ :
        is_pow2 al → (al | sz) → block_unused σ b → fn_addr_ok σ a →
        head_step (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ [] (MLit (VPtr (b, a)))
          (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEVtable (VTable sz al ms))]> σ.(st_fns))) []
    | VtableAllocOomS sz al ms σ :
        is_pow2 al → (al | sz) → (¬ ∃ a, fn_addr_ok σ a) →
        head_step (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ [] (VtableAlloc …) σ []

    Definition vtable_lookup (σ : state) (l : thin_ptr) : option vtable :=
      match σ.(st_fns) !! l.1 with Some (a, FEVtable vtable) => if decide (a = l.2) then Some vtable else None
                                  | _ => None end.

    (* un_op gets VtableSizeOp | VtableAlignOp | VtableMethodOp (i : nat); un_op_eval is None on them *)
    Definition vtable_op_eval (vtl : thin_ptr → option vtable) (op : un_op) (v : Value) : option Value :=
      match op, v with
      | VtableSizeOp, VPtr l => (λ vtable, VInt (vtable_size vtable)) <$> vtl l
      | VtableAlignOp, VPtr l => (λ vtable, VInt (vtable_align vtable)) <$> vtl l
      | VtableMethodOp i, VPtr l => vtable ← vtl l; VPtr <$> vtable_methods vtable !! i
      | _, _ => None end.
    | UnOpVtableS op v v' σ : vtable_op_eval (vtable_lookup σ) op v = Some v' →
        head_step (UnOp op (MLit v)) σ [] (MLit v') σ []

- The vtable operand is a single `MkTuple` of method pointers, so it needs one evaluation
  context.
- The `is_pow2` and `(al | sz)` premises are MiniRust's program well-formedness. Without
  them `VtableAlloc` is stuck (it is not created by an ill-formed program).
- A vtable lookup needs the exact thin pointer (block and address), as `vtable_from_ptr`
  compares the whole `ThinPointer`.
- `VtableMethodOp` does not check that the method pointer is a function. A non-function there
  only makes the later `FnLoad` stuck. MiniRust cannot express such a vtable.
- `meta_cmp` gets `VPtr a, VPtr b => Some (Z.compare a.2 b.2)` (`operators.md:347`).
- `pure_un_op` (`lang/lifting.v:406`) keeps its statement. Its `inv_head_step` gets one more
  case, refuted by `un_op_eval = Some`.

### 3.3 Heap and WP

- `l ↦ᵛᵗ vtable := l.1 ↪[heap_fns_name]□ (l.2, FEVtable vtable)`. It is persistent and timeless.
  `l ↦ᶠ f` becomes `… (l.2, FEFn f)`.
- New heap lemmas: `heap_vtable_alloc`, `heap_vtable_lookup` (`⌜vtable_lookup σ l = Some vtable⌝`), and
  `heap_vtable_valid`. `heap_fn_addr_ne` / `heap_fn_data_ne` are generalized to any entry.
- New WP lemmas: `wp_vtable_alloc` (Löb for the OOM step, as `wp_fn_alloc`, `lang/lifting.v:734`),
  `wp_vtable_size`, `wp_vtable_align`, `wp_vtable_method` (`{{{ l ↦ᵛᵗ vtable ∗ ⌜vtable_methods vtable !! i = Some m⌝ }}}`).
- `lang/races.v`: there are no new accesses, so nothing changes.

### 3.4 D4: where size and alignment come from

| option | runtime | model |
|---|---|---|
| **(a) recommended**: state-reading operators `VtableSizeOp`/`VtableAlignOp` on the metadata | the vtable, as `compute_size_and_align(…, vtables)` | the ghost `m` of `PMVtable vtable m`, linked to the vtable by the dyn ownership |
| (b) `ls_size_align` parameterized by the lookup, used by `UnOpS` with `vtable_lookup σ` | the same, more literal | the same; every `un_op_eval` use changes (26 sites) |
| (c) size and alignment in the wide pointer (three words) | no state read | deviation in the value of wide pointers |

Implemented first: (a) with `VtableSizeOp` / `VtableAlignOp`. **Switched to (b)** (user, 2026-12-14,
§11) when dyn tails became supported: `ComputeSize` of a struct with a dyn tail recurses into
the trait object, so one operator must handle both. As implemented: `lay_strategy` has
`LSDyn`; `ls_size_align vtl ls meta` takes the vtable lookup (`LSDyn` at `VPtr l`: the size
and alignment of `vtl l`); `un_op_eval` evaluates `SizeOfOp` / `AlignOfOp` with `no_vtables`
(so it is `None` for a layout with a trait object, `ls_dyn`), and the state-reading step
`UnOpVtableS` evaluates them with `vtable_lookup σ` for such a layout (`vtable_op_eval`). A layout without
trait objects keeps its pure step (`ls_size_align_nodyn`). `VtableMethodOp i` stays.

## 4. Layer 2: values, bytes, metadata

    Inductive ptr_meta := PMThin | PMLen (n : nat) | PMVtable (vtable : thin_ptr) (m : mty).
    Inductive meta_kind := MKThin | MKLen | MKVtable.
    Definition vtable_fat_mty : mty := MTuple [(0, MPtr); (PTR_SIZE, MPtr)] (2 * PTR_SIZE) PTR_ALIGN.
    ptr_mty MKVtable = vtable_fat_mty
    ptr_value l (PMVtable vtable _) = VTuple [VPtr l; VPtr vtable]
    ptr_val l (PMVtable vtable m) = Some (ptr_value …)  iff ptr_valid l ∧ ptr_valid vtable
    pm_valid (PMVtable vtable m) := ptr_valid vtable;   pm_mval (PMVtable vtable _) := VPtr vtable

- **The ghost `m`.** `m` is the MiniRust type of the concrete pointee. The model needs it for
  the value-dependent MiniRust type (`lm_vmty`, hence the bytes that the pointer owns). It is
  not part of the runtime value: `ptr_value` drops it, so `ptr_value` is not injective in `pm`.
  No lemma needs that: `ptr_val_Some` (`typing/bytes_layout.v:30`, `prophecy/pbrel.v:291`) only
  goes from `pm` to the value.
- **Null niche.** The vtable component is `MPtr`, which is non-null. `Option<&dyn Tr>` keeps
  the null niche at offset 0.
- **Raw pointers.** `*const dyn Tr` (`rptrₛ MKVtable`) is out of scope. Its value would need an
  `m` that bytes cannot determine.
- **The fancy value of a trait object (D6).** `FValue` gets `FVDyn (vtable : thin_ptr) (m : mty)
  (fv : FValue)`, with `fv_cells` passing through and `fv_unlift (FVDyn …) = None`. The tag
  is *not* represented by bytes: `frepr` has no case for it, so the byte-level lemmas of
  `lang/fvalue.v` (which are by induction on `frepr`) are unchanged. Instead the pointee-level
  byte predicates (`ty_vfbytes`, `vbytes_own` / `vbytes_frz`, `syn_vfbytes_ok`, the pointee
  bytes of unique borrows) relate the bytes to `fv_top fv`, the fancy value without its
  top-level tag (stage 2); for every type other than `dynₛ 𝔐` the fancy value has no
  top-level tag, so `fv_top fv = fv` there. (A transparent `frepr_dyn` constructor was tried
  first: it makes fancy values non-canonical, and statements such as `fv_nocells_lift` and
  `frepr_never` then only hold up to the removal of tags at every depth.)

  So the bytes of a trait object are exactly the concrete bytes, and `syn_fval_pmeta` holds:
  the tag carries the metadata. `fv_sub` / `fv_upd` (places) need no case, since a dyn object
  is never projected.

## 5. Layer 3: layout

    | LMDyn                                   (* layout_meta *)
    lm_kind LMDyn = MKVtable;  lm_sized LMDyn = false;  lm_mty LMDyn = never_mty 1;  lm_align LMDyn = 1
    lm_vmty LMDyn (PMVtable _ m) = vtable_mty m;  lm_vmty LMDyn _ = never_mty 1   (* vtable_mty m: m if well formed *)
    lm_cells LMDyn = [];  lm_pbytes LMDyn = PBAny 0
    (as implemented: LMDyn u, u set for uninitialized memory of the layout of a trait object)
    cell_meta (LMDyn u) = LMDyn u;  uninit_meta (LMDyn _) = LMDyn true   (* PCell<dyn>, §11 *)
    lm_vmty (LMDyn true) (PMVtable _ m) = pad_mty (vtable_mty m)
    lm_wf (LMDyn _) = True;  lm_wfb (LMDyn _) = true
    gtail_meta: a dyn tail gives LMInvalid MKVtable      (* T5: a struct with a dyn tail has no values *)
    slice_meta LMDyn = LMInvalid MKLen               (* [dyn Tr] is invalid, unchanged code *)

- **Alignment is value-dependent (D7).** `lm_vmty_align` (`lang/minirust.v:3521`) becomes
  `lm_kind lm ≠ MKVtable → …` (which also excludes `LMTail` with a trait-object tail), and `syn_vmty_align` (`prophecy/syn_type.v:1374`) gets
  `syn_kind 𝔄 ≠ MKVtable`.
  - The alignment conjunct of `vbytes_own` / `vbytes_frz` (`typing/own.v:842-849`) becomes
    `thin_ptr_aligned l (mty_align (ty_vmty ty x))`. For every existing type it is `ty_align ty`
    (lemma); for dyn it is the concrete alignment.
  - Likewise in `oroot_ok` / `oroot_okm` (`typing/ltype.v:1633,5219`).
  - Uses (with the definitions): `ty_vmty_align` 2, `lm_vmty_align` 6, `syn_vmty_align` 5,
    `vbytes_own_aligned` 3. `ty_align` has about 130 uses outside the examples,
    almost all at sized types, which are unchanged.
- **`lm_valid LMDyn = True`.** Dyn objects have values. So `ls_size_align_lm`
  (`lang/minirust_ops.v:344`) gets the premise `lm_kind lm ≠ MKVtable`. `lm_strategy LMDyn` is a
  dummy, never used.
- **Cells.** As for slices, the static cell region is `[]`, and the cells are in the fancy
  value. There is no `UnsafeCellStrategy::TraitObject` table (no aliasing model, D5).

## 6. Layer 4: the syntactic and the semantic type

### 6.1 `dynₛ 𝔐` (D1 (b))

    | dynₛ (𝔐 : syn_type)
    ~~(dynₛ 𝔐)        = (thin_ptr * mty) * FValue * (nat * nat) * ~~𝔐   (* metadata, concrete fval, depth, model (§11) *)
    proph (dynₛ 𝔐)    = (thin_ptr * mty) * 𝔐
    vπ (dm, fv, xm) π = (dm, vπ xm π);   ξl (_, xm) = ξl xm
    syn_kind = MKVtable;  syn_pmeta ((vtable, m), _, _) = PMVtable vtable m;  sem_pmeta ((vtable, m), _) = PMVtable vtable m
    syn_meta = LMDyn;  syn_val = None;  syn_fval ((vtable, m), fv, _) = Some (FVDyn vtable m fv)
    syn_nocell = false;  inh_syn_type (dynₛ 𝔐) = inh_syn_type 𝔐
    pbrel (dm, _) fbs := length fbs = mty_size dm.2

- **Cases to add.** Every fixpoint of `prophecy/syn_type.v` gets a case, as for any new
  constructor (about 15: `abstracted_syn_type`, `syn_abstract`, `syn_bx_erase` / `bx_erase`
  (through the model), `syn_nobox`, `syn_type_beq`, `inh_syn_type'`, …). Every
  `fix FIX; destruct 𝔄` proof gets a case.
- **`pbrel` is weak.** It only fixes the length. This is sound: `pbrel_repr` only needs the
  relation to contain the represented bytes. It is enough for the byte prophecy of a `&mut dyn`
  (`cbrel_inh` at `PMVtable`, `typing/uniq_cmra.v:83`). The concrete bytes are invisible to the
  model, as intended.
- `sem_pmeta_vπ` and `syn_fval_pmeta` hold by computation.

### 6.2 Traits, methods, impls (D2)

    Inductive recv := RShr | RUniq.                                (* &self, &mut self *)
    Definition recv_model r 𝔐 := if r is RShr then 𝔐 else (𝔐 * 𝔐)%ST.   (* current, final *)
    Record method_sig (𝔐: syn_type) := MSig {
      ms_recv: recv; ms_args: syn_typel; ms_ret: syn_type;
      ms_ityl: lft → typel ms_args; ms_oty: lft → type ms_ret;     (* at the receiver lifetime *)
      ms_spec: pred' (~~ms_ret) → (Mask → proph_asn → Prop) → predl (recv_model ms_recv 𝔐 :: ms_args) }.
    Record trait_spec 𝔐 := { tr_methods: list (method_sig 𝔐) }.

    (* the function type of method ms at the impl (ty, vw) *)
    Definition impl_fn ms {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) : type (exec_funₛ ()) :=
      fn false (λ κ: lft, FP (λ ϝ, [ϝ ⊑ₑ κ]) (recv_ty ms.(ms_recv) κ ty +:: ms_ityl κ) (ms_oty κ)
          AtomicClosed)
        (λ _ post pu '(r -:: al), ms_spec post pu (recv_view vw r -:: al)).
      (* recv_ty RShr κ ty = &shr{κ} ty, recv_view vw (l, x) = vw $ₛ x;
         recv_ty RUniq κ ty = &uniq{κ} ty, recv_view vw (x, x') = (vw $ₛ x, vw $ₛ x') *)

    Definition vtable_impl Tr ty vw vtable tid : iProp Σ :=
      ∃ ps, vtable ↦ᵛᵗ VTable (ty_bsize ty) (ty_align ty) ps ∗
        [∗ list] p; ms ∈ ps; Tr.(tr_methods), ∃ f, p ↦ᶠ f ∗ □ fun_own (impl_fn ms ty vw) ((f, ())) tid f.

- **Object safety.** The method arguments and the result do not mention `Self` (Rust's object
  safety): only the receiver does. That is why `ms_ityl` / `ms_oty` are fixed by the trait.
- **Specifications are on the model.** The impl is proven once against `impl_fn` (`typed_val`
  of each method, as `inc_type` in `typing/examples/fn_ptr.v`).
- **No ghost state.** `vtable_impl` is persistent, since the function ownership is.
  `fun_own (fn …)` does not depend on `tid` (`fn_ptr_send`, `typing/fn_ptr.v:50`).
- **Impredicativity** (survey D2). `dyn_ty` quantifies over `type ℭ`, which contains `iProp Σ`,
  inside an `iProp Σ`. This is the usual Iris impredicative existential (as `∃ P : iProp Σ`); it
  needs no saved predicates *(expected: universe check)*. Ghost storage of types (saved
  `typeO`) is only needed to pin an impl to a vtable (D8).

### 6.3 `dyn_ty`

    Record markers := { mk_send: bool; mk_sync: bool }.
    Definition dyn_match {ℭ} (ty: type ℭ) vw (x: ~~(dynₛ 𝔐)) (xc: ~~ℭ) : Prop :=
      syn_sized ℭ ∧ x.1.1.2 = ty_mty ty ∧ ty.(ty_fval) xc = Some x.1.2 ∧ x.2 = vw ~~$ₛ xc.
    Definition dyn_impl Tr α mk ty vw vtable tid : iProp Σ :=
      vtable_impl Tr ty vw vtable tid ∗ α ⊑ ty_lft ty ∗ elctx_interp ty.(ty_E) ∗
      ⌜mk_send mk → Send ty⌝ ∗ ⌜mk_sync mk → Sync ty⌝.

    Program Definition dyn_ty {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) : type (dynₛ 𝔐) := {|
      ty_lfts := [α]; ty_E := [];
      ty_gho_own x d g tid := ∃ ℭ ty vw xc, dyn_impl Tr α mk ty vw x.1.1.1 tid ∗
          ⌜dyn_match ty vw x xc⌝ ∗ ty.(ty_gho_own) xc d g tid;
      ty_gho_res  … (the same, with ty_gho_res);                (* the resolved ownership *)
      ty_gho_pers … (the same, with ty_gho_pers);
      ty_shr κ x d g tid := ∃ ℭ ty vw xc, dyn_impl … ∗ ⌜dyn_match …⌝ ∗
          ty.(ty_shr) κ xc d g tid ∗ ty.(ty_gho_pers) xc d g tid;
      ty_meta := syn_meta _; ty_val := syn_val; ty_fval := syn_fval; … |}.

Laws (*expected*):
- The depth monotonicity laws are pointwise. `ty_gho_pers_impl` keeps the witness.
- **`ty_share`.** The persistent predicate's witness may differ from the borrowed one's, so the
  law does not use it.
  - `llftl_bor_acc_guarded` opens `&{κ}(∃ w, …)` with the guard, fixes `w`, copies
    `dyn_impl` and `ty_gho_pers xc` out, and closes at `ty_gho_own ty xc` (a derived
    `bor_exists`, about 25 lines).
  - Then the concrete `ty_share` runs with `κ ⊑ α ⊑ ty_lft ty`, in the same `d` steps.
  - No `▷` is needed in the ownership: `dyn_ty` has no type parameter, so there is no
    contractivity obligation.
- **`ty_share_res`.** The resolved ownership is held (not borrowed), so its witness is fixed
  directly and the concrete `ty_share_res` runs at it; the dead-lifetime part gives back the
  concrete resolved ownership, repackaged with the same witness. `ty_gho_res_of_own` and
  `ty_gho_pers_of_res` keep the witness.
- **`ty_shr_guard_proph`.** `ξl x = ξl x.2 = ξl xc` (morphism, `syn_type_morphism_ξl`). The
  concrete law applies with the `pers` and `shr` of the *same* witness, both in `ty_shr`.
- **Send / Sync.** `dyn_send : mk_send mk → Send (dyn_ty Tr α mk)`, and `dyn_sync` likewise.
  Rewrite under the existential with `⌜Send ty⌝`; `vtable_impl` is tid-independent.
- **Subtyping.** `dyn_subtype : lctx_lft_incl E L β α → mk' ≤ mk →
  subtype E L (dyn_ty Tr α mk) (dyn_ty Tr β mk') idₛ`. This gives the covariance of
  `dyn Tr + 'a` and the coercion `dyn Tr + Send → dyn Tr` (the same vtable).
  - The trait and the model are invariant.
  - Upcasting to a supertrait is out of scope.
- **Resolve.** `dyn_resolve : resolve E L (dyn_ty …) (const (const True))` (`resolve_just`).
  An optional trait-level resolve predicate on the model is listed in §11.
- **Not `Copy`** (`syn_nocell = false`), not `Sized`.
- **Composite pattern.** The impl `ty` may itself contain `Box<dyn_ty Tr …>` (for example a
  `Group` shape). That is fine: the existential is over already-defined types.

## 7. Layer 5: typing rules (`typing/dyn.v`, new)

### 7.1 Vtables

    vtable_ptr_ty Tr ty vw : type thin_ptrₛ   (plain: pt_gho l tid := vtable_impl Tr ty vw l tid; Copy, Send, Sync)

    Lemma type_vtable_alloc_instr Tr {ℭ} `{!Sized ℭ} (ty: type ℭ) vw ql E L I :
      typed_instr E L I (hzip_with (λ ms q, q ◁ᵥ fn_ptr_ty (impl_fn ms ty vw)) Tr.(tr_methods) ql)
        (VtableAlloc (ty_bsize ty) (ty_align ty) (MkTuple ql))
        (λ v, +[v ◁ᵥ vtable_ptr_ty Tr ty vw]) (λ post _, λ mask π, ∀ l, post -[l] mask π).

- `is_pow2` comes from `mty_align_pow2` (`ty_mty_wf`). `(al | sz)` is `mty_align_divide`
  (`lang/minirust.v:1160`).
- The method pointers come from `&ᶠ` (`type_fn_alloc_instr`). Copy them first to keep them.
- `Constant::VTablePointer(name)` translates to the pointer allocated once by `VtableAlloc` at the
  start of `main`, as `FnPointer` does (`minirust-ops.md`).

### 7.2 Unsizing (`ConstructWidePointer` as `MkTuple [p; vtable]`)

    dyn_of vtable ty vw x := ((vtable, ty_mty ty), default (FVTuple []) (ty.(ty_fval) x), vw ~~$ₛ x)

    Lemma type_unsize_dyn_shr_instr Tr α mk κ ty vw p q E L I :
      lctx_lft_incl E L α (ty_lft ty) → elctx_sat E L ty.(ty_E) →
      (mk_send mk → Send ty) → (mk_sync mk → Sync ty) →
      typed_instr E L I +[p ◁ᵥ &shr{κ} ty; q ◁ᵥ vtable_ptr_ty Tr ty vw] (MkTuple [p; q])
        (λ v, +[v ◁ᵥ &shr{κ} (dyn_ty Tr α mk)]) (λ post '-[a; vtable], post -[(a.1, dyn_of vtable ty vw a.2)]).

    Lemma type_unsize_dyn_own_instr … n : n = ty_bsize ty →
      typed_instr E L I +[p ◁ᵥ own_ty n ty; q ◁ᵥ vtable_ptr_ty Tr ty vw] (MkTuple [p; q])
        (λ v, +[v ◁ᵥ own_ty 0 (dyn_ty Tr α mk)])
        (λ post '-[a; vtable], post -[((bx_thin_ptr a, bx_fbs a), dyn_of vtable ty vw (bx_val a))]).

- The pointee bytes are unchanged. `vbytes_frz (dyn_ty …) l (dyn_of …) fbs ⊣⊢ bytes_frz ty l x fbs`
  holds by `frepr_dyn`, `mcells`, `lm_vmty LMDyn` and the new alignment conjunct. This is the
  analogue of `unsize_vbytes_frz` (`typing/unsize.v:63-67`).
- The ownership is only `⊢` (existential introduction, plus `vtable_impl` from `q`), so these are
  not `Unsize` instances (`typing/unsize.v:24`, which is `⊣⊢` and `PMLen`).
- As in MiniRust's `ConstructWidePointer`, the validity of the metadata is checked by the rule,
  not by a step (as for slices, `minirust-ops.md`).
- `&uniq` unsizing: see D8.

### 7.3 Method calls with a hidden `Self`

    Notation "letcalldyn: b := p .{ i } ql 'in' e" :=
      (let: "_vtable" := UnOp MetaOp p in let: "_m" := UnOp (VtableMethodOp i) "_vtable" in
       letcallptr: b := "_m" (UnOp ThinPtrOp p :: ql) in e).    (* p a path, evaluated 3 times *)

    Lemma type_letcall_dyn_shr Tr α mk i ms κ p ql ql' b e T T' trx tr E L Il ϝ' C :
      Tr.(tr_methods) !! i = Some ms → ms.(ms_recv) = RShr →
      Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L (InvCtx Il ϝ' AtomicClosed) →
      (∀ ϝ, elctx_sat (map (λ κ', ϝ ⊑ₑ κ') L.*1.*1 ++ E) L [ϝ ⊑ₑ κ]) →
      tctx_extract_ctx E L (p ◁ᵥ &shr{κ} (dyn_ty Tr α mk) +::
        hzip_with (λ _ ty q, q ◁ᵥ ty) (ms_ityl ms κ) ql') T T' trx →
      (∀ ret, typed_body E L (InvCtx Il ϝ' AtomicClosed) C (ret ◁ᵥ ms_oty ms κ +:: T')
        (subst' b ret e) tr) -∗
      typed_body E L (InvCtx Il ϝ' AtomicClosed) C T (letcalldyn: b := p.{i} ql in e)
        (trx ∘ (λ post '(r -:: adl) mask π, let '(al, dl) := psep adl in
           ms.(ms_spec) (λ v, tr post (v -:: dl)) (λ _ _, False) (r.2.2 -:: al) mask π)).

- **The proof cannot compose existing rules.** The concrete `Self` is existential, and a typing
  context is indexed by Coq-level syntactic types. So the proof works at the Iris level, from
  the semantics of `typed_body`:
  1. evaluate `p` to `VTuple [VPtr l; VPtr vtable]`;
  2. destruct the `&shr` ownership into the `dyn_ty` sharing predicate, which gives `ℭ`, `ty`,
     `vw`, `xc` and `vtable_impl` (so `vtable ↦ᵛᵗ`, `p_i ↦ᶠ f_i` and `□ fun_own (impl_fn ms ty vw)`);
  3. step `MetaOp`, `wp_vtable_method`, `FnLoad` and `ThinPtrOp`;
  4. rebuild `VPtr l ◁ᵥ &shr{κ} ty`: the bytes guard at `xc` equals the one at the dyn value
     (§7.2);
  5. apply the method's `typed_body` as `type_call_iris'` (`typing/function.v:250`) does (or
     `type_call_iris'` itself, on the concrete `fn` once it is reconstructed as a `◁ᶠ` element).
- **The specification matches.** The concrete specification at `(l, xc)` is `ms_spec` at
  `vw $ₛ vπ xc π = (vπ x π).2` (`syn_type_morphism_commutes`).
- **`&mut self` (`type_letcall_dyn_uniq`, stage 5).** The proof has to turn `&uniq{κ} dyn` (a)
  into `&uniq{κ} ty` (b), resolving
  `uniq_bor_future a π = ((vtable, m), vw $ₛ uniq_bor_future b π)`, which is a function.
  - This is `uniq_body_transform_bdep` (`typing/uniq_util.v:1857`; `uniq_body_transform_dep`,
    `:1926`, is its instance) with an *unsized* old type (it requires `Sized 𝔄`).
  - The new type `ty` is only known after opening the old payload (a dependent variant: the
    lemma's `ty'` is chosen inside the payload conversion).
  - The way back (concrete → dyn, the same witness) is an existential introduction.
  - The specification is `ms_spec` at `(a_cur.2, a_fut.2)`.
  - As implemented (stage 5, decision (A) of §11): `uniq_body_transform_gen` (unsized old
    type; the new current value chosen inside the payload conversion, so the concrete
    witness found in the borrow is used; the old value may depend on the depths of the final
    concrete value, which the trait object records). The concrete type and view come from a
    first opening of the borrow (`uniq_body_acc_lazy`); a second witness agrees through the
    pin. The end of the concrete borrow raises the depth by two (the trait object's
    ownership needs `S (S d₀) ≤ d`), paid with two cumulative receipts of the `MetaOp` step.
    The left inverse of the view on the prophecies of the final concrete value is the
    condition (A) (`view_proph_inj`, in `dyn_impl` for traits with an `&mut self` method,
    `tr_uniq`). The specification quantifies over the final model:
    `∀ fut, fut π = (uniq_bor_future a π).2 → ms_spec … (dyn_model (uniq_bor_current a), fut)`
    (the final model of the trait object agrees with that of the concrete borrow through
    the view only at the observed prophecy assignment).

### 7.4 Size, alignment, free

    Lemma type_size_of_val_dyn_instr … :   (* size_of_val(&*r) *)
      typed_instr E L I +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)] (UnOp (SizeOfOp LSDyn) (UnOp MetaOp p))
        (λ v, +[v ◁ᵥ int_ty usize; p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)])
        (λ post '-[a], post -[Z.of_nat (mty_size a.2.1.2); a]).
    (* type_align_of_val_dyn_instr likewise with mty_align *)

    Lemma type_delete_own_dyn_instr … n p :
      typed_instr E L I +[p ◁ᵥ own_ty n (dyn_ty Tr α mk)]
        (delete [UnOp (SizeOfOp LSDyn) (UnOp MetaOp p); UnOp (AlignOfOp LSDyn) (UnOp MetaOp p); UnOp ThinPtrOp p])
        (λ _, +[]) (λ post _, post -[]).

- The result is in range: `ty_vvalid` bounds the size by the address space.
- **Free.** The block is `own_blk n dyn x = ty_vsize = mty_size m = vtable_size` (`own_blk`, `typing/own.v:1034`).
  The alignment is `vtable_align = ty_align ty`, the alignment of the bytes. `delete` skips size 0
  (`lang/lib/new_delete.v:14-17`), as for `Box<[T]>` (`type_delete_own_slice_instr`,
  `typing/slice.v:145`). The concrete value is dropped unresolved (`resolve_just`): this is
  sound, but the prophecies inside are lost. MiniRust has no drop in vtables (§1); a destructor
  would be a trait method called first.

### 7.5 Places

- **`Box<dyn>` as an owned place.** `p ◁ₗown{n} OfTy (dyn_ty …)` through
  `tctx_own_to_oplace_gen` (`typing/place_own.v:347`), whose condition becomes
  `syn_sized 𝔄 ∨ syn_kind 𝔄 = MKLen ∨ syn_kind 𝔄 = MKVtable` (a weaker premise of a printed rule).
  Better: a predicate `fat_root 𝔄`, used at the sites listed in §2 that concern fat *roots*
  and whole-leaf sharing and borrowing (`place_own.v`, `place_proj_cases.v`, `place_puniq.v`
  and the invariants of `lpath.v`, `pctx_tree.v`, `pctx_acc.v`), not slice indexing.
  `oroot_ok` / `oroot_okm` (`typing/ltype.v:1633,5219`) get a disjunct for `MKVtable` with the
  value-dependent alignment (D7).
- **The leaf is opaque.** The dyn leaf at the root is shared or borrowed whole by the generic
  rules (`&*b`, `&mut *b`; `rofty_owned_share_at`, `typing/place_share.v:615`). There are no projections
  (no unfold rule exists for `dyn_ty`), no read, write or move (unsized). `PCell<dyn>` exists
  (§11): its cell id encodes the metadata of the trait object.
- **No dyn tails** (T5 kept): `gtail_meta` makes a struct with a dyn tail invalid.

## 8. Prophecies of `&mut dyn Tr`

| D1 option | final value of `&mut dyn` | `&mut T → &mut dyn` (lender `T`) | calls through `&mut dyn` |
|---|---|---|---|
| (a) `{𝔄 & ~~𝔄}` | not definable: `indep_interp_of_syn_type` / `proph_interp_of_syn_type` (`prophecy/syn_type.v:118` and the next fixpoint) are structural fixpoints, and `{𝔄 & ~~𝔄}` recurses on a non-subterm; a `{T: Type & T}` package fails the universe constraint (a semantic value lives in the universe of the package) and has no `vπ` | — | — |
| **(b) model `𝔐`** | `((vtable, m), model')`. The metadata is constant (`uniq_own_future_pmeta`, `typing/uniq_bor.v:416`; `uniq_bor_future_pmeta`, `typing/slice_uniq.v:72`), and the variable is constrained at `PMVtable` (`cbrel_inh`) | the old variable must be resolved to a *function* of the new one. `view` loses information, and a leaked borrow is never resolved (`constrained-prophecies.md` §1). The decision (§11, D8) relates the old variable *relationally*, `view (fut a) = (fut b).2` (a constrained prophecy, no retraction), and needs a vtable that pins the impl | resolve `ξ_dyn := ((vtable, m), view (π ξ_c))`, a function; needs the dependent transform (§7.3) |
| (c) closed world `dynₛ 𝔐 𝔄l` (a sum over the program's impls, as MiniRust's finite `vtables`) | `((vtable, m), inj_i c')`: the concrete final value | projection, as `UnsizeUniq` (`typing/unsize_uniq.v:26`) | a projection |

With (b), specifications only see `model'`. A method `scale(&mut self, k)` states
`fut = (k*w, k*h)` on the model, and the caller of `r.scale(2)` on `r: &mut dyn Shape` learns
the new model.

## 9. Box bytes (`box-bytes.md`)

- **The box value.** A `Box<dyn Shape>` value is `((l, bs), xd)`. `bs` are the *concrete* fancy
  bytes at `m` (`syn_vfbytes_ok xd bs`, `typing/bytes_layout.v:1223`: through `FVDyn`, this is
  `frepr R m bs fv`).
  - `Box<T> → Box<dyn>` keeps `bs`.
  - A borrow `&mut *b` gets the dyn leaf, whose final bytes are prophesied in `uniq_cellₛ`
    (`prophecy/syn_type.v:486`) and related by the length-only `pbrel`.
- **Abstraction leak.** The spec-level value of `Box<dyn>` contains `bs` and `fv`: the concrete
  representation. Two boxes with the same model are different values. Specifications should
  use `(bx_val x).2` (the model). Methods only see the model.
- **Freeing.** The free forgets `bs` (`bytes_own_forget`, `typing/own.v:407`, as for slices).

## 10. Examples (`typing/examples/dyn.v`)

```rust
trait Shape { fn area(&self) -> u32; fn scale(&mut self, k: u32); }
struct Rect { w: u32, h: u32 }   // model (w, h)
struct Square { s: u32 }         // model (s, s)
fn total(a: &dyn Shape, b: &dyn Shape) -> u32 { a.area() + b.area() }
fn sum2(xs: &[Box<dyn Shape>; 2]) -> u32 { xs[0].area() + xs[1].area() }
fn grow(b: &mut Box<dyn Shape>) { b.scale(2) }                    // stage 5
fn main() {
    let r = Rect { w: 2, h: 3 }; let s = Square { s: 4 };
    let t = total(&r, &s);                                        // 22
    let bs: [Box<dyn Shape>; 2] = [Box::new(r), Box::new(Square { s: 5 })];
    let u = sum2(&bs);                                            // 31
}
```

    Definition 𝔐shape := (Zₛ * Zₛ)%ST.
    Definition area_sig : method_sig 𝔐shape := MSig RShr [] (intₛ u32) (λ _, +[]) (λ _, int_ty u32)
      (λ _ post _ '-[m], λ mask π, int_in_range u32 (m.1 * m.2) ∧ post (m.1 * m.2) mask π).
    Definition scale_sig : method_sig 𝔐shape := MSig RUniq [intₛ u32] () (λ _, +[int_ty u32]) (λ _, unit_ty)
      (λ _ post _ '-[mm; k], λ mask π, int_in_range u32 (k * mm.1.1) ∧ int_in_range u32 (k * mm.1.2) ∧
         (mm.2 = (k * mm.1.1, k * mm.1.2) → post () mask π)).
    Definition shape_tr : trait_spec 𝔐shape := {| tr_methods := [area_sig; scale_sig] |}.
    Definition rect_vw : structₛ L [intₛ u32; intₛ u32] →ₛ 𝔐shape   (* -[w; h] ↦ (w, h); ξl = [] *)
    Definition square_vw : structₛ L [intₛ u32] →ₛ 𝔐shape           (* -[s] ↦ (s, s) *)
    Lemma rect_area_type : typed_val rect_area (impl_fn area_sig rect_ty rect_vw) (rect_area, ()).
    (* … rect_scale, square_area, square_scale *)
    Lemma total_type : typed_val total_f ((fn(∀ κ, ∅; &shr{κ} (dyn_ty shape_tr α mk0),
        &shr{κ} (dyn_ty shape_tr α mk0)) → int_ty u32) total_spec) (total_f, ()).
      (* two type_letcall_dyn_shr, type_add_unchecked_instr; spec: a.2.2 areas summed *)
    (* main: &ᶠ of the four methods; VtableAlloc 8 4 (MkTuple [ra; rs]), VtableAlloc 4 4 (…);
       type_unsize_dyn_shr_instr twice; letcall total; result 22 *)

- `sum2` uses `array_ty 2 (own_ty 0 (dyn_ty …))`: places into the array, then `&*xs[i]` at the
  fat root of each box (§7.5), then `type_letcall_dyn_shr`. `main` frees the boxes with
  `type_delete_own_dyn_instr`.
- A linked list of boxed shapes needs a recursive type and is left out. `sum2` already shows a
  heterogeneous collection.
- Language tests (`lang/minirust_tests.v`):
  - `VtableAlloc` then `VtableSizeOp` / `VtableMethodOp`;
  - a lookup through `addr_ptr a` or an offset pointer is stuck;
  - `FnLoad` of a vtable pointer is stuck, and `VtableSizeOp` of a function pointer is stuck.

## 11. Decisions

**D1. Representation of dyn.**
- (a) `{𝔄 & ~~𝔄}`: not definable (§8, first row).
- **(b) A model type `𝔐` with a view morphism (recommended).** It is open-world, allows the
  composite pattern, and keeps specifications abstract. Cost: `&mut T → &mut dyn` (D8), and
  `&mut dyn` calls need the dependent transform.
- (c) Closed world: `dynₛ 𝔐 𝔄l`, a sum over the impls (MiniRust's programs are closed). It has
  exact prophecies and unsizing as `UnsizeUniq`. But the impl list is in every dyn type
  (modularity recovered only by quantifying over it), and an impl cannot contain the dyn type
  itself (the syntactic type would be infinite).

**D2. How method specifications attach.**
- **(a) Recommended.** A `trait_spec` record of method signatures over the model. A vtable owns,
  for each method pointer, the persistent `fun_own` of `impl_fn`. No ghost state.
- (b) Store the impl (type and view) in ghost state keyed by the vtable (saved types, `laterO`).
  This is only needed for D8 (b).

**D3. Allocation.**
- **(a) Recommended.** A per-instruction `VtableAlloc` into the function heap, with entries as a sum.
- (a') A separate `st_vtables` map: duplicates `fns_ok`, `fn_addr_ok` and the `alloc_ok`
  conjuncts.
- (b) A static program table: with `function-pointers.md` stage 4, both together.

**D4. Size and alignment at runtime.** (a) state-reading operators (recommended); (b) a
lookup parameter on `un_op_eval`; (c) a three-word pointer (§3.4).

**D5. Scope.** No dyn tails (T5), no vtable cells (no aliasing model), no upcasting or
supertraits, no `dyn Any` / downcasting, no raw `*const dyn`. Only sized impls and object-safe
methods (`&self`, `&mut self`; `self: Box<Self>` can be added). Recommended as listed.

**D6. The fancy value of a trait object.**
- **(a) Recommended.** `FVDyn vtable m fv`, which keeps `syn_fval_pmeta` and the unique-borrow layer
  unchanged.
- (b) Carry the metadata separately in the `uniq` bodies (`rfbytes_pmeta`): refactor
  `uniq_util.v` instead.

**D7. Alignment.**
- **(a) Recommended.** The value-dependent alignment in `vbytes_*` / `oroot_ok` (§5).
- (b) A fixed alignment parameter of the trait object, `dynₛ 𝔐 al`, with impls of exactly that
  alignment: no refactor, but a restriction Rust does not have.

**D8. `&mut T → &mut dyn` with a concrete lender.**
- **(a) Recommended for now.** Not supported. `&mut dyn` comes from `Box<dyn>` (and dyn places)
  only; calls through it are stage 5.
- (b) A retraction `unview` (`unview ∘ view = id`, at both levels), plus a vtable that pins its
  impl: D2 (b) ghost agreement on `(ℭ, ty, view)`. Without pinning, the dyn body at the end
  of the borrow may be owned at a different type with the same vtable, and the lender's
  ownership cannot be rebuilt. Then this is an `UnsizeUniq`-shaped rule with
  `fut a = unview (fut b).2`.
- (c) Switch to D1 (c).

**D9. Marker traits.**
- **(a) Recommended.** Boolean flags `mk_send` / `mk_sync` in `dyn_ty`, as MiniRust's trait
  names include the markers. There is a subtyping that drops markers.
- (b) A general list of marker predicates on types.

**Decisions taken (user, 2026-12-13).**
- D1–D7 and D9: the recommended options, i.e. D1 (b), D2 (a), D3 (a), D4 (a), D5 as listed,
  D6 (a), D7 (a), D9 (a).
- D8: supported, with option (b) modified. There is no retraction `unview`, because requiring
  `unview ∘ view = id` would force `view` to be injective. Instead the lender's final value is
  related to the trait object's final model by `view (fut a) = (fut b).2`, in place of
  `fut a = unview (fut b).2`. The vtable still has to pin its impl (the ghost agreement on
  `(ℭ, ty, view)` described under D8 (b)); how that agreement is kept alongside D2 (a) is to be
  settled when D8 is implemented.
- The implementation is queued at the end of the queue.
- Forget of a `Box<dyn>` place: (a). Uninitialized trait-object memory keeps its metadata as a
  value: `ulm_car MKVtable = thin_ptr * mty`, `ulm_pmeta MKVtable (vtable, m) = PMVtable vtable m`, and `uninit_of` of
  a trait object is `(vtable, m)`, so that `syn_pmeta_uninit_of` holds for every type and
  `type_forget_oplace_uninit_gen_instr` is unchanged (the size of the uninitialized memory is
  `mty_size m`). `uninit_meta` of a trait object is then a valid layout of kind `MKVtable` (§5).
- PCell<dyn>: supported (B) (user, 2026-12-14), as Rust's `UnsafeCell<dyn Tr>`. The metadata
  of a trait object is its own cell metadata (`cell_meta (LMDyn u) = LMDyn u`, `lm_wfb` true):
  its MiniRust type is that of the concrete value, its static cell region is empty and its
  cells are in its fancy value. The id of a cell encodes a key `pcell_key g : nat * (thin_ptr * mty)`
  (the length of a slice and the metadata of a trait object; `Countable mty`), so that
  `pcell_pmeta MKVtable g = PMVtable` of the encoded metadata; a new cell gets a fresh id of the key of
  its contents (`cell_key`, `cell_id`). The cell is registered at `ty_vmty ty x = vtable_mty m`.
  The contents of a cell instance are the fancy value without the tag of a trait object
  (`fv_top`: the bytes of the concrete value; `cell_own`, `gmb_lend_uniq`). The printed PCell
  rules keep their statements (no premise on the kind).
- General principle (user, 2026-12-14): generic code must keep working for trait objects, so
  printed typing rules get no premise that excludes `dyn` (`syn_kind 𝔄 ≠ MKVtable`); the model
  is extended instead. Restrictions on internal lemmas are fine.
- D8 (user, 2026-12-14): option (a). `type_vtable_alloc_instr` allocates, at the location of the
  new vtable, a persistent ghost agreement (the *pin*): the syntactic type `ℭ` and the view
  `vw` exactly, and the semantic type through a saved predicate (its ownership, resolved
  ownership, persistent and sharing predicates) that agrees under a later. `vtable_impl`
  includes the pin; the ownership of a trait object holds the concrete ownership under a
  later. This gives `&mut T → &mut dyn` (with the relational specification
  `view (fut a) = (fut b).2`, no `unview`) and `dyn_subtype`.
- `box_size_expr` (user, 2026-12-14): for the layout of a trait object the size is the
  state-reading `VtableSizeOp` on the metadata of the box (not `#0`), so that a box of
  uninitialized trait-object memory is freed with the size of its vtable, as Rust's drop of a
  `Box<dyn>`.
- `ls_size_align_msize` (user, 2026-12-14): keeps the premise `syn_kind 𝔄 ≠ MKVtable` (the pure
  size function has no trait-object case); a stateful companion for `VtableSizeOp` is optional.
- Dyn tails (user, 2026-12-14): supported. This changes D5: structs whose unsized tail is a
  trait object (`struct S { x: u32, y: dyn Tr }`, `Box<S>`, `&S`, `&mut S`, unsizing from a
  sized struct whose last field is unsized to `dyn`). The stage-2 restriction (no well-formed
  metadata with a trait-object tail, `lm_wf`, `lm_wfb`, `gtail_meta`) is undone; the size and
  alignment of such a struct come from the vtable (MiniRust's `LayoutStrategy::Tuple { head,
  tail }` recursing into `TraitObject`), so the state-reading size and alignment operators
  handle a dyn tail (through `LMTail`), and the uninitialized and cell layouts with a dyn tail
  work (consistently with forget (a) and `PCell<dyn>` (B)). Places: projections to the sized
  head fields, and the dyn tail as an opaque leaf. Planned as a stage after stage 4 (§13).
- D4 (user, 2026-12-14): switched to (b), because of the dyn tails (the size of a struct with a
  dyn tail is not a top-level `ComputeSize` of a trait object). One `SizeOfOp ls` /
  `AlignOfOp ls`, as MiniRust's `ComputeSize` / `ComputeAlign`: `ls_size_align` takes the
  vtable lookup (as `compute_size_and_align(…, vtables)`), with a layout strategy of a trait
  object and the tail recursion into it, evaluated by a state-reading step (with
  `vtable_lookup σ`). `VtableSizeOp` / `VtableAlignOp` are removed (`VtableMethodOp` stays). `box_size_expr`
  needs no case for trait objects. `ls_size_align_msize` is restated for every type (at a
  valid vtable, through the lookup), without the premise `syn_kind 𝔄 ≠ MKVtable` if possible.
- `&T → &dyn` (user, 2026-12-14, second batch): the third option of the stage-4 findings. The
  rule `type_unsize_dyn_shr_instr` takes `lctx_lft_alive E L κ`; at the `MkTuple` step it
  opens the guard of the pointee's bytes (with the credits of `wp_persistent_time_receipt`)
  to extract `ty_fval x = Some fv`, and closes it. No precondition in the specification,
  `dyn_match` unchanged, the depth component of the value fixed (`(0, 0)`).
- `box_size_expr` without the dyn branch (user, 2026-12-14, second batch): option (a) of the
  stage-4 findings. A new law of the `type` record: the ownership of a value whose metadata
  is a trait-object metadata `PMVtable vtable m` owns (persistently) the vtable points-to
  `vtable ↦ᵛᵗ VTable (mty_size m) (mty_align m) _`. For a type whose kind is not `MKVtable` the
  obligation is vacuous (`syn_kind` computes); real proofs only for `dyn_ty` and the types over
  trait-object layouts (`uninit`, `PCell`, structs with a dyn tail). Uninitialized
  trait-object memory then carries its vtable, and `box_size_expr` is the plain `SizeOfOp` of
  the layout (no `lm_isvt`, no leak).
- `ls_size_align_msize` (user, 2026-12-14, second batch): keeps its premise.
- The vtable law (user, 2026-12-14, third batch): the formulation through `syn_vtables` is
  confirmed. `syn_vtables x` lists the trait-object metadata of a value outside pointers (trait
  objects, uninitialized memory and cells of a trait-object layout, the fields of `Π!` /
  `gstructₛ` values); the law of the `type` record is `ty_gho_pers_vtable : ty_gho_pers x d g tid
  -∗ syn_vtable_own x`. `syn_vtables`, `pm_vtables`, `vtable_own` and `syn_vtable_own` are printed definitions.
  The new fields of existing records and classes are confirmed: `st_gho_vtable` (`simple_type`),
  `pt_novts` (`plain_type`), `gt_novts` (`ghost_type`) and `syn_iso_vtables` (`Isoₛ`).
- Nested `Box<dyn>` places (user, 2026-12-14): option (b). The vtable of a trait-object root
  is carried in the facts of the own node (e.g. inside `oroot_fr`); `size_expr` gets a
  trait-object case (the state-reading `SizeOfOp` of D4 (b)); `lty_mfreeb` is not restricted
  for pointees of kind `MKVtable`; `oroot_ok` carries the value-dependent alignment for trait
  objects. Standing principle: no conditions that prohibit `dyn` on printed typing rules or
  definitions.
- Dyn tails (user, 2026-12-15): not part of the branch `vtables`. The stage-2 restriction stays
  for now (no well-formed metadata has a trait-object tail: `lm_wf`, `lm_wfb`, `gtail_meta`).
  Dyn tails come in a follow-up branch, with value-dependent tail offsets (option (a) of
  "Dyn tails: blocked on a design choice" in `vtables-handover.md`). This defers the dyn-tail
  part of the 2026-12-14 decision above.
- Follow-up, not in this branch (user, 2026-12-15): sharing the whole pointee of a box below a
  shared reference (`&**xs[i]`; `&**b` for `b: &Box<[i32]>`), needed for `sum2` (§10).
- Stage 5, `&mut dyn` method calls (user, 2026-12-15): option (A) of "Stage 5 and D8: blocked
  on a design choice" (`vtables-handover.md`). An impl of a trait that has a `&mut self`
  method must have a prophecy-injective view (`∀ xc, ∃ gp, ∀ π, gp (vw $ₛ vπ xc π) =
  vπ xc π`), a new condition of the printed `dyn_ty` through `dyn_impl`. It holds
  automatically for concrete types whose values carry no prophecy variable and for injective
  views.
- D8, `&mut T → &mut dyn` (user, 2026-12-15): postponed (not in the branch
  `vtables-followups`).

Findings of stage 3 (implementation, `typing/dyn.v`):
- The receiver of a method as seen by its specification is `recv_arg r 𝔐`: the current model
  for `&self`, the current model and the final model (a prophecy `proph_asn → 𝔐`) for
  `&mut self` (`recv_view`), since specifications take independent values (`predl`).
- `ty_share` of `dyn_ty` opens the borrow of the existential (`llftl_bor_acc_guarded`, the
  witness by `later_exist_except_0`) and closes it at the concrete ownership; the impl facts
  are under a later there, so the concrete `ty_share` runs after one step: the ownership at
  `(d, g)` requires `S d₀ ≤ d` for the recorded depth `d₀` (as `uniq_ty`), the sharing and the
  persistent predicates only `d₀ ≤ d`.
- The universe check of the existential over `type ℭ` inside `iProp Σ` passes.
- `dyn_subtype` (the lifetime bound and the markers) is not provable with D2 (a) alone: the
  backward wand of `type_incl` turns the ownership of `dyn Tr + 'β` (with any witness) back
  into that of `dyn Tr + 'α`, which needs `α ⊑ ty_lft ty` for that witness; it is only known
  for the original witness. With the impl pinned by the vtable (D8) the witness is the
  original one. `dyn_subtype` therefore moves to the D8 stage.

Findings of stage 2 (implementation):
- `type_delete_own_uninit_instr` (free a box of uninitialized memory of any layout) frees with
  MiniRust's `ComputeSize` of the layout (`SizeOfOp (lm_strategy lm)`), which is stuck at a
  vtable pointer. For the layout of a trait object (kind `MKVtable`, also a struct with a
  trait-object tail) the size expression `box_size_expr` is `#0`: uninitialized memory does
  not own its vtable, so the box is leaked (sound; a `Box<dyn>` is freed with its vtable by
  `type_delete_own_dyn_instr`, §7.4).
- The value of a trait object also records the depth `(d, g)` of the ownership of the concrete
  value (`~~(dynₛ 𝔐) = (thin_ptr * mty) * FValue * (nat * nat) * ~~𝔐`, `dyn_depth`), as the value
  of a unique borrow does: the depth monotonicity law of `ty_gho_own` gives back the
  ownership at the smaller depth through a wand that must work for whatever witness the
  existential has, which holds when the ownership at `(d, g)` is `⌜S d₀ ≤ d ∧ g₀ ≤ g⌝ ∗` the
  concrete ownership at the recorded `(d₀, g₀)`. The persistent and the sharing predicates
  quantify over the depth (bounded by `(d, g)`).

Further options, not needed for the first stages:
- a trait-level resolve predicate on the model (each impl proves
  `resolve E L ty (λ x, Φ (vw x))`), for prophecies inside dropped boxes;
- `self: Box<Self>` receivers.

## 12. Deviations from MiniRust (for `minirust-ops.md`)

- Vtables are allocated by an instruction (`VtableAlloc`), not at machine start; each `VtableAlloc` has
  a fresh address. `Constant::VTablePointer` translates as `FnPointer`.
- Methods are indexed by position. The vtable records no trait name, so there is no trait check
  on wide pointers. VerusBelt's `decode_value` is state-independent, so loads of wide dyn
  pointers do not check the vtable (`check_ptr`'s state-dependent part). The typing
  establishes it, as for the dereferenceability of safe pointers.
- There are no cells in vtables (no aliasing model).
- `ConstructWidePointer` is `MkTuple [p; vtable]`, with the check in the typing rule (as for
  slices).
- `ComputeSize` / `ComputeAlign` of a trait object are `SizeOfOp LSDyn` / `AlignOfOp LSDyn` (D4 (b)) on the
  metadata (and through the tail of a struct with a dyn tail).
- Unchanged from the function pointers: function and vtable pointers are non-null (`MPtr`),
  and there is no ABI check.

## 13. Staged plan

| stage | content | lines | risk |
|---|---|---|---|
| 1 language | `fn_entry`, `vtable`, `VtableAlloc` (+ OOM), `VtableSizeOp` / `VtableAlignOp` / `VtableMethodOp`, `UnOpVtableS`, `vtable_lookup`, `meta_cmp`; `PMVtable`, `MKVtable`, `vtable_fat_mty`, `LMDyn` (+ `lm_*`, `cell_meta`, `lm_wfb_nc`, `ulm_wfb` cases); `FVDyn` (+ `frepr`, `fv_cells`, `fv_unlift`, `fv_sub`, `mcells`, `gcells` and the other wildcard functions); `↦ᵛᵗ`, heap lemmas, WP lemmas, tests; the audit of the `if k is MKLen` tests (§2). Full rebuild | 900–1200 | medium: every `destruct` on `ptr_meta`, `meta_kind`, `layout_meta` and `FValue` gains a case; `rptrₛ MKVtable` appears |
| 2 syntactic type | `dynₛ` in every fixpoint and `FIX` proof of `syn_type.v` and `pbrel.v` (and the fixpoints on syntactic types of `typing/lstate.v`, `bytes_layout.v`), `syn_unsized`, `gtail_meta` (T5), `lm_wfb`; value-dependent alignment in `vbytes_*`, `oroot_ok` / `oroot_okm`, with `lm_vmty_align` and others restricted to non-dyn; `ls_size_align_lm` premise | 900–1200 | medium–high: the alignment refactor and `Qed` times |
| 3 semantic type | `typing/dyn.v`: `method_sig`, `trait_spec`, `impl_fn`, `vtable_impl`, `vtable_ptr_ty`, `dyn_ty` and its laws (derived `bor_exists`, `ty_share_res`), `Send` / `Sync`, subtyping, resolve | 600–800 | medium: `ty_share` through the existential; universes |
| 4 `&shr` / `Box` rules | `type_vtable_alloc_instr`, the two unsizing rules, `type_letcall_dyn_shr`, size/align, `type_delete_own_dyn_instr`; `fat_root` at the fat-root sites (§2, §7.5) | 900–1200 | medium–high: the hidden-`Self` proof (an Iris-level replay of `type_call_iris'`) and the place sites |
| 6 examples, docs | `typing/examples/dyn.v` (§10), `minirust-ops.md` rows (`VTablePointer`, `VTableMethodLookup`, `ComputeSize`), deviations, manifest (`!assumptions` lines) and `interface.md` | 400–600 | low |
| 5 `&mut dyn` calls | the dependent, unsized-old variant of `uniq_body_transform_bdep`; `type_letcall_dyn_uniq`; `grow` example | 700–1000 | **high**: `uniq_util.v` |
| D8 `&mut T → &mut dyn` | the impl pinned by the vtable (ghost agreement on `(ℭ, ty, view)`, §11), the unsizing rule of a unique borrow with the final value related by `view (fut a) = (fut b).2` (a constrained prophecy) | 600–1000 | **high**: impredicative ghost state, the constrained prophecy at the end of the borrow |

Order: 1 → full build → commit → 2 → 3 → 4 (each built and committed) → 6 (without `grow`) →
5 → D8. D1 (c) is not planned.

Public statements: the language definitions printed in `interface.md` (`head_step`, `un_op`,
`un_op_eval`, `meta_cmp`, `FValue`, `frepr`, `fv_cells`, `fv_unlift`, `ptr_meta`,
`meta_kind`, `layout_meta`, `ptr_value`, `ptr_val`, `pm_valid`, `lm_strategy`, `lm_wfb`,
`lm_wfb_nc`, `ulm_wfb`, the syntactic types and their interpretations, `oroot_ok`) gain
cases for the new constructors. The restricted lemmas of stage 2 (`lm_vmty_align`,
`syn_vmty_align`, `ty_vmty_align`, `ls_size_align_lm`, `vbytes_own_aligned`) are not printed.
`size_expr` (printed) keeps its two cases: a `Box<dyn>` inside a place is freed by
`type_delete_own_dyn_instr` on the box value, not by the place rules (which are stated for
sized pointees and slices).

Main risks:
- **Value-dependent alignment** (stage 2). It touches the core `vbytes_*` definitions of
  `own.v`, so many byte lemmas are re-proved. D7 (b) is the fallback.
- **Hidden `Self`** (stage 4). The call rule cannot be derived from `type_letcall_ptr`. It
  reproves the call from `typed_body`'s semantics at an existential type.
- **Stage 5** generalizes the most delicate lemma of the unique-borrow layer.
- **D8** needs saved types (impredicative ghost state) to pin the impl.
- **Universe check** of the existential over `type ℭ` (stage 3): expected fine.
