# Trait objects and vtables (design, 2026-11-22)

Status: **design only**, not implemented; decisions recorded in §11. Written on 2026-11-22 against the development as it was
then; it predates the union counting, cells and `EndLength` work, so names and line numbers may
be out of date. No `.v` file was changed and nothing was built. Paths are relative to
`src/lambda_verus/`, MiniRust paths to the `spec/` directory of the MiniRust repository. Claims marked *(expected)* are
about proofs that were not attempted.

Background: `function-pointers.md` (the function heap, `fn_ptr_ty`, `type_letcall_ptr`),
`layout-meta-and-slices.md` (`layout_meta`, fat pointers, §11 tails, T5), `box-bytes.md`
(pointee bytes in `Box<T>`), `constrained-prophecies.md` (prophecies fixed to a metadata),
`minirust-ops.md` (`VTablePointer`, `VTableMethodLookup` blocked).

## 0. Summary

- **Machine.** Vtables are zero-sized allocations in the existing function heap. Its entries
  become a sum, `FEFn f | FEVt vt`, so functions and vtables share one disjointness invariant
  (`fns_ok`, MiniRust's `overlaps`). A vtable is `VTable size align methods`, where the methods
  are function pointers. Three things are added:
  - a new instruction `VtAlloc sz al e`, made like `&ᶠ`;
  - three state-reading unary operators, `VtSizeOp`, `VtAlignOp` and `VtMethodOp i`
    (MiniRust's `ComputeSize` / `ComputeAlign` on a trait object, and `VTableMethodLookup`);
  - a persistent points-to `l ↦ᵛᵗ vt`.
- **Metadata and values.** These are new constructors:
  - `meta_kind MKVt`, with the wide pointer `(MPtr, MPtr)` as its MiniRust type;
  - `ptr_meta PMVt vt m`: the vtable pointer, plus a *ghost* MiniRust type `m` of the concrete
    pointee, which is not part of the runtime value;
  - `layout_meta LMDyn`, whose value-dependent type is `m`;
  - `FValue FVDyn vt m fv`: the fancy value of a trait object, the concrete one tagged with
    its metadata, so that, as for every type, the fancy value determines the metadata.
- **The syntactic type** is `dynₛ 𝔐`, where `𝔐` is the **model type** of the trait (D1 (b),
  Verus-style). Its independent value is `((vt, m), fv, model)`; its prophetic value is
  `((vt, m), model)`. A trait is a Coq record of method signatures whose specifications are
  stated on the model (D2). An impl is a type `ty : type ℭ` with a view morphism `ℭ →ₛ 𝔐`.
- **The semantic type** `dyn_ty Tr α mk` (`dyn Tr + 'α`, plus the marker traits `mk`) owns its
  value as follows:

      ∃ ℭ (ty: type ℭ) (vw: ℭ →ₛ 𝔐) xc, vt_impl Tr ty vw vt ∗ impl facts ∗ ⌜x matches xc⌝ ∗ ty_gho_own ty xc

  This is an Iris existential over Iris types; no ghost state is needed.
- **Rules.** The rules are:
  - vtable creation `type_vt_alloc_instr`;
  - unsizing `&T → &dyn`, `Box<T> → Box<dyn>` (`MkTuple [p; vt]`);
  - method calls through `&dyn` with a hidden `Self` (`type_letcall_dyn_shr`): the rule opens
    the existential inside its proof and calls the concrete method through `fn_ptr_ty`;
  - `size_of_val` / `align_of_val`, the free of a `Box<dyn>`, `Send` / `Sync`, and the
    lifetime subtyping of `dyn Tr + 'a`;
  - `Box<dyn>` as an owned place whose root is an opaque leaf (`&*b`, `&mut *b`).
- **Hard parts.** These need decisions:
  - calls through `&mut dyn` need a dependent variant of `uniq_body_transform_dep` (the new
    type is only known after opening the payload);
  - `&mut T → &mut dyn` needs the vtable to *pin* its impl, which means impredicative ghost
    state (D8). The recommendation is to defer it.
- **Estimate:** about 4,000 lines in six stages (§12); stage 1 needs a full rebuild.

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
  (`lang/lang.v:170-174`).
- **Function allocations.**
  - `FnAllocS` / `FnAllocOomS` / `FnLoadS` (`lang/lang.v:646-660`).
  - `fn_addr_ok`, `block_unused` (`:359-366`); `alloc_ok` avoids function blocks and addresses
    (`:351-354`).
  - `fns_ok` (`lang/heap.v:72-77`) is polymorphic in the entry. `l ↦ᶠ f` (`lang/heap.v:1275`).
- **Unary operators.** `UnOpS` evaluates the pure `un_op_eval` (`lang/lang.v:599-601`,
  `lang/minirust_ops.v:304-320`). `lay_strategy` has no trait objects: "Trait objects (vtables)
  are not supported" (`lang/minirust_ops.v:251-258`). `meta_cmp` compares only `VInt` lengths
  (`:171-175`).
- **Metadata.**
  - `ptr_meta := PMThin | PMLen n`, `meta_kind := MKThin | MKLen` (`lang/minirust.v:3396-3397`).
  - `layout_meta := LMSized | LMSlice | LMTail | LMInvalid` (`:3420-3424`).
  - `lm_align` is value-independent: "it does not depend on the value, also for an unsized
    type" (`:3476-3481`). `lm_vmty_align` (`:3521`) states that the alignment of the
    value-dependent MiniRust type is `lm_align`.
- **Syntactic types** (`prophecy/syn_type.v`):
  - `syn_kind` (`:1067-1072`), `syn_pmeta` (`:1107-1115`);
  - `fat_mty := (MPtr, MInt usize)`, `ptr_mty` (`:1117-1118`), `ptr_value`, `ptr_val`
    (`:1120-1131`);
  - `syn_meta` (`:1179-1197`), `syn_val` (`:1282`), `syn_fval` (`:1313`), `syn_nocell`
    (`:1351`), `sem_pmeta` (`:1521`).
  - **`syn_fval_pmeta`** (`:1330`): values with the same fancy value have the same metadata.
    The unique borrows rely on it (`rfbytes_pmeta`, `typing/uniq_util.v:631-633`;
    `typing/gmb_uniq.v:165,172`; `ty_vmty_fval`, `typing/own.v:941-945`).
  - Morphisms `𝔄 →ₛ 𝔅` commute with `vπ` and preserve `ξl` (`:2344-2350`).
- **The `type` record** (`typing/type.v:397`) fixes the metadata, the MiniRust value and the
  fancy value from the syntactic type (`ty_meta_eq`, `:429`).
  - `ty_vvalid`, `pm_valid` (`:588-597`).
  - `Send` / `Sync` are tid-independence classes (`:1596-1608`).
  - `resolve_just` resolves any type with `True` (`:1742`).
- **Pointee bytes.** A pointer owns its pointee's bytes at the value-dependent MiniRust type
  (`vbytes_own` / `vbytes_frz`, `typing/own.v:871-878`), aligned to the *static* `ty_align ty`.
  `own_ty` owns `vbytes_frz` at exactly the box bytes, a freeable block `own_blk` (the
  value-dependent size for an unsized pointee) and the validity `ty_vvalid`
  (`typing/own.v:1071, 1096-1115`).
- **Unsizing.**
  - `Unsize ty ty' n f` (`typing/unsize.v:24-35`) is stated for a length `PMLen n` and *equal*
    ownership (`⊣⊢`).
  - The unique-borrow version is `UnsizeUniq` (`typing/unsize_uniq.v:26-36`), built on
    `uniq_body_transform_dep` (`typing/uniq_util.v:2523`). That lemma needs `Sized` of the
    old type.
- **Function pointers.** `fn_ptr_ty` (`typing/fn_ptr.v:33-37`), `type_letcall_ptr`
  (`typing/fn_ptr.v:169`), the specifications `fn_spec` (`typing/function.v:100`) and the
  function type `fn` (`typing/function.v:128-142`).
- **Fat roots of owned places.**
  - `tctx_own_to_oplace_gen` requires `syn_sized 𝔄 ∨ syn_kind 𝔄 = MKLen`
    (`typing/place_root.v:35-37`).
  - `oroot_ok` uses the static `syn_align 𝔄` (`typing/ltype.v:1138-1141`).
  - There are about 40 `= MKLen` tests in the typing layer (`grep -rn "= MKLen"`).
- **No `bor_exists`.** There is no `bor_exists` lemma. `llftl_bor_acc_guarded`
  (`lifetime/lifetime_full.v:2113-2121`) opens a borrow and closes it at another proposition,
  which derives it.

What is missing:
- a vtable store;
- the vtable meta kind;
- a dyn layout, syntactic type and semantic type;
- unsizing to dyn, method calls, `Box<dyn>` free, markers;
- dyn tails (T5, `layout-meta-and-slices.md:1637`), which stay excluded.

## 3. Layer 1: machine state, operations, WP

### 3.1 Vtables in the function heap (D3)

    Record vtable := VTable { vt_size : nat; vt_align : nat; vt_methods : list loc }.
    Inductive fn_entry := FEFn (f : val) | FEVt (vt : vtable).
    (* st_fns : gmap block (Z * fn_entry) *)

- `FnAllocS` inserts `FEFn`. `FnLoadS` requires `Some (l.2, FEFn f)`.
- `fn_addrs_free`, `fn_addr_ok`, `block_unused` and `fns_ok` are unchanged: they ignore the
  entry. So a vtable address is valid, distinct from every function and vtable address, and
  not inside a data allocation; data allocations avoid it. This is MiniRust's `overlaps` for
  all zero-sized allocations together (the same reasoning as `function-pointers.md` §3.1).
- The methods are **function pointers**, as in MiniRust (`methods: Map<_, FnName>`, looked up in
  `fn_ptrs`). They are indexed by position (deviation: no `TraitMethodName`).

### 3.2 Expressions and steps

    | VtAlloc (sz al : nat) (e : expr)                       (* context VtAllocCtx sz al *)

    | VtAllocS sz al ms b a σ :
        is_pow2 al → (al | sz) → block_unused σ b → fn_addr_ok σ a →
        head_step (VtAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ [] (MLit (VPtr (b, a)))
          (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEVt (VTable sz al ms))]> σ.(st_fns))) []
    | VtAllocOomS sz al ms σ :
        is_pow2 al → (al | sz) → (¬ ∃ a, fn_addr_ok σ a) →
        head_step (VtAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ [] (VtAlloc …) σ []

    Definition vt_lookup (σ : state) (l : loc) : option vtable :=
      match σ.(st_fns) !! l.1 with Some (a, FEVt vt) => if decide (a = l.2) then Some vt else None
                                  | _ => None end.

    (* un_op gets VtSizeOp | VtAlignOp | VtMethodOp (i : nat); un_op_eval is None on them *)
    Definition vt_op_eval (vtl : loc → option vtable) (op : un_op) (v : Value) : option Value :=
      match op, v with
      | VtSizeOp, VPtr l => (λ vt, VInt (vt_size vt)) <$> vtl l
      | VtAlignOp, VPtr l => (λ vt, VInt (vt_align vt)) <$> vtl l
      | VtMethodOp i, VPtr l => vt ← vtl l; VPtr <$> vt_methods vt !! i
      | _, _ => None end.
    | UnOpVtS op v v' σ : vt_op_eval (vt_lookup σ) op v = Some v' →
        head_step (UnOp op (MLit v)) σ [] (MLit v') σ []

- The vtable operand is a single `MkTuple` of method pointers, so it needs one evaluation
  context.
- The `is_pow2` and `(al | sz)` premises are MiniRust's program well-formedness. Without
  them `VtAlloc` is stuck (it is not created by an ill-formed program).
- A vtable lookup needs the exact thin pointer (block and address), as `vtable_from_ptr`
  compares the whole `ThinPointer`.
- `VtMethodOp` does not check that the method pointer is a function. A non-function there
  only makes the later `FnLoad` stuck. MiniRust cannot express such a vtable.
- `meta_cmp` gets `VPtr a, VPtr b => Some (Z.compare a.2 b.2)` (`operators.md:347`).
- `pure_un_op` (`lang/lifting.v:493`) keeps its statement. Its `inv_head_step` gets one more
  case, refuted by `un_op_eval = Some`.

### 3.3 Heap and WP

- `l ↦ᵛᵗ vt := l.1 ↪[heap_fns_name]□ (l.2, FEVt vt)`. It is persistent and timeless.
  `l ↦ᶠ f` becomes `… (l.2, FEFn f)`.
- New heap lemmas: `heap_vt_alloc`, `heap_vt_lookup` (`⌜vt_lookup σ l = Some vt⌝`), and
  `heap_vt_valid`. `heap_fn_addr_ne` / `heap_fn_data_ne` are generalized to any entry.
- New WP lemmas: `wp_vt_alloc` (Löb for the OOM step, as `wp_fn_alloc`, `lang/lifting.v:817`),
  `wp_vt_size`, `wp_vt_align`, `wp_vt_method` (`{{{ l ↦ᵛᵗ vt ∗ ⌜vt_methods vt !! i = Some m⌝ }}}`).
- `lang/races.v`: there are no new accesses, so nothing changes.

### 3.4 D4: where size and alignment come from

| option | runtime | model |
|---|---|---|
| **(a) recommended**: state-reading operators `VtSizeOp`/`VtAlignOp` on the metadata | the vtable, as `compute_size_and_align(…, vtables)` | the ghost `m` of `PMVt vt m`, linked to the vtable by the dyn ownership |
| (b) `ls_size_align` parameterized by the lookup, used by `UnOpS` with `vt_lookup σ` | the same, more literal | the same; every `un_op_eval` use changes (26 sites) |
| (c) size and alignment in the wide pointer (three words) | no state read | deviation in the value of wide pointers |

There is no `LSDyn`: with T5 kept, `ComputeSize` of a trait object only occurs at the top
level, where it is `VtSizeOp (MetaOp p)`.

## 4. Layer 2: values, bytes, metadata

    Inductive ptr_meta := PMThin | PMLen (n : nat) | PMVt (vt : loc) (m : mty).
    Inductive meta_kind := MKThin | MKLen | MKVt.
    Definition vt_fat_mty : mty := MTuple [(0, MPtr); (PTR_SIZE, MPtr)] (2 * PTR_SIZE) PTR_ALIGN.
    ptr_mty MKVt = vt_fat_mty
    ptr_value l (PMVt vt _) = VTuple [VPtr l; VPtr vt]
    ptr_val l (PMVt vt m) = Some (ptr_value …)  iff ptr_valid l ∧ ptr_valid vt
    pm_valid (PMVt vt m) := ptr_valid vt;   pm_mval (PMVt vt _) := VPtr vt

- **The ghost `m`.** `m` is the MiniRust type of the concrete pointee. The model needs it for
  the value-dependent MiniRust type (`lm_vmty`, hence the bytes that the pointer owns). It is
  not part of the runtime value: `ptr_value` drops it, so `ptr_value` is not injective in `pm`.
  No lemma needs that: `ptr_val_Some` (`typing/bytes_layout.v:35`) only goes from `pm` to the
  value.
- **Null niche.** The vtable component is `MPtr`, which is non-null. `Option<&dyn Tr>` keeps
  the null niche at offset 0.
- **Raw pointers.** `*const dyn Tr` (`rptrₛ MKVt`) is out of scope. Its value would need an
  `m` that bytes cannot determine.
- **The fancy value of a trait object (D6).** `FValue` gets `FVDyn (vt : loc) (m : mty)
  (fv : FValue)`, with:
  - `frepr_dyn : frepr R m fbs fv → frepr R m fbs (FVDyn vt m' fv)`;
  - `mcells m (FVDyn _ _ fv) = mcells m fv` (`prophecy/syn_type.v:2559`);
  - `fv_cells` passes through; `fv_unlift (FVDyn …) = None`.

  So the bytes of a trait object are exactly the concrete bytes, and `syn_fval_pmeta` holds:
  the tag carries the metadata. `fv_sub` / `fv_upd` (places) need no case, since a dyn object
  is never projected.

## 5. Layer 3: layout

    | LMDyn                                   (* layout_meta *)
    lm_kind LMDyn = MKVt;  lm_sized LMDyn = false;  lm_mty LMDyn = never_mty 1;  lm_align LMDyn = 1
    lm_vmty LMDyn (PMVt _ m) = m;  lm_vmty LMDyn _ = never_mty 1
    lm_cells LMDyn = [];  lm_pbytes LMDyn = PBAny 0;  cell_meta LMDyn = LMDyn
    lm_wf LMDyn = True;  lm_wfb LMDyn = false        (* no PCell<dyn> *)
    gtail_meta: a dyn tail gives LMInvalid MKVt      (* T5: a struct with a dyn tail has no values *)
    slice_meta LMDyn = LMInvalid MKLen               (* [dyn Tr] is invalid, unchanged code *)

- **Alignment is value-dependent (D7).** `lm_vmty_align` (`lang/minirust.v:3521`) becomes
  `lm ≠ LMDyn → …`, and `syn_vmty_align` (`prophecy/syn_type.v:1602`) gets
  `syn_kind 𝔄 ≠ MKVt`.
  - The alignment conjunct of `vbytes_own` / `vbytes_frz` (`typing/own.v:871-878`) becomes
    `loc_aligned l (mty_align (ty_vmty ty x))`. For every existing type it is `ty_align ty`
    (lemma); for dyn it is the concrete alignment.
  - Likewise in `oroot_ok` (`typing/ltype.v:1140`).
  - Uses: `ty_vmty_align` 2, `lm_vmty_align` 8, `syn_vmty_align` 4. `ty_align` has 125 uses,
    almost all at sized types, which are unchanged.
- **`lm_valid LMDyn = True`.** Dyn objects have values. So `ls_size_align_lm`
  (`lang/minirust_ops.v:344`) gets the premise `lm_kind lm ≠ MKVt`. `lm_strategy LMDyn` is a
  dummy, never used.
- **Cells.** As for slices, the static cell region is `[]`, and the cells are in the fancy
  value. There is no `UnsafeCellStrategy::TraitObject` table (no aliasing model, D5).

## 6. Layer 4: the syntactic and the semantic type

### 6.1 `dynₛ 𝔐` (D1 (b))

    | dynₛ (𝔐 : syn_type)
    ~~(dynₛ 𝔐)        = ((loc * mty) * FValue) * ~~𝔐        (* metadata, concrete fval, model *)
    proph (dynₛ 𝔐)    = (loc * mty) * 𝔐
    vπ (dm, fv, xm) π = (dm, vπ xm π);   ξl (_, xm) = ξl xm
    syn_kind = MKVt;  syn_pmeta ((vt, m), _, _) = PMVt vt m;  sem_pmeta ((vt, m), _) = PMVt vt m
    syn_meta = LMDyn;  syn_val = None;  syn_fval ((vt, m), fv, _) = Some (FVDyn vt m fv)
    syn_nocell = false;  inh_syn_type (dynₛ 𝔐) = inh_syn_type 𝔐
    pbrel (dm, _) fbs := length fbs = mty_size dm.2

- **Cases to add.** Every fixpoint of `prophecy/syn_type.v` gets a case, as for any new
  constructor (about 15: `abstracted_syn_type`, `syn_abstract`, `syn_bx_erase` / `bx_erase`
  (through the model), `syn_nobox`, `syn_type_beq`, `inh_syn_type'`, …). Every
  `fix FIX; destruct 𝔄` proof gets a case.
- **`pbrel` is weak.** It only fixes the length. This is sound: `pbrel_repr` only needs the
  relation to contain the represented bytes. It is enough for the byte prophecy of a `&mut dyn`
  (`cbrel_inh` at `PMVt`, `typing/uniq_bor.v:390-393`). The concrete bytes are invisible to the
  model, as intended.
- `sem_pmeta_vπ` and `syn_fval_pmeta` hold by computation.

### 6.2 Traits, methods, impls (D2)

    Inductive recv := RShr | RUniq.                                (* &self, &mut self *)
    Definition recv_model r 𝔐 := if r is RShr then 𝔐 else (𝔐 * 𝔐)%ST.   (* current, final *)
    Record method_sig (𝔐: syn_type) := MSig {
      ms_recv: recv; ms_args: syn_typel; ms_ret: syn_type;
      ms_ityl: lft → typel ms_args; ms_oty: lft → type ms_ret;     (* at the receiver lifetime *)
      ms_spec: fn_spec (recv_model ms_recv 𝔐 :: ms_args) ms_ret () }.
    Record trait_spec 𝔐 := { tr_methods: list (method_sig 𝔐) }.

    (* the function type of method ms at the impl (ty, vw) *)
    Definition impl_fn ms {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) : type (exec_funₛ ()) :=
      fn false (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) (recv_ty ms.(ms_recv) κ ty +:: ms_ityl κ) (ms_oty κ) _)
        (λ _ post pu '(r -:: al), ms_spec () post pu (recv_view vw r -:: al)).
      (* recv_ty RShr κ ty = &shr{κ} ty, recv_view vw (l, x) = vw $ₛ x;
         recv_ty RUniq κ ty = &uniq{κ} ty, recv_view vw (x, x') = (vw $ₛ x, vw $ₛ x') *)

    Definition vt_impl Tr ty vw vt tid : iProp Σ :=
      ∃ ps, vt ↦ᵛᵗ VTable (ty_bsize ty) (ty_align ty) ps ∗
        [∗ list] p; ms ∈ ps; Tr.(tr_methods), ∃ f, p ↦ᶠ f ∗ □ fun_own (impl_fn ms ty vw) ((f, ())) tid f.

- **Object safety.** The method arguments and the result do not mention `Self` (Rust's object
  safety): only the receiver does. That is why `ms_ityl` / `ms_oty` are fixed by the trait.
- **Specifications are on the model.** The impl is proven once against `impl_fn` (`typed_val`
  of each method, as `inc_type` in `typing/examples/fn_ptr.v`).
- **No ghost state.** `vt_impl` is persistent, since the function ownership is.
  `fun_own (fn …)` does not depend on `tid` (`fn_ptr_send`, `typing/fn_ptr.v:49`).
- **Impredicativity** (survey D2). `dyn_ty` quantifies over `type ℭ`, which contains `iProp Σ`,
  inside an `iProp Σ`. This is the usual Iris impredicative existential (as `∃ P : iProp Σ`); it
  needs no saved predicates *(expected: universe check)*. Ghost storage of types (saved
  `typeO`) is only needed to pin an impl to a vtable (D8).

### 6.3 `dyn_ty`

    Record markers := { mk_send: bool; mk_sync: bool }.
    Definition dyn_match {ℭ} (ty: type ℭ) vw (x: ~~(dynₛ 𝔐)) (xc: ~~ℭ) : Prop :=
      syn_sized ℭ ∧ x.1.1.2 = ty_mty ty ∧ ty.(ty_fval) xc = Some x.1.2 ∧ x.2 = vw ~~$ₛ xc.
    Definition dyn_impl Tr α mk ty vw vt tid : iProp Σ :=
      vt_impl Tr ty vw vt tid ∗ α ⊑ ty_lft ty ∗ elctx_interp ty.(ty_E) ∗
      ⌜mk_send mk → Send ty⌝ ∗ ⌜mk_sync mk → Sync ty⌝.

    Program Definition dyn_ty {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) : type (dynₛ 𝔐) := {|
      ty_lfts := [α]; ty_E := [];
      ty_gho_own x d g tid := ∃ ℭ ty vw xc, dyn_impl Tr α mk ty vw x.1.1.1 tid ∗
          ⌜dyn_match ty vw x xc⌝ ∗ ty.(ty_gho_own) xc d g tid;
      ty_gho_res  … (the same, with ty_gho_res);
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
- **`ty_shr_guard_proph`.** `ξl x = ξl x.2 = ξl xc` (morphism, `syn_type_morphism_ξl`). The
  concrete law applies with the `pers` and `shr` of the *same* witness, both in `ty_shr`.
- **Send / Sync.** `dyn_send : mk_send mk → Send (dyn_ty Tr α mk)`, and `dyn_sync` likewise.
  Rewrite under the existential with `⌜Send ty⌝`; `vt_impl` is tid-independent.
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

    vt_ptr_ty Tr ty vw : type locₛ   (plain: pt_gho l tid := vt_impl Tr ty vw l tid; Copy, Send, Sync)

    Lemma type_vt_alloc_instr Tr {ℭ} `{!Sized ℭ} (ty: type ℭ) vw ql E L I :
      typed_instr E L I (hzip_with (λ ms q, q ◁ᵥ fn_ptr_ty (impl_fn ms ty vw)) Tr.(tr_methods) ql)
        (VtAlloc (ty_bsize ty) (ty_align ty) (MkTuple ql))
        (λ v, +[v ◁ᵥ vt_ptr_ty Tr ty vw]) (λ post _, λ mask π, ∀ l, post -[l] mask π).

- `is_pow2` comes from `mty_align_pow2` (`ty_mty_wf`). `(al | sz)` is `mty_align_divide`
  (`lang/minirust.v:1160`).
- The method pointers come from `&ᶠ` (`type_fn_alloc_instr`). Copy them first to keep them.
- `Constant::VTablePointer(name)` translates to the pointer allocated once by `VtAlloc` at the
  start of `main`, as `FnPointer` does (`minirust-ops.md`).

### 7.2 Unsizing (`ConstructWidePointer` as `MkTuple [p; vt]`)

    dyn_of vt ty vw x := ((vt, ty_mty ty), default (FVTuple []) (ty.(ty_fval) x), vw ~~$ₛ x)

    Lemma type_unsize_dyn_shr_instr Tr α mk κ ty vw p q E L I :
      lctx_lft_incl E L α (ty_lft ty) → elctx_sat E L ty.(ty_E) →
      (mk_send mk → Send ty) → (mk_sync mk → Sync ty) →
      typed_instr E L I +[p ◁ᵥ &shr{κ} ty; q ◁ᵥ vt_ptr_ty Tr ty vw] (MkTuple [p; q])
        (λ v, +[v ◁ᵥ &shr{κ} (dyn_ty Tr α mk)]) (λ post '-[a; vt], post -[(a.1, dyn_of vt ty vw a.2)]).

    Lemma type_unsize_dyn_own_instr … n : n = ty_bsize ty →
      typed_instr E L I +[p ◁ᵥ own_ty n ty; q ◁ᵥ vt_ptr_ty Tr ty vw] (MkTuple [p; q])
        (λ v, +[v ◁ᵥ own_ty 0 (dyn_ty Tr α mk)])
        (λ post '-[a; vt], post -[((bx_loc a, bx_fbs a), dyn_of vt ty vw (bx_val a))]).

- The pointee bytes are unchanged. `vbytes_frz (dyn_ty …) l (dyn_of …) fbs ⊣⊢ bytes_frz ty l x fbs`
  holds by `frepr_dyn`, `mcells`, `lm_vmty LMDyn` and the new alignment conjunct. This is the
  analogue of `unsize_vbytes_frz` (`typing/unsize.v:63-67`).
- The ownership is only `⊢` (existential introduction, plus `vt_impl` from `q`), so these are
  not `Unsize` instances (`typing/unsize.v:24`, which is `⊣⊢` and `PMLen`).
- As in MiniRust's `ConstructWidePointer`, the validity of the metadata is checked by the rule,
  not by a step (as for slices, `minirust-ops.md`).
- `&uniq` unsizing: see D8.

### 7.3 Method calls with a hidden `Self`

    Notation "letcalldyn: b := p .{ i } ql 'in' e" :=
      (let: "_vt" := UnOp MetaOp p in let: "_m" := UnOp (VtMethodOp i) "_vt" in
       letcallptr: b := "_m" (UnOp ThinPtrOp p :: ql) in e).    (* p a path, evaluated 3 times *)

    Lemma type_letcall_dyn_shr Tr α mk i ms κ p ql ql' b e T T' trx tr E L I C :
      Tr.(tr_methods) !! i = Some ms → ms.(ms_recv) = RShr → lctx_lft_alive E L κ → … →
      tctx_extract_ctx E L (p ◁ᵥ &shr{κ} (dyn_ty Tr α mk) +::
        hzip_with (λ _ ty q, q ◁ᵥ ty) (ms_ityl ms κ) ql') T T' trx →
      (∀ ret, typed_body E L I C (ret ◁ᵥ ms_oty ms κ +:: T') (subst' b ret e) tr) -∗
      typed_body E L I C T (letcalldyn: b := p.{i} ql in e)
        (trx ∘ (λ post '(r -:: adl), let '(al, dl) := psep adl in
           ms.(ms_spec) () (λ v, tr post (v -:: dl)) (λ _ _, False) (r.2.2 -:: al))).

- **The proof cannot compose existing rules.** The concrete `Self` is existential, and a typing
  context is indexed by Coq-level syntactic types. So the proof works at the Iris level, from
  the semantics of `typed_body`:
  1. evaluate `p` to `VTuple [VPtr l; VPtr vt]`;
  2. destruct the `&shr` ownership into the `dyn_ty` sharing predicate, which gives `ℭ`, `ty`,
     `vw`, `xc` and `vt_impl` (so `vt ↦ᵛᵗ`, `p_i ↦ᶠ f_i` and `□ fun_own (impl_fn ms ty vw)`);
  3. step `MetaOp`, `wp_vt_method`, `FnLoad` and `ThinPtrOp`;
  4. rebuild `VPtr l ◁ᵥ &shr{κ} ty`: the bytes guard at `xc` equals the one at the dyn value
     (§7.2);
  5. apply the method's `typed_body` as `type_call_iris'` (`typing/function.v:239`) does.
- **The specification matches.** The concrete specification at `(l, xc)` is `ms_spec` at
  `vw $ₛ vπ xc π = (vπ x π).2` (`syn_type_morphism_commutes`).
- **`&mut self` (`type_letcall_dyn_uniq`, stage 5).** The proof has to turn `&uniq{κ} dyn` (a)
  into `&uniq{κ} ty` (b), resolving
  `uniq_bor_future a π = ((vt, m), vw $ₛ uniq_bor_future b π)`, which is a function.
  - This is `uniq_body_transform_dep` (`typing/uniq_util.v:2523`) with an *unsized* old type
    (it requires `Sized 𝔄`).
  - The new type `ty` is only known after opening the old payload (a dependent variant: the
    lemma's `ty'` is chosen inside the payload conversion).
  - The way back (concrete → dyn, the same witness) is an existential introduction.
  - The specification is `ms_spec` at `(a_cur.2, a_fut.2)`.

### 7.4 Size, alignment, free

    Lemma type_size_of_val_dyn_instr … :   (* size_of_val(&*r) *)
      typed_instr E L I +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)] (UnOp VtSizeOp (UnOp MetaOp p))
        (λ v, +[v ◁ᵥ int_ty usize; p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)])
        (λ post '-[a], post -[Z.of_nat (mty_size a.2.1.2); a]).
    (* type_align_of_val_dyn_instr likewise with mty_align *)

    Lemma type_delete_own_dyn_instr … n p :
      typed_instr E L I +[p ◁ᵥ own_ty n (dyn_ty Tr α mk)]
        (delete [UnOp VtSizeOp (UnOp MetaOp p); UnOp VtAlignOp (UnOp MetaOp p); UnOp ThinPtrOp p])
        (λ _, +[]) (λ post _, post -[]).

- The result is in range: `ty_vvalid` bounds the size by the address space.
- **Free.** The block is `own_blk n dyn x = ty_vsize = mty_size m = vt_size` (`typing/own.v:1071`).
  The alignment is `vt_align = ty_align ty`, the alignment of the bytes. `delete` skips size 0
  (`lang/lib/new_delete.v:14-17`), as for `Box<[T]>` (`type_delete_own_slice_instr`,
  `typing/slice.v:150`). The concrete value is dropped unresolved (`resolve_just`): this is
  sound, but the prophecies inside are lost. MiniRust has no drop in vtables (§1); a destructor
  would be a trait method called first.

### 7.5 Places

- **`Box<dyn>` as an owned place.** `p ◁ₗown{n} OfTy (dyn_ty …)` through
  `tctx_own_to_oplace_gen` (`typing/place_root.v:35`), whose condition becomes
  `syn_sized 𝔄 ∨ syn_kind 𝔄 = MKLen ∨ syn_kind 𝔄 = MKVt`. Better: a predicate
  `fat_root 𝔄`, used at the about 40 `= MKLen` sites that concern fat *roots* and whole-leaf
  sharing and borrowing, not slice indexing. `oroot_ok` (`typing/ltype.v:1138`) gets the
  value-dependent alignment (D7).
- **The leaf is opaque.** The dyn leaf at the root is shared or borrowed whole by the generic
  rules (`&*b`, `&mut *b`; `place_root.v` header, `rofty_owned_share`). There are no projections
  (no unfold rule exists for `dyn_ty`), no read, write or move (unsized), and no `PCell<dyn>`
  (`lm_wfb LMDyn = false`).
- **No dyn tails** (T5 kept): `gtail_meta` makes a struct with a dyn tail invalid.

## 8. Prophecies of `&mut dyn Tr`

| D1 option | final value of `&mut dyn` | `&mut T → &mut dyn` (lender `T`) | calls through `&mut dyn` |
|---|---|---|---|
| (a) `{𝔄 & ~~𝔄}` | not definable: `indep_interp_of_syn_type` / `proph_interp_of_syn_type` (`prophecy/syn_type.v:101,137`) are structural fixpoints, and `{𝔄 & ~~𝔄}` recurses on a non-subterm; a `{T: Type & T}` package fails the universe constraint (a semantic value lives in the universe of the package) and has no `vπ` | — | — |
| **(b) model `𝔐`** | `((vt, m), model')`. The metadata is constant (`uniq_own_future_pmeta`, `typing/uniq_bor.v:372-376`; `uniq_bor_future_pmeta`, `typing/slice_uniq.v:72`), and the variable is constrained at `PMVt` (`cbrel_inh`) | the old variable must be resolved to a *function* of the new one. `view` loses information, and a leaked borrow is never resolved (`constrained-prophecies.md` §1), so this needs a retraction `unview` **and** a vtable that pins the impl (D8) | resolve `ξ_dyn := ((vt, m), view (π ξ_c))`, a function; needs the dependent transform (§7.3) |
| (c) closed world `dynₛ 𝔐 𝔄l` (a sum over the program's impls, as MiniRust's finite `vtables`) | `((vt, m), inj_i c')`: the concrete final value | projection, as `UnsizeUniq` (`typing/unsize_uniq.v:26`) | a projection |

With (b), specifications only see `model'`. A method `scale(&mut self, k)` states
`fut = (k*w, k*h)` on the model, and the caller of `r.scale(2)` on `r: &mut dyn Shape` learns
the new model.

## 9. Box bytes (`box-bytes.md`)

- **The box value.** A `Box<dyn Shape>` value is `((l, bs), xd)`. `bs` are the *concrete* fancy
  bytes at `m` (`syn_vfbytes_ok xd bs`, `typing/bytes_layout.v:1511`: through `FVDyn`, this is
  `frepr R m bs fv`).
  - `Box<T> → Box<dyn>` keeps `bs`.
  - A borrow `&mut *b` gets the dyn leaf, whose final bytes are prophesied in `uniq_cellₛ`
    and related by the length-only `pbrel`.
- **Abstraction leak.** The spec-level value of `Box<dyn>` contains `bs` and `fv`: the concrete
  representation. Two boxes with the same model are different values. Specifications should
  use `(bx_val x).2` (the model), and equality modulo bytes is `BoxEq` (`syn_beq`). Methods
  only see the model.
- **Freeing.** The free forgets `bs` (`bytes_own_forget`, as for slices).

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
    (* main: &ᶠ of the four methods; VtAlloc 8 4 (MkTuple [ra; rs]), VtAlloc 4 4 (…);
       type_unsize_dyn_shr_instr twice; letcall total; result 22 *)

- `sum2` uses `array_ty 2 (own_ty 0 (dyn_ty …))`: places into the array, then `&*xs[i]` at the
  fat root of each box (§7.5), then `type_letcall_dyn_shr`. `main` frees the boxes with
  `type_delete_own_dyn_instr`.
- A linked list of boxed shapes needs a recursive type and is left out. `sum2` already shows a
  heterogeneous collection.
- Language tests (`lang/minirust_tests.v`):
  - `VtAlloc` then `VtSizeOp` / `VtMethodOp`;
  - a lookup through `addr_ptr a` or an offset pointer is stuck;
  - `FnLoad` of a vtable pointer is stuck, and `VtSizeOp` of a function pointer is stuck.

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
- **(a) Recommended.** A per-instruction `VtAlloc` into the function heap, with entries as a sum.
- (a') A separate `st_vts` map: duplicates `fns_ok`, `fn_addr_ok` and the `alloc_ok`
  conjuncts.
- (b) A static program table: with `function-pointers.md` stage 4, both together.

**D4. Size and alignment at runtime.** (a) state-reading operators (recommended); (b) a
lookup parameter on `un_op_eval`; (c) a three-word pointer (§3.4).

**D5. Scope.** No dyn tails (T5), no vtable cells (no aliasing model), no upcasting or
supertraits, no `dyn Any` / downcasting, no raw `*const dyn`. Only sized impls and object-safe
methods (`&self`, `&mut self`; `self: Box<Self>` can be added). Recommended as listed.

**D6. The fancy value of a trait object.**
- **(a) Recommended.** `FVDyn vt m fv`, which keeps `syn_fval_pmeta` and the unique-borrow layer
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

Further options, not needed for the first stages:
- a trait-level resolve predicate on the model (each impl proves
  `resolve E L ty (λ x, Φ (vw x))`), for prophecies inside dropped boxes;
- `self: Box<Self>` receivers.

## 12. Deviations from MiniRust (for `minirust-ops.md`)

- Vtables are allocated by an instruction (`VtAlloc`), not at machine start; each `VtAlloc` has
  a fresh address. `Constant::VTablePointer` translates as `FnPointer`.
- Methods are indexed by position. The vtable records no trait name, so there is no trait check
  on wide pointers. VerusBelt's `decode_value` is state-independent, so loads of wide dyn
  pointers do not check the vtable (`check_ptr`'s state-dependent part). The typing
  establishes it, as for the dereferenceability of safe pointers.
- There are no cells in vtables (no aliasing model).
- `ConstructWidePointer` is `MkTuple [p; vt]`, with the check in the typing rule (as for
  slices).
- `ComputeSize` / `ComputeAlign` of a trait object are `VtSizeOp` / `VtAlignOp` on the
  metadata. There are no dyn tails (T5).
- Unchanged from the function pointers: function and vtable pointers are non-null (`MPtr`),
  and there is no ABI check.

## 13. Staged plan

| stage | content | lines | risk |
|---|---|---|---|
| 1 language | `fn_entry`, `vtable`, `VtAlloc` (+ OOM), `VtSizeOp` / `VtAlignOp` / `VtMethodOp`, `UnOpVtS`, `vt_lookup`, `meta_cmp`; `PMVt`, `MKVt`, `vt_fat_mty`, `LMDyn` (+ `lm_*` cases); `FVDyn` (+ `frepr`, `fv_cells`, `fv_unlift`, `mcells`); `↦ᵛᵗ`, heap lemmas, WP lemmas, tests. Full rebuild | 700–900 | medium: every `destruct` on `ptr_meta`, `meta_kind`, `layout_meta` and `FValue` gains a case |
| 2 syntactic type | `dynₛ` in every fixpoint and `FIX` proof of `syn_type.v`, `pbrel`, `gtail_meta` (T5), `lm_wfb`; value-dependent alignment in `vbytes_*`, `oroot_ok`, with `lm_vmty_align` and others restricted to non-dyn; `ls_size_align_lm` premise | 800–1000 | medium–high: the alignment refactor and `Qed` times |
| 3 semantic type | `typing/dyn.v`: `method_sig`, `trait_spec`, `impl_fn`, `vt_impl`, `vt_ptr_ty`, `dyn_ty` and its laws (derived `bor_exists`), `Send` / `Sync`, subtyping, resolve | 500–700 | medium: `ty_share` through the existential; universes |
| 4 `&shr` / `Box` rules | `type_vt_alloc_instr`, the two unsizing rules, `type_letcall_dyn_shr`, size/align, `type_delete_own_dyn_instr`; `fat_root` at the fat-root sites (`place_root.v`, `ltype.v`, `place_share*.v`, `place_puniq.v`) | 800–1000 | medium–high: the hidden-`Self` proof (an Iris-level replay of `type_call_iris'`) and the place sites |
| 5 `&mut dyn` calls | the dependent, unsized-old `uniq_body_transform_dep`; `type_letcall_dyn_uniq`; `grow` example | 600–900 | **high**: `uniq_util.v` |
| 6 examples, docs | `typing/examples/dyn.v` (§10), `minirust-ops.md` rows (`VTablePointer`, `VTableMethodLookup`, `ComputeSize`), deviations, manifest and `interface.md` | 400 | low |

Order: 1 → full build → commit → 2 → 3 → 4 (each built and committed) → 6 (without `grow`) →
5. D8 (b) and D1 (c) are not planned.

Main risks:
- **Value-dependent alignment** (stage 2). It touches the core `vbytes_*` definitions of
  `own.v`, so many byte lemmas are re-proved. D7 (b) is the fallback.
- **Hidden `Self`** (stage 4). The call rule cannot be derived from `type_letcall_ptr`. It
  reproves the call from `typed_body`'s semantics at an existential type.
- **Stage 5** generalizes the most delicate lemma of the unique-borrow layer.
- **Universe check** of the existential over `type ℭ` (stage 3): expected fine.
