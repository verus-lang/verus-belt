# Elaborated drops: `elaborated_drop`, drop trees and the drop ladder

Status: implemented (branch `elaborated-drop`, S0-S3; §9 records the implementation and its
deviations from this design). This is revision 2, after the user's decisions on revision 1
(§0.1).

## 0. The request

> Implement a command called `elaborated_drop`, parameterized by an `ElaboratedDropTree`.
> - The node kinds correspond to rustc's `DropStyle`: `Dead` (leaf), `Static` (leaf, with the
>   name of the drop glue function of the type), `Conditional b` (skip for now), and `Open`
>   (inner node): `OpenStruct`, `OpenEnum`, `OpenArray`, `OpenBox` (with the name of the box
>   function).
> - It takes a normal continuation and an unwind continuation.
>
> Semantics:
> - Recurse over the tree, dropping in field order. Enums switch over the variant. Boxes drop
>   the child first, then the box.
> - The drop ladder: if a drop function unwinds, continue; on a second unwind, abort.
>
> Typing:
> - The tree lines up with the place type, and its functions have drop-function types.
> - Dropped places must be initialized. Their lifetime conditions depend on whether the drop
>   function has dangling type parameters.
> - The drop glue of a `Static` leaf has type `drop_glue_fn_ty t = fn(&uniq_droppable{κ} t) -> ()`.
>   `OpenBox` has a function of type `drop_box_fn_ty`.
> - Post state: `p ◁ₗown{n} Moved`.
> - The typing rule must be provable within the typing layer. Missing minor rules may be added.

### 0.1 User decisions on revision 1

1. **No moves.** Revision 1 used temporaries below sums (moving leaves and boxes out) and a
   rule MB. Both are dropped. Every leaf, and every box free, is dropped **in place** through
   a droppable borrow. This includes leaves below enum payloads and zero-sized types. The
   droppable borrow is changed so that it works at any owned position without retyping the
   context (§3.1).
2. **Cells.** Adopt `droppable-borrows.md` D7(b): droppable borrows of values with cells, the
   lender forgetting the cells when unblocking (§3.2).
3. **`drop_box_fn_ty` unwinds** (`fn↯`). `drop_box_spec` gets an unwind postcondition,
   `drop_box_fn` is typed through R2, and `OpenBox` gets an unwind edge in the ladder (§3.4).

## 1. rustc's drop elaboration

Paths are under `~/rust/compiler/`. ED = `rustc_mir_transform/src/elaborate_drop.rs` (the
`DropCtxt` helper). EDS = `rustc_mir_transform/src/elaborate_drops.rs` (the pass). A separate
read-only agent pass checked these citations.

### 1.1 Drop styles (EDS:165-188, ED:734-751)

`drop_style` combines maybe-init and maybe-uninit over the move path and its children:

| maybe-init | maybe-uninit | multipart | style |
|---|---|---|---|
| false | any | any | `Dead` |
| true | false | any | `Static` |
| true | true | false | `Conditional` |
| true | true | true | `Open` |

`elaborate_drop` dispatches on the style:
- `Dead`: `goto succ`.
- `Static`: `build_drop` (ED:635-661), a plain `Drop {place, target: succ, unwind}`, i.e. the
  full drop glue.
- `Conditional`: `complete_drop` (ED:1526-1529), a whole drop guarded by the drop flag.
- `Open`: `open_drop` (ED:1488-1523) dispatches on the type. Tuples and closures use
  `open_drop_for_tuple` (ED:959-973), ADTs use `open_drop_for_adt`, arrays and slices use
  `open_drop_for_array` or the drop loop, `dyn` uses `complete_drop`.

The drop-glue shim always opens deeply and drops each field `Static` (shim.rs:362-370,
453-466).

### 1.2 Field order and the ladder (ED:755-956)

- **Order.** `move_paths_for_fields` (ED:755-791) walks the fields in declaration order. Fields
  that do not need drop, or are `Dead`, are left out (`should_retain_for_ladder`, ED:868-878).
  **Fields are dropped in declaration order, field 0 first.**
- **Construction.** `drop_halfladder` (ED:839-854) builds the ladder *backwards*: it starts at
  `succ` and iterates `fields.iter().rev()`, and each step targets the step built before it.
  The entry block is the drop of field 0.
- **Linking** (`drop_ladder`, ED:918-956; diagram at ED:884-895):
  - With `unwind = To(u)`, it first builds an **unwind half-ladder** ending in `u`. Every block
    of it is `Unwind::InCleanup` (ED:935-938).
  - It then builds the normal half-ladder. The drop of field i gets, as its unwind target, the
    cleanup block that drops fields i+1..n (ED:949).
  - So when field i's drop unwinds, the remaining fields are dropped on the cleanup path, and
    then control goes to `u`. The last field unwinds straight to `u`.
  - Inside a cleanup block (`unwind = InCleanup`) every step is `InCleanup` (ED:939-940).
- **Subpaths.** A field with its own move path recursively gets an elaborated drop
  (`drop_subpath`, ED:794-826; `elaborated_drop_block`, ED:1562-1575). A field without one
  (the "rest") is dropped whole, guarded by the parent's flag.

### 1.3 Second unwind → abort (ED:52-71, EDS:360-374)

- `Unwind::InCleanup` is documented as "any panic will cause an abort". `into_action`
  (ED:67-71) maps `To(bb)` to `UnwindAction::Cleanup(bb)` and `InCleanup` to
  `UnwindAction::Terminate(UnwindTerminateReason::InCleanup)`.
- Blocks are cleanup blocks exactly when `unwind.is_cleanup()` (ED:1620-1639).
- The pass sets the initial unwind (EDS:360-374):
  - a drop in a cleanup block gets `InCleanup`;
  - otherwise `Cleanup(bb)` becomes `To(bb)`, and `Continue` becomes `To(resume_block)`. The
    resume block is an `UnwindResume` block (patch.rs:87-100).
- MIR building uses the same rule: drops on the unwind drop tree get
  `Terminate(InCleanup)` (rustc_mir_build/src/builder/scope.rs:425).
- The validator only allows `Terminate(InCleanup)` in cleanup blocks
  (rustc_mir_transform/src/validate.rs:264-270).

**So:** a drop that unwinds continues with the cleanup ladder of the remaining parts. A second
unwind, in a cleanup block, terminates. After the cleanup ladder, control goes to the outer
unwind target, and finally `UnwindResume`.

### 1.4 Enums (`open_drop_for_multivariant`, ED:1070-1173; `adt_switch_block`, ED:1175-1207)

- Each variant with a downcast move path gets its own `drop_ladder`. Each also gets a
  duplicate unwind half-ladder, because of an MSVC funclet constraint (ED:1100-1123).
- The switch is `Discriminant(place)` plus `SwitchInt`, wrapped in the drop-flag test
  (ED:1197-1202). The unwind path has its own switch, with `InCleanup` (ED:1166-1168).
- Variants without a move path go to the "otherwise" target (ED:1130-1161):
  - if there are none, the last variant's ladder becomes the default;
  - if none of their fields need drop, the default goes straight to `succ`/`unwind`;
  - otherwise the default is a whole-place `Drop`.
- An enum with no variants becomes `Unreachable` (ED:1015-1016).

### 1.5 Box (ED:977-1052)

- The contents (`*transmute(box.0.0)`, ED:987-1010) are dropped first. Then the box's
  destructor runs: a call to `<Box<T,A> as Drop>::drop`, which frees the memory
  (`destructor_call_block_sync`, ED:1210-1240; library/alloc/src/boxed.rs:2116-2119).
- **If the contents' drop unwinds, the box is still freed**, on the cleanup path
  (`contents_unwind.map(|u| destructor_call_block_sync(u, Unwind::InCleanup))`, ED:1040-1041).
- The free on the normal path can itself unwind, into the rest of the cleanup. On the cleanup
  path it terminates.

### 1.6 Arrays (`open_drop_for_array`, ED:1334-1432; drop loop, ED:1268-1331, 1437-1478)

- An array is dropped element-wise only when elements were moved out by array patterns. Each
  index is a `ConstantIndex { offset, min_length: size }` and runs of untracked indices are
  `Subslice` drops (ED:1351-1394). They go through `drop_ladder` in ascending order
  (ED:1395-1396).
- Otherwise the array is cast to a slice and dropped by a loop. The loop drops elements from
  index 0 upward. On unwind, the cleanup loop continues with the next element (ED:1442-1444).
- Drop glue always uses the loop (shim.rs: no subpaths).

### 1.7 ADTs with a `Drop` impl, unions, async (ED:1015-1068, 1243-1255)

- **Non-box ADTs with a destructor:** `Drop::drop(&mut place)` runs *first*, then the fields'
  ladder. If `Drop::drop` panics, control goes to the fields' unwind ladder. Borrowck never
  *opens* such ADTs, because nothing can be moved out of them: they are `Static`. Only the drop
  shim opens them (ED:1480-1484). Box is the exception: contents first, then the destructor.
- **Unions and `ManuallyDrop`:** contents are skipped (`skip_contents`, ED:1019).
- **Async drops** (ED:228ff., 897-913) apply only in async coroutines with the feature enabled.
  Ignored here.

### 1.8 Comparison with the request

| request | rustc | verdict |
|---|---|---|
| drop in field order | declaration order; ladder built from the last field | **agrees** |
| enum: switch over the variants | `SwitchInt` on the discriminant; variants that need nothing go to "otherwise" | agrees. In this design each variant gets a child, `Dead` for nothing to do. For a place whose variant is statically known (a partially moved enum, `SumLty`), there is no runtime switch (§3.1, D5). |
| box: child first, then box | contents, then `Box::drop` | **agrees** |
| box free | `Box::drop` may unwind on the normal path; in cleanup it terminates | **agrees** after the revision: `drop_box_fn_ty` becomes `fn↯` (§3.2), with an unwind edge to the rest of the cleanup, or to `Abort` in cleanup mode |
| box: unwind of the child | box still freed, in cleanup | this design does the same (§3.2) |
| arrays | element-wise only with array patterns, else a loop; ascending; unwind resumes at the next element | **agrees** in order and unwind behaviour. Constant-length arrays are structs of `n` elements in VerusBelt (§2.6), so `OpenArray` is an unrolled per-element ladder. No loop is needed. |
| first unwind continues, second aborts | `InCleanup` → `Terminate(InCleanup)` | **agrees**: `Abort` (MiniRust's `Abort`, [AbortS]) |
| `Conditional` | drop-flag test | skipped (as requested) |
| (not requested) ADT with `Drop` impl, opened | `Drop::drop` then fields | not a node of the tree. Borrowck uses `Static` for these, and an `OpenDtor` node is a possible extension (§8). |

## 2. Current VerusBelt state (memory-model at b41489e0)

### 2.1 Calls, continuations, unwinding

**Unwinding is implemented and merged.** Commit dfac127c ("Merge unwinding: calls with an
unwind continuation, fn may_unwind flag, two-postcondition specs") added it; the design is in
`design_docs/unwinding.md`.

- **Language** (`lang/notation.v`):
  - `call: f args → k ⇝ ku` (l.118) passes two continuations, return and unwind.
  - `call: f args → k` (l.122) passes a dummy unwind continuation.
  - `letcont: k xl := e1 in e2` (l.109); `jump: k el` (l.102); `unwind:` (l.108).
- **Abort:** `Abort` is a language expression (`lang/lang.v:98`, `AbortS` l.669). The machine
  stops without UB (`type_soundness_machine`, `typing/soundness.v:107-126`).
  `type_abort : typed_body E L I C T Abort (λ _ _ _ _, True)`
  (`typing/minirust_ops.v:1249`).
- **Function types:** `fn (u: bool) fp spec` (`typing/function.v:125`). With `u = true` the
  body gets the unwind continuation as well (`fn_cctx`, l.105).
  - Notations: `fn<p>(..)` is `fn false`; `fn↯<p>(..)` is `fn true`; `fn<p>(live κs; ..)` and
    `fn↯<p>(live κs; ..)` (l.170-180) use `FPlive`.
  - Specs: `fn_spec 𝔄l 𝔅 ℭ := ~~ℭ → pred' 𝔅 → (Mask → proph_asn → Prop) → predl 𝔄l` takes two
    postconditions, return and unwind.
  - `fp_live` (l.45-56): `None` means implied bounds; `Some κs` means only `ϝ ⊑ κ` for
    `κ ∈ κs` (the `#[may_dangle]` analogue, `design_docs/dangling-lifetimes.md`).
- **Call rules** (`typing/function.v`):
  - `type_call` (l.364, `fn false`, dummy unwind);
  - `type_call_unwind` (l.399, `fn true`, `ku ◁cont{L, I, Tku} trku ∈ C`, with
    `tctx_incl E L T' (Tku [#]) triu`);
  - `type_letcall` (l.439, `fn false`).
  - All of them require `Forall (lctx_lft_alive E L) L.*1.*1`,
    `lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x)))` and
    `∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)`.
- **Bodies and lifetimes:**
  - `typed_body` (`typing/programs.v:16`); `type_cont_norec` (`typing/cont.v:52`);
    `type_jump` (`cont.v:21`).
  - `type_newlft κl` (`programs.v:222`) gives `κ ⊑ₗ κl :: L`.
  - `type_endlft` (`programs.v:274`) needs `κ` at the head of `L`, unblocks through
    `unblock_tctx`, and needs `Closed [] e`.
- **Missing:** no rule turns a `fn false` into a `fn true` (`unwinding.md` §2.6 "Not done"),
  and there is no `typed_body` monotonicity in `C`.

### 2.2 Drop machinery (`typing/uniq_drop.v`, `typing/drop_box.v`)

- `&uniq_droppable{κ} ty` (`uniq_drop_ty`, uniq_drop.v:65): its lender gets back raw bytes
  (`uninit (syn_ulm 𝔄)`). `ty_lfts = κ :: ty_lfts ty`; `ty_E = ty_E ty ++ ty_outlives_E ty κ`
  (l.66-67).
- `type_udrop_move_instr` (l.163) moves the referent out of the borrow.
- `type_borrow_droppable_place_instr` (l.216):
  - **Premises:** `PctxOwnedPath K`, `syn_nocell 𝔅` and **`pctx_nosum K`**. There is *no*
    liveness premise on `α`.
  - **Result:** `w ◁ᵥ &uniq_droppable{α} ty`, and the place **retyped**:
    `pctx_plug (pctx_retype K (uninit_lmₛ (syn_ulm 𝔅))) (UniqBlocked (uninit (syn_ulm 𝔅)) α)`.
  - Unblocking at `Endlft α` uses the existing `unblock_tctx_oplace` (place_own.v:485) and
    gives `OfTy (uninit (syn_ulm 𝔅))`.
- `drop_box.v`:
  - `drop_box_fn_ty lm := fn<κ>(∅; &uniq_droppable{κ} (box_ty (uninit lm))) → ()` (l.97), a
    `fn false`, and `drop_box_fn lm` (l.100).
  - `drop_fn_ty ty := fn<κ>(live [κ]; ∅; &uniq_droppable{κ} ty) → ()` (l.150, dangling).
  - `drop_fn_live_ty ty := fn<κ>(∅; ..)` (l.153, implied bounds).
  - Both use `drop_spec := λ _ post _ _, post ()`, so **both are `fn false`**.
  - `drop_fn_ty_live` (l.157) is the subtyping dangling ≤ live.
- **The model for one `OpenBox` node already exists:** `drop_box_glue_fn ty fT` (l.221) and its
  typings (l.254, l.304). It moves the box out of the borrow, does
  `Newlft;; &ᵘ pointee;; letcall fT;; Endlft;;` and frees, entirely with typing rules.
- Examples: `examples/dangle.v` (with `α` dangling) and `examples/drop_box.v`.

### 2.3 Places

- **Owned locals.** `p ◁ₗown{n} lt` is `p ◁ₗ OwnPtrLty n lt` (`vplace.v:130`). Subplaces
  are `pctx_plug K lt` (`lpath.v:493`), with `K` outermost first. The steps are `GPField`,
  `POwn`, `PSum`, `PElem`/`PAsSlice`, and others. `pctx_app` (l.3358) composes contexts, and
  `pctx_retype` (l.3036) changes the syn type at the hole.
- **`pctx_nosum`** (l.628) is false at `PSum`, `PUnion`, `PElem`, `PConcat*`, `PAsSlice`,
  `POpened`, and at a struct with an unsized tail.
- **Address expressions:** `pctx_vptr K e := pe_ptr (pctx_place K (PELocal e))` (l.3279).
  `pctx_place` (l.2274) depends only on layouts: `PEField offset`, `PEDeref`, `PEDowncast`.
- **Moved-out leaves.** `Moved ty` (`ltype.v:188`; `moved_leaf`, l.2159) owns the bytes of
  `ty`, with a ghost byte witness (`moved_wit`, l.1128). `lty_fold (Moved ty) = ty`
  (l.359ff.). Relevant rules:
  - `type_move_place_instr` (place_own.v:684): at any `PctxMovable` position, including
    below sums;
  - `type_forget_place_instr` (place_forget.v:69): any forgettable place at a movable position
    becomes `Moved (lty_fold lt)`;
  - `type_forget_oplace_uninit_gen_instr` (place_forget_gen.v:276): at an owned position
    without sums it becomes `OfTy (uninit (syn_ulm 𝔅))`, retyped;
  - `pctx_wty_moved_strong` (place_write.v:90): re-initialize at any type of the same layout;
  - `type_drop_oplace_instr` (place_resolve.v:1930): free a local.

### 2.4 Structs, boxes, enums

- `tctx_unfold_oplace_struct`/`fold` (place_own.v:373/385) and `tctx_unfold_oplace_own`/`fold`
  (l.448/462) are pure `tctx_incl`s.
- `type_case_oplace` (place_sum.v:131) switches on `GetDiscr` of an `OfTy (enum_ty EL tyl)`
  leaf at any owned `K` (sums allowed). Branch `i` has
  `SumLty EL tyl i (OfTy (tyl +!! i))`, and the payload is at `PSum`. The fold back
  (`tctx_fold_oplace_sum`, l.114) needs the payload to be `OfTy (tyl +!! i)`.

### 2.5 Two facts that shape the design

1. **A droppable borrow retypes the hole, so it only works on owned paths without sums.** The
   lender gets back `uninit (syn_ulm 𝔅)`, a different syn type. Below a `PSum`, the
   variant list fixes the type of the payload (the fold `lty_fold (SumLty ..)` uses
   `hlist_set tyl i`). So the in-place drop of a leaf inside an enum payload has **no existing
   rule**, and `droppable-borrows.md` §9.3 says it is unsound below `PSum`/`PElem` as stated.
   The only type-preserving "no value here" leaf is `Moved ty`, but no blocked state unblocks
   into `Moved`.
2. **Moved leaves keep their syn type, uninitialized leaves do not.** Getting back from
   `OfTy (uninit (syn_ulm 𝔅))` at a retyped context to `Moved ty` at the original syn type
   needs a byte witness of *some value of 𝔅* (`moved_wit`). There is no general inhabitant
   lemma for syn types.

### 2.6 Arrays are structs

`arrayₛ n 𝔄 := structₛ (array_lay n 𝔄) (replicate n 𝔄)` (bytes_layout.v:706).
`tctx_unfold_oplace_array` (array.v:33) unfolds `OfTy (array_ty n ty)` into
`ArrayFieldsLty n 𝔄 (hreplicate n (OfTy ty))`, a `StructLty`. So array elements are
**struct fields** (`GPField`, no sum step). Owned arrays need no slice place (`PElem`), and
`OpenArray` is an instance of `OpenStruct`.


## 3. Proposed design (revision 2)

### 3.1 In-place droppable borrows at any owned position: `DropBlocked`

**The obstacle (§2.5).** Today's lender gets back `uninit (syn_ulm 𝔅)`, so the hole is
**retyped**. A sum payload cannot be retyped. The type-preserving "no value here" leaf is
`Moved ty`, but no blocked leaf unblocks into it.

**The fix (the user's proposal, the leading candidate).** Use `Moved t` instead of
`OfTy (uninit _)` as the lender's result. This needs two rules:

- **(R-a)** a droppable borrow of `OfTy t` whose lender, after unblocking, is `Moved t`;
- **(R-b)** a droppable borrow of a box whose pointee is `Moved t`, as
  `&uniq_droppable{κ} (box_ty (uninit lm))`, for `OpenBox`.

`Moved t : lty 𝔅` keeps the syn type of the hole, so nothing above the hole changes: no
`pctx_retype`, no `pctx_reset`, no `pctx_bset`. Both rules therefore hold at any owned position,
including `PSum`, slice parts and box pointees.

The coordinator's five points:

1. **During the borrow the place must be blocked, and `UniqBlocked` cannot be reused.**
   - `UniqBlocked ty κ : lty 𝔄` needs `ty : type 𝔄` at the hole's syn type. Its refinement is
     `PlaceGhost x₀ ξi`, a prophecy variable of `uniq_cellₛ 𝔄` for the final value, recorded
     in `ζm`. Its lender (`uniq_lender`) expects a value of `ty` back, and its unblock
     (`unblock_tctx_oplace`) gives `OfTy ty` at that final value.
   - A droppable borrower gives back no value, only bytes. The only way to fit `UniqBlocked`
     was the retyped `UniqBlocked (uninit lm) α`, which is what fails below sums.
   - So R-a needs a **distinct blocked leaf**: lent memory at `α`, value and byte state kept,
     unblocking to `Moved t`. **This is `DropBlocked` under another name**, so R-a is
     `type_borrow_droppable_place_instr` below, and the user's proposal and `DropBlocked` are
     the same design.
   - A blocked state is unavoidable: the place may not be written, read or freed while the
     bytes are lent, and `Moved t` owns its bytes (`pad_cell`).
   - Making `Moved t` itself "possibly lent" is alternative (ii) below, which changes every
     `Moved` rule.
2. **The unblock gives `Moved t` at the original value `x`, with no inhabitant premise.**
   - `moved_wit` (ltype.v:1128) only relates the value to the leaf's *byte state* `fbs`, not to
     the memory. `moved_bleaf` (l.1130) owns `l ↦b bs` with `bs` unrelated to `fbs`.
   - At the borrow, the `OfTy t` leaf's byte state `fbs` satisfies `∀ π, pbrel (vπ x π) fbs`.
     `DropBlocked` keeps it, so after the drop `Moved t` has the same value `x` and the same
     `fbs`, with whatever plain bytes are in memory.
   - The records of the boxes and unions above (exact bytes, E-2) refer to byte states, which
     are unchanged. This is how `type_move_place_instr` already leaves a `Moved` leaf: memory
     made plain, cells moved out, value and records kept.
   - So the pins are consistent, provided the borrowed leaf's byte state is constant (flag G3).
3. **Cells:** §3.2. The lender returns `mem_cell`, and the unblock forgets the cells with a
   credit stored in the blocked leaf.
4. **R-b** is `type_borrow_droppable_box_instr` below, at `OwnPtrLty m (Moved t)`, the form
   the normalized child leaves behind.
   - Inside, it does for the pointee what `tctx_oplace_moved_uninit` (place_forget.v:149)
     does: the `Moved` bytes are uninitialized memory of the pointee's layout. But it hands
     them, with the freeable token and the pointer, to the borrower as a
     `box_ty (uninit lm)` value, instead of retyping the place.
   - There is no folded "`own_ty` with a moved pointee" type, because `own_ty m t` owns an
     initialized pointee. So the unfolded `OwnPtrLty` form is the one.
   - After `drop_box_fn` and `Endlft`, the box slot is **`Moved (own_ty m t)`**: the box node,
     still at syn type `boxₛ 𝔅`, with its value and records kept.
5. **The post state is `p ◁ₗown{n} Moved (lty_fold lt)`**, which is `Moved t` for
   `lt = OfTy t` (§3.5), the user's spec.

#### Alternatives compared

| option | idea | verdict |
|---|---|---|
| **(i) the user's R-a/R-b, with the blocked state `DropBlocked ty α : lty 𝔄`** | a leaf like `Moved ty` whose memory is held by the lender of a borrow at `α`; it unblocks to `Moved ty` | **recommended**. It is a self-contained leaf case, similar to `RsvBlocked` (15 files, 92 occurrences) but simpler: Owned mode only, no reads, no shares, no prophecy variable. |
| (ii) `Moved ty` with an optional blocking lifetime (`MovedL ty (option lft)`) | one constructor fewer | every existing `Moved` rule (14 files, 100 occurrences) would have to handle or exclude the blocked case. `lty_forget`/`lty_mfreeb`/write and resolve rules would all change meaning. More churn, more risk. |
| (iii) `UniqBlocked ty κ` with an "unblock target" flag | reuse the lender machinery | `UniqBlocked` is tied to a prophecy variable of `uniq_cellₛ 𝔄` and to final values (106 occurrences). A droppable lender has no final value. This would be the wrong abstraction. |
| (iv) retype through `PSum` by changing the enum's type list | — | unsound or intractable: enum layout validity (niches) depends on the payload types. |
| (v) `UniqBlocked (moved_ty ty) α` with a type `moved_ty ty : type 𝔅` | no new `lty` | there is no such type: a type's bytes must represent its value (exact bytes). |

#### The new leaf (`typing/ltype.v`)

```coq
| DropBlocked {𝔄} (ty: type 𝔄) (α: lft) : lty 𝔄
  (* the memory of the leaf is lent by a droppable borrow at α; it becomes Moved ty when α ends *)
```

**Fixpoint cases.** These mirror `Moved`, except that the leaf is blocked:

| fixpoint | case |
|---|---|
| `lty_core` | `Moved ty` |
| `lty_fold` | `ty` |
| `lty_pat` | `PatLeaf` |
| `lty_rfn` | `inl (PlaceIn x)`: the value is kept and no `blk_map` entry is added. Unlike `UniqBlocked`, there is no prophecy variable. |
| `lty_forget`, `lty_mfreeb`, `lty_freeb` | `False`/`false`: blocked, so it cannot be forgotten or freed while lent |
| `lty_resolve`/`lty_res` | none (blocked). `resolve_unblock_tctx` keeps it (`_just`). |
| `lty_wf` / `lty_wfg` | a sized leaf at an owned position (`wp_op`, kind as `Moved`). Not allowed below `&uniq`/`&shr` or in opened nodes. |
| `lty_nrc`, `pctx_tree` hole conditions, `bown_obs`, `place_res_ops`, `place_read`/`place_share`/`place_fat`/`place_proj_rules`/`place_two_phase`/`place_res_view` | the "blocked leaf" cases, as for `UniqBlocked`/`RsvBlocked`. These rules do not apply: they give `None`/`False`, or the existing catch-alls. |

**Ownership, Owned mode only.** It is `False` in every other mode, as `Moved` is below unique
borrows without an opened node.

```coq
Definition drop_blocked_bleaf {𝔄} (ty: type 𝔄) (α: lft) (r: prfn 𝔄) (tπ: proph btree) (l: thin_ptr)
  : iProp Σ :=
  match r with
  | inr _ => False
  | inl lr => ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ ⌜moved_wit lr fbs⌝ ∗
      ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗ ⌜syn_sized 𝔄⌝ ∗
      gcells_ctx ∗ £ 1 ∗                                 (* to forget cells at unblock, §3.2 *)
      ([†α] ={↑Nllft}=∗ ▷ mem_cell l (ty_bsize ty))      (* the lender: the bytes, possibly cells *)
  end%I.
```

- The byte state is that of a moved-out leaf (`moved_bleaf`, ltype.v:1130): a constant leaf
  `fbs` with `moved_wit`.
- At the borrow, `fbs` are the bytes of the `OfTy ty` leaf, which satisfy
  `∀ π, pbrel (vπ x π) fbs`. So the value `x` and every byte record above it stay as they are
  (flag G3).

#### The borrow rule, replacing `type_borrow_droppable_place_instr` (`typing/uniq_drop.v`)

```coq
Lemma type_borrow_droppable_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p n (K: pctx 𝔅 𝔄)
    `{!PctxOwnedPath K} α (ty: type 𝔅) :
  typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy ty)] (&ᵘ (pctx_vptr (POwn n K) p))
    (λ w, +[w ◁ᵥ &uniq_droppable{α} ty; p ◁ₗown{n} pctx_plug K (DropBlocked ty α)])
    (λ post '-[x], λ mask π,
       ∀ l, post -[(l, pctx_get K x.1.2); x] mask π).     (* the place keeps its value *)
```

- **Premises removed:** `syn_nocell 𝔅` and `pctx_nosum K`.
- **Kept:** `PctxOwnedPath K` and `Sized 𝔅`. Zero-sized types are allowed: the lent memory is
  `mem_cell l 0`.
- **No liveness premise** on `α`, as before (dangling drops).

The box free needs a companion rule, `type_borrow_droppable_box_instr`, for a box whose pointee
has been dropped (§3.4):

```coq
Lemma type_borrow_droppable_box_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p n (K: pctx (boxₛ 𝔅) 𝔄)
    `{!PctxOwnedPath K} α m (t: type 𝔅) :
  m = syn_bsize 𝔅 →
  typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OwnPtrLty m (Moved t))] (&ᵘ (pctx_vptr (POwn n K) p))
    (λ w, +[w ◁ᵥ &uniq_droppable{α} (box_ty (uninit (syn_ulm 𝔅)));
            p ◁ₗown{n} pctx_plug K (DropBlocked (own_ty m t) α)])
    (λ post '-[x], λ mask π, ∀ y, post -[y; x] mask π).
```

- The pointee is already `Moved t`: its children were dropped and the node normalized. Its
  plain memory and its freeable token go to the borrower, as a `box_ty (uninit lm)` value (the
  bytes of `Moved` read as `uninit`, as in `tctx_oplace_moved_uninit`).
- After unblocking, the slot is `Moved (own_ty m t)`.
- The box node's own pointer bytes are lent, as in the leaf rule.
- The place keeps its syn type `boxₛ 𝔅`, so the rule holds below sums.

**The unblock rule** (`typing/place_own.v`, next to `unblock_tctx_oplace`):

```coq
Lemma unblock_tctx_oplace_drop {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
    (ty: type 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  unblock_tctx E L α T T' f →
  unblock_tctx E L α (p ◁ₗown{n} pctx_plug K (DropBlocked ty α) +:: T)
    (p ◁ₗown{n} pctx_plug K (Moved ty) +:: T') (λ π '(x -:: xl) '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**Proof:**
1. In the first `|={⊤}=>`, run the lender with `[†α]`, giving `▷ mem_cell l n`.
2. Strip the later with the `|={⊤}▷=>` step of `unblock_tctx`.
3. Forget the cells with `gcells_open_with` (gmb_cells.v:700; mask `lazyE ∪ ↑gcellsN ⊆ ⊤`),
   using the stored `£ 1` and `gcells_ctx`, then `mem_cell_forget` (place_resolve.v:938). This
   gives `mem_bytes l n`, which is `pad_cell`.
4. With alignment, sizedness and `moved_wit`, this is `moved_leaf ty`. The byte state is the
   same constant leaf, so `hole_cond_same_bytes` closes the frame, and the value is unchanged.

#### The new model of `&uniq_droppable{κ} ty` (`typing/uniq_drop.v`, rewritten)

The new lender does not use a prophecy variable, so the borrower does not need one either. The
borrow becomes a plain lifetime-logic full borrow (`&{κ} P`, lifetime_full.v), with a one-shot
body:

```coq
Definition udrop_body2 {𝔄} (ty: type 𝔄) (γ: gname) (x: ~~𝔄) (l: thin_ptr) : iProp Σ :=
  (own γ (Excl ()) ∗ mem_cell l (ty_bsize ty))           (* after the move out *)
  ∨ (∃ fv, ⌜ty_fval ty x = Some fv⌝ ∗ gcont l (ty_mty ty) fv).   (* exact contents of x, cells incl. *)
Definition udrop_own κ ty l x := ∃ γ, own γ (Excl ()) ∗ &{κ} (udrop_body2 ty γ x l).
(* uniq_drop_ty: as now, with udrop_own in place of the prophetic-borrow version *)
```

- `type_udrop_move_instr` **loses its `syn_nocell` premise**. To move out, open the borrow
  (`κ` alive), take the exact contents and swap the token in. Then `Load`, moving the cells
  with the value (`val_cells`, as `type_move_place_instr` does with `gcells_ctx` from `I`).
  Close the body with the left disjunct: the plain bytes left behind, through
  `mem_bytes_mem_cell`.
- `uniq_drop_resolve` is unchanged: dropping the borrow leaks the referent.
- **Both disjuncts give the lender `mem_cell l n`.** That is all `DropBlocked` needs.
- The borrow rule creates the borrow from the leaf's memory, read off as its exact contents
  `gcont`. It stores `£ 1` and `gcells_ctx` in the new leaf: the instruction `&ᵘ` takes two
  steps, so `borrow_pkgs` gives credits as today. The ghost `ty_gho_own x` goes to the
  borrower, as today.

**What goes away:** `udrop_body`, `udrop_body_gbody`, the old retyping
`type_borrow_droppable_place_instr` (and `pctx_path_retype`), and the use of
`UniqBlocked (uninit _)` for drops. The `uninit` over a layout metadata (`uninit_lm.v`) stays:
`drop_box_fn_ty` uses it.

### 3.2 Cells (`droppable-borrows.md` D7(b))

- **The inheritance cannot forget cells, as D7 suspected.** The lender of a `UniqBlocked`-style
  borrow runs at mask `lazyB = ↑Nllft ∪ ↑prophN ∪ ↑uniqN` (gcont.v:87). `gcellsN` is not in
  `lazyB`, `gmbN` is not in `lazyB` either (it is in `lazyE`), and no later credit is available
  there. `mem_cell_forget` needs `greg_open`, which comes from `gcells_open_with`: mask
  `lazyE ∪ ↑gcellsN` plus `£ 1`, because `gmb_inv` is not timeless.
- **The unblock can forget them.** `unblock_tctx` (type_context.v:363) runs at `⊤` and gives
  `|={⊤}▷=>` steps, but it has neither `gcells_ctx` nor credits.
- **Design:** the borrow instruction stores `gcells_ctx` (persistent, from `invctx_interp`)
  and one later credit (from its time receipt) **in the `DropBlocked` leaf**. The lender only
  returns `▷ mem_cell` at `↑Nllft`. `unblock_tctx_oplace_drop` (§3.1) forgets the cells at `⊤`.
  `unblock_tctx` and `type_endlft` need no change.
- **Borrower side:** the body holds the exact contents with cells (`gcont`). The move takes
  them with the value, the same mechanism as `type_move_place_instr`.
- **Conclusion: D7(b) works with `DropBlocked`.** It would not work with the current
  `UniqBlocked (uninit lm)` lender, which has to give back plain `uninit` bytes at `lazyB`.

### 3.3 Drop-function types

```coq
(* drop_box.v *)
Definition drop_unwind_spec {𝔄} : fn_spec [at_thin_ptrₛ 𝔄] unitₛ unitₛ :=
  λ _ post post_u _, λ mask π, post () mask π ∧ post_u mask π.
Definition drop_glue_fn_ty {𝔄} (ty: type 𝔄) := (fn↯<κ>(∅; &uniq_droppable{κ} ty) → ())%T drop_unwind_spec.
Definition drop_glue_dangle_fn_ty {𝔄} (ty: type 𝔄) :=
  (fn↯<κ>(live [κ]; ∅; &uniq_droppable{κ} ty) → ())%T drop_unwind_spec.

(* changed: the box function may unwind *)
Definition drop_box_spec (lm: wf_ulm) : fn_spec [at_thin_ptrₛ (boxₛ (uninit_lmₛ lm))] unitₛ unitₛ :=
  λ _ post post_u '-[_], λ mask π, post () mask π ∧ post_u mask π.
Definition drop_box_fn_ty (lm: wf_ulm) : type (exec_funₛ unitₛ) :=
  (fn↯<κ>(∅; &uniq_droppable{κ} (box_ty (uninit lm))) → ())%T (drop_box_spec lm).
```

- `drop_box_fn_type` is proved as today, at the `fn false` type with spec
  `λ _ post _ _, post ()`. It is kept as `drop_box_fn_nounwind_type`, for callers that use
  `letcall:` (examples/drop_box.v). R2 then lifts it to `drop_box_fn_ty`.
- The same works for `drop_fn_ty ≤ drop_glue_dangle_fn_ty` and
  `drop_fn_live_ty ≤ drop_glue_fn_ty`.
- `drop_box_glue_fn` and `drop_box_forget_fn` keep their `fn false` types and statements. Their
  proofs change: `drop_box_glue_fn` now uses the new borrow rule at `PHole` of the box slot.
  After `Endlft` the pointee is `Moved ty`, and `type_drop_oplace_instr` frees the box. Its code
  `drop_boxes (Moved ty) bx;; delete [..]` is `#☠;; delete [..]`, the existing program text.

### 3.4 The tree, the judgment, the program

**The tree** is as in revision 1, without the position flag.

```coq
Inductive edt : syn_type → Type :=
| EDead {𝔄} : edt 𝔄
| EStatic {𝔄} (dangle: bool) (f: val) : edt 𝔄
| EOpenStruct {L 𝔄l} (ts: hlist edt 𝔄l) : edt (structₛ L 𝔄l)       (* also arrays: EOpenArray *)
| EOpenEnum {EL 𝔄l} (ts: hlist edt 𝔄l) : edt (enumₛ EL 𝔄l)         (* runtime switch *)
| EVariant {EL 𝔄l} (i: fin (length 𝔄l)) (t: edt (𝔄l !!ₗ i)) : edt (enumₛ EL 𝔄l)
| EOpenBox {𝔄} (fb: val) (t: edt 𝔄) : edt (boxₛ 𝔄).
```

**The judgment** `edt_ok E L t lt` loses the position flag:
- `edt_ok_static` no longer has `syn_nocell` or `0 < size`. It needs `Sized`, the function
  type, and, for live leaves, `elctx_sat E L (ty_E ty)` and `lctx_lft_alive E L (ty_lft ty)`.
- `edt_ok_box` is allowed everywhere, including below sums. It needs
  `typed_val fb (drop_box_fn_ty (syn_ulm 𝔅)) _` and `m = syn_bsize 𝔅`.
- `edt_ok_dead` needs `lty_forget lt` (cells are dropped by the forget).

**The program** (§3.3 of revision 1, simplified): one mode for every position.
- **Leaf:**
  `Newlft;; let "_eb" := &ᵘ (pe_ptr r) in let "_ef" := f in letcont kr(d) ["_r"] := Endlft;; jump kn [] in …`
  The unwind continuation is `Endlft;; jump ku []`, or `Abort` in cleanup mode, and the call
  is `call: "_ef" ["_eb"] → kr(d) ⇝ kx(d)/ka(d)`. `Endlft` turns the leaf into `Moved ty`.
- **Inner node** (struct, array, enum branch, variant): after its children,
  `norm r := Seq Skip Skip` (`type_forget_place_instr`), giving `Moved (lty_fold lt)` at the
  node. This keeps join contexts equal.
- **Struct/array:** the ladder with shared cleanup continuations (D7), as before.
- **Enum:** `case: GetDiscr .. of [...]`, with join continuations `nj(d)`/`uj(d)`. All
  branches end in `Moved (enum_ty EL tyl)`, by the pure lemma
  `hlist_set tyl i (tyl +!! i) = tyl`.
- **Box:**
  - The child is dropped first, then `boxfree`:
    `Newlft;; let "_eb" := &ᵘ (pe_ptr r) in let "_ef" := fb in letcont .. in call: "_ef" ["_eb"] → kb(d) ⇝ kbu(d)`,
    using `type_borrow_droppable_box_instr` and `type_call_unwind`.
  - If the box free unwinds on the normal path, control goes to `kbu(d) := Endlft;; norm;; jump ku []`,
    the cleanup of the remaining siblings. In cleanup mode, it goes to `Abort`.
  - If the child unwinds on the normal path, control goes to a cleanup box free, whose unwind
    is `Abort`, and then to `ku`. This is rustc's `destructor_call_block_sync(u, InCleanup)`.
  - Afterwards the box node is `Moved (own_ty m (lty_fold lt))`.
- **Root:** after the tree, the local is already `p ◁ₗown{n} Moved (lty_fold lt)`. No final
  forget is needed beyond the root's `norm`.

**Post-state invariant (uniform):** a subtree at `K` ends as
`pctx_plug K (Moved (lty_fold lt))`, with the same `K` and the same syn type. There are **no
retypes anywhere**.

### 3.5 The typing rule

```coq
Lemma type_elaborated_drop {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n
    (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
  let I := InvCtx Il ϝ' AtomicClosed in
  let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: T in
  Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I →
  edt_ok E L t lt →
  kn ◁cont{L, I, T'} trn ∈ C → (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
  ⊢ typed_body E L I C (p ◁ₗown{n} lt +:: T) (elaborated_drop t p kn ku)
      (λ post '(x -:: xl), λ mask π, ∀ y,
         trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π)).
```

- **Post state:** `p ◁ₗown{n} Moved (lty_fold lt)`. For a fully initialized local
  (`lt = OfTy ty`) this is **`p ◁ₗown{n} Moved ty`**, the user's spec, with no rule A and no
  inhabitant premise.
- `edt_unwinds t` is true iff the tree contains a `Static` or `OpenBox` node: box functions
  now unwind.
- **Proof:** by induction on `edt_ok`, generic in the owned path `K`. It uses only typing
  rules: the new rules of §3.1 and §3.3, and the existing ones listed in §4.1.
- The field iteration needs `struct_field_pctx` (R4). There are no retypes, so the `app_assoc`
  casts are confined to that one definition and its plug lemma.

## 4. Rules

### 4.1 Existing rules used

| step | rules |
|---|---|
| lifetimes | `type_newlft`, `type_endlft` + `resolve_unblock_tctx`; the new `unblock_tctx_oplace_drop` |
| calls | `type_let` + `typed_val`, `type_cont_norec`, `type_call_unwind` (leaves and box functions), R2 for non-unwinding functions |
| jumps | `type_jump`, `resolve_tctx` (unit, `fn_resolve`) |
| second unwind | `type_abort` |
| node normalization | `type_forget_place_instr` (place_forget.v:69); cells are dropped |
| unfold | `tctx_unfold_oplace_struct`, `tctx_unfold_oplace_array`, `tctx_unfold_oplace_own` |
| enums | `type_case_oplace` |
| lifetime premises | `ty_outlives_E_elctx_sat`, `elctx_sat_*` |
| glue | `typed_body_impl`, `typed_body_tctx_incl`, subtyping of function values |

No moves, temporaries, allocations or retypes are involved.

### 4.2 New rules

**Model-level** (the droppable-borrow change):

| rule | statement | where |
|---|---|---|
| `DropBlocked` | `lty` constructor, its ownership, and all fixpoint cases | ltype.v + ~14 files |
| `type_borrow_droppable_place_instr` (new statement) | §3.1 | uniq_drop.v |
| `type_borrow_droppable_box_instr` | §3.1 | uniq_drop.v |
| `unblock_tctx_oplace_drop` | §3.1 | place_own.v |
| `type_udrop_move_instr` | without `syn_nocell` | uniq_drop.v |
| `&uniq_droppable` model | `udrop_body2`/`udrop_own` | uniq_drop.v |

**Typing-level minor rules** (as in revision 1):
- **R1** `typed_body_cctx_mono`.
- **R2** `fn_unwind_subtype` (`fn false ≤ fn true`, given a spec implication).
- **R3** `drop_glue_fn_ty`, `drop_glue_dangle_fn_ty`, the subtypings, and the changed
  `drop_box_fn_ty`/`drop_box_spec` with `drop_box_fn_nounwind_type`.
- **R4** pure lemmas: `struct_field_pctx` with its plug and place lemmas,
  `pctx_place_app`, `lty_fold` equations for nodes whose leaves are all `Moved`, and
  `hlist_set tyl i (tyl +!! i) = tyl`.

Revision 1 needed `pctx_retype_app`, `pctx_retype_retype` and `syn_ulm_layout`. They are **no
longer needed**.

**Dropped from revision 1:** rule A (`Moved` at a new layout), MB (moving a box out), and the
below-sum temporary mode.

### 4.3 Public statements that change shape

| item | change |
|---|---|
| `type_borrow_droppable_place_instr` | no `syn_nocell`, no `pctx_nosum`; the place becomes `DropBlocked ty α` (no retype, value unchanged); `Sized 𝔅` |
| `type_udrop_move_instr` | no `syn_nocell` |
| `lty` | new constructor `DropBlocked` (places section of the interface report) |
| `drop_box_spec`, `drop_box_fn_ty` | `fn↯`, `post () ∧ post_u` |
| `drop_box_fn_type` | at the unwinding type; `drop_box_fn_nounwind_type` added |
| new | `unblock_tctx_oplace_drop`, `type_borrow_droppable_box_instr`, `fn_unwind_subtype`, `typed_body_cctx_mono`, `drop_glue_fn_ty`, `drop_glue_dangle_fn_ty`, `edt_ok`, `type_elaborated_drop` |
| unchanged statements, new proofs | `drop_box_glue_fn_type`, `drop_box_glue_fn_live_type`, `drop_box_forget_fn_type`, examples/dangle.v, examples/drop_box.v. Some intermediate contexts in the examples change from `OfTy (uninit _)` to `Moved ty`. Freeing uses `type_drop_oplace_instr` instead of `type_delete_own_uninit_instr` where a slot was unblocked. |

## 5. Examples

### 5.1 A struct with a box field and an enum field (no moves)

```rust
struct P { x: Box<(Box<i32>, i32)>, y: Option<Box<i32>>, z: i32 }
let a = (*p.x).0;     // partial move out of the box contents
// end of scope: drop(p)
```

**Tree:**

```
EOpenStruct +[ EOpenBox (drop_box_fn (syn_ulm T)) (EOpenStruct +[EDead; EDead]);
               EOpenEnum +[EDead; EOpenBox (drop_box_fn (syn_ulm i32)) EDead];
               EDead ]
```

- **`x`:** the tuple's fields are dead, and the tuple is normalized to `Moved`. Then the box
  node is borrowed with `type_borrow_droppable_box_instr` and freed by `drop_box_fn`. On
  unwind, `y` and `z` are dropped in cleanup mode, then control jumps to `ku`.
- **`y`:** switch.
  - `None`: dead.
  - `Some`: the `Box<i32>` **in the payload** (below `PSum`) is freed **in place**, by the same
    box rule. Revision 1 could not do this.
  - Alternatively the payload is `EStatic true (drop_box_forget_fn i32t)`, borrowed in place
    below `PSum` with the new leaf rule.
  - Both branches end in `Moved (enum_ty OL +[(); boxt])`.
- **`z`:** dead.
- **Post:** `p ◁ₗown{n} Moved (lty_fold lt_p)`, i.e. `Moved` of
  `struct_ty PL +[own_ty 16 (struct_ty TL +[boxt; i32]); enum_ty ..; i32]`.

### 5.2 Cells

```rust
struct C { c: PCell<i32>, b: Box<i32> }
```

Tree: `EOpenStruct +[EStatic d fC; EOpenBox fb EDead]`.

- `c` is borrowed in place with its cell: the body holds `gcont`.
- If `fC` moves the value out, the cell travels with the value. If it does not, the unblock
  forgets the cell with the stored credit.
- Either way, `c` becomes `Moved`.

### 5.3 The ladder, and dangling versus live

These are as in revision 1 (§5.2 and §5.3 there), with one addition: box frees now have an
unwind edge, to the cleanup of the remaining siblings, or to `Abort` in cleanup mode.

## 6. Staged plan (revised)

| stage | content | files | estimate |
|---|---|---|---|
| S0 | R1, R2, R3 (glue types; `drop_box_fn_ty` → `fn↯`, `drop_box_fn_nounwind_type`) | programs.v, function.v, drop_box.v, examples/drop_box.v | +150-250 lines, 0.5-1 day |
| S1 | the `DropBlocked` constructor: ownership, `lty_wf`, every fixpoint and leaf dispatcher (~15 files, following `RsvBlocked`/`Moved`), `unblock_tctx_oplace_drop` with cell forgetting | ltype.v, lty_wf.v, lpath.v, pctx_tree.v, bown_obs.v, bytes_layout.v, lstate.v, lty_forget.v, place_resolve.v, place_res_ops.v, place_read.v, place_share.v, place_fat.v, place_proj_rules.v, place_two_phase.v, place_res_view.v, place_own.v | +900-1,500 lines, 3-5 days. Main risk: G1/G3. |
| S2 | the new `&uniq_droppable` model (full borrow, one-shot body with cells); the new borrow rule (any owned position) and the box rule; `type_udrop_move_instr` without `NoCell`; delete the retyping rule; re-prove drop_box.v, examples/dangle.v, examples/drop_box.v | uniq_drop.v, drop_box.v, examples | +600-900 / −350 lines, 2-3 days |
| S3 | `edt`, `edt_ok`, `edrop`, `type_elaborated_drop` (one mode, no retypes), R4, closedness/substitution lemmas for the macro; examples 5.1-5.3 | new typing/elaborated_drop.v, examples/elaborated_drop.v | +900-1,300 lines, 3-4 days |
| S4 (optional) | `EConditional` (drop flags); `OpenDtor` (ADTs with `Drop` impls: `Drop::drop` then fields); unsized pointees (`DropBlocked` at fat positions) | | later |

- **Total:** about +2,500-3,900 lines, **9-13 days**. This is more than revision 1
  (S0-S2 there: 5-8 days), but it has no moves, no retypes and no mode split, and it covers
  cells, ZSTs and boxes below enums.
- **Interface:** add `DropBlocked` and `unblock_tctx_oplace_drop` to the places section, and
  the drop rules to the "Drops" section. Run `make interface-axioms` for the new example.

## 7. Open decisions (revised)

- **D1 (resolved by the user):** in place everywhere. Recommendation for the mechanism: the
  user's R-a/R-b, i.e. **(i)** with the blocked state `DropBlocked` (§3.1). `UniqBlocked` cannot
  serve as that state. Rejected: (ii) `MovedL` and (iii) a flagged `UniqBlocked`.
- **D2 (resolved by the design):** the post state is `p ◁ₗown{n} Moved (lty_fold lt)`, which
  is `Moved ty` for `lt = OfTy ty`. No rule A.
- **D3** (kept, now also for boxes): leaves and box functions have `fn↯` types, and
  non-unwinding functions enter through R2. `edt_unwinds` now also counts `OpenBox`.
- **D4** (kept): `Dead` leaves are any forgettable place, forgotten (leaked, cells dropped).
  The caller resolves `&mut` leaves before.
- **D5** (kept): `EVariant` for statically known variants, with no runtime switch.
- **D6 (resolved):** `OpenBox` is allowed below enums (in place, `type_borrow_droppable_box_instr`).
- **D7** (kept): shared cleanup and join continuations, with depth-indexed binders.
- **D8** (kept): names `drop_glue_fn_ty` / `drop_glue_dangle_fn_ty`.
- **D9 (new). The old retyping `type_borrow_droppable_place_instr`.**
  - (a) Remove it; the new rule subsumes it at the position that matters.
  - (b) Keep it beside the new one.

  Recommendation: **(a)**. It needs the prophetic borrower model, which the new model replaces.
  Its only users are drop_box.v and two examples, and they are re-proved in S2. With (b), both
  borrower models would have to be kept, behind two different types.
- **D10 (new). Where the cell-forgetting capability lives.**
  - (a) In the `DropBlocked` leaf: `£ 1 ∗ gcells_ctx`, stored at the borrow.
  - (b) Change `unblock_tctx` to take `gcells_ctx` and credits. This touches every unblock
    lemma, and `type_endlft_gen` must produce the credits.

  Recommendation: **(a)**. It is local, and the borrow instruction has credits to spare.
- **D11 (new). The box borrow.**
  - (a) A dedicated rule, `type_borrow_droppable_box_instr`.
  - (b) A generic rule with a "view" premise `lt ⊑view ty'`, whose instances are `OfTy ty ↦ ty`
    and emptied box ↦ `box_ty (uninit lm)`.

  Recommendation: **(a)** now. (b) only pays off if more views appear.

## 8. Soundness and provability flags (revised)

- **Resolved by this revision:** F1 (sums), F2 (retype casts, now only inside
  `struct_field_pctx`), F3 (cells), F4 (ZSTs), F7 (inhabitant witness), F8 (box free cannot
  unwind).
- **G1. Credits stored in place ownership.** `DropBlocked` owns `£ 1` and a non-timeless lender
  wand. Generic lemmas that rebuild or compare leaf ownership must accept that the leaf
  ownership is neither persistent nor timeless; `UniqBlocked` is not either, so this is likely
  fine. Ghost-only views (`ty_gho_pers`-like, `lty_pers`) must give `True` for it. Any rule
  that duplicates the ghost of a place would need care: check the `ltype_own` mode lemmas in
  S1.
- **G2. Credits at the borrow.** The `&ᵘ` instruction gives `2*S(S D)` cumulative receipts,
  turned into credits by `borrow_pkgs`, as today. One more credit is needed for the leaf.
  Unchecked, but the existing proof already splits off `£c` for the inheritance.
- **G3. Byte state of the borrowed leaf.** `DropBlocked`/`Moved` need a *constant* leaf state
  `fbs` with `∀ π, pbrel (vπ x π) fbs`. The leaf interpretation `bleaf` (ltype.v:1105) allows a
  prophetic `bπ`. The design assumes that an `OfTy` leaf at an owned position has constant
  bytes: its actual memory bytes, as `ltype_obown_ofty_plain` and the old borrow proof use.
  - If some owned `OfTy` leaves have prophetic byte states (byte prophecies below boxes of
    unique borrows?), `DropBlocked` must keep the prophetic `tπ` with a prophetic
    `moved_wit`-like predicate, and the unblock must re-establish a constant state.
  - Check this first in S1.
- **G4. Lender mask.** The design uses the full-borrow inheritance at `↑Nllft`, run inside
  `unblock_tctx`'s `⊤` mask. It does not need `lazyB`.
- **G5. Unsized places.** `DropBlocked` is sized, like `Moved`, so `Box<[T]>`/`dyn` pointees and
  unsized locals are not covered (S4).
- **G6. Leaking.** If a drop function neither moves out nor returns, e.g. it unwinds after
  dropping the borrow, the referent's ghost leaks and its cells are forgotten at unblock.
  This is sound (as for the forget rules) and matches Rust: a value whose drop panicked counts
  as dropped.
- **G7. Calls.** Every call needs all local lifetimes of `L` alive and `AtomicClosed`. The rule
  inherits these premises. Live leaves need `ty_lft ty` alive and `ty_E ty`. Dangling leaves
  and box functions need nothing: `uninit` has no lifetimes.
- **G8. Macro hygiene.** Binders are depth-indexed. All generated code is closed except
  `kn`/`ku`, which `Newlft`/`Endlft` need (`Closed [] e`), and substitution goes through
  `subst_edrop`. This is unchanged from revision 1.


## 9. Implementation (S0-S3) and deviations

### 9.1 Where things are

| item | file |
|---|---|
| R1 `typed_body_cctx_mono`, `typed_val_mono` | `typing/programs.v` |
| `type_cont_val` (closures of closed bodies as continuations), `type_jump_ctx` | `typing/cont.v` |
| R2 `fn_gho_unwind`, `fn_unwind_subtype`, `typed_val_fn_unwind` | `typing/function.v` |
| R3 `drop_unwind_spec`, `drop_glue_fn_ty`, `drop_glue_dangle_fn_ty`, `drop_fn_ty_glue`, `drop_fn_live_ty_glue`, `typed_val_drop_glue(_dangle)`; `drop_box_spec`/`drop_box_fn_ty` at `fn↯`, `drop_box_fn_nounwind_type` | `typing/drop_box.v` |
| `DropBlocked` and its fixpoint cases; `drop_lender`, `drop_blocked_bleaf`, `drop_blocked_leaf` | `typing/ltype.v` (+ the case analyses of 13 files) |
| `unblock_tctx_oplace_drop` | `typing/place_own.v` |
| the one-shot `&uniq_droppable` model, `type_udrop_move_instr` (cells), `type_borrow_droppable_place_instr` (any owned position), `type_borrow_droppable_box_instr` | `typing/uniq_drop.v` |
| `edt`, `edt_ok`, `edrop`, `elaborated_drop`, `type_elaborated_drop` | `typing/elaborated_drop.v` |
| examples | `typing/examples/elaborated_drop.v`, re-proved `examples/drop_box.v`, `examples/dangle.v` |

G3 was checked first: an owned unblocked leaf (`ofty_rel_b`) has a constant byte state, and the
access to an owned hole gives a `PlaceIn` refinement, so the approved statements stand.

### 9.2 Deviations

1. **Continuations are closures, not `letcont` binders (D7).** The program builds every
   continuation as a closure of a closed body (`ekont e := Rec BAnon [] e`; `ekont_ret` for a
   return continuation, which ignores its argument), passed as a value; the typing adds it to
   the continuation context with the new minor rule `type_cont_val`. The cleanup continuation of
   the remaining fields is the same closure for the drop of a field and for the cleanup of the
   field before it, so the continuations are shared as in D7, but there are no depth-indexed
   binders and no substitution lemma (G8): the only syntactic lemma is closedness
   (`edrop_closed`).
2. **`edt_ok` carries the defaults of the payload contexts.** `edt_ok_enum` takes values `ws` of
   the payloads and `edt_ok_variant` a value `w` of the payload: a payload context `PSum` needs a
   default value of its payload type, which a syntactic type need not have.
3. **`edt_ok_box` takes the size `m` with `m = syn_bsize 𝔅`**, as in the design; the leaves and
   the dead parts carry `Sized` of their types.
4. **Minor rules added** beyond R1-R4: `typed_val_mono`, `type_jump_ctx` (a jump with the whole
   context, for abstract contexts), `resolve_unblock_tctx_just`, `unblock_tctx_just` (abstract
   contexts), `typed_body_path_closed` (the paths of the context are closed), and the
   lifetime-context weakenings `lctx_lft_alive_cons`, `elctx_sat_cons`,
   `elctx_sat_weaken`, `lctx_ictx_alive_cons`. `type_elaborated_drop` is proved from typing rules
   only; these minor rules open their (generic) definitions.
5. **`mem_cell`, `mem_bytes` and `mem_cell_forget` moved** from `place_resolve.v` to `ltype.v`
   (the drop-blocked leaf and `unblock_tctx_oplace_drop` use them); `box_ty` moved from
   `drop_box.v` to `uniq_drop.v` (used by `type_borrow_droppable_box_instr`).
6. **Weaker premises:** `drop_box_glue_fn_type` and `drop_box_glue_fn_live_type` lost their
   `syn_nocell` premise (the new borrow rule allows cells).
7. **Deleted as superseded:** the retyping droppable borrow (D9) with `pctx_path_retype`,
   `udrop_body_gbody`, the prophetic `udrop_body`, and the helpers only it used
   (`vroot_own_gplug_close_retype`, `ltype_obown_uniq_blocked_bytes`, `ty_align_syn_ulm`,
   `vbytes_frz_nocell_uninit_of`).
8. **R4** reduced to what the proof needed: the struct ladder works on the prefix of moved-out
   fields with one `app_assoc` cast of the context, confined to the rewriting lemmas
   `pctx_plug_rew`, `pctx_place_rew`, `lty_struct_rew`, `moved_struct_rew` and
   `happ_snoc_rew` (UIP by decidable equality of syntactic types, no axiom);
   `hlist_set_hlookup` already existed.

### 9.3 Remaining (S4 and beyond)

- `EConditional` (drop flags), `OpenDtor` (ADTs with a `Drop` impl), unsized pointees and
  locals (`DropBlocked` at fat positions).
- The design's example with cells (§5.2) needs a drop glue of a `PCell`; it is not in the
  examples.
