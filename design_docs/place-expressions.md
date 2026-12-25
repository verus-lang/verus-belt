# Place expressions: one MiniRust-style evaluation of places

Status: Stages 1–3 implemented (2026-11-17, branch `place-expr`; §11, §12); designed on branch `pexpr-design` (from `memory-model` at `c14d50a`). §0–§10 are the design;
every claim about the code was checked against `memory-model` at `c14d50a`. File names are
relative to `src/lambda_verus/typing/`, line numbers are those of `c14d50a`.

## 0. Summary

**Request.** Clean up `pctx_vexpr`, `pctx_bexpr` and `pctx_vfexpr`. Use one recursion, with no
case split up front on whether the type is sized. Treat `PResUniq` like `PUniq`. Follow MiniRust:
define a `place_expr` syntax, a function `pctx → place_expr`, and a function `place_expr → expr`
that computes the pointer the way MiniRust evaluates place expressions. Every intermediate
pointer is fat or thin according to the type of its referent, not according to whether the final
pointer is fat.

**Today** five functions (and three helpers) compute pointers from a `pctx`:
- `pctx_expr` computes the address from an address root.
- `pctx_vexpr` computes the address from a value root.
- `pctx_fexpr` and `pctx_vfexpr` compute the pointer, from an address root and from a value root.
- `pctx_bexpr` is `if syn_sized 𝔅 then pctx_vexpr else pctx_vfexpr`.

`pctx_fexpr` and `pctx_vfexpr` look ahead at every pointer step: `pctx_holeb K`, then
`pctx_fat K true`. With that look-ahead they decide whether the pointer loaded at this step must
stay fat, so that the decision depends on the rest of the path. `PResUniq` differs from `PUniq` in
`pctx_vexpr` (no `shr_root_expr`), in `pctx_fexpr` and in `pctx_vfexpr` (no tail branch). 246
statements mention these functions: 151 in `typing/*.v` (54 typing rules, 42 `wp_` lemmas) and 95
in 27 example files (§2).

**Proposal** (§4):
- A `place_expr` syntax: `PELocal e | PEDeref k p | PEField offset k p | PEDowncast i p` (MiniRust's
  `Local`, `Deref` of the load of a place, `Field`, `Downcast`). It also has four VerusBelt slice
  steps: `PESubL px p | PESubR px sz p | PEElem p | PEUnsize n p`.
- One translation `pctx_place : pctx 𝔅 𝔄 → place_expr → place_expr`, with an accumulator. All
  four pointer steps (`POwn`, `PUniq`, `PShr`, `PResUniq`) become `PEDeref (syn_kind 𝔄')`.
- Two structural functions on `place_expr`. `pe_addr` is MiniRust's `place.ptr.thin_pointer`.
  `pe_ptr` is MiniRust's `place.ptr`, used by `AddrOf`: it is wide exactly when the kind of the
  place is `MKLen`. `pe_ptr` reuses `pe_addr` for the steps whose result is thin, as MiniRust's
  `ptr.widen(None)` does.

The old names become thin wrappers:
- `pctx_expr K e := pe_addr (pctx_place K (PEAt e))`.
- `pctx_vexpr K e := pe_addr (pctx_place K (PELocal e))`.
- `pctx_vptr K e := pe_ptr (pctx_place K (PELocal e))`. It replaces both `pctx_bexpr` and
  `pctx_vfexpr`.
- `pctx_ptr K e := pe_ptr (pctx_place K (PEAt e))`. It replaces `pctx_fexpr`.

`ptr_tail_expr` and every look-ahead (`pctx_holeb`/`pctx_fat` in the programs) disappear.

**Programs.** The programs are unchanged by computation for these holes:
- every sized hole;
- the whole referent of any pointer step;
- a one-step tail below a loaded pointer.

They change only for tails below a *root value*. `MkTuple [Proj 0 p +ₗ #o; Proj 1 p]` becomes
`let: "f" := p in MkTuple [Proj 0 "f" +ₗ #o; Proj 1 "f"]`: MiniRust evaluates the root once
(decision P1). They also change for multi-step tails, which no example uses. That is 5 literal
programs and 2 helper-lemma statements in 2 example files (§7.3).

**WP lemmas** (§5). One calculus `pe_wp m E p Φ` is defined by recursion on `place_expr`. It is
"the WP of the loads", with a proof-level flag `m` meaning "the metadata is needed". That flag
replaces the program-level look-ahead. One lemma, by one induction on `place_expr`, gives `WP
pe_addr p` and `WP pe_ptr p`. The per-resource lemmas (`pctx_gown`, `pctx_ptrs`, `pctx_vptrs`,
`pctx_sguards`) become WP-free inductions on `K`. 12 address and pointer WP lemmas reduce to 4,
plus thin corollaries with unchanged statements.

**Cost.** About 360 new lines (Stage 1). In Stage 2 about −1000/+450 lines in 10 library files.
Stage 3 touches about 60 lines in examples. The optional Stage 4 touches about 100 lines (§10).

## 1. Inventory of today's functions

### 1.1 The helpers (lpath.v)

| name | line | definition | computes |
|---|---|---|---|
| `px_expr px sz` | 2760 | `ConstLength n ↦ #(n*sz)`; `VariableLength p ↦ (v * #sz)` with `v` the value of `eval_path p` (`#0` if `None`) | the byte offset of the right part of a split slice |
| `shr_root_expr 𝔄 e` | 2777 | `match syn_kind 𝔄 with MKLen => Proj 0 e \| MKThin => e end` | the address of the referent of a pointer value `e` to an `𝔄` (MiniRust's `thin_pointer`) |
| `ptr_load_expr 𝔄 e` | 2790 | `shr_root_expr 𝔄 (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e)` | the address of the referent of the pointer stored at `e`, loaded at the kind of its referent |
| `ptr_tail_expr K e` | 2859 | `let: "f" := Load Na1Ord (ptr_mty (syn_kind 𝔄')) e in MkTuple [pctx_expr K (shr_root_expr 𝔄' "f"); Proj 1 "f"]` | the fat pointer to a hole on a tail path `K` below a pointer loaded from `e`, with one load |

`ptr_mty MKLen = fat_mty` and `ptr_mty MKThin = MPtr` (`prophecy/syn_type.v:811`). `ptr_value l
PMThin = VPtr l` and `ptr_value l (PMLen n) = VTuple [VPtr l; VInt n]` (`:813`). `syn_kind 𝔄` is
`MKLen` for a slice, an unsized cell, and a struct whose last field has kind `MKLen` (`:760`).
`syn_sized 𝔄 → syn_kind 𝔄 = MKThin` (`syn_kind_sized`, `:1186`).

### 1.2 `pctx_expr K e` (lpath.v:2805): the address of the hole, from the address `e` of the root

```coq
| PHole => e
| GPField .. K .. => pctx_expr K (e +ₗ #(struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)))
| PSum   .. K     => pctx_expr K (e +ₗ #(enum_offset EL 𝔄l i))
| PUnion .. K     => pctx_expr K (e +ₗ #(union_offset UL 𝔄l i))
| POpened _ _ _ K => pctx_expr K e
| POwn/PUniq/PShr/PResUniq (pointee 𝔄') K => pctx_expr K (ptr_load_expr 𝔄' e)
| PConcatL K _ _ | PElem _ K | PAsSlice _ _ K => pctx_expr K e
| PConcatR _ K px => pctx_expr K (e +ₗ px_expr px (syn_bsize 𝔄'))
```

This is already MiniRust's `thin_pointer` computation. Each pointer is loaded at the kind of its
own referent. There is no case split on sizedness. It has three uses:
- **owned roots**, `p ◁ₗown{n} lt`, the pointee of a box value `p` with a sized pointee
  (`oroot_val_sized`). Five rules use it: `type_case_oplace`, `type_case_oplace_deep`,
  `type_case_oplace_pshr`, `type_case_oplace_res` and `type_write_union_field_oplace_instr`. Two
  proofs rewrite it to `pctx_vexpr (POwn n K) p` (place_deep.v:305, place_pshr.v:1484);
- **internal address roots** (any `e`), in the WP lemmas and in compositions;
- the **split programs** `pctx_expr K2 (Load Na1Ord MPtr (pctx_vexpr K p))` of
  `type_case_vplace_pshr` and `type_case_oplace_pshr` (place_pshr.v:1409, 1479), and
  `pctx_expr K2 p` of `type_case_vplace_pshr_root` (`:1291`).

### 1.3 `pctx_vexpr K e` (lpath.v:3731): the address of the hole, from the value `e` of the root pointer

```coq
| POwn  (𝔄') K' | PUniq (𝔄') K' | PShr (𝔄') K' => pctx_expr K' (shr_root_expr 𝔄' e)
| PResUniq _ K' => pctx_expr K' e                  (* no shr_root_expr *)
| _ => e
```

It cases on the first step (`PctxVRoot K`, lpath.v:3626) because the root pointer is a value, not
stored in memory. It is used by every read, write, move, memcpy and case rule on value-rooted
places, and by most example programs (85 example statements).

### 1.4 `pctx_fexpr K e` (lpath.v:2869): the pointer to the hole, from an address root

It is `pctx_expr` except at pointer steps:

```coq
| POwn/PUniq/PShr (𝔄') K =>
    if pctx_holeb K then Load Na1Ord (ptr_mty (syn_kind 𝔄')) e   (* whole referent: the loaded pointer *)
    else if pctx_fat K true then ptr_tail_expr K e               (* tail path below: one let *)
    else pctx_fexpr K (ptr_load_expr 𝔄' e)                       (* deeper *)
| PResUniq (𝔄') K =>
    if pctx_holeb K then Load Na1Ord (ptr_mty (syn_kind 𝔄')) e
    else pctx_fexpr K (ptr_load_expr 𝔄' e)                       (* no tail branch *)
```

It is meaningful under `pctx_uend K = Some κ` (pctx_acc.v:189, the hole is the whole referent of
the innermost unique borrow) or `pctx_ltail K` (place_puniq.v:1232, the hole is on a tail path
below the last pointer step). The program decides at each pointer step, by looking at the
**rest** of the path, whether that pointer's metadata survives to the end.

### 1.5 `pctx_vfexpr K e` (lpath.v:3748): the pointer to the hole, from a value root

```coq
| POwn/PUniq/PShr (𝔄') K' =>
    if pctx_holeb K' then e
    else if pctx_fat K' true then MkTuple [pctx_vexpr K e; Proj 1 e]   (* the root evaluated twice *)
    else pctx_fexpr K' (shr_root_expr 𝔄' e)
| PResUniq _ K' => if pctx_holeb K' then e else pctx_fexpr K' e        (* no shr_root, no tail *)
| _ => e
```

### 1.6 `pctx_bexpr K e` (place_puniq.v:1662)

`if syn_sized 𝔅 then pctx_vexpr K e else pctx_vfexpr K e`. This is the up-front sizedness case
split. It is the program of `type_borrow_place_instr`, `type_share_place_instr`,
`type_two_phase_borrow_place_instr` and the projection share and borrow rules. Its side condition
`pctx_bok K` (place_puniq.v:1670) is `syn_sized 𝔅 || is_Some (pctx_uend K) || (syn_kind 𝔅 = MKLen
&& pctx_ltail K)`. The share rules use the analogous `pctx_sok`.

### 1.7 Related non-program functions (unchanged by this design)

- `pctx_thin_ptr` (lpath.v:913): the location of the hole.
- `pctx_rpmeta` (`:1191`): the metadata of the refinement along tails.
- `pctx_fat` (`:2175`): the hole is on a tail path.
- `pctx_hfat` (`:2201`).
- `pctx_vrmeta` and `pctx_vrloc` (`:3769`, `:3789`): the metadata and location of the root
  pointer.
- `pctx_vfat`, `pctx_holeb`, `pctx_uend`, `pctx_ltail`.
- The resources the WP lemmas consume: `pctx_gown` (`:2111`), `pctx_ptrs` (pctx_acc.v:228),
  `pctx_vptrs` (pctx_acc.v:1304) and `pctx_sguards` (place_pshr.v).

### 1.8 Not over `pctx` (out of scope)

- `size_expr`, `root_size_expr` and `drop_boxes` (place_resolve.v:892, 1596, 904) are over
  `lty`/types. They reuse `ptr_load_expr` and `px_expr`.
- `slice_elem` (slice.v:35), `tstruct_field` and `tstruct_elem` (tstruct.v:31, 43) are value-level
  helpers of non-place rules.
- `proj_rborrow_expr` (place_proj_rules.v:253) is a wrapper around `pctx_bexpr`.
- There is no function `pctx_sexpr`. `wp_pctx_sexpr` (place_pshr.v:498) is the WP of `pctx_expr`
  under the guards of shared views.

### 1.9 Why the functions differ: the axes

1. **Root form.** The root is an address (`pctx_expr`, `pctx_fexpr`) or a pointer value
   (`pctx_vexpr`, `pctx_vfexpr`; the first step is consumed by the value, `PctxVRoot`). A third
   form is the owned roots `p ◁ₗown{n}` (an address root on the pointee of a box value).
2. **Address or pointer.** `pctx_expr`/`pctx_vexpr` compute the thin address. `pctx_fexpr`/
   `pctx_vfexpr` compute the pointer (fat for an unsized hole).
3. **Sizedness split.** `pctx_bexpr` chooses between the two recursions by `syn_sized 𝔅`.
4. **Look-ahead.** `pctx_fexpr`/`pctx_vfexpr` decide at each pointer step from `pctx_holeb K`
   and `pctx_fat K true`, so a pointer is kept fat because the final pointer is fat, not because
   of its own type. Together with axis 3, this is what the request removes.
5. **Fat tails.** Below a root value the pointer is `MkTuple [pctx_vexpr K e; Proj 1 e]`: `e` is
   evaluated twice (it is a path in every rule, `wp_pctx_vlfptrs`). Below a loaded pointer it is
   `ptr_tail_expr`: one `let`, and all the tail offsets inside.
6. **`PResUniq` versus `PUniq`.**
   - In the programs: `pctx_vexpr` has no `shr_root_expr`; `pctx_fexpr` and `pctx_vfexpr` have no
     tail branch.
   - Elsewhere, from the representation (the resolved node `res_node` is a thin `ptr_cell`,
     rule-simplification.md R5 (b) and S3):
     - `pctx_sized` requires `syn_sized 𝔄'` (lpath.v:1989);
     - `pctx_ltail (PResUniq _ _) = false`;
     - `pctx_hfat` gives `false` (`PUniq`: `true`);
     - `pctx_vfat` gives `false`;
     - `pctx_vrmeta` gives `PMThin` (`PShr` too);
     - `pctx_vptrs` uses the range `pctx_size K' n` (`PShr` too);
     - `pctx_ptrs` lacks `syn_vsized_of` (`PUniq` has it).

   The program differences are harmless today: every `PResUniq` place has a sized pointee
   (`pctx_res_view_of_wf`, used in `wp_vplace_racc_res_root` and `type_share_vplace_res_root`),
   so `shr_root_expr 𝔄' e = e`. This design removes the program differences only. The
   representation stays.
7. **Slice steps.**
   - `PConcatL` and `PElem` add no offset.
   - `PConcatR` adds `px_expr`.
   - `PAsSlice` adds nothing.

   A runtime index `b[i]` is `PConcatR _ (PConcatL (PElem w PHole) _ (ConstLength 1))
   (VariableLength i)`, giving `Proj 0 b +ₗ i * #sz`. `PElem` itself carries no index: it is the
   only element of a slice of length 1, at offset 0 (the brief's "PElem (index with runtime path)"
   is `PConcatR` with a `VariableLength`). The hole is never a whole slice part
   (`pctx_swf`; layout-meta-and-slices.md §8.10, VD4; `pctx_hnsl`, lty_wf.v:397). So no program today computes the metadata of a slice
   part.
8. **`POpened` and `RsvBlocked`.** `POpened` is transparent in every function. `RsvBlocked` is a
   leaf (`lty`), not a `pctx` step. The `_rsvblk` rules use `pctx_vexpr`/`pctx_vfexpr` like the
   others.

### 1.10 Program shapes today, by hole

| hole | program today |
|---|---|
| sized leaf, value root | `pctx_vexpr K p` (address) |
| whole referent of the root pointer (`PUniq κ PHole`, …) | `p` |
| whole referent of a loaded pointer | `Load Na1Ord (ptr_mty k) a` |
| tail below the root value | `MkTuple [Proj 0 p +ₗ #o₁ +ₗ … ; Proj 1 p]` |
| tail below a loaded pointer | `let: "f" := Load Na1Ord fat_mty a in MkTuple [Proj 0 "f" +ₗ #o₁ +ₗ …; Proj 1 "f"]` |
| `PResUniq` root, sized | `pctx_expr K' p` |

## 2. Uses

There are 246 statements whose statement (before `Proof.`, comments removed) mentions at least
one of `pctx_expr` (E), `pctx_vexpr` (V), `pctx_bexpr` (B), `pctx_vfexpr` (VF), `pctx_fexpr`
(F), `shr_root_expr` (R), `px_expr` (X), `ptr_load_expr` (L), `ptr_tail_expr` (T),
`root_size_expr` (RS) and `size_expr` (S). They were found by a script over every `.v` file.

| name | lib statements | example statements |
|---|---|---|
| pctx_expr | 33 | 0 |
| pctx_vexpr | 54 | 85 |
| pctx_bexpr | 16 | 6 |
| pctx_vfexpr | 22 | 0 |
| pctx_fexpr | 14 | 0 |
| shr_root_expr | 18 | 4 |
| px_expr | 6 | 0 |
| ptr_load_expr | 13 | 0 |
| ptr_tail_expr | 7 | 0 |
| root_size_expr | 5 | 4 |
| size_expr | 3 | 0 |

The library has 151 statements: 9 definitions, 3 fixpoints, 4 instances and 135 lemmas. 54 of
the lemmas are typing rules (`type_*`), and 27 of those are in `interface.md`; 42 are `wp_*`. The
examples have 95 lemmas in 27 files. Raw occurrences: 385 lines in the library and 105 in the
examples. Proof scripts unfold these names in 37 lines (`cbn [pctx_…expr]`, `rewrite
/pctx_…expr`) in 13 files. The full list is in the appendix.

The helper lemmas that this design deletes or merges have few uses:
- `pctx_expr_fexpr` 2;
- `pctx_vexpr_vfexpr` 2, `_sized` 3;
- `pctx_bexpr_sized` 3;
- `pctx_fexpr_app_gen` 2, `pctx_vfexpr_app_gen` 1, `pctx_vfexpr_app_shr` 1;
- `wp_ptr_tail_expr` 2, `wp_ptr_tail_val` 1;
- `wp_shr_fexpr_fat` 1, `wp_shr_vfexpr_fat` 1;
- `wp_pctx_expr_fat` 2;
- `wp_pctx_fptrs` 2, `wp_pctx_lfptrs` 2;
- `wp_pctx_vfptrs` 5, `wp_pctx_vlfptrs` 5.

The kept WP lemmas have more uses: `wp_pctx_ptrs` 5, `wp_pctx_vptrs` 13, `wp_pctx_expr(_mask)`
2+6 and `wp_pctx_sexpr` 9.

## 3. MiniRust reference (`~/minirust/spec/lang`)

`syntax.md` defines `PlaceExpr`:
- `Local(name)`;
- `Deref { operand: ValueExpr, ty }`;
- `Field { root, field }`;
- `Index { root, index: ValueExpr }`;
- `Downcast { root, discriminant }`.

A pointer stored in memory is dereferenced as `Deref { operand: Load { source: place } }`.

`step/expressions.md` defines `eval_place`, which returns `Place { ptr: WidePtr, aligned }`.
`WidePtr` is the record `(thin_pointer, metadata)` of the specification, not a runtime tuple:
- `Local`: the local's pointer, `widen(None)` (locals are sized).
- `Deref`: the pointer value of the operand, as is. It is wide iff the value is (its pointer type
  has the metadata kind of its pointee).
- `Field`: `ptr_offset_inbounds(root.ptr.thin_pointer, offset)`, then
  `widen(root.ptr.metadata)` if the field type is unsized ("Unsized fields should retain the
  metadata"), else `widen(None)`. Only the last field of a tuple may be unsized; its offset is
  `tail_offset(tail_align)` (static for slices).
- `Index`: `thin_pointer + index * elem_size`, `widen(None)`; a slice takes its count from
  `root.ptr.metadata`.
- `Downcast`: the same place (the variant type contains the whole enum).
- `AddrOf` (value): `place.ptr`, wide if the place is. `Load` (value): `typed_load` at
  `place.ptr.thin_pointer` (the type is sized).

So each place has a thin pointer and a metadata, decided by the step and the types at that step.
The metadata is read only by `AddrOf` (and `Index` on slices). A pointer value is evaluated once.

## 4. The proposal

### 4.1 Syntax (new file `typing/place_expr.v`, after `ltype.v`, before `lpath.v`)

```coq
(** MiniRust's [PlaceExpr] for VerusBelt's places: the steps of a place, the root innermost.
    [k] is the metadata kind ([meta_kind]) of the referent of the step. *)
Inductive place_expr : Type :=
| PELocal (e: expr)                        (* [Local]: a local holding the value [e] (a value root) *)
| PEDeref (k: meta_kind) (p: place_expr)   (* [Deref {operand: Load {source: p}}]: the referent, of
                                              kind [k], of the pointer stored at [p] (of [e] itself
                                              for [p = PELocal e]) *)
| PEField (offset: nat) (k: meta_kind) (p: place_expr)   (* [Field]: at offset [offset]; [k = MKLen]: an
                                              unsized tail, which keeps the metadata of [p] *)
| PEDowncast (i: nat) (p: place_expr)      (* [Downcast]: the variant [i] (the same pointer) *)
(* VerusBelt's slice places (layout-meta-and-slices.md §8; no MiniRust counterpart): *)
| PESubL (px: plen) (p: place_expr)        (* the first [px] elements *)
| PESubR (px: plen) (sz: nat) (p: place_expr)  (* the elements from [px] on (of size [sz]) *)
| PEElem (p: place_expr)                   (* the element of a slice of one element: [Index 0] *)
| PEUnsize (n: nat) (p: place_expr).       (* an array of [n] as a slice *)

(** The place at the address [e]: the referent of the thin pointer [e]. *)
Notation PEAt e := (PEDeref MKThin (PELocal e)).

(** The metadata kind of a place. *)
Definition pe_kind (p: place_expr) : meta_kind :=
  match p with
  | PEDeref k _ | PEField _ k _ => k
  | PESubL _ _ | PESubR _ _ _ | PEUnsize _ _ => MKLen
  | PELocal _ | PEDowncast _ _ | PEElem _ => MKThin
  end.
```

`PELocal` is the root of value-rooted places. VerusBelt's `p ◁ₗ lt` places a value `p`, not a
memory cell, at the root. MiniRust would put the value in a local `x` and write `*x` as
`Deref {Load (Local x)}`. Here `Load (PELocal e)` is `e`. `PEAt e` is the place at address `e`,
which owned roots and internal address roots use. It is MiniRust's `Deref` of a thin raw pointer.

### 4.2 `place_expr → expr`

```coq
(** The thin pointer of a pointer value [v] of kind [k] ([shr_root_expr]). *)
Definition ptr_addr (k: meta_kind) (v: expr) : expr :=
  match k with MKLen => Proj 0 v | MKThin => v end.

(** The number of elements [px] (the value of its path, [#0] if none; [px_expr] is it times the size). *)
Definition px_cnt (px: plen) : expr :=
  match px with
  | ConstLength n => #n
  | VariableLength p => match eval_path p with Some v => of_val v | None => #0%nat end
  end.

(** MiniRust's [place.ptr.thin_pointer]. *)
Fixpoint pe_addr (p: place_expr) : expr :=
  match p with
  | PELocal e => e                                   (* junk: a value is not in memory *)
  | PEDeref k q =>
      ptr_addr k (match q with PELocal e => e | _ => Load Na1Ord (ptr_mty k) (pe_addr q) end)
  | PEField offset _ q => (pe_addr q +ₗ #offset)%E
  | PEDowncast _ q | PESubL _ q | PEElem q | PEUnsize _ q => pe_addr q
  | PESubR px sz q => (pe_addr q +ₗ px_expr px sz)%E
  end.

(** MiniRust's [Load {source: q}] of a pointer of kind [k]. *)
Definition pe_load (k: meta_kind) (q: place_expr) : expr :=
  match q with PELocal e => e | _ => Load Na1Ord (ptr_mty k) (pe_addr q) end.

(** MiniRust's [ptr.widen(root.ptr.metadata)] after the offset [offset] of a field: the pointer
    [v] evaluated once. *)
Definition widen (v offset: expr) : expr :=
  (let: "f" := v in MkTuple [Proj 0 "f" +ₗ offset; Proj 1 "f"])%E.

(** MiniRust's [place.ptr] ([AddrOf]): thin or wide by the kind of the place. *)
Fixpoint pe_ptr (p: place_expr) : expr :=
  match p with
  | PELocal e => e
  | PEDeref k q => pe_load k q
  | PEField offset MKLen q => widen (pe_ptr q) #offset
  | PEField offset MKThin q => (pe_addr q +ₗ #offset)%E
  | PEDowncast _ q | PEElem q => pe_addr q
  | PESubL px q => MkTuple [pe_addr q; px_cnt px]
  | PESubR px sz q =>
      (let: "f" := pe_ptr q in
       MkTuple [Proj 0 "f" +ₗ px_expr px sz; BinOp (IntOp ISub usize) (Proj 1 "f") (px_cnt px)])%E
  | PEUnsize n q => MkTuple [pe_addr q; #n]
  end.
```

Two functions, each one structural recursion over `place_expr`. Neither looks at anything
beyond the current step and its type. `pe_ptr` calls `pe_addr` on the sub-place whenever the step
drops the metadata, which is MiniRust's `widen(None)`. By computation, `pe_ptr p = pe_addr p` when
`pe_kind p = MKThin` (`pe_ptr_thin`, a one-line `destruct`).

The `PELocal` junk values (`pe_addr (PELocal e) = e`) give `pctx_vexpr PHole e = e`, as today's
`_ => e`. For a non-`PctxVRoot` context such as `GPField … PHole …`, `pe_addr` gives `e +ₗ #o`
where today's function gives `e`. No statement uses that case.

### 4.3 `pctx → place_expr` (lpath.v, after `pctx`)

```coq
Fixpoint pctx_place {𝔅 𝔄} (K: pctx 𝔅 𝔄) (p: place_expr) : place_expr :=
  match K with
  | PHole => p
  | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K la =>
      pctx_place K (PEField (struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb))
        (if u && hnilb la then syn_kind 𝔄 else MKThin) p)
  | @PSum _ 𝔄l EL _ i _ K => pctx_place K (PEField (enum_offset EL 𝔄l i) MKThin (PEDowncast i p))
  | @PUnion _ 𝔄l UL _ i _ K => pctx_place K (PEField (union_offset UL 𝔄l i) MKThin p)
  | POpened _ _ _ K => pctx_place K p
  | @POwn _ 𝔄' _ K | @PUniq _ 𝔄' _ K | @PShr _ 𝔄' _ K | @PResUniq _ 𝔄' _ K =>
      pctx_place K (PEDeref (syn_kind 𝔄') p)
  | PConcatL K _ px => pctx_place K (PESubL px p)
  | @PConcatR _ 𝔄' _ K px => pctx_place K (PESubR px (syn_bsize 𝔄') p)
  | PElem _ K => pctx_place K (PEElem p)
  | PAsSlice n _ K => pctx_place K (PEUnsize n p)
  end.
```

**The kind at each step, by the type of the referent.**

| `pctx` step | `place_expr` | kind of the new place | MiniRust |
|---|---|---|---|
| `GPField L u lb K la`, the tail (`u && hnilb la`) | `PEField offset (syn_kind 𝔄)` | the kind of the tail type, which is the struct's (`syn_kind (gstructₛ L true (… ++ [𝔄])) = syn_kind 𝔄`, syn_type.v:760) | `Field`, unsized tail keeps the metadata |
| `GPField`, another field | `PEField offset MKThin` | thin (non-tail fields are sized, MiniRust WF) | `Field`, `widen(None)` |
| `PSum EL tyl i w K` | `PEField (enum_offset EL 𝔄l i) MKThin (PEDowncast i _)` | thin (variants are sized) | `Downcast`, then the payload `Field` |
| `PUnion UL tyl i w K` | `PEField (union_offset UL 𝔄l i) MKThin` | thin (union fields are sized) | `Field` of a union |
| `POwn n`, `PUniq κ`, `PShr κ`, `PResUniq κ` (pointee `𝔄'`) | `PEDeref (syn_kind 𝔄')` | the kind of the pointee; the pointer is loaded at `ptr_mty` of that kind | `Deref {Load}` |
| `PConcatL K r px` | `PESubL px` | `MKLen` (a slice) | (subslice) |
| `PConcatR l K px` | `PESubR px (syn_bsize 𝔄')` | `MKLen` | (subslice) |
| `PElem w K` | `PEElem` | thin (elements are sized) | `Index 0` |
| `PAsSlice n ty K` | `PEUnsize n` | `MKLen` | (unsizing) |
| `POpened ty κo κl K` | none (transparent) | the kind of `K`'s root | none |

The non-tail field kind is `MKThin` (by the step), not `syn_kind 𝔄`. The two agree for every
well-formed type, and the step form keeps the kind of every place consistent with the kind of its
metadata by construction (§5). Without it, `pe_wp` would need a well-formedness premise.

Each place has a kind fixed by its own type. A pointer step always loads at the kind of its own
pointee. A place's metadata is used only if the steps after it keep it, which is the same rule as
MiniRust's `widen`.

### 4.4 The wrappers (the new definitions of the old names)

```coq
Definition pctx_expr  {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_addr (pctx_place K (PEAt e)).
Definition pctx_vexpr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_addr (pctx_place K (PELocal e)).
Definition pctx_ptr   {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_ptr  (pctx_place K (PEAt e)).     (* was pctx_fexpr *)
Definition pctx_vptr  {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_ptr  (pctx_place K (PELocal e)).  (* was pctx_bexpr and pctx_vfexpr *)
Notation shr_root_expr 𝔄 e := (ptr_addr (syn_kind 𝔄) e).
Definition ptr_load_expr (𝔄: syn_type) (e: expr) : expr := pe_addr (PEDeref (syn_kind 𝔄) (PEAt e)).
Arguments pctx_expr {_ _} !K e /.   (* and likewise for the other three: [/=] unfolds them *)
```

`ptr_load_expr 𝔄 e` reduces to `ptr_addr (syn_kind 𝔄) (Load Na1Ord (ptr_mty (syn_kind 𝔄))
e)`, which is today's term. `drop_boxes` keeps using it.

### 4.5 Programs, old against new

All of these were checked by unfolding the definitions above on the constructors.
- `pctx_expr K e` (new) is today's `pctx_expr K e` for every `K`, step by step. At a pointer step
  `pe_addr (PEDeref k (PEAt e')) = ptr_addr k (Load (ptr_mty k) (ptr_addr MKThin e')) =
  ptr_load_expr 𝔄' e'`.
- `pctx_vexpr K e` (new) is today's for `POwn`, `PUniq` and `PShr` roots. For `PResUniq` the new
  program is `pctx_expr K' (shr_root_expr 𝔄' e)`, equal to today's `pctx_expr K' e` for a sized
  pointee (by computation for concrete types, `shr_root_expr_sized` for abstract ones).
- `pctx_vptr K e` against `pctx_bexpr`/`pctx_vfexpr`:

| hole | today | new |
|---|---|---|
| sized hole (any `pctx_bok` disjunct 1) | `pctx_vexpr K e` | the same (`pe_ptr_thin`; by computation when concrete) |
| whole referent of the root (`K = PUniq κ PHole` …) | `e` | `e` |
| whole referent of a loaded pointer | `Load Na1Ord (ptr_mty k) a` | the same |
| one tail step below a loaded pointer | `ptr_tail_expr`: `let: "f" := Load … a in MkTuple [Proj 0 "f" +ₗ #o; Proj 1 "f"]` | the same (`widen`) |
| *n* ≥ 2 tail steps below a loaded pointer | one `let`, offsets summed | nested `let`s, one per tail step |
| tail below the root value | `MkTuple [Proj 0 e +ₗ #o; Proj 1 e]` | `let: "f" := e in MkTuple [Proj 0 "f" +ₗ #o; Proj 1 "f"]` (P1) |
| whole slice part (excluded by `pctx_swf`) | the address | `MkTuple [addr; count]`, or the subtraction for `PESubR` |

`pctx_bok`/`pctx_sok` stay as the typing side conditions: which leaves can be borrowed or shared.
They no longer have anything to do with the program, which is total and correct for every `K`.

### 4.6 Syntactic lemmas (replacing today's)

- `pe_ptr_thin : pe_kind p = MKThin → pe_ptr p = pe_addr p`.
- `pctx_place_kind_thin : syn_kind 𝔅 = MKThin → pe_kind r = MKThin → pe_kind (pctx_place K r) =
  MKThin`, by induction on `K`. Hence `pctx_vptr_sized : Sized 𝔅 → pctx_vptr K e = pctx_vexpr K
  e`, which replaces `pctx_bexpr_sized` and `pctx_vexpr_vfexpr_sized`.
- `pctx_place_app : pctx_place (pctx_app K1 K2) r = pctx_place K2 (pctx_place K1 r)`, by
  induction, with no premise. It replaces `pctx_expr_app` (unchanged statement), `pctx_vexpr_app`
  (which loses `PctxVRoot`), and `pctx_fexpr_app_gen`/`_shr` and `pctx_vfexpr_app_gen`/`_shr`.
- `pe_addr_rebase : (∀ e, q ≠ PELocal e) → pe_addr (pctx_place K q) = pe_addr (pctx_place K
  (PEAt (pe_addr q)))`. It turns a composed program into the split forms of §1.2. With
  `ptr_mty (syn_kind 𝔅) = MPtr` for a sized `𝔅` it gives `pctx_vexpr (pctx_app K (PShr κ K2)) p =
  pctx_expr K2 (Load Na1Ord MPtr (pctx_vexpr K p))`.
- `pctx_place_retype` replaces `pctx_expr_retype` (same premises).
- `pe_addr_closed`, `pe_ptr_closed` (`Closed X r → Closed X …`, the bodies of the `let`s being
  closed under `"f"`), `subst_pe_addr` and `subst_pe_ptr` (substitution acts on the root
  expression only). They replace the 8 `*_closed(_gen)` lemmas and the 5 `subst_*` lemmas of
  lpath.v and place_proj_rules.v.
- `pe_addr_not_val` replaces `ptr_load_expr_not_val`, `pctx_expr_not_val` and `pctx_expr_val`.

## 5. WP lemmas

### 5.1 One calculus, one lemma

```coq
(** The weakest precondition of evaluating the place [p] to a location and a metadata,
    in terms of the WPs of its root and of its loads. [m]: the metadata of [p] is needed
    (it is for [pe_ptr], not for [pe_addr]). *)
Fixpoint pe_wp (m: bool) (E: coPset) (p: place_expr) (Φ: thin_ptr → ptr_meta → iProp Σ) : iProp Σ :=
  match p with
  | PELocal e => WP e @ E {{ v, ∃ l, ⌜v = #l⌝ ∗ Φ l PMThin }}
  | PEDeref k q =>
      let Ψ := λ v, (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗ Φ l pm)%I in
      match q with
      | PELocal e => WP e @ E {{ Ψ }}
      | _ => pe_wp false E q (λ l _, WP Load Na1Ord (ptr_mty k) #l @ E {{ Ψ }})
      end
  | PEField offset k q =>
      pe_wp (m && bool_decide (k = MKLen)) E q (λ l pm,
        ⌜m → k = MKLen → pm_kind pm = MKLen⌝ ∗ Φ (l +ₗ offset) (if k is MKLen then pm else PMThin))
  | PEDowncast _ q | PEElem q => pe_wp false E q (λ l _, Φ l PMThin)
  | PESubL px q => pe_wp false E q (λ l _, ⌜m → px_ok px⌝ ∗ Φ l (PMLen (px_len px)))
  | PESubR px sz q =>
      pe_wp m E q (λ l pm, ⌜px_ok px⌝ ∗
        ⌜m → ∃ n, pm = PMLen n ∧ px_len px ≤ n ∧ int_in_range usize n⌝ ∗
        Φ (l +ₗ (px_len px * sz)%nat) (PMLen (pm_len pm - px_len px)))
  | PEUnsize n q => pe_wp false E q (λ l _, Φ l (PMLen n))
  end.

Lemma pe_wp_mono m E p Φ Ψ : (∀ l pm, Φ l pm -∗ Ψ l pm) -∗ pe_wp m E p Φ -∗ pe_wp m E p Ψ.

Lemma wp_pe E p :
  (∀ Φ, pe_wp false E p (λ l _, Φ #l) -∗ WP pe_addr p @ E {{ Φ }}) ∧
  (∀ Φ, pe_wp true E p (λ l pm, Φ (MLitV (ptr_value l pm))) -∗ WP pe_ptr p @ E {{ Φ }}).
```

The proof is one induction on `p`. The two halves are proved together, because `pe_ptr` uses
`pe_addr` on sub-places. The cases:
- `wp_bind`, then `wp_op` for the offsets.
- `Proj`/`MkTuple` pure steps, as in today's `wp_root_pm` and `wp_ptr_tail_val`.
- The `let`, through `wp_let` with the closed body.
- `ISub` in range, for `PESubR`.

`px_expr`/`px_cnt` evaluate from `px_ok`, as in today's `PConcatR` case of `wp_pctx_expr_mask`.
The side conditions are pure. Their exact form is settled when Stage 1 is written: the `m →`
guards only state what `pe_ptr` evaluates and `pe_addr` does not. About 150 lines with
`pe_wp_mono`.

**The flag `m` is the old look-ahead, moved into the proof.** `m` becomes `false` below every step
that drops the metadata, and stays `true` exactly along tail fields of kind `MKLen` and through
`PESubR`. For a `pctx`, the root's `m` is `pctx_fat K true` restricted to kinds `MKLen`. That is
the condition `pctx_fexpr`/`pctx_vfexpr` test in the program today; here it only says which pure
facts about metadata the proof must supply.

### 5.2 The per-resource lemmas (WP-free inductions on `K`)

Each resource family gets one lemma, by induction on `K` generalizing the root place `r`. It turns
the resource into `pe_wp` of `pctx_place K r`, given `pe_wp` of `r`, using `pe_wp_mono` and, at
pointer steps, the load lemmas `wp_ptr_load_pm`/`wp_ptr_vload`, which are kept. The pattern for
the owned case:

```coq
Lemma pctx_gown_pe_wp {fv 𝔅 𝔄} E (K: pctx 𝔅 𝔄) n pm m x ζm q d g tid l r b Φ :
  pe_wp (b && pctx_fat K true) E r (λ l0 pm0, ⌜l0 = l⌝ ∗ …) -∗
  pctx_gown fv K n pm m x ζm q d g tid l -∗
  (pctx_gown fv K n pm m x ζm q d g tid l -∗ Φ (pctx_thin_ptr K n x l) (pctx_hmeta K x pm0)) -∗
  pe_wp b E (pctx_place K r) Φ.
```

`pctx_hmeta K x pm0` is the metadata the steps compute. It is the metadata of the loaded or root
pointer, kept along tails, and `PMThin`/`PMLen …` at the other steps. Two lemmas relate it to
`syn_pmeta (pctx_get K x)`:
- `pctx_hmeta_uend` for `pctx_uend K = Some κ`;
- `pctx_hmeta_fat` for tails, as `pctx_fat_pmeta`, place_puniq.v:1188.

Those are the conditions the callers have today.

| family | today (lines) | new |
|---|---|---|
| `pctx_gown` | `wp_pctx_expr_mask` (58), `wp_pctx_expr` (8) | `pctx_gown_pe_wp` (~40); both `wp_` statements unchanged, ~5-line corollaries of `wp_pe` |
| `pctx_ptrs` | `wp_pctx_ptrs` (65), `wp_pctx_fptrs` (78), `wp_pctx_lfptrs` (69), `wp_ptr_tail_expr` (30), `wp_pctx_expr_fat` (10) | `pctx_ptrs_pe_wp` (~45); `wp_pctx_ptrs` (unchanged statement) and `wp_pctx_ptr` (pointer, any hole; ~8 each); `fptrs`/`lfptrs` become 3-line corollaries or are inlined at their 4 call sites |
| `pctx_vptrs` | `wp_pctx_vptrs` (15), `wp_pctx_vfptrs` (28), `wp_pctx_vlfptrs` (69), `wp_shr_vfexpr_fat` (27) | `pctx_vptrs_pe_wp` (~35): the root is `PELocal p` and the first `PEDeref` takes `WP p` directly; `wp_pctx_vptrs` (unchanged) and `wp_pctx_vptr` |
| `pctx_sguards` (shared views) | `wp_pctx_sexpr` (64), `wp_shr_fexpr_fat` (10), `wp_ptr_tail_val` (29) | `pctx_sguards_pe_wp` (~40; the guarded load `wp_ptr_load_vguarded` at the `PEDeref` premise, later credits as now); `wp_pctx_sexpr` (unchanged statement) |

`pctx_vptrs_pe_wp` does not need the root to be pure. `pe_ptr` evaluates the root once, also
for tails (P1).

`wp_pshr_hole`, `wp_pshr_open_root(_thin)`, `wp_pshr_open_val`, `wp_pshr_open`, `wp_view_racc`,
`wp_view_sacc` and the `wp_vplace_*acc*` lemmas mention `pctx_expr`/`pctx_vexpr` only as the
program of their conclusion. Their statements are unchanged. Their proofs change only where they
unfold `pctx_expr` one step at a time; they go through `pctx_place_app`/`pe_addr_rebase` instead.
`wp_pshr_open_root_thin` becomes a one-line instance (`ptr_addr MKThin e = e`).

## 6. `PResUniq`

In the programs `PResUniq` is `PUniq`: one `pctx_place` case for the four pointer steps.
Consequences:
- `pctx_vexpr (PResUniq κ K') p` gains `shr_root_expr 𝔄'`. The lemmas that evaluate it on a
  thin resolved node rewrite with `shr_root_expr_sized` (the pointee is sized by
  `pctx_res_view_of_wf`): `wp_vplace_racc_res`, `wp_vplace_racc_res_root`, `wp_vplace_racc_ores`,
  `type_share_vplace_res`, `type_share_vplace_res_root` and `wp_vplace_macc_uniq` if it reaches
  `PResUniq`. That is 2 to 6 one-line rewrites.
- `pctx_ptr`/`pctx_vptr` below `PResUniq` follow the types. This includes tails, which stay
  unreachable while `pctx_ltail`, `pctx_sized` and `pctx_hfat` exclude them.

The representation differences listed in §1.9 (6) are out of scope: the thin `res_node` and the
fat resolved nodes of rule-simplification.md S3, skipped there as R5 (b). One cheap follow-on is
optional: `pctx_vrmeta` could give `syn_pmeta` of the referent for all four pointer steps instead
of `PMThin` for `PShr` and `PResUniq`. It would let `pctx_vptrs_pe_wp` treat the four uniformly.
It changes no rule statement, because `pctx_vrmeta` is used only in WP lemmas.

## 7. Migration

### 7.1 Names (decision P5)

The recommended end state:

| today | new | kind |
|---|---|---|
| `pctx_expr` | `pctx_expr` | Definition over `pe_addr ∘ pctx_place … (PEAt _)` |
| `pctx_vexpr` | `pctx_vexpr` | Definition over `pe_addr ∘ pctx_place … (PELocal _)` |
| `pctx_bexpr`, `pctx_vfexpr` | `pctx_vptr` | Definition over `pe_ptr ∘ pctx_place … (PELocal _)` |
| `pctx_fexpr` | `pctx_ptr` | Definition over `pe_ptr ∘ pctx_place … (PEAt _)` |
| `ptr_tail_expr` | (deleted; it is `pe_ptr` of a tail) | |
| `shr_root_expr` | `shr_root_expr` (notation for `ptr_addr (syn_kind 𝔄)`) | Notation |
| `ptr_load_expr`, `px_expr` | unchanged (moved to place_expr.v / defined via `pe_addr`) | Definition |

During Stage 2, `pctx_bexpr`, `pctx_vfexpr` and `pctx_fexpr` are kept as `Notation`s for the new
names, so that every statement elaborates unchanged. Stage 3 renames them with `sed`: about 169
occurrences, 52 + 62 + 34 + 21 including `ptr_tail_expr`. Stage 4 deletes the notations.

### 7.2 Statement changes in the library

- **Unchanged text** (same name, new definition): all 33 `pctx_expr` and all 54 `pctx_vexpr`
  statements. For `PResUniq` the meaning changes, but it is equal for the sized pointees that every
  rule has.
- **Renamed program**: 16 `pctx_bexpr` statements and 22 `pctx_vfexpr` statements become
  `pctx_vptr`; 14 `pctx_fexpr` statements become `pctx_ptr`. Among them are
  `type_borrow_place_instr`, `type_share_place_instr`, `type_two_phase_borrow_place_instr`, the
  projection share and borrow rules (`type_share_proj(_unfolded)_instr`,
  `type_borrow_proj(_root|_unfolded)_instr`, `type_read_proj_shr_instr`), and the internal
  `type_share_vplace_*`, `type_borrow_vplace_*` and `type_two_phase_borrow_vplace_*` rules.
  - The rules whose program is `pctx_vfexpr` but which also have a `pctx_uend`/`pctx_ltail` or
    `Sized` premise keep those premises: they are typing conditions.
  - `type_share_vplace_shr_tail` (place_fat.v:535) keeps its statement with `pctx_vptr`. Its
    proof's case split on `pctx_holeb K1` (the program part) goes away. The typing part stays.
  - `type_share_vplace_shr_tail_vroot` states `pctx_fexpr (PShr κ K2) (pctx_vexpr K1 p)`; it
    becomes `pctx_vptr (pctx_app K1 (PShr κ K2)) p` by `pctx_place_app` and `pe_addr_rebase`.
- **Deleted** (with their uses):
  - `pctx_fexpr`, `pctx_vfexpr`, `pctx_bexpr` and `ptr_tail_expr`, as definitions;
  - `pctx_expr_fexpr`, `pctx_vexpr_vfexpr(_sized)`, `pctx_bexpr_sized` and
    `pctx_(v)fexpr_app_(gen|shr)`;
  - `wp_ptr_tail_expr`, `wp_ptr_tail_val`, `wp_shr_fexpr_fat`, `wp_shr_vfexpr_fat` and
    `wp_pctx_expr_fat`;
  - `wp_pctx_fptrs`, `wp_pctx_lfptrs`, `wp_pctx_vfptrs` and `wp_pctx_vlfptrs` (or kept as
    corollaries);
  - the closed and subst lemmas of §4.6.
- **Optional simplifications** (Stage 4, P6):
  - The split programs of `type_case_vplace_pshr`, `type_case_oplace_pshr` and
    `type_case_vplace_pshr_root` (`pctx_expr K2 (Load Na1Ord MPtr (pctx_vexpr K p))`,
    `pctx_expr K2 p`) become `pctx_vexpr (pctx_app K (PShr κ K2)) p` and `pctx_vexpr (PShr κ K2)
    p`.
  - The five owned-root `pctx_expr K p` statements become `pctx_vexpr (POwn n K) p`, as their
    proofs already rewrite.

  These are equalities under the `Sized` premises the rules have. They need no new reasoning,
  but they change public statements and their example uses.

### 7.3 Examples

- **Statements**: 85 statements mention `pctx_vexpr`; they are unchanged. 6 mention `pctx_bexpr`:
  `borrow_opened`, `Kbs_bexpr`, `Kt_bexpr`, `box_shr_tail_expr`, `tail_shr_expr` and
  `Kdat_bexpr`. They are renamed, and 2 of them change their right-hand side under P1 (a):
  - `tstruct_fat.v:286` `tail_shr_expr`;
  - `tstruct_uniq_fat.v:36` `Kdat_bexpr`.
- **Literal programs that change** under P1 (a), with value-root tails:
  - `tstruct_fat.v:73`, `:207` and `:302`;
  - `tstruct_uniq_fat.v:75` and `:217`.

  Each becomes `let: "f" := "b" in MkTuple [Proj 0 "f" +ₗ #S_data_offset; Proj 1 "f"]` (and likewise
  for `"s"` and `vs`), plus the doc comments at `tstruct_fat.v:17` and `tstruct_uniq_fat.v:18`.
  Under P1 (b) none change.
- **Unchanged literal programs**:
  - `box_fat_nodes.v:492/498/513` and `shr_fat.v:156/164`: one tail step below a loaded pointer;
    `widen` is exactly `ptr_tail_expr`'s shape.
  - The `b_elem`/`bx_elem`/`w_elem` notations (`box_conv.v:41`, `slice_field.v:259`,
    `uniq_giveup.v:82`): addresses.
- **Proof scripts**: `rewrite /pctx_bexpr /= /ptr_tail_expr …` in `box_fat_nodes.v:494` and
  `shr_fat.v:157`, `rewrite /pctx_bexpr …` in `tstruct_fat.v:288`, `tstruct_uniq_fat.v:40` and
  `tstruct_proj.v:351/402`. These 6 lines become `rewrite /pctx_vptr /= …` or plain `/=`.
- The about 60 `K*_vexpr` helper lemmas are proved by `done` or `by rewrite /= …`. The program they
  compute is the same term, so they need no change if `/=` unfolds the new definitions (the
  `Arguments … /` of §4.4).

## 8. Risks

1. **Programs computed by reflexivity.** For every hole except tails below a root value and
   multi-step tails, the new functions compute exactly today's terms (§4.5). Each non-pointer step
   is the same `BinOp OffsetOp e (MLit (VInt (Z.of_nat offset)))`, and each pointer step is
   `ptr_addr k (Load (ptr_mty k) a)`, which reduces when `syn_kind` of a concrete type reduces (it
   does today through `shr_root_expr`). The changed sites are listed in §7.3. Skip counts are
   unaffected: no `Skip` is added. The `let`s add beta steps, and step counts do not matter.
2. **Simplification behaviour.** A `Definition` over a `Fixpoint` application may not be unfolded
   by `/=` the way today's `match K` definitions are. Mitigation: `Arguments pctx_vexpr {_ _} !K e
   /.` and likewise for the other wrappers. Fallback: `rewrite /pctx_vexpr /=` in the example
   helper lemmas.
3. **`Qed` time.** Conversion now goes through `pctx_place` and `pe_addr` instead of one
   function. rule-simplification.md already noted this risk for `pctx_bexpr`. Measure the slowest
   example `Qed`s (`pcell_example.v`, `tstruct_proj.v`) before and after Stage 2. Fallback: the
   example helper lemmas, which most examples already have, keep the conversion out of the big
   `Qed`s.
4. **Proofs that unfold the old functions one step at a time.** There are 37 lines in 13 files
   (`cbn [pctx_expr]`, `cbn [pctx_vexpr]`, `destruct K; simpl` on programs). Most are inside the WP
   lemmas being replaced. The rest (in place_fat.v, place_proj_rules.v, place_puniq.v,
   place_read.v, place_share.v and place_two_phase.v) switch to `pctx_place_app`,
   `pe_addr_rebase` and `pctx_vptr_sized`.
5. **The sizedness split in rule proofs.** `type_borrow_place_instr`,
   `type_two_phase_borrow_place_instr`, `type_share_place_instr` and the projection rules
   `destruct (syn_sized 𝔅)` to pick a branch. They stay so, as typing case analyses, and rewrite
   with `pctx_vptr_sized` in the sized branch. The other branches use `wp_pctx_vptr` with
   `pctx_hmeta_uend`/`_fat`.
6. **`let` and substitution.** `subst_pe_ptr` needs the `let` bodies closed under `"f"`, which
   they are: offsets, `px_expr` and `px_cnt` are closed (`px_expr_closed`). No capture is possible.
   The root expression never occurs under a binder, and after a `PEDeref` the root no longer
   occurs at all.
7. **`PESubR` metadata.** It uses `IntOp ISub usize` and needs the count in range. It is never
   emitted for well-formed contexts, where the hole is never a whole slice part. Option P3 (b)
   avoids it.
8. **`PResUniq` program change.** It needs `shr_root_expr_sized` rewrites (§6). They are mechanical.

## 9. Decisions

**P1. Metadata through a tail field below a root value.**
- (a) `widen` everywhere: a `let` per tail step, MiniRust's single evaluation. This changes 5
  literal programs and 2 helper statements in 2 files. Nested tails nest `let`s.
- (b) As (a), but without the `let` when the widened pointer is a root value (`PEDeref _ (PELocal
  e)`): `MkTuple [Proj 0 e +ₗ offset; Proj 1 e]`. Zero example changes. `pe_ptr` gets a special
  case, and `pe_wp`/`wp_pe` need a persistent (pure) root premise for it, since `e` is evaluated
  twice.
- (c) A symbolic pair (address, metadata) with no `let`, evaluating the base pointer twice. Loaded
  tails would load the cell twice (3 example sites change), and `pe_wp` cannot use one WP of the
  load.

**Recommendation: (a).** It is uniform, follows MiniRust, and gives the simplest generic lemma (no
root is evaluated twice). The example changes are small and mechanical.

**P2. Value roots.**
- (a) `PELocal e` in the syntax, with `Load (PELocal e) = e`: one root form, and `pctx_vexpr`
  needs no case on the first step.
- (b) A separate root parameter, which keeps today's case analysis in `pctx_vexpr`.

**Recommendation: (a).**

**P3. Slice steps.**
- (a) Four VerusBelt constructors (`PESubL`, `PESubR`, `PEElem`, `PEUnsize`) whose `pe_ptr`
  computes the metadata properly (with `ISub` for `PESubR`).
- (b) The same constructors, but `pe_ptr` of a whole slice part is unspecified (the address), and
  `wp_pe` takes `pe_hnsl p`, the image of `pctx_hnsl`.
- (c) MiniRust's `Index` plus a subslice step. `PEElem` would be `Index 0`, adding `+ₗ 0 * #sz`
  to every `b[i]` program and to the `K*_vexpr` helper lemmas of the examples (§2).

**Recommendation: (a).** It is total, costs one `ISub` case, and changes no program.

**P4. Sum payloads.**
- (a) `PEField offset MKThin (PEDowncast i p)`: MiniRust's `Downcast` then the payload `Field`; the
  same program as today.
- (b) `PEField` only.

**Recommendation: (a).** It is one constructor for fidelity, and costs nothing in programs.

**P5. Kind annotations and names.**
- **Annotation.** Use `meta_kind` (recommended), the only thing the pointer computation needs, not
  a `syn_type` (MiniRust's `ty`). The field kind is "the tail's `syn_kind`, else `MKThin`" (§4.3).
- **Names.** The options:
  - (a) keep `pctx_expr`/`pctx_vexpr`, merge `pctx_bexpr`+`pctx_vfexpr` → `pctx_vptr`, and turn
    `pctx_fexpr` into `pctx_ptr`, with temporary notations;
  - (b) keep all old names as permanent notations;
  - (c) write `pe_addr (pctx_place K (PELocal p))` in statements.

  **Recommendation: (a).**

**P6. Statement simplifications** (split programs and owned roots, §7.2). Optional; recommended as
a last, separate stage. They are equalities, but they change public statements.

**P7. `pctx_vrmeta` for `PShr`/`PResUniq`** (§6). Optional, internal; do it with Stage 2 if
`pctx_vptrs_pe_wp` gets simpler.

## 10. Staged plan

Each stage ends with a clean full build and a commit (and `make interface` after Stages 2–4).

**Stage 1: the new layer, additive (about 360 lines; nothing existing changes).**
- New file `typing/place_expr.v`, added to `_CoqProject` after `ltype.v`:
  - `place_expr`, `pe_kind`, `ptr_addr`, `px_cnt`, `pe_addr`, `pe_load`, `widen`, `pe_ptr`, with
    `px_expr` moved here;
  - the syntactic lemmas `pe_ptr_thin`, closed, subst and `not_val` (about 70 lines);
  - `pe_wp`, `pe_wp_mono` and `wp_pe` (about 150 lines).
- lpath.v: `pctx_place`, `pctx_place_app`, `pctx_place_retype`, `pctx_place_kind_thin` and
  `pe_addr_rebase` (about 60 lines).
- Bridge lemmas against the old functions (about 60 lines): `pctx_expr_place : pctx_expr K e =
  pe_addr (pctx_place K (PEAt e))`, the same for `pctx_vexpr` (all roots but `PResUniq`, plus
  `PResUniq` under `syn_sized`), and `pctx_bexpr_place` for the cases of §4.5. They validate the
  shape claims mechanically.
- Build: `make` of `place_expr.vo`, `lpath.vo` and downstream `.vos`.

**Stage 2: switch the definitions, rebuild the WP layer (library only; about −1000/+450 lines in
10 files).**
- lpath.v:
  - redefine `pctx_expr`/`pctx_vexpr` as the wrappers; define `pctx_vptr`/`pctx_ptr`; make
    `shr_root_expr` the notation and `ptr_load_expr` the `pe_addr` form;
  - delete `pctx_fexpr`, `pctx_vfexpr` and `ptr_tail_expr` (notations to the new names);
  - reprove `wp_pctx_expr(_mask)` through `pctx_gown_pe_wp` (−66/+45).
- pctx_acc.v: `pctx_ptrs_pe_wp`, `pctx_vptrs_pe_wp`, `wp_pctx_ptr(s)` and `wp_pctx_vptr(s)`;
  delete `wp_pctx_fptrs`, `wp_pctx_vfptrs`, `pctx_expr_fexpr` and `pctx_vexpr_vfexpr(_sized)`
  (−200/+110).
- place_puniq.v:
  - `pctx_bexpr` becomes a notation for `pctx_vptr`;
  - delete `wp_ptr_tail_expr`, `wp_pctx_lfptrs` and `wp_pctx_vlfptrs`;
  - the borrow rules use `wp_pctx_vptr`/`pctx_vptr_sized` (−200/+60).
- place_fat.v: delete `wp_pctx_expr_fat`, `wp_ptr_tail_val`, `wp_shr_(v)fexpr_fat` and the four
  `_app_` lemmas; adapt the share-tail rules (−130/+50).
- place_pshr.v: `pctx_sguards_pe_wp` and `wp_pctx_sexpr` (−64/+45); the `not_val` lemmas go
  (−25).
- place_proj_rules.v: the subst and closed lemmas become two (−60/+15).
- `PResUniq` rewrites in place_read.v and place_share.v (+10).
- The remaining unfolding sites in place_read.v, place_share.v and place_two_phase.v (±60).
- Examples untouched; their statements elaborate through the notations. Under P1 (a), the 7
  example sites of §7.3 and the 6 proof-script lines already change in this stage, because
  `pctx_bexpr` is now `pe_ptr` (about 30 lines).

**Stage 3: rename (mechanical, about 60 lines in examples plus about 170 occurrences in the
library).** `sed` `pctx_bexpr`/`pctx_vfexpr` → `pctx_vptr` and `pctx_fexpr` → `pctx_ptr`. Update
`tools/interface/manifest.txt`: drop `pctx_vfexpr`, `ptr_tail_expr` and `pctx_bexpr`; add
`place_expr`, `pctx_place`, `pe_addr`, `pe_ptr` and `pctx_vptr`. Regenerate `interface.md`.
Delete the notations.

**Stage 4 (optional, P6/P7): statement simplifications (about 100 lines).**
- The split programs of the three `type_case_*pshr*` rules and the five owned-root programs
  (§7.2), with their example uses.
- Uniform `pctx_vrmeta`.
- Update the docs that describe the old functions: rule-simplification.md,
  layout-meta-and-slices.md, deep-projection-rules.md, unions.md, two-phase-borrows.md, and the
  opened-lty plans, all of which mention them.

Total: about 360 + 450 new lines against about 1000 deleted. The program layer shrinks from 5
functions with look-ahead (plus `ptr_tail_expr` and `pctx_bexpr`'s split) to 3 structural
functions (`pctx_place`, `pe_addr`, `pe_ptr`). The address and pointer WP layer shrinks from 17
lemmas to 1 generic lemma plus 4 per-resource lemmas.

## 11. Stage 2: implementation notes (2026-11-17)

What was done, and where it deviates from §4–§8.

- **Definitions** (lpath.v). `pctx_expr`, `pctx_ptr` (PEAt root) and `pctx_vexpr`, `pctx_vptr`
  (PELocal root) are the wrappers of §4.4. `shr_root_expr 𝔄 e` is a `Notation` for
  `ptr_addr (syn_kind 𝔄) e` (outside the section, since notations in sections are lost at its
  end). `ptr_load_expr` is kept with the same reduct. `pctx_fexpr`, `pctx_vfexpr`, `pctx_bexpr`
  (and their `_closed` lemmas) are temporary `Notation`s (`only parsing`) for `pctx_ptr`/
  `pctx_vptr` (deleted in Stage 3). `ptr_tail_expr`, the bridge lemmas of Stage 1 and the old
  closed/subst lemmas are deleted; `pctx_{,v}{expr,ptr}_closed(_gen)` and `subst_pctx_{,v}{expr,ptr}`
  are one-line corollaries of `pe_*_closed`/`subst_pe_*` with `pctx_place_closed`/`pctx_place_map`.
- **`Arguments … /` (deviation from §4.4).** They are in `tyapply.v`, which every example but
  `place_rules.v` (now importing it) and `list.v` imports, not in lpath.v. In the library,
  `simpl` on a partly concrete context (`pctx_vexpr (POwn n K) p` with an abstract `K`) would
  otherwise unfold to `pe_addr (pctx_place K (PEDeref …))`, which no lemma statement matches;
  without the `Arguments` the library proofs keep the programs folded and rewrite with the step
  equations: `pctx_expr_field`, `pctx_expr_own`, … (hint database `pctx_expr`, used by
  `autorewrite with pctx_expr`), `pctx_vexpr_own/uniq/shr/res`, `pctx_vexpr_res_sized`.
- **Flags of `pe_wp`** (§5.2, made precise). `pctx_mflag K b` is the flag at the root of
  `pctx_place K` for the flag `b` at the hole (passed by MKLen struct tails, `PConcatR` and
  `POpened`, false below the other steps). `pctx_ptail K c` is "the hole is on a tail path
  (`pctx_fat`) below the last pointer step" (`c`: the root is such a hole); it covers
  `pctx_uend` (`pctx_uend_ptail`) and `pctx_ltail` (`pctx_ltail_ptail`) and the shared tails
  (`pctx_fat_ptail`). `pe_wp_flag_le` (place_expr.v) weakens the flag.
- **One per-resource lemma for the pointer cells**, `pctx_ptrs_pe_wp` (pctx_acc.v), for every
  flag: premise `pe_wp (pctx_mflag K b && c) E r (λ l0 pm0, ⌜l0 = l ∧ (c → pm0 = syn_pmeta x)⌝ ∗ R)`,
  side condition `b → pctx_ptail K c`, conclusion `pe_wp b E (pctx_place K r) Φ` with
  `b → pm = syn_pmeta (pctx_get K x)` at the hole. `wp_pctx_ptrs` (unchanged), `wp_pctx_ptr`
  (new), and for value roots `pctx_vptrs_pe_wp`, `wp_pctx_vptrs` (unchanged), `wp_pctx_vptr`
  (new) are 5-line corollaries. `wp_pctx_vfptrs` and `wp_pctx_vlfptrs` stay as 1–5 line
  corollaries (statements unchanged up to the notations; `wp_pctx_vlfptrs` gets `PctxNoShr`
  from `pctx_ltail_noshr`). `wp_pctx_fptrs`, `wp_pctx_lfptrs`, `wp_ptr_tail_expr` are deleted.
- **Owned paths**: `pctx_gown_pe_wp` (address only, flag `false`), `wp_pctx_expr_mask`
  (unchanged statement) its corollary. Loads: `wp_ptr_cell_load` (a pointer of metadata `pm` of
  kind `k`).
- **Shared tails** (place_fat.v): `wp_pctx_expr_fat`, `wp_ptr_tail_val` and the four `_app_`
  lemmas are deleted; `wp_shr_vptr_fat` (any root expression, through `pctx_ptrs_pe_wp` with
  `pctx_fat_ptrs`) gives `wp_shr_vfexpr_fat` (root path) and `wp_shr_fexpr_fat` (loaded
  reference, by `pctx_ptr_shr_load : pctx_ptr (PShr κ K2) e = pctx_vptr (PShr κ K2) (Load … e)`;
  a loaded pointer is a value root). Their `syn_kind 𝔅 = MKLen` premise is gone (not needed).
  `type_share_vplace_shr_tail` uses `pctx_vptr_app`.
- **Shared views** (place_pshr.v): `wp_pctx_sexpr` keeps its proof by induction, with
  `autorewrite with pctx_expr` instead of `simpl` (no `pctx_sguards_pe_wp`; deviation from
  §5.2: the guards are threaded through the WP postcondition, which `pe_wp` would only
  re-route). The `not_val` lemmas use `pe_addr_not_val`.
- **Sized holes**: `pctx_vptr_sized`, `pctx_ptr_sized` (from `pctx_place_kind_thin` and
  `pe_ptr_thin`) replace `pctx_bexpr_sized` and `pctx_vexpr_vfexpr_sized`.
- **`PResUniq`** (§6): `wp_vplace_racc_res(_root)`, `type_share_vplace_res(_root)` rewrite with
  `pctx_vexpr_res_sized` (or `pctx_expr_res` + `ptr_load_expr_sized` below an owned path);
  `wp_pctx_vptrs` needs no change since `PctxNoShr` excludes a `PResUniq` root.
- **Examples** (§7.3): the five literal programs, the two doc comments, `tail_shr_expr`,
  `Kdat_bexpr` changed as planned (`let: "f" := … in MkTuple [Proj 0 "f" +ₗ #S_data_offset;
  Proj 1 "f"]`); `tstruct_fat.v`'s `Kdat_vexpr` is replaced by `Kdat_vptr` (its two borrow and
  share steps rewrite the program with it); the `rewrite /pctx_bexpr /= /ptr_tail_expr …` lines
  became `rewrite /= /widen …`. `rewrite /pctx_bexpr` still works through the notation
  (`tstruct_proj.v`).


## 12. Stage 3: rename (2026-11-17)

`pctx_bexpr`/`pctx_vfexpr` → `pctx_vptr` and `pctx_fexpr` → `pctx_ptr` (and their `_closed`
lemmas) by `sed` in the library and the examples; the temporary notations are deleted.
`wp_shr_fexpr_fat` → `wp_shr_ptr_fat`, `wp_shr_vfexpr_fat` → `wp_shr_vptr_root_fat`. The
comments that described `ptr_tail_expr` now refer to `widen`. `tools/interface/manifest.txt`:
`pctx_vfexpr`, `ptr_tail_expr`, `pctx_bexpr` dropped; `pctx_vptr`, `place_expr`, `pctx_place`,
`pe_addr`, `pe_ptr`, `widen` added. Example lemma names that contain `bexpr` (`Kt_bexpr`,
`Kbs_bexpr`, `Kdat_bexpr`, `subst_share_bexpr`) are kept.

Remaining (Stage 4, not done): P6 (the split programs of the `type_case_*pshr*` rules and the
owned-root `pctx_expr K p` statements), P7 (uniform `pctx_vrmeta`), and the other design docs
that still describe the old functions (rule-simplification.md, layout-meta-and-slices.md,
deep-projection-rules.md, unions.md, two-phase-borrows.md, the opened-lty plans).

## Appendix: the statements that mention the functions

Tags: E `pctx_expr`, V `pctx_vexpr`, B `pctx_bexpr`, VF `pctx_vfexpr`, F `pctx_fexpr`, R
`shr_root_expr`, X `px_expr`, L `ptr_load_expr`, T `ptr_tail_expr`, RS `root_size_expr`, S
`size_expr`.

### Library (`typing/`, 151)

- `lpath.v` (30): `px_expr` (X), `px_expr_closed` (X), `shr_root_expr` (R), `shr_root_expr_sized` (R), `shr_root_expr_closed` (R), `ptr_load_expr` (R/L), `ptr_load_expr_sized` (L), `ptr_load_expr_closed` (L), `pctx_expr` (E/X/L), `pctx_expr_closed` (E), `subst_shr_root_expr` (R), `subst_pctx_expr` (E), `pctx_expr_closed_gen` (E), `ptr_tail_expr` (E/R/T), `ptr_tail_expr_closed` (T), `pctx_fexpr` (F/X/L/T), `pctx_fexpr_closed` (F), `wp_root_pm` (R), `wp_root_expr` (R), `wp_ptr_load_pm` (L), `wp_ptr_load_expr` (L), `wp_pctx_expr_mask` (E), `wp_pctx_expr` (E), `pctx_expr_retype` (E), `pctx_vexpr` (E/V/R), `pctx_vexpr_closed` (V), `pctx_vfexpr` (V/VF/F/R), `pctx_vfexpr_closed` (VF), `pctx_expr_app` (E), `pctx_vexpr_app` (E/V)
- `pctx_acc.v` (7): `wp_pctx_ptrs` (E), `wp_pctx_fptrs` (F), `pctx_expr_fexpr` (E/F/R), `pctx_vexpr_vfexpr` (V/VF/R), `pctx_vexpr_vfexpr_sized` (V/VF), `wp_pctx_vptrs` (V), `wp_pctx_vfptrs` (VF)
- `place_deep.v` (2): `type_case_vplace_deep` (V), `type_case_oplace_deep` (E)
- `place_fat.v` (17): `type_share_vplace_fat_instr` (VF), `type_share_vplace_fat_shrblk` (VF), `wp_pctx_expr_fat` (E), `wp_ptr_tail_val` (T), `wp_shr_fexpr_fat` (F), `wp_shr_vfexpr_fat` (VF), `type_share_vplace_shr_tail_root` (VF), `type_share_vplace_shr_tail_vroot` (V/F), `pctx_fexpr_app_gen` (E/F), `pctx_fexpr_app_shr` (E/F), `pctx_vfexpr_app_gen` (V/VF/F), `pctx_vfexpr_app_shr` (V/VF/F), `type_share_vplace_shr_tail` (VF), `type_share_vplace_noshr_rsvblk` (V), `type_share_vplace_uend_rsvblk` (VF), `type_share_vplace_fat_rsvblk` (VF), `type_share_place_instr` (B)
- `place_memcpy.v` (2): `type_memcpy_copy_place_instr` (V), `type_memcpy_move_place_instr` (V)
- `place_opened.v` (3): `wp_vplace_macc_uniq` (V), `type_move_vplace_opened_instr` (V), `type_memcpy_move_vplace_opened_instr` (V)
- `place_own.v` (2): `wp_vplace_macc` (V), `type_move_place_instr` (V)
- `place_proj_rules.v` (19): `type_read_proj_instr` (V), `type_write_proj_instr` (V), `type_share_proj_unfolded_instr` (B), `type_borrow_proj_unfolded_instr` (B), `subst_pctx_vexpr` (V), `subst_ptr_tail_expr` (T), `subst_pctx_fexpr` (F), `subst_pctx_bexpr` (B), `subst_proj_rborrow_expr` (B), `pctx_vexpr_closed_gen` (V), `ptr_tail_expr_closed_gen` (T), `pctx_fexpr_closed_gen` (F), `pctx_bexpr_closed_gen` (B), `type_borrow_proj_root_instr` (B), `type_borrow_proj_instr` (B), `subst_share_bexpr` (B), `type_share_proj_instr` (B), `subst_read_vexpr` (V), `type_read_proj_shr_instr` (V/B)
- `place_pshr.v` (16): `wp_ptr_load_vguarded` (L), `wp_ptr_load_expr_bind` (L), `wp_pctx_sexpr` (E), `wp_pshr_hole` (E), `wp_shr_root_expr` (R), `wp_pshr_open_root` (E/R), `wp_pshr_open_root_thin` (E), `wp_pshr_open_val` (V), `wp_pshr_open` (E/V/L), `ptr_load_expr_not_val` (L), `pctx_expr_not_val` (E), `pctx_expr_tc_not_val` (E), `pctx_expr_val` (E), `type_case_vplace_pshr_root` (E), `type_case_vplace_pshr` (E/V), `type_case_oplace_pshr` (E)
- `place_puniq.v` (12): `type_borrow_vplace_owned` (V), `type_borrow_vplace_uniq_fat` (VF), `type_borrow_vplace_uniq` (V), `wp_ptr_tail_expr` (T), `wp_pctx_lfptrs` (F), `wp_pctx_vlfptrs` (VF), `type_borrow_vplace_fat_instr` (VF), `pctx_bexpr` (V/B/VF), `pctx_bexpr_closed` (B), `pctx_bexpr_sized` (V/B), `type_borrow_place_instr` (B), `type_drop_oplace_fat_deep_instr` (R/RS)
- `place_read.v` (9): `wp_vplace_racc_noshr` (V), `wp_vplace_racc_pshr` (V), `wp_view_racc` (E), `wp_vplace_racc_res` (V), `wp_vplace_racc_res_root` (V), `wp_vplace_racc_pshr_root` (V), `wp_vplace_racc_ores` (V), `wp_vplace_racc` (V), `type_read_place_instr` (V)
- `place_res.v` (1): `type_case_oplace_res` (E)
- `place_res_ops.v` (1): `type_drop_oplace_fat_res_instr` (R/RS)
- `place_resolve.v` (8): `size_expr` (S), `size_expr_closed` (S), `drop_boxes` (X/L/S), `wp_ptr_load_pm_later` (L), `drop_ev_px` (X), `root_size_expr` (RS), `type_drop_oplace_fat_gen` (R/RS), `type_drop_oplace_fat_instr` (R/RS)
- `place_share.v` (9): `type_share_vplace_noshr` (V), `type_share_vplace_noshr_shrblk` (V), `type_share_vplace_uend` (VF), `type_share_vplace_uend_shrblk` (VF), `type_share_vplace_pshr_root` (V), `type_share_vplace_pshr` (V), `wp_view_sacc` (E), `type_share_vplace_res` (V), `type_share_vplace_res_root` (V)
- `place_sum.v` (1): `type_case_oplace` (E)
- `place_two_phase.v` (4): `type_two_phase_borrow_vplace_owned` (V), `type_two_phase_borrow_vplace_uniq_fat` (VF), `type_two_phase_borrow_vplace_fat_instr` (VF), `type_two_phase_borrow_place_instr` (B)
- `place_union.v` (2): `type_write_union_field_instr` (V), `type_write_union_field_oplace_instr` (E)
- `place_write.v` (5): `wp_vplace_wacc_same` (V), `wp_vplace_wacc_moved` (V), `wp_vplace_wacc_own` (V), `wp_vplace_wacc` (V), `type_write_place_instr` (V)
- `slice_own_place.v` (1): `oslice_elem_ctx_vexpr` (V)

### Examples (`typing/examples/`, 95)

- `examples/array.v` (1): `memcpy_elem` (V)
- `examples/box_conv.v` (4): `Kxe_vexpr` (V), `Kve_vexpr` (V), `Kbe_vexpr` (V), `K5e_vexpr` (V)
- `examples/box_fat_nodes.v` (5): `Kel_vexpr` (V), `Kel2_vexpr` (V), `Kel3_vexpr` (V), `Kbs_bexpr` (B), `Kt_bexpr` (B)
- `examples/box_free.v` (5): `K5e_vexpr` (V), `drop_vk` (R/RS), `drop_moved_root_prog` (R/RS), `drop_moved_root` (R/RS), `drop_slice_root` (R/RS)
- `examples/box_slice.v` (1): `Kel_vexpr` (V)
- `examples/box_slice_whole.v` (1): `Kel_vexpr` (V)
- `examples/opened.v` (9): `move_field` (V), `reinit_field` (V), `memcpy_move_field` (V), `move_whole` (V), `reinit_whole` (V), `move_payload` (V), `reinit_payload` (V), `move_union_field` (V), `borrow_opened` (B)
- `examples/pcell_tail.v` (1): `Khead_vexpr` (V)
- `examples/place_moved.v` (2): `move_sum_payload` (V), `reinit_sum_payload` (V)
- `examples/place_proj.v` (4): `borrow_whole_index` (V), `borrow_slice_whole` (V), `share_shr_field_index` (V), `read_shrblk_field_index` (V)
- `examples/place_rules.v` (6): `read_ofres` (V), `read_res_shr` (V), `share_res_own` (V), `reshare_own` (V), `reshare_uniq` (V), `reshare_res` (V)
- `examples/shr_fat.v` (4): `Kbel_vexpr` (V), `box_shr_tail_expr` (B), `Kq1_vexpr` (V), `Kqi_vexpr` (V)
- `examples/slice.v` (2): `Kc1_vexpr` (V), `Kel_vexpr` (V)
- `examples/slice_borrow.v` (1): `Kel_vexpr` (V)
- `examples/slice_field.v` (3): `Kel_vexpr` (V), `Kr_vexpr` (V), `Kbe_vexpr` (V)
- `examples/slice_index.v` (3): `Kel_vexpr` (V), `Kshr_vexpr` (V), `Kuniq_vexpr` (V)
- `examples/slice_nested.v` (3): `Kij_vexpr` (V), `Kbi_vexpr` (V), `Kbij_vexpr` (V)
- `examples/tstruct.v` (4): `KlenS_vexpr` (V), `Kd1S_vexpr` (V), `Klen_vexpr` (V), `Kel_vexpr` (V)
- `examples/tstruct_fat.v` (5): `Kdat_vexpr` (V), `Klen_vexpr` (V), `Kel_vexpr` (V), `KlenS_vexpr` (V), `tail_shr_expr` (B)
- `examples/tstruct_place.v` (2): `Klen_vexpr` (V), `Kel_vexpr` (V)
- `examples/tstruct_proj.v` (14): `Kdi_own_vexpr` (V), `Kdi_uniq_vexpr` (V), `borrow_uniq_tail_index` (V), `borrow_box_tail_index` (V), `share_box_tail_index` (V), `read_box_uniq_tail_index` (V), `write_uniq_uniq_tail_index` (V), `Kl_own_vexpr` (V), `Kl_uniq_vexpr` (V), `Kd2_own_vexpr` (V), `Kd2_uniq_vexpr` (V), `borrow_uniq_tail_cindex` (V), `read_shr_tail_cindex` (V), `read_local_shr_tail_cindex` (V)
- `examples/tstruct_uniq.v` (2): `Klen_vexpr` (V), `Kel_vexpr` (V)
- `examples/tstruct_uniq_fat.v` (3): `Kdat_bexpr` (B), `Klen_vexpr` (V), `Kel_vexpr` (V)
- `examples/uniq_deep_proj.v` (6): `read_uniq_field_index` (V), `write_uniq_field_index` (V), `read_uniq_index_index` (V), `write_uniq_uniq_index` (V), `read_box_uniq_field_index` (V), `borrow_uniq_field_index` (V)
- `examples/uniq_giveup.v` (1): `Kel_vexpr` (V)
- `examples/uniq_shr_blocked.v` (2): `Kel_vexpr` (V), `share_slice_whole_index` (V)
- `examples/uniq_slice_whole.v` (1): `Kel_vexpr` (V)
