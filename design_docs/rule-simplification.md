# Simplifying and generalizing the place rules: removing side conditions

Design pass (2026-11-10, branch `memory-model`, HEAD `574cb5a`). No code was changed. User request:
"simplify and generalize the existing rules. For example `type_read_place_instr` has a number of
side conditions: `PctxVSized` and `PctxRead` (which has `pctx_usimple` under a `&uniq`). Are there
obstacles to removing them? Make a plan to remove them."

User facts taken as given: the number of `Skip`s/program steps is irrelevant; slices always have
`Sized` elements; type-changing writes below slice steps are not needed; standard axioms are fine;
superseded code is deleted eagerly.

Tags used below: **(checked)** = verified in this pass (by reading the proof, or by a scratch Coq
file against the built `.vo`s, `/tmp/rs/scratch*.v`); **(expected)** = believed from reading
definitions and statements, to be confirmed at the start of the stage that relies on it.

---

## 0. Short answer for `type_read_place_instr`

```coq
Lemma type_read_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx 𝔅 𝔄)
    `{!PctxVSized K} `{!PctxVRoot K} `{!PctxRead K} (lt: lty 𝔅) (ty: type 𝔅) κs :
  pctx_rleaf K lt ty κs → Copy ty → lctx_lft_alive E L (pctx_alv K lt ⊓ κs) → …
```

| premise | which proof step needs it | real reason | removable? |
|---|---|---|---|
| `Sized 𝔅` | `wp_load_na_guarded_gen` and `vbytes_grd_sized` at the leaf | none: it follows from `Copy ty` (`copy_nocell`, `nocell_sized`) **(checked)** | yes, now (stage 0) |
| `PctxVSized K` | only `shr_pctx_view` / `wp_pshr_open(_root)` / `wp_view_racc`, i.e. the part of `K` **below the first `PShr` or `PResUniq`** (`wp_vplace_racc`, place_read.v:860: the `noshr` branches never use it) **(checked)** | static field offsets / thin pointers in the *shared view* pushed through the rest of the path: struct fields, enum payloads and slice elements sized (cannot be unsized in Rust), nested box pointee sized (thin `own_node`; excludes `b: &Box<[u8]>; b[0]`), resolved-borrow pointee sized (thin `res_node`) | yes: the "cannot arise" parts are carried by place well-formedness (stage 1) or derived from values (R2); the box and resolved-borrow parts need fat views (stage 3) |
| `PctxRead K` = sibling simplicity below `PUniq` (`pctx_usimple`) | `pctx_acc_uniq_cpd` / `vroot_acc_uniq_cpd` → `cpd_eager_plug` (pctx_acc.v:855): the closer folds the borrow's referent back for the lender (`cpd_contents_eager_fat`, ltype.v:3995), which needs every sibling foldable (no `Moved`/`OfRes`/`ResUniqLty`) | real fact, but an **invariant** of every reachable place: nothing is moved out from under `&mut` (Rust E0507), and nothing is resolved below a `&uniq` (`type_resolve_place_instr` needs `PctxOwnedPath`) | yes: carried by the well-formedness of the place (stage 1) |
| `PctxRead K` = shape below `PUniq` (slice steps only directly below the borrow; struct-tail cases) | the same fold-back: `pctx_simple` is `False` on slice steps because the fold equations of slice places depend on the hole | representation: the equations are hole-dependent, but they are preserved by any closer that keeps the folded type (`lty_fold_plug_eq'`) | yes, this is **M5** (stage 2) |
| `PctxRead K` = `pctx_swf` below `PShr` | `pctx_vin_in` (place_pshr.v:428) → `pctx_in` for `shr_pctx_view` | refinement bookkeeping. `pctx_sstep` follows from the sizedness of the hole (a `Copy` leaf) **(checked)**. The sibling `lty_sshape` concerns refinements, and below a shared reference there are none | yes (stage 1; or stage 3 if `shr_pctx_view` is restated on `pctx_vin`) |
| `PctxRead K` = `ltys_tpmok`, `pctx_sstep`/`lty_sshape` on the owned/unique part | `pctx_rfn_pmeta_get`, `pctx_rfn_set`: the refinement of a split slice is the concatenation of the parts' element lists, and `prfn_list (inl _) = []` (lpath.v:122) loses the length of a leaf part | representation: every reachable split has slice-shaped parts | yes: invariant (stage 1). Keeping it rules out only states that no rule produces today (R3) |
| `PctxRead K` = `PResUniq` below no `PUniq` | `pctx_read_split` (`pctx_usimple_app_not`) | invariant: nothing is resolved below a `&uniq` | yes, invariant |
| `PctxVRoot K` | address from the root value (`pctx_vexpr`) | structural, always solved by an instance; places are value-rooted | keep (no cost) |
| `pctx_rleaf K lt ty κs` | which leaves can be read (not `Blocked`; `OfRes` only in the owned part; anything below `&shr`, at its folded type) | semantic (borrow checking) | keep. The `b` flag (OfRes only in the owned part) becomes an invariant |
| `Copy ty`, `lctx_lft_alive …` | the copy and the lifetimes to open the path | semantic | keep |

After the plan, the read rule becomes:

```coq
Lemma type_read_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt: lty 𝔅) (ty: type 𝔅) κs :
  pctx_rleaf K lt ty κs → Copy ty → lctx_lft_alive E L (pctx_alv K lt ⊓ κs) →
  typed_instr E L I +[p ◁ₗ pctx_plug K lt] (!ᶜ{(ty_mty ty)} (pctx_vexpr K p))
    (λ v, +[v ◁ᵥ ty; p ◁ₗ pctx_plug K lt]) (λ post '-[x], post -[pctx_get K x.1; x]).
```

It then covers M4 and M5 (`(*p).f[i]`, `(*p)[i][j]`, `(**w)[i]`) and, after stage 3, `b[0]` for
`b: &Box<[u8]>` and reads through resolved `&mut [T]`. There is **no semantic obstacle**. The
obstacles are proof work: (1) carry a pure well-formedness invariant in `p ◁ₗ lt` (stage 1,
mechanical but wide); (2) generalize the fold-back of borrow referents to slice places at any depth
and below nested borrows (stage 2, the real proof work, medium risk); (3) fat nodes in shared views
for `Box<[T]>`, and for resolved borrows (stage 3, optional parts).

---

## 1. Inventory: the side conditions of the unified rules

Rule (file) — side conditions (beyond `E L I p K lt ty`, the lifetimes and the spec):

| rule | type classes | Prop premises |
|---|---|---|
| `type_read_place_instr` (place_read.v:925) | `Sized 𝔅`, `PctxVSized K`, `PctxVRoot K`, `PctxRead K` | `pctx_rleaf K lt ty κs`, `Copy ty`, alive `pctx_alv K lt ⊓ κs` |
| `type_move_place_instr` (place_own.v:341) | `Sized 𝔅`, `PctxVRoot`, `PctxOwnedPath` | — |
| `type_write_place_instr` (place_write.v:343) | `PctxNoShr`, `PctxVRoot` | `pctx_wty K lt ty' K' f` (strong: `pctx_owned`, `pctx_nosum`, equal size/align/kind; `Moved` holes: `pctx_owned`), `lty_wres` (`OfTy` → `resolve`; `Moved` → trivial), alive `pctx_alv` |
| `type_memcpy_copy_place_instr` (place_memcpy.v:48) | dest: `PctxNoShr`, `PctxVRoot`; source: `PctxVRoot`, `PctxRead`, `PctxVSized` | `pctx_wty`, `lty_wres`, `pctx_rleaf`, `Copy`, two alive |
| `type_memcpy_move_place_instr` (place_memcpy.v:146) | `Sized 𝔅`; dest: `PctxNoShr`, `PctxVRoot`; source: `PctxVRoot`, `PctxOwnedPath` | `pctx_wty`, `lty_wres`, alive |
| `type_share_place_instr` (place_share.v:873) | `Sized 𝔅`, `PctxOSized`, `PctxVRoot`, `PctxRead` | `pctx_sleaf` (`lty_sleaf` = leaf ∧ `lty_esized`), `α ⊑ pctx_blft K`, alive |
| `type_share_place_fat_instr` (place_fat.v:285) | `PctxOSized`, `PctxVRoot`, `PctxRead` | `pctx_sok` (= `syn_sized 𝔅 ∨ pctx_noshr K ∧ pctx_bok K`), as above |
| `type_share_vplace_uend`, `type_share_vplace_fat_instr` | `PctxNoShr`, `PctxVRoot` | `syn_vsized 𝔅`, `pctx_uend K = Some κ` / `pctx_vtail K`, `syn_kind 𝔅 = MKLen`, outlives, incl, alive |
| `type_borrow_place_instr` (place_puniq.v:1135) | `Sized 𝔅`, `PctxNoShr`, `PctxVRoot` | outlives, `α ⊑ pctx_blft`, alive `pctx_alv ⊓ pctx_balv` |
| `type_borrow_place_fat_instr` (place_puniq.v:1437) | `PctxNoShr`, `PctxVRoot` | `pctx_bok` (`syn_sized 𝔅 ∨ syn_vsized 𝔅 ∧ is_Some (pctx_uend K) ∨ syn_kind 𝔅 = MKLen ∧ pctx_vftail K`), as above |
| `type_borrow_vplace_uniq_fat` (place_puniq.v:994) | `PctxNoShr`, `PctxVRoot` | `syn_vsized 𝔅`, `pctx_uend K = Some κ`, … |
| `unblock_tctx_vplace_shr_deep` | `PctxNoShr`, `PctxVRoot` | alive `pctx_ulft` |
| `type_resolve_place_instr` (place_res_rslv.v:578) | `PctxOwnedPath` | `pctx_res` (root or own-step only: `vroot_res`/`lty_res` per shape) |
| `type_giveup_vplace_uniq_instr` (place_res_rslv.v:649) | — | `lty_is_cpd lt`, `lty_vok lt`, alive `κ`, alive `lty_sbl lt` |
| `tctx_drop_vplace_uniq` | — | `lty_is_cpd`, `lty_blk_plain`, alive `κ` |
| unfold/fold struct, enum, `&uniq`, `&shr`, array, asslice, `own_deep`/`own_any`, `type_change_vplace(_gen)_instr` | `PctxNoShr`, `PctxVRoot` (+ `Sized 𝔅` for boxes) | alive `pctx_ulft ⊓ ty_lft`; `own_deep`: `pctx_uend K = None` |
| owned slice conversions (place_slice.v) | `PctxOwnedPath` (array↔slice), — | `pctx_osub K` (split/join/subslice) |
| `&shr` slice conversions (place_slice.v:588–727) | — | — (and `tctx_vplace_shr_change_gen`'s precondition) |
| `type_uniq_asslice_*` (place_slice_uniq.v:310–468, root `p ◁ₗ{κ}`) | — | `pctx_concats Ks`, `lty_simple lt'`, `pat_blk_lfts … = []` |
| `type_uniq_hole_asslice_*` (place_proj_cases.v:83), `type_uniq_hole_slice_*` (slice_uniq_place.v) | `PctxNoShr`, `PctxVRoot` (`Sized 𝔄`) | `pctx_uend K = Some κ`, **`pctx_uonly K`** (M4), `pctx_concats Ks`, `lty_simple lt'`, `pat_blk_lfts` |
| `type_case_vplace_pshr` | `Sized 𝔅`, `PctxNoShr K`, `PctxVRoot K`, `PctxSized K2`, `PctxSwf K2` | |
| projection rules (place_proj_rules.v) | `PctxVRoot K` | read: `Sized 𝔅`, `PctxVSized (K·K')`, `PctxRead (K·K')`, `Copy`; write: `PctxNoShr (K·K')`; share-unfolded: `Sized 𝔅`, `PctxOSized`, `PctxRead`; borrow-unfolded: `Sized 𝔅`, `PctxNoShr`; whole forms: `pctx_bok`/`pctx_sok`, `Sized 𝔅` (borrow), `PctxNoShr K`; all: `Closed [] p`, `proj_unf …` |

Definitions of the conditions (lpath.v unless noted):
- `PctxNoShr` = `pctx_noshr`: no `PShr`/`PResUniq` **and** `pctx_usimple` below each `PUniq` **and**
  `ltys_tpmok` at field steps **and** `pctx_sstep`/`lty_sshape` at slice steps.
- `PctxOwnedPath` = `pctx_owned`: no pointer step but `POwn`, and the same slice/tail
  conjuncts.
- `PctxRead` = `pctx_read` (place_read.v:74): like `pctx_noshr`, but `PShr _ K ↦ pctx_swf K`
  and `PResUniq _ K ↦ pctx_read K`.
- `PctxSized` = `pctx_sized` (lpath.v:1925): field/payload/element sized; `POwn` and `PResUniq`
  pointees sized; `PUniq`/`PShr` pointees unrestricted (fat nodes since item 3).
  `PctxVSized`/`PctxOSized`: the same, but the root pointer may have an unsized pointee.
  **`PctxOSized K ↔ PctxVSized K` holds by `destruct K; reflexivity` (checked).**
- `PctxSwf` = `pctx_swf`: slice steps well-formed (`pctx_sstep` + `lty_sshape` of siblings).
- `PctxNoSlice` = `pctx_noslice`: **dead** (no use outside its own instances; checked by grep).
- `PctxSimple` = `pctx_simple`: sibling `lty_simple`, no `PResUniq`, `False` on slice steps and on
  `u = true` field steps. `pctx_usimple`/`pctx_esimple` add the slice/tail cases directly below a
  borrow.
- `pctx_uonly` (pctx_acc.v:194): below no `PUniq`, or only `PUniq κ PHole` at the end.
- `pctx_osub` (place_slice.v:260): `pctx_owned`, except that the hole may be a whole sub-slice.
- `pctx_concats`: the path consists of concatenation steps only.
- `lty_simple`/`lty_esimple` (ltype.v:2948): no `Moved`/`OfRes`/`ResUniqLty`; slice places
  only as `AsSliceLty` with simple elements and fold equations; `u = true` structs `False`.
  `lty_froot` = `lty_eroot ∨ lty_troot` (slice roots and struct-tail roots of a borrow).
  `lty_ufeq`: fold equations recorded by the `Uniq` interpretation.
- `lty_vok` (place_res_view.v:108): the views that can be produced for giving up a borrow.
- `syn_vsized 𝔅` (lpath.v:2539): not a slice of unsized elements.

---

## 2. Each side condition: the proof step, the reason, the cost, the plan

### 2.1 `Sized 𝔅` on the leaf

- **read, memcpy-copy**: derived from `Copy ty` (`nocell_sized (copy_nocell ty)`, checked). This is
  an artifact. Plan: delete it (stage 0).
- **share, borrow (non-fat forms)**: their fat forms (`type_share_place_fat_instr`,
  `type_borrow_place_fat_instr`) have `syn_sized 𝔅` as the first disjunct of `pctx_sok`/`pctx_bok`
  and the program `pctx_bexpr K p`, which is `pctx_vexpr K p` for a sized leaf by computation. So the
  non-fat forms are corollaries. Plan (R4): delete the non-fat rules, and give the fat ones the plain
  names. `pctx_bok`/`pctx_sok` are decidable at concrete uses (`left; done` for sized leaves). 12 and
  13 example files use the non-fat names and need porting.
- **move, memcpy-move**: `Moved ty` and the typed load `!ᵐ{ty_mty ty}` of an unsized value. This is
  semantic: Rust does not move unsized values (unsized locals are not stable). Keep.
- **projection rules (`type_borrow_proj_instr`, `type_*_proj_unfolded_instr`, `type_read_proj_instr`)**:
  inherited. Read: derive from `Copy`. Borrow: drop once the base rule is the fat one (D1 (c),
  as `type_share_proj_instr` already did).

### 2.2 `PctxVSized`, `PctxOSized`, `PctxSized`

Proof step: `shr_pctx_view` (place_pshr.v:561) pushes the shared view of a referent through a path:
- struct field: `bytes_grd_struct_field` with `vbytes_grd_sized` (static offset and size);
- `POwn`: `own_ty`'s sharing with a thin pointer (`vbytes_grd_sized` at `at_thin_ptrₛ 𝔄'`);
- sum payload, slice element: static sizes;
- `PResUniq`: `res_node` holds a thin `ptr_cell` (`prfn_pmeta_sized`, place_read.v `wp_vplace_racc_res`).

Uses in the read rule: only below the first `PShr`/`PResUniq` (checked). `wp_vplace_racc_noshr`
never uses it.

Rust/MiniRust programs excluded, by component:

| component | Rust example | status |
|---|---|---|
| struct (u=false) field, enum payload, slice element unsized | none: Rust requires them `Sized`, and the user fact says the same for slice elements. In VerusBelt such types are legal but have no values (unsized field ⇒ `never` component, slice of unsized ⇒ `LMInvalid`) | cannot arise |
| `POwn` with unsized pointee below a `&shr` | `fn f(b: &Box<[u8]>) -> u8 { b[0] }`, `&(**b)[1..]` | **excluded** |
| `POwn` with unsized pointee below the root, owned or `&uniq` | `Box<[T]>` field of a box (`x: Box<(Box<[u8]>, u8)>`, `x.0[0]`) | excluded by decision U8 (owned nodes stay thin; such a box stays a value) |
| `PResUniq` with unsized pointee | reading `s[0]` through a resolved `s: &mut [u8]` stored in an owned place | **excluded** (workaround: resolve later) |

Decidable: yes, by computation on concrete syntactic types (instances). The cost to users is nil,
but the conditions clutter the statements and exclude the programs above.

Plan:
- stage 0: merge `PctxOSized` into `PctxVSized` (they are equivalent).
- stage 1: drop them from every rule statement. The "cannot arise" components (fields, payloads,
  elements; nested `POwn`/`PResUniq` pointees, while those nodes are thin) become part of the
  place's well-formedness (§3). Alternative R2 (b): derive them from the existence of a value. The
  rules that create the places then have to establish the components, which is local to the
  unfold and conversion rules, and decidable.
- stage 3: generalize `shr_pctx_view`'s `POwn` step to a fat pointer (the shared view of
  `own_ty n (slice_ty ty)` gives the fat pointer bytes and `node_view` of the slice: `b[0]` for
  `b: &Box<[u8]>`). Optionally, make `res_node` fat (as F1 did for `uniq_node`). Then the
  well-formedness keeps only the "cannot arise" parts.

### 2.3 `pctx_usimple` below `PUniq` (in `PctxNoShr`, `PctxRead`): sibling simplicity

Proof step: `pctx_acc_uniq_cpd` (pctx_acc.v:1067) and `vroot_acc_uniq_cpd` (pctx_acc.v:1607). The
closer folds the compound referent back for the lender: `cpd_eager_plug` (pctx_acc.v:855, needs
`pctx_usimple K`, `lty_simple lt'`, `lty_ufeq (pctx_plug K lt')`) → `cpd_contents_eager_fat`
(ltype.v:3995, needs `lty_simple ∨ lty_froot`) → `ltype_owned_bytes_unblock` (ltype.v:3597). The
lender must get back a value of the folded type when `κ` ends, so the whole referent must be
foldable. A moved-out or resolved sibling is not foldable.

Real reason vs artifact: the fact is real, but it is an invariant of every reachable place:
- `Moved` is only produced by `type_move_place_instr`/memcpy-move with `PctxOwnedPath` (Rust E0507:
  no moving out from behind `&mut`);
- `OfRes`/`ResUniqLty` are only produced by `type_resolve_place_instr` with `PctxOwnedPath` (by user
  decision, no resolution below `&uniq`);
- the `Uniq`-mode interpretations of `OfRes`, `ResUniqLty` and `Moved` are already `False`
  (ltype.v:1110ff), but inside a borrow's body the children are in `Owned 0` mode, which is why the
  invariant is not already derivable from the ownership.

Rust programs excluded: none (the sibling part).

Plan: carry it in the well-formedness of the place (§3), so that it disappears from
`PctxNoShr`/`PctxRead`.

### 2.4 `pctx_simple`/`pctx_esimple`/`pctx_usimple` shape: slice steps only directly below `&uniq` (M5); `pctx_uonly` (M4)

Proof step: the same fold-back. `pctx_simple` is `False` on slice steps. Its comment says that the
fold equations of slice places (`lty_fold (pctx_plug K lt) = slice_ty ty` at `AsSliceLty`, equal
folds of the two parts of a `ConcatLty`) depend on the hole, so a condition on `K` alone cannot
state them. `pctx_uonly` is needed by the nested split rules because the closer of an enclosing
borrow requires `lty_simple` of the new place, and a slice root of an inner borrow
(`UniqLty (ConcatLty …)`) is not `lty_simple` (`lty_simple (UniqLty lt _) = lty_simple lt`, and
`lty_simple` of a slice place is `False`).

Real reason vs artifact: an artifact of stating the condition on the context instead of on the
plugged place type:
- the equations hold of the *current* place;
- `lty_fold_plug_eq'`/`pctx_feq_fold` transfer them to any new hole of the same folded type, which
  every closer below a borrow uses (read: the same `lt`; write: `OfTy ty`; borrow: `Blocked`;
  share: `ShrBlocked`; conversions: same fold);
- `lty_simple (AsSliceLty …)` already covers slice places nested anywhere in a simple place,
  including in fields and elements, and `ltype_owned_bytes_unblock` folds them. Only the path
  condition `pctx_simple` refuses to enter them.

For M4, the referent of a nested borrow is at a fat position (the root of the inner borrow), where
`cpd_contents_eager_fat` already handles `lty_froot`. Only `lty_simple (UniqLty …)` refuses it.

Rust programs excluded:
- `fn f(p: &mut ([u8; 4], u8)) { (*p).0[2] = 1 }`;
- `fn g(p: &mut [[u8; 4]; 4], i: usize, j: usize) -> u8 { (*p)[i][j] }`;
- `fn h(w: &mut &mut [u8; 4], i: usize) { (**w)[i] = 0 }` (M4);
- `(*p)[i].g[j]`.

Decidable: yes, at concrete uses. Users hit these limits as failures, not as proof obligations.

Plan (stage 2):
- replace `lty_simple`/`lty_esimple`/`lty_froot` by one position-aware predicate `lty_uok v lt`
  ("foldable for a lender at a position that is fat iff `v`"):
  - leaves `OfTy`/`Blocked`/`ShrBlocked`/`ShrLty`: `True`;
  - `OfRes`/`ResUniqLty`/`Moved`: `False`;
  - `UniqLty lt' _`: `lty_uok true lt'` (the inner referent is at a fat position: this is M4);
  - `OwnPtrLty`/`SumLty`/`ArrayLty`: the child at `false`;
  - `GStructLty L u lts`: head fields at `false`, the tail at `v && u`;
  - `SliceLty`/`ConcatLty`/`ArrayLty` as a slice root: `v`, sized elements, fold equations;
  - `AsSliceLty n ty lt'`: `lty_uok false lt' ∧ lty_fold lt' = slice_ty ty`;
- prove one plug lemma, `lty_uok_plug_change`:
  `lty_uok v (pctx_plug K lt) → lty_uok (pctx_fpos K v) lt' → lty_fold lt' = lty_fold lt → lty_uok v (pctx_plug K lt')`;
- restate `cpd_eager_plug`/`cpd_contents_eager_fat` on `lty_uok`. The only new semantic case is
  the `UniqLty` case of `ltype_owned_bytes_unblock` with a fat (froot) inner referent. The
  slice-at-depth cases exist (`AsSliceLty` in `lty_simple`);
- delete `pctx_simple`, `pctx_esimple`, `pctx_usimple`, `PctxSimple`, `pctx_uonly`, `pctx_concats`,
  `lty_eroot`/`lty_troot`/`ltys_troot` (absorbed), and the root-form `type_uniq_asslice_*` rules,
  which are instances of `type_uniq_hole_asslice_*` at `K = PUniq κ PHole` (checked:
  `pctx_uend (PUniq κ PHole) = Some κ`, `pctx_uonly` holds there).

### 2.5 `pctx_sstep`, `lty_sshape` of siblings, `ltys_tpmok`/`lty_pmok` (in `pctx_swf`, `pctx_noshr`, `pctx_owned`, `pctx_read`, `pctx_osub`)

Proof step: refinements. The refinement of `ConcatLty l r` (and of a `PConcatL/R` step) is
`inr (prfn_list r₁ ++ prfn_list r₂)`, and `prfn_list (inl _) = []` (lpath.v:122). So a leaf part
would lose its length, and `pctx_rfn_pmeta_get` (refinement metadata = value metadata), `pctx_in`
and `pctx_rfn_set` need the parts slice-shaped. `ltys_tpmok` is the same for the last field of a
tail struct. `pctx_sstep` (the hole is not a whole part) is the same condition, for the hole.

Real reason vs artifact: a representation artifact. Two facts:
- for a **sized hole**, `pctx_sstep` holds automatically at every slice step: a `pctx 𝔅 (sliceₛ 𝔄)`
  with sized `𝔅` is not `PHole` (checked, `sstep_of_sized_gen` in `/tmp/rs/scratch2.v`). So it
  matters only for fat holes (whole sub-slices: `pctx_osub` conversions, fat borrows);
- every reachable split has slice-shaped parts. The split rules produce
  `ConcatLty (SliceLty ty) (SliceLty ty) px`, and subslice-to-array produces `ArrayLty k (OfTy ty)`.
  No rule blocks or moves a whole part of a split (`pctx_bok`/`pctx_sok` do not admit concat-part
  holes; moves need sized holes). The generic `type_change_*_gen`/`osub_conv` conversions require
  `lty_sshape` of their in/out holes.

Rust programs excluded: none today. Would be excluded later: whole-borrowing one half of a split
(`let (a, b) = v.split_at_mut(k); let r = &mut *a; b[0] = 1`), which needs a fat pointer
`(addr, px_len)` for a concat part and a leaf part in a `ConcatLty` (R3).

Decidable: yes (`lty_sshape` computes; `Hint Extern`s at field steps).

Plan: part of the well-formedness (§3). The context conditions then disappear. The conversion
rules that put a slice-typed hole keep their existing `lty_sshape lt'` premises (which concern the
hole, not the context), and `pctx_osub` merges into `PctxOwnedPath` (stage 1).

### 2.6 `pctx_swf` below a `PShr` (in `PctxRead`, `PctxSwf` premises of `wp_pshr_open*`, `type_case_vplace_pshr`, `type_share_vplace_pshr*`)

Proof step: `pctx_vin_in` (place_pshr.v:428) turns the value facts of the view (`pctx_vin`,
recorded by `ShrLty`'s `lty_vin`) into `pctx_in`, which bundles `pctx_sstep`/`lty_sshape`.

Reason: an artifact. Below a shared reference there are no refinements (`pctx_rfn (PShr _ _) = inl
(PlaceIn x)`), and `shr_pctx_view` needs only the values' lengths (`px_ok`, `px_len ≤ length`),
which `pctx_vin` already has.

Rust programs excluded: none for read (a whole-slice hole is not `Copy`). For share: a sub-slice
re-share below `&` (`&(*r)[a..b]`, the M3 remainder) is excluded by `Sized`, not by `pctx_swf`.

Plan: covered by the well-formedness in stage 1. Cheaper and independent alternative: restate
`shr_pctx_view` on `pctx_vin` instead of `pctx_in` (expected small). Either way `PctxSwf` is
deleted.

### 2.7 `PctxNoShr` / `PctxOwnedPath` (structural part)

Proof step: `pctx_acc` needs ownership of the path (writes, borrows, unfolds), so no `PShr` and no
`PResUniq`. Moves and resolution need ownership with no lender, so no `PUniq` either.

Reason: semantic. Rust forbids writing or `&mut`-borrowing through `&` (cells are separate: PCell
permissions). It forbids moving out from behind any reference. Resolution below `&uniq` stays
excluded by user decision (the lender may mutate after expiry).

Plan: keep, but after stage 1 they are **purely structural** (no `usimple`, `sstep`, `sshape`,
`tpmok` conjuncts), so their instances are trivial and their definitions are four lines each.
Rename them at the user's choice (R7). `pctx_wty_moved`'s `pctx_owned` premise becomes vacuous
(no `Moved` below a borrow is part of the well-formedness), so delete it.

### 2.8 `pctx_wty`: `pctx_nosum` and `pctx_owned` for strong writes; size/align/kind equalities

Reason: semantic for this design.
- Below `&uniq` the type is fixed (Rust has no strong updates at all; they are a VerusBelt
  extension for owned places).
- Inside an enum payload, a change of the payload type changes the enum's validity and layout.
- Slice steps are excluded by user decision.
- The equalities preserve the layout.

Plan: keep. Only the `Moved` case's `pctx_owned` goes (§2.7).

### 2.9 `lty_wres`, `pctx_res`, the lifetime premises

`lty_wres` (the overwritten contents are resolved) and the lifetime premises (`pctx_alv`,
`pctx_ulft`, `pctx_blft`, `pctx_balv`, outlives) are semantic. Keep them. Their non-uniformity is a
known gap, out of scope here. `pctx_res`'s per-shape restriction (root or one own step) was set
aside by the user (2026-11-01). Out of scope.

### 2.10 `syn_vsized 𝔅` (fat borrow/share of a whole referent)

Reason: it excludes slices of unsized elements, which cannot arise (user fact). Plan: derive it
from the node. The `uniq_node` holds `ty_vvalid ty l' x`, and slices of unsized elements have no
valid pointers (`ty_vvalid_vbsize`, the comment at lpath.v:2537) (expected). Then drop it from
`type_borrow_vplace_uniq_fat`/`type_share_vplace_uend` and from `pctx_bok`'s second disjunct
(stage 1).

### 2.11 `pctx_bok`, `pctx_sok`, `pctx_uend K = Some κ`, `pctx_vtail`, `syn_kind 𝔅 = MKLen`

Reason: semantic for unsized holes. The program needs metadata for the pointer, which is
available for the whole referent of a pointer step and for a tail path below the root.

Plan: keep `pctx_bok`/`pctx_sok` as the single "fat hole reachable" condition. They are decidable
by computation; make them booleans solved by `reflexivity` (R4). Demote the special-case rules
(`type_borrow_vplace_uniq_fat`, `type_share_vplace_uend`, `type_share_vplace_fat_instr`,
`type_borrow_vplace_fat_instr`) to internal lemmas of the unified ones (out of the interface; 2+1
example files port).

### 2.12 `pctx_uend K = None` (`type_(un)fold_vplace_own_deep_instr`)

Superseded by `type_(un)fold_vplace_own_any_instr` (same statement minus this premise, checked).
Delete the `deep` forms (stage 0).

### 2.13 `lty_vok`, `lty_is_cpd` (giving up a borrow)

`lty_vok` (place_res_view.v:108) differs from "well-formed referent" only in three places:
- `UniqLty (OfTy ty)` needs `syn_sized 𝔅` (`share_view_uniq_leaf`, place_res_view.v:1056, has
  `Sized 𝔄`). This is a real gap, with a workaround: fold the inner borrow back first. Rust:
  ending `w: &mut &mut [u8]` with the inner place unfolded;
- `lty_nslice` at owned/sum/array children: fat places cannot be there anyway (well-formedness
  and sizedness);
- `AsSliceLty n` needs `n ≠ 0`: an artifact (the view of an empty array).

`lty_is_cpd`: a leaf referent is given up by `tctx_vplace_to_uniq` and dropping the value. This
is an artifact of the case split.

Plan (stage 4): `lty_vok` becomes the well-formedness, after generalizing `share_view_uniq_leaf` to
a fat leaf (`node_view`) and adding the `n = 0` case. Fold the leaf case into
`type_giveup_vplace_uniq_instr`. `tctx_drop_vplace_uniq` (no step, `lty_blk_plain`) is not
subsumed: it allows dead shared-blocked lifetimes, which giveup's `lty_sbl` premise does not. Keep
it (R8).

### 2.14 `PctxVRoot`, `Closed [] p`

`PctxVRoot` is structural: the address is computed from the root pointer value, and the instance
is always found. `Closed [] p` is needed by the program composition of the projection rules (a
path may be a variable). Keep both. They cost users nothing.

---

## 3. A systematic approach: well-formedness carried by `p ◁ₗ lt`

### 3.1 The options

- **(A) Per-rule premises, made cheaper.** Make every condition a boolean fixpoint solved by
  `reflexivity`. There is no gain in generality (M4/M5 stay), and the statements do not shrink.
- **(B) A pure well-formedness invariant at the root.** Define `lty_wf : lty 𝔄 → Prop` (pure,
  structural) and put `⌜lty_wf lt⌝` into the interpretation of `p ◁ₗ lt` (`vplace_own`, hence also
  `◁ₗown{n}` and `◁ₗ{κ}`). Every rule may then assume `lty_wf (pctx_plug K lt)`, and must
  re-establish it for its output. The condition is pure and syntactic, so the existing proofs are
  unchanged: the old premises (`pctx_usimple K`, `pctx_swf K`, `ltys_tpmok`, `pctx_sized`) are
  *derived* from `lty_wf (pctx_plug K lt)` by pure lemmas and fed to the same internal lemmas
  (`pctx_acc`, `vroot_acc`, `shr_pctx_view`, `wp_view_racc`). The whole place type is visible at
  the root, including the parts below `&shr` and below nested borrows.
- **(C) Invariants inside the interpretation** (record the facts in the nodes, as `lty_ufeq` is
  recorded today in `Uniq`-mode compounds). This is as general as (B), but it changes
  `ltype_own_gcp`, `cpd_own` and every lemma that opens or closes a node. It is much more invasive,
  and it is not needed: the nested values that are *not* places (`w ◁ᵥ &uniq ty`) have no place
  type to be ill-formed.

**Recommendation: (B)** (R1). One definition replaces about ten predicates and five classes.

### 3.2 `lty_wf`

`lty_wf_at (pos) lt`, where the position records "below a unique borrow" (`u`) and "fat" (`v`):
1. **below a borrow** (`u = true`): no `Moved`, `OfRes`, `ResUniqLty` (§2.3). Stage 1 also
   requires the current `lty_simple ∨ lty_froot` shape of each borrow's referent. Stage 2 replaces
   both by `lty_uok`.
2. **slice shape**: both parts of a `ConcatLty` and the body of an `AsSliceLty` are `lty_sshape`
   or (for a whole-sub-slice hole of an owned conversion) a slice place type; the tail of a `u = true` struct is
   `lty_pmok` (§2.5);
3. **fold equations** `lty_feq` everywhere (the parts of a split have equal folds, the body of an
   `AsSliceLty n ty` folds to `slice_ty ty`), not only in `Uniq` mode. The `lty_feq` part of `lty_vin`
   and the `⌜lty_ufeq⌝` of `Uniq`-mode compounds then become redundant, and are deleted in
   stage 2;
4. **sizedness** (R2): struct head fields, enum payloads and slice elements sized; nested
   `OwnPtrLty` and `ResUniqLty` pointees sized (until stage 3 makes them fat).

`lty_wf` is decidable by computation, so it can be discharged at concrete uses. Users never see
it, except in the few rules whose output place type is arbitrary.

### 3.3 Costs

- **One definition change**, in `vplace_own` (typing/vplace.v), so that every rule that opens and
  closes a place re-proves `⌜lty_wf⌝` for its output. With
  `lty_wf_plug_change : lty_wf (pctx_plug K lt) → lty_wf_at (pctx_pos K) lt' → lty_fold lt' = lty_fold lt → lty_wf (pctx_plug K lt')`
  this is one line per rule. Strong writes retype the hole, but `pctx_nosum` excludes the slice
  and tail steps where folds matter. Unblocking and resolution put leaves (`OfTy`, `OfRes`) at
  positions where they are allowed.
- **New premises** (statements that change shape): the rules with an arbitrary output place type:
  `type_change_vplace_instr`, `type_change_vplace_gen_instr`, `tctx_oplace_change_hole_gen`,
  `osub_conv`, `tctx_vplace_shr_change_gen`, `type_change_vplace_shr_ctx_instr`,
  `type_change_vplace_shr_gen_instr`. They gain `lty_wf_at (pctx_pos K) lt'`, a computed premise
  on a concrete `lt'` at uses. With R2 (a), the unfold rules for structs, enums and arrays gain
  sizedness premises (instances), unless R2 (b) holds.
- **Removed premises**: everything in §2.2–2.6 except the structural `PctxNoShr`/`PctxOwnedPath`.
- **Risk**: wide but mechanical (about 60 rules and their `vplace_own_open/close` uses). `Qed`
  times: the pure obligations are small, but `lty_wf` of a large concrete place type is computed
  once per step in examples. Mitigation: keep `lty_wf` a `Fixpoint` with `cbn`-friendly
  structure, and use `tyapply`-side `by compute` hints.

---

## 4. Relationship to M4, M5, M9, the G5/D1 deviations

- **M5** (slices below `&uniq` deeper than directly below): this is exactly the shape part of
  `pctx_usimple` (§2.4). Stage 2 removes it. The owned-mode slice accessors (`pctx_acc_concat_l/r`,
  `pctx_acc_elem`, `pctx_acc_asslice`) are already mode-agnostic in `pctx_gacc_gen`. Only the
  fold-back blocks (expected).
- **M4** (index split below nested unique borrows; `pctx_uonly`): stage 2's
  `lty_uok (UniqLty lt' _) = lty_uok true lt'` lets an enclosing borrow fold a nested slice root.
  Then `pctx_uonly` goes from `type_uniq_hole_*`, `uniq_hole_conv_slice`/`asslice` and the
  `proj_unf` cases `pu_index_uarr`/`pu_cindex_uarr`, and `**w` for `w: &mut &mut [T; n]` works. The
  new semantic lemma is the `UniqLty`-with-fat-referent case of `ltype_owned_bytes_unblock`.
- **M9** (projections inside shared-blocked or resolved leaves): not a side-condition issue (the
  unfold rules need an `OfTy` leaf). Cheap derived rules in the projection layer cover it:
  re-share the `ShrBlocked ty β` leaf at `β` (`lty_sleaf_shrblk`) and project below the new shared
  reference (§3.1 of deep-projection-rules.md). This is optional stage 5 and does not depend on the
  rest.
- **G5/D1 deviations**:
  - "tail below nested `&uniq`": subsumed by stage 2 (the tail of a fat position below an inner
    borrow is `lty_uok true`);
  - "`&s.data` only at a root `&shr`": stage 3 (fat field steps in `shr_pctx_view`, next to the fat
    `POwn` step);
  - "`(&mut b.data[i])` at a box root (`pctx_bok` excludes)": stays a `pctx_bok` question,
    independent of this plan;
  - "head-field projections at `u = true` (needs cast)" and "const-index tail projections": out of
    scope; (const-index tail projections: done 2026-11-15, "Outcome: constant tail
    indices" of deep-projection-rules.md)
  - "`Sized` in `type_borrow_proj_instr`": stage 0/R4 (fat base rule).
- **M3 remainder** (`&(*r)[a..b]` below a non-tail `&shr`): needs an unsized-leaf share below a
  `PShr`, a `pctx_sok` extension for concat parts of views, and a fat pointer `(addr, len)`. Below a
  shared reference there are no refinements, so the R3 obstacle does not arise there. Optional,
  stage 3.

---

## 5. Staged plan

Each stage runs on its own branch with a fresh agent, needs a clean full build, regenerates the
report, and is merged into `memory-model`. Sizes are lines of Coq changed (excluding pure
deletions). Superseded code is deleted in the stage that supersedes it.

### Stage 0: immediate simplifications (no design risk). About 300 lines changed, 600 deleted; 1 day

Goals:
- drop `Sized 𝔅` from `type_read_place_instr`, `type_memcpy_copy_place_instr`, `wp_vplace_racc`
  and `type_read_proj_instr` (derive it from `Copy`);
- delete `PctxOSized`/`pctx_osized` and use `PctxVSized` (equivalent);
- delete `PctxNoSlice`, `pctx_noslice` and `pctx_noslice_app_tail`/`pctx_noslice_swf` (dead);
- delete `type_(un)fold_vplace_own_deep_instr` (superseded by `_own_any_`) and the root-form
  `type_uniq_asslice_*` (6 rules, superseded by `type_uniq_hole_asslice_*`). Port the one example;
- R4: rename `type_share_place_fat_instr` → `type_share_place_instr` and
  `type_borrow_place_fat_instr` → `type_borrow_place_instr`, and delete the non-fat ones. Port
  25 example files (side goal `left; done`, program `pctx_bexpr`, reduced by computation).
  Turn `type_share_vplace_uend`, `type_share_vplace_fat_instr`, `type_borrow_vplace_fat_instr` and
  `type_borrow_vplace_uniq_fat` into internal lemmas. Try to drop `Sized 𝔅` from `type_borrow_proj_instr`
  and the `_unfolded_` rules on top of the fat base rule. This is the remaining half of D1 (c); if the
  whole-blocking `proj_unf` needs more, leave it for stage 3;
- optionally, restate `shr_pctx_view` on `pctx_vin` (§2.6) and delete `PctxSwf`.

Files: place_read.v, place_memcpy.v, place_share.v, place_fat.v, place_puniq.v, lpath.v,
place_slice_uniq.v, place_proj_rules.v, place_pshr.v, examples.

Statements that change: read (one class fewer); share/borrow (renamed fat forms, program
`pctx_bexpr`).

Risk: example `Qed` times, if unifying `pctx_bexpr` with the goal's program is slow. Fallback: a
3-line `_sized` corollary (which would contradict "fewer rules": ask first).

### Stage 1: `lty_wf` at the root (R1 (B)). About 1500–2500 lines touched in about 20 files; the largest stage, mostly mechanical

Goals:
- define `lty_wf`/`lty_wf_at`/`pctx_pos` (lpath.v), with the plug and change lemmas, and the
  derivations of the old conditions: `pctx_usimple` (sibling part), `pctx_swf`, `pctx_tpmok`,
  `pctx_sized`, the `b` flag of `pctx_rleafb`;
- add `⌜lty_wf lt⌝` to `vplace_own` (vplace.v), and re-establish it in every rule;
- strip `PctxNoShr`/`PctxOwnedPath` to structural definitions;
- delete `PctxRead`, `PctxSwf`, `pctx_swf`, `pctx_osub` (→ `PctxOwnedPath`), `ltys_tpmok`/`pctx_tpmok`,
  `pctx_sstep` in contexts, and `PctxVSized`/`PctxSized` from rule statements (R2);
- residual: a small structural `PctxUShape K` = "slice steps only directly below each `PUniq`, and
  the current tail cases" (the shape half of `pctx_usimple`), carried by the rules that go below
  a borrow, until stage 2;
- `syn_vsized` derived from `ty_vvalid` (§2.10).

Statements that change:
- the unified rules lose premises (read keeps `PctxVRoot`, `pctx_rleaf`, `Copy`, alive, plus
  `PctxUShape` until stage 2; write/borrow/share/unfold keep the structural
  `PctxNoShr`/`PctxOwnedPath`);
- the `type_change_*`/`*_change_gen`/`osub_conv` conversions gain `lty_wf_at … lt'`;
- the unfold rules gain sizedness premises if R2 (a).

Risks: the breadth (every rule's closing step), example `Qed` times, and invariant violations
found in rarely used conversions (the conversions with arbitrary outputs). Mitigation: first add
`lty_wf` to `vplace_own` and fix all rules *keeping* the old premises (compiles, no statement
changes), then remove premises rule by rule.

### Stage 2: M5 + M4, a generalized fold-back. About 1000–1500 lines; medium-high risk

Goals:
- `lty_uok v` and `lty_uok_plug_change` (§2.4);
- restate `cpd_eager_plug`, `cpd_contents_eager_fat` and `ltype_owned_bytes_unblock`. New case:
  `UniqLty` with a fat referent;
- the well-formedness case 1 becomes `lty_uok`, and `PctxUShape` is deleted;
- delete `pctx_simple`, `pctx_esimple`, `pctx_usimple`, `PctxSimple`, `pctx_uonly`,
  `pctx_concats`, `lty_simple`/`lty_esimple`/`lty_froot`/`lty_eroot`/`lty_troot`/`ltys_troot`
  (absorbed), and `lty_ufeq` (subsumed by the root `lty_feq`);
- generalize `type_uniq_hole_*`/`uniq_hole_conv_*` to any `K` (no `pctx_uonly`) and any `Ks` (no
  `pctx_concats`, which becomes `pctx_osub`-like below a borrow), and the `proj_unf` cases;
- examples: `(*p).f[i]`, `(*p)[i][j]`, `(**w)[i]`.

Statements that change: the hole split rules lose `pctx_uonly`/`pctx_concats` (their
`lty_simple lt'` premise becomes `lty_uok` of the hole, or is dropped as derivable). `proj_unf`
gains cases.

Risk: `ltype_owned_bytes_unblock` at fat positions inside an outer borrow (the item-3 machinery
exists at roots), and refinement metadata of slice places below a borrow (expected fine:
`lty_pmok` is in the well-formedness).

### Stage 3: fat nodes in views. About 600–1000 lines; optional parts

Goals:
- `shr_pctx_view`'s `POwn` step with an unsized pointee (`b: &Box<[u8]>; b[0]`, `&b[..]`);
- field steps to a struct tail below a non-root `&shr` (G5 deviation "`&s.data` only at root
  `&shr`");
- optionally fat `res_node` (reads through resolved `&mut [T]`; `wp_view_racc`, `view_pctx_acc`);
- optionally the M3 remainder: sub-slice re-share below `&shr`;
- the well-formedness drops the corresponding sizedness parts.

Risk: medium (new shared-view lemmas for own_ty slices; the views of resolved borrows).

### Stage 4: giving up borrows. About 300–500 lines

Goals:
- `lty_vok` := well-formedness of the referent (delete `lty_vok`, `ltys_tvok`, `lty_nslice`);
- `share_view_uniq_leaf` for a fat leaf;
- `AsSliceLty 0`;
- fold the leaf case into `type_giveup_vplace_uniq_instr` (drop `lty_is_cpd`).

Statement that changes: giveup loses `lty_is_cpd lt` and `lty_vok lt`.

### Stage 5 (optional): M9 derived rules. About 150 lines

Read/share projections inside `ShrBlocked` leaves, via a re-share (projection layer only).

Order: 0 → 1 → 2 → {3, 4} (independent) → 5. Stage 0 is independent and can run at once.

### The read rule along the stages

| after | premises besides `E L I p K lt ty κs` |
|---|---|
| today | `Sized 𝔅`, `PctxVSized K`, `PctxVRoot K`, `PctxRead K`, `pctx_rleaf`, `Copy`, alive |
| stage 0 | `PctxVSized K`, `PctxVRoot K`, `PctxRead K`, `pctx_rleaf`, `Copy`, alive |
| stage 1 | `PctxVRoot K`, `PctxUShape K`, `pctx_rleaf`, `Copy`, alive |
| stage 2 | `PctxVRoot K`, `pctx_rleaf`, `Copy`, alive |

---

## 6. Decisions for the user

- **R1. Mechanism.**
  - (a) Per-rule boolean premises (no generality gained).
  - (b) Pure `lty_wf` carried by `p ◁ₗ lt` (§3).
  - (c) Invariants recorded inside node interpretations.
  - **Recommendation: (b).**
- **R2. Sizedness of fields, payloads, elements, and nested box/resolved pointees.**
  - (a) Part of `lty_wf`; the unfold rules establish it (instances by computation).
  - (b) Derive it from the existence of a valid value (a type with an unsized head field, payload
    or element has no values), so that no premise remains anywhere.
  - (c) Restrict syntactic types to well-formed ones (smart constructors / a `syn_wf` field). This
    is invasive.
  - **Recommendation:** (b) if a short spike at the start of stage 1 proves the vacuity lemmas,
    else (a). Nested box and resolved pointees stay in `lty_wf` until stage 3.
- **R3. Leaf parts of split slices** (whole-borrow of one half of a split).
  - (a) Keep the slice-shape invariant (no rule needs leaf parts today).
  - (b) Change the refinement of slice-typed leaves inside `ConcatLty` (element-wise prophecy
    projections) and add concat-part fat borrows.
  - **Recommendation: (a)**; revisit with sub-slice borrows `&mut v[a..b]`.
- **R4. Non-fat share/borrow rules.**
  - (a) Delete them; the fat forms take the plain names; `pctx_bok`/`pctx_sok` become
    booleans.
  - (b) Keep both.
  - **Recommendation: (a)** (stage 0).
- **R5. Fat nodes in views (stage 3).**
  - (a) Do the `POwn` and struct-tail steps; the resolved fat node and the M3 remainder too.
  - (b) Do only `POwn` and struct-tail.
  - (c) Defer all of it.
  - **Recommendation: (b)**; fat `res_node` is low value (resolve later instead).
- **R6. M4/M5 now (stage 2).** **Recommendation: yes**, directly after stage 1. This is where the
  generality comes from.
- **R7. Names after stage 1.** Keep `PctxNoShr`/`PctxOwnedPath` (now structural), or rename them
  (`PctxMut`/`PctxOwned`). **Recommendation: keep** (no churn).
- **R8. `tctx_drop_vplace_uniq`.** Keep it next to the generalized giveup: it allows dead
  shared-blocked lifetimes, so it is not subsumed. Or delete it and require `lty_sbl` alive
  everywhere. **Recommendation: keep.**
- **R9. `shr_pctx_view` on `pctx_vin`** (delete `PctxSwf` in stage 0 instead of stage 1).
  **Recommendation: yes**, if it is small (it removes `PctxSwf` from the `&shr` case rules
  independently of `lty_wf`).

---

## 7. Summary table

| condition | needed by | reason | Rust programs excluded | plan |
|---|---|---|---|---|
| `Sized 𝔅` (read, memcpy-copy) | load at the leaf | from `Copy` | none | **remove** (S0) |
| `Sized 𝔅` (share/borrow) | non-fat programs | fat forms subsume | none | **remove**, merge into fat rules (S0, R4) |
| `Sized 𝔅` (move) | moving an unsized value | semantic | unsized moves (unstable Rust) | keep |
| `PctxOSized` | = `PctxVSized` | duplicate | — | **merge** (S0) |
| `PctxVSized`/`PctxSized` fields, payloads, elements | `shr_pctx_view` | cannot arise | none | **derive** (`lty_wf` or vacuity, S1, R2) |
| `PctxVSized`/`PctxSized` nested `POwn` | thin `own_node`, own_ty sharing | representation (U8) | `b: &Box<[u8]>; b[0]` | `lty_wf` (S1), **remove** by fat view step (S3) |
| `PctxVSized`/`PctxSized` `PResUniq` | thin `res_node` | representation | read through resolved `&mut [T]` | `lty_wf` (S1), optional fat node (S3) |
| `PctxNoSlice` | — | dead | — | **delete** (S0) |
| `pctx_usimple` siblings | `cpd_eager_plug` fold-back | invariant (no moves/resolution below `&mut`) | none | **derive** from `lty_wf` (S1) |
| `pctx_usimple`/`pctx_simple` shape, `pctx_esimple` | fold-back with hole-dependent equations | artifact (statement on `K`, not on the plug) | `(*p).f[i]`, `(*p)[i][j]` (M5) | **remove** with `lty_uok` (S2) |
| `pctx_uonly` | enclosing borrow cannot fold a slice root | artifact (`lty_simple (UniqLty _)`) | `(**w)[i]`, `w: &mut &mut [T; n]` (M4) | **remove** (S2) |
| `pctx_concats` | root split rules | shape restriction | deep splits below `&uniq` | **remove** (S2) |
| `pctx_swf` below `PShr` | `pctx_vin_in` | artifact (no refinements there) | none for read | **remove** (S0/R9 or S1) |
| `pctx_sstep` | refinement of split parts | for sized holes automatic (checked) | none | **derive** (S1) |
| `lty_sshape` siblings, `ltys_tpmok`/`lty_pmok` | `prfn_list (inl _) = []` | representation; invariant | none today (whole-borrow of a split half later) | **derive** from `lty_wf` (S1); R3 |
| `pctx_osub` | owned sub-slice holes | `pctx_owned` + hole shape | none | **merge** into `PctxOwnedPath` + hole `lty_sshape` (S1) |
| `PctxRead` | all of the above | — | — | **delete** (S1/S2) |
| `PctxNoShr`/`PctxOwnedPath` structural | ownership of the path | semantic | writes/`&mut` through `&`; moves out of references | keep (structural only) |
| `pctx_wty`: strong-write `pctx_owned`/`nosum`/sizes | layout/type fixity | semantic | none (no strong updates in Rust) | keep |
| `pctx_wty_moved` `pctx_owned` | — | vacuous under `lty_wf` | none | **remove** (S1) |
| `lty_wres`, `pctx_res`, lifetime premises | resolution, lifetimes | semantic | — | keep (out of scope) |
| `rleaf` `b` flag (`OfRes` only owned) | read of resolved leaves | invariant | none | **derive** (S1) |
| `syn_vsized` | whole-referent fat borrow/share | cannot arise (slices of unsized) | none | **derive** from `ty_vvalid` (S1) |
| `pctx_bok`/`pctx_sok` | metadata of fat holes | semantic | sub-slice whole borrows | keep, boolean (S0) |
| `pctx_uend K = None` (`own_deep`) | — | superseded | `**w`, `w: &mut Box<T>` | **delete** rules (S0) |
| `lty_vok` | views for giveup | mostly well-formedness; `&mut &mut [T]` leaf; `n ≠ 0` | ending an unfolded `&mut &mut [u8]` | **derive**/generalize (S4) |
| `lty_is_cpd` | case split leaf/compound | artifact | none | **remove** (S4) |
| `PctxVRoot`, `Closed [] p` | addresses, program composition | structural | none | keep |

---

## Outcome: stage 0 (branch `simplify-s0`, 2026-11-10)

Implemented with the user's decisions of 2026-11-10 (all recommendations, R1–R9). No `Admitted`,
no new axioms; clean full build.

### Statement changes (premises before → after)

| rule | before | after |
|---|---|---|
| `type_read_place_instr` | `Sized 𝔅`, `PctxVSized K`, `PctxVRoot K`, `PctxRead K`, `pctx_rleaf`, `Copy`, alive | `PctxVSized K`, `PctxVRoot K`, `PctxRead K`, `pctx_rleaf`, `Copy`, alive |
| `wp_vplace_racc` (internal) | `Sized 𝔅`, … | `Sized 𝔅` dropped (derived: `nocell_sized (copy_nocell ty)`) |
| `type_read_proj_instr` | `proj_unf`, `Sized 𝔅`, `Closed`, `PctxVSized`, `PctxRead`, `Copy`, alive | `Sized 𝔅` dropped |
| `type_share_place_instr` (now the former fat rule, in place_fat.v) | `Sized 𝔅`, `PctxOSized K`, `PctxVRoot K`, `PctxRead K`; program `&ˢ (pctx_vexpr K p)` | `PctxVSized K`, `PctxVRoot K`, `PctxRead K`, `pctx_sok K` (= `syn_sized 𝔅 ∨ …`); program `&ˢ (pctx_bexpr K p)` (= `pctx_vexpr K p` for a sized leaf, by computation) |
| `type_borrow_place_instr` (now the former fat rule) | `Sized 𝔅`, `PctxNoShr K`, `PctxVRoot K`; program `&ᵘ (pctx_vexpr K p)` | `PctxNoShr K`, `PctxVRoot K`, `pctx_bok K`; program `&ᵘ (pctx_bexpr K p)` |
| `type_share_proj_unfolded_instr` | `Sized 𝔅`, `PctxOSized (K·K')`; program `pctx_vexpr` | `pctx_sok (K·K')`, `PctxVSized (K·K')`; program `pctx_bexpr` |
| `type_borrow_proj_unfolded_instr` | `Sized 𝔅`; program `pctx_vexpr` | `pctx_bok (K·K')`; program `pctx_bexpr` |
| `type_borrow_proj_root_instr`, `type_borrow_proj_instr` | `Sized 𝔅`; inner program `pctx_vexpr (PUniq α K') w` | `pctx_bok (PUniq α K')`; inner program `pctx_bexpr (PUniq α K') w` (the remaining half of D1 (c): the projected leaf may be an unsized whole referent or a tail) |
| `type_share_proj_instr` | `PctxOSized K`, `PctxOSized (PShr α K')` | `PctxVSized K`, `PctxVSized (PShr α K')` (its `Sized 𝔅` stays: the second share is below a `PShr`, M3 remainder, stage 3) |
| R9: `shr_pctx_view`, `wp_pshr_hole` | `pctx_in K y` | `pctx_vin K y` (the value facts of the view) |
| R9: `wp_pshr_open_root(_thin)`, `wp_pshr_open`, `wp_vplace_racc_pshr(_root)`, `type_share_vplace_pshr(_root)`, `type_share_vplace_pshr_tail`, `type_case_vplace_pshr_root`, `type_case_vplace_pshr`, `type_case_oplace_pshr` | `` `{!PctxSwf K2} `` | dropped |
| R9: `PctxRead` (read, share, memcpy-copy, projections) | `pctx_read (PShr _ K) = pctx_swf K` | `pctx_read (PShr _ _) = True` |

`type_memcpy_copy_place_instr`: **no change.** §2.1 lists it with `Sized 𝔅`, but its statement
had none (the §1 table is right: it only derived `NoCell 𝔅` in the proof). Recorded here instead of
stopping.

### Deleted or renamed

- Renamed: `type_share_place_fat_instr` → `type_share_place_instr`, `type_borrow_place_fat_instr` →
  `type_borrow_place_instr`. The non-fat rules are deleted (their proofs are the sized branch of the
  unified proofs; the share proof moved from place_share.v to place_fat.v).
- Out of the interface (internal lemmas of the unified rules): `type_share_vplace_uend`,
  `type_share_vplace_fat_instr`, `type_borrow_vplace_fat_instr`, `type_borrow_vplace_uniq_fat`
  (uniq_slice_whole.v ported to `type_borrow_place_instr`).
- `PctxOSized`, `pctx_osized` and their instances (→ `PctxVSized`).
- `PctxNoSlice`, `pctx_noslice`, its 7 instances and hint, `pctx_noslice_app_tail`, `pctx_noslice_swf`.
- `type_unfold_vplace_own_deep_instr`, `type_fold_vplace_own_deep_instr` and their `oplace` forms
  (→ `_own_any_`; no users).
- The six root forms `type_uniq_asslice_{split_path,split_const,join_path,join_const,subslice_to_array,array_to_subslice}_instr`
  and `vplace_conv_gen_uniq_asslice` (dead with them); slice_index.v uses
  `type_uniq_hole_asslice_*` at `K = PUniq κ PHole`.
- R9: `PctxSwf` (class, 11 instances, hint), `pctx_vin_in`, `pctx_read_app_shr`,
  `pctx_read_app_tail`, `pctx_swf_app_tail`; `pctx_in_sum_inv` → `pctx_vin_sum_inv`.
  (`pctx_swf` stays: it is part of `pctx_noshr`/`pctx_owned` until stage 1.)
- New helpers (place_proj_rules.v): `subst_pctx_fexpr`, `subst_pctx_bexpr`,
  `pctx_fexpr_closed_gen`, `pctx_bexpr_closed_gen`.

### Not done in stage 0, and why

- The vacuous `pctx_owned` of `pctx_wty_moved`: not on the stage-0 list (§2.7 and §7 place it in
  stage 1, where `lty_wf` makes it vacuous). Left.
- `pctx_bok`/`pctx_sok` as booleans (R4 (a), §2.11): not done. `pctx_sok` contains `pctx_noshr K`,
  which is not a boolean while it carries `pctx_usimple`/`lty_sshape`/`ltys_tpmok`; once stage 1
  makes `PctxNoShr` structural, both become booleans. At concrete sized uses the side goal is
  `by left`.
- `type_share_oplace_fat_instr`, `type_borrow_oplace_fat_instr` (owned-root instances of the unified
  rules with `pctx_vftail`): not on the list; still in the interface (examples tstruct_fat.v use
  them). Candidates for the same treatment.
- No `_sized` corollary was needed: example `Qed`s with `pctx_bexpr` unify by computation.

## Outcome: stage 1 (branch `simplify-s1`, 2026-11-11)

Implemented with the user's decisions of 2026-11-10 (R1 (b), R2 after a spike, R3 (a), R7
keep). No `Admitted`, no new axioms; clean full build.

### `lty_wf` (typing/lty_wf.v)

`lty_wf lt := lty_wfg wpos_top lt`, a `Fixpoint` over the place type with a *position*
`wpos` = (root?, in a view of a shared reference?, a part of a slice place?, the referent of
a resolved borrow?, kind below unique borrows `ukind` ∈ {UNone, UIn, URoot, UTail, UESl}).
Each node checks only local conditions; its children get their positions:

- below a unique borrow (outside views) the node has the current fold-back shape: at `UIn`
  (inside a referent) it is `lty_simple`-shaped (no `Moved`/`OfRes`/`ResUniqLty`, no slice
  place but `AsSliceLty` with its fold equation, no `u = true` struct); at `URoot` (the
  referent of a borrow) also a slice place (`lty_eroot`) or a struct with a slice tail
  (`lty_troot`, its tail at `UTail`); the parts of the slice places there are at `UESl`
  (`lty_esimple`, with the fold equation of the parts). `lty_wfg_uk_spec` gives
  `lty_simple`/`lty_simple ∨ lty_froot`/`lty_eroot ∨ lty_sleaf`/`lty_esimple`;
- the parts of a `ConcatLty` and the body of an `AsSliceLty` are slice place types
  (`lty_snode` at `wp_part`, hence `lty_sshape`, `lty_pmok`), outside views (R3 (a));
- sizedness (R2): the elements of every slice place node (`SliceLty`, `ArrayLty`, `ConcatLty`,
  `AsSliceLty`), the pointee of an `OwnPtrLty` that is not the root, and the referent of a
  `ResUniqLty` unless it is a leaf. (Views keep only these checks.)

`vplace_own lt := ⌜lty_wf lt⌝ ∗ vplace_own0 lt` (typing/vplace.v); `vplace_own_open/close/eq`
carry it. `pctx_pos K` is the position of the hole; `lty_wf_at s lt := lty_wfg s lt`;
`lty_wf_plug_change K lt lt' : lty_wf (K[lt]) → lty_wf_at (pctx_pos K) lt' →
lty_fold lt' = lty_fold lt → lty_wf (K[lt'])` (no fold equation needed below no unique
borrow: `lty_wf_plug_change_owned`; strong writes: `lty_wf_plug_retype`). Leaves change
for leaves (`lty_wf_plug_leaf`), moved/resolved leaves below no unique borrow
(`lty_wf_plug_lnode`).

The internal conditions follow from `lty_wf` of the plugged place and a structural condition
on the context: `pctx_noshrw_of_wf`, `pctx_ownedw_of_wf` (full `PctxNoShrW`/`PctxOwnedPathW`,
the old `PctxNoShr`/`PctxOwnedPath`, kept for the internal lemmas), `pctx_read_of_wf`,
`pctx_vsized_of_wf`, `pctx_sized_shr_of_wf`, `pctx_osub_of_wf`, `lty_pmok_of_wf(_to)`.

### R2 spike (option (b))

Result: **(b) holds for struct fields, head fields of structs with a slice tail, and enum
payloads; (a) for slice elements and nested box/resolved pointees.**
- An unsized type has `never_mty` of size `a * never_size` beyond every valid range
  (`ptr_valid_range_sized`). The shared bytes of a struct give those of its field with a
  valid range (`bytes_grd_struct_field`, `bytes_grd_sum`, new
  `vbytes_grd_tstruct_hfield_sized`), so `shr_pctx_view` derives the sizedness of fields,
  head fields and payloads itself; `pctx_sized` lost these conditions (spike: 1 hour, then
  implemented).
- Slice elements: the shared view of a slice node gives nothing without sized elements
  (`node_view` of `sliceₛ` is guarded by `syn_sized`), and an empty array of unsized elements
  has values, so the element sizedness cannot be derived: it is part of `lty_wf`. The
  conversions that create slice places from leaves gain `Sized 𝔄` (see below).
- Nested box / resolved pointees: representation (thin nodes), in `lty_wf` until stage 3.

### Statement changes (premises before → after)

| rule | before | after |
|---|---|---|
| `type_read_place_instr` | `PctxVSized K`, `PctxVRoot K`, `PctxRead K`, `pctx_rleaf`, `Copy`, alive | `PctxVRoot K`, `PctxUShape K`, `pctx_rleaf`, `Copy`, alive |
| `type_memcpy_copy_place_instr` | dest `PctxNoShr`(full), `PctxVRoot`; source `PctxVRoot`, `PctxRead`, `PctxVSized` | dest `PctxNoShr` (structural), `PctxVRoot`; source `PctxVRoot`, `PctxUShape` |
| `type_memcpy_move_place_instr` | dest `PctxNoShr`(full); source `PctxOwnedPath`(full) | structural `PctxNoShr`/`PctxOwnedPath` |
| `type_write_place_instr` | `PctxNoShr K` (full) | `PctxNoShr K` (structural); `pctx_wty`: `pctx_wty_moved` and `pctx_wty_moved_strong` lose `pctx_owned` (vacuous, §2.7); `pctx_wty_strong` keeps a structural `pctx_owned` |
| `type_move_place_instr` | `PctxOwnedPath K` (full) | `PctxOwnedPath K` (structural) |
| `type_resolve_place_instr` | `PctxOwnedPath K` (full), `pctx_res`, `skipn k = e` | `PctxOwnedPath K` (structural), `pctx_res`, **`lty_snode lt → pctx_hnsl K`**, **`lty_wf_to (pctx_pos K) lt lt'`**, `skipn k = e` |
| `type_change_vplace_instr`, `type_change_oplace_instr`, `type_change_vplace_gen_instr` | `PctxNoShr K` (full), …, `lty_pmok lt`, `lty_pmok lt'`, … | `PctxNoShr K` (structural), …, **`pctx_hnsl K`**, **`lty_wf_to (pctx_pos K) lt lt'`** (instead of the two `lty_pmok`), … |
| `type_change_vplace_uniq_root_instr` | … | gains **`lty_wf_to (pctx_pos (PUniq κ PHole)) lt lt'`** |
| `type_change_vplace_uniq_hole_instr` | `PctxNoShr K` (full), `lty_pmok lt`, `lty_pmok lt'` | `PctxNoShr K` (structural), **`lty_wf_to (pctx_pos K) lt lt'`** |
| `tctx_change_vplace_shr`, `type_change_vplace_shr_instr`, `type_change_oplace_shr_instr`, `type_change_vplace_shr_gen_instr`, `type_change_vplace_shr_ctx_instr`, `tctx_vplace_shr_change_gen` | … (`PctxNoShr` full where present) | gain **`lty_wf_to (pctx_pos (PShr κ K2)) lt lt'`**; `PctxNoShr` structural |
| `tctx_oplace_change_hole_gen` (and the internal `tctx_oplace_change_hole`, `tctx_oplace_change_fhole`) | `PctxOwnedPath K` (full) | `PctxOwnedPath K` (structural), **`lty_snode lt → pctx_hnsl K`** (`syn_nslice 𝔅` for `_fhole`), **`lty_wf_to (pctx_pos (POwn n K)) lt lt'`** |
| owned slice conversions `tctx_oplace_split_path/_const`, `_join_path/_const`, `_subslice_to_array`, `_array_to_subslice` | `pctx_osub K` | `PctxOwnedPath K` (structural) |
| `tctx_oplace_array_to_slice`, `tctx_vplace_shr_array_to_slice`, `type_unfold_vplace/oplace_asslice_instr` | — | gain **`Sized 𝔄`** (elements of slice places, R2 (a)) |
| `type_case_vplace_pshr`, `type_case_oplace_pshr`, `type_case_vplace_pshr_root` | `PctxNoShr K` (full), `PctxSized K2` | `PctxNoShr K` (structural); `PctxSized K2` dropped |
| struct/enum/`&uniq`/`&shr`/box/array/asslice/`tstruct`/uniq-slice unfold and fold rules, `type_case_vplace_deep`, `type_case_oplace(_deep,_res)`, the res conversions, the uniq slice and asslice hole rules | `PctxNoShr`/`PctxOwnedPath` (full) | structural `PctxNoShr`/`PctxOwnedPath` |
| proj rules: `pu_index_own`, `pu_cindex_own`, `pu_index_uarr`, `pu_cindex_uarr` (`proj_unf`) | — | gain **`Sized ℭ`** (the element type; R2 (a)) |

The unblock rules for owned/resolved places (`unblock_tctx_oplace(_shr)`, `unblock_tctx_oplace_res(_shr)`)
and the res conversions take the structural `PctxOwnedPath`. The public share and borrow rules
(`type_share_place_instr`, `type_borrow_place_instr`, `unblock_tctx_vplace_shr_deep`) keep their
statements (see "Not done").

### Deviations

- **Internal full conditions kept, renamed.** The old `PctxNoShr`/`PctxOwnedPath` (with the
  sibling, slice-step and tail conjuncts) are `PctxNoShrW`/`PctxOwnedPathW`; the internal lemmas
  (`pctx_acc`, `vroot_acc`, `wp_vplace_*acc*`, …) keep them, and the rules derive them from
  `lty_wf` (`pctx_noshrw_of_wf`). `PctxNoShr`/`PctxOwnedPath` are the new structural booleans
  (R7); `PctxNoShr` includes the shape below each `&uniq` (`pctx_ushape1`), so the rules that
  go below a borrow need no separate `PctxUShape` (only the read rule, which also goes below
  `&shr`, has `PctxUShape`).
- **`lty_wf_to s lt lt'` (an implication) instead of `lty_wf_at s lt'`** as the premise of
  the conversions: the derived rules prove it for any position (`lty_wf_to_all`), concrete
  uses by `intros _; solve_lty_wf`.
- **`pctx_hnsl K`** (the hole is not a whole part of a slice place; structural) is a premise
  of the generic conversions (`type_change_vplace(_gen)_instr`; as `lty_snode lt → pctx_hnsl K`
  for `tctx_oplace_change_hole_gen` and the resolve rule): it is the `pctx_sstep` of the old
  `PctxNoShr`, which `lty_wf` cannot give for a hole that is itself a slice part. For a sized
  hole or one of a non-slice type it holds by `pctx_hnsl_sized`/`pctx_hnsl_nslice`.
- **Fold equations (§3.2 item 3)** are only in `lty_wf` below unique borrows (where the
  fold-back needs them: `AsSliceLty`, and the parts of slice places at `URoot`/`UTail`/`UESl`);
  owned slice places have none, so writes of another semantic type of the same syntactic
  type need no fold equation (`lty_wf_plug_change_owned`). The `lty_ufeq` of `Uniq`-mode
  compounds and the `lty_feq` part of `lty_vin` stay (stage 2).
- **Slice elements sized (R2 (a))**: the array-to-slice conversions and the array index
  projections gain `Sized`.

### Not done in stage 1 (left for a follow-up; no design question)

The main mechanism is in place (every place carries `lty_wf`, and the read, write, move,
memcpy, resolve, unfold/fold, case and slice rules take structural conditions), but the
following parts of the stage-1 list are not done (out of time):
- `type_share_place_instr`, `type_borrow_place_instr`, `unblock_tctx_vplace_deep/_uniq/_shr_deep`,
  `type_share_proj_*`, `type_borrow_proj_*` keep their statements (`PctxNoShrW`, or
  `PctxVSized`/`PctxRead`/`PctxNoShrW` for share). Converting them is the same pattern as the
  read rule (`typed_instr_vplace_wf`, `pctx_noshrw_of_wf_ns`, `pctx_read_of_wf`,
  `pctx_vsized_of_wf`; for the unsized share/borrow holes `pctx_hnsl` from `pctx_bok`, as
  `pctx_hnsl_uend`).
- Hence `PctxRead`/`pctx_read`, `PctxVSized`/`PctxSized`, `pctx_swf`, `pctx_osub`,
  `pctx_tpmok` are not deleted: they are now internal (no rule but share uses them), next to
  `PctxNoShrW`/`PctxOwnedPathW`.
- `pctx_bok`/`pctx_sok` as booleans, `syn_vsized` from `ty_vvalid` (§2.10), the `b` flag of
  `pctx_rleafb` as an invariant: not done.
- Example `Qed` times were not measured one by one; no example became noticeably slower
  (the clean build of the examples took the usual time).

### What remains for stage 2

- `lty_uok` replaces the `ukind` part of `lty_wf` (`UIn`/`URoot`/`UTail`/`UESl`) and
  `PctxUShape`/`pctx_ushape1` (the shape part of `PctxNoShr`); then `pctx_simple`,
  `pctx_esimple`, `pctx_usimple`, `pctx_uonly`, `pctx_concats`, `lty_simple`/`lty_froot`/…
  and `lty_ufeq` go, and the `(¬ pctx_uonly K → lty_simple lt')` premise of the generic
  conversions with them.
- M4/M5 (`(*p).f[i]`, `(*p)[i][j]`, `(**w)[i]`).

## Outcome: stage 1 (completion) (branch `simplify-s1b`, 2026-11-11)

The "Not done" list of stage 1, with the user's decisions of 2026-11-10. No `Admitted`, no new
axioms; clean full build.

### Statement changes (premises before → after)

All public rules now take only the structural `PctxNoShr`/`PctxOwnedPath`/`PctxUShape`; the full
conditions are derived inside the proofs from `lty_wf` of the place (`typed_instr_vplace_wf`,
`pctx_noshrw_of_wf(_ns)`, `pctx_vsized_of_wf`, `pctx_read_of_wf`, new `pctx_hnsl_bok`,
`pctx_noshrw_res_of_wf`, `pctx_sized_fat`).

| rule | before | after |
|---|---|---|
| `type_share_place_instr` | `PctxVSized K`, `PctxVRoot K`, `PctxRead K`, `pctx_sok K` (Prop, with `pctx_noshrw`), sleaf, incl, alive | `PctxVRoot K`, `PctxUShape K`, `pctx_sok K` (boolean, with the structural `pctx_noshr`), sleaf, incl, alive |
| `type_borrow_place_instr` | `PctxNoShrW K`, `PctxVRoot K`, `pctx_bok K` (Prop), … | `PctxNoShr K`, `PctxVRoot K`, `pctx_bok K` (boolean, without `syn_vsized`), … |
| `type_borrow_oplace_fat_instr`, `type_share_oplace_fat_instr` | `PctxNoShrW K` | `PctxNoShr K` |
| `type_share_vplace_pshr_tail` | `PctxSized K2` | — (a tail path has no pointer step, `pctx_sized_fat`) |
| `unblock_tctx_vplace_deep`, `_vplace_uniq`, `_vplace_shr_deep`, `unblock_tctx_oplace_deep`, `_oplace_uniq`, `_oplace_shr_deep` | `PctxNoShrW K` | `PctxNoShr K` |
| `unblock_tctx_oplace_res`, `unblock_tctx_oplace_res_shr` | `PctxOwnedPathW K`, `PctxNoShrW K2` | `PctxOwnedPath K`, `PctxNoShr K2` |
| `tctx_fold_oplace_res_uniq_leaf` | `PctxSized K`, `PctxOwnedPathW K` | `PctxOwnedPath K` |
| `type_share_proj_instr` | `PctxVSized K`, `PctxRead K`, `PctxVSized (PShr α K')`, `PctxRead (PShr α K')` | `PctxUShape K` (4 premises → 1) |
| `type_share_proj_unfolded_instr` | `PctxVSized (K·K')`, `PctxRead (K·K')` | `PctxUShape (K·K')` |
| `type_borrow_proj_unfolded_instr` | `PctxNoShrW (K·K')` | `PctxNoShr (K·K')` |
| `type_borrow_proj_root_instr` | `PctxNoShrW (PUniq α K')` | `PctxNoShr (PUniq α K')` |
| `type_borrow_proj_instr` | `PctxNoShrW K`, `PctxNoShrW (PUniq α K')` | `PctxNoShr K`, `PctxNoShr (PUniq α K')` |
| internal: `type_borrow_vplace_owned/_uniq/_uniq_fat/_fat_instr`, `type_share_vplace_fat_instr/_fat_shrblk` | `PctxNoShrW K` | `PctxNoShr K` |
| internal: `type_borrow_vplace_uniq_fat`, `type_share_vplace_uend` | `syn_vsized 𝔅` | — (derived, below) |
| internal: `wp_vplace_racc` | `PctxVSized K`, `PctxRead K` | `PctxUShape K` (it already had `lty_wf`) |

`pctx_bok K := syn_sized 𝔅 || is_Some (pctx_uend K) || (syn_kind 𝔅 = MKLen) && pctx_vftail K`
and `pctx_sok K := syn_sized 𝔅 || pctx_noshr K && pctx_bok K` are booleans (R4 (a), §2.11);
`pctx_bok_spec` gives the cases. In the examples the side goal is `done` (was `by left`,
`right; right; done`, …).

### `syn_vsized` (§2.10): derived

The doc claim holds, with one step of plumbing: the `uniq_node` of a borrow holds
`ty_vvalid (lty_fold lt) l' x`, and a type with a valid pointer is `syn_vsized`
(`ty_vvalid_vsized`, lpath.v: a slice of unsized elements has no valid range). The fact is not
visible at the hole of an access, so the facts of the unique-borrow cells of a path
(`pctx_ptrs`/`pctx_vptrs` at `PUniq`) now record `syn_vsized_of (uniq_bor_current x)` next to
the valid range (4 producers in pctx_acc.v, from the node's `ty_vvalid`), and
`pctx_vptrs_uend_vsized` gives `syn_vsized 𝔅` at a hole with `pctx_uend K = Some κ`.
`type_borrow_vplace_uniq_fat` and `type_share_vplace_uend` lose their `syn_vsized 𝔅` premise,
and `pctx_bok` its `syn_vsized` conjunct. `syn_vsized` remains only as the premise of the
internal `ty_vvalid_intro_vbsize`.

### Deleted

- `PctxVSized` (class, 4 instances, its `pctx_sized_split` case); the Definition `pctx_vsized`
  stays internal (`pctx_vsized_of_wf` now returns it; used by `wp_vplace_racc` and the share
  proof).
- `PctxRead` (class, 12 instances, the `GPField` hint); the Fixpoint `pctx_read` stays internal
  to the read and share accessors (`pctx_read_split`, `wp_view_racc`, `wp_view_sacc`, …; an
  `Existing Class` for their recursive calls), derived by `pctx_read_of_wf`.
- The instances for the former public premises below a unique borrow:
  `pctx_no_shrw_uniq_concat_l/_r/_elem`, `pctx_read_uniq_concat_l/_r/_elem`
  (slice_uniq_place.v), `pctx_no_shrw_uniq_tfield`, `pctx_read_uniq_tfield`, their hints and
  `solve_usimple` (tstruct_uniq.v).
- From the interface: `PctxSized`, `pctx_sized`, `pctx_swf`, `PctxVSized`, `pctx_vsized`,
  `pctx_sized_field` (all internal now).

### Deviations

- **Kept as internal conditions** (no public rule mentions them): `PctxNoShrW`/`PctxOwnedPathW`
  and `pctx_noshrw`/`pctx_ownedw` (the conditions of `pctx_acc`, `vroot_acc`, the
  `wp_vplace_*acc*` accessors; Coq has no file-local classes, so they cannot be made `Local`),
  `PctxSized`/`pctx_sized` (the shared-view accessors `wp_pshr_*`, `wp_view_racc/sacc`,
  `shr_pctx_view`; its instances are used by their recursive calls), `pctx_swf`, `pctx_tpmok`
  (the refinement lemmas of lpath.v/pctx_acc.v). Restating these accessors on `lty_wf`
  positions instead would be a refactor of the access layer with no effect on any public
  statement.
- **`pctx_osub`** stays the premise of `osub_conv`/`osub_gconv` (semantic lemmas on
  `ltype_own_gcp`, in the interface): they have no `lty_wf` hypothesis to derive it from. Every
  rule that uses them takes the structural `PctxOwnedPath` (stage 1).
- **The `b` flag of `pctx_rleafb` (§7, "derive (S1)"): not done — the claim is only half
  true.** Below a unique borrow (outside views) `lty_wf` excludes `OfRes`
  (`lty_uknode`), so there the flag is derivable (as `pctx_owned_of_wf_moved` for `Moved`).
  Below a resolved unique borrow it is not: `wpos_res` keeps the kind `UNone` outside
  borrows, so `lty_wf` allows `OfRes` in the referent of a `ResUniqLty`, and the read access
  of a view (`wp_view_racc`) cannot read it. No rule produces such a place (resolution needs
  `PctxOwnedPath`, and no conversion goes below a resolved borrow), but the invariant is not in
  `lty_wf`. Options:
  - (a) the referent of a resolved borrow keeps the position kind of a borrow referent
    (`wpos_res`: `URoot`/`UIn` instead of `UNone`), so no `OfRes`/`Moved`/`ResUniqLty` there; the
    resolution rule then re-establishes it from the `UniqLty` it resolves (same shape). Then
    `pctx_rleafb` loses `b`. About 100–200 lines in lty_wf.v and the res rules;
  - (b) a new position flag "below a resolved borrow" excluding only `OfRes`;
  - (c) keep the flag (it is computed for concrete contexts and costs users nothing).
  **Recommendation: (c) now, (a) in stage 2**, where `lty_uok` replaces the `ukind` part of
  `lty_wf` anyway (the resolved referent then gets the same position-aware predicate as a
  borrow referent).

### Build time

Clean `make -j8`: 1551 s wall, 3702 s summed over the files (1379 s / 3376 s after the example
clean-up of 2026-11-09, before the M7 (b), G5, slice and stage 0/1 work); no file regressed by
more than 2× (`pctx_acc.v` 63 → 107 s, of which `simplify-s1b` +7 %). Details in
[build-performance.md](build-performance.md), "Measurement after stage 1".

### What remains

- Stage 2 as above (`lty_uok`, M4/M5; `PctxUShape` unchanged here).
- The `b` flag of `pctx_rleafb` (decision above, recommended for stage 2).
- The internal conditions (`PctxNoShrW`, `PctxOwnedPathW`, `PctxSized`, `pctx_read`,
  `pctx_vsized`, `pctx_swf`, `pctx_tpmok`, `pctx_osub`) could disappear if the accessors were
  stated on `lty_wf` positions; this changes no public statement.

## Outcome: stage 2 (branch `simplify-s2`, 2026-11-11)

Implemented with the user's decisions of 2026-11-10 (R6: M4/M5 now). No `Admitted`, no new
axioms; clean full build.

### `lty_uok` (typing/ltype.v)

One position-aware predicate replaces `lty_simple`/`lty_esimple`/`lty_froot`/`lty_eroot`/
`lty_troot`/`ltys_troot`. Positions below unique borrows (`ukind`, moved from lty_wf.v):
`UNone` (below none), `UIn` (inside a referent, not fat), `URoot` (the root of the referent of
a unique borrow: fat), `UTail` (the tail of a struct with a slice tail at `URoot`), `UESl` (a part
of a slice place).

```coq
Definition lty_uknode (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=   (* the node at a position *)
  match k with
  | UNone => True
  | UIn => (* leaves, ShrLty, OwnPtrLty, SumLty, UniqLty; structs with u = false;
              AsSliceLty _ ty lt' with lty_fold lt' = slice_ty ty *)
  | URoot => (* as UIn, and: SliceLty/ArrayLty of sized elements, ConcatLty l r of sized
               elements with lty_fold l = lty_fold r, a struct with a slice tail (nonempty) *)
  | UTail => (* leaves of a slice of sized elements; slice places as at URoot *)
  | UESl => (* SliceLty, ArrayLty, ConcatLty l r with lty_fold l = lty_fold r *)
  end.

Fixpoint lty_uok (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
  lty_uknode k lt ∧
  match lt with
  | UniqLty lt' _ => lty_uok URoot lt'                 (* M4: the nested referent is fat *)
  | OwnPtrLty _ lt' | SumLty _ _ _ lt' | ArrayLty _ lt' => lty_uok (uk_in k) lt'
  | GStructLty _ u lts => (* field j at uk_field k u (j is last) *)
  | ConcatLty l r _ => lty_uok (uk_slice k) l ∧ lty_uok (uk_slice k) r
  | AsSliceLty _ _ lt' => lty_uok (uk_slice k) lt'     (* M5: slice places at any depth *)
  | _ => True                                          (* leaves, ShrLty, ResUniqLty, OfRes, Moved:
                                                          excluded by lty_uknode except at UNone *)
  end.
```

- Plug lemma `lty_uok_plug_change (lpath.v)`: `lty_fold lt' = lty_fold lt → lty_uok k (K[lt]) →
  lty_uok (pctx_gukpos K k) lt' → lty_uok k (K[lt'])`; `pctx_ukpos K` is the kind of the hole (a
  `PUniq`/`PResUniq` step resets it to `URoot`, a `PShr` step to `UNone`). Also `lty_uok_feq`
  (the fold equations below a borrow), `lty_uok_in_root`, `lty_uok_unone`.
- In `lty_wf` (lty_wf.v) the kind part of a position is the same `ukind` and `lty_uknode`
  (moved to ltype.v); the referent of a unique borrow is always at `URoot` (`uk_uniq v = if v
  then UNone else URoot`, it was `UIn` below another borrow: M4), and the referent of a resolved
  borrow too (`wpos_res`, the stage-1 decision (a) on the `rleaf` flag, see below).
  `lty_wfg_uok : wp_view s = false → lty_wfg s lt → lty_uok (wp_uk s) lt` replaces `uk_spec`.

### The generalized fold-back (typing/ltype.v)

`ltype_owned_bytes_unblock_gen` proves three statements at once, by induction on the place type:
`lty_uok UIn lt → owned_bytes_unblock lt` (as before), `lty_uok UESl lt →
slice_bytes_unblock lt` (as before), and the new `lty_uok URoot lt ∨ lty_uok UTail lt →
fat_bytes_unblock lt`: the node at a fat position (`ltype_own_gcp false true lt (Owned 0)`),
at the metadata and alignment of the borrow (`cpd_meta`), gives the root bytes of a value of the
folded type (`rfbytes`) and, lazily, its ghost part. Its cases: leaves (`rleaf_owned_s`), nodes
that do not depend on the flag (from `owned_bytes_unblock`), slice places
(`fat_bytes_unblock_slice`, the former `cpd_contents_eager_slice`), structs with a slice tail
(`fat_bytes_unblock_tstruct`, the former `cpd_contents_eager_tstruct`, whose tail is now any
`UTail` place). The only new semantic case is the one of the task: `UniqLty` with a fat
referent. The fold of a nested borrow (`cpd_own_unblock_fold`, `owned0_unblock_fold`) now
produces the root bytes `rbytes` at the metadata of the borrow (`fat_bytes_unblock_fold`)
instead of `cbytes` (which are `False` for an unsized type). `cpd_contents_eager_fat`,
`cpd_contents_eager`, `cpd_contents_eager_leaf` take `lty_uok UIn lt ∨ (lty_uok URoot lt ∧ …)`.
(Checked: the doc's claim that only this case is new holds.)

### The access layer (typing/pctx_acc.v, lpath.v)

- `pctx_noshrw (PUniq _ K) := pctx_noshrw K` (no `pctx_usimple`); the accesses
  (`pctx_gacc`, `vroot_acc*`) take `pctx_uok K lt` (each referent on the path `lty_uok URoot`),
  a class `PctxUok K lt` for the public `vroot_acc`/`vroot_acc_gen`, solved by a hint from the
  `lty_wf (pctx_plug K lt)` of the place (`pctx_uok_of_wf`).
- The closers' premise `⌜¬ pctx_uonly K → lty_simple lt'⌝` became `⌜lty_uok (pctx_ukpos K) lt'⌝`;
  at the rules it follows from `lty_wf_at (pctx_pos K) lt'` (`lty_uok_hole_of_wf`, a `done` hint
  `solve_huok`).
- `pctx_acc_uniq_cpd`/`vroot_acc_uniq_cpd` fold the referent back by `lty_uok_plug_change`
  and `cpd_contents_eager_fat`; `pctx_lft_hole`-free.
- Conversions: `vplace_conv_gen`, `uniq_hole_conv`, `uniq_root_conv` get the hypothesis
  `lty_uok` of the new place (given by the rules from `lty_wf`).
- New: `vhole_conv`, `vplace_conv_gen_hole`, `type_change_vplace_hole_instr`
  (place_proj_cases.v): a conversion at any hole below no shared reference, in `Uniq` mode at
  the whole referent of a borrow and in `Owned` mode otherwise (`pctx_kind_owned`); with it the
  slice place of an array is split/joined at any depth (M5).
- The read access (place_read.v): `pctx_read (PUniq _ K) := pctx_nores K ∧ pctx_read K` (no
  resolved borrow below a borrow down to the first `&shr`, from `lty_wf`: `pctx_nores_of_wfg`).

### Statement changes (premises before → after)

| rule | before | after |
|---|---|---|
| `type_read_place_instr` | `PctxVRoot K`, `PctxUShape K`, `pctx_rleaf`, `Copy`, alive | `PctxVRoot K`, `pctx_rleaf`, `Copy`, alive (the target of §0) |
| `type_memcpy_copy_place_instr` | source `PctxVRoot Ks`, `PctxUShape Ks` | source `PctxVRoot Ks` |
| `type_share_place_instr` | `PctxVRoot K`, `PctxUShape K`, `pctx_sok`, … | `PctxVRoot K`, `pctx_sok`, … |
| `type_read_proj_instr`, `type_share_proj_unfolded_instr` | `PctxUShape (K·K')` | — |
| `type_share_proj_instr` | `PctxUShape K` | — |
| every rule with `PctxNoShr K` (write, borrow, unfold/fold, conversions, …) | `PctxNoShr` includes the shape directly below each `&uniq` (`pctx_ushape1`) | `PctxNoShr` purely structural (no `&shr`/resolved step): slice steps at any depth below `&uniq`, nested borrows |
| `type_change_vplace_instr`, `type_change_oplace_instr`, `type_change_vplace_gen_instr` | …, `(¬ pctx_uonly K → lty_simple lt')`, … | that premise dropped |
| `type_change_vplace_uniq_hole_instr` | `pctx_uend K = Some κ`, `pctx_uonly K`, … | `pctx_uend K = Some κ`, … |
| `type_uniq_hole_slice_*_instr` (6) | `pctx_uend K = Some κ`, `pctx_uonly K`, `pctx_concats Ks`, `lty_feq lt'`, `lty_esimple lt'`, pat, alive | `pctx_uend K = Some κ`, `pctx_concats Ks`, pat, alive (M4: any number of borrows on the path) |
| `type_uniq_slice_*_instr` (6, root of a slice borrow) | `pctx_concats Ks`, `lty_feq lt'`, `lty_esimple lt'`, alive | `pctx_concats Ks`, alive |
| `type_uniq_tstruct_*_instr` (6) | `ltys_simple lb`, `pctx_concats Ks`, `lty_feq ks'`, `lty_esimple ks'`, alive | `pctx_concats Ks`, alive |
| `type_uniq_hole_asslice_*_instr` (6) → **renamed** `type_vplace_asslice_*_instr` | parameter `κ`, `pctx_uend K = Some κ`, `pctx_uonly K`, `pctx_concats Ks`, `lty_simple lt'`, pat, alive | no `κ`; `pctx_concats Ks`, pat, alive: any hole below no shared reference (M4, M5) |
| `type_unfold_vplace_tstruct_instr` | `is_Some (pctx_uend K)`, `pctx_uonly K`, alive | `is_Some (pctx_uend K)`, alive |
| `type_uniq_tstruct_tail_to_slice_instr`, `_slice_to_tail_instr` | `is_Some (pctx_uend K)`, `pctx_uonly K`, `ltys_simple lb`, pat, alive | `is_Some (pctx_uend K)`, pat, alive (G5 "stepwise tstruct conversions inside a nested unique borrow") |
| `type_unfold_vplace_uniq_slice_instr` | `pctx_uend K = Some κ`, `pctx_uonly K`, alive | `pctx_uend K = Some κ`, alive |
| `proj_unf`: `pu_index_uarr`, `pu_cindex_uarr` | parameter `κ`, `PctxNoShr K`, `pctx_uend K = Some κ`, `pctx_uonly K`, alive | no `κ`; `PctxNoShr K`, alive: an array anywhere below no shared reference (P10 lifted) |
| `proj_unf`: `pu_index_uslice`, `pu_cindex_uslice` | `pctx_uend K = Some κ`, `pctx_uonly K` | `pctx_uend K = Some κ` |
| internal: `vplace_leaf_acc` (place_deep.v), `wp_pshr_open` | — | gain `lty_wf (pctx_plug K lt)` (for `pctx_uok`) |
| internal: `vroot_acc`, `vroot_acc_gen` | `PctxNoShrW K` | `PctxNoShrW K`, `PctxUok K lt` (class, from `lty_wf`) |

### Deleted

`pctx_simple`, `pctx_esimple`, `pctx_usimple`, `PctxSimple` (and its instances, hint),
`LtySimple` and its instances, `ltys_simple`, `pctx_uonly`, `PctxUShape`, `pctx_ushape`,
`pctx_ushape1`, `pctx_simpshape`, `pctx_eshape` (and the `_of_wfg`/`_core`/`_retype`/`_app`
lemmas of all of them), `lty_simple`, `lty_esimple`, `lty_froot`, `lty_eroot`, `lty_troot`,
`ltys_troot` (and their lemmas), `uk_spec`/`lty_wfg_uk_spec`, `lty_usimple_plug`,
`lty_simple_plug`, `lty_esimple_plug`, `cpd_eager_plug`, `pctx_simple_noshr_lft_hole`,
`tstruct_tail_bytes_unblock`, `cpd_contents_eager_slice`, `cpd_contents_eager_tstruct`
(→ `fat_bytes_unblock_slice`/`_tstruct`), `lty_eroot_of_valid`, `ltys_simple_ofty`,
`lty_simple_struct_ofty`, `ltys_simple_feq`, the duplicates `pctx_noshr_of_w` (place_write.v) and
`lty_feq_ufeq` (slice_uniq_place.v).

### M4, M5

- **M4 nested: done.** `( **w)[i] = v` for a root `w: &mut &mut [i32; 3]`
  (`examples/uniq_deep_proj.v`, `write_uniq_uniq_index`): the inner array is the whole referent
  of the inner borrow, split in `Uniq` mode; the outer borrow folds the inner `UniqLty` with a
  slice-place referent back (`lty_uok URoot`).
- **M5: done.** `( *w).f[i]` (read, write), `( *w)[i][j]` (read), `&mut ( *p).f[i]` for a local
  `p: &mut S` (`type_borrow_proj_instr`), `( *p).f[i]` for `p: &mut S` stored in a box
  (`read_box_uniq_field_index`); all through the projection rules (`pu_index_uarr` at any hole).
  The non-projection forms are the same rules (`type_vplace_asslice_*_instr` +
  `type_read_place_instr`/`type_write_place_instr`); `( *p)[i].g[j]` is the same composition.
- The G5 deviations "tail below nested `&uniq`" and "stepwise tstruct conversions inside a nested
  unique borrow": the premises that excluded them (`pctx_uonly`, `ltys_simple`, `lty_froot`) are
  gone; no new example.

### The `rleaf` `b` flag (stage-1 decision, option (a))

The invariant part is done: the referent of a resolved unique borrow has the position kind of a
borrow referent (`wpos_res`: `URoot` outside views), so `lty_wf` excludes `OfRes`, `Moved` and
`ResUniqLty` there (as below a unique borrow). It cost nothing in the res rules (no proof
changed: resolution keeps the referent of the borrow it resolves, and the res conversions put
leaves). **Not done:** removing the flag from `pctx_rleafb`/`lty_rleaf` (34 uses in
place_read.v, place_res_ops.v, place_share.v, place_proj.v, place_memcpy.v; each `b = false`
case must take the exclusion from `lty_wf` instead). This is mechanical, not a trade-off; it was
left for lack of time (the public `pctx_rleaf K := pctx_rleafb K true` does not change).

### Deviations

- **The superseded owned/root variants are kept**: the owned slice conversions
  `tctx_oplace_split_*` etc. (own roots, no steps) and the root rules `type_uniq_slice_*_instr`,
  `type_uniq_tstruct_*_instr`, `type_uniq_hole_slice_*_instr` (in `Uniq` mode at a whole
  slice referent; still needed there: a hole that is a whole part of a slice place is not
  reachable by the accesses, `pctx_hnsl`). Deleting the root slice/tstruct variants in favour of
  generic ones would need a `vhole_conv` for slice-typed holes; candidate for a follow-up.
- **`pctx_concats Ks` stays** (the `Ks` parameter of the slice rules: the sub-slice inside the
  converted slice place, converted with `concats_conv`). It is no longer a restriction on where
  the rules apply (`K` is arbitrary).
- **`lty_ufeq` stays** in the `Uniq` interpretation of compound places (removing it changes
  `ltype_own_cp` and all its lemmas); the closers re-establish it from `lty_uok_feq`.
- **Nested array indexing needs an `Inhabited (~~𝔄)` instance** for the dummy element of `Kidx`
  (the example declares one for `[i32; 3]`); there is no generic instance for arrays.
- `PctxUok K lt` is a class solved from a hypothesis `lty_wf (pctx_plug K lt)` in the context
  (a `Hint Extern`); the closers' `lty_uok (pctx_ukpos K) lt'` is a hint of `done`
  (`solve_huok`). Internal only.

### Build time

Clean `make -j8`: 1530 s wall (1551 s after stage 1).

## Outcome: stage 2 (completion) (branch `simplify-s2b`, 2026-11-11)

The leftovers of stage 2 (all decisions R1–R9 as recommended). No `Admitted`, no new axioms;
clean full build.

### The `rleaf` `b` flag: removed

`pctx_rleafb K b` (a `Fixpoint` with a flag, `pctx_rleaf K := pctx_rleafb K true`) is now the
`Fixpoint pctx_rleaf K` without the flag, and `lty_rleaf b` the inductive `lty_rleaf` without it
(`lty_rleaf_res ty : ResOwn ty → lty_rleaf (OfRes ty) ty static`; it had a premise `b = true`).
A resolved leaf below a unique borrow (outside a view) is excluded by `lty_wf`
(`lty_wfg_ofres_uniq`: no `OfRes` at a position of kind `≠ UNone`; `pctx_ownedw_of_ofres`: a
resolved leaf below no shared reference is below no unique borrow), and in a view its view is
empty (`lty_rleaf_shared`). Internal: `wp_vplace_racc_noshr` takes `lty_rleaf lt ty κs` and
`lty_nores lt` (it took `lty_rleaf false`); `wp_view_racc` lost its flag; `pctx_rleafb_noshr`,
`_app`, `_app_shr`, `_app_noshr`, `pctx_rleafb_ofty` became `pctx_rleaf_noshr` (now
`pctx_noshrw K → pctx_rleaf K lt ty κs → lty_rleaf lt ty κs`), `pctx_rleaf_app`, `_app_shr`,
`_app_noshr`, `pctx_rleaf_ofty`; `lty_rleaf_cases` moved to place_res_ops.v. The public
statements of `type_read_place_instr` and `type_memcpy_copy_place_instr` are textually the same
(`pctx_rleaf K lt ty κs`); `pctx_rleaf` now accepts `OfRes` below a unique borrow, which no
well-formed place has.

### A `vhole_conv` for slice-typed holes; the root, hole and owned slice rules deleted

- New (place_proj_cases.v): `vhole_conv_concats` (the sub-slice at the hole of `Ks` in the
  slice place at a slice-typed hole of `K`: in `Uniq` mode at the whole referent of a borrow,
  `uniq_hole_conv_slice`; in `Owned` mode otherwise, `concats_conv`), and the six rules
  `type_vplace_slice_{split_path,split_const,join_path,join_const,subslice_to_array,
  array_to_subslice}_instr`: premises `Sized 𝔄`, `PctxNoShr K`, `PctxVRoot K`, `pctx_hnsl K`,
  `pctx_concats Ks`, `pat_blk_lfts (lty_pat lt') = []`, alive `pctx_ulft K lt ⊓ ty_lft (lty_fold lt)`;
  instruction `Seq Skip Skip`. They are the `type_vplace_asslice_*_instr` of a slice-typed hole:
  the referent of a unique borrow of a slice (`K = PUniq κ PHole`, or nested), the pointee of a
  box of a slice (`K = POwn n PHole`), the tail of a struct with a slice tail (below a unique
  borrow, `K = PUniq κ (GPField H true lb PHole +[])`, or owned).
- Deleted, now instances: `type_uniq_slice_*_instr` (6, root of a slice borrow, `K = PUniq κ
  PHole`), `type_uniq_tstruct_*_instr` (6, root of `&uniq S`; the file tstruct_uniq.v is gone
  with `uniq_hole_conv_tstruct`, `uniq_root_conv_tstruct`), `type_uniq_hole_slice_*_instr` (6,
  premise `pctx_uend K = Some κ`, now `pctx_hnsl K`), and the owned conversions
  `tctx_oplace_{split_path,split_const,join_path,join_const,subslice_to_array,
  array_to_subslice}` (now `type_vplace_slice_*` at `POwn n K1` or `type_vplace_asslice_*`) and
  `tctx_oplace_array_to_slice`/`_slice_to_array` (now `type_unfold/fold_vplace_asslice_instr`
  at `POwn n K`). With them: `uniq_root_conv`, `uniq_root_conv_hole`, `uniq_root_conv_slice`,
  `type_change_vplace_uniq_root_instr`, `type_change_vplace_uniq_hole_instr` (subsumed by
  `type_change_vplace_hole_instr`), `tctx_oplace_change_hole_gen`, `tctx_oplace_osub_gen`, and
  the owned-context machinery `pctx_osub`, `pctx_hstep`, `osub_conv`, `osub_gconv`, `step_gconv`,
  `pctx_concats_osub`, `lty_sshape_plug_osub`, `pctx_osub_of_wf(g)`, `pctx_osub_app`,
  `pctx_sstep_hstep_app`, `lty_nrc_plug_slice`.
- Projections (`proj_unf`, place_proj.v):
  - `pu_index_own`, `pu_cindex_own` deleted: `pu_index_uarr`/`pu_cindex_uarr` at
    `K = POwn m K0` (premises `PctxNoShr K` instead of `PctxOwnedPath K0`, and alive
    `pctx_ulft K (OfTy (array_ty n ty)) ⊓ ty_lft (array_ty n ty)`; the elaboration
    `Seq Skip Skip` ×4 instead of `Skip` ×4), with their helpers `proj_index_own_*`,
    `proj_cindex_own_*`;
  - `pu_tindex_uroot` (root borrow, premises alive `κ`, alive `ty_lft S`) generalized to
    **`pu_tindex_uniq`**: the tail of `S` at the whole referent of a unique borrow at any depth
    (`PctxNoShr K`, `is_Some (pctx_uend K)`, alive `pctx_ulft K (OfTy S) ⊓ ty_lft S`);
    elaboration `Seq Skip Skip` ×5 (was `Seq Skip Skip` ×2 + `Skip` ×3);
  - `pu_tindex_own`: new premise alive `ty_lft S` (the split rules are now instructions with an
    alive premise); elaboration `Skip;; Seq Skip Skip` ×3 and back (was `Skip` ×4);
  - `pu_index_uslice`, `pu_cindex_uslice`: unchanged statements (ported to the new rules).

### Examples (G5 deviations), the `Inhabited` instance

- `examples/tstruct_proj.v`: `read_box_uniq_tail_index` (`( *b).data[i]` for
  `b: Box<&mut S>`, the tail below a unique borrow that is stored in a place) and
  `write_uniq_uniq_tail_index` (`( **w).data[i] = v` for a root `w: &mut &mut S`: the struct
  unfolded, its tail made a slice place, split and converted, all inside the nested borrow),
  both by `solve_proj_unf` with `pu_tindex_uniq`.
- `Global Instance array_inhabited : Inhabited (~~𝔄) → Inhabited (~~ (arrayₛ n 𝔄))`
  (slice_ty.v); the local instance of `examples/uniq_deep_proj.v` is gone.

### Deviations

- **The owned conversions are now instructions.** The deleted `tctx_oplace_*` were `tctx_incl`
  (no program step); their replacements are `typed_instr`s with `Seq Skip Skip` (the generic
  access needs a step only below a unique borrow, but the rules are uniform). The example
  programs gained the corresponding `Seq Skip Skip` instructions (user fact: the number of Skip
  steps is irrelevant). The other owned `tctx_incl`s (`tctx_own_slice_to_oplace`,
  `tctx_oplace_tstruct_tail_to_slice`, the struct unfold/fold) are kept: no generic
  replacement exists for them.
- **`pctx_hnsl K`** is a premise of `type_vplace_slice_*_instr` (computed by `done`): the
  accesses do not reach a hole that is a whole part of a slice place, so the converted slice
  must be the top of `pctx_plug Ks …` at a hole that is not a slice part. It replaces the
  stronger `pctx_uend K = Some κ` of the hole rules; the root rules had none.
- **Local lifetimes in examples**: the transformers of the new rules mention `pctx_get K x`,
  so with `K = PUniq β PHole` for a lifetime `β` introduced inside the proof (`type_newlft`)
  the transformer evar of `type_seq` cannot be instantiated; `{ simpl. reflexivity. }` (instead
  of `{ reflexivity. }`) reduces `pctx_get (PUniq β PHole)` first (examples `uniq_slice_whole.v`,
  `box_slice_whole.v`, `tstruct_fat.v`, `tstruct_uniq_fat.v`).

### Build time

Clean `make -j8` (after `make clean`): 1534 s wall (1530 s after stage 2).

## Stage 3: status (2026-11-11; done, see "Outcome: stage 3" below)

Stage 3 (R5 (b): fat `POwn` and struct-tail steps in shared views) was not implemented in this
session (out of budget after the stage 2 completion above). What it needs, from reading the code:

- **`POwn` with an unsized pointee in a view** (`b: &Box<[u8]>; b[0]`). Three definitions treat
  the owned-pointer step as thin: `pctx_expr` (`POwn _ K => pctx_expr K (Load Na1Ord MPtr e)`,
  lpath.v), `pctx_sguards` (`ptr_grd` of a thin pointer, place_pshr.v) and `pctx_sized`
  (`syn_sized 𝔄'` at `POwn`, lpath.v). The step would follow the `PShr` step: `ptr_load_expr 𝔄'`
  in `pctx_expr`, `∃ pm, ⌜pm_kind pm = syn_kind 𝔄'⌝ ∗ ptr_vgrd …` in `pctx_sguards`, and the
  `POwn` case of `shr_pctx_view` from the sharing of `own_ty` (which is already
  metadata-aware: `vbytes_shr`). `ptr_load_expr` is `Load Na1Ord MPtr` only up to
  `ptr_load_expr_sized`, so every owned access lemma that evaluates `pctx_expr (POwn …)`
  (pctx_acc.v, place_read.v, place_res_ops.v, …) has to rewrite with it; the example
  expressions compute (`syn_kind` of a concrete type), so their statements should not change.
  The non-view accesses keep the `(wp_root s = true ∨ Sized 𝔄')` part of `lty_wf` for nested
  box pointees unless `vroot_acc` gets the same fat `POwn` case; so the premise R2 (a) put on
  nested box pointees would go away only for places whose box is below a `&shr`.
- **Struct tails below a non-root `&shr`** (`&( *q).data`, `( *q).data[i]` for a stored `q: &S`).
  `type_share_vplace_pshr_tail` builds the fat pointer to the tail from the metadata of the root
  fat pointer (`Proj 1 p`). Below a non-root `&shr` the metadata is that of the fat pointer
  stored in the place, so the program has to load it (`Proj 1 (ptr_load_expr … (pctx_vexpr K1 p))`,
  a second guarded load through `vroot_acc`/`wp_pshr_open`). **Open choice** (to be decided
  before implementing): (a) load the pointer cell twice (address via `pctx_vexpr`, metadata via
  a second load), simple but a new two-load proof; (b) a fat-reborrow expression form
  `&ˢ(e, meta)` whose metadata comes from the last pointer step (`pctx_fexpr` already computes
  that pointer's value for `pctx_uend`), reusable by the unique-borrow tail rules.
  Recommendation: (b), since `pctx_fexpr` exists and the read `( *q).data[i]` needs no metadata
  at all (the element is sized: only the view conversions of the tail below a non-root `&shr`
  are missing, `type_change_vplace_shr_gen_instr` M8 already exists).
- Fat resolved nodes and the M3 remainder: skipped (low value, as R5 (b)).

## Stage 4: status (2026-11-11; R10 decided (b), done, see "Outcome: stage 4" below)

Stage 4 was started on branch `simplify-s4` and stopped before any code change, because the claim
of §2.13 ("`lty_vok` differs from 'well-formed referent' only in three places") is false. All
facts below are **(checked)** by reading the definitions (`lty_vok`, place_res_view.v:108;
`lty_wfg`, lty_wf.v:53; `lty_uknode`, ltype.v; `ltype_own_gcp`, ltype.v:1116–1166; `view_leaf`,
`view_uniq`, ltype.v:810–860; `share_view_*`, place_res_view.v), unless marked **(expected)**.

### What well-formedness gives at giveup

The place `p ◁ₗ UniqLty lt κ` carries `lty_wf (UniqLty lt κ)`, i.e. `lty_wfg (wpos_child wpos_top
URoot) lt`, hence `lty_uok URoot lt` (`lty_wfg_uok`), the slice shapes of the parts
(`lty_wfg_sshape`) and the sizedness of slice elements. This covers every clause of `lty_vok` for
owned pointers, sums, arrays, non-tail structs, concats and the bodies of `AsSliceLty` (the
`lty_nslice` clauses follow from `lty_uknode UIn`), but not the following.

### The gaps (well-formed, but not `lty_vok`/`lty_is_cpd`)

| | place (inside the giveup referent `lt`, or `lt` itself) | Rust | cause | in §2.13? |
|---|---|---|---|---|
| G1 | nested `UniqLty (OfTy ty) κ'` with `ty` unsized | `w: &mut &mut [u8]`, `*w` unfolded | `share_view_uniq_leaf` needs `Sized`; **`view_leaf` uses `bytes_shr` (static size), so the view of an unsized leaf is not even stated**; needs `view_leaf` on `vbytes_shr` (= `bytes_shr` for sized types, `vbytes_grd_sized`), which changes every reader of a view leaf (place_read.v, place_share.v, place_res_ops.v, place_res_rslv.v) by a rewrite | yes (but not the `view_leaf` change) |
| G2 | nested `UniqLty (Blocked ty α) κ'` or `UniqLty (ShrBlocked ty α) κ'` (whole referent of an inner borrow reborrowed / shared) | `w: &mut &mut T; let r = &mut **w;` then give up `w` while `r` lives | the view of a nested borrow with a leaf referent (`view_uniq … b = true`) keeps a guard of the inner borrow's prophecy token and `uniq_body_pers_component`; in `Uniq` mode a blocked leaf (`blocked_uniq`) has lent its body (with the token) to the inheritance, and `shr_blocked_uniq` lent it to `α`. Also the view of a blocked leaf is `&{κ} blocked_owned …` (owned), not the `Uniq`-mode inheritance. **No view exists**: a new design (a view of a blocked whole referent, or a pre-resolution at the reborrow) would be needed | no |
| G3 | nested `UniqLty lt' κ'` with `lt'` a fat compound: `SliceLty`, `ArrayLty`, `ConcatLty`, `AsSliceLty`, a struct with a slice tail | `(**w)[i]` / `(**w).data[i]` for `w: &mut &mut [T; n]` / `&mut &mut S` (M4, stage 2) with the inner referent still unfolded | `share_view_uniq_cpd` takes `lty_is_cpd0 lt'` and `lty_uok UIn lt'` (sized, no fold equations); the root case `uniq_res_cpd` already handles exactly these referents (`lty_uok URoot`, `ltype_own_cp_uniq_cpd`, `cpd_meta`), so the generalization is the same proof **(expected: ~80 lines)** | no |
| G4 | a struct with a slice tail whose tail is a leaf (`OfTy`/`Blocked`/`ShrBlocked` of a slice type), at the root or nested | `p: &mut S` with `*p` unfolded into its fields, the tail not converted to a slice place | `lty_vok` requires the tail to be `lty_sshape` (`share_view_tstruct` takes `lt : lty (sliceₛ 𝔅)` with `lty_sshape lt`); a leaf tail is unsized: same `view_leaf` issue as G1, plus `lty_vsize` of a leaf is its static size | no |
| G5 | `AsSliceLty 0 ty lt'` | `p: &mut [T; 0]` as a slice place | `ty_lft (array_ty 0 ty) = static` gives no `κ ⊑ ty_lft ty` for the view of `lt'` (`array_ty_lft_incl` needs `n ≠ 0`); fix: a view of a slice place type at an empty value without the inclusion **(expected: ~50 lines)** | yes |
| G6 | the referent itself a leaf: `lt = OfTy ty` | giving up an unfolded-at-root `&mut T` place | `lty_is_cpd`; the leaf resolution exists (`uniq_nval_res_leaf`, `Sized`); unsized `ty` needs G1's `view_leaf` change (or a direct resolution with `resolve_uniq_body`, which is already metadata-aware, and no view at all: the view is discarded by giveup) | yes |
| G7 | `lt = Blocked ty α` / `ShrBlocked ty α` | `let r = &mut *w;` then give up `w` before `α` ends | as G2: the token is in the inheritance; also `tctx_drop_vplace_uniq` excludes it (`lty_is_cpd`). Known (deep-projection-rules.md, "Outcome: M7"): must be unblocked first | no (§2.13 says "artifact") |
| — | `lt = ShrLty …` or nested `UniqLty (ShrLty …) κ'` | — | vacuous: a `ShrLty` in `Uniq` mode is `False` (ltype.v:1166), so these places do not exist; the giveup/view statements hold trivially (a borrow of `False`: open it, as `share_view_sum`'s dummy case) | — |

So `lty_vok` can become "derived from well-formedness" only up to G2 and G7, which are not
artifacts: no resolution exists while the whole referent of a (nested) unique borrow is
reborrowed or shared. G1, G4 and the unsized half of G6 need a definitional change of
`view_leaf` (fat bytes guards), which the doc did not foresee.

### R10. What replaces `lty_vok` and `lty_is_cpd` in the giveup rules

- **(a) Minimal.** Do only the §2.13 items in the cheapest form: G5, G6 for sized leaves (fold
  `lty_res_uniq_leaf`'s proof into giveup), G3 (cheap, same proof as the root). Keep a residual
  premise `lty_vok'` (the old `lty_vok` minus the derived clauses) that still excludes G1, G2, G4,
  G7 and unsized G6. About 250 lines. Statement: giveup loses `lty_is_cpd` but keeps `lty_vok'`.
- **(b) Fat leaf views.** (a) plus `view_leaf` on `vbytes_shr`, closing G1, G4 and unsized G6.
  The only residual premise is the structural, semantically justified
  **`lty_nblkref lt`: no (shared-)blocked leaf is the whole referent of a unique borrow in
  `UniqLty lt κ`** (G2, G7; a boolean `Fixpoint`, `done` at uses). `lty_vok`, `ltys_tvok`,
  `lty_nslice`, `lty_is_cpd` (in the giveup rules and `type_borrow_proj_root_instr`,
  `type_borrow_proj_instr`) are deleted. About 500 lines, touching the view readers by
  `vbytes_grd_sized` rewrites (place_read.v, place_share.v, place_res_ops.v; possibly the
  stage-3 area, `wp_view_racc`).
- **(c) Also G2/G7.** (b) plus a view (and a resolution) of a unique borrow whose whole referent
  is (shared-)blocked: e.g. pre-resolve the outer prophecy to the new borrow's at the
  whole-referent reborrow (RustHornBelt's reborrow), so that `Blocked` at a referent root carries
  no token obligation. A new design touching `type_borrow_place_instr`/`blocked_uniq`; not
  estimated.
- **Recommendation: (b).** G1 is the gap the plan named, and it needs the `view_leaf` change
  anyway; with it the residual premise is a clean structural fact (Rust has the same restriction:
  `w` cannot be used while `**w` is reborrowed, and the giveup can wait for the unblock). (c) is
  a separate design (it also concerns M7's "whole referent shared-blocked" remainder).
  `tctx_drop_vplace_uniq` (R8): keep, with `lty_is_cpd` replaced by `lty_nblkref` in the same way.

`type_resolve_place_instr` (named in the stage-4 brief as losing premises): its premises are
`PctxOwnedPath K`, `pctx_res`, `lty_snode lt → pctx_hnsl K`, `lty_wf_to (pctx_pos K) lt lt'`,
`skipn k = e`; none of them is `lty_vok`/`lty_is_cpd`. Its `pctx_res` instances for unique borrows
(`lty_res_uniq_cpd`, `vroot_res_uniq_cpd`) take `lty_is_cpd`, `lty_vok` (they would follow the
giveup rule); `lty_snode lt → pctx_hnsl K` and `lty_wf_to` are stage-1/2 premises about the
output place type, not part of stage 4 (§2.13 does not mention them).

## Outcome: stage 5 (branch `simplify-s5`, 2026-11-11)

M9 (projections inside a shared-blocked leaf) as derived rules, projection layer only (clean `make -j8` after `make clean`: 1535 s wall). No
`Admitted`, no new axioms; clean full build.

- **Share** at a projection inside a shareable leaf: already covered. `type_share_proj_instr`
  takes any leaf `lt` with `pctx_sleaf E L K α lt T lt'`, which includes `lty_sleaf_shrblk`
  (`ShrBlocked T β`, `α ⊑ β`, unchanged) and the leaves below a `PShr`. No change.
- **Read**, new: `type_read_proj_shr_instr` (place_proj_rules.v). Premises: `proj_ctx pjs T K' ty
  g s o`, `pctx_sok K`, `Closed [] p`, `pctx_sleaf E L K α lt T lt'`, `α ⊑ pctx_blft K`, alive
  `pctx_alv K lt`, `Copy ty`, alive `pctx_alv (PShr α K') (OfTy ty)`; program
  `let: "w" := &ˢ (pctx_bexpr K p) in !ᶜ{ty_mty ty} (pctx_vexpr (PShr α K') "w")`; output
  `v ◁ᵥ ty +:: p ◁ₗ pctx_plug K lt' +:: idx_tctx …`, transformer `o ks (pctx_get K x.1) ∧ post
  (g ks (pctx_get K x.1) -:: x -:: zs)`. Derivation: `type_share_place_instr`, the reference
  viewed (`tctx_ty_to_vplace`, `tctx_vplace_unfold_shr`) and changed along `pjs`
  (`tctx_vplace_shr_change_gen`), `type_read_place_instr` at `PShr α K'`, the view dropped
  (`tctx_incl_resolve_head`), as in `type_share_proj_instr`. Unlike `type_read_proj_instr` it
  does not unfold the leaf, so it applies to `ShrBlocked T β` (place unchanged) and to an owned
  `OfTy T` (which becomes `ShrBlocked T α`, as for a share).
- Example `read_shrblk_field_index` (examples/place_proj.v): `x.f[i]` for `x: Box<S>` while `*x`
  is shared (`vx ◁ₗown{16} ShrBlocked St β`).
- Not covered (semantic, not M9): writes and unique borrows inside a shared-blocked leaf; leaves
  `OfRes` (a resolved leaf has no sharing at an arbitrary `α`; reading it whole works already).
- Manifest: `type_read_proj_shr_instr` added; deep-projection-rules.md M9: status done.

## Outcome: stage 3 (branch `simplify-s3`, 2026-11-11)

R5 (b) (fat `POwn` and struct-tail steps in shared views) and the stage-3 choice (b) (the
metadata of `&( *q).data` from the stored fat pointer loaded once). No `Admitted`, no new
axioms.

### Fat `POwn` in shared views (deliverable 1)

- `pctx_expr` and `pctx_fexpr` (lpath.v): the `POwn` step loads with `ptr_load_expr 𝔄'` (a fat
  pointer for a slice pointee), as the other pointer steps. `pctx_sguards` (place_pshr.v): the
  `POwn` guard is `∃ pm, ⌜pm_kind pm = syn_kind 𝔄'⌝ ∗ ptr_vgrd …` (the `PShr` form);
  `wp_pctx_sexpr` loads it with `wp_ptr_load_vguarded`; the `POwn` case of `shr_pctx_view` takes
  the guard of the (fat) pointer from `bytes_grd_at_thin_ptr_gen` (the sharing of `own_ty` is
  metadata-aware: `vbytes_shr`), without `Sized 𝔄'`.
- **Doc claim corrected.** The status section said the owned accesses only need a rewrite with
  `ptr_load_expr_sized`. They do, but the lemmas that evaluate `pctx_expr`/`pctx_fexpr` on an
  owned path (`wp_pctx_expr(_mask)`, `wp_pctx_ptrs`, `wp_pctx_fptrs`, `wp_pctx_vptrs`,
  `wp_pctx_vfptrs`) had no sizedness fact for the pointees of the owned pointers (owned pointers
  in places are thin, `own_node`/`pctx_gown`/`pctx_ptrs`). No new design decision: they take
  the new pure premise `pctx_osized K` (`pctx_vosized K` below a root: every `POwn` pointee is
  sized), which follows from `lty_wf` (`pctx_osized_of_wfg`, `pctx_vosized_of_wf`,
  `pctx_osized_of_wf_own`, `pctx_osized_res_of_wf`) and is solved at the call sites by `done`
  (hints in lty_wf.v). The proofs of `wp_pctx_ptrs`/`wp_pctx_fptrs` are those of the old thin
  forms (`pctx_oexpr`, `pctx_ofexpr`, local lemmas) through `pctx_expr_oexpr`/`pctx_fexpr_ofexpr`.
  No typing rule changes.
- **The views of resolved referents stay thin** (`view_own` is a thin `ptr_grd`, R5 (b) skips
  fat `res_node`), so the sizedness condition is split:
  - `pctx_sized` (shared views): no condition at `POwn` any more (elements and resolved
    referents sized, as before);
  - `pctx_rsized`, class `PctxRSized` (new; views of resolved referents): `POwn` pointees sized
    down to the first `PShr`, `pctx_sized` below it;
  - `view_pctx_acc` takes `pctx_osized K` (its `POwn` case builds the fat guard from the thin
    one, `PMThin`).
  `wp_view_racc`, `wp_vplace_racc_res`, `wp_vplace_racc_res_root` (place_read.v), `wp_view_sacc`,
  `type_share_vplace_res`, `type_share_vplace_res_root` (place_share.v): `PctxSized` →
  `PctxRSized`. `pctx_vsized` is stated with `pctx_rsized` (with `pctx_sized` below a root
  `PShr`). With R10 (b) (fat `view_leaf`) or a later fat `res_node`, `pctx_rsized` would lose its
  `POwn` part and could be merged back into `pctx_sized`.
- Example `get_box_slice` (examples/shr_fat.v): `b[i]` for `b: &Box<[i32]>` with a runtime index;
  the box below the root `&shr` points to a slice (`OwnPtrLty 0 (SliceLty i32t)` in the view),
  the address is `Proj 0 (Load Na1Ord (ptr_mty MKLen) b) +ₗ i * #4`; `share_box_slice_elem`:
  `&( **b)[i]` (the unified `type_share_place_instr`, unchanged).

### `lty_wf` (deliverable 3)

- `lty_wfg` at `OwnPtrLty`: `(wp_root s = true ∨ Sized 𝔄')` → `(wp_root s = true ∨ wp_view s =
  true ∨ Sized 𝔄')`: the pointee of a box in the view of a shared reference may be unsized.
  `pctx_sized_of_wfg` loses its `wp_root s = false` premise; new `pctx_rsized_of_wfg` (needs
  `wp_view s = false`), `lty_wfg_unfold_own_view`. `solve_lty_wf` descends into nested
  disjunctions.
- Not done (recorded): the condition stays at the other non-root positions (owned paths, below
  `&uniq`, in resolved referents). Dropping it there needs fat owned pointers in places
  (`own_node`/`pctx_gown`/`pctx_ptrs` with `ptr_vcell … (syn_pmeta x)`, a fat `POwn` case of
  `vroot_acc`/`pctx_acc`, the fold/unfold lemmas of `own_ty`) and, in resolved referents, a fat
  `view_own`. Then `pctx_osized` and the `POwn` part of `pctx_rsized` disappear.

### Struct tails below a non-root `&shr` (deliverable 2), option (b)

- `wp_pshr_open` is split: `wp_pshr_open_val` (new, phase 1: the access to the stored shared
  reference and its load at the MiniRust type of its referent; it returns the fat pointer value
  `ptr_value y.1 (syn_pmeta y.2)` and the shared view of the referent) and `wp_pshr_open` (same
  statement as before) derived from it with `wp_root_expr` and `wp_pshr_hole`.
- New `shr_tail_expr K2 o e := let: "f" := e in MkTuple [pctx_expr K2 (shr_root_expr 𝔄' "f") +ₗ
  #o; Proj 1 "f"]` and rule `type_share_vplace_shr_tail` (place_fat.v): for `K := pctx_app K1
  (PShr κ K2)` (`K1` a path from the root to the stored `&shr`, `PctxNoShrW K1`, `PctxVRoot K1`;
  `K2` a tail path), program `&ˢ (shr_tail_expr K2 o (Load Na1Ord (ptr_mty (syn_kind 𝔄'))
  (pctx_vexpr K1 p)))`: the stored fat pointer is loaded once, the new fat pointer is the address
  of the tail and its metadata. Premises as `type_share_vplace_pshr_tail` (`pctx_fat K2 true`,
  `syn_kind 𝔅 = MKLen`, `α ⊑ pctx_slft K2 κ`, alive `pctx_alv K slt`); the place does not change.
- `type_share_vplace_pshr_tail` (root) is kept: at the root the metadata is that of the root
  value (`Proj 1 p`, no load); `type_share_vplace_shr_tail` needs a nonempty `K1` (a root
  `PctxVRoot K1`). Merging them would change the program of the root rule (an extra `let`) for
  no gain.
- The read `( *q).data[i]` needs no metadata (the element is sized, the address is `pctx_expr`
  of the path): it falls out of `type_read_place_instr` once the view below the non-root `&shr`
  is changed to a struct with a split slice tail (`type_change_vplace_shr_gen_instr`, M8). The
  example uses a constant index (`( *q).data[1]` under `2 ≤ len`); a runtime index needs the
  change with the index in the context (`type_change_vplace_gen_instr` with `T = +[i ◁ᵥ usize]`,
  as `tctx_vplace_shr_split_path` does at a root `&shr`): no new rule, not done here.
- Lemmas moved from place_proj_rules.v to lpath.v (needed by the new rule): `subst_shr_root_expr`,
  `subst_pctx_expr`, `pctx_expr_closed_gen`.
- Examples (examples/shr_fat.v): `box_shr_tail` (`&( *q).data` for `q: Box<&S>`, the view
  unfolded with `type_unfold_vplace_shr_instr` and changed with `type_change_vplace_shr_instr`);
  `box_shr_tail_index` (`( *q).data[1]`).

### R10 interaction

R10 (b) (`view_leaf` on `vbytes_shr`) is independent of these changes (no change to
`view_leaf`); it would let the view of a resolved box with an unsized pointee be stated, which
together with a fat `view_own` removes the `POwn` part of `pctx_rsized`.

### Build time

Clean `make -j8` (after `make clean`): 1577 s wall (stage 5: 1535 s). `Print Assumptions`
(pcell_borrows.v): `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq` only.

## Outcome: stage 4 (branch `simplify-s4b`, 2026-11-11)

R10 (b): fat view leaves, the cheap gaps, and the structural premise `lty_nblkref` as the only
condition of the giveup rules on the place. No `Admitted`, no new axioms.

### Fat view leaves (`view_leaf`, typing/ltype.v)

- `view_leaf` is stated with the value-dependent byte guards and the root-byte inheritances, as
  the leaves at a fat position (`rleaf_owned_s`): an unblocked leaf `vbytes_shr κ (g+1) ty l x`
  (was `bytes_shr`); a blocked leaf `⌜ty_vvalid ty l (place_rfn_wit lr)⌝ ∗ &{κ} (rblk_owned …)`
  (was `⌜ptr_valid_range l (ty_bsize ty)⌝ ∗ &{κ} (blocked_owned …)`); a shared-blocked leaf
  `vbytes_shr (κ ⊓ α)` and `&{κ} ([†α] ={lazyB}=∗ rofty_owned …)` (was `bytes_shr`,
  `ofty_owned`). For sized types these are the old ones (`vbytes_grd_sized`,
  `rleaf_owned_s_sized`).
- The readers change by rewrites only, no statement change: `lty_rleaf_shared`
  (place_res_ops.v) needs no sizedness any more (the guard is already that of `shr_view`);
  `wp_view_racc` and the shared-reference readers (place_read.v, place_share.v) drop their
  `vbytes_grd_sized`/`shr_view_sized` rewrites; `unblock_tctx_oplace_res(_shr)`
  (place_res_ops.v) fire the root-byte inheritance (`rblk_owned_fire`, `rblk_owned_intro`, new,
  local) and share the restored leaf with `leaf_share_vview` (new: from `rbytes`, at
  `ty_vvalid`; `leaf_share_view` is derived from it). These unblocking lemmas now also hold for
  an unsized leaf (e.g. the tail leaf of a nested referent), with the metadata of the new value
  from the root bytes (`rfbytes_rbytes_pmeta`).

### Views of referents from well-formedness (typing/place_res_view.v)

- `lty_vok`, `ltys_tvok`, `lty_nslice` and their lemmas are deleted. The views are produced
  for the places well-formed inside a referent (`wpos_in s`: `wp_view s = false`, `wp_uk s ≠
  UNone`; `wpos_uref` is the root of a referent) with no nested unique borrow of a
  (shared-)blocked whole referent (`lty_nblkin`, ltype.v):
  `lty_share_view : lty_is_cpd lt → lty_wfg wpos_uref lt → lty_nblkin lt = true →
  share_view_fstmt lt` (was `lty_vok lt → share_view_stmt lt`), proven with
  `lty_share_view_gen` (mutual: the views at positions that are not the root of a referent,
  `share_view_stmt`, and the views at the fat root, `share_view_fstmt`, new: from
  `ltype_vown true` at `ty_vvalid`); `lty_view_guard_proph : wpos_in s → lty_wfg s lt → …` (was
  `lty_vok lt → …`).
- G1: `share_view_uniq_leaf` loses `Sized 𝔄` (the sharing of `&uniq{κ'} ty` is metadata-aware
  already; the view leaf is now fat).
- G3: `share_view_uniq_cpd : lty_is_cpd lt → lty_uok URoot lt → lty_pmok lt → share_view_fstmt
  lt → share_view_stmt (UniqLty lt κ')` (was `lty_is_cpd0 lt → lty_uok UIn lt →
  share_view_stmt lt → …`): the nested referent is unfolded at its fat node
  (`ltype_own_uniq_cpd`, `cpd_contents_eager_fat`), as the root `uniq_res_cpd`.
- G4: `share_view_ftstruct` (new): a struct with a slice tail at the fat root of a referent,
  its tail at a fat position (a leaf there holds the root bytes of the tail), at
  `tstruct_tail_vbound`.
- G5: `share_view_asslice` loses `n ≠ 0`: an empty array has an empty slice place, whose view
  needs no lifetime inclusion and no step (`share_view_sshape_nil`); likewise in
  `lty_view_guard_proph` (`lty_rfn_sshape_nil`).
- **Doc claim corrected** (stage-4 status, last row of the gap table): a `ShrLty` in `Uniq` mode
  is *not* `False`: it is the leaf of `shr_ty κ'' (lty_fold lt')` with the variants of its
  referent (ltype.v, `ShrLty` case of `ltype_own_gcp`, `leaf_own c k`). No design question: a
  nested `UniqLty (ShrLty lt' κ'') κ'` is viewed as a nested leaf, `share_view_uniq_shr` (new,
  derived from `share_view_uniq_leaf`, the variants taken out of the borrow in parallel,
  `uniq_node_sep_pure`), and a root `UniqLty (ShrLty …) κ` is given up as a leaf.

### Statement changes (premises before → after)

| rule | before | after |
|---|---|---|
| `type_giveup_vplace_uniq_instr` | `lctx_lft_alive E L κ`, `lctx_lft_alive E L (lty_sbl lt)`, `lty_is_cpd lt`, `lty_vok lt` | `lctx_lft_alive E L κ`, `lctx_lft_alive E L (lty_sbl lt)`, `lty_nblkref lt = true` |
| `tctx_drop_vplace_uniq` | `lctx_lft_alive E L κ`, `lty_is_cpd lt`, `lty_blk_plain lt` | `lctx_lft_alive E L κ`, `lty_nblkref lt = true`, `lty_blk_plain lt` |
| `type_borrow_proj_root_instr`, `type_borrow_proj_instr` | … `lty_is_cpd (pctx_plug K' (Blocked ty α))`, `lty_vok (pctx_plug K' (Blocked ty α))` | … `lty_nblkref (pctx_plug K' (Blocked ty α)) = true` |
| `lty_res_uniq_cpd`, `vroot_res_uniq_cpd` | `lty_is_cpd lt`, `lty_vok lt` | `lty_is_cpd lt`, `lty_nblkin lt = true` |
| `lty_res_uniq_leaf` | `Sized 𝔄` | — |

- `lty_nblkref lt := negb (lty_blkleafb lt) && lty_nblkin lt` (ltype.v; booleans, `done` at the
  uses): no `Blocked`/`ShrBlocked` leaf is the whole referent of `UniqLty lt κ` or of a unique
  borrow inside `lt` (G2, G7). The giveup rule now applies to every referent but these: leaves of
  any type (G6, by `resolve_uniq_body`, `uniq_res_leaf`, new; `uniq_nval_res_leaf` loses
  `Sized`), `ShrLty` referents, compound referents whatever their nested unique borrows (G1, G3),
  slice tails (G4) and empty arrays (G5) (`uniq_res_cpd : … lty_is_cpd lt → lty_wfg wpos_uref
  lt → lty_nblkin lt = true → …`, was `lty_is_cpd lt → lty_vok lt`). The well-formedness comes
  from the place (`lty_wf (UniqLty lt κ)`).
- `tctx_drop_vplace_uniq` (R8, kept): a leaf referent of a prophecy-independent type is now
  also dropped without a step (its borrow is reserved at no variable,
  `proph_idx_bor_gen_reserve`, then pre-resolved as for a compound referent).
- The `pctx_res` instances: the records `lty_res` and `vroot_res` give their update the
  well-formedness of the place (`lty_res_upd : ∀ … s, wp_view s = false → lty_wfg s lt → …`,
  `vroot_res_upd : ∀ …, lty_wf lt → …`; `type_resolve_place_instr` supplies them, its statement
  is unchanged), so that `lty_vok` is replaced by `lty_nblkin` alone. `lty_is_cpd` stays in the
  compound instances: the leaf instances (`lty_res_uniq_leaf`, `vroot_res_uniq_leaf`) are
  separate, with their transformer at `vπ` of the current value.

### Deleted

- place_res_view.v: `lty_nslice`, `lty_vok`, `ltys_tvok`, `lty_vok_tstruct`, `ltys_tvok_inv`,
  `lty_vok_fields`, `lty_vok_uok_gen`, `lty_vok_simple`, `ltys_tvok_troot`, `ltys_tvok_lpmok`,
  `lty_vok_cpd`, `ltys_tvok_lfatb`, `lty_vok_cpd_fatb`.
- place_res_rslv.v: `lty_vok_pmok`, `ty_vvalid_slice_sized`; `lty_vsize_cpd` moved to
  place_res_view.v.
- ltype.v: `lty_is_cpd0`, `ltype_own_cp_uniq_cpd0`, `cpd_contents_eager_leaf`,
  `lty_uok_uin_sized` (unused). `lty_is_cpd` itself is kept (used by the compound lemmas and
  instances, slice_uniq_place.v, pctx_acc.v).

### Gaps

Closed: G1, G3, G4, G5, G6 (sized and unsized), and the `ShrLty` referents. Excluded by the
premise `lty_nblkref` (semantic, as Rust): G2, G7.

### Examples

- examples/uniq_giveup.v (new): `give_nested_type` (`w: &mut &mut [i32]` with `*w` unfolded,
  the inner referent the leaf `OfTy [i32]`: G1); `set_nested_type` (`( **w)[i] = v` with `**w`
  the slice place split at `i`, then `w` given up with its nested referent unfolded: G3).
- examples/tstruct_uniq.v: `set_len_give_type` (`s: &mut S` unfolded into its fields with the
  tail the leaf `OfTy [i32]`, `s.len` written, `s` given up: G4).
- Not done: a separate example for `( **w)[i]` reborrowed and then `w` given up (the blocked
  element is a leaf below the nested referent, the same rule as `set_nested_type`; the root
  case is in examples/place_proj.v, `type_borrow_proj_instr`).

### Not done

- The optional fat `view_own` (`pctx_rsized` keeps its `POwn` part): the views of resolved boxes
  still use thin pointer guards; it did not fall out of the `view_leaf` change (the `POwn` step
  of `view_pctx_acc`, `pctx_vosized`, the `res_node` views are unaffected).


### Build time

Clean `make -j8` (after `make clean`): 1582 s wall (stage 3: 1577 s). `Print Assumptions`
(pcell_borrows.v): `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq` only.

## Outcome: fat box nodes (item 4 of 2026-11-11, branch `fat-box-nodes`)

`Box<[T]>` and `Box<S>` (S with a slice tail) stored in a place (a field, an element, the
pointee of a box) are fat pointer nodes, as item 3 (§14 of layout-meta-and-slices.md) did for
`&uniq`/`&shr` (decision U8 reversed by the user). No `Admitted`, no new axioms.

### The node and the access layer

- `own_node m n child` (ltype.v; the parameter `sz` is gone): `ptr_vcell l l' (prfn_pmeta r')`
  (the cell of the pointer at the metadata of the pointee), `⌜oroot_ok l' (prfn_wit r')⌝`,
  `⌜d ≠ 0⌝`, `▷^m oroot_fr n (prfn_wit r') l'` (the facts and the block of the root owned
  pointer, now also those of every box) and the pointee **at a fat position**: the interpretation
  of `OwnPtrLty n lt` passes the flag `true` to `lt` (`ltype_own_gcp c true lt (Owned (m+1))`, also in
  `Uniq` mode). `own_nval` likewise; `lty_vown (OwnPtrLty n lt)` is at the value
  `ptr_value l' (prfn_pmeta r')` with its pointee at `ltype_vown true`.
- `oroot_ok`, `oroot_blk`, `oroot_fr` and their lemmas moved from pctx_acc.v to ltype.v, with
  `syn_vbsize`, `syn_vsized`, `ty_vvalid_vbsize`, `ty_vvalid_vsized`, `ty_vvalid_intro_vbsize`
  (from lpath.v). `oroot_ok` gains the conjunct `syn_vsized 𝔄` in its unsized disjunct (so that
  `oroot_ok_ty_vvalid : oroot_ok l x → ty_vvalid ty l x`, needed by the views); every
  introduction has it (`ty_vvalid_vsized`). New metadata forms `syn_msize`, `oroot_okm`
  (also records `pm_kind pm = syn_kind 𝔄`), `oroot_frm` with `oroot_ok_m`, `oroot_fr_m`,
  `oroot_okm_sized`, `oroot_frm_sized`.
- `pctx_gown` (lpath.v), `POwn n' K`: the cell `ptr_vcell l x.1 (pctx_rpmeta K x.2 pm)`,
  `oroot_okm`, `oroot_frm` at that metadata, and the rest at `pctx_gown true K` (the parameter `n`
  of `pctx_gown` is now unused by every case; kept, to avoid touching ~30 call sites).
- `pctx_hfat (POwn _ K) v = pctx_hfat K true` (was `pctx_hfat K false`); `ltype_own_gplug` and
  `ltype_own_plug` give the hole at `pctx_hfat K v` (were `pctx_fat K v` and `false`): below a
  box the hole is at a fat position. `pctx_fat` keeps its meaning (a tail path of the root).
- `pctx_ptrs` (pctx_acc.v), `POwn`: the fat cell at `syn_pmeta x.2` and the validity at
  `syn_vbsize x.2` (as `PShr`). `pctx_acc_own` takes `pctx_swf K`, `pctx_tpmok K` and the
  access at flag `true`.
- `pctx_expr` already loaded boxes with `ptr_load_expr` (stage 3); the thin forms
  `pctx_oexpr`, `pctx_ofexpr`, `pctx_expr_oexpr`, `pctx_fexpr_ofexpr` and the condition
  `pctx_osized`/`pctx_vosized` (+ `pctx_osized_app`, `pctx_rsized_osized_noshr`,
  `pctx_osized_of_wfg`, `pctx_vosized_of_wf`, `pctx_osized_of_wf_own`, the `done` hints) are
  deleted. `wp_pctx_expr(_mask)`, `wp_pctx_ptrs`, `wp_pctx_fptrs`, `wp_pctx_vptrs`,
  `wp_pctx_vfptrs`, `view_pctx_acc` lose the premise. New `wp_root_pm`, `wp_ptr_load_pm` (the
  pm forms; `wp_root_expr`, `wp_ptr_load_expr`, `wp_ptr_vload` moved to lpath.v).
- Views: `view_own κ child` (no `sz`) holds `∃ pm, ⌜pm_kind pm = syn_kind 𝔅⌝ ∗ ptr_vgrd …`
  (as `view_uniq`). **`pctx_rsized` is merged into `pctx_sized`** (its `POwn` part is gone):
  `pctx_rsized`, `PctxRSized` and its instances, `pctx_rsized_sized`, `pctx_rsized_app(_noshrw)`,
  `pctx_rsized_of_wfg`, `pctx_vsized`, `pctx_vsized_of_wf` are deleted; `wp_view_racc`,
  `wp_vplace_racc_res(_root)`, `wp_view_sacc`, `type_share_vplace_res(_root)` take `PctxSized`.
  `share_view_own : lty_pmok lt → share_view_fstmt lt → share_view_stmt (OwnPtrLty n lt)` (was
  `share_view_stmt lt → …`); new `share_view_fshr`, `wpos_in_own`.
- Fold-back below unique borrows: `lty_uok (OwnPtrLty _ lt) = lty_uok (uk_own k) lt` (new
  `uk_own k := URoot` below a borrow: the pointee of a box is foldable like the referent of a
  borrow); `pctx_gukpos`, `pctx_gpos` likewise. `fat_bytes_unblock` is stated at any mode `m`
  and at `fat_meta` (new: `cpd_meta` with the alignment only for an unsized node; `cpd_fat_meta`,
  `oroot_fat_meta`); new `fat_bytes_unblock_fold_m`.
- Memory of places (place_resolve.v): `lty_omem (OwnPtrLty n lt)` is `∃ l' pm, ptr_vcell l l' pm
  ∗ ⌜pm_kind pm = syn_kind 𝔄⌝ ∗ if own_freeb n lt then ⌜syn_sized 𝔄⌝ ∗ … else True`; new
  `ptr_vcell_mem_bytes_at_thin_ptr`, `ptr_vcell_mem_cell_at_thin_ptr`. `lty_resolve_own`, `lty_rslv_own`,
  `lty_res_own` resolve a freed pointee at the static interpretation and a kept one at the fat
  one (`lty_fresolve`).
- Strong writes: `pctx_own_reset(0)` take `syn_sized 𝔅 → syn_sized 𝔅' →` (new
  `pctx_rpmeta_reset`); `wp_vplace_wacc_own` gets the sizedness of a nested fat hole from the
  new `pctx_own_hfat_kind`. `pctx_own_valid(_gen)` take `pm = syn_pmeta (pctx_get K x)`.
- Dead code deleted: the `imp_unblockable` section of ltype.v (unused since the explicit
  unblocking rules).

### Well-formedness

`lty_wfg (OwnPtrLty _ lt) = lty_wfg (wpos_child s (uk_own (wp_uk s))) lt`: the nested-box
`Sized` premise (`wp_root s = true ∨ wp_view s = true ∨ Sized 𝔄'`) is dropped.
`lty_wfg_unfold_own` loses `Sized 𝔄`; `lty_wfg_unfold_own_view` is deleted (subsumed).

### Statement changes of rules (premises before → after)

| rule | before | after |
|---|---|---|
| `tctx_oplace_change_hole` | hole conversion at `ltype_vown (pctx_fat K true)` | at `ltype_vown (pctx_hfat K true)` |
| `tctx_oplace_change_fhole` | … `(pctx_fat K true = true → pm_valid …)` | `(pctx_hfat K true = true → pm_valid …)` (new `pctx_own_hfat_pm`) |
| `tctx_unfold_oplace_tstruct`, `tctx_fold_oplace_tstruct`, `tctx_oplace_tstruct_tail_to_slice`, `tctx_oplace_tstruct_slice_to_tail` | `pctx_fat K true = true` | `pctx_hfat K true = true` (weaker: also the pointee of a nested box) |
| `tctx_unfold_oplace_own`, `type_unfold_oplace_own_instr`, `vplace_conv_own_unfold`, `ownptr_ofty_unfold_own(1)`, `ownptr_ofty_unfold` | `Sized 𝔅` | `syn_sized 𝔅 ∨ syn_kind 𝔅 = MKLen` |

New rules (slice_own_place.v): `tctx_oplace_own_slice_unfold` / `tctx_oplace_own_slice_fold`:
`p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy (slice_ty ty)))` ⇄
`p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (SliceLty ty))` (`Sized 𝔄`, `PctxOwnedPath K`, any depth;
by `ownptr_slice_own`, which takes the length and the alignment of the slice from the node).
A nested `Box<S>` uses the generalized tstruct rules at `pctx_hfat`.

### Examples (examples/box_fat_nodes.v, new)

- `set_b_type`: `s.b[i] = v` for `s: Box<S2>`, `struct S2 { a: i32, b: Box<[i32]> }`: the field
  unfolded (`tctx_unfold_oplace_own`), its slice place, split at `i` and `1` by the generic
  `type_vplace_slice_*` rules, written by `type_write_place_instr` at
  `Proj 0 (!{fat} (s +ₗ 8)) +ₗ i * 4`, folded back.
- `get_ij_type`: `x[i][j]` for `x: Box<[Box<[i32]>]>` (the outer slice place of the root box
  split at `i`; the element box unfolded into its node and its slice place, split at `j`; read by
  `type_read_place_instr` at `Proj 0 (!{fat} (Proj 0 x +ₗ i * 16)) +ₗ j * 4`).
- `get_kdata_type`: `( *v)[k].data[i]` for `v: Box<[Box<S>]>`, `struct S { len: usize, data: [i32] }`
  (the element box unfolded, its pointee unfolded into its fields by `tctx_unfold_oplace_tstruct`
  at the fat pointee of the nested box, the tail made a slice place, split at `i`, read).

### Build time

Clean `make -j6` (after `make clean`, merged with `memory-model` at `c173797`): 1619 s wall
(stage 4: 1582 s at `-j8`). `Print Assumptions` unchanged (`functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq` only).

### Deviations

1. **Freeing**: a nested box of a slice is freed as a value (fold the node back with
   `tctx_fold_oplace_own`, move the box out, `type_delete_own_slice_instr`); the generic
   `drop_boxes` of `type_resolve_place_instr` frees only nested boxes of sized pointees
   (`own_freeb`, as before), a box of a slice inside a resolved place is leaked. Borrowing,
   sharing, reading, writing and moving the elements go through the generic rules at the fat
   node (no new rule); the examples show read and write.
2. **`(*v)[k].data[i]` with a box** `v: Box<[Box<S>]>` (owned); below a unique borrow the same
   unfoldings would need `vplace_conv` instances of `ownptr_slice_own` and of the tstruct
   conversions at a nested box in `Uniq` mode (the fold-back below a borrow is in place: `uk_own`,
   `fat_bytes_unblock` at any mode): not done.
3. The unused parameter `n` of `pctx_gown` is kept (removing it touches every call site).
4. `oroot_ok` gains the conjunct `syn_vsized 𝔄` (unsized disjunct), a definition change of a
   rule-mentioned definition; every use is unchanged.

## Status of items 7 and 12 (2026-11-11; done 2026-11-12, see "Outcome: items 7 and 12" below)

Item 4 took the session; items 7 (fold `type_share_vplace_pshr_tail`, `type_share/borrow_oplace_root_instr`
and `type_share/borrow_oplace_fat_instr` into the generic rules) and 12 (the projection rules
`&mut b.data[i]`/`&b.data[i]` at a box root) are not started (no branch `fold-root-rules`).
Notes for them, after item 4:
- `pctx_bok` (place_puniq.v) admits a sized hole, a hole below a unique borrow (`pctx_uend`), or a
  hole with a length on a nonempty tail path below the root pointer (`pctx_vftail`). The two owned
  cases to add are the whole pointee of the root box (`K = POwn n PHole`: program the root pointer
  itself, which `pctx_vfexpr`/`pctx_bexpr` already give for a hole at `pctx_holeb`) and, now that
  boxes in places are fat nodes, the fat pointee of a nested box and tail paths below it
  (`pctx_hfat`, program the loaded fat pointer, `pctx_vfexpr`/`pctx_fexpr`). The proof cases are
  those of `type_borrow_oplace_root_instr`/`type_borrow_oplace_fat_instr` (root bytes of the leaf
  at a fat position: `rofty_owned_share`, `shr_bor_own_vintro`, the V5b body), run at the hole of
  `pctx_gacc` with `pctx_hfat K v = true`.
- `pctx_sok` is `syn_sized 𝔅 || pctx_noshr K && pctx_bok K`; the root `&shr` tail rule
  (`type_share_vplace_pshr_tail`, metadata `Proj 1 p`) differs from `type_share_vplace_shr_tail`
  only in the program (no load): with `K1 = PHole` the latter's program would be
  `let: "f" := p in …`, so the fold changes the program of the root case by a `let` (no design
  question; user fact: the number of steps is irrelevant).

## Outcome: items 7 and 12 (branch `fold-root-rules`, 2026-11-12)

The root-specific borrow and share rules are folded into the generic ones; no `Admitted`, no
new axioms (`Print Assumptions` unchanged: `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`).

### Holes on a tail path below the last pointer step (`pctx_ltail`, place_puniq.v)

`pctx_ltail K`: the hole is on a tail path (`pctx_fat _ true`, possibly empty) below the last
pointer step of `K`, which is an owned pointer (the whole pointee included), or a unique borrow
with a nonempty tail path (its whole referent is in `Uniq` mode, the `pctx_uend` case), at any
depth. It replaces `pctx_vftail` (a nonempty tail path below the *root* pointer) in `pctx_bok`
(and so in `pctx_sok`):

    pctx_bok K := syn_sized 𝔅 || is_Some (pctx_uend K) || syn_kind 𝔅 = MKLen && pctx_ltail K

New cases: the whole pointee of the root box (`POwn n PHole`, `&*b`, `&mut *b`), the whole
pointee of a nested box (`&mut *s.b`, `&*x[i]`) and the tails of structs below it
(`&mut s.b.data`), and the nonempty tail paths below a nested unique borrow. At such a hole the
leaf is at a fat position in `Owned` mode (`pctx_ltail_vfat`, `pctx_ltail_uend`), and its metadata
and range are valid (`pctx_ptrs_ltail_valid`, `pctx_vptrs_ltail_valid`: the cell of the last
pointer, `ptr_vcell_valid`, and the root's `oroot_ok` for the root cases).

The program is the pointer to the hole, `pctx_bexpr K p = pctx_vfexpr K p` (unchanged
definition of `pctx_vfexpr`): the root pointer `p` for `POwn n PHole`, `MkTuple
[pctx_vexpr K p; Proj 1 p]` for a nonempty tail path below the root pointer (as before), and
`pctx_fexpr` below it. **`pctx_fexpr` (lpath.v) changed** at `POwn` and `PUniq`: the whole
pointee of a nested box is the loaded pointer (`Load Na1Ord (ptr_mty (syn_kind 𝔄')) e`, as at a
unique borrow), and a nonempty tail path below a nested box or unique borrow is
`ptr_tail_expr K e = let: "f" := Load … e in MkTuple [pctx_expr K (shr_root_expr 𝔄' "f"); Proj 1 "f"]`
(the pointer loaded once: the address of the hole and the metadata of the loaded pointer, as
`shr_tail_expr`). The old meaning (the whole referent of the last unique borrow, `pctx_uend`) is
unchanged: those contexts never end in an owned pointer or a tail path below a pointer.
New lemmas `wp_ptr_tail_expr`, `wp_pctx_lfptrs`, `wp_pctx_vlfptrs`.

### Statement changes (premises before → after)

| rule | before | after |
|---|---|---|
| `type_borrow_vplace_fat_instr` | `pctx_vtail K = true`; program `&ᵘ (MkTuple [pctx_vexpr K p; Proj 1 p])` | `pctx_ltail K = true`; program `&ᵘ (pctx_vfexpr K p)` |
| `type_share_vplace_fat_instr`, `type_share_vplace_fat_shrblk` | the same | the same |
| `type_borrow_place_instr`, `type_share_place_instr` (and every rule taking `pctx_bok`/`pctx_sok`: `type_borrow/share_proj(_unfolded)_instr`, `type_borrow_proj_root_instr`, `type_read_proj_shr_instr`) | `pctx_bok` with `pctx_vftail` | with `pctx_ltail` (weaker: more holes) |
| `type_share_vplace_shr_tail` | `PctxVRoot K1`; program `shr_tail_expr K2 o (Load … (pctx_vexpr K1 p))` | `PctxVRoot (pctx_app K1 (PShr κ K2))` (so `K1 = PHole` too, the root shared reference); program `shr_tail_expr K2 o (shr_tail_ptr K1 p)`, `shr_tail_ptr K1 p = if pctx_holeb K1 then p else Load … (pctx_vexpr K1 p)` |
| `pctx_ltail_vfat` (new) | | `PctxVRoot K` |

### Deleted

`type_borrow_oplace_root_instr`, `type_share_oplace_root_instr` (place_root.v; now the generic
rules at `POwn n PHole`), `type_borrow_oplace_fat_instr`, `type_share_oplace_fat_instr`
(place_fat.v; the generic rules at `POwn n K`), `type_share_vplace_pshr_tail` (folded into
`type_share_vplace_shr_tail` at `K1 = PHole`; its proof is the local
`type_share_vplace_shr_tail_root`, the root reference is now bound by the `let` of
`shr_tail_expr`), `pctx_vftail` and its lemmas, `pctx_vtail` and its lemmas (unused).
`rofty_owned_share` and `shr_bor_own_vintro` stay in place_root.v (used by the fat cases).

### Users ported

`box_slice_whole.v` (`&mut *b`: `type_borrow_place_instr` at `POwn 0 PHole`), `slice.v` (`&*b`:
`type_share_place_instr`), `tstruct_fat.v` (`&mut b.data`, `&b.data`: the generic rules at
`POwn 0 Kdat`; `tail_shr`: the program gets the `let`, `type_share_vplace_shr_tail` at
`K1 = PHole`), `shr_fat.v` (unchanged program, by computation of `shr_tail_ptr`).

### Examples

- Item 12 (tstruct_proj.v): `borrow_box_tail_index` (`&mut b.data[i]` for `b: Box<S>`, blocking
  the whole pointee: `type_borrow_proj_instr` at `POwn 0 PHole`, the root reborrow of item 7,
  then `pu_tindex_uniq`), `borrow_box_tail_index_u` (in place: `type_borrow_proj_unfolded_instr`,
  `pu_tindex_own`), `share_box_tail_index` (`&b.data[i]`: `type_share_proj_instr`), and
  `share_box_tail_index_u` (`type_share_proj_unfolded_instr`).
- Nested boxes (box_fat_nodes.v): `borrow_nested_whole`/`share_nested_whole` (`&mut *s.b`,
  `&*s.b` for `s: Box<S2>`, `b: Box<[i32]>`: the loaded fat pointer), `borrow_nested_tail`/
  `share_nested_tail` (`&mut s.b.data`, `&s.b.data` for `b: Box<S>`: `ptr_tail_expr`), and,
  item-4 leftover (c), `borrow_nested_elem`/`share_nested_elem` (`&mut s.b[i]`, `&s.b[i]`).

### Item-4 leftovers

- (c) done for borrow and share (above); a move of an element of a nested `Box<[T]>` is not shown
  (the elements of the examples are `i32`, `Copy`; the move goes through the generic
  `type_memcpy_move_place_instr`/move rules at the same place, no new rule).
- (a) `drop_boxes` freeing nested boxes of slices: not done (still leaked by
  `type_resolve_place_instr`; freeing as a value as before, deviation 1 of item 4). It needs the
  size of the pointee from the loaded metadata in `drop_boxes` and in `own_freeb`/`lty_omem`, a
  library change of its own.
- (b) `vplace_conv` instances of `ownptr_slice_own` and of the tstruct conversions at a nested box
  in `Uniq` mode (`( *v)[k].data[i]` for `v: &mut [Box<S>]`): not done. The borrows of item 7
  are stated for the whole pointee of such a nested box below a unique borrow too (and for the
  tails below it: `pctx_ltail` is not restricted to owned roots), but without these conversions
  no example reaches that place.

### Deviations

1. `pctx_ltail` also admits the nonempty tail paths below a *nested* unique borrow (`&mut
   ( *b).data` for `b: Box<&mut S>`): the proof is the same (the hole is at a fat position in
   `Owned` mode, the metadata of the loaded pointer); it was not asked for but costs nothing.
   No example of that case.
2. The root case of `type_share_vplace_shr_tail` binds the root shared reference by the `let` of
   `shr_tail_expr` (as planned: a `let` more in the program of `tail_shr`, tstruct_fat.v).
   The rule takes `PctxVRoot (pctx_app K1 (PShr κ K2))` instead of `PctxVRoot K1`; its proof
   dispatches on `pctx_holeb K1` (`K1 = PHole` by an equality of the hole and root types, no
   new axiom).
3. A nonempty tail path below the root pointer keeps its program `MkTuple [pctx_vexpr K p;
   Proj 1 p]` (the root `p` is a path, evaluated twice); below a loaded pointer the pointer is
   loaded once (`ptr_tail_expr`).
4. The unfolded form `borrow_box_tail_index_u` states the place with the head fields as
   `hmap (λ _ ty, OfTy ty) +[usizet]` (`Kdiu`, the form `pu_tindex_own` builds; `+[OfTy usizet]`
   is convertible but not unifiable with an unknown `hmap` argument).

### Build time

Clean `make -j8` (after `make clean`): 1568 s wall (item 4: 1619 s at `-j6`).
Merged into `memory-model` as `00f5f24`; `design_docs/interface.md` regenerated after the merge
(the five deleted rules, `pctx_vftail` gone; `pctx_ltail`, `ptr_tail_expr`, `shr_tail_ptr` new;
the descriptions of the generic share/borrow rules, `pctx_vfexpr`, `pctx_bok`,
`type_share_vplace_shr_tail` updated; the rest line numbers).


## Outcome: items 5 and 13 of 2026-11-11 (branches `share-place-sok`, `shr-rindex`, 2026-11-12)

No `Admitted`, no new axioms (`Print Assumptions` unchanged: `functional_extensionality_dep`,
`Eqdep.Eq_rect_eq.eq_rect_eq`).

### Item 5: the side conditions of `type_share_place_instr`

Audit of the premises (`PctxVRoot K`, `pctx_sok K`, `pctx_sleaf E L K α lt ty lt'`,
`α ⊑ pctx_blft K`, alive `pctx_alv K lt`):

- `PctxVRoot K`: structural (a place rooted at a value is accessed through its root pointer; at
  `K = PHole` or a field step at the root there is no memory to point to), not derivable from
  `lty_wf` (which allows any root type). Kept (§2.14; instances found by type classes).
- `pctx_sleaf`, `α ⊑ pctx_blft K`, alive `pctx_alv K lt`: semantic (§2.9). Kept.
- `pctx_sok K` (was `syn_sized 𝔅 || pctx_noshr K && pctx_bok K`) is **weakened** (more holes):

      pctx_sok K := syn_sized 𝔅 || pctx_noshr K && pctx_bok K ||
                    syn_kind 𝔅 = MKLen && pctx_stail K

  `pctx_stail K` (new, place_fat.v): the hole is on a tail path (`pctx_fat _ true`, possibly
  empty) below the *first* shared reference of `K`, which is below no resolved unique borrow:
  `K = K1 · PShr κ K2` (`pctx_stail_split`, `pctx_noshr K1`, `pctx_fat K2 true`). Its new
  holes: the whole referent of a shared reference, root or stored in a place (`&*r`,
  `&( *r)[..]` for `r: &[T]`; the M3 remainder for the whole slice), and every tail path below
  it (`&s.data`, `&( *q).data`, and deeper tails). The remaining exclusions are genuine: an
  unsized hole in a well-formed place is either on a tail path below a pointer step, or a part
  of a slice place (a sub-slice, `&x[a..b]`, needs a new program: the address and the computed
  length), or below a second pointer step inside a view (`&**r` for `r: &Box<[T]>` or
  `r: &&[T]`: the last pointer of the view would have to be loaded fat from its guard,
  `ptr_vgrd`, with `shr_pctx_view` returning the full `shr_view` of its pointee instead of the
  lossy `node_view` of a slice), or in a view of a resolved unique borrow (`view_own` is thin).
  None is derivable from `lty_wf`; they are new capabilities (not done, recorded below).
- The `pctx_noshr K &&` part of the second disjunct stays: below a shared reference a hole of
  `pctx_bok` (the whole referent of a unique borrow, or a tail below an owned pointer, inside a
  view) is the "second pointer step in a view" case above.

The program is unchanged in form, `&ˢ (pctx_bexpr K p)`; for the new holes `pctx_vfexpr K p` is
the root reference `p` (`K = PShr κ PHole`), `MkTuple [pctx_vexpr K p; Proj 1 p]` (a nonempty
tail path below the root reference, as before item 7), the stored reference loaded
(`Load Na1Ord (ptr_mty MKLen) (pctx_vexpr K1 p)`) or `ptr_tail_expr K2 (pctx_vexpr K1 p)` (the
stored reference loaded once, the address of the tail and its metadata). For this,
**`pctx_fexpr` (lpath.v) treats `PShr` as `POwn`/`PUniq`**: `if pctx_holeb K then Load … else
if pctx_fat K true then ptr_tail_expr K e else …` (the old `PShr` case had no tail branch; no
existing user reached it: `wp_pctx_fptrs` gets one `rewrite` in its `PShr` case).

`type_share_vplace_shr_tail` (the internal case of the unified rule, still public) is
generalized from "the tail field of a struct at a tail path `K2`" to "any leaf on a tail path
`K2`" (the old form is the instance `K2 · GPField L true lb PHole +[]`):

| rule | before | after |
|---|---|---|
| `type_share_vplace_shr_tail` | `K2: pctx (gstructₛ H true (𝔄lb ++ [𝔅])) 𝔄'`, hole `GStructLty H true (lb h++ +[lt])`, program `&ˢ (shr_tail_expr K2 o (shr_tail_ptr K1 p))`, result at `pctx_vloc K … +ₗ o`, `plast (pctx_get K x.1)` | `K2: pctx 𝔅 𝔄'` any tail path (`pctx_fat K2 true`), hole any `lt: lty 𝔅` (`syn_kind 𝔅 = MKLen`), program `&ˢ (pctx_vfexpr K p)`, result at `pctx_vloc K (lty_size lt) x.1`, `pctx_get K x.1` |
| `type_share_place_instr` | `pctx_sok` (sized, or `noshr ∧ bok`) | `pctx_sok` with the `pctx_stail` disjunct (weaker) |
| `type_share_proj_instr` | `Sized 𝔅`; program `let: "w" := &ˢ (pctx_bexpr K p) in &ˢ (pctx_vexpr (PShr α K') "w")` | `pctx_sok (PShr α K')` (an unsized `ty` on a tail path of the view, e.g. `[PjField 1]` to the slice tail); program `… &ˢ (pctx_bexpr (PShr α K') "w")` (the same for a sized `ty`, by computation) |

New lemmas (place_fat.v): `pctx_stail`, `pctx_stail_split`, `pctx_fat_slft`, `shr_view_fat`
(the shared view of a hole on a tail path, from that of the root: `vbytes_grd_tstruct_tfield`
per step), `wp_pctx_expr_fat`, `wp_ptr_tail_val` (`ptr_tail_expr` from a loaded value),
`wp_shr_fexpr_fat`, `wp_shr_vfexpr_fat`, `pctx_fexpr_app_shr`, `pctx_vfexpr_app_shr`;
`subst_share_bexpr` (place_proj_rules.v). Deleted: `shr_tail_expr`, `shr_tail_ptr`,
`subst_share_vexpr` (unused). `pctx_sized_fat` and `vroot_own_shr_val` moved within place_fat.v.

`type_borrow_place_instr` (same audit): `PctxNoShr K` is structural (no mutable borrow below a
shared reference), `PctxVRoot K` as above, `pctx_bok K` excludes only a genuine case (below no
shared reference the only unsized holes off a tail path below a pointer step are the parts of
slice places, the sub-slices), lifetimes semantic. Nothing to remove.

Users ported: tstruct_fat.v `tail_shr` (`&s.data` for `s: &S`: back to the program
`&ˢ (MkTuple [Proj 0 "s" +ₗ #S_data_offset; Proj 1 "s"])`, the `let` of item 7 is gone, by
`type_share_place_instr`), shr_fat.v `box_shr_tail` (`type_share_place_instr`, same program),
place_proj.v, tstruct_proj.v, uniq_shr_blocked.v (`type_share_proj_instr`: the `Sized` argument
becomes `done`). New examples (shr_fat.v): `box_shr_whole` (`&**q` for `q: Box<&[i32]>`:
`&ˢ (Load Na1Ord (ptr_mty MKLen) q)`), `shr_whole` (`&*r` for `r: &[i32]`: `&ˢ r`).

### Item 13: `( *q).data[i]` at a runtime index below a stored `&shr`

Examples only (shr_fat.v), no new rule: `box_shr_tail_split` changes the view of the referent of
`q: Box<&S>` to the struct with its tail split at the runtime index `i` and `1` by the general
view change with the index in the context (`type_change_vplace_gen_instr` at `POwn 16 PHole`,
`T = +[i ◁ᵥ usize]` consumed, conversion `vplace_conv_gen_shr_ctx`, under `i < len`);
`box_shr_tail_rindex` reads `( *q).data[i]` (`type_read_place_instr`, address
`Proj 0 (Load (ptr_mty MKLen) q) +ₗ #S_data_offset +ₗ i * #4`), `box_shr_tail_rindex_share` shares it
(`type_share_place_instr`).

### Not done (recorded)

- Sub-slice shares (`&x[a..b]`, `&( *r)[a..b]`): a hole that is a part of a slice place is
  unsized but has no pointer to it in the place; the rule needs a program computing the length
  (`px_expr`) and the fat pointer `MkTuple [addr; len]`. A new rule (not a side condition).
- Unsized holes below a second pointer step in a view (`&**r` for `r: &Box<[T]>`, `&&[T]`, or
  `&mut [T]` in a view), and in views of resolved unique borrows: the fat `PShr` machinery
  generalized to the last pointer of a view (above).

### Build time

Clean `make -j8` (after `make clean`): 1572 s wall (items 7 and 12: 1568 s).

## Outcome: item 10 of 2026-11-11 (branch `tstruct-hfield`, 2026-11-12)

Projection rules through the head fields of structs with a slice tail; no `Admitted`, no new
axioms, no cast.

### The choice: a reindexed relation (no trade-off)

The field step `GPField SL true lb K la` has the index `gstructₛ SL true (𝔄lb ++ 𝔄 :: 𝔄la)`;
the struct-tail rules (`tctx_unfold_oplace_tstruct`, `type_unfold_vplace_tstruct_instr`, …) are
stated at `tstructₛ SL (𝔄l ++ [sliceₛ ℭ])`. For a head field the two are equal only up to
associativity (`(𝔄lb ++ 𝔄 :: 𝔄la) ++ [s]` vs `𝔄lb ++ 𝔄 :: (𝔄la ++ [s])`).

- (a) A cast in the constructor (`K' := eq_rect … app_assoc (GPField …)`): every statement
  derived from it carries the cast, and `app_assoc` is opaque, so the concrete instances do not
  compute (each use needs `eq_rect_eq` rewriting).
- (b) **Chosen.** The new constructors are indexed by the split itself: the struct is
  `tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te]))` (index `𝔄lb ++ 𝔄 :: (𝔄la ++
  [sliceₛ ℭ])`), so the field step is the plain `GPField SL true (hmap OfTy tyb) K'
  (hmap OfTy tya h++ +[OfTy (slice_ty te)])` (`Khead`). For concrete structs this index is
  convertible to the `𝔄l ++ [sliceₛ ℭ]` form (`S_ty` of the examples is used as is). The
  struct-tail rules are transported to the split inside the proofs by `hlist_app_assoc_P`
  (`P _ ((xl h++ yl) h++ zl) → P _ (xl h++ (yl h++ zl))` for any `P`, by induction on `xl`;
  no axiom), so no statement mentions a cast. No genuine trade-off: (b) costs four small
  lemmas.

### New constructors and lemmas

- `proj_unf` (place_proj.v): `pu_hfield_own` (a head field at an owned fat position:
  `POwn m K0`, `PctxOwnedPath K0`, `pctx_fat K0 true`; programs `Skip;; eu` / `ef;; Skip`) and
  `pu_hfield_uniq` (at the whole referent of a unique borrow at any depth: `PctxNoShr K`,
  `is_Some (pctx_uend K)`, alive `pctx_ulft K (OfTy T) ⊓ ty_lft T`; programs
  `Seq Skip Skip;; eu` / `ef;; Seq Skip Skip`). `type_proj_unfold_instr`,
  `type_proj_fold_instr`, `proj_unf_closed`, `proj_unf_get`, `proj_unf_set` cover them (the
  last three unchanged).
- Lemmas (place_proj.v): `hlist_app_assoc_P`, `hmap_ofty_head`, `proj_hfield_own_unfold/fold`
  (`tctx_unfold/fold_oplace_tstruct` transported), `proj_hfield_uniq_unfold/fold`
  (`type_unfold/fold_vplace_tstruct_instr` transported); notation `Khead SL tyb tya te`.
- `solve_proj_unf` (place_proj_rules.v) splits the head fields of `gstruct_ty SL true (tyl h++
  +[slice_ty te])` with `proj_hsplit` and applies the new constructors by `refine` (an `eapply`
  fails: the evar of `K'` is typed at the unsplit index and the unifier compares the list
  arguments first-order).
- No public rule statement changes (the projection rules take any `proj_unf`).

### Examples (tstruct_proj.v)

`read_box_len`, `write_box_len`, `borrow_box_len_u` (`b.len`, `b.len = v`, `&mut b.len` for
`b: Box<S>`, the box left unfolded for the borrow) and `read_uniq_len`, `write_uniq_len`,
`borrow_uniq_len_u` (the same for a root `s: &mut S`), by `type_read_proj_instr`,
`type_write_proj_instr`, `type_borrow_proj_unfolded_instr` with `rewrite /S_ty; solve_proj_unf`.

### Item-4 leftovers: not done (out of the session's budget)

- (a) `drop_boxes` freeing nested boxes of slices: unchanged (as recorded in "Outcome: items 7
  and 12"); needs the pointee size from the loaded metadata in `drop_boxes`, `own_freeb` and
  `lty_omem`.
- (b) `Uniq`-mode `vplace_conv` instances of `ownptr_slice_own` and of the tstruct conversions at
  a nested box (`( *v)[k].data[i]` for `v: &mut [Box<S>]`): unchanged.

### Build time

Clean `make -j8` (after `make clean`): 1600 s wall (items 5 and 13: 1572 s).

## Outcome: three untested paths through resolved places (branch `untested-paths`, 2026-11-15)

Examples only (new file typing/examples/untested_paths.v); all three paths work with the
existing rules, no rule or lemma changed, no public statement changed. No `Admitted`; the
examples use `functional_extensionality_dep` and `eq_rect_eq` only.

1. **Reading an `OfRes` leaf** (`read_res_leaf_type`): `x: Box<(i32, i32)>`, the pointee
   unfolded and resolved (`lty_res_struct` of two `lty_res_ofty`/`resolve_keep_just`) to
   `StructLty PL +[OfRes i32; OfRes i32]`; `( *x).0` is read as it is by
   `type_read_place_instr` at `POwn n (PField PL +[] PHole +[OfRes i32])` with
   `lty_rleaf_res` (`ResOwn i32` by type classes), without `tctx_oplace_res_to_ofty` first.
2. **Reading through a shared view inside the view of a resolved `&uniq`**
   (`read_res_shr_type`): `x: Box<&'a mut (i32, &'b P)>`; `*x`, `**x`, `( **x).1` and its
   referent are unfolded below the borrow (`type_unfold_oplace_uniq_instr`,
   `type_unfold_oplace_struct_instr`, `type_unfold_oplace_shr_instr`,
   `type_change_oplace_shr_instr`), `*x` is resolved (`lty_res_uniq_cpd`; the referent with
   a `ShrLty` field is compound), and `( *( **x).1).0` is read by `type_read_place_instr` at
   `POwn n (PResUniq 'a (PField QL +[i32] (PShr 'b (PField PL +[] PHole +[i32])) +[]))`
   (`pctx_rleaf` at `PResUniq` then `PShr`; `wp_view_racc`). The resolution fact gives
   `fin( *x) == cur( *x)`. (A referent that is itself a `ShrLty`, `&'a mut &'b P` with `**x`
   unfolded, had no resolution rule: `lty_res_uniq_leaf` takes an `OfTy` referent and
   `lty_res_uniq_cpd` a compound one, `lty_is_cpd (ShrLty _ _) = False`; the referent was
   resolved folded, `OfTy (&shr P)`, and became a view by `type_oplace_res_uniq_to_shr_instr`,
   or was wrapped in a struct, as here. Added by `res-uniq-shr`, below; the example now uses
   `Box<&'a mut &'b P>` directly.)
3. **Sharing below a resolved borrow inside an owned place**: `share_res_box_type`
   (`b: Box<&'a mut P>`, `*b` unfolded and resolved by `lty_res_uniq_leaf` below the
   unresolved box, `&**b` by `type_share_place_instr` at `POwn n (PResUniq 'a PHole)`,
   `pctx_vsleaf`/`lty_sleaf_view`), and `share_res_box_partial_type` (partially resolved:
   `( **b).0` reborrowed at a local `γ`, `*b` resolved by `lty_res_uniq_cpd` with the
   blocked leaf, `&( **b).1` shared at `'a` at `POwn n (PResUniq 'a (PField PL +[Blocked i32
   γ] PHole +[]))`; `r` and the place are forgotten before `γ` ends). As in `res_nested`, the
   resolution fact and the share transformer are restated without `γ`
   (`lty_res_impl`, `typed_instr_tr_impl`), since the derivation's transformer cannot
   mention the local lifetime.

Not added to the interface manifest (as `place_res_root.v`); interface.md unchanged.

## Outcome: later-credit budgets (branch `later-creds`, 2026-11-15)

The budgets `pctx_acc_cred`, `pctx_vacc_cred` and `pshr_cred` still counted the credits of
the guards deleted in the MiniRust memory model (minirust-memory-model.md, "Kept"). They are
internal: every rule obtains `£(advance_credits D)` (`10D² + 10D + 10`) from its program step
and splits it, so the budgets only appear in arithmetic side conditions of internal lemmas;
no public statement mentions them and none changes (interface.md unchanged).

Counted from the proofs:

- `pctx_acc_cred K m d` (below a unique borrow): the `m` laters of the owned pointers above
  the innermost unique borrow, plus one credit per pointer on the path (an owned pointer
  passes one later on to the next unique borrow, which takes one more for running its lazy
  contents). The depth decreases at each pointer, so **`m + d`** (was `m + 2d + 2`).
  `pctx_acc_uniq_cpd` now strips the `m` laters first and then takes `1 + pctx_acc_cred K 0 d'`
  from the remaining `d` credits (`S d' ≤ d`), instead of splitting `m + 1 + 2d` up front.
- `pctx_vacc_cred K D` (below the root pointer): `pctx_acc_cred K 1 d` with `S d ≤ D` (root
  owned pointer) or `1 + pctx_acc_cred K 0 d'` with `S d' ≤ D` (root unique borrow): **`D`**
  (was `2D + 3`).
- `pshr_cred D`: phase 1 (`wp_pshr_open_val`) takes `pctx_vacc_cred ≤ D`, at most `D` for the
  laters of the owned leaf (`pctx_hmode_le`) or 1 for the unique-borrow body, and `g + 1 ≤ D + 1`
  for the view of the referent: at most `3D + 1`. Phase 2 (`wp_pshr_hole`) takes, for each of
  the at most `D` pointers below the reference, at most `D + 3` for the view of its pointee
  (`shr_pctx_view`: 2 for an owned pointer, 3 for a unique borrow, `g + 1` for a shared
  reference) and `2(D + 1)` for its guarded load (`wp_pctx_sexpr`): `D(3D + 5)`. Hence
  **`pshr_cred D = (D + 1)(3D + 5)`** (was `3D² + 9D + 5`; one batch of `3D + 5` for the
  reference and for each pointer below it), and the phase-2 budget is `D(3D + 5)` (was
  written `D(D + 3) + 2(D + 1)D`). The quadratic part is tight in form: the views of nested
  shared references are under `g + 1` laters each, and they can only be stripped one after
  the other.

The credits cannot be dropped altogether: the only source is `advance_credits D` of the step
(`num_laters_per_step` is the global `sum_advance_credits`, not usable per access), and the
callers split it between the access and their own needs (`pshr_cred D + 4(D + 1)` for a
`Copy` read, `pshr_cred_step`). Callers are unchanged (their side conditions use
`pctx_vacc_cred_le`/`pshr_cred_step` and only became weaker).

## Outcome: internal duplicate conditions of the access lemmas (branch `dedup-conds`, 2026-11-15)

After the simplification stages no public rule mentions the derived conditions of the
accesses, but the internal access lemmas still took them as premises, next to the
well-formedness `lty_wf` of the place that they (or all their callers) have in hand
(`vplace_own` carries it). Each such premise is now derived from `lty_wf` (with the structural
classes `PctxNoShr`/`PctxOwnedPath` and the position of the hole), dropped from the lemmas that
have `lty_wf` in hand, and the conditions that became unused are deleted. No `Admitted`, no
new axioms.

### Survey

| condition | where it was a premise | derived from / kept why |
|---|---|---|
| `PctxNoShrW`/`pctx_noshrw` (lpath.v) | `vroot_acc(_gen/_own/_uniq/_uniq_cpd)`, `pctx_gacc`, `wp_pctx_vptrs`/`vfptrs`, `wp_vplace_racc_noshr`/`_pshr`, `wp_vplace_wacc(_same/_moved)`, `wp_vplace_macc_uniq`, `vplace_leaf_acc`, `wp_pshr_open(_val)`, the share sub-rules (`type_share_vplace_noshr/_uend/…`, `…_shr_tail`), `view_pctx_acc`, `pctx_rfn_set`, `pctx_vrfn_set`, `pat_ok_plug_hole`, `pctx_hmode_ne`, `vroot_own_vrmeta_valid`, and (as `pctx_noshrw`) the lifetime/leaf laws of pctx_acc.v, place_read.v, place_share.v, place_puniq.v | `pctx_noshrw K` = `pctx_noshr K ∧ pctx_swf K ∧ pctx_tpmok K`: the structural part is `PctxNoShr` (kept, public); the rest follows from `lty_wf` below no shared reference for a hole that is not a whole part of a slice place (`pctx_swf_of_wf`, `pctx_hnsl`). **Deleted** with its class and 13 instances. Laws that only use the structure take `pctx_noshr`. |
| `PctxOwnedPathW`/`pctx_ownedw` | `ltype_own_gplug`/`ltype_own_plug`, `wp_vplace_macc`, `wp_vplace_wacc_own`, `wp_vplace_racc_res`/`_ores`, `type_share_vplace_res`, `pctx_ne_owned`, `pctx_nmm_owned`, `lty_nrc_plug_*`, `pctx_dlev_owned`, … | the same, with `PctxOwnedPath` (kept, public) as the structural part (an opened node, which `pctx_ownedw` admitted, is only below a unique borrow, so `PctxOwnedPath` loses nothing in a well-formed place). **Deleted** with its class and 15 instances. |
| `PctxUok` (class of `pctx_uok`) | `vroot_acc`, `vroot_acc_gen`, `pctx_acc` | from `lty_wf` (`pctx_uok_of_wf`) inside `vroot_acc_gen`, which now takes `lty_wf (pctx_plug K lt)`. **Deleted** (class and hint; `pctx_acc`, unused, deleted). `pctx_uok` itself stays as the hypothesis of the internal `vroot_acc_own`/`_uniq`, which have no place type in hand. |
| `PctxSized K2`/`pctx_sized` | `wp_vplace_racc_pshr`, `_pshr_root`, `_res`, `_res_root`, `type_share_vplace_pshr(_root)`, `type_share_vplace_res(_root)`, `wp_pshr_open` | for a sized hole from `lty_wf` (`pctx_sized_shr_of_wf`, `pctx_res_view_of_wf`): dropped from these (`wp_pshr_open` takes `Sized 𝔅` instead, which all its callers have). **Kept** as a premise of the view-level lemmas `shr_pctx_view` (public), `wp_pshr_hole`, `wp_pshr_open_root(_thin)`, `wp_view_racc`, `wp_view_sacc`: they act on a view (`node_view`, `lty_view`) for any hole, with no well-formedness in hand. |
| `pctx_read` (`Existing Class`) | `wp_vplace_racc_res(_root)`, `type_share_vplace_res(_root)`, `wp_view_racc`, `wp_view_sacc` | from `lty_wf` (`pctx_read_of_wf(g)`, `pctx_res_view_of_wf`): dropped from the four place-level lemmas. **Kept** for `wp_view_racc`/`wp_view_sacc` (view-level, no well-formedness in hand) and as the input of the split `pctx_read_split` of the read/share dispatch (derived there from `lty_wf`). Its `POpened` case now also records `pctx_nores` (no resolved borrow below an opened node, from `lty_wf`), so that the split gives `pctx_owned` above a resolved borrow. |
| `Sized 𝔅` of the referent in `wp_vplace_racc_res` | itself | from `lty_wf` (a resolved referent that is not a leaf is sized; `pctx_res_view_of_wf`). Dropped. |
| `pctx_swf`, `pctx_tpmok` | the refinement laws of lpath.v (`pctx_rfn_sem` (public), `pctx_rfn_rpmeta`, `pctx_rfn_rsv_mono`, `length_pctx_rfn`, …), bown_obs.v, `pctx_acc_*` steps | **kept**: these lemmas are about a context alone (no place type), and these are exactly the facts they use. Bundled as the class `PctxSwf K` (= `pctx_swf K ∧ pctx_tpmok K`) for the semantic lemmas `ltype_own_gplug`/`ltype_own_plug` (a `⊣⊢` used in both directions, for any hole), `view_pctx_acc` (public), `pctx_gacc`, `vroot_acc_own/_uniq`; every place-level caller derives it from `lty_wf` (`pctx_swf_of_wf`, `_sized`, `_ns`; `pctx_swf_c_retype` for a retyped context). |
| `pctx_hnsl` | public conversions (`type_vplace_slice_*`, `vplace_conv_gen`, …), now also `vroot_acc_gen`, `vroot_own_vrmeta_valid` | **kept, not derivable**: whether the hole is a whole part of a slice place is a property of the position the rule acts on, not of well-formedness (`lty_wf` admits both). Solved by `solve_hnsl` (a hypothesis, a sized hole, or a hole that is not a slice place type, `pctx_hnsl_of_wf`). |
| `pctx_nores` | part of `pctx_read` | kept with `pctx_read`. |
| `pctx_noderef`, `pctx_offset` | `pctx_thin_ptr_fst`, `pctx_mode_noderef`, `pctx_depth_noderef`, `pctx_noderef_tpmok` (`solve_tpmok`) | dead (no user). **Deleted.** |
| `PctxVSized`, `PctxOSized`, `pctx_rsized`, the old `PctxSwf` (class of `pctx_swf` alone), `pctx_osub` | — | already deleted by the earlier stages (the new `PctxSwf` bundles `pctx_swf` and `pctx_tpmok`). |

### Statement changes

Public (interface.md):
- `type_share_vplace_shr_tail`: `` `{!PctxNoShrW K1}`` → `` `{!PctxNoShr K1}`` (only the structural
  part; the rest is derived).
- `view_pctx_acc`: `` `{!PctxNoShrW K}`` → `` `{!PctxNoShr K} `{!PctxSwf K}`` (the same condition,
  split into its structural part and the sibling well-formedness).
- Nothing else: `git diff c8a1c50..HEAD -- design_docs/interface.md` shows only these two statements
  and line numbers (`pctx_noshr`/`pctx_owned` are now located in lpath.v).

Internal (main ones):
- `vroot_acc_gen K lt`: `PctxNoShrW K`, `PctxUok K lt` → `PctxNoShr K`, `pctx_hnsl K`,
  `lty_wf (pctx_plug K lt)`; `vroot_acc` (sized hole): → `PctxNoShr K`, `lty_wf (pctx_plug K lt)`.
- `pctx_gacc`, `vroot_acc_own/_uniq/_uniq_cpd`: `PctxNoShrW K` → `PctxNoShr K`, `PctxSwf K`.
- `wp_vplace_racc_noshr`, `wp_vplace_wacc(_same/_moved)`, `wp_vplace_macc_uniq`, `vplace_leaf_acc`,
  `wp_pctx_vptrs/_vfptrs`, `wp_pshr_open_val`, the share sub-rules: `PctxNoShrW` → `PctxNoShr`.
- `wp_vplace_macc`, `wp_vplace_wacc_own`, `wp_vplace_racc_ores`: `PctxOwnedPathW` → `PctxOwnedPath`.
- `wp_vplace_racc_pshr`/`_pshr_root`/`_res`/`_res_root`, `type_share_vplace_pshr(_root)`/`_res(_root)`:
  lose `PctxSized K2`, `pctx_read K2` (and `wp_vplace_racc_res` its `Sized 𝔅`); `PctxOwnedPathW K1`
  → `PctxOwnedPath K1`.
- `wp_pshr_open`: `PctxNoShrW K1`, `PctxSized K2` → `PctxNoShr K1`, `Sized 𝔅`.
- `vroot_own_vrmeta_valid`: `PctxNoShrW K` → `PctxNoShr K`, `pctx_hnsl K`, `lty_wf (pctx_plug K lt)`.
- `ltype_own_gplug`/`ltype_own_plug`: `PctxOwnedPathW K` → `PctxOwnedPath K`, `PctxSwf K`.
- `pctx_read_split`: returns the structural classes and `pctx_swf`/`pctx_tpmok` instead of
  `pctx_noshrw`/`pctx_ownedw`.

### Deleted

`pctx_noshrw`, `PctxNoShrW` and its instances (`pctx_no_shrw_*`), `pctx_ownedw`, `PctxOwnedPathW` and
its instances (`pctx_owned_pathw_*`), `pctx_noshrw_swf/_tpmok`, `pctx_ownedw_swf/_tpmok`,
`pctx_owned_pathw_noderef`, `pctx_no_shrw_retype`, `pctx_noshr_of_w`, `pctx_owned_of_w(fg)`,
`pctx_noshrw_of_wf(g/_sized/_ns)`, `pctx_ownedw_of_wf(g/_sized/_ns)`, `pctx_noshrw_res_of_wf`
(→ `pctx_swf_res_of_wf`), `pctx_ownedw_of_ofres` (→ `pctx_owned_of_ofres`), `PctxUok` and its
hint, `pctx_acc`, `pctx_acc_hole`, `pctx_kind_owned`, `pctx_ulfts_owned`, `pctx_read_app_noshr`,
`pctx_noderef`, `pctx_offset`, `pctx_thin_ptr_fst`, `pctx_mode_noderef`, `pctx_depth_noderef`,
`pctx_noderef_tpmok`, `pctx_sized_fat`, `pctx_sized_split`, `pctx_hnsl_bok`, `pctx_hnsl_ltail`, the
core lemmas used only by the deleted instances (`pctx_sstep_core`, `lty_sshape_core`,
`lty_pmok_core`, `ltys_tpmok_core`). `pctx_noshr`/`pctx_owned` and their classes moved from
lty_wf.v to lpath.v (with `pctx_owned_noshr` now an instance).

No design decision arose: every condition was either derivable at the place level or is a
genuine fact of a lemma without a place type in hand (kept, as listed).

### Build time

Clean `make -j8` (after `make clean`) on memory-model after the merge: 1936 s wall (32 min; previous recorded: 1600 s).

## Outcome: resolving a unique borrow of a shared place (branch `res-uniq-shr`, 2026-11-15)

The gap of "three untested paths" (item 2): `UniqLty (ShrLty lt β) α` (a `&'a mut &'b P` with
the referent unfolded to a shared place, possibly unfolded further below the `&shr`) had no
resolution rule. In `Uniq` mode (and in its view) a `ShrLty lt β` is the leaf of its folded
type `&shr{β} (lty_fold lt)` together with the pure fact `prfn_vin … (lty_vin lt)`, at the
refinement `inl (PlaceIn x)` and pattern `PatLeaf`, exactly as `OfTy`. So the case is the leaf
case, carrying the pure fact through, and needs no change to `lty_is_cpd` (which would have
pulled in the compound machinery: `cpd_own`, `lty_share_view`, the reservation) and no design
decision:

- `uniq_nval_res_shr` (internal): splits `▷^m ⌜vin⌝` off the `nval`, resolves the leaf by
  `uniq_res_leaf` at `&shr{β} (lty_fold lt)`, and puts the fact back in the view
  (`lty_view (ShrLty lt β) α 0 PatLeaf`);
- `lty_res_uniq_shr E L α β lt : lctx_lft_alive E L α → lty_res E L (UniqLty (ShrLty lt β) α)
  (ResUniqLty (ShrLty lt β) α) 1 (fin = vπ cur)` (below an owned pointer);
- `vroot_res_uniq_shr` (same, at the root of a place rooted at a value).

The prophecy fact is the one of the leaf case (`fin = cur`, the current value being the
reference, address and referent value). Reads through the referent use the resolved view
(`pctx_rleaf` at `PResUniq` then `PShr`), unchanged.

Examples (typing/examples/untested_paths.v): `read_res_shr_type` now takes
`x: Box<&'a mut &'b P>` (the `Q` struct wrapper, `Ql`/`QL`/`Qt`, deleted): `*x`, `**x`
(`type_unfold_oplace_shr_instr`) and `***x` (`type_change_oplace_shr_instr`, a pair) unfolded,
`*x` resolved by `lty_res_uniq_shr`, `( ***x).0` read at
`POwn n (PResUniq 'a (PShr 'b (PField PL +[] PHole +[i32])))`. New `read_res_uniq_shr_type`:
a bare `p: &'a mut &'b P` (`type_uniq_to_vplace_instr`, `type_unfold_vplace_shr_instr`,
`type_change_vplace_shr_instr`), resolved at its root by `vroot_res_uniq_shr`, `( **p).0` read
at `PResUniq 'a (PShr 'b (PField PL +[] PHole +[i32]))`. Both learn `fin(p) == cur(p)`.

No public statement changed (the new lemmas are not in the interface manifest, as the other
`lty_res_*` instances); interface.md regenerated for line numbers only.


### Build time

Clean `make -j8` (after `make clean`) on memory-model after the merge: 1946 s wall (32 min; previous recorded: 1936 s).
