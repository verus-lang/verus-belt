# Deep projection rules: place rules with projections beyond the place context

Status: stages 0–3 implemented (2026-11-09, branch `deep-proj`, with the user's decisions P1–P12,
all as recommended); see "Re-check after the merges" (just below) and the "Outcome" section at
the end. D1 (the whole-slice reborrow at a nested borrow, for the literal slice example) was
decided (c) on 2026-11-10; its mutable half is implemented ("Outcome: D1 (c)"). Its shared half
needed decision M7 ("Decision M7", decided (b) on 2026-11-10); both are implemented ("Outcome: M7"
at the end). The design text of §1–§4 is the review of 2026-11-09 (at
`cc75be0`) and is kept as written.

**Re-check after the merges (2026-11-09).** Since the review, items 3, 4, 8 and B1 (b) were merged:
- M1 is done (item 3, fat pointer nodes): `UniqLty (OfTy (slice_ty t)) κ` is produced in places
  (`type_unfold_oplace_uniq_instr` without `Sized`), and its slice place and splits at a nested
  borrow exist (`type_unfold_vplace_uniq_slice_instr`, `type_uniq_hole_slice_*_instr` under
  `pctx_uonly K`). This covers M4 for slices; M4 for arrays is done here (`type_uniq_hole_asslice_*`).
- M3 is done at owned roots (B1 (b): `type_share_oplace_root_instr`, `type_borrow_oplace_root_instr`),
  not at a unique borrow (root or nested): a whole-slice reborrow of `&uniq [T]` (fat) is still
  missing. So the user's literal example `p ◁ₗown{n} UniqLty (OfTy (slice_ty t)) κ` is reachable
  with the (U) form (`borrow_slice_unfolded` of `typing/examples/place_proj.v`), but not with the
  (W) form, which would reborrow the whole slice first (decision D1, "Outcome").
- F3 (b) gave constant splits below a nested `&shr` (`type_change_vplace_shr_gen_instr`); M8 (runtime
  splits there) is done here (`type_change_vplace_shr_ctx_instr`).
- Item 4 (owned splits at any `pctx_osub` hole) is what the owned index steps here use.

The user's request:

> we want to be able to manipulate an index place `a[i]` without having to do all the folding
> and unfolding. Thus, we want new versions of the existing place-based typing rules where you
> can provide additional projections that go beyond the pctx. For example, say we have
> `p ◁ₗown{ n } (UniqLty (OfTy (slice_ty t)))`. We want a rule that lets us borrow from `(*p)[i]`
> which blocks the entire slice. This should already be possible by folding and unfolding
> (unless there are any missing cases) but the goal is a lemma that does this for us. We want
> such a rule for: read copy, write, borrow shared, and borrow mut. (We don't need one for
> move; it doesn't really make sense for move.) Of course, this should work for an arbitrary
> sequence of projections, and shouldn't be specific to slices. Also, the existing rules
> should be unchanged.

Facts given by the user: the number of `Skip`s (program steps) does not matter, so a derived
rule may take several steps. Slices need `Sized` elements. Standard axioms are fine. The
existing rules stay unchanged.

**Summary.** A *projection sequence* `pjs : list proj` (field, deref, runtime index, constant
index) is elaborated against the leaf type `T` at the hole of the existing context `K`. The
elaboration is an inductive relation, not a function, because a `type` cannot be inspected.
It gives the context `K'` inside `T`, the address, and the get/set/bounds functions in list
normal form. Every new rule is **derived**: it is composed from existing rules plus a few new
lemmas, and no existing statement changes.
- Read and write unfold along `pjs`, apply the base rule at the hole of `pctx_app K K'`, and
  fold back. The place type ends unchanged.
- Shared and mutable borrows **block the whole leaf**. The result is `K[ShrBlocked T α]` or
  `K[Blocked T α]`, as the user describes. They are derived by a **chain of borrows**: borrow
  the whole leaf, then at each projection step unfold one level at the root of the fresh
  borrow, reborrow the child and give up the parent. Each step is at the root of a borrow
  value, so the chain avoids two limits of unfold-and-fold below `&uniq`: slices nested
  deeper than one level (deviation 1 of "owned indexing at any hole"), and split rules that
  exist only at value roots. After `α` ends, the existing unblock rules give back `K[OfTy T]`.
  No fold-back is needed.
- The user's literal example (`UniqLty (OfTy (slice_ty t))` inside an owned place) is **not
  reachable today**. A `&uniq [T]` stored in memory has no place (missing case M1, queue
  item 3), and a whole slice cannot be reborrowed (M3, decision B1). Its sized analogue,
  `p ◁ₗown{n} UniqLty (OfTy (array_ty m t)) κ`, works with the design as is.

---

## 1. Problem statement and inventory

### 1.1 What "projections beyond the pctx" means

A place element is `p ◁ₗ pctx_plug K lt`. The context `K` is the part of the place that is
already unfolded and that stays unfolded. The user unfolds it explicitly, e.g. to borrow two
fields disjointly. `lt` is the leaf, normally `OfTy T`. The new rules take, in addition, a
projection sequence `pjs` into `T`: `(*p).f[i].g` with `K = POwn n (PUniq κ PHole)`,
`T = S`, `pjs = [PjField f; PjIndex i; PjField g]`. The part reached through `pjs` is
transient. The rule unfolds it and folds it back (read, write), or blocks the whole leaf `T`
(share, mutable borrow). Rust works the same way. A runtime index into `(*p).f` conflicts
with every other access to `(*p).f`, so blocking the whole `(*p).f` is Rust's borrow
checking. Disjoint field borrows stay possible: the fields go into `K`, not into `pjs`.

### 1.2 How much folding and unfolding a `(*p)[i]` access takes today

From the examples. "Apps" counts rule applications for the place alone, without framing.

| Example | Access | Steps today | Spec-side cost |
|---|---|---|---|
| `slice_index.v` ex. 1 | `b[i]`, `b: Box<[i32; 3]>`, read and write | array→slice, split at `i`, split at 1, subslice→`ArrayLty 1` (4 `tctx_incl`), the rule, the same 4 in reverse | `take`/`drop`/`hd` forms rewritten by hand |
| `slice_nested.v` `replace_at2` | `x[i][j]`, `Box<[[i32;3];4]>` | own→oplace, 8 unfolds, read, write, 8 folds, oplace→own (≈ 20 apps, 120 lines) | case split on concrete `i`, `j` (`destruct (Z.to_nat i) as [|[|…]]`) |
| `slice_nested.v` `set_at` | `s.b[i]`, `Box<S>` | struct unfold + 4, write, 4 + fold | as above |
| `slice_nested.v` `get_at2` | `x[i][j]`, `Box<[Box<[i32;3]>; 2]>` | 4 + `tctx_unfold_oplace_own` at the element + 4, read, reverse | as above |
| `slice_borrow.v` `elem_mut` | `&mut s[i]`, `s: &mut [i32]` | value→place, 3 root splits, borrow, give up (`tctx_drop_vplace_uniq`) | ≈ 15 lines: `drop_S`, `insert_take_drop`, `fmap` |
| `slice_borrow.v` `set_elem` | `&mut s[i]` at a local `β`, write, end `β` | the above, then unblock, 3 joins, place→value | as above |
| `box_slice.v` | `b[i]`, `&mut b[i]`, `&b[i]`, `b: Box<[i32]>` | own-slice→oplace + 3 splits, the rule, unblock, 3 joins, back | as above |
| `slice_index.v` ex. 3 | `w[i]`, `w: &mut [i32; 3]` (value root) | to vplace, asslice unfold, 3 root splits (each `Seq Skip Skip`), read/write, reverse | as above |

### 1.3 Inventory by root and projection

"OK" means the access is possible today by unfold, rule and fold. "M*k*" refers to the
missing cases in §1.4. Read (R), write (W), shared borrow (S), mutable borrow (B).

| Root / place | Projection | R | W | S | B | Notes |
|---|---|---|---|---|---|---|
| owned `Box<S>` / local (`POwn`) | fields | OK | OK | OK | OK | `tctx_(un)fold_oplace_struct` |
| owned | deref of a box field | OK | OK | OK | OK | `tctx_unfold_oplace_own` (`Sized`) |
| owned | deref of a `&uniq` field (`(*p).f` with `f: &mut U`) | OK | OK | OK | OK | `type_unfold_oplace_uniq_instr` (`Sized`) |
| owned | deref of a `&shr` field | OK | — | OK | — | `type_unfold_oplace_shr_instr`; below it `type_change_oplace_shr_instr` |
| owned | runtime / constant index into `[T; n]` (any depth) | OK | OK | OK | OK | `tctx_oplace_*` at any `pctx_osub` hole |
| owned `Box<[T]>` (fat root) | index | OK | OK | OK | OK | `tctx_own_slice_to_oplace` + splits |
| owned `Box<[T]>` | whole slice `&b[..]`, `&mut b[..]` | — | — | M3 | M3 | B1 open (§12.3) |
| owned | `Box<[T]>` / `&uniq [T]` / `&shr [T]` *inside* the place | M1/M2 | M1/M2 | M1/M2 | M1/M2 | in-memory pointer nodes are thin |
| value `&uniq [T; n]` (`w ◁ₗ{κ}`) | index (array is the whole referent) | OK | OK | OK | OK | `type_uniq_asslice_*_instr` (root only) |
| value `&uniq [T]` | index | OK | OK | OK | OK | `type_uniq_slice_*_instr` (root only) |
| value `&uniq [T]` | whole `&mut *s`, `&*s` (keeping `s`) | — | — | M3 | M3 | `UniqLty (OfTy (slice_ty _))` not produced |
| `&uniq` not at a value root (local `p: &mut [T; n]`: `POwn _ (PUniq κ PHole)`, or `**w` with `w: &mut &mut [T;n]`) | index | M4 | M4 | M4 | M4 | split rules only at `p ◁ₗ{κ} …` |
| below `&uniq` | array field `(*p).f[i]`, nested `(*p)[i][j]`, `(*p)[i].g[j]` | M5 | M5 | M5 | M5 | deviation 1 (`pctx_usimple`/`pctx_esimple`) |
| below `&uniq` | fields, nested `&uniq` deref (`**w`) | OK | OK | OK | OK | both modes |
| below `&uniq` | box as the whole referent (`**w`, `w: &mut Box<T>`) | M6 | M6 | M6 | M6 | `vplace_conv_own_(un)fold` need `pctx_uend K = None` |
| `&uniq` whole referent | shared borrow of all of it (`&*p`, keeping `p`) | — | — | M7 (done, "Outcome: M7") | — | was `pctx_sleaf (PUniq κ PHole) = False` |
| value `&shr` (`ShrLty` root) | fields, derefs, any index, any depth | OK | — | OK | — | `tctx_change_vplace_shr`, `tctx_vplace_shr_*` at any `K` |
| `&shr` not at the root (local `r: &[T; n]`) | constant index | OK | — | OK | — | `type_change_vplace_shr_instr` (pure `lty_vin` change) |
| `&shr` not at the root | runtime index | M8 | — | M8 | — | no consumed/produced context in the nested form |
| shared-blocked leaf `ShrBlocked T β` | any projection | M9 | — | M9 | — | unfold rules need `OfTy`; derivable by re-sharing (§3.1) |
| sum | projection into a variant (Downcast) | M10 | M10 | M10 | M10 | needs the tag (a `case`), not an unfold |
| any | the user's example `p ◁ₗown{n} UniqLty (OfTy (slice_ty t)) κ` | M1 | M1 | M1 | M1 | unreachable today (M1); with M1, B also needs M3 |

### 1.4 Missing cases

These are the cases that could not be done at all at the time of writing, or only by changing the
program (moving a borrow out of a local and writing it back). Their status (2026-11-10, checked
against the code) is given at the end of each item.

- **M1. Fat `&uniq [T]` / `&shr [T]` in memory.** `uniq_node` (`ltype.v`) holds a thin
  `ptr_cell l l'` and the static `ptr_valid_range l' (syn_bsize 𝔅)`.
  `type_unfold_(v|o)place_uniq_instr` takes `Sized 𝔅`. `PctxSized` requires sized pointees
  below the root, so nested `PShr`/`PUniq` of a slice are excluded. A local or field
  `s: &mut [T]` therefore has no place below `*s`, and the user's example state
  `p ◁ₗown{n} UniqLty (OfTy (slice_ty t)) κ` is never produced. Its `Owned`-mode
  interpretation would be a thin node for a fat value. This is queue item 3 ("slice borrows
  as places below the root"), which waits on B1.
  *Status: done* (queue item 3, merge `5705717`, "Outcome: slice borrows stored in places" of `layout-meta-and-slices.md`): `type_unfold_vplace_uniq_slice_instr`, `uniq_hole_conv_slice` and the `type_uniq_hole_slice_*_instr` rules, `type_change_vplace_shr_gen_instr` (`slice_uniq_place.v`); example `examples/slice_field.v`. Limit: the nested split rules need `pctx_uonly K` (no other unique borrow above).
- **M2. `Box<[T]>` inside a place.** `own_node` is thin (§12, deviation 2).
  *Status: stays a value* (user decision U8 (a), `layout-meta-and-slices.md` §13.9: owned nodes stay thin).
- **M3. Whole-slice reborrow and share (B1).** `type_borrow_place_instr` and
  `type_share_place_instr` take `Sized 𝔅` and act on a leaf `OfTy ty`. A slice is never such
  a leaf: an owned `OfTy (slice_ty _)` has no static bytes, and `UniqLty (OfTy (slice_ty _))`
  is not produced (step 3, deviation 5). So `&b[..]`, `&mut b[..]`, `&mut *s` and `&*s` from
  a slice place are missing. For this design, a slice-place start cannot be blocked whole
  (§2.4).
  *Status: done* at owned roots (B1 (b), merge `d2ef3b4`: `type_share_oplace_root_instr`, `type_borrow_oplace_root_instr`, `place_root.v`; example `examples/box_slice_whole.v`), at the whole referent of a unique borrow at the root or a nested node (D1 (c): mutable half `type_borrow_vplace_uniq_fat`, `type_borrow_place_fat_instr`, merge `018fc82`; shared half `type_share_vplace_uend`, `type_share_place_fat_instr`, merge `cba0e6e`; examples `examples/uniq_slice_whole.v`, `examples/uniq_shr_blocked.v`), and at struct tails (`type_borrow_vplace_fat_instr`, `type_share_vplace_fat_instr`; below a root shared reference `type_share_vplace_pshr_tail`, G5 stage 4). Not covered: a whole-slice re-share below a shared reference that is not a struct tail (`&( *r)[..]` for `r: &[T]`; `type_share_vplace_pshr(_root)` take `Sized`): copy the `&shr` value instead.
- **M4. Index split below a unique borrow that is not a value root.**
  `type_uniq_asslice_split_path_instr` and its siblings, and `type_uniq_slice_*_instr`, act
  on `p ◁ₗ{κ} AsSliceLty n ty (pctx_plug Ks …)`, i.e. only at `K = PUniq κ PHole` rooted at a
  value. Their conversion `vplace_conv_gen_uniq_asslice` is stated at `PUniq κ PHole` only.
  `type_unfold_vplace_asslice_instr` itself is general. Example: a local `p: &mut [T; n]`,
  i.e. `p ◁ₗown{m} UniqLty (AsSliceLty n t (SliceLty t)) κ`: `(*p)[i]` is missing.
  *Status: done* (item 7, merge `0b41266`, for one borrow on the path; nested: stage 2 of `rule-simplification.md`, branch `simplify-s2`): the rules `type_vplace_asslice_*_instr` (formerly `type_uniq_hole_asslice_*_instr`, `place_proj_cases.v`) apply at any hole below no shared reference, `pctx_uonly` is gone (an enclosing borrow folds a nested `UniqLty` with a slice-place referent back, `lty_uok`); `**w` for `w: &mut &mut [T; n]`: `examples/uniq_deep_proj.v` (`write_uniq_uniq_index`).
- **M5. Slices below `&uniq` other than directly below it** (deviation 1 of "owned indexing
  at any hole"). `pctx_usimple`/`pctx_esimple` admit slice steps only for one array or slice
  directly below the innermost borrow, followed by a simple context. `pctx_simple` is `False`
  on slice steps. So `(*p).f[i]`, `(*p)[i][j]` and `(*p)[i].g[j]` for `p: &mut _` are missing.
  *Status: done* (stage 2 of `rule-simplification.md`, branch `simplify-s2`): the fold-back is stated on the plugged place (`lty_uok`, slice places at any depth), `pctx_simple`/`pctx_usimple`/`pctx_esimple` are deleted, and `pu_index_uarr`/`pu_cindex_uarr` apply at any hole below no shared reference (P10 lifted). Examples `examples/uniq_deep_proj.v`: `( *w).f[i]` (read, write), `( *w)[i][j]`, `&mut ( *p).f[i]`, `( *p).f[i]` for `p: &mut S` in a box.
- **M6. Box as the whole referent of a unique borrow.** `vplace_conv_own_unfold` and
  `vplace_conv_own_fold` (`place_puniq.v`) require `pctx_uend K = None`. There is no
  `Uniq`-mode unfolding of an owned pointer, unlike structs and `&uniq`, which have both
  modes. So `**w` for `w: &mut Box<T>` is missing. `(*w).0.*` for `w: &mut (Box<T>, U)` is
  fine, because the box is then a field.
  *Status: done* for sized pointees (item 7, merge `0b41266`): `vplace_conv_own_unfold_uniq`, `vplace_conv_own_fold_uniq`, `type_unfold_vplace_own_any_instr`, `type_fold_vplace_own_any_instr` (`place_proj_cases.v`), used by `pu_own`.
- **M7 (done, "Outcome: M7"). Sharing the whole referent of a unique borrow while keeping it.** `pctx_sleaf`
  gives `False` at `PUniq κ PHole`, because there is no `Uniq`-mode `ShrBlocked`. Today
  `&*p` is done by resolving `p` (`downgrade`, `place_res_root.v`), which gives up the
  mutability for good, or by unfolding `T` first.
  Remaining ("Outcome: M7"): a unique-borrow place whose whole referent is shared-blocked cannot be resolved, dropped or mutably reborrowed (`type_borrow_vplace_uniq_fat` takes an `OfTy` hole) before it is unblocked.
- **M8. Runtime-index split below a shared reference that is not the root view.**
  `tctx_vplace_shr_split_path`/`join_path` act on `p ◁ₗ ShrLty …` only. The nested
  `type_change_(v|o)place_shr_instr` changes `lty_vin` purely but cannot consume
  `pi ◁ᵥ int_ty usize`. A `_gen` form, as `tctx_vplace_shr_change_gen` has, is missing.
  Constant splits are fine.
  *Status: done* (item 7, merge `0b41266`): `vplace_conv_gen_shr_ctx`, `type_change_vplace_shr_ctx_instr` (`place_proj_cases.v`), used by `pu_shr`.
- **M9. Projections inside a shared-blocked (or resolved) leaf.** The unfold rules need an
  `OfTy` leaf. This is derivable without new semantics: re-share the `ShrBlocked T β` leaf at
  `β` (`lty_sleaf_shrblk`) and project below the shared reference (§3.1).
  *Status: done* (rule-simplification.md stage 5): the share (`type_share_proj_instr`, already general in the leaf by `pctx_sleaf`) and the read `type_read_proj_shr_instr` (place_proj_rules.v; example `read_shrblk_field_index`, examples/place_proj.v). Writes and unique borrows inside a shared-blocked leaf are excluded (the leaf is shared).
- **M10. Variant projections (Downcast).** `PSum` steps in `K` are fine. Entering a variant
  needs the tag (`type_case_*`), so it is not an unfold. Out of scope.
  *Status: out of scope.*
- **M11. Specification normal forms.** No lemmas relate `pctx_get`/`pctx_set` of the split
  contexts (`take`/`drop`/`hd`, `array_to_list`, `parray_set`) to `xs !!! k` and
  `<[k := y]> xs`. Users case-split on concrete indices (`replace_at2_type`) or prove
  `insert_take_drop` by hand (`elem_mut_type`).
  *Status: done* (item 7, merge `0b41266`): `hd_take1_drop`, `set_take1_drop`, `proj_ctx_get`, `proj_ctx_set` (`place_proj_base.v`); example `replace_at_type` (`examples/place_proj.v`).
- **M12. Infrastructure.** There is no sequencing, `let` or framing combinator for
  `typed_instr`. Only `typed_instr_tr_impl` exists. Composition is done at `typed_body`
  level today (`type_seq`, `type_let`). Duplicating a `Copy` element exists
  (`copy_val_tctx_incl`).
  *Status: done* (item 7, merge `0b41266`): `typed_instr_seq`, `typed_instr_let`, `typed_instr_frame`, `typed_instr_incl_l`/`_r`, `typed_instr_of_incl`, `typed_instr_tr_eq` (`place_proj_base.v`), `typed_instr_frame_const` (`place_proj.v`).

Not missing, by user decision: strong (type-changing) writes below slice steps, and slices of
unsized elements.

---

## 2. Design of the projection sequence

### 2.1 Syntax

```coq
(* typing/place_proj.v (new; after place_slice_uniq.v, slice_uniq_place.v, slice_own_place.v) *)
Inductive proj :=
| PjField (i: nat)        (* field i of a struct (array_ty is a struct, but is indexed with PjIndex) *)
| PjDeref                 (* through own_ty / uniq_ty / shr_ty, chosen by the type *)
| PjIndex (pi: path)      (* runtime index into an array or slice: pi ◁ᵥ int_ty usize *)
| PjConstIndex (k: nat).  (* constant index, split at ConstLength k *)

Fixpoint proj_paths (pjs: list proj) : list path := (* the PjIndex paths, in order *)
(* The index elements of the type context, models zs : plist of Z *)
Definition proj_idx_tctx (pjs: list proj) : tctx (replicate (length (proj_paths pjs)) (intₛ usize)) :=
  (* pi ◁ᵥ int_ty usize for each pi ∈ proj_paths pjs *)
```

MiniRust's `PlaceExpr` projections have the same shape: `Field`, `Deref`, `Index(local)`,
`ConstantIndex`. `Downcast` is excluded (M10). If §13's struct unification (`GPField`) is
adopted, `PjField` elaborates to whatever the field step becomes; nothing else depends on it.

### 2.2 Elaboration: `proj_ctx`

```coq
Notation Kidx ty px w K :=   (* the element of a slice at px *)
  (PConcatR (SliceLty ty) (PConcatL (PElem w K) (SliceLty ty) (ConstLength 1)) px).

(* proj_ctx pjs lt K' ty g s o: unfolding the leaf lt along pjs gives pctx_plug K' (OfTy ty);
   g, s, o: the value of the hole, the update, and the bounds, in list normal form, as
   functions of the evaluated runtime indices ks (in the order of proj_paths pjs). *)
Inductive proj_ctx : list proj → ∀ {𝔄}, lty 𝔄 → ∀ {𝔅}, pctx 𝔅 𝔄 → type 𝔅 →
    (list nat → ~~𝔄 → ~~𝔅) → (list nat → ~~𝔄 → ~~𝔅 → ~~𝔄) → (list nat → ~~𝔄 → Prop) → Prop :=
| pj_nil {𝔄} (ty: type 𝔄) :
    proj_ctx [] (OfTy ty) PHole ty (λ _ x, x) (λ _ _ y, y) (λ _ _, True)
| pj_field {𝔄lb 𝔄 𝔄la 𝔅} L (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) pjs K (tyh: type 𝔅) g s o :
    proj_ctx pjs (OfTy ty) K tyh g s o →
    proj_ctx (PjField (length 𝔄lb) :: pjs) (OfTy (struct_ty L (tyb h++ ty +:: tya)))
      (PField L (hmap (λ _, OfTy) tyb) K (hmap (λ _, OfTy) tya)) tyh
      (λ ks x, g ks (phd (psepr x)))
      (λ ks x y, papp (psepl x) (s ks (phd (psepr x)) y -:: ptl (psepr x)))
      (λ ks x, o ks (phd (psepr x)))
| pj_own `{!Sized 𝔄} n (ty: type 𝔄) pjs K tyh g s o :
    proj_ctx pjs (OfTy ty) K tyh g s o →
    proj_ctx (PjDeref :: pjs) (OfTy (own_ty n ty)) (POwn n K) tyh
      (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
| pj_uniq `{!Sized 𝔄} κ (ty: type 𝔄) … : … (PjDeref :: pjs) (OfTy (&uniq{κ} ty)) (PUniq κ K) …
      (* uniq_bor_current / uniq_bor_set_current *)
| pj_shr κ (ty: type 𝔄) … : … (PjDeref :: pjs) (OfTy (&shr{κ} ty)) (PShr κ K) …
| pj_index_array n `{!ArrayLen n} (ty: type 𝔄) pi w pjs K tyh g s o :
    proj_ctx pjs (OfTy ty) K tyh g s o →
    proj_ctx (PjIndex pi :: pjs) (OfTy (array_ty n ty))
      (PAsSlice n ty (Kidx ty (VariableLength pi) w K)) tyh
      (λ ks x, g (tail ks) (array_to_list x !!! hd 0 ks))
      (λ ks x y, list_to_parray n (<[hd 0 ks := s (tail ks) (array_to_list x !!! hd 0 ks) y]>
                                     (array_to_list x)))
      (λ ks x, hd 0 ks < n ∧ o (tail ks) (array_to_list x !!! hd 0 ks))
| pj_index_slice (ty: type 𝔄) pi w pjs K tyh g s o :      (* only as the first projection: *)
    proj_ctx pjs (OfTy ty) K tyh g s o →                  (* a slice is never an OfTy leaf  *)
    proj_ctx (PjIndex pi :: pjs) (SliceLty ty) (Kidx ty (VariableLength pi) w K) tyh …
| pj_cindex_array … | pj_cindex_slice … .                  (* ConstLength k, no index path *)
```

(Sketch: implicit arguments and the exact array conversion functions as in `place_slice.v`.)
The default `w` of `PElem` is chosen by the solving tactic; the examples use `0%Z`.

The relation gives everything the rules need:

- **(a) The unfolded place and hole.** `K'`, with `pctx_plug (pctx_app K K') (OfTy ty) =
  pctx_plug K (pctx_plug K' (OfTy ty))` (`pctx_plug_app`). The siblings are `OfTy`
  (struct fields) and `SliceLty ty` (split parts), so `pctx_swf`/`pctx_osub`/`lty_esimple`
  hold by computation.
- **(b) The address.** `pctx_vexpr (pctx_app K K') p`, by the existing functions. For an
  index this is syntactically `e +ₗ vi * #sz` (`px_expr`). A lemma `proj_ctx_vexpr` restates
  it as `proj_expr pjs (pctx_vexpr K p)`, a MiniRust-like address: field offset, `Load MPtr`
  (or `Proj 0` of a fat root), `+ₗ i * #sz`. The user's program then reads naturally.
- **(c) The refinement get/set.** `g`, `s` and `o` are in list normal form (`!!!`,
  `<[_ := _]>`, bounds `k < n`), which is M11. The correctness lemmas are
  `proj_ctx_get : proj_idx_ok pjs ks → o ks x → pctx_get K' x = g ks x` and
  `proj_ctx_set : … → pctx_set K' x y = s ks x y`. Here
  `proj_idx_ok pjs ks := Forall2 (λ pi k, px_len (VariableLength pi) = k) (proj_paths pjs) ks`
  is exactly what the VD1 split transformers provide. The rules instantiate
  `ks := Z.to_nat <$> zs`, the models of the index elements. Specifications become
  `xs !!! Z.to_nat i` and `<[Z.to_nat i := v]> xs` with no `take`/`drop`.
- **(d) The availability.** The derivations need side conditions per step and per mode, in
  `proj_unfoldable` (§2.3) and `proj_bchain`/`proj_schain` (§2.4). They are decidable
  conditions on `K` and `pjs`, solved by `done`/`solve_typing`.

### 2.3 Options for the lemma layer

**(A) Derived rules over the relation (recommended).** Each new rule is proved by induction
on `proj_ctx`, as a composition of existing rules and of the new lemmas for M4, M6, M8, M11
and M12. No new semantics, no change to existing statements. Two derived *structural*
lemmas carry most of the work:

```coq
(* Unfold along pjs: the index elements are consumed into the place (VariableLength pi). *)
Lemma type_proj_unfold_instr E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} (T: type ℭ) pjs K' ty g s o k e :
  proj_ctx pjs (OfTy T) K' ty g s o → proj_unfoldable K pjs k →
  lctx_lft_alive E L (pctx_alv K (OfTy T) ⊓ ty_lft T) → skipn k = e →
  typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: proj_idx_tctx pjs) e
    (const +[p ◁ₗ pctx_plug (pctx_app K K') (OfTy ty)])
    (λ post '(x -:: zs), λ mask π, o (Z.to_nat <$> zs) (pctx_get K x.1) ∧
      (proj_idx_ok pjs (Z.to_nat <$> zs) → ∀ x', proj_same K x x' → post -[x'] mask π)).
(* Fold back (the converse), giving back the index elements at the models
   Z.of_nat (px_len (VariableLength pi)). *)
Lemma type_proj_fold_instr … .
```

- `proj_unfoldable K pjs k` encodes the coverage. Under `PctxOwnedPath K` (owned): everything
  but `PjDeref` of `&shr`, which switches to the shared mode. Below a shared reference:
  everything, with runtime indices only at the root view (M8). Below `&uniq`: fields and
  `&uniq`/`&shr` derefs; an index only if the array or slice is the whole referent of a
  value-root borrow (M4) and no slice step comes before it below that borrow (M5); no box at
  a whole referent (M6). `k` counts the `Skip`s: owned unfolds are `tctx_incl` (0 steps),
  `type_change_vplace*` take `Seq Skip Skip`.
- `proj_same K x x'`: equality up to the metadata of nested unique borrows. The fold of a
  `UniqLty (OfTy ty) κ` gives `uniq_bor_set_meta … d g idx` for any `d g idx`
  (`type_fold_vplace_uniq_instr`), and the value-root unfolds change nothing else.
- Each unfold is chosen by the current mode, and the owned forms are framed. Lifetimes: one
  condition at the start leaf. The per-step conditions follow because the lifetimes of a
  child type contain those of its parent (`ty_lfts` of a field, element or pointee ⊆ those of
  the parent, per step).

**(B) A computational elaboration with a generic semantic access lemma.** An accessor
`ofty_proj_acc` would open `ty_own T` along `pjs` at the iProp level (struct split, array
elements, box pointee, nested borrow bodies), give the bytes of the deep hole, and close at
`T` with the new value. The four rules would then be proved once each, like the base rules,
and none of M4–M6 or M8 would arise, since there is no intermediate place type. But
`proj_ctx` cannot be a function: `type 𝔄` is an opaque record, and whether `T` is
`struct_ty L tyl` cannot be decided. So (B) needs a syntactic type description or the
relation anyway. It would also redo the accesses of `pctx_acc.v` (nested borrow opening,
receipts, depths), which is about the size of `place_puniq.v` plus `place_pshr.v`. It is not
a derived rule, the risk is high, and it duplicates machinery. Keep it as a fallback only if
the gaps of (A) turn out to matter.

**(C) Tactics only.** A tactic `proj_unfold pjs` / `proj_fold pjs` would apply the existing
rules in the examples. It is the cheapest option, but it is not a lemma, which the user asks
for, and it gives no single statement to read. Two pieces of it are still useful as
complements: the solver for `proj_ctx`/`proj_unfoldable` (`solve_proj`, `repeat econstructor`
plus `done`), and the rewriting of `pctx_vexpr` to the program's address.

### 2.4 Blocking: unfold-and-leave or block the whole leaf

There are two choices for the place left behind by a shared or mutable borrow at a deep hole.

**(U) Unfold and leave.** `type_proj_unfold_instr`, then the base rule at
`pctx_app K K'`. The place stays unfolded with the deep leaf blocked:
`K[K'[Blocked ty α]]`. The index elements stay inside the place. The siblings stay
accessible, which is more than Rust allows and still sound. After `α` ends: the generic
unblock at the deep context (`unblock_tctx_vplace_deep` / `_uniq` / `_shr_deep` at
`pctx_app K K'`), then `type_proj_fold_instr`. Limits: those of `proj_unfoldable` (M4, M5,
M6, M8), so e.g. `&mut (*p)[i]` for a local `p: &mut [T; n]` is not available until M4 is
done.

**(W) Block the whole leaf.** This is the user's "blocks the entire slice": the result is
`K[Blocked T α]` (mutable) or `K[ShrBlocked T α]` (shared). It is derived by a *borrow chain*:

- *Mutable.* (1) `type_borrow_place_instr` at `K` borrows the whole leaf at `α`, giving
  `w ◁ᵥ &uniq{α} T` and `K[Blocked T α]` with the map entry `(pctx_vpath K, ξ_w)`. (2) The
  root chain on `w`. For each projection step: `type_uniq_to_vplace_instr`; unfold *one*
  level at `PUniq α PHole` (struct unfold; `type_unfold_vplace_uniq_instr`; asslice unfold
  plus the three root splits; `type_uniq_slice_to_vplace_instr` plus root splits for a
  `&uniq [T]` value); reborrow the child at `α` (`type_borrow_place_instr`); give up the
  parent. For fields and indices the give-up is `type_giveup_vplace_uniq_instr`: `lty_vok`
  holds, with `n ≠ 0` for `AsSliceLty`, and `lty_sbl` is `static`. For a deref, where every
  leaf is blocked, it is `tctx_drop_vplace_uniq` (`lty_blk_all`). Each give-up yields
  `fut parent π = prfn_den (lty_rfn …) π`, i.e. the parent's denotation with the child at
  `fut child`. At the end the last reborrow is the result `e`.
- *Shared.* (1) `type_share_place_instr` at `K` gives `w ◁ᵥ &shr{α} T` and
  `K[ShrBlocked T α]`. The same rule also covers a leaf that is already `ShrBlocked T β`
  (re-share, `α ⊑ β`, place unchanged) and any leaf below a `PShr` in `K` (place unchanged).
  (2) `tctx_vplace_unfold_shr`; unfold along `pjs` below the root `PShr`
  (`tctx_change_vplace_shr`, `tctx_vplace_shr_*`, any depth, pure); `type_share_place_instr`
  below the `PShr` (any leaf, at its folded type); forget the view.

Why (W) is the better derivation:

- Every step is at the root of a value borrow, so the chain never meets M4 or M5. Nested
  indices below `&uniq`, `(*p).f[i]` and `(*p)[i][j]` go through. For M6 it still needs
  the `Uniq`-mode box unfold, because the box would be the whole referent of the fresh borrow.
- The final type is simple, and after `α` the existing unblock rules give `K[OfTy T]` with
  `vπ (new leaf) π = π ξ_w` (`vplace_blk_fin`). No fold-back is needed.
- The program is pure address arithmetic plus `Skip`s: `&ᵘ e` is `Skip;; Skip;; OfLit e`
  and `&ˢ e` is `place_addr e`, so the intermediate borrows have no memory effect.

Costs of (W), with respect to the base rules:

- (i) The outlives condition is on the whole leaf, `ty_outlives_E T α`, which is stronger than
  the one on the element.
- (ii) `α` must be alive for a mutable chain. The inner reborrows are of whole referents and
  the give-ups need `α` alive. The base rule needs it only for a reborrow.
- (iii) A deref of `&uniq{β}` or `&shr{β}` in `pjs` needs `α ⊑ β`, from the function's
  well-formedness conditions, by `solve_typing`.
- (iv) The start must be a sized `OfTy T`, or `ShrBlocked` / below `PShr` for sharing. A
  slice-place start (`SliceLty`) cannot be blocked whole until M3. A whole `&uniq` referent
  cannot be shared whole until M7.
- (v) The final value of a mutable chain is at the level of denotations. This is the same as
  `elem_mut_m_type` (`fut s = <[i := fut e]> (vπ (cur s))`); for prophecy-independent types
  it is the value.

A third option, summarising an unfolded `K[K'[Blocked ty α]]` into `K[Blocked T α]` by a new
semantic lemma, would have to create the prophecy of the whole and lend the siblings. That is
what the chain does with existing pieces, so it is not needed.

### 2.5 Programs and composition

The derived rules are `typed_instr`s whose instruction is generated from the derivation:
- read: `skipn k1;; let: "r" := !ᶜ{m} a in skipn k2;; "r"`;
- write: `skipn k1;; a <-{m} pb;; skipn k2`;
- (W) borrows: `let: "w" := &ᵘ a0 in skipn k;; let: "w" := &ᵘ (a1 "w") in …` (chain).

They are stated with the premise style of `type_resolve_place_instr` (`skipn k = e`): the
relation determines the program, and the user's program is matched by `done`. This avoids
unifying a computed program with the program text. Composing these needs the small M12
combinators: `typed_instr_seq`, `typed_instr_let`, `typed_instr_frame` and
`typed_instr_tctx_incl_l/r`, proved by `wp_bind` and the definitions.

---

## 3. The four rules

Below, `x0 := pctx_get K x.1` and `ks := Z.to_nat <$> zs`. The index elements are returned
unchanged (`copy_val_tctx_incl` duplicates them before the chain consumes them). The
constructors `proj_bchain` and `proj_schain` are `proj_ctx` together with the per-step side
conditions of §2.4 (outlives, lifetime inclusions, `lty_vok`/`lty_blk_plain` of each one-step
place, no `&shr` deref for mutable chains).

### 3.1 Read copy

```coq
Lemma type_read_proj_instr {ℭ 𝔄 𝔅} `{!Sized 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K}
    (T: type ℭ) pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k1 k2 e :
  proj_ctx pjs (OfTy T) K' ty g s o → proj_unfoldable K pjs k1 →   (* k2: the folds *)
  PctxVSized (pctx_app K K') → PctxRead (pctx_app K K') →           (* by computation *)
  Copy ty → lctx_lft_alive E L (pctx_alv K (OfTy T) ⊓ ty_lft T) →
  proj_read_expr k1 k2 ty (pctx_vexpr (pctx_app K K') p) = e →
  typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: proj_idx_tctx pjs) e
    (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K (OfTy T) +:: proj_idx_tctx pjs)
    (λ post '(x -:: zs), λ mask π, o ks x0 ∧
       ∀ x', proj_same K x x' → post (g ks x0 -:: x' -:: zs) mask π).
```

- **Derivation.** `type_proj_unfold_instr`, then `type_read_place_instr` at `pctx_app K K'`
  (leaf `OfTy ty`, `κs = static`), then `type_proj_fold_instr`.
- **Final context.** Unchanged: the place is folded back, the index elements are given back.
- **Variants.** A leaf `ShrBlocked T β` (M9): re-share at `β`, read along the shared chain,
  forget, with the place unchanged; lifetime `β` alive. A leaf below a `PShr` in `K`: the
  same, without the share. Both are stage 3 (P9).

### 3.2 Write

```coq
Lemma type_write_proj_instr {ℭ 𝔄 𝔅} E L I p pb (K: pctx ℭ 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
    (T: type ℭ) pjs K' (ty: type 𝔅) g s o k1 k2 e Φ :
  proj_ctx pjs (OfTy T) K' ty g s o → proj_unfoldable K pjs k1 → proj_noshr pjs →
  resolve E L ty Φ → lctx_lft_alive E L (pctx_alv K (OfTy T) ⊓ ty_lft T) →
  proj_write_expr k1 k2 ty (pctx_vexpr (pctx_app K K') p) pb = e →
  typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: pb ◁ᵥ ty +:: proj_idx_tctx pjs) e
    (λ _, p ◁ₗ pctx_plug K (OfTy T) +:: proj_idx_tctx pjs)
    (λ post '(x -:: b -:: zs), λ mask π, o ks x0 ∧
       (Φ (g ks x0) π → ∀ x', proj_same K (pctx_set K x.1 (s ks x0 b), x.2) x' →
          post (x' -:: zs) mask π)).
```

- **Derivation.** Unfold, then `type_write_place_instr` with `pctx_wty_same`, then fold.
- **Final context.** Unchanged type, value updated through `s` (e.g.
  `<[Z.to_nat i := v]> xs`).
- **Restrictions.** Same-type writes only (P11). No `&shr` deref in `pjs` (`proj_noshr`).

### 3.3 Shared borrow

(W), the recommended form:

```coq
Lemma type_share_proj_instr {ℭ 𝔄 𝔅} `{!Sized ℭ} `{!Sized 𝔅} E L I p (K: pctx ℭ 𝔄)
    `{!PctxOSized K} `{!PctxVRoot K} `{!PctxRead K} α (lt lt': lty ℭ) (T: type ℭ) pjs
    (ty: type 𝔅) g o l e :
  proj_schain E L α pjs T ty g o l →
  pctx_sleaf E L K α lt T lt' → lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_alv K lt) →
  proj_share_expr pjs (pctx_vexpr K p) = e →
  typed_instr E L I (p ◁ₗ pctx_plug K lt +:: proj_idx_tctx pjs) e
    (λ v, v ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K lt' +:: proj_idx_tctx pjs)
    (λ post '(x -:: zs), λ mask π, o ks x0 ∧
       post ((l ks (pctx_vloc K (lty_size lt) x.1) x0, g ks x0) -:: x -:: zs) mask π).
```

- **Leaf cases** (by `pctx_sleaf`). An owned `OfTy T` becomes `ShrBlocked T α`. An existing
  `ShrBlocked T β` with `α ⊑ β` is unchanged. Below a `PShr` in `K`, any leaf at its folded
  type is unchanged. `l` is the location function (offsets, loaded pointers).
- **Derivation.** The share chain of §2.4.
- **Final context.** `K[ShrBlocked T α]`, which stays readable (`lty_rleaf`) and
  re-shareable. After `α`: `unblock_tctx_vplace_shr_deep` / `unblock_tctx_oplace_shr*`, at
  the same value (`x' = x`). No fold.
- **Not available.** The whole referent of a `&uniq` (M7), and slice-place starts (M3).

(U) form `type_share_proj_unfolded_instr`: unfold, then `type_share_place_instr` at the deep
hole. Output `K[K'[ShrBlocked ty α]]`. After `α`: `unblock_tctx_vplace_shr_deep` at
`pctx_app K K'`, then `type_proj_fold_instr`. It covers the M7 case: `&(*p)[i]` with
`p: &mut [T; n]` as a value root works today with (U), not with (W).

### 3.4 Mutable borrow

(W), the recommended form:

```coq
Lemma type_borrow_proj_instr {ℭ 𝔄 𝔅} `{!Sized ℭ} `{!Sized 𝔅} E L I p (K: pctx ℭ 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} α (T: type ℭ) pjs (ty: type 𝔅) g s o e :
  proj_bchain E L α pjs T ty g s o →
  elctx_sat E L (ty_outlives_E T α) → lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_alv K (OfTy T) ⊓ α) →
  proj_borrow_expr pjs (pctx_vexpr K p) = e →
  typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: proj_idx_tctx pjs) e
    (λ v, v ◁ᵥ &uniq{α} ty +:: p ◁ₗ pctx_plug K (Blocked T α) +:: proj_idx_tctx pjs)
    (λ post '(x -:: zs), λ mask π, o ks x0 ∧
       ∀ (mw: ~~ (uniq_borₛ ℭ)) (me: ~~ (uniq_borₛ 𝔅)),
         uniq_bor_current mw = x0 → uniq_bor_current me = g ks x0 →
         uniq_bor_future mw π = proj_dset s ks x0 (uniq_bor_future me π) π →
         post (me -:: (x.1, (pctx_vpath K, uniq_bor_ξi mw) :: x.2) -:: zs) mask π).
```

- `proj_dset s ks x0 y π` is `s ks` at the level of denotations, i.e. `s ks (vπ x0 π) y` up
  to the representation of `vπ`. For prophecy-independent types it is `s ks x0 y`. The
  lemma `proj_dset_den` is proved per step from the `prfn_den` of the one-step places.
- **Final context.** `K[Blocked T α]`, the whole leaf blocked. `mw` is the hidden whole
  reborrow, so the place's block map gets `ξ_w`. After `α`, the generic unblock
  (`unblock_tctx_vplace_deep` / `_uniq` / `unblock_tctx_oplace*`) gives `K[OfTy T]` with
  `vπ (new leaf) π = π ξ_w = uniq_bor_future mw π`. With the equation above this is "the old
  value with `fut e` at the projection", e.g. `<[Z.to_nat i := fut e]> xs`.
- **The user's example, sized.** `p ◁ₗown{n} UniqLty (OfTy (array_ty m t)) κ`, `K =
  POwn n (PUniq κ PHole)`, `pjs = [PjIndex vi]`, gives
  `p ◁ₗown{n} UniqLty (Blocked (array_ty m t) α) κ` and `e ◁ᵥ &uniq{α} t`. The derivation:
  reborrow at the whole referent (`type_borrow_vplace_uniq`); to vplace; asslice unfold; three
  root splits; borrow the element; give up.

The *root form* is useful on its own, for `IndexMut`, `&mut w.f[i]` with `w` given up, and
`fn f(w: &mut S) -> &mut T`:

```coq
Lemma type_borrow_proj_root_instr {ℭ 𝔅} `{!Sized ℭ} `{!Sized 𝔅} E L I w α (T: type ℭ) pjs
    (ty: type 𝔅) g s o e :
  proj_bchain E L α pjs T ty g s o → lctx_lft_alive E L α → proj_rborrow_expr pjs w = e →
  typed_instr E L I (w ◁ᵥ &uniq{α} T +:: proj_idx_tctx pjs) e
    (λ v, v ◁ᵥ &uniq{α} ty +:: proj_idx_tctx pjs)
    (λ post '(mw -:: zs), λ mask π, o ks (uniq_bor_current mw) ∧
       ∀ me, uniq_bor_current me = g ks (uniq_bor_current mw) →
         uniq_bor_future mw π = proj_dset s ks (uniq_bor_current mw) (uniq_bor_future me π) π →
         post (me -:: zs) mask π).
```

There is also a slice-value root, `w ◁ᵥ &uniq{α} (slice_ty t)` with `pj_index_slice` first
(`type_uniq_slice_to_vplace_instr` instead of `type_uniq_to_vplace_instr`). It is
`elem_mut`/`elem_mut_m` in one rule.

(U) form `type_borrow_proj_unfolded_instr`: unfold, then `type_borrow_place_instr` at the deep
hole. Output `K[K'[Blocked ty α]]`. After `α`: deep unblock, then fold. It is the only form
for slice-place starts: `b ◁ₗown{n} SliceLty t` (a `Box<[T]>`), and `s ◁ₗ{κ} SliceLty t`
when `s` must be kept and used after `α` (`set_elem`).

### 3.5 Coverage with the recommended plan

| Start | R/W (§3.1–3.2) | S (W) | B (W) | S/B (U) |
|---|---|---|---|---|
| owned path, any `pjs` without M1/M2 | yes | yes | yes | yes |
| value `&uniq` root, any `pjs` | one index level (M5) | M7 at the whole referent, else yes | yes | one index level |
| `&uniq` in memory (`POwn _ (PUniq κ PHole)`) | after M4, one level | M7 at the whole referent | yes | after M4 |
| below `&shr` | yes (M8 for nested runtime indices) | yes | — | — |
| `SliceLty` start (`Box<[T]>`, `&uniq [T]` value) | yes (owned / root) | M3 | M3 (root form: yes, consuming the value) | yes |
| `UniqLty (OfTy (slice_ty t))` in memory (user's literal) | M1 | M1 + M7 | M1 + M3 | M1 |

---

## 4. Decisions for the user

| # | Decision | Options | Recommendation |
|---|---|---|---|
| P1 | What a shared/mutable borrow at a projection leaves behind | (W) the whole leaf blocked: `K[Blocked T α]`/`K[ShrBlocked T α]`, by borrow chains; (U) unfolded with the deep leaf blocked, fold back after unblocking; both | **Both, (W) as the main rules** (`type_borrow_proj_instr`, `type_share_proj_instr`): it is the requested semantics and Rust's, avoids M4/M5, needs no fold-back. (U) is a thin composition of the unfold lemma and the base rule, needed for slice-place starts (M3) and for sharing a whole `&uniq` referent (M7). |
| P2 | The projection argument | (a) syntactic `list proj` + inductive elaboration `proj_ctx` (K' inferred); (b) the user writes `K'` (today's practice: siblings, defaults `w`, `plen`); (c) a function on a syntactic type description | **(a)**; (c) is impossible on `type` and would duplicate `syn_type` structure |
| P3 | Lemma layer | (A) derived rules over the relation; (B) a computational elaboration with a semantic deep accessor; (C) tactics only | **(A)**, with (C)'s solver tactic as a complement; (B) only if (A)'s gaps matter. (C) alone is not a lemma, which the request asks for. |
| P4 | Read/write: fold back | (a) fold back in the rule (place unchanged); (b) leave unfolded | **(a)** |
| P5 | Index elements `pi ◁ᵥ int_ty usize` | returned unchanged (duplicated by `copy_val_tctx_incl`); consumed (as the split rules) | **returned** in all four rules; consumed only in the (U) borrow forms (they live in the place until the fold) |
| P6 | Specification form | list normal forms `g/s/o` of `proj_ctx` (`!!!`, `<[_:=_]>`, bounds); `pctx_get/set K'` with `take`/`drop` | **normal forms**, with `proj_ctx_get/set` (M11) |
| P7 | The (W) mutable chain's strengthened side conditions | accept `ty_outlives_E T α`, `α` alive, `α ⊑ β` at derefs; or prove the element-level conditions only (needs a semantic summary lemma, §2.4) | **accept** (derived, and true in practice) |
| P8 | Missing cases fixed within this item | M4 (uend split), M6 (`Uniq`-mode box unfold/fold), M8 (nested shared `_gen`), M11, M12; M5 (deviation 1), M7 (`Uniq`-mode `ShrBlocked`); M1/M3 (item 3, B1) | **M4, M6, M8, M11, M12 now** (small, new lemmas only); **M5 and M7 later** (M5 matters only for read/write and (U) below `&uniq` with nested indices; M7 only for (W)-sharing a whole `&uniq` referent); **M1/M3 stay with item 3 / B1**: the user's literal slice example waits for them, its `[T; n]` analogue does not |
| P9 | Leaves other than `OfTy` at the start | `OfTy` only; plus `ShrBlocked T β` and below-`PShr` leaves for read and share (re-share route, M9) | **`OfTy` first; the shared ones in stage 3** (share gets them from `pctx_sleaf` for free) |
| P10 | Read/write below `&uniq` with nested indices before M5 | not supported; a scoped-lifetime variant (`Newlft`; (W) chain; access; `Endlft`; unblock) inside the instruction | **not supported** until M5. The scoped variant gives only denotation-level write specs and needs a `typed_instr` lifetime-scope lemma. |
| P11 | Strong (type-changing) writes through `pjs` | none; only for field/box paths | **none** (consistent with the 2026-11-08 decision on slice steps) |
| P12 | Program shape | instruction generated from the derivation, matched by a premise `proj_*_expr … = e` (as `type_resolve_place_instr`); a fixed instruction (`&ᵘ (deep address)` alone) | **premise style**. A single `&ᵘ (deep address)` would need (B). |

### Staged plan (with P1–P12 as recommended)

| Stage | Content | Size (lines) |
|---|---|---|
| 0 infrastructure | `typed_instr_seq/let/frame/tctx_incl` (M12); `proj`, `proj_ctx`, `proj_idx_tctx`, `proj_idx_ok`, `proj_ctx_get/set/vexpr` and the `Kidx` normal-form lemmas (M11); solver tactic | 400–600 |
| 1 missing unfold cases | M4: `vplace_conv_gen_uniq_asslice` and the root split rules at any `pctx_uend K = Some κ` (new `type_uniq_asslice_*_deep_instr`); M6: `vplace_conv_own_unfold_uniq`/`_fold_uniq` (as `vplace_conv_uniq_unfold_uniq`) and `type_(un)fold_vplace_own_uniq_instr`; M8: `type_change_vplace_shr_gen_instr` and nested shared split/join at a path | 500–900 |
| 2 read/write + (U) | `proj_unfoldable`, `type_proj_unfold_instr`, `type_proj_fold_instr`; `type_read_proj_instr`, `type_write_proj_instr`; `type_share_proj_unfolded_instr`, `type_borrow_proj_unfolded_instr`; examples (ports of `replace_at2`, `set_at`, `get_at2`, `slice_index` 1/3, `box_slice`) | 700–1100 |
| 3 (W) chains | `proj_bchain`/`proj_schain`, `proj_dset_den`; `type_borrow_proj_root_instr` (+ slice-value root), `type_borrow_proj_instr`, `type_share_proj_instr` (incl. `ShrBlocked`/below-`PShr` leaves, M9 read variant); examples: `&mut (*p)[i]` for a local `p: &mut [i32; 3]` with unblock after `α`, `&mut (*p).f[i].g` and `x[i][j]` below `&mut`, `elem_mut`/`elem_mut_m` as one rule, a shared `&(*b).f[i]` | 800–1300 |
| later | M5 (deviation 1: `pctx_esimple` through nested `PAsSlice`, nested fold equations in `pctx_acc_uniq_cpd`/`vroot_acc_uniq_cpd`) | 800–1500 |
| later | M7 (`Uniq`-mode `ShrBlocked`: interpretation, share at `PUniq κ PHole`, unblock, interplay with give-up/resolve) | 600–1200 |
| with item 3 / B1 | M1/M3: the user's literal `UniqLty (OfTy (slice_ty t))` example, whole-slice (W) borrows | (separate designs) |

Stages 0–3 total about 2400–3900 lines, mostly in one new file `typing/place_proj.v`, small
additions in `place_slice_uniq.v` and `place_puniq.v` (M4, M6), and new examples
`typing/examples/place_proj.v`. No existing statement changes. The interface report
(`tools/interface/manifest.txt`) gets the new rules.

---

## Outcome (stages 0–3, branch `deep-proj`, 2026-11-09)

Implemented with P1–P12 as recommended. No existing statement changed; all new rules are derived
(compositions of existing rules and of the new lemmas below); no `Admitted`, no new axiom.

**Files.**
- `typing/place_proj_base.v` (stage 0): the combinators of instructions (M12):
  `typed_instr_seq`, `typed_instr_let`, `typed_instr_frame`, `typed_instr_incl_l`,
  `typed_instr_incl_r`, `typed_instr_of_incl`, `typed_instr_tr_eq`; the syntax `proj`
  (`PjField`, `PjDeref`, `PjIndex pi`, `PjConstIndex k`), `proj_paths`, `idx_tctx`, `idx_vals`,
  `idx_models`, `idx_nonneg`, `proj_idx_ok`, `idx_tctx_ok`, `idx_tctx_facts`, `idx_models_eq`;
  the elaboration `proj_ctx pjs T K' ty g s o` (as in §2.2) with `proj_ctx_get`, `proj_ctx_set`
  (M11) and the list lemmas `hd_take1_drop`, `set_take1_drop`.
- `typing/place_proj_cases.v` (stage 1): M4 `uniq_hole_conv_asslice` and
  `type_uniq_hole_asslice_{split_path,split_const,join_path,join_const,subslice_to_array,array_to_subslice}_instr`
  (the root rules `type_uniq_asslice_*` are their instances at `K = PUniq κ PHole`, kept); M6
  `vplace_conv_own_unfold_uniq`, `vplace_conv_own_fold_uniq`, `type_unfold_vplace_own_any_instr`,
  `type_fold_vplace_own_any_instr` (an owned pointer at any hole, both modes); M8
  `vplace_conv_gen_shr_ctx`, `type_change_vplace_shr_ctx_instr`.
- `typing/place_proj.v` (stage 2): the one-step lemmas (`proj_field_unfold`/`_fold`, `proj_own_*`,
  `proj_uniq_*`, `proj_shr_*`, `proj_index_own_*`, `proj_cindex_own_*`, `proj_index_uarr_*`,
  `proj_cindex_uarr_*`, `proj_index_uslice_*`, `proj_cindex_uslice_*`), the view lemmas
  (`proj_ctx_fold`, `proj_ctx_nrc`, `proj_ctx_vin`, `proj_ctx_vin_pxok`, `idx_tctx_intro`), the
  relation `proj_unf`, `pctx_meq`, `proj_unf_get`, `proj_unf_set`, `type_proj_unfold_instr`,
  `type_proj_fold_instr`.
- `typing/place_proj_rules.v` (stages 2–3): the rules, `idx_tctx_dup`, the program helpers, and the
  tactics `solve_proj_unf`, `solve_proj_ctx`.
- `typing/examples/place_proj.v`: `replace_at_type` (a function: `x[i]` read and written with one
  rule each), and single instructions `read_field_index` (`x.f[i]`, `x: Box<S>`),
  `read_uniq_index` (`( *w)[i]`, root `w: &mut [i32; 3]`), `borrow_whole_index` (`&mut ( *p)[i]`
  for a local `p: &mut [i32; 3]`, blocking the array: the sized analogue of the user's example),
  `borrow_slice_unfolded` (`&mut ( *b)[i]` for `b ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α`, the
  user's example, (U) form), `share_shr_field_index` (`&s.f[i]`, root `s: &S`).

**The rules** (`place_proj_rules.v`; `ks := idx_vals zs`, `x0 := pctx_get K x.1`):
- `type_read_proj_instr`: `proj_unf E L K pjs T K' ty g s o eu ef → Sized 𝔅 → Closed [] p →
  PctxVSized (pctx_app K K') → PctxRead (pctx_app K K') → Copy ty → lctx_lft_alive E L (pctx_alv
  (pctx_app K K') (OfTy ty)) → (eu;; let: "r" := !ᶜ{ty_mty ty} (pctx_vexpr (pctx_app K K') p) in
  ef;; "r") = e → typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs)) e
  (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs)) (λ post '(x -:: zs),
  λ mask π, o ks x0 ∧ ∀ x1, pctx_meq K' K x.1 x1 → post (g ks x0 -:: (x1, x.2) -:: zs) mask π)`.
- `type_write_proj_instr`: input `p ◁ₗ K[OfTy T] +:: pb ◁ᵥ ty +:: idx`, program `eu;; addr <-{ty_mty
  ty} pb;; ef`, premises `PctxNoShr (pctx_app K K')`, `resolve E L ty Φ`, alive; transformer `o ks x0 ∧
  (Φ (g ks x0) π → ∀ x1, pctx_meq K' K (pctx_set K x.1 (s ks x0 b)) x1 → post ((x1, x.2) -:: zs))`.
- `type_share_proj_instr` ((W), P1): `proj_ctx pjs T K' ty g s o`, the conditions of
  `type_share_place_instr` at `K` for the leaf `lt` (`pctx_sleaf E L K α lt T lt'`: an owned
  `OfTy T` becomes `ShrBlocked T α`; a `ShrBlocked T β` with `α ⊑ β`, or a leaf below a `PShr` in
  `K`, is unchanged, P9) and at `PShr α K'`; program `let: "w" := &ˢ (pctx_vexpr K p) in &ˢ
  (pctx_vexpr (PShr α K') "w")`; output `v ◁ᵥ &shr{α} ty +:: p ◁ₗ K[lt'] +:: idx`; transformer `o ks
  x0 ∧ post ((pctx_vloc (PShr α K') _ (pctx_vloc K _ x.1, x0), g ks x0) -:: x -:: zs)`.
- `type_borrow_proj_instr` ((W), P1, P7): `proj_unf E L (PUniq α PHole) pjs T K' ty …`, the conditions
  of `type_borrow_place_instr` at `K` for `T` (`ty_outlives_E T α`, …) and at `PUniq α K'` for `ty`,
  `α` alive, and the give-up conditions (`lty_sbl`, `lty_is_cpd`, `lty_vok` of `K'[Blocked ty α]`, by
  computation); program `let: "w" := &ᵘ (pctx_vexpr K p) in proj_rborrow_expr eu (pctx_vexpr (PUniq
  α K') "w")`; output `v ◁ᵥ &uniq{α} ty +:: p ◁ₗ K[Blocked T α] +:: idx`; transformer `o ks x0 ∧ ∀ mw
  me, cur mw = x0 → cur me = g ks x0 → fut mw π = prfn_den (lty_rfn (pctx_plug K' (Blocked ty α)) x0
  [(pctx_vpath (PUniq α K'), ξ me)] []) π → post (me -:: (x.1, (pctx_vpath K, ξ mw) :: x.2) -:: zs)`.
  Variant: `type_borrow_proj_root_instr` (from `w ◁ᵥ &uniq{α} T`).
- (U) forms (P1): `type_share_proj_unfolded_instr`, `type_borrow_proj_unfolded_instr` (unfold, then
  `type_share_place_instr` / `type_borrow_place_instr` at `pctx_app K K'`; output
  `p ◁ₗ pctx_plug (pctx_app K K') lt'`; the index elements are consumed, P5).
- Index elements are given back unchanged in the read, write and (W) rules (P5), from their facts
  (`idx_tctx_facts`, `idx_tctx_dup`, the joins' models `idx_models` = the original models).

**Deviations.**
1. **Two relations.** `proj_ctx` (mode-independent, §2.2) is used below a shared reference (the view is
   changed along the whole rest at once) and by `type_share_proj_instr`. The unfolding and folding use
   `proj_unf E L K pjs T K' ty g s o eu ef`, which has the same `K'`, `g`, `s`, `o` but whose
   constructors are the unfolding steps by the mode of the hole (owned, below a unique borrow,
   below a shared reference) with their side conditions, and which gives the programs `eu`, `ef`.
   This replaces `proj_unfoldable` and the program functions `proj_*_expr` of §2.3/§2.5 (P12: the
   premise `… = e` matches the user's program).
2. **Steps covered by `proj_unf`.** A field (below no shared reference), the pointee of an owned
   pointer (also the whole referent of a unique borrow, M6), the referent of a unique borrow, the
   referent of a shared reference (then a view), an element of an array in an owned place, and of an
   array or a slice that is the whole referent of the only unique borrow on the path (M4); constant
   indices likewise. Not covered: an index below a unique borrow that is not its whole referent (M5,
   P10), the slice at the root of a `Box<[T]>` (`tctx_oplace_ofty_to_slice` resets the block map of
   the place, which the composed statement keeps), a projection starting below a shared reference
   in `K` (P9; for sharing, `type_share_proj_instr` covers it), and variants (M10).
3. **The (W) mutable borrow is not a per-step chain.** It reborrows the whole leaf
   (`type_borrow_place_instr`), makes the reborrow a place, unfolds it along `pjs` at `PUniq α PHole`
   (`proj_unf`), borrows the projected place, and gives the reborrow up once
   (`type_giveup_vplace_uniq_instr`). So it has the coverage of `proj_unf` at the root of a borrow: M5
   applies (the chain of §2.4 would avoid it, at the cost of a give-up and a denotation lemma per step).
   The final value is at the level of denotations, as the give-up states it (`prfn_den (lty_rfn
   (K'[Blocked ty α]) …)`); the normal form `proj_dset` of §3.4 is not provided.
4. **The (W) shared borrow is one view change**, not a chain: the whole leaf is shared, the new reference
   viewed (`tctx_ty_to_vplace`, `tctx_vplace_unfold_shr`), the view changed along `pjs` at once
   (`tctx_vplace_shr_change_gen`, consuming and giving back the index elements), the projected place
   shared at `PShr α K'`, the view dropped.
5. **Value after the folding back: `pctx_meq K' K x x'`** (a fixpoint on `K'`): `x' = x` up to the
   metadata (`uniq_bor_set_meta`) of the unique borrows unfolded along `K'`; without them it
   computes to `x' = x`. It replaces `proj_same`.
6. **Extra premises.** `Closed [] p` (and `Closed [] pb`): the derived instructions sequence the access
   after the unfolding, and the continuation of a sequence must be closed (the existing single-step
   rules evaluate the path instead). The index steps need `Inhabited (~~𝔄)` for the elements (the
   default value of `PElem` is `inhabitant`, and `!!!`). `Sized` of the projected type is an explicit
   premise after the relation (so that instance search does not run on an unknown type).
7. **Not provided:** the slice-value root of the (W) borrow (`w ◁ᵥ &uniq{α} (slice_ty t)`;
   `type_uniq_to_vplace_instr` needs `Sized`), the read variant below a shared-blocked leaf (M9), M5
   and M7 (P8: later), and the (W) form of the user's literal slice example (D1).
8. The programs are sequences of `Skip`s, `#☠` and the access (step counts are irrelevant).

**Decision D1 (open): the user's literal example in the (W) form.** From `p ◁ₗown{n} UniqLty (OfTy
(slice_ty t)) κ`, `&mut (*p)[i]` blocking the whole slice first reborrows the whole slice referent of
the fat pointer node (`type_borrow_place_instr` at `K = POwn n (PUniq κ PHole)`), which needs
`Sized` (case M3 at a unique borrow; B1 (b) did it at owned roots only; deviation 2 of B1 (b),
deviation 5 of item 3). Options:
- (a) A fat reborrow of the whole referent of a nested unique borrow: `type_borrow_vplace_uniq` for an
  unsized referent, program `&ᵘ` of the fat pointer (the load of the node without `Proj 0`), via
  `vroot_acc_gen` and the fat cells of item 3; then the (W) rule takes a slice-value root form
  (`type_uniq_slice_to_vplace_instr` + `pu_index_uslice`-like root splits). About 200–300 lines of
  Iris, a copy of `type_borrow_vplace_uniq` with the fat address and cells.
- (b) Keep the (U) form for slices (done: `borrow_slice_unfolded`): the element is blocked, the rest of
  the slice stays accessible (sound, more than Rust allows); after `β` the generic unblocking and
  `type_proj_fold_instr` give back `K[OfTy (slice_ty t)]`.
- (c) Do (a) together with M3 at a unique root (`&mut *s`, `&*s` for `s ◁ₗ{κ} OfTy (slice_ty t)`), which
  needs the same proof.
Recommendation: **(c)**, as a follow-up item (it is M3 for unique borrows, which P8 assigned to
item 3 / B1; it is not a derived rule); until then (b).

## Outcome: D1 (c), mutable half (branch `fat-uniq-holes`, 2026-11-10)

Implemented as approved: a whole-referent reborrow of an **unsized** referent of a unique
borrow, at a value root (`&mut *s` for `s ◁ₗ{κ} OfTy (slice_ty t)`) and at a nested fat pointer
node (`p ◁ₗown{n} UniqLty (OfTy (slice_ty t)) κ`), and the (W) form of the user's literal
example in one rule.

**The pointer to the whole referent** (`lpath.v`, `pctx_acc.v`). `pctx_fexpr K e` (the value of
the last pointer of `K`, loaded from its cell at `ptr_mty (syn_kind 𝔅)`, i.e. a fat pointer for a
slice, without the final `Proj 0`) and `pctx_vfexpr K e` (from the value `e` of the root
pointer: `e` itself for `K = PUniq κ PHole`, else `pctx_fexpr` below the root). For `pctx_uend K
= Some κ`: `pctx_vexpr K e = shr_root_expr 𝔅 (pctx_vfexpr K e)` (`pctx_vexpr_vfexpr`, syntactic),
so for a sized hole the two programs coincide (`pctx_vexpr_vfexpr_sized`). Evaluation:
`wp_ptr_vload`, `wp_pctx_fptrs`, `wp_pctx_vfptrs` (the value is `ptr_value (pctx_vloc K n x)
(syn_pmeta (pctx_get K x))`). Validity: `pctx_ptrs_uend_valid`, `pctx_vptrs_uend_valid` (the
referent is at a valid range of `syn_vbsize`), and `ty_vvalid_intro_vbsize` with the new
`syn_vsized 𝔄` (`true` but for slices of unsized elements, which have no valid pointers; for a
sized type by `syn_vsized_sized`). `pctx_fat_uend`, `pctx_vfat_uend`: such a hole is not at an
owned fat position (it is in `Uniq` mode, where leaves are value-dependent already).

**Rules** (`place_puniq.v`).
- `type_borrow_vplace_uniq_fat E L I p α κ K ty`: `syn_vsized 𝔅 → pctx_uend K = Some κ →
  lctx_lft_alive E L (pctx_alv K (OfTy ty) ⊓ α) → lctx_lft_incl E L α (pctx_blft K) →
  elctx_sat E L (ty_outlives_E ty α) → typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)]
  (&ᵘ (pctx_vfexpr K p)) (λ w, +[w ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug K (Blocked ty α)]) (same
  transformer as `type_borrow_vplace_uniq`)`. No `Sized`. Its proof is the former proof of
  `type_borrow_vplace_uniq` with `vroot_acc_gen`, the fat pointer (`wp_pctx_vfptrs`, the fat cell
  `ptr_vcell` of item 3) and the validity above; the reborrow's body keeps the root bytes at the
  fixed metadata (`uniq_restored_settle'` now also returns `syn_pmeta x = syn_pmeta x₀`).
- `type_borrow_vplace_uniq` (same statement as before) is now derived from it
  (`pctx_vexpr_vfexpr_sized`).
- `type_borrow_place_fat_instr`: the statement of `type_borrow_place_instr` without `Sized`, with
  the premise `pctx_bok K := syn_sized 𝔅 ∨ syn_vsized 𝔅 ∧ is_Some (pctx_uend K)` and the program
  `&ᵘ (pctx_bexpr K p)`, `pctx_bexpr K e := if syn_sized 𝔅 then pctx_vexpr K e else pctx_vfexpr
  K e` (`pctx_bexpr_sized`).
- Unblocking: `unblock_tctx_vplace_uniq` and `unblock_tctx_oplace_uniq` lose their `Sized 𝔅`
  (same statements otherwise): the metadata of the restored value is that of the blocked
  refinement (`ofty_uniq`).
- `type_uniq_to_vplace_instr`, `tctx_vplace_fold_uniq`, `tctx_vplace_to_uniq` (`vplace.v`) lose
  their `Sized 𝔄`: a unique borrow of any referent is a place with an `OfTy` leaf and back (the
  value of the root is the fat pointer `ptr_value l (syn_pmeta x)`).

**Deep projections** (`place_proj_rules.v`).
- `type_borrow_proj_root_instr`: `Sized 𝔄` dropped (from `type_uniq_to_vplace_instr`).
- `type_borrow_proj_instr`: `Sized ℭ` replaced by `pctx_bok K`, and its program is `let: "w" :=
  &ᵘ (pctx_bexpr K p) in …` (was `pctx_vexpr K p`; for a sized `ℭ` the two are equal by
  computation, `pctx_bexpr_sized`; the existing example needed only `by left` for the new
  premise). The slice-value-root step needed no new `proj_unf` constructor: below the fresh
  reborrow `w ◁ₗ{α} OfTy (slice_ty t)` (from `type_uniq_to_vplace_instr`, now unsized), the
  existing `pu_index_uslice` unfolds the slice at `PUniq α PHole`.

**Examples.**
- `typing/examples/place_proj.v`: `borrow_slice_whole` replaces `borrow_slice_unfolded`: from
  `vb ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α`, `&mut ( *vb)[i]` in one rule
  (`type_borrow_proj_instr` at `[PjIndex vi]`), program `let: "w" := &ᵘ (Load Na1Ord (ptr_mty
  MKLen) vb) in …`, result `vb ◁ₗown{16} UniqLty (Blocked (slice_ty i32t) β) α` and `&uniq{β}
  i32t` (the element `i`, `i < length`).
- `typing/examples/uniq_slice_whole.v` (new): `set_whole_type`, `fn set_whole(s: &mut [i32], i,
  v) -> &mut [i32] { { let r = &mut *s; r[i] = v; } s }`: `s` made a place, `&mut *s` by
  `type_borrow_vplace_uniq_fat` (program `&ᵘ s`), `r[i] = v` through the slice place of `r`, `r`
  dropped, `*s` unblocked, `s` folded back and returned. Specification: `i < length`, and the
  returned borrow has current value `<[i := v]> xs` and the future of `s`.

**Statement changes** (all weakenings but one program): `type_uniq_to_vplace_instr`,
`tctx_vplace_fold_uniq`, `tctx_vplace_to_uniq`, `unblock_tctx_vplace_uniq`,
`unblock_tctx_oplace_uniq`, `type_borrow_proj_root_instr` lose `Sized`;
`type_borrow_proj_instr`: `Sized ℭ` → `pctx_bok K` and the program `pctx_vexpr K p` →
`pctx_bexpr K p`; internal: `uniq_restored_settle'` returns the metadata equation.

**Not done.**
1. **The shared half (`&*s`, `(&*s).len()`, and `type_share_proj_instr` without `Sized ℭ`).**
   There is no sized shared counterpart to generalize: sharing the whole referent of a unique
   borrow while keeping it is missing case M7 (`pctx_sleaf (PUniq κ PHole) = False`, because a
   `ShrBlocked` leaf has no `Uniq`-mode interpretation of its own: `leaf_uniq` reads it as an
   unblocked body). This needs a decision, below. `type_share_proj_instr` keeps `Sized ℭ` (its
   unsized case at an owned fat position, `&( *b)[i]` for `b: Box<[T]>`, would follow from G5's
   fat-hole share of `layout-meta-and-slices.md` and is listed there).
2. The unsized whole-referent borrow at an owned fat position is not part of `pctx_bok`
   (`type_borrow_oplace_root_instr` covers the root; tails are G5).

## Decision M7 (decided (b), 2026-11-10): sharing the whole referent of a unique borrow

`&*s` for `s ◁ₗ{κ} OfTy T` (and at a nested node `p ◁ₗown{n} UniqLty (OfTy T) κ`), keeping `s`:
the generic `type_share_place_instr` refuses the hole `PUniq κ PHole`, for sized and unsized `T`
alike. Options:
- (a) **Reborrow and downgrade.** The share is `type_borrow_vplace_uniq_fat` at `α` followed by a
  value-level downgrade `w ◁ᵥ &uniq{α} T ⇒ w ◁ᵥ &shr{α} T` (RustHornBelt's share of a mutable
  reference: the reborrow's prophecy is resolved to its current value, `α` alive). The place
  becomes `K[Blocked T α]` (not `ShrBlocked`), and after `α` its value is the current one (the
  resolution). About 150–250 lines (the downgrade, from the body's borrow and `ty_share`).
  Loses: reading `*s` while `&*s` is alive, and re-sharing (`lty_sleaf_shrblk`).
- (b) **A `Uniq`-mode shared-blocked leaf.** `leaf_uniq` gets a `PatShrBlocked α` case: the body
  of the borrow lent to `α` and shared (guards of its bytes and `ty_shr` at `α`, as
  `rshr_blocked_owned`), the inheritance giving back the body. `pctx_sleaf (PUniq κ PHole)`
  becomes `lty_sleaf`, so the generic `type_share_place_instr` (and `type_share_proj_instr`)
  apply, with reads and re-shares while shared, as at owned leaves. Costs a new leaf case in
  every lemma about `Uniq` leaves (fold/unfold, unblocking, resolution and views of resolved
  places): an estimated 500–900 lines.
- (c) Keep today's route (resolve `s` for good, `downgrade` of `place_res_root.v`, or unfold `T`).

Recommendation: **(b)**: it is the Rust semantics (`*s` stays readable while shared), it reuses
the generic share rule and its unblocking, and it makes the shared half of D1 (c) the instance of
`type_share_place_instr` at `PUniq κ PHole` (with `pctx_vfexpr` for an unsized referent as for the
borrow). (a) is the cheap alternative if reads while shared are not needed.

## Outcome: M7 (b) and the shared half of D1 (c) (2026-11-10)

Branch `uniq-shr-blocked` (from `memory-model` at `31fb1fa`), merged into `memory-model` as `cba0e6e`.

**The `Uniq`-mode shared-blocked leaf** (`ltype.v`). `leaf_uniq` gets the case
`PatShrBlocked α => if c then ofty_uniq … else shr_blocked_uniq κ ξi ty α lr d g tid l`, with

```coq
Definition shr_blocked_uniq κ ξi ty α lr d g tid l :=
  ∃ x, place_rfn_rel lr x ∗ ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr) ∧ pm_valid (syn_pmeta x)⌝ ∗
    vbytes_shr α (g+1) ty l x ∗ ty.(ty_shr) α x d g tid ∗ ty.(ty_gho_pers) x d g tid ∗
    ([†α] ={lazyB}=∗ ∃ idx, uniq_body ty x ξi d g idx κ tid l).
```

i.e. the components of `rshr_blocked_owned` (value-dependent bytes, so also for a slice), with the
body of the borrow as the inheritance, at the same value and depths. It is produced by
`uniq_body_share` (`place_shr.v`): the token of the body (pinned to the current value by the half
of its ghost state at the trivial state) is borrowed at `α`, and its structural sharing
(`proph_bor_tok_share_gen`, exactly as the sharing predicate of `&uniq{κ} ty`) gives a borrow of
the payload at `α ⊓ κ`, whose bytes become a guard and whose ownership is shared (`ty_share`, `d`
steps paid with credits); `α ⊑ κ` (from `α ⊑ pctx_blft K`) shortens both to `α`. No new ghost
state, no change of the cell of the borrow (it stays at the trivial state: the borrow, not its
contents, is lent), no resolution of a prophecy.

**Rules.**
- `pctx_sleaf`: `PUniq _ K => pctx_sleaf E L K α` (the case `PUniq κ PHole` is `lty_sleaf … true`,
  as at owned leaves); `pctx_sleaf_uniq` is deleted, `pctx_sleaf_noshr` loses its conjunct
  `pctx_uend K = None`.
- `type_share_vplace_uend` (new, `place_share.v`): `syn_vsized 𝔅 → pctx_uend K = Some κ →
  elctx_sat E L (ty_outlives_E ty α) → lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L
  (pctx_alv K (OfTy ty) ⊓ α) → typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (&ˢ (pctx_vfexpr K
  p)) (λ w, +[w ◁ᵥ &shr{α} ty; p ◁ₗ pctx_plug K (ShrBlocked ty α)]) (…as type_share_vplace_noshr…)`,
  and `type_share_vplace_uend_shrblk` (re-share of `ShrBlocked ty β` at `α ⊑ β`). The generic
  `type_share_place_instr` (same statement) dispatches to them for `pctx_uend K = Some κ` (sized:
  `pctx_vexpr_vfexpr_sized`).
- Reads (`place_read.v`): the `Uniq`-mode branch of `wp_vplace_racc_noshr` reads a shared-blocked
  whole referent from its sharing (as in `Owned` mode); `lty_rleaf_uniq` (a shared-blocked leaf
  in `Uniq` mode is an unblocked one) was false now and is deleted. `type_read_place_instr`
  (same statement) reads `*s` while `&*s` is alive.
- Unblocking: `unblock_tctx_vplace_shr_deep` and `unblock_tctx_oplace_shr_deep` lose their premise
  `pctx_uend K = None` (`unblock_shr_blocked_kind`, new: either mode); the value is unchanged
  (`x' = x`).
- `leaf_uniq_unblock` (the fold of nested unique borrows after the outer pattern lifetime) gains the
  case. The other lemmas about `Uniq` leaves (fold/unfold, reborrow, resolution, views of resolved
  places) needed no change: they are stated at `OfTy`/`Blocked` leaves, or go through
  `leaf_uniq_unblock`/`ltype_uniq_unblock_fold`. Not supported (unchanged): resolving or dropping a
  unique-borrow place whose whole referent is shared-blocked (unblock first), and reborrowing it
  mutably (`type_borrow_vplace_uniq_fat` takes an `OfTy` hole).

**The shared half of D1 (c), and G5 item 5** (`place_fat.v`).
- `type_share_vplace_fat_instr` (new): the generalization of `type_share_oplace_fat_instr` (now
  its `POwn` instance, same statement) to a tail path below either root pointer (`pctx_vtail`), as
  `type_borrow_vplace_fat_instr` for the borrow: `&s.data` for `s: &mut S` (G5 item 5).
  `type_share_vplace_fat_shrblk` (new): its re-share.
- `pctx_sok K := syn_sized 𝔅 ∨ pctx_noshr K ∧ pctx_bok K` and
  `type_share_place_fat_instr E L I p K α lt ty lt' : pctx_sok K → pctx_sleaf E L K α lt ty lt' →
  lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_alv K lt) → typed_instr E L I
  +[p ◁ₗ pctx_plug K lt] (&ˢ (pctx_bexpr K p)) (…as type_share_place_instr…)` (class premises
  `PctxOSized K`, `PctxVRoot K`, `PctxRead K`, as `type_share_place_instr`): one rule for sized
  leaves anywhere, and, below no shared reference, the unsized whole referent of a unique borrow
  (`&*s`, root or nested node) and leaves with a length on tail paths.
- `type_share_proj_instr` (`place_proj_rules.v`): `Sized ℭ` → `pctx_sok K`, and its program
  `let: "w" := &ˢ (pctx_vexpr K p) in …` → `&ˢ (pctx_bexpr K p)` (equal for a sized `ℭ`; the
  existing example needed `by left`), as was done for `type_borrow_proj_instr`.

**Examples** (`typing/examples/uniq_shr_blocked.v`, new).
- `read_while_shared_type`: `fn read_while_shared(s: &mut i32) -> (&mut i32, i32, i32) { let (b, c)
  = { let r = &*s; let r2 = &*s; let b = *s; let c = *r2; (b, c) }; (s, b, c) }`: `&*s`
  (`type_share_place_instr` at `PUniq κ PHole`), a re-share, a read of `*s` while shared, a read
  through the re-share, `β` ended (`unblock_tctx_vplace_shr_deep`), `s` returned with its current
  value and future unchanged.
- `len_then_write_type`: `fn len_then_write(s: &mut [i32], i, v) -> (&mut [i32], usize) { let n = {
  let r = &*s; r.len() }; s[i] = v; (s, n) }`: the share of the whole slice is
  `type_share_place_fat_instr` (program `&ˢ s`, the fat pointer), `r.len()` is
  `type_slice_len_instr`; after `β`, `s[i] = v` through the slice place of `s`. Specification:
  `i < length`, the returned borrow has the current value `<[i := v]> xs` and the future of `s`, and
  `n = length xs`.
- `share_tail_uniq` (`typing/examples/tstruct_uniq_fat.v`): `&s.data` keeping `s` for
  `s: &mut S` (G5 item 5), `type_share_place_fat_instr` at the tail hole, program the fat pointer
  `MkTuple [Proj 0 s +ₗ #S_data_offset; Proj 1 s]`.
- `share_slice_whole_index`: the user's literal slice example in the shared whole-blocking form,
  `&( *p)[i]` from `p ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α` (`type_share_proj_instr`, program
  `let: "w" := &ˢ (Load Na1Ord (ptr_mty MKLen) p) in &ˢ (…[i] of "w")`), leaving
  `p ◁ₗown{16} UniqLty (ShrBlocked (slice_ty i32t) β) α`.

**Statement changes.** Weakenings: `unblock_tctx_vplace_shr_deep`, `unblock_tctx_oplace_shr_deep`
(no `pctx_uend K = None`), `type_share_proj_instr` (`Sized ℭ` → `pctx_sok K`; and its program, see
above), `pctx_sleaf` (accepts `PUniq κ PHole`), so `type_share_place_instr` and
`type_share_proj_unfolded_instr` apply at the whole referent of a unique borrow. Definitions:
`leaf_uniq` (the new case). Internal: `pctx_sleaf_noshr` (one conjunct less), `pctx_sleaf_app`.

**Deleted.** `pctx_sleaf_uniq`, `lty_rleaf_uniq`. The `downgrade` route (`place_res_root.v`) is not
superseded: it gives the shared reference for the whole lifetime of the borrow, giving the borrow
up (Rust's `&*x` returned at `'a`); M7 shares at an `α` while the borrow is kept.

**Remaining.** Resolution of a unique-borrow place with a shared-blocked whole referent (e.g. a
function returning while `&*s` is still alive at a local lifetime is not needed: the lifetime ends
first); the unsized whole-referent share at an owned fat position is `type_share_oplace_root_instr`
(not part of `pctx_sok`, as for the borrow); the other items of G5 ("Outcome: G5 stage 3", items
1–4; done in "Outcome: G5 stage 4" of `layout-meta-and-slices.md`, with what remains there).

## Outcome: constant tail indices (branch `const-tail-proj`, 2026-11-15)

`b.data[2]` (a constant index into the slice tail of a struct `S` with an unsized `[T]` last field)
now has a direct projection at every root where the runtime-index tail projection
(`pu_tindex_own`/`pu_tindex_uniq`, G5 stage 4) applies. No design decision was needed.

- `proj_unf` gains `pu_tcindex_own` (the tail of `OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty]))`
  at `POwn m K0`, `PctxOwnedPath K0`, `pctx_fat K0 true = true`) and `pu_tcindex_uniq` (the whole
  referent of a unique borrow at any depth, `is_Some (pctx_uend K)`), at `PjField (length 𝔄l) ::
  PjConstIndex k :: pjs`, context `GPField SL true (hmap OfTy tyl) (Kidx ty (ConstLength k)
  inhabitant K') +[]`; their bounds are `k < length (pctx_get (Ktail SL tyl) x)`. Their steps
  `proj_tcindex_own_unfold`/`_fold` and `proj_tcindex_uniq_unfold`/`_fold` (`place_proj.v`) are
  those of the runtime index with the first split a constant one
  (`type_vplace_slice_split_const_instr`/`_join_const_instr` at `k`, no index element).
  `solve_proj_unf` tries them. The generic rules (`type_read_proj_instr`, `type_write_proj_instr`,
  `type_borrow_proj_instr`, the unfolded forms) apply unchanged.
- Below a shared reference nothing was missing: the view elaboration `proj_ctx` already has
  `pj_field` at `u = true` and `pj_cindex_slice`, so `pu_shr`, `type_share_proj_instr` and
  `type_read_proj_shr_instr` reach `s.data[2]` for `s: &S` (only examples were missing).
- Examples (`examples/tstruct_proj.v`): `read_box_tail_cindex`, `write_box_tail_cindex`
  (`b: Box<S>`), `read_uniq_tail_cindex`, `write_uniq_tail_cindex` (root `s: &mut S`),
  `borrow_uniq_tail_cindex` (`&mut ( *p).data[2]` for a local `p: &mut S`), `read_shr_tail_cindex`
  (root `s: &S`, `type_read_proj_shr_instr`), `read_local_shr_tail_cindex` (local `p: &S`,
  `type_read_proj_instr` with `pu_shr`).
- Statement changes: none of the existing rules; `proj_unf` has two more constructors (an
  inductive, so a consumer that destructs it would see them; none outside `place_proj.v`).

## Decision Q1 (decided (a), 2026-11-22): single-access programs for the projection rules

Branch `proj-pexpr` (from `memory-model` at `28e5311`). Request: every projection rule takes
the form of one access at the place expression of the composed path, e.g.
`type_read_proj_shr_instr` becomes `!ᶜ{ty_mty ty} (pe_addr …)` with no intermediate share and no
`let`. Leading `skips n` are allowed (for credits and receipts). The intermediate steps (shares,
unfolds) become ghost steps inside the proofs.

### Q1.1 The place expression

Proposal: `proj_place K K' p := pctx_place (pctx_app K K') (PELocal p)`. By `pctx_place_app`
this is `pctx_place K' (pctx_place K (PELocal p))`. Reads and writes use `pe_addr (proj_place
K K' p)` (this is `pctx_vexpr (pctx_app K K') p`). Shares and borrows use
`pe_ptr (proj_place K K' p)`. For the (W) rules, `K'` lies below the whole leaf. The intermediate
program of today is `pctx_place K' (PEDeref (syn_kind ℭ) (PELocal (pctx_vptr K p)))`, which is
MiniRust's `*&raw (place K)` followed by `K'`. In both `pe_addr` and `pe_ptr` it is equal to
`proj_place K K' p` in the following cases:
- the type `ℭ` is sized (`pe_ptr_thin`; the proof is by computation for concrete contexts);
- the hole of `K` is the whole referent of a pointer, so its place is `PEDeref MKLen _` and
  `Proj 0 (pe_load …) = pe_addr`.

When the leaf is on a fat tail path (`pctx_sok`, the tail disjunct), the two are equal only up
to pure steps: `Proj 0 (widen v #o)` against `pe_addr q +ₗ #o`. A small WP lemma covers that
case. Every projection can be expressed this way, including a deref of a fat `&shr [T]` or
`&uniq [T]` (`PEDeref MKLen` loads the fat pointer). So the expressiveness problem that the
request anticipated does not arise.

### Q1.2 The obstacle: conversions after the access

The rules are compositions of `typed_instr`s, and some of these compositions run steps after
the access:

| rule | today | after the access |
|---|---|---|
| `type_read_proj_instr` | `eu;; let: "r" := !ᶜ{m} (pctx_vexpr (pctx_app K K') p) in ef;; "r"` | the folds `ef` |
| `type_write_proj_instr` | `eu;; pctx_vexpr (pctx_app K K') p <-{m} pb;; ef` | the folds `ef` |
| `type_borrow_proj_root_instr` | `let: "e" := (Skip;; eu;; &ᵘ a) in (Skip;; #☠);; "e"` | the give-up (`type_giveup_vplace_uniq_beq_instr`) |
| `type_borrow_proj_instr` | `let: "w" := &ᵘ (pctx_vptr K p) in` the root form | the give-up |
| `type_share_proj_instr` | `let: "w" := skips n (&ˢ (pctx_vptr K p)) in &ˢ (pctx_vptr (PShr α K') "w")` | nothing (`tctx_incl` only) |
| `type_read_proj_shr_instr` | `let: "w" := skips n (&ˢ (pctx_vptr K p)) in !ᶜ{m} (pctx_vexpr (PShr α K') "w")` | nothing |
| `type_share_proj_unfolded_instr`, `type_borrow_proj_unfolded_instr` | `eu;; &ˢ (pctx_vptr (pctx_app K K') p)`, `eu;; &ᵘ (…)` | nothing: already one access at `proj_place`, after the unfolds `eu` (`Skip`s and `#☠`) |

Every fold and unfold below the root is a `typed_instr` with the program `Seq Skip Skip`. This
covers `type_change_vplace_pre_instr` and about 25 instances of it (struct, box, unique borrow,
`asslice`, slice splits and joins, tails, the shared view `type_change_vplace_shr_ctx_instr`), as
well as the give-up (`Skip;; #☠`). Each one takes its two steps for the following:
- the credits `£ (pctx_vacc_cred K D + …)` that open the root (`vroot_acc_gen`);
- the persistent receipt `⧖(D+1)`;
- a cumulative receipt `⧗(D+2)` at the depth `D` of the place.

These are WP proofs that consume their own steps, so they cannot be replayed as ghost updates
after a `Load` or a `Store`. A program of the form `skips n (!ᶜ a)` has no step after the access,
so each fold must be a fancy update paid with resources collected in the leading `skips`. This
is possible, because the conversions keep `D` (`vplace_own_close` with the same `⧖`). But every
conversion has to be restated at the level of `vplace_own` with an explicit `D`.

The shared rules have a smaller obstacle. `type_share_place_instr` and the lemmas it dispatches
to take their credits from the first step of their own program (`wp_cumulative_time_receipt_linear`
before `wp_bind`). The `let` of `&ˢ` exists only so that there is a step when the address is a
value. They can be restated in continuation form, as "for any evaluation context `C` whose plug
is not a value, `WP C[pctx_vptr K p]` given `∀ w, (result context) -∗ WP C[w]`". The
`skips`/`&ᵘ` prefixes also need a lemma that moves leading pure steps out of an evaluation context
(a lock-step simulation over `Seq Skip _`).

### Q1.3 Options

- **(a) Ghost conversions (the requested form for every rule).**
  - Restate `type_change_vplace_pre_instr` as a `D`-level fancy update paid with prepaid `£`,
    `⧖(D+1)` and `⧗(D+2)`, and add ghost versions of its instances, of the `proj_*_unfold`/`_fold`
    steps, of `type_proj_unfold_instr`/`type_proj_fold_instr`, and of the give-up.
  - Use the share and borrow continuation forms of Q1.2.
  - Programs: `skips n (!ᶜ{m} (pe_addr (proj_place K K' p)))`, `skips n (pe_addr … <-{m} pb)`,
    `skips n (&ᵘ (pe_ptr …))`, `skips n (&ˢ (pe_ptr …))`, with `n` computed from the derivation
    (premise style, as `eu` today).
  - The typed-instruction versions stay as wrappers.
  - Cost: about 1500–2500 lines, mostly `place_proj.v`, `place_proj_cases.v` and `place_puniq.v`
    (the core). Risk: medium, from threading `D` through the conversions.
- **(b) Trailing steps allowed.** One access at `proj_place`, with the folds and the give-up kept
  as physical steps after it: `skips n (pe_addr … <-{m} pb;; ef)` for writes (no `let` needed),
  and `let: "r" := skips n (!ᶜ …) in ef;; "r"` for reads and borrows (still a `let`, but no
  intermediate share or borrow). The shared rules become `skips n (!ᶜ …)` and `skips n (&ˢ …)` as
  in (a). Cost: about 400–700 lines (the share continuation forms plus the composition lemmas).
- **(c) A deep accessor at an `OfTy` leaf.** This is design (B) of §2.3: read or write inside
  `ty_own T` along `pjs` without unfolding, so no fold is needed. It is larger than (a) and
  duplicates `pctx_acc.v`.
- **(d) Partial.** Do the shared (W) rules now (single access, no decision needed), normalise the
  (U) forms to `skips n`, and keep read, write and (W)-borrow as they are until (a).

**Recommendation: (a), staged.**
1. The shared rules (`type_share_proj_instr`, `type_read_proj_shr_instr`) through the share
   continuation forms, plus `proj_place` and its equations. This stage is independent of the
   rest and is also the first stage of (b) and (d).
2. The ghost conversion layer and the read and write rules.
3. The ghost give-up and the (W) borrows.

(b) is the cheap fallback if a trailing `let … in skips` is acceptable for reads and borrows.

Examples affected (they compute programs by reflexivity):
- `typing/examples/place_proj.v`;
- `tstruct_proj.v`;
- `uniq_shr_blocked.v` (`share_slice_whole_index`);
- any others that use the eight rules (`grep -l "_proj_\(root_\)\?\(shr_\)\?instr" typing/examples`).

Each needs its literal program replaced, or its `done` to recompute.

## Outcome: Q1 stage 1, the shared rules (branch `proj-pexpr`, 2026-11-22)

The user chose (a). Stage 1 (common to every option) is done; stages 2 and 3 (the ghost
conversion layer, the read, write and borrow projection rules) follow on the same topic.
`type_read_proj_instr`, `type_write_proj_instr`, `type_borrow_proj_instr` and
`type_borrow_proj_root_instr` are unchanged in this stage.

- **The place expression** (`lpath.v`): `proj_place K K' p := pctx_place (pctx_app K K')
  (PELocal p)`, with `proj_place_eq` (`= pctx_place K' (pctx_place K (PELocal p))`),
  `pe_addr_proj_place` (`= pctx_vexpr (pctx_app K K') p`), `pe_ptr_proj_place`
  (`= pctx_vptr (pctx_app K K') p`).
- **Evaluation contexts instead of the fat-tail WP lemma.** A WP lemma relating programs that
  differ by pure steps (`Proj 0 (widen v #o)` against `pe_addr q +ₗ #o`) is not available: a WP
  cannot drop a pure step. Instead, the programs of a place evaluate the address or the pointer
  of a root that is not a value in an evaluation context (`pctx_actx_eq`, `pctx_pctx_eq`):
  `pe_addr (proj_place K K' p) = fill (pctx_actx K') (pctx_vexpr K p)` and
  `pe_ptr (proj_place K K' p) = fill (pctx_pctx K') (pctx_vptr K p or pctx_vexpr K p)`, the
  pointer if `K'` keeps the metadata of its root (`pctx_mflag K' true`), the address otherwise
  (`proj_place_actx`, `proj_place_pctx`). The same contexts compute the place below the new
  shared reference from its value or from the address of the hole (`pctx_vexpr_shr_actx`,
  `pctx_vptr_shr_pctx`, `pctx_expr_actx`, `pctx_ptr_pctx`).
- **The share lemmas in continuation form** (`place_share.v`): `share_wp_b b E L p K α lt ty
  lt' k` is the share as a WP of the pointer (`b`) or of the address of the hole, with the place
  open at its depth `D` and the time receipt of the share (`⧗(S (S D))`) and the receipts and
  credits of the `k` steps before it paid in advance; `share_wp` is both. Every share lemma
  behind `type_share_place_instr` is restated in this form (the sized ones for the address,
  `share_wp_sized`; the fat ones for both, `wp_pctx_vb`, `wp_shr_vb_fat`, `wp_shr_b_fat`), their
  typed-instruction forms are deleted, and the dispatcher is `share_place_wp`.
  `type_share_place_instr` is unchanged (statement and program), derived by
  `type_share_of_wp` (the receipt from the share's own step). `type_share_ctx_instr` applies a
  share in any evaluation context `Kc`, with the receipt from one more step before it.
- **The second operation.** Below the new reference `ptr_value l pm`, the place is shared or read
  by `type_share_place_instr`/`type_read_place_instr` at `PShr α K'` when the program uses the
  pointer, or the referent is thin; otherwise (a fat referent and a place that does not need the
  metadata, e.g. an element of the slice tail) from the address `l` of the root:
  `type_share_vplace_pshr_root_addr_instr`, `type_read_vplace_pshr_root_addr_instr` (from
  `wp_pshr_open_root_at`, `wp_vplace_racc_pshr_root_at`, the root lemmas with the address of the
  root given). These are `type_share_shr_root_ctx_instr` and `type_read_shr_root_ctx_instr`
  (`place_proj_rules.v`).
- **Statement changes** (programs only; premises unchanged):
  - `type_share_proj_instr`: `skips (S (lty_nskip lt)) (&ˢ (pe_ptr (proj_place K K' p)))`
    (was `let: "w" := skips (lty_nskip lt) (&ˢ (pctx_vptr K p)) in &ˢ (pctx_vptr (PShr α K')
    "w")`);
  - `type_read_proj_shr_instr`: `skips (S (lty_nskip lt)) (!ᶜ{ty_mty ty} (pe_addr (proj_place K
    K' p)))`.

### Q1 stages 2 and 3: plan

The mechanism of stage 1 carries over: every leading `Skip` gives, at the full mask
(`wp_bind Skip` and `wp_cumulative_time_receipt_linear`, as in `type_share_ctx_instr`), a
cumulative receipt `⧗(S (S D))` at the depth `D` of the place, hence `£(advance_credits D)` and
`⧖(S D)` (`share_wp_credits`), and `wp_skips` gives `⧗k £k`. The conversions keep `D`
(`vplace_own_close` with the same `⧖`), so the packages can be collected before the access.

- **Stage 2.**
  - A D-level form of `type_change_vplace_pre_instr` (`place_puniq.v`): from the place opened
    at `D` (`vplace_own_open`) and one prepaid package (`£(pctx_vacc_cred K D + (D + 1))`,
    `⧖(S D)`, `⧗(D + 2)`, the resources its proof takes from its two steps today), a fancy
    update at `⊤ ∖ ↑advN` to the converted place, again at `D`. The `typed_instr` form becomes a
    wrapper (its two steps give the package), as `type_share_of_wp`.
  - Ghost forms of its instances, of the `proj_*_unfold`/`_fold` steps (`place_proj.v`) and of
    `type_proj_unfold_instr`/`type_proj_fold_instr`, by induction on `proj_unf`, each taking
    one package per conversion; `proj_nskip` (a function of the derivation, or a generous
    function of `pjs`) counts them.
  - `type_read_proj_instr`: `skips n (!ᶜ{m} (pe_addr (proj_place K K' p)))`: collect the
    packages, unfold (ghost), apply `type_read_place_instr` at `pctx_app K K'`
    (`pe_addr_proj_place`), fold in the post of the WP (a fancy update, with the remaining
    packages). `type_write_proj_instr` the same with `type_write_place_instr`.
- **Stage 3.** A ghost form of the give-up (`type_giveup_vplace_uniq_beq_instr`, `Skip;; #☠`),
  then `type_borrow_proj_root_instr`/`type_borrow_proj_instr` as `skips n (&ᵘ (pe_ptr
  (proj_place …)))`; the (W) form needs the first borrow in an evaluation context, as the first
  share of stage 1 (a `borrow_wp` continuation form of `type_borrow_place_instr`).

## Outcome: Q1 stage 2, read and write (branch `proj-pexpr-2`, 2026-11-22)

- **Ghost changes** (`typing/place_ghost.v`): `vplace_at lt x D tid v` is a place element at its
  depth `D` (`vplace_own_at`: `vplace_own` is `∃ D, vplace_at …`). `vplace_ghost E L p lt T lt' T'
  k tr` is a change of `p ◁ₗ lt` (and of a context `T`) as a fancy update at `⊤`, at the same
  depth, paid with `k` packages `⧗(S (S D))` (one package is the cumulative receipt of one program
  step at `⧖D`, `wp_cumulative_time_receipt_linear`; `pkg_credits` turns one into
  `£(advance_credits D)`). Combinators: `vplace_ghost_nil`, `_seq`, `_seq_r`, `_mono`, `_tr`,
  `_tr_eq`, `_wf`, `_frame`, `_incl_l`, `_incl_r`. `wp_skips_pkg`: `skips k e` gives `k` packages.
  `typed_instr_of_ghost2` (a change of 2 packages is the instruction `Seq Skip Skip`) and
  `typed_instr_ghost_pre` (a change before an instruction, as `skips k e`).
- **The conversions as ghost changes.** `vplace_ghost_change_pre` (`place_puniq.v`) and
  `vplace_ghost_change_gen` (`place_slice_uniq.v`) are the two conversion lemmas; each uses two
  packages (the credits from one, the receipt `⧗(D + 2)` from the other).
  `type_change_vplace_pre_instr` and `type_change_vplace_gen_instr` are their wrappers. Every
  instance used by the projections has a ghost twin (`ghost_unfold_vplace_struct`,
  `ghost_fold_vplace_uniq`, `ghost_unfold_vplace_shr`, `ghost_vplace_asslice_split_path`,
  `ghost_vplace_slice_join_const`, `ghost_unfold_vplace_tstruct`, `ghost_unfold_vplace_own_any`,
  `ghost_change_vplace_shr_ctx`, …), and the typed instruction is its wrapper (statements
  unchanged). The owned fat-hole conversion `tctx_oplace_change_fhole` has the ghost form
  `vplace_ghost_oplace_fhole` (no package; `vplace_at_own`), with the twins
  `ghost_unfold_oplace_tstruct` etc.; the `tctx_incl` forms are kept (used by examples).
- **The steps** (`place_proj.v`): the one-step lemmas `proj_*_unfold`/`_fold` are ghost changes now
  (their typed forms are deleted); `proj_unf` has the number of packages `c` of each direction as
  its last index (instead of the programs `eu`, `ef`); `ghost_proj_unfold`, `ghost_proj_fold`
  (instead of `type_proj_unfold_instr`, `type_proj_fold_instr`, deleted; `proj_unf_closed` deleted).
- **The accesses at the depth of the place.** `wp_read_place` (`place_read.v`) and
  `wp_write_place` (`place_write.v`) are the read and the write as WPs of the place opened at its
  depth, their credits from a package; the read closes at the same depth, the write at
  `D max (pctx_dlev K + db)` (`db` the depth of the written value, `val_own_at`). For this, the
  closers of the read and write accesses (`vplace_rcont`, `vplace_wcloser`) give the place at the
  depth they are given (`vplace_at`, `vplace_at_close`) instead of `vplace_own`.
  `type_read_place_instr` and `type_write_place_instr` are derived (statements and programs
  unchanged).
- **Statement changes** (programs, and a new premise `… ≤ n` for the number of leading `Skip`s,
  after the program equation):
  - `type_read_proj_instr`: `skips n (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))`, `k + S k ≤ n`;
  - `type_write_proj_instr`: `skips n (pe_addr (proj_place K K' p) <-{ty_mty ty} pb)`,
    `k + S (S (pctx_dlev (pctx_app K K')) * k) ≤ n` (the folding back is paid at the depth of the
    place after the write, at most `pctx_dlev (pctx_app K K')` above the depths before);
  - `type_share_proj_unfolded_instr`, `type_borrow_proj_unfolded_instr`: `skips n (&ˢ/&ᵘ (pe_ptr
    (proj_place K K' p)))`, `k ≤ n`;
  - `type_borrow_proj_root_instr`, `type_borrow_proj_instr`: `proj_rborrow_expr k a` with the
    number of packages (`let: "e" := (Skip;; skips k (&ᵘ a)) in (Skip;; #☠);; "e"`); stage 3
    replaces these programs.
  - The examples choose `n` (48 for reads, 160 for writes, 16 for the (U) borrows); the premise
    is solved by `simpl; lia`, the program equation by `solve_proj_skips` (the number of leading
    `Skip`s of the given program).

## Outcome: Q1 stage 3, the mutable borrows (branch `proj-pexpr-3`, 2026-11-22)

Every projection rule is now one access at the place of the projection, after leading `Skip`s.

- **The borrow at the depth of the place** (`place_puniq.v`). `borrow_wp E L p K α ty b e`: the
  mutable borrow of the leaf `OfTy ty` at the hole of `K` as a WP of a program `e` that
  evaluates the pointer to the hole (for `b`) or its address, given the place at its depth `D`
  (`vplace_at`) and two packages `⧗(S (S D))` (`borrow_pkgs`: the credits and a cumulative
  receipt at `⧖(S D)`). It gives the new borrow at `D` (`val_at`, a value without cells at its
  depth) and the blocked place at `D`. The program is abstract: `pctx_beval K p b e` says that
  `e` evaluates to the pointer (or the address) from the root value and the pointer cells of
  the path. Its instances: the place of the hole (`pctx_beval_vb`, `pctx_beval_vexpr`,
  `pctx_beval_vptr` for `pctx_bok`), and below a unique borrow `ptr_value l pm` from the address
  `l` of its referent (`pctx_beval_uaddr`). The three borrow lemmas are `borrow_wp_owned`,
  `borrow_wp_uniq` (any type; the sized `type_borrow_vplace_uniq` is deleted),
  `borrow_wp_fat`; the dispatcher is `borrow_place_wp`, the wrapper `type_borrow_of_wp` (its
  packages from the two steps of `&ᵘ`). `type_borrow_place_instr` is unchanged (statement and
  program).
- **The ghost root**: `ghost_uniq_to_vplace` (`val_at (&uniq{κ} ty)` at `D` to
  `UniqLty (OfTy ty) κ` at `D`, one package; from `uniq_val_to_vroot` of `vplace.v`, which
  `type_uniq_to_vplace_instr` uses too).
- **The ghost give-up**: `giveup_vplace_uniq_ctask` (the give-up as a credit task of one batch,
  `place_res_rslv.v`) gives `type_giveup_vplace_uniq_b_instr` (unchanged) and
  `ghost_giveup_vplace_uniq_beq` (one package).
- **The rules** (`place_proj_rules.v`). `borrow_proj_root_wp`: below a unique borrow value
  `w` at `D`, with `k + 4` packages, ghost root, ghost unfold (`ghost_proj_unfold`), the borrow
  (`borrow_place_wp` at `PUniq α K'`), ghost give-up. `type_borrow_proj_root_instr` applies it
  after the leading `Skip`s and the two steps of `&ᵘ`. `type_borrow_proj_instr`: the first
  borrow (at `K`, the whole leaf) is `borrow_place_wp` in the evaluation context
  `pctx_pctx K'` (`proj_place_pctx`), from the pointer if `K'` keeps the metadata of its root,
  from the address otherwise; then `borrow_proj_root_wp` on its value
  (`pctx_beval_uniq_root`: from the pointer, from a thin pointer, or from the address of a fat
  referent, where the borrowed place is sized or on a tail path below a pointer step,
  `pctx_bok_uaddr`). `proj_rborrow_expr`, `subst_skips`, `closed_skips`,
  `subst_proj_rborrow_expr`, `closed_proj_rborrow_expr` are deleted.
- **Statement changes** (programs, and a new premise for the number of leading `Skip`s, after
  the program equation):
  - `type_borrow_proj_root_instr`: `skips n (&ᵘ (pe_ptr (proj_place (PUniq α PHole) K' w)))`,
    `k + 4 ≤ n`;
  - `type_borrow_proj_instr`: `skips n (&ᵘ (pe_ptr (proj_place K K' p)))`, `k + 6 ≤ n`
    (`K'` below the whole leaf at the hole of `K`, as for the shared rules).
  - The examples (`place_proj.v`, `tstruct_proj.v`, `uniq_deep_proj.v`) choose `n = 16` or `24`.

## Decision Q2 (decided, 2026-11-23): a read below a leaf that does not block it

Branch `read-proj-shr-noblock` (from `memory-model` at `e8f22ac`). Request: the conclusion of
`type_read_proj_shr_instr` keeps the place unchanged (`p ◁ₗ pctx_plug K lt`, not `lt'`), with
a temporary share that lasts only for the read, as the compound read does. Drop `pctx_sleaf` and
`α` if they are no longer needed. The program stays `skips n (!ᶜ{ty_mty ty} (pe_addr (proj_place
K K' p)))`.

### Q2.1 Where the place changes today

`pctx_sleaf E L K α lt T lt'` gives `lt' = lt` in every case except two, both in the owned part
of the place (below no shared reference and no resolved unique borrow):
- `lty_sleaf_ofty`: an unblocked leaf `OfTy T`, in `Owned` mode, at the whole referent of a
  unique borrow (`Uniq` mode), or at a fat hole. It becomes `ShrBlocked T α`.
- `lty_sleaf_comp`: a sized compound place shared as a whole. Its unblocked leaves become
  shared-blocked and its paddings are lent to `α`.

In the other cases the place is already unchanged: a shared-blocked leaf `ShrBlocked T β`
(`α ⊑ β`), a reserved-blocked leaf, any leaf below a shared reference, and leaves in a view. The
examples use only these cases (`read_shrblk_field_index` in `place_proj.v`,
`read_shr_tail_cindex` in `tstruct_proj.v`). For an unblocked leaf `OfTy T`, the rule that does
not block is already `type_read_proj_instr`. It unfolds the leaf along `pjs` (`proj_unf`, with
`pu_shr` into `proj_ctx` below a shared reference), reads, and folds back.

### Q2.2 Why a guard is not enough: the share needs a lifetime

The compound read (`compound-read-share.md` §1, §5) reads a `Copy` folded type. It has a guard
`G2` of the bytes. The ghost ownership of a `Copy` value is persistent, so it is copied out, and
nothing is shared. Here the leaf type `T` is not `Copy`. Only the value read at the end of `pjs`
is `Copy`. The read follows `pjs` through the shared view of `T` (`ShrLty (OfTy T) α`,
`tctx_vplace_shr_change_gen`). This uses `ty_shr T κ`, for example through a `Box` field of `T`,
where `ty_shr` of the box gives the shared view of its contents. `ty_shr` is indexed by a
lifetime, and its only introduction is `ty_share`. That needs:
- a full borrow `&{κ} (ty_gho_own …)`;
- `κ ⊑ ty_lft T`, so the lifetimes of `T` must be alive while `κ` is;
- a guard of `@[κ]`;
- `d` laters for a value at depth `d`.

So a temporary share of an unblocked leaf goes through these steps:
1. Create a fresh lifetime `Λ` (`llctx_elt_new`, as `type_newlft`).
2. Borrow the leaf at `α ⊓ Λ` and share it, which is `share_place_wp` at a local lifetime. The
   leaf becomes `ShrBlocked T (α ⊓ Λ)`, or the compound equivalent.
3. Read along `pjs`.
4. End `Λ` (`llftl_end'`, one later, paid by a credit).
5. Unblock the leaf with the inheritance: `unblock_shr_blocked_kind`, or `cunblk_vown` for a
   compound place.

Step 5 has to reopen the place through the enclosing boxes and unique borrows. `share_wp` closes
the place when the address of the hole has been evaluated, before the derefs along `K'` and the
`Load`. Since the program ends with the `Load`, steps 4 and 5 must be ghost updates paid in
advance. The existing unblocking rules are not ghost updates:
- `unblock_tctx_vplace_shr_deep`, `unblock_tctx_vplace_comp_deep` and
  `unblock_tctx_oplace_comp` are `unblock_tctx`s. They end in `|={⊤}▷=> |={⊤}▷=>^(d*(d+1))` at a
  depth `d` that the statement does not fix.
- There is no `vplace` unblock of a compound place rooted at a box value. The compound unblock
  is either an `oplace` rule or requires `pctx_ulfts K ≠ []`.
- `share_wp_b` returns the place as `tctx_elt_interp` (depth existential). So packages bought at
  the depth `D` before the share do not pay for an unblock at the depth after the share, unless
  `share_wp_b` is changed to return `vplace_at … D`.

The temporary share is sound; no soundness reason forces the read to block. But it is a real
share and unshare cycle, not a guard.

### Q2.3 Liveness

The request asks for only the liveness premises of the path and of the shared references along
`pjs`. That is not enough for an unblocked leaf: sharing `T` at any lifetime needs `ty_lft T`
alive (`ty_share`: `κ ⊑ lft_intersect_list ty_lfts` and a guard of `@[κ]`). Today this follows
from `lty_sleaf_ofty`: `T` outlives `α` and `α` is alive. For a shared-blocked leaf at `β`, the
condition is instead that `β` is alive, and `ty_lft T` need not be. So the premise that replaces
`pctx_sleaf`/`α` is per case. Either it stays `pctx_sleaf` with some `α`, or it becomes a new
relation or lifetime function that computes, per leaf case, what must be alive.

### Q2.4 Options

- **(a) Same premises, unchanged place (temporary local lifetime).** Statement: the premises of
  today, with `α` as the bound of the temporary lifetime (`α ⊓ Λ`; `α` only has to be alive
  during the instruction). The conclusion is `p ◁ₗ pctx_plug K lt`, and `lt'` is dropped from
  the conclusion (it can stay as an unused index or be made existential). Work:
  - `share_wp_b` returns `vplace_at … D` (mechanical, in about 15 share lemmas);
  - monotonicity of `pctx_sleaf`/`lty_csleaf` from `α` in `L` to `α ⊓ Λ` in
    `(α ⊓ Λ ⊑ₗ [α]) :: L`, with the new `lt''` unblockable at `α ⊓ Λ` (`ShrBlocked`, or
    `lty_cunblk`);
  - a ghost unblock at depth `D` paid with packages, for a shared-blocked leaf in both modes and
    at fat holes (from `vroot_acc_gen` and `unblock_shr_blocked_kind`), and for compound places
    in both modes (`cunblk_vown`, `vroot_acc_cpd` for the whole referent);
  - the rule, written at WP level: packages, then `llctx_elt_new`, `share_wp` in the context of
    the address, the read below the reference in `L'`, the end of `Λ`, and the ghost unblock.

  Estimate: 800–1300 lines, mostly the ghost unblocks. Premises unchanged, so the examples only
  change their conclusion `lt'` to `lt`.
- **(b) As (a), with a premise without `α`.** A new relation (for example
  `pctx_tsleaf E L K lt T`) that states per case what must be alive: `ty_lft T` for an unblocked
  leaf and the unblocked leaves of a compound place, `β` for a shared-blocked leaf, and the view
  lifetime below a shared reference or a resolved borrow. The proof picks `α` itself. It is weaker
  than (a)'s premises (derivable from them). It adds a public definition and its interface entry,
  plus about 150–250 lines over (a).
- **(c) Only the non-blocking cases.** Restrict the premise to `pctx_sleaf E L K α lt T lt`
  (`lt' = lt`). Unblocked leaves are left to `type_read_proj_instr`. Cheap: the proof of today
  with `lt' = lt`, 0 new lemmas, and the examples unchanged but for the conclusion. But the premise
  is stronger than today's, because an unblocked `OfTy T` leaf with a path that `proj_unf` cannot
  elaborate is no longer readable by a `proj` rule. This breaks the rule that premises may only
  get weaker.
- **(d) Continuation-form share lemmas.** Every share lemma behind `share_place_wp` takes a
  continuation that runs before the place is closed. The temporary share is unblocked at the leaf
  (`unblock_shr_blocked_kind`) without reopening the place. This avoids the ghost unblocks but
  restates every share lemma and the compound share. It is larger than (a) (estimate
  1500–2500 lines) and touches `type_share_place_instr`'s proof.

**Recommendation: (b), implemented as (a) plus the `α`-free premise**, if the full rule is
wanted. It gives what the request asks for (no `α`, the place unchanged, liveness only of what the
temporary share and the path need). (a) is the same work without the new relation. If the
unblocked-leaf case is not needed by the projection rules, because `type_read_proj_instr` covers
it, (c) is a one-hour change, but it strengthens a premise and needs the user's consent.

## Outcome: Q2, one read rule by the case of the leaf (branch `read-proj-unify`, 2026-11-23)

The user chose a variant of (c) that does not strengthen a premise for the readable cases: the two
projection reads are one rule, `type_read_proj_instr`, that cases on the leaf, and
`type_read_proj_shr_instr` is deleted. The blocking case of the deleted rule (an owned `OfTy T`
becoming `ShrBlocked T α`) is covered without blocking by the unfolding case; an owned `OfTy T`
leaf whose path `proj_unf` cannot elaborate, and the blocking share of a compound place
(`lty_sleaf_comp`), are no longer readable by a projection rule (no example used them).

- **The judgment** (`place_proj_rules.v`): `proj_rd E L K lt pjs T K' ty g o m c`, with `m` the
  relation between the values of the place before and after the read and `c` the number of
  leading `Skip`s the read needs (`s` of `proj_unf`/`proj_ctx` is not an index: the read does not
  use it).
  - `prd_unf`: `lt = OfTy T`, a `proj_unf E L K pjs T K' ty g s o k` derivation and
    `lctx_lft_alive E L (pctx_alv (pctx_app K K') (OfTy ty))`; `m = pctx_meq K' K`,
    `c = k + S k`. Proof: `read_proj_unf_instr` (the proof of the former `type_read_proj_instr`).
  - `prd_shr`: a lifetime `α` with `pctx_sleaf E L K α lt T lt` (the leaf is shared at `α`
    without change: `ShrBlocked T β` with `α ⊑ β`, a reserved-blocked leaf, a leaf below a shared
    reference or in a view), `proj_ctx pjs T K' ty g s o`, `pctx_sok K`,
    `α ⊑ pctx_blft K`, `pctx_alv K lt` and `pctx_alv (PShr α K') (OfTy ty)` alive;
    `m = (λ x x', x' = x)`, `c = S (lty_nskip lt)`. Proof: `read_proj_shr_instr` (the proof of
    the former `type_read_proj_shr_instr` at `lt' = lt`: a reference made from the existing
    shared view, no new share of the leaf, no temporary lifetime), after the extra leading
    `Skip`s (`typed_instr_ghost_pre` with no change).
- **The rule**: premises `proj_rd E L K lt pjs T K' ty g o m c`, `Closed [] p`, `Copy ty`, the
  program equation `skips n (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p))) = e`, `c ≤ n`;
  context `p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs)` to `v ◁ᵥ ty +:: p ◁ₗ pctx_plug K lt
  +:: …` (no `α`, place unchanged); spec `o (idx_vals zs) (pctx_get K x.1) ∧ ∀ x1, m x.1 x1 →
  post (g (idx_vals zs) (pctx_get K x.1) -:: (x1, x.2) -:: zs)`.
- **Tactic**: `solve_proj_rd` tries `prd_unf` (with `solve_proj_unf`), then `prd_shr` with
  `α := β` for `ShrBlocked _ β`/`RsvBlocked _ _ β` and `α := pctx_blft K` otherwise
  (`solve_proj_ctx`, `solve_proj_sleaf`, `solve_typing`).
- **Examples**: every read (`place_proj.v`, `tstruct_proj.v`, `uniq_deep_proj.v`) uses
  `solve_proj_rd`; `read_shrblk_field_index` and `read_shr_tail_cindex` use the new rule
  (`prd_shr`), with their statements unchanged.
