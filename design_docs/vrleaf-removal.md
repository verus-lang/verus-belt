# Removing the `pctx_no_ptr` condition of compound reads in views (`lty_vrleaf`)

Plan only (no proofs yet). Branch `union-d17` (worktree `~/verus-belt-union3`),
on top of HEAD `d84a38e7`. It is meant to be D17's stage R0, before the union work of stage R
(`design_docs/union-d17-handover.md`, decision 1). One merge into memory-model at the end of D17.

## 0. Summary

- The condition today: `lty_vrleaf K lt := if lty_compb lt then pctx_no_ptr K else
  lty_no_reserved lt` (place_res_ops.v:665). It is conjoined in the `PResUniq` case of
  `pctx_rleaf` (place_read.v:69), the premise of `type_read_place_instr`. The same `pctx_no_ptr K`
  is the first conjunct of `pctx_vcsleaf` (place_share.v:243), the compound share in a view.
- **What the proof gets from `pctx_no_ptr`.** It does not get a bytes guard from the referent.
  It gets one pure fact: `ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)`, the
  validity of the node's address range. `pctx_no_ptr_valid` derives it from the validity of
  the referent. The guard of the node's frozen bytes is already built from the children's view
  guards, by `vcleaf_view_gen` (place_res_ops.v), and that lemma works at any location. It needs
  the validity of the node because `shr_view` of a struct, of an array and of a box holds
  `⌜ptr_valid_range l (ty_bsize ty)⌝` outside the guard (`bytes_grd`). The children don't
  imply it: trailing padding, structs without fields, and the cell of a box pointer
  (compound-read-share.md §5.11, "The location must be valid").
- **The replacement.** Get the validity of the hole from the view itself, through the pointer
  steps. A box view already has it (`view_own` holds `⌜oroot_ok l' (prfn_wit r')⌝`). A nested
  `&uniq` view does not have it, so `view_uniq` gets the conjunct `⌜ty_vvalid ty l' (prfn_wit
  r')⌝`, which `uniq_node` has and which every producer already extracts. A new lemma,
  `view_pctx_valid`, follows the context. Then the read uses
  `vcleaf_view_shared` at any hole below no shared reference. Below a shared reference the read
  already takes another branch and never used the condition. Below a nested resolved borrow the
  view is `False`.
- **Definitions that change (all printed changes are pure weakenings).**
  - `lty_vrleaf` loses its `K` argument and becomes "not a reserved-blocked leaf".
  - `pctx_rleaf` (`PResUniq` case) and `pctx_vcsleaf` (loses `pctx_no_ptr K ∧`).
  - `pctx_no_ptr` is deleted, together with its three lemmas.
  - Internal (unprinted): `view_uniq` gains a validity conjunct.
  
  The D17 union changes then no longer touch `lty_vrleaf`, so the main non-weakening item of
  decision 1 goes away. The `lty_rlft` union case is still a change that holds in every rule
  but is not a textual weakening (§3.3).
- **Estimate.** About 3 days for R0 (stages V1–V5 below), before the D17 union stages.

## 1. Where `lty_vrleaf` / `pctx_no_ptr` are used, and what they give

| Site | Use |
|---|---|
| place_res_ops.v:519–568 | `pctx_no_ptr` (`PHole`, `GPField`, `PSum`, `PUnionF`, `PConcatL/R`, `PElem`, `PAsSlice`; `False` for `POwn`, `PUniq`, `PShr`, `PResUniq`, `POpened`, `PAsArray`), `pctx_no_ptr_no_shr`, `pctx_no_ptr_app`, `pctx_no_ptr_valid` (`pctx_in K x → syn_sized 𝔅 → ptr_valid_range l (syn_vbsize x) → ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)`) |
| place_res_ops.v:665 | `lty_vrleaf` |
| place_read.v:69 | `pctx_rleaf`, `PResUniq _ K => pctx_rleaf K lt ty κs ∧ lty_vrleaf K lt` |
| place_read.v:1198–1239 `wp_view_racc` | premise `lty_vrleaf K lt`. Only used in branch 1, "below no shared reference" (`pctx_read_split`). If `lty_compb lt`: `Hnp : pctx_no_ptr K`, then `vcleaf_view_shared … (pctx_no_ptr_valid …)`, which gives `□ shr_view (pctx_slft K κ ⊓ lty_rlft lt) (lty_fold lt) …` at the hole's location. Otherwise: `lty_no_reserved lt` for `lty_rleaf_rfn`/`lty_rleaf_shared`. Branch 2 (below `PShr`) does not use it: `pctx_rleaf` at `PShr` accepts any place at its folded type. Branch 3 (a nested `PResUniq`) is vacuous: the view of `ResUniqLty` is `False`. |
| place_read.v:1317–1436 `wp_vplace_racc_res`, `wp_vplace_racc_res_root` | pass `lty_vrleaf` on (`by destruct Hl`) |
| place_proj.v:53 `pctx_rleaf_ofty` | proves `lty_vrleaf K (OfTy ty)` (`done`) |
| place_share.v:243 `pctx_vcsleaf`, :325 `pctx_vslft_incl`, :1071–1080 `wp_view_sacc` | `pctx_no_ptr K` gives `PctxNoShr K` and `PctxSwf K` (other `pctx_read_split` cases excluded by `pctx_no_ptr_app`) and the validity (`pctx_no_ptr_valid`) for `vcleaf_view_shared` |
| examples/compound_view.v | `read_view_whole`, `share_view_whole`, … discharge the condition with `done` |
| crleaf_bread_gen, crleaf_copy_gen (place_read.v) | **not** used: the `Owned`-mode compound read reads the owned bytes and has no pointer restriction |

Where `vcleaf_view_gen` (place_res_ops.v:850) uses its validity premise `Hv :
ptr_valid_range l (syn_bsize 𝔄)`:
- leaves (`OfTy`, shared-blocked `OfTy`) and shared-blocked compounds (`view_shrblk`, exact
  shared value): not used (`_`). The validity comes from their own `vbytes_grd`.
- `vcleaf_struct`: `shr_view_struct` (place_res_ops.v:420) has the conjunct
  `⌜ptr_valid_range l (struct_size L 𝔄l)⌝`, and the children get their own validity from
  `struct_fields_bounds`.
- `vcleaf_asslice`: `shr_view_array_of_slice_view_pad` / `bytes_grd_array_pad` need
  `ptr_valid_range l (n * syn_bsize 𝔄)`.
- `vcleaf_box`: the `bytes_grd` of the pointer cell needs `ptr_valid_range l (ty_bsize (own_ty
  …))`. The pointee's validity comes from the view (`oroot_ok`).
- slice nodes (`svcleaf_array`/`svcleaf_concat`): the shifted ranges (`ptr_valid_range_shift`,
  `ptr_valid_range_le`).

So the guard assembly that the request asks for already exists:
- structs: field guards and the padding guard, through `bytes_grd_struct`;
- arrays: element guards and the padding guard, through `bytes_grd_array_pad`;
- boxes: the guard of the pointer cell, through `bytes_frz_box_gen`.

All of these work at any location. The guards are all at `@[κ]` with `g+1` laters and mask
`↑NllftG`. They involve no framing, no point propositions, no footprints and no credits, and
none of that changes here. The only missing piece behind a pointer step is the pure validity of
the node.

The alternative I rejected was to get the validity from the children. It fails for trailing
padding: the padding bytes are only inside a guard, and a points-to gives no `ptr_valid_range`.
Putting a validity conjunct in `view_struct`/`view_asslice`/`view_union` would mean changing
every view producer. The pointer nodes are the only places where a new range starts, so the
fact belongs there.

## 2. The replacement

### 2.1 Validity in the view of a nested unique borrow (V1, internal)

`view_uniq` (ltype.v:2536), `inr (l', r', ξi)` case, gets a new first conjunct
`⌜ty_vvalid ty l' (prfn_wit r')⌝`. This is the same fact as in `uniq_node`, `uniq_nval` and
`res_node`:

```coq
| inr (l', r', ξi) =>
    ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗
    (∃ pm, ⌜pm_kind pm = syn_kind 𝔅⌝ ∗ ptr_vgrd (@[κ]) (g+1) l l' pm) ∗ κ' ⊑ ty_lft ty ∗ …
```

- Producers. The six lemmas `share_view_uniq_{leaf,shr,cpd,blk,rsvblk,shrblk}` (place_res_view.v
  2197–2800) already extract `%Hv'` from the borrow with `llftl_bor_guarded_pers` (`Hvx :
  ty_vvalid … l' x0` in the cpd/blk/rsvblk/shrblk cases), so they only need to frame it.
  `share_view_uniq_shr` reuses `share_view_uniq_leaf`.
- Closers and rebuilds:
  - `view_pctx_acc` (place_res_ops.v:200–222): the closer has `prfn_pmeta r' = prfn_pmeta r`, so
    it uses `ty_vvalid_pmeta` together with `pctx_rfn_pmeta_change`.
  - `lty_view_depth_mono` and `lty_view_pgrd` (place_res_view.v:281, 642): they carry the fact
    or drop it.
  - The unblocking lemmas that go through the closer of `view_pctx_acc`: nothing to do.
- Risk: views of `UniqLty` built elsewhere through `simpl` without naming `view_uniq`. Grep
  `cbn [lty_view]` near `UniqLty`. Only the sites above unfold `view_uniq` by name.

### 2.2 The validity of the hole of a view (V2, new internal lemma)

In place_res_ops.v, next to `view_pctx_acc` (it replaces `pctx_no_ptr_valid`):

```coq
Lemma view_pctx_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m p r x ζm q
    d g tid l :
  syn_sized 𝔅 → prfn_lshape lt r → ptr_valid_range l (syn_vbsize x) →
  lty_view (pctx_plug K lt) κ m (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ⊢
  lty_view (pctx_plug K lt) κ m (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ∗
  ⌜pctx_in K x → ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)⌝.
```

The proof is by induction on `K`, as in `view_pctx_acc` but keeping the view. The view is not
persistent (it holds the borrows of blocked leaves), which is why the lemma returns it. The
validity is stated under `pctx_in K x`, which `view_pctx_acc` gives afterwards. Cases:
- `PHole`, `GPField`, `PSum`, `PUnionF`, `PConcatL/R`, `PElem`, `PAsSlice`: the pure arguments
  of `pctx_no_ptr_valid`. The union case covers both forms of `view_union` (leaf form and focus
  form); only `pctx_in` (`uf_pat_lookup`, `union_offset_bound`) is used.
- `POwn`: `view_own` gives `oroot_ok l' (prfn_wit r')`. With
  `prfn_pmeta (pctx_rfn K x.2 …) = syn_pmeta x.2` (`pctx_rfn_pmeta_change` / `prfn_pmeta_*`, as
  in the box case of `vcleaf_view_gen`) and `oroot_ok_pmeta`, this is
  `ptr_valid_range x.1.1 (syn_vbsize x.2)`. That covers unsized pointees too (a box of a slice):
  `oroot_ok`'s first conjunct is at `syn_vbsize`.
- `PUniq`: the new conjunct of `view_uniq`, with `ty_vvalid_pmeta` and `ty_vvalid_vbsize`.
- `PAsArray`: same location. `pctx_in` gives `length xs = k`, so
  `syn_vbsize xs = k * syn_bsize 𝔅 = syn_bsize (arrayₛ k 𝔅)`.
- `POpened`, `PResUniq`: the view of the node is `False`. `PShr`: excluded by `PctxNoShr`.

### 2.3 The compound read and share at any hole of a view (V3, V4)

- `wp_view_racc`, branch 1. The `lty_compb lt = true` case calls `view_pctx_valid` before
  `view_pctx_acc` and gets the validity from `Hin`. It then uses `vcleaf_view_shared` as today.
  The non-compound case gets `lty_no_reserved lt` from `lty_compb lt = false` and the new
  `lty_vrleaf lt`. Branches 2 and 3 are unchanged.
- `wp_view_sacc` (compound branch, `pctx_vcsleaf` without `pctx_no_ptr`). Split on
  `pctx_read_split`:
  - case 1: as today, with `view_pctx_valid`;
  - case 2 (`K = K1 ++ PShr κ' K2`): `pctx_vcsleaf` gives `ty = lty_fold lt`, which is
    `pctx_vsleaf` at `PShr`. So the branch falls through to the existing `pctx_vsleaf` branch.
    This needs the converse of `pctx_vsleaf_app` for `pctx_no_shr K1` (a 3-line induction).
  - case 3: vacuous.
  
  `pctx_vslft_incl` makes the same case split. Below a shared reference, `pctx_vslft` is
  `pctx_slft K2 κ'`, independent of `lt`.
- The lifetime of the read does not change: `κs = lty_rlft lt`, the intersection of the
  lifetimes of the shared-blocked leaves, through boxes (`OwnPtrLty` case of `lty_rlft`). The
  node's shared view is at `pctx_slft K κ ⊓ lty_rlft lt`. Below a nested `&uniq{κ'}` in the
  view, `pctx_slft` includes `κ'`. The read's guard `G &&> @[pctx_salv K κ ⊓ κs]` gives it through
  `pctx_salv_slft`, already for every `K` in the existing code (`Gsl`).
- The credits do not change: the hole depth is `dh + pctx_dlev K ≤ d ≤ M`, and `view_cred M`
  already pays for the pointer guards of the path (`pctx_sguards`), as for leaves.

## 3. Definition changes

### 3.1 Printed (manifest) changes

```coq
(* place_read.v, pctx_rleaf, PResUniq case *)
- | PResUniq _ K => λ lt ty κs, pctx_rleaf K lt ty κs ∧ lty_vrleaf K lt
+ | PResUniq _ K => λ lt ty κs, pctx_rleaf K lt ty κs ∧ lty_vrleaf lt

(* place_res_ops.v *)
- Definition lty_vrleaf {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) : Prop :=
-   if lty_compb lt then pctx_no_ptr K else lty_no_reserved lt.
+ (** The readable places in the view of a resolved referent: all readable places but
+     reserved-blocked leaves. *)
+ Definition lty_vrleaf {𝔅} (lt: lty 𝔅) : Prop :=
+   if lt is RsvBlocked _ _ _ then False else True.

- Fixpoint pctx_no_ptr … (deleted, with pctx_no_ptr_no_shr, pctx_no_ptr_app, pctx_no_ptr_valid)

(* place_share.v *)
  Definition pctx_vcsleaf … :=
-   pctx_no_ptr K ∧ lty_compb lt = true ∧ lty_vcleaf 𝔅 lt ∧ lctx_lft_incl E L α (lty_rlft lt) ∧
-   ty = lty_fold lt.
+   lty_compb lt = true ∧ lty_vcleaf 𝔅 lt ∧ lctx_lft_incl E L α (lty_rlft lt) ∧ ty = lty_fold lt.
```

Weakening check:
- `lty_vrleaf`. Old `lty_vrleaf K lt` implies new `lty_vrleaf lt`. If `lty_compb lt = true`,
  then `lt` is not `RsvBlocked`, because `lty_compb (RsvBlocked …) = false`. Otherwise
  `lty_no_reserved lt` excludes `RsvBlocked`.
- `pctx_rleaf`. By induction on `K`, the old relation implies the new one at every `PResUniq`.
- Rules. `type_read_place_instr`, `type_read_vplace_pshr_root_addr_instr`,
  `type_memcpy_copy_place_instr` (place_memcpy.v:164) and the projection read rules have
  `pctx_rleaf` only as a premise, so they are weakenings. `pctx_rleaf_ofty` (a conclusion) still
  holds.
- `pctx_vcsleaf` loses a conjunct, so `pctx_rsleaf` and `pctx_sleaf` are weaker and
  `type_share_place_instr` (and its `fcomp` variant) are weakenings.
- No manifest statement has any of these in a positive position.
- Manifest edits:
  - delete `print pctx_no_ptr`;
  - `lty_no_reserved` is no longer in a printed premise, so its entry is deleted; it stays as
    an internal helper of `lty_rleaf_rfn` and `lty_rleaf_shared`;
  - reword the descriptions of `lty_vrleaf`, `pctx_vcsleaf`, `type_read_place_instr` ("in a
    view, at any hole, through boxes, nested unique borrows and shared references") and
    `type_share_place_instr`.

### 3.2 Internal changes

- `view_uniq` (+1 conjunct).
- New: `view_pctx_valid` and the converse of `pctx_vsleaf_app`.
- Proof updates: `wp_view_racc`, `wp_vplace_racc_res(_root)`, `wp_view_sacc`,
  `pctx_vslft_incl`, `pctx_rleaf_ofty`.
- Comments: `pctx_rleaf`, `lty_rleaf`, `wp_view_racc`, the examples in compound_view.v and
  compound-read-share.md §5.11. The comments describe the code as it is.

### 3.3 The D17 union cases (stage R), after R0

These are as in the handover, "Stage R" / "Next steps 1":
- `lty_compb (UnionLty …) = true`;
- a union case of `lty_rlft`: the intersection over the `Some` children;
- `lty_crleaf` with a mutual `ultys_crleaf`, and `lty_vcleaf` with `ultys_vcleaf`;
- the union cases of `crleaf_vcleaf_gen`, `vcleaf_view_gen` (leaf form: `view_leaf` of the
  folded union gives `shr_view`; focus form: `union_rest_grd`, the children's shared views
  (the IH at `l +ₗ union_offset`, with validity from `union_offset_bound`) and the multi-entry fold
  `bytes_frz_g_union_fold_all` with footprints / `guards_mfp_sep`, as in the union case of
  `shrin_share`), `crleaf_bread_gen` (on `union_cnode`) and `crleaf_copy_gen`.

The validity of the union node comes from R0. Without R0, `vcleaf_view_gen` already takes it as
a premise. With `lty_vrleaf` free of `K` and of `lty_compb`, each change is a weakening or holds
in every rule:
- `lty_compb` at unions.
  - weakenings: `lty_rleaf_comp`, `pctx_rsleaf` (a new `pctx_vcsleaf` alternative),
    `pctx_vcsleaf` (new union nodes);
  - `lty_vrleaf`: no effect;
  - `lty_no_reserved` at unions (`True` → `False`): no longer in a printed premise;
  - `lty_vslft` (printed, but in no rule premise): reachable only through `pctx_vcsleaf`. In
    views, `pctx_vsleaf` uses `lty_sleaf … false`, whose cases are `OfTy` and `ShrBlocked` only,
    so a union hole goes through `pctx_vcsleaf`, which has `α ⊑ lty_rlft`.
- `lty_rlft` at unions. The text of the definitions below does not change, but what they mean does, so these are not textual weakenings:
  - `lty_shr_bor_ok` (`ResUniqLty` case, `Some false`) and `lty_cfacts`, at a resolved referent
    that contains an unfolded union. In `lty_shrok`, the conjunct `lty_shrin` rejects such a
    referent (`lty_vcl` needs `prfn_bfree`), so `lty_shrok` is unchanged.
  - `pctx_vcsleaf` and `lty_rleaf_comp` at nodes that contain unions are new nodes.
  
  This is the only item left of decision 1. The recommendation is (a) without its
  `lty_vrleaf` part.

## 4. Stages, estimates, risks, examples

All stages are on `union-d17`. Gate after each stage: `make -j16 vos && make -j16 vok`, with no
`Admitted`. At the end of D17: `make clean && make -j16`, `make interface-axioms`, the interface
diff in the handover, and a single merge.

| Stage | Content | Estimate |
|---|---|---|
| V1 | `view_uniq` validity conjunct; producers (6), closer, depth/pgrd lemmas | 0.5 d |
| V2 | `view_pctx_valid` (14 constructor cases; 9 copied from `pctx_no_ptr_valid`) | 0.5 d |
| V3 | `lty_vrleaf`/`pctx_rleaf`; `wp_view_racc`, `wp_vplace_racc_res(_root)`, `pctx_rleaf_ofty`; delete `pctx_no_ptr*`; examples compile again | 0.5 d |
| V4 | `pctx_vcsleaf` without `pctx_no_ptr`; `wp_view_sacc`/`pctx_vslft_incl` split; converse `pctx_vsleaf_app` | 0.5 d |
| V5 | Examples E1–E3, manifest, comments, compound-read-share.md §5.11 note | 1 d (slow `Qed`s) |
| then R1… | D17 stage R union work (§3.3) and examples E4–E5 | as in the handover |

Risks:
- **`view_uniq` producers outside place_res_view.v** (V1). Mitigation: grep for every lemma whose
  goal is an `lty_view` of a `UniqLty`. `vos` finds the broken ones quickly.
- **Shared-blocked children at different lifetimes.** The read needs
  `κs = lty_rlft lt = ⊓ βᵢ` alive (`lctx_lft_alive (pctx_alv K lt ⊓ κs)`). Below a nested
  `&uniq{κ'}` the shared view is at `pctx_slft K κ ⊓ κs` (it includes `κ'`). That holds already
  and does not change. For unions (D17), `lty_rlft` takes the intersection over the valid
  children only. A union in leaf form has `OfTy` children (`static`).
- **Zero-sized cells.** These are unchanged. `lty_crleaf` requires `Copy`, so `NoCell`, so no
  cells at all. `lty_vcleaf` keeps its `syn_nozcell` premises, and the union constructors need
  fields without zero-sized cells (as in `lty_shrinb`). Validity does not depend on cells.
- **Slices with dynamic length.** The compound hole is sized (`Copy` → `Sized`; `AsSliceLty`
  nodes are arrays). The path may cross unsized nodes: a box of a slice, `PElem`, `PConcat*`,
  `PAsArray`. Validity is carried at `syn_vbsize` (`oroot_ok`, `ty_vvalid_vbsize`, `pctx_in`
  lengths), as `pctx_no_ptr_valid` already does for the slice steps.
- **`POpened`/`Moved`/`ResUniqLty` in a view.** Their views are `False`, so these cases are
  vacuous, not errors.
- **Statement drift in the examples.** `split; [|done]` must still close `lty_vrleaf lt` (the
  `if` may need `rewrite /lty_vrleaf`).

Examples (V5: compound_view.v, or a new `examples/compound_view_ptr.v` to keep slow `Qed`s
separate):
- E1, a compound struct read behind a box inside a resolved referent: `p: &mut S`,
  `struct S { b: Box<(i32, i32)>, n: i32 }`, `(*p).b` unfolded, its first field shared at `β`.
  `let c = *(*p).b;` uses `type_read_place_instr` with
  `K = PResUniq κ (GPField BL … (POwn 8 PHole))` and `κs = β`. Then the share `&*(*p).b` at
  `α ⊑ κ, β` (`pctx_vcsleaf`).
- E2, a nested unique borrow inside a resolved referent: `p: &mut &mut (i32, i32)`, with
  `(**p).0` shared at `β`: `let c = **p;` (`K = PResUniq κ (PUniq κ' PHole)`).
- E3, below a shared reference in a resolved referent: `p: &mut &(i32, i32)` with the shared
  referent unfolded: `let c = **p;`. This is accepted by `pctx_rleaf` at `PShr` but was
  rejected by `lty_vrleaf`.
- E4 (D17, after R1…): `let c = u.a;` while `x0 = &u.a.x.0` lives, with one level (`V`) and two
  levels (`U` containing the unfolded `V`), in `Owned` mode. Then the same in a view:
  `p: &mut U`, `x0 = &(*p).a.x.0; let c = (*p).a;`.
- E5 (D17), a union behind a pointer in a resolved view: `p: &mut Box<U>`,
  `x0 = &(**p).a.x.0; let c = (**p).a;` and `let c = **p;`.

Each example needs an `!assumptions` line in the manifest.

Order: R0 (V1–V5) first, then the D17 union stages, then a single merge of `union-d17`. R0 does
not depend on the union work. Doing it first means decision 1 no longer has to change
`lty_vrleaf`.

## 5. Decisions needed

1. Accept the internal `view_uniq` change (V1). Fallback: `pctx_no_uptr K`, which allows boxes,
   `PAsArray` and shared references but not nested `&uniq` steps. It needs no view change, but a
   condition remains.
2. Include the share part (V4, `pctx_vcsleaf`). Recommended: it uses the same lemma, and then
   `pctx_no_ptr` can be deleted.
3. Naming: keep `lty_vrleaf` with one argument (proposed), or rename it, e.g. `lty_nrsv`.
4. D17 decision 1, reduced: option (a) without the `lty_vrleaf` disjunct. Only the `lty_rlft`
   union case remains a change that holds in every rule but is not textual (§3.3).
