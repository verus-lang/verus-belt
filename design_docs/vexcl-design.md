# Value-dependent exclusive bytes (`slty_vexcl`)

Design pass (no implementation), on branch `vexcl-design`, from `slice-leftovers-8` at 4fd64b9d
(R8.1 `slty_excl` and its repairs done; the `SumAnyLty` case of `lty_excl` stopped for a
decision, `design_docs/slice-leftovers-handover.md`, "Round 8"). Paths are relative to
`src/lambda_verus/typing/` unless stated otherwise. Names in the sketches that do not exist yet
are new helpers: `slty_vexcl`, `slty_vexclv`, `lty_vxexcl`, `ults_vexcl`, `pctx_svexcl`,
`pctx_vexcl`, `sumany_vexcl`, `lty_sumany_free`.

## 0. The question and the answer

User question (2027-01-01): "If lty_excl needs to depend on the enum variant, then could we have
lty_excl take the spec-representation of the place type as a parameter?"

Answer: yes. Verdict: feasible, and it solves the case exactly.
- The parameter is the place's refinement `r: prfn 𝔄`, and only its structure matters (§1).
  For an unfolded enum, `r = inr s` carries the current variant as data, not as a prophecy. The
  value form (`~~𝔄`) follows through `lty_rfn`.
- At `SumAnyLty EL lts` and refinement `inr s` with `to_xsum s = xinj j r'`, the exclusive
  bytes are those of component `j` at `enum_offset EL 𝔅l j`. This is exactly what
  `sum_any_bnodeb` owns in memory: the rest bytes of `j` and the bytes of component `j` at
  tokens of `γ`, except that component's blocked leaves. So a union node whose field holds
  such an enum can be built (the round-8 step-2 stop does not arise).
- The conversions `SumLty i lt` to `SumAnyLty` and back keep the exclusive bytes at every value
  at which the old place is owned. The premise `PctxNoExclBlockedUnderUnion` therefore becomes
  unnecessary in all 11 printed rules that have it (§3). Dropping it is a pure weakening. No
  join rule gets a new premise.
- The value-dependent version stays internal. The union node interpretations, the frames, and
  `hole_xok` use it. No printed statement mentions it (§3).

## 1. Which representation

### 1.1 What is available where `lty_excl` is used

| use | file | what is in scope | variant determined? |
|---|---|---|---|
| `union_cnode` / `union_onode` (`Xs` = `ults_excl lts`), in `ltype_obownb` (Owned), `ltype_own_ogcp` (Owned, and Uniq through `cpd_own`) | ltype.v:2372, :3476, :3482, :3658 | the union's refinement `r = inr (rc, rs)`, with `rs` holding one optional refinement per field | yes: each valid field's `rs -!! j` is a structured refinement, and an enum below it at `SumAnyLty` has `inr s` |
| `view_union` (`Xs` is only an upper bound for `X`, under `nu`) | ltype.v:3067, :3121 | `r = inr (rc, rs)` | not needed: views contain no `SumAnyLty` (`lty_wfg`: `wp_view s = false`) |
| `sum_any_bnodeb` (the owner of the bytes) | ltype.v:2110 | `r = inr s`, `to_xsum s = xinj j r'` (at `inl` the node is `False`) | yes: `j` |
| frame `pctx_obgownb … x ζm q r tπh Xh …`, the `PUnionF` step (slots at `union_excl (<[i := pctx_excl K Xh]> (ults_excl os))`) | lpath.v:3213 | `x` (current value of the root of the step), `ζm`, `q`, the hole refinement `r`; siblings at `uentries_rfn os ζm q x.2`, struct siblings at `fields_rfn ζm q lb 0 (psepl x)`, slice siblings at `lty_rfn r0 (drop …)` | yes: the siblings' refinements are `lty_rfn` of their current values, and the hole's is `r` |
| `pctx_sexcl m K Xh` / `pctx_excl` (siblings at static `lty_excl`) | lpath.v:3119 | only `K` and `Xh` today; the callers (`pctx_obgownb`, `pctx_xfree`) have `x` | after the change: from `x` |
| `hole_xok K lt lt'` (premise of the hole changes) | pctx_acc.v:1605 | the conversion lemmas (`vplace_conv_*`, `oplace_elt_change_bhole_rc`, …) state the change at a value `y` of the hole and a relation (`(λ _, True) (=)`, `(λ y, ∃ a, y = pinj j a)`, …) | yes: the value `y` |
| exchange lemmas `pctx_obgownb_xexch` / `_xret` / `_xfree`, `pctx_xfree K n` | pctx_xacc.v:908, :1073, :1187, :555 | `x`, `r`; the hole is an exclusive leaf or a sized place that owns its bytes (`hole_xpre`) | the hole's bytes are `[]` or `seq 0 n` at any value; the siblings need `x` (`pctx_xfree` gets an `x`) |
| `lty_bfacts` | ltype.v:2984 | `r` | does not use exclusive bytes |
| `lty_vknown` (printed; `ConcatLty` at `EndLength`: `lty_excl r = []`) | ltype.v:2280 | static | not needed: `lty_vknown (SumAnyLty _ _) = false`, and the conjunct `lty_vknown r` is false whenever `r` contains an enum at any variant outside the pointees of pointers (no `SumAnyLty` inside a shared-blocked place: `lty_shrinb`), and the exclusive bytes stop at pointers, so the value of `lty_excl r` at `SumAnyLty` does not matter there |

### 1.2 The choice

- **The refinement `prfn 𝔄` (recommended primitive).** Node interpretations receive `r`, not
  the value. `sum_any_bnodeb` reads the variant from `r`, so a definition on `r` matches the
  ownership by construction. Only the structure of `r` is read: `inl`/`inr`, the `psum` variant,
  the `Some`/`None` of union entries, and list lengths. Prophecies are never read:
  `PlaceProph` occurs at `inl` only (leaves and folded places), where the exclusive bytes are
  static (`seq 0 (syn_bsize 𝔅)` at `UniqBlocked`/`DropBlocked`, otherwise `[]`). So the result is
  a pure `list nat` that is independent of `π`, and the storage slots (`bkslots`) stay
  non-prophetic.
- **The current value `~~𝔄` (derived form).** The typing rules and the conversion lemmas are
  stated at values. The variant of `lty_rfn (SumAnyLty EL lts) x ζm q` is that of `x`
  (lpath.v:370). `slty_vexclv m lt x := slty_vexcl m lt (lty_rfn lt x ∅ [])`, with the lemma that
  `slty_vexcl m lt (lty_rfn lt x ζm q)` depends neither on `ζm` nor on `q`. The proof is by
  recursion: `blk_rfn` is always `inl`, the union's `decide` and the sum's `psum_proj` read `x`
  only. Because of this lemma, a frame keeps its exclusive bytes when `ζm` grows (new blocking
  entries at other paths).
- **The byte tree (rejected).** `tπ` is a prophecy (`proph btree`), and the bytes do not
  determine the variant in general (niche layouts, invalid payload bytes).
- **Prophetic vs current.** At an owned or unfolded enum node the variant is the current one.
  Inside the body of a unique borrow, the body's refinement is the structured refinement of the
  current value of the borrow (`lty_rfn lt (uniq_bor_current x) ζm (false :: q)`). The final
  (prophetic) value of a borrow is only a leaf refinement (`PlaceGhost`, `inl`).

### 1.3 Sketch

```coq
(* ltype.v, beside slty_excl; the length parameter m of round 8 is kept (§5). *)
Fixpoint slty_vexcl (m: option nat) {𝔄} (lt: lty 𝔄) {struct lt} : prfn 𝔄 → list nat :=
  match lt in lty 𝔄 return prfn 𝔄 → list nat with
  | UniqBlocked _ _ | DropBlocked _ _ => λ _, seq 0 (syn_bsize _)
  | ShrBlocked lt' _ | OpenedLty lt' _ _ _ => slty_vexcl m lt'
  | SumAnyLty EL lts => λ r, match r with
      | inl _ => []                     (* the node is False there *)
      | inr s => sumany_vexcl EL (hmap (λ _ lt, slty_vexcl None lt) lts) s
      end
  | SumLty EL _ i lt' => λ r, match r with
      | inr s => match psum_proj i s with
          | Some r' => (λ k, enum_offset EL _ i + k) <$> slty_vexcl None lt' r'
          | None => [] end
      | inl _ => [] end
  | GStructLty … | UnionLty … | SliceLty … | ArrayLty … | ConcatLty … | AsSliceLty …
  | AsArrayLty … | SliceAtLty … =>
      (* the cases of slty_excl, each child at the refinement that the interpretation
         (ltype_obownb) gives it: rs -!! k, the elements of inr es, inr (take/drop …) at a
         split, inr (parray_to_list rs) at AsSliceLty, the array refinement at AsArrayLty *)
  | _ => λ _, []
  end.
(* sumany_vexcl EL fs s := let 'xinj j r' := to_xsum s in
     (λ k, enum_offset EL _ j + k) <$> (fs +!! j) r'   (the pattern of sum_any_bnodeb) *)
```

- The recursion into the components goes through `hmap`, as `ltype_obownb` does for
  `sum_any_bnodeb` and `union_cnode`.
- At an `inl` refinement of a compound place type, every case gives its static value. The
  interpretation is `False` there, or the place is a leaf, so the choice does not matter.
- The helpers are:
  - `lty_vxexcl lt r := λ m, slty_vexcl m lt r`: the `Xh` of a frame, replacing `lty_xexcl lt`.
  - `ults_vexcl lts rs`: the fields' lists at their entries, replacing `ults_excl lts`.
  - `pctx_svexcl m K x Xh` / `pctx_vexcl`: `pctx_sexcl` with the siblings at `slty_vexclv` of
    their values in `x`.
- `union_cnode UL bk cs Xs p r …` takes `Xs` as a function of the field refinements
  (`plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → list (list nat)`) and evaluates it at the `rs` it
  destructs. The callers pass `ults_vexcl lts`. `uxnd` keeps its form: component `j`'s list has
  no repetitions.

## 2. Stability

The variant, and with it the exclusive set, is fixed while a component holds a blocked leaf:
- There is no context step into a component (`SumAnyLty` has no `PSum`-like step). A component
  is reached after a case, which converts to `SumLty j` at the variant of the value. The
  conversion is exact (§3).
- Writing the enum as a whole is an exclusive access. At a seen union, `hole_xpre` needs a sized
  hole that owns its bytes (`lty_forget`, `pat_tok`) or an exclusive leaf. `lty_forget
  (SumAnyLty _ lts)` needs every component forgettable, so the old exclusive set is `[]` at
  every value. The new hole (`OfTy`, `Moved`) has `[]`.
- Unblocking a leaf changes that leaf's value, through `pctx_xset` at the leaf path, and its
  place type. It changes neither the variants of the enums above the leaf nor their place
  types. The exclusive set changes by that leaf's bytes only, which is what
  `pctx_obgownb_xret` handles today.
- The end of a borrow of the whole enum: the enum is then a `UniqBlocked` leaf (static
  `seq 0 n`). It becomes `OfTy` at the final value, whose variant may differ, with `[]`.
- Writing another field of the union invalidates the field that holds the enum. This needs the
  invalidated field to own its bytes (`lty_forget`), so the field's set is `[]` at any value.
- Other components (variants `i ≠ j`) may hold blocked leaves. They own nothing at variant `j`
  and contribute nothing, at the same value that `sum_any_bnodeb` uses.

Where the value (and hence the set) can change, the set must be re-established:
1. **Hole changes** (`hole_xok`): at the old value `y` and the new value `y'` of the hole,
   related by the rule's relation `R`, and only where the old place holds (`lty_vin lt y`, or
   `pctx_obgownb_in`):
   `hole_xok K lt lt' R := pctx_xseen K → ∀ y y', R y y' → lty_vin lt y →
     slty_vexclv (pctx_hlen K) lt' y' = slty_vexclv (pctx_hlen K) lt y`.
   The `lty_vin` guard is needed for `SumLty i lt → SumAnyLty`: at a value of another variant the
   two sides differ, but the old interpretation is `False` there.
2. **Body switches** (`cpd_rebody_gen`, pctx_acc.v:1120; the column fold with `cpd_rebody_gen`
   in `Uniq` mode). The new body's union nodes evaluate their slots at the new refinement. A
   switch that changes an element's value must show that its union nodes' sets are unchanged.
   This holds when the changed values are at leaves or at sums that keep their variant (every
   existing switch). It is a proof obligation to audit, not a new premise.
3. **Unblock and exchange** (`pctx_obgownb_xexch` / `_xret`, `ltype_obownb_xleaf`): unchanged in
   shape. The hole is an exclusive leaf or owns its bytes. `pctx_xfree K n` becomes
   `pctx_xfree K x n`, because the siblings' sets are read at `x`.
4. **Sibling values**: the frame holds `x`, and hole changes update only the hole path
   (`pctx_xset`). So the siblings' sets do not change while the frame is held.

## 3. Printed impact

The value-dependent version stays internal. `ltype_obownb` is printed as a declaration only
(`… := …`). `union_cnode`, `pctx_obgownb`, `pctx_sexcl`, `hole_xok` and `lty_xexcl` are not
printed.

The printed rules **can** keep their syntactic premises unchanged: the statements stay sound. If
they do, though, the join below a seen union stays rejected (§4), and only new rules (R8.2)
profit. To make the programs of §4 typable, the premise must go (D4).

Printed items that change if D3 (b) and D4 (a) are taken:

| item | change | class |
|---|---|---|
| `lty_excl` (ltype.v, printed `Fixpoint`) | new case `SumAnyLty EL lts`: the exclusive bytes of every component at its offset (the static over-approximation, used only as an emptiness test and for the printed `lty_vknown`) | definition change, neutral: its only remaining printed use, `lty_vknown`, is the same function (§1.1 last row) |
| `PctxNoExclBlockedUnderUnion` (place_sum_any.v:43) | deleted | deletion (no remaining use) |
| `tctx_oplace_sum_sumany` | premise `PctxNoExclBlockedUnderUnion K [lty_excl (lts +!! i)]` removed | pure weakening |
| `type_sum_sumany_oplace_instr` | same | pure weakening |
| `tctx_incl_oplace_sumany_elim` | premise `… (hcmap (λ _ lt, lty_excl lt) lts)` removed | pure weakening |
| `tctx_oplace_sumany_map` | both premises removed | pure weakening |
| `tctx_oplace_sumany_sum` | premise removed | pure weakening |
| `unblock_tctx_oplace_sumany` | both premises removed | pure weakening |
| `type_sum_sumany_vplace_instr` | premise removed | pure weakening |
| `type_sum_sumany_vplace_skips_instr` | premise removed | pure weakening |
| `type_sumany_sum_vplace_instr` | premise removed | pure weakening |
| `type_sumany_vplace_elim` | premise removed | pure weakening |
| `type_case_vplace_sumany_deep` | premise removed | pure weakening |
| the prose of the enums-at-any-variant section ("Below an unfolded union field …") | the sentence on `PctxNoExclBlockedUnderUnion` removed | prose |
| new examples (§4) | new items | new item |

Unchanged:
- `union_excl`, `pctx_xseen`: still printed, through `PctxMoveNoCell`.
- `lty_vknown`, `PctxUExcl`, `pctx_uexcl`.
- Every other printed rule.

Removing a type-class argument changes the explicit `@`-arity of those rules. The examples solve
the premise by `Hint Extern`, so no printed example changes.

The join rules need no new premise. `vplace_conv_sum_sumany` (place_sum_any_deep.v:106) and
`oplace_elt_sum_sumany_rc` (place_sum_any.v:~236) keep their conversion at the value: `y` at
variant `i` (otherwise the `SumLty i` interpretation is `False`) gives
`slty_vexclv m (SumAnyLty EL lts) y = slty_vexclv m (SumLty EL tyl i (lts +!! i)) y`. The
internal premises `(pctx_xseen K → lty_excl (lts +!! i) = [])` of these lemmas, of
`oplace_elt_sumany_sum(_rc)` and of `vplace_conv_sumany_sum` are removed. So is the local
instance at elaborated_drop.v:959.

## 4. Programs

Typable after the change (none is typable today):

1. The join below a union behind a unique borrow:
   ```rust
   union U { a: Option<u32>, b: u64 }
   fn f(u: &mut U, other: &mut u32) {
       let r: &mut u32;
       unsafe { match u.a { Some(ref mut x) => r = x, None => r = other } }
       *r += 1;
   }
   ```
   On the `Some` path the payload is `UniqBlocked`. The join `type_sum_sumany_vplace_instr` runs
   at `K = … PUnionF a PHole` (seen). Today `PctxNoExclBlockedUnderUnion K [lty_excl (Some
   component)]` fails. After the change nothing is needed. The owned form (`let mut u: U`) works
   the same way, through `tctx_oplace_sum_sumany`.
2. The same inside a slice element: `v: &mut [(U, u32)]`, the match on `v[i].0.a`, then
   `v[i].1 = 5;`, then `*r += 1;`. Rust accepts it: same index, disjoint fields. The element's
   union node is built at the element's refinement. The write to `v[i].1` is outside the union
   (no seen union).
3. Payloads that overlap across variants, the case where the over-approximation (b') fails:
   ```rust
   #[derive(Clone, Copy)] enum E { A(u32), B(u64) }
   union W { e: E, raw: [u8; 16] }
   // unsafe { match w.e { E::A(ref mut x) => r = x, E::B(_) => r = other } }
   ```
   At variant `B`, the exact set is `[]` and `B`'s payload is at counters. At variant `A`, the set
   is `A`'s payload. No condition relates the two.
4. A sibling of the hole that is an enum at any variant, below a union field:
   ```rust
   #[derive(Clone, Copy)] struct P { o: Option<u32>, n: u32 }
   union U2 { p: P, w: u64 }
   // unsafe { match u.p.o { Some(ref mut x) => r = x, None => r = other }; u.p.n = 3; } *r += 1;
   ```
   The write to `u.p.n` is an exclusive access below the union: `PctxUExcl` holds, since `w` is
   invalid. The frame's union node reads the sibling `p.o`'s set at its value (`Some`: the
   payload bytes).
5. Non-slice nestings:
   - `Box<S>` with `S { u: U, n: u32 }`.
   - A union in a union field (`union V { u: U, w: [u8; 8] }`, both unions seen).
   - An enum at any variant in a struct in an array field of a union (`[P; 2]`, the array at
     `AsSliceLty`, `m = Some 2`).
   - `Option<(u32, u32)>`-like payloads with a part borrowed.
6. The enum-payload part of R8.2: a column of `Some` payloads of a union field of the
   elements. Each element's union node holds its own element's variant (§5).

Still excluded:
- Exclusive accesses below a union whose field of the hole has valid siblings covering it
  (`PctxUExcl`, `hole_xpre`). This is orthogonal.
- The array part of R8.2: the column through a union field into the slice place of an array
  (`pctx_hlen K = Some n`). It still needs its new rules and the partial exchange
  (`design_docs/slice-leftovers-handover.md`, "R8.2").
- Enums at any variant in views, or as the whole referent in `Uniq` mode (`lty_wfg`). This is
  unchanged.
- A context step into a component (a case first). This is unchanged.

## 5. Interaction with round 8 (`slty_excl` length parameter, `hole_xok` at `pctx_hlen`)

- The length parameter `m` is kept (D2 (a)). `slty_vexcl m lt r` has the cases of `slty_excl m
  lt`, and reads only the variants and the per-element refinements from `r`. So `pctx_shlen`,
  `pctx_hlen`, the `min` of `PConcatL`, `pctx_sexcl_hlen`, `pctx_obgownb_xh_hlen` and
  `pctx_xseen_shlen` keep their statements. The frames still read `Xh` at `pctx_hlen K`
  only.
- `Xh` keeps its type `option nat → list nat`. At the plug and unplug lemmas it is
  `lty_vxexcl lt r` instead of `lty_xexcl lt`. The hole's refinement `r` is fixed in the frame
  (`pctx_ogown` quantifies `r` and `Xh` together).
- `hole_xok` stays at `pctx_hlen K` (§2.1). `hole_xok_of_eq` becomes `hole_xok_of_static`:
  when `lty_sumany_free lt` and `lty_sumany_free lt'` hold (decided by computation), a static
  equality `lty_xexcl lt' = lty_xexcl lt` gives the value equality. This follows from
  `slty_vexcl m lt r = slty_excl m lt` for an `lt` without `SumAnyLty` and an `r` of the
  interpretation's shape. The other call sites use value versions of the recursion lemmas, with
  the same proofs and a `SumAnyLty` case at the variant of `r`:
  - `lty_excl_forget`, `lty_cunblk_excl`, `lty_shrinb_excl`, `crleaf_excl_gen`;
  - `lty_colok_excl`, `lty_excl_sliceat_elem`, the `lty_vcleaf` facts;
  - `lty_excl_struct_ofty`, `lty_excl_array_ofty`, `lty_excl_plug_concats`.
- With D3 (b), the emptiness premises (`lty_excl lt = []`, `∀ m, slty_excl m lt = []`, about 25
  internal sites, e.g. place_shrblk_conv.v:151, place_res_ops.v:130) keep their form, through
  the lemma `slty_excl m lt = [] → ∀ r, slty_vexcl m lt r = []`. It holds because the
  `SumAnyLty` case of the static version covers every component.
- In a column (`SliceLty lt'` at `Some n`), each element uses its own refinement. A column of
  enums at any variant (`lty_colok` admits `SumAnyLty`) has the exact bytes of each element's
  variant.
- D2 (b), deriving the length from `r` (`length es`) and dropping `m`, would be exact at
  unknown lengths too, and would remove `pctx_shlen`. It rewrites the round-8 machinery, and no
  listed program needs it: a slice of unknown length is never inside a union field, since the
  fields are sized.

## 6. Effort

| stage | content | size |
|---|---|---|
| V1 (ltype.v) | `slty_vexcl`, `sumany_vexcl`, `slty_vexclv`; independence from `ζm`/`q`; `lty_sumany_free` with the static bridge; the emptiness lemma; `NoDup`; static `SumAnyLty` case (D3); `union_cnode`/`union_onode` with `Xs` a function of `rs`; the union cases of `ltype_obownb`/`ltype_own_ogcp`; `view_union` keeps static `Xs` (bridge lemma: no `SumAnyLty` in views) | rebuilds everything above ltype.v |
| V2 (lpath.v, pctx_acc.v, pctx_xacc.v) | `pctx_svexcl` with `x`; the `PUnionF` step of `pctx_obgownb` at `ults_vexcl os x.2` and `pctx_vexcl K y Xh`; plug lemmas (`slty_vexcl_plug`, under `pctx_obgownb_in`); `hole_xok` value form; `pctx_obgownb_xok`; `pctx_xfree` with `x`; `xexch`/`xret`/`xfree`; `vroot_bframe` | the core of the change |
| V3 (about 40 files; 74 `hole_xok` and 144 `lty_xexcl` occurrences) | call sites through `hole_xok_of_static` (mechanical); value versions of the recursion lemmas (§5); the `cpd_rebody_gen` audit (§2.2) | mostly mechanical, as the R8.1 repairs |
| V4 | removal of `PctxNoExclBlockedUnderUnion` (place_sum_any.v, place_sum_any_deep.v, elaborated_drop.v; 11 printed rules); examples 1, 3, 4 of §4 (example 2 if a slice focus is cheap); closing (interface, closure check, axioms) | small |

Estimate:
- 2 to 3 rounds. R8.1, a signature change of the same reach, took one round plus a repair
  round. V1 and V2 fit in one round, V3 takes one round, and V4 with the closing fits in one
  round or joins V3.
- It should precede R8.2, whose enum-payload part depends on it.

Risks:
- The dependent plumbing of the refinement descent: `ConcatLty`/`AsArrayLty` must split `r` as
  `ltype_obownb` does, or the plug lemma fails.
- The `cpd_rebody_gen` audit.
- The `Uniq`-mode union node in `cpd_own` bodies.

## 7. Decisions

1. **D1. Representation of the parameter.**
   - (a) The refinement `prfn 𝔄` (structure only), with the value form `slty_vexclv` derived
     through `lty_rfn`.
   - (b) The current value `~~𝔄` as primitive, with the nodes reading `prfn_wit r`.
   - (c) The byte tree (not possible, §1.2).
   - Recommendation: (a).
2. **D2. The round-8 length parameter.**
   - (a) Keep `m`, and read only variants and element refinements from `r`.
   - (b) Replace `m` by the length of `r`, removing `pctx_shlen`/`pctx_hlen`.
   - Recommendation: (a). (b) is optional later and unneeded by the listed programs.
3. **D3. The static (printed) `lty_excl` at `SumAnyLty`.**
   - (a) Keep `[]`, and add an internal emptiness predicate at the ~25 sites.
   - (b) The static over-approximation (every component at its offset), a neutral printed
     definition change, so that `lty_excl lt = []` means "no exclusive bytes at any value".
   - Recommendation: (b).
4. **D4. `PctxNoExclBlockedUnderUnion` in the 11 printed rules.**
   - (a) Remove the premise and the class (pure weakenings).
   - (b) Keep the printed statements unchanged. The joins below a seen union then stay
     untypable, and only the union nodes inside elements become buildable, for new rules.
   - Recommendation: (a).
5. **D5. Form of `hole_xok`.**
   - (a) At values, guarded by `lty_vin` and the rule's relation.
   - (b) At every refinement (too strong: `SumLty i` versus `SumAnyLty` differ at other
     variants).
   - (c) Keep it static, with special lemmas for the two conversions. The frame needs the
     value equality anyway.
   - Recommendation: (a).
6. **D6. Sequencing.**
   - (a) Right after R8.1 (on top of `slice-leftovers-8`), before R8.2.
   - (b) After R8.2's array part, which does not depend on it.
   - Recommendation: (a), because R8.2's enum-payload part and its example need it.
7. **D7. Examples in the implementation round.**
   - (a) Examples 1, 3, 4 of §4.
   - (b) Also example 2 (slice element).
   - Recommendation: (a), with (b) if a focused element below a unique borrow reaches the
     union without new rules.
