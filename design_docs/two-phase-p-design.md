# Gap 9: two-phase borrows over a live shared loan (D2) and array reassignment after a pattern move (G5)

Design pass, 2026-12-15, against `main` at `5d2b3307`; nothing was built.

Status: **decided** (user, 2026-12-15): A1 design P (reservation as an address computation,
activation as an ordinary unique borrow); A2 delete the `RsvBlocked`/`&rsv` family once P covers
its uses; A3 activation is a separate instruction; A4 the proposed rule names; A5 no ban on
writes in phase 1; B1 G5 via the struct view of arrays plus an example; B2 W-b shelved.
Queued for implementation. Paths are relative to `src/lambda_verus/typing/`.
Claims marked *(expected)* were not checked in Coq.

The Rust test programs were kept outside the repository (`t01.rs`–`t42.rs`, each is
`common.rs` plus one function; `g5.rs`, `g5e.rs`). I compiled them with the installed
`rustc 1.100.0 (2026-11-09)`, `--crate-type lib --emit=metadata`, in three modes: edition 2021
(NLL), edition 2018 (NLL), and `RUSTC_BOOTSTRAP=1 -Zpolonius=next`. **All three modes agree
on every program**, so the tables give one verdict per program. I took the MIR with
`-Zmir-opt-level=0 --emit=mir`.

## 0. Summary

- **(a) Recommendation: a from-scratch redesign, "P" (§4).** In MiniRust, and so in
  VerusBelt, a two-phase reservation is only the computation of a pointer: there is no retag,
  and the program does nothing through that pointer before activation. So:
  - **reservation** = compute the address of the place, as a raw pointer
    (`ptr_ty`/`rptr_ty`). The place is not touched. The spec records the equation
    `w = the address of the hole`.
  - **activation** = an ordinary unique borrow (`type_borrow_place_instr`, all its cases),
    taking the reserved pointer instead of evaluating the path again. The rule checks the
    equation in the VC.

  The "promise" is the spec equation, and it needs no ghost state. P covers every two-phase
  program in §2 that rustc accepts, including cases the current design and option (i) cannot
  type: a reservation of a whole struct while one of its fields is shared, the referent of a
  shared `&mut`, runtime indices, and a sibling written during phase 1. It changes no existing
  printed statement. It makes `RsvBlocked`/`&rsv` redundant; deleting them is optional and
  needs approval.
  - Estimate: **4.5–6.5 days** without the deletion, plus 2–3 days for the deletion.
- **(a) The alternatives** (§3):
  - (i) extend the current design with a reservation over `ShrBlocked (OfTy ty) β`. The unique
    borrow can only be created at `†β`, and both the value and the place need what that
    creation produces. So (i) needs either an activation lemma that unblocks the two elements
    together, or a ghost mailbox with mask problems, plus a variant of the `Uniq`-mode
    reborrow that allocates the variable now and borrows later. It covers only the leaf
    cases. 2–3 weeks, highest risk.
  - (H) the translator hoists the reservation above the first share. Zero proof work, partial
    coverage.
  - (T) the translator moves the `&mut` to the activation point. Zero proof work, full
    coverage, but the program is equivalent to the MIR only by borrowck's guarantee, which is
    not verified.
- **(b) G5 as stated is typeable today** *(expected)*. Arrays are structs
  (`array_ty n ty = struct_ty (array_lay n 𝔄) (hreplicate n ty)`), and
  `tctx_unfold_oplace_array` gives `ArrayFieldsLty`, a `StructLty`. `lty_forget` covers struct
  places, so after `let [a, _] = arr;` (element 0 `Moved`) the whole write `arr = [..]` goes
  through `pctx_wty_keep`. What remains:
  - an example to confirm it (0.5 day);
  - a translation note: by-value subslice patterns `rest @ ..` on arrays, and rustc's
    elaborated `drop(arr[1..2])`, are translated element by element.

  W-b (slice places in `lty_forget`) is only needed if slice-form array places with moved
  parts must be overwritten or forgotten. I found no rustc-accepted program that needs it,
  given the struct view. If wanted, it costs 1.5–2.5 days (§6.3).

## 1. Two-phase borrows today

Design: `design_docs/two-phase-borrows.md` (implemented 2026-11-15). Files: `reserved_uniq.v`
(200 lines), `place_two_phase.v` (640), `examples/two_phase.v` (329). The `RsvBlocked` and
`PatRsvBlocked` cases are spread over about 30 more files: `ltype.v`, `lpath.v`, `bown_obs.v`,
`place_res_view.v`, `place_union.v`, and others.

- **Creation.** `type_two_phase_borrow_place_instr` (place_two_phase.v:499). It is at the
  positions of `type_borrow_place_instr`, with the same program `&ᵘ (pctx_vptr K p)` and the
  same transformer (`∀ m1, uniq_bor_current m1 = pctx_get K x.1 → post -[m1; (x.1, (path, ξi
  m1) :: x.2)]`). The hole must be `OfTy ty`. Extra premises: `κ' ⊑ α`, and `κ'` alive.
  - Mechanism (R-b): the full borrow `b1` of the hole is created at `α` now (`Owned`:
    `proph_loan_intro` + `proph_loan_borrow_gen_pc`; `Uniq` whole referent:
    `uniq_body_lift_reborrow`). Then `b1`'s token is borrowed at `κ'` and the payload shared
    (`uniq_body_share_tok`).
  - The value `w ◁ᵥ &rsv{α,κ'} ty` holds the shared view at `κ'`, a guard of the token, and
    `[†κ'] ={lazyB}=∗ uniq_body … α`.
  - The hole becomes `RsvBlocked ty α κ'`: `b1`'s lender (as `UniqBlocked`) plus the same
    persistent view.
- **Refinement and prophecy.** The value has the refinement of `&uniq` (current value at
  reservation, final `π ξ₁`). The place's refinement is that of `UniqBlocked`,
  `PlaceGhost x ξ₁`. `ξ₁` is created and constrained (`pc_cstr` at the current bytes) at
  reservation. Nothing in phase 1 changes it.
- **Phase 1.** The place is read through `lty_rleaf_rsvblk` and shared through
  `lty_sleaf_rsvblk` at `α' ⊑ κ'`. The value is read through `tctx_reserved_uniq_shr`.
- **Activation** is `Endlft κ'`: `unblock_tctx_reserved_uniq` (the value becomes
  `&uniq{α}`, `a' = a`) and `unblock_tctx_vplace_rsv_deep` (the place becomes `UniqBlocked ty
  α`).
- **Examples:** `rsv_read`, `rsv_share_write`, `rsv_set_snd`. The NLL survey also checks D1
  (`v.push(v.len())`) and D3 (`self.v.push(self.v.len())`).
- **The limit (D2).** The reservation needs `OfTy ty` at the hole, because it builds `b1` at
  once. While a shared loan `β` is live, the hole is `ShrBlocked (OfTy ty) β`: its bytes are in
  `β`'s fractured borrow, so no full borrow at `α` can be made before `†β`.
- **A side cost.** `pctx_rleaf (PResUniq _ K)` has the extra premise `lty_nrsv`, because a
  reserved leaf is not readable in a resolved view.

## 2. What rustc allows (rustc 1.100.0; the same verdict in 2018, 2021 and Polonius-next)

### Accepted

| file | program body | VerusBelt today | P |
|---|---|---|---|
| t02 | `v.push(v.len())` | yes (D1) | yes |
| t01 | `let r = &v; v.push(r.len())` (D2) | **no** | yes |
| t07 | `let r = &v; v.push(r.len() + v.len())` | no | yes |
| t10 | `let r = &v; v.push({ let k = r.len(); k })` | no | yes |
| t17 | `let r = &v; let r2 = &v; v.push(r.len() + r2.len())` | no | yes |
| t24 | `let r = &v; v.extend_from_slice(&[r.len()])` | no | yes |
| t25 | two D2 pushes in a row | no | yes |
| t38 | `let r = &v; v.push(if c { r.len() } else { 0 })` (a join in phase 1) | no | yes (the equation crosses the join, §4.5) |
| t39 | `let r = &v; v.push(r.iter().sum())` | no | yes |
| t12 | `let r = &v[0]; v.push(*r)` (`Index::index` ties `r` to `&v`) | no | yes |
| t37 | `let r = &v[0]; v.push(r.clone())` | no | yes |
| t11 | `b: Box<Vec>`; `let r = &b; b.push(r.len())` | no | yes |
| t09 | `m: &mut Vec`; `let r = &*m; m.push(r.len())` (whole referent, `Uniq` mode) | no | yes |
| t21 | `let r = &mut v; let s = &*r; r.push(s.len())` | no | yes |
| t33 | `m: &mut Vec`; `let r = &m; m.push(r.len())` (`m` itself shared) | no | yes (address read through the shared leaf, §4.3) |
| t03 | `let r = &s.a; s.set(r.len())` (whole `s` reserved, field shared) | no | yes |
| t23 | `let r = &s.a[0]; s.set(*r)` | no | yes |
| t31 | `let r = &s.a; s.b = 1; s.set(r.len())` (a sibling written before the reservation) | no | yes |
| t22 | `let r = &s; s.set(r.b)` | no | yes |
| t08 | `let r = &s; s.a.push(r.a.len())` (a field reserved inside a shared struct) | no | yes (projection reservation, §4.3) |
| t14 | `let r = &s.b; s.a.push(*r)` | yes (disjoint fields) | yes |
| t30 | `x.0.push({ x.1 = 3; x.1 })` (a sibling written in phase 1) | yes (sibling) | yes |
| t36 | `s: &mut [i32]`; `s.swap(0, s.len() - 1)` (unsized whole referent) | yes (proved, no example) | yes (fat pointer) |
| t40 | `a: [Vec; 3]`; `a[i].push({ i = 0; 1 })` (the MIR copies `i` to a temp first) | gap F1 | yes, if the runtime-index borrow exists |
| t41 | `a[i].push(a[j].len())` | no (F1/F3) | yes, with runtime-index borrow and share |
| t42 | `let r = &a[i]; a[i].push(r.len())` | no | as t41 |
| t04 | `v[i] = v.len()` (the MIR evaluates the right-hand side first: no two-phase conflict) | yes | yes |
| t15 | `let r = &v; drop(r); v.push(v.len())` | yes | yes |
| t19 | `let r = &x; x += *r` (built-in `+=`, no borrow) | yes | yes |
| t20 | `let r = &v; v[0] = r[1]` (array; the right-hand side first) | yes | yes |

### Rejected (both designs must, or may, reject)

| file | program body | why |
|---|---|---|
| t05, t16 | `let r = &v; let t = &mut v; …` / `Vec::push(&mut v, r.len())` | an explicit `&mut` is not two-phase |
| t06, t18 | `let r = &v; v.push(…); r.len()` | the shared loan is used after activation |
| t13 | `let r = &v; v[0].push(r.len())` | `index_mut(&mut v)` is activated before the arguments |
| t32 | `v[v.len() - 1] = 0` | same |
| t26, t27, t28 | `m.push({ m = o; 0 })`, likewise for a box and an owned `v` | a reservation forbids writes to the place and its prefixes |
| t29, t34 | `v.push({ let r = &mut v; … })`, `v.push(v.pop().unwrap())` | a mutable use in phase 1 |

**MIR facts that matter.**
1. The reservation is a separate statement, `_4 = &mut _1`, and `_4` is used only by the
   activating call. Between the two there are arbitrary statements, calls (with unwind edges)
   and joins.
2. Index operands are copied into temporaries before the reservation (t40: `_5 = copy _2;
   … _4 = &mut _1[_5]`), so the reserved place's path is stable.
3. Borrowck forbids, during phase 1, writes and mutable borrows of the reserved place and of
   its prefixes (t26–t29), but allows writes to siblings (t30, t31). So **the address of the
   reserved place is the same at activation as at reservation** in every accepted program.

## 3. Design options for (a)

### (i) Extend the current design: a reservation over `ShrBlocked (OfTy ty) β` (`κ' = β`)

This is the fix proposed in the gap note.

- **What it needs.**
  - The reservation's shared view is the existing `β` view (from the leaf), so `&rsv` and the
    place keep the persistent view.
  - `b1 = &{α}` of the hole can only be created at `†β`, from the `ShrBlocked` inheritance
    `Inh_β`. `ξ₁` must be allocated now, because the spec of the reservation names it:
    `proph_loan_intro` now, `proph_loan_borrow_gen_pc` at `†β`. Both exist (proph_bor.v:845,
    343).
  - At `†β`, the **value** needs `b1` and the **place** needs `b1`'s lender `i1`, and the two
    are produced by one `llftl_borrow`. Two ways to share the result:
    - (i-a) **an activation lemma on the pair**:
      `unblock_tctx E L β (w ◁ᵥ &rsv{α,β} ty +:: p ◁ₗ K[RsvShr ty α β] +:: T) (w ◁ᵥ &uniq{α} ty
      +:: p ◁ₗ K[UniqBlocked ty α] +:: T')`. It needs a ghost link (a `ghost_var` keyed by `ξ₁`)
      so that the pair agrees on `(l, x, d, g)`. The value's `idx` (the index of the borrow)
      is not known at reservation, so `a' = a` weakens to equality up to `idx`. A leaked `&rsv`
      needs a second lemma for the place alone, which creates `b1` and drops it.
    - (i-b) **a mailbox invariant** (whoever comes first fires `Inh_β`, creates `b1` and `i1`,
      and leaves the other side's half). This keeps today's two separate unblock statements,
      but: the invariant must be opened inside the `lazyB` update while `Inh_β` itself needs
      `lazyB` (a mask conflict, which needs a different namespace layout for the
      inheritance); its contents come out under `▷` (a credit or step per side); and in
      `Uniq` mode the first side may be the value, which cannot do the rebody of the enclosing
      body (that needs the place access).
  - **`Uniq` mode (t09).** `uniq_body_lift_reborrow` (place_puniq.v:1529) must be split into
    "allocate `ζ` and reserve the enclosing bodies on it now" and "rebody, and borrow at `†β`".
    The second half needs the access of `K`, so only the place side can run it, which forces
    (i-a).
  - **The lifetime order.** `β ⊑ α`, so the translator must create `α` before the share
    (`Newlft α; Newlft β ⊑ₗ [α]`). P3 hoisting allows that.
- **Coverage.** The leaf cases (t01, t07, t10–t12, t17, t24, t25, t37–t39) and, with the
  split reborrow, t09 and t21. **Not** covered:
  - t03, t23, t31: the reserved struct is `StructLty [ShrBlocked …; OfTy …]`. A whole-struct
    share at `β` first would need a reservation from a compound `ShrBlocked lt β`, whose
    inheritance gives back a place that is not `OfTy`.
  - t08, t22: a field reserved inside a shared leaf: one inheritance, so the leaf cannot be
    split.
  - t33: the referent of a shared `&uniq` leaf.
  - t41, t42.
- **Soundness sketch.** Standard if (i-a): at `†β` the pair lemma fires `Inh_β` (one step),
  `proph_loan_borrow_gen_pc` at the frozen bytes (the share kept `fbs`, so `pc_cstr` holds),
  gives `b1` to the value and `i1` to the place. The `RsvShr → UniqBlocked` place is then the
  ordinary lender.
- **Printed rules.** A new `lty` constructor (or a second interpretation of `RsvBlocked`,
  against the "only core and pattern matter" invariant), a new `&rsv` variant, the pair
  lemma, and a weaker `a' = a`. The existing statements stay.
- **Effort.** 2–3 weeks (the gap note's "1 week" is for the `Owned` leaf only). The risk is
  the highest of the options: the 84 `lty_ind'` uses, the ghost link, and the split reborrow
  in uniq_util/place_puniq.

### (H) Translation: hoist the reservation above the first share of the "shared episode"

The existing rules then apply: `RsvBlocked ty α κ'` with `β ⊑ κ'`, re-shared with
`lty_sleaf_rsvblk`, and projections through `pctx_sleaf`.
- It works if nothing between the hoist point and the original reservation writes to the
  reserved place: t01, t07, t10–t12, t17, t24, t25, t37–t39, t09, t21, and probably t03 and
  t23 *(expected; the projection share inside a reserved leaf)*.
- It fails on t31 (a write to `s.b` between the share and the reservation) and t33.
- No Coq work. The program differs from the MIR by an earlier pointer computation.

### (T) Translation: drop the reservation; emit `&mut` at the activation point

By §2 fact 3 the delayed path evaluates to the same pointer. Every accepted program in §2 is
then an ordinary borrow after the shared loans end, which the existing rules type (given
F1 for t41/t42). No Coq work, and `RsvBlocked` becomes unused. **Cost:** the program differs
from the MIR (the reservation statement disappears and the call uses a new temporary), and
the equivalence rests on borrowck, which VerusBelt does not check.

### (P) From scratch: a reservation is an address, an activation is a borrow at a given pointer (recommended)

This is the verified version of (T); §4 gives the design.

The other from-scratch shapes I considered:
- **(ii-a) "shared borrow at a fresh lifetime plus a promise".** P plus a share of the place
  at `κ'` in phase 1. The share is not needed for soundness: VerusBelt is not a borrow
  checker, and a write in phase 1 only changes what activation borrows. It would bring back
  the `ShrBlocked`/`RsvBlocked` interplay, so I recommend against it. It would only be needed
  for a reservation that must be *read through*, which Rust forbids.
- **(ii-b) "two borrows with an ordering constraint".** This is (i): a borrow made now and
  completed at `†β`.

### Comparison

| | today | (i) | (H) | (T) | **(P)** |
|---|---|---|---|---|---|
| D1 `v.push(v.len())` | yes | yes | yes | yes | yes |
| D2 leaf cases (t01, t07, t10–t12, t17, t24, t25, t37–t39) | no | yes | yes | yes | yes |
| `Uniq` whole referent (t09, t21) | — | +3–5 d | yes | yes | yes |
| field shared, struct reserved (t03, t23) / sibling written (t31) | no | no | t03, t23 only | yes | yes |
| reserved inside a shared struct (t08, t22), shared `&mut` (t33) | no | no | partly | yes | yes |
| runtime indices (t41, t42) | no | no | no | with F1 | with F1 |
| new semantic machinery | — | deferred borrow, ghost link, split reborrow | none | none | none (raw pointers, an equation in the VC) |
| prophecy | `ξ₁` at reservation | `ξ₁` at reservation, borrow at `†β` | today's | the borrow's | the borrow's, at activation |
| changes to existing printed statements | — | additions; `a' = a` up to `idx` for the new variant | none | none | none (additions); optional deletion |
| MIR fidelity | exact | exact | reordered | statement moved | exact (plus a `Skip`-only activation marker) |
| proof effort | — | 2–3 weeks | 0 | 0 | 4.5–6.5 d (+2–3 d deletion) |

## 4. Design P

### 4.1 Rules

**Reservation = `AddrOf`** (MiniRust `&raw mut place`, also usable for `addr_of_mut!`):

```coq
(* place_raw.v (new), after place_puniq.v *)
Lemma type_reserve_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
    (lt: lty 𝔅) :
  pctx_uniq_bor_ok K →                         (* the positions of type_borrow_place_instr *)
  lctx_lft_alive E L (pctx_lft K) →            (* the pointers on the path can be read *)
  typed_instr E L I +[p ◁ₗ pctx_plug K lt]
    (&ᵘ (pctx_vptr K p))                       (* the program of today's two-phase rule *)
    (λ w, +[w ◁ᵥ rptr_ty (syn_kind 𝔅); p ◁ₗ pctx_plug K lt])
    (λ post '-[x], λ mask π,
       post -[(pctx_vloc K (lty_size lt) x.1, syn_pmeta (pctx_get K x.1)); x] mask π).
```

- The hole may be anything: `OfTy`, `ShrBlocked _ β`, or a compound node. The place, its
  refinement and its blocking map are unchanged.
- The proof is the first half of the borrow case lemmas: an access, `wp_pctx_vfbptrs` /
  `wp_pctx_vbptr` for the pointer, then close at the same state (no closer premises).
- For a sized hole, `rptr_ty MKThin` is `ptr_ty` (`tctx_rptr_to_ptr`).

**Activation = a borrow at a given pointer:**

```coq
Lemma type_activate_place_instr {𝔅 𝔄} E L I p w (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
    α (ty: type 𝔅) :
  pctx_uniq_bor_ok K → elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
  typed_instr E L I +[w ◁ᵥ rptr_ty (syn_kind 𝔅); p ◁ₗ pctx_plug K (OfTy ty)]
    (&ᵘ w)                                     (* (Skip;; Skip);; w *)
    (λ w', +[w' ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug K (UniqBlocked ty α)])
    (λ post '-[a; x], λ mask π,
       a = (pctx_vloc K (lty_size (OfTy ty)) x.1, syn_pmeta (pctx_get K x.1)) ∧
       ∀ m1: ~~ (uniq_borₛ 𝔅), uniq_bor_current m1 = pctx_get K x.1 →
         post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
```

- This is `type_borrow_place_instr` with the pointer taken from `w` and the conjunct
  `a = …`, which is the promise.
- **The proof.** Factor each of the four case lemmas of `type_borrow_place_instr`
  (`type_borrow_vplace_owned`, `_uniq_fat`, `_fat_instr`, and the dispatcher) over the
  pointer: "an expression `e` with `WP e {v, v = ptr_value lK pm}` inside the access".
  - The existing rule instantiates `e := pctx_vptr K p` with `wp_pctx_vfbptrs`.
  - Activation instantiates `e := w`. The equality comes from `Obs` by `proph_obs_sat`
    (prophecy.v:1447): the conjunct does not depend on `π`, so it holds outright.
  - The existing statements stay word for word.
- **Projection forms** (stage 3):
  - `type_reserve_proj_instr`: the address `pe_addr (proj_place K K' p)` of a projection
    *inside* a leaf, also a shared one (t08, t22, t33: `pe_ptr_proj_place`, lpath.v:4623).
    Its spec equation is `pctx_vloc (pctx_app K K'') …` of the place after the leaf is
    unfolded.
  - The activation of `type_borrow_proj_instr` at a given pointer.

### 4.2 How the examples go

- **D2, t01.**
  ```
  let r = &v                  (share at β: v ◁ ShrBlocked (OfTy Vec) β)
  let t = &ᵘ v                (type_reserve_place_instr: t ◁ᵥ ptr_ty, the address of v)
  let n = len(r)              Endlft β   (v ◁ OfTy Vec)
  Newlft α
  let t' = &ᵘ t               (type_activate_place_instr: t' ◁ᵥ &uniq{α} Vec, v ◁ UniqBlocked)
  push(t', n)                 Endlft α
  ```
  The VC conjunct is `l_v = l_v`, where `l_v` is the box location in `v`'s refinement, which
  nothing changed.
- **D1, `v.push(v.len())`.** The same, without `r`. Today's `RsvBlocked` route is no longer
  needed.
- **t03, t31.** Reserve `s` while it is `StructLty [ShrBlocked (OfTy Vec) β; OfTy usize]`.
  `s.b = 1` is a sibling write; `pctx_vloc` of a local root does not depend on field values.
  At `†β`, fold `s`, then activate.
- **t09, t21.** `K = PUniq κ PHole`, fat or thin. The equation is about the pointer component
  of `m`'s refinement.
- **t36.** `rptr_ty MKLen`: the fat pointer, length = `syn_pmeta` of the referent.

### 4.3 Soundness sketch

The reservation owns nothing and changes nothing: its value is a raw pointer, which is
`Copy` and needs no resolution or cleanup on unwind paths. The activation is an ordinary
borrow created at activation. Its proof is that of `type_borrow_place_instr`, except that the
pointer value comes from the context with a proof that it equals the hole's pointer. So P adds
no semantic content beyond existing lemmas, and adequacy is untouched.

VerusBelt then accepts more than rustc: a write to the reserved place in phase 1 (t28) is
fine, because activation borrows the new value at the same address. A write to a prefix
(t26) makes the VC conjunct false, so the VC rejects it.

### 4.4 Prophecy and refinement

- The borrow's prophecy variable is created at activation. The "current value" in the spec is
  the value at activation, which equals the value at reservation in every rustc-accepted
  program.
- There is no `PlaceGhost` witness invariant (§9 risk 1 of two-phase-borrows.md), and no
  shared-view-at-`κ'` bookkeeping.
- Lifetimes are simpler: `α` can be created right before activation. There are no `κ' ⊑ α`
  or `β ⊑ α` constraints, and phase 1 adds no non-LIFO ordering (A2).

### 4.5 Costs specific to P

- **The equation crosses joins and loops in phase 1** (t38; loops inside arguments are rare).
  The translator puts `w = thin_ptr(x)` into the transformer of the continuation (P3 signatures),
  as for any relational fact. For local roots and box/`&mut` derefs the equation relates two
  components of the arguments, which nothing between changes, so SMT discharges it.
- **An extra `Skip`-only activation instruction** `&ᵘ w` before the call (the number of steps
  never matters).

### 4.6 Effect on printed rules

**Additions:** `type_reserve_place_instr`, `type_activate_place_instr` (and later the two
projection forms), and the generalized pointer lemma (internal, or printed if the manifest
wants it). No existing statement changes.

**Optional deletion (needs approval).** Delete the whole two-phase section of interface.md
(§"Two-phase borrows", lines 9283–9400):
- the types and rules: `reserved_uniq_ty`, `type_two_phase_borrow_place_instr`,
  `tctx_reserved_uniq_shr`, `unblock_tctx_reserved_uniq`, `unblock_tctx_vplace_rsv_deep`,
  `unblock_tctx_oplace_rsv_deep`;
- `lty_rleaf_rsvblk` and `lty_sleaf_rsvblk`;
- the `RsvBlocked` constructor and `PatRsvBlocked`, with their cases in the printed fixpoints
  (`lty_core`, `lty_pat`, `pat_blk_lfts`, `lty_rfn`, `lty_nrc`, `lty_nblk`, `lty_blk_plain`,
  `lty_wfg`, `lty_excl`, …; interface lines 7555, 7581, 7920, 7993, 8048, 8061, 8074, 8094,
  8212, 8272, 8442, 8504, 8585, 8638, 9736, 10950, 12627, 13120, 13568, 13598, 13621, 13711).

The premise `lty_nrsv` in `pctx_rleaf (PResUniq _ K)` and in the read rules then disappears,
which **weakens** those premises (allowed). In Coq: about 100 mentions in 16 files and the
binder of every `lty_ind'` induction (84 uses), and `examples/two_phase.v` is replaced by P
examples.

### 4.7 Staged plan

| stage | content | lines | days |
|---|---|---|---|
| P1 | `type_reserve_place_instr` (an access, the pointer, close unchanged; thin and fat) | +250 | 1 |
| P2 | Factor the four borrow case lemmas over the pointer expression; `type_activate_place_instr` | +350/−100 (place_puniq.v, slow file) | 1.5–2.5 |
| P3 | Projection forms: reservation of a projection inside a leaf (t08, t22, t33), activation of `type_borrow_proj_instr` | +250 | 1–1.5 |
| P4 | Examples t01 (D2), t02 (D1), t03/t31, t09, t36; manifest; interface | +400 | 1–1.5 |
| P5 (optional) | Delete `RsvBlocked`/`&rsv` | about −2,000 | 2–3 |

Total P1–P4: **4.5–6.5 days**. With P5: 6.5–9.5 days. P3 can be deferred. Without it, t08,
t22 and t33 are handled by (T) in the translator.

## 5. Decisions for the user (a)

- **A1.** Which option: P (recommended), (i), or the translation-only (T)/(H).
- **A2.** For P: keep the `RsvBlocked` family (no interface removals; two ways to type a
  two-phase borrow), or delete it in P5 (removes printed rules and constructors; simplifies 84
  inductions and drops the `lty_nrsv` premise).
- **A3.** For P: the activation marker `&ᵘ w` as a separate instruction (recommended), or
  folded into the call rule.
- **A4.** Names: `type_reserve_place_instr` / `type_activate_place_instr` (or
  `type_addr_of_place_instr` for the reservation, since it is MiniRust's `AddrOf`).
- **A5.** Whether VerusBelt should *reject* phase-1 writes to the reserved place, to mirror
  rustc. Not needed for soundness. Recommendation: no.

## 6. Part (b): reassigning an array after a pattern move (G5)

### 6.1 Rust and MIR

```rust
pub fn g5(mut arr: [String; 2]) -> [String; 2] { let [a, _] = arr; arr = [a, String::new()]; arr }   // accepted
pub fn g5e(mut arr: [String; 3]) -> [String; 3] { let [a, rest @ ..] = arr; drop(rest);
    arr = [a, String::new(), String::new()]; arr }                                                  // accepted
pub fn g5c(mut arr: [String; 3]) -> [String; 3] { let [a, ..] = arr; arr[0] = a; arr }           // REJECTED (E0382)
```

The MIR of `g5`:
```
_2 = move _1[0 of 2];
… String::new() …
drop(_1[1..2])
_1 = [move _3, move _4]
```
The drop is elaborated as a subslice drop of the remaining element. `g5e` moves a subslice
`_3 = move _1[1..3]`. All three modes agree.

### 6.2 G5 is typeable today *(expected)*

- `array_ty n ty := struct_ty (array_lay n 𝔄) (hreplicate n ty)` (slice_ty.v:41).
- `tctx_unfold_oplace_array` / `type_unfold_vplace_array_instr` (array.v:33, 47) give
  `ArrayFieldsLty n 𝔄 …`, which is `StructLty (array_lay n 𝔄) …`.
- `examples/array.v` `replace_first_type` already moves `x[0]` out with
  `type_move_place_instr` at `PFieldIndex` and re-initializes it.

The derivation for `g5`:
1. Unfold `arr`.
2. Move element 0 (`Moved String`).
3. Drop element 1. This is `drop(_1[1..2])` translated as the drop of the element: the drop
   glue of `[String; 1]` is that of `String`. Use `elaborated_drop` with `EOpenStruct [EDead;
   EStatic f]`, or the element drop. `EDead` needs `lty_forget (Moved _)`, which holds.
4. `arr = [..]`: `type_write_place_instr` with `pctx_wty_keep` at `K = POwn n PHole`.
   - `lty_forget (StructLty L [Moved; Moved])`: `u = false`, the fields are sized and
     forgettable.
   - `lty_wres` of a non-`OfTy` place is trivial.
   - The written type `lty_fold lt` reduces to `array_ty 2 String` by computation (a
     `change`).

Even without step 3, `lty_forget` admits `OfTy` fields, so the old element would be
forgotten (leaked), which is still sound.

- **`g5e`:** `rest @ ..` by value is a subslice move of an array. Translate it element by
  element (`rest = [move arr[1], move arr[2]]`). A typed copy of `[T; k]` is the typed copies
  of its elements, so the bytes are the same (kind T). It is then typed like `g5`.
- **Cost:** an example `examples/array_move_reassign.v` (`g5`, and `g5e` in the translated
  form), 0.5 day. The gap note's row G5 should change from "no (W-b)" to "yes (struct view of
  arrays)", after the example.

### 6.3 W-b itself (only if wanted)

W-b is needed only when an array, or a box's slice pointee, is in **slice-place form**
(`AsSliceLty`/`ConcatLty`/`ArrayLty`/`AsArrayLty`, from the slice-unfold and subslice rules)
with `Moved` parts and must be overwritten or forgotten. Runtime-index moves are impossible in
Rust, and runtime-index borrows unblock to `OfTy` and fold back. So the remaining uses are
library-level (for example a `Box<[T]>` after its elements are moved, `examples/box_free.v`'s
`ConcatLty (ArrayLty 1 (Moved _)) (SliceLty _)`).

**Design:**
- `lty_forget (AsSliceLty n ty lt) := lty_sforget lt`.
- `lty_sforget` is `True` for `SliceLty`; `lty_sized lt' ∧ lty_forget lt'` for `ArrayLty n
  lt'`; both parts for `ConcatLty`; `lty_forget lt'` for `AsArrayLty`.
- A bare `ArrayLty`/`ConcatLty`/`SliceLty` (unsized) stays excluded at the top, because
  `lty_sized` is required at struct fields and writes are of sized places.
- This **weakens** the printed definition (more places own their bytes), so it needs no
  approval.

**Lemmas that need the new cases:**
- `lty_excl_forget` (pctx_acc.v:115), `lty_pat_tok` (lty_forget.v:41),
  `ltype_own_forget_sized` (:80);
- `ltype_own_fg_open` (:714): the byte composition: `elems_node` at offsets `j * size`,
  `concat_node` at `px_len`, `asslice_node` plus the array padding (none), `asarray_node`.
  It is like `fields_fg`/`mem_rd_struct`, with `fill_fields` at the array offsets;
- `ltype_obown_fgw` (:987) and `ltype_own_fg` (:1151);
- `ltype_obownb_xr_gen` (pctx_xacc.v:409): the `bk_xr` of the slice nodes;
- `edrop_dead_stmt` (elaborated_drop.v:589) needs no change if it only calls the above
  *(expected)*.

**Estimate:** 1.5–2.5 days, as in gaps-evaluation §6. Risk: `pctx_xacc.v`'s slice nodes
(`array_bnode`, `asslice_bnode`) in byte mode.

### 6.4 Decisions for the user (b)

- **B1.** Accept "G5 via the struct view" (example only, 0.5 day), and record the
  element-wise translation of by-value subslice patterns and subslice drops of arrays.
  Recommended.
- **B2.** Do W-b now (1.5–2.5 days), or keep it on the shelf until a target needs slice-form
  forgets (recommended: shelf).

## 7. Overall estimate

- (a) P1–P4: 4.5–6.5 days (P5 deletion +2–3 days, if approved).
- (b) the example: 0.5 day; W-b, if wanted: 1.5–2.5 days.
- Recommended package: P1–P4 plus the G5 example, **5–7 days**. The P1/P2 order is fixed; P3
  and P4 can overlap; the G5 example is independent.
