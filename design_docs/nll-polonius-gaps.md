# Borrow-checker-accepted Rust programs that VerusBelt + P3 cannot type

Research note, read-only. Written 2026-12-15 against `main` at `5d2b3307`
(the commit that adds the P1/P2/P3 join designs). No repository file was changed and nothing
in the repository was built.

**Ground truth for the NLL and Polonius columns.** Every Rust program below was compiled
(`--emit=metadata`) with the installed `rustc 1.100.0`, three times:
- NLL: plain `rustc --edition 2021`;
- Polonius: `RUSTC_BOOTSTRAP=1 rustc -Zpolonius` (the datalog Polonius, location-sensitive);
- Polonius-next: `-Zpolonius=next` (the "Polonius alpha" that is planned for stabilization).

The programs and the script were kept outside the repository (`run.sh` re-runs everything;
the file names are the IDs used here). The VerusBelt column is my analysis against
`design_docs/interface.md`, `joins-p{1,2,3}-design.md`, `slice-unfold-design.md`,
`vtables.md`, `elaborated-drop.md`, `dangling-lifetimes.md`, the `gaps-evaluation` branch
and the code (`typing/programs.v`, `cont.v`, `place_puniq.v`, `examples/`). Claims marked
*(guess)* are not checked against a derivation.

Legend for "gap kind":
- **F**: out of reach of the approach as it stands (needs a new idea, not a new rule);
- **R**: missing rule, straightforward (no new semantics);
- **S**: missing, needs semantic work (new place-type meaning or new lifetime-logic use);
- **P**: planned or designed (P3 loops, P3 §2.7, slice-unfold, vtables, elaborated-drop S4);
- **N**: "not doing" by an earlier decision (gaps-evaluation §9: E1, E3, E9, E11, Drop
  ADTs, …);
- **T**: workaround in the translation from MIR (the program given to VerusBelt changes
  shape, not meaning).


**Update (2026-12-15): lifetime eternalization.** The two Polonius-only gaps C2 and C1 are
re-assessed below in the light of a queued rule (with the P3 item): borrow at a fresh local
lifetime `'b = 'a ⊓ Λ`; on the returning path make `'b` eternal (give up the token of `Λ`, so
`'a ⊑ 'b`, and the result coerces from `'b` to `'a`); on the other path end `'b` normally, which
returns the lender. This needs a lemma in `llft` (cf. lambda-rust's `lft_eternalize`) and a typing
rule `type_eternalize`; no un-reborrow rule and no richer callee specs.

## 0. What "VerusBelt today + P3" can do (the baseline used below)

- Places are `lty` trees. A unique borrow of a leaf makes it `UniqBlocked ty α`
  (`type_borrow_place_instr`); a shared one `ShrBlocked lt α` (`type_share_place_instr`,
  `type_share_place_comp_instr`); a two-phase one `RsvBlocked ty α κ'`
  (`type_two_phase_borrow_place_instr`). They come back at `Endlft` (`type_endlft`, which ends
  **the head of `L`**) through `unblock_tctx` (`unblock_tctx_vplace_uniq`,
  `unblock_tctx_vplace_shr_deep`, `unblock_tctx_vplace_rsv_deep`, …).
- **Reborrow at the parent's own lifetime, then give the parent up.** The new borrow may be at
  `α = pctx_blft K` (`lctx_lft_incl E L α (pctx_blft K)`), and a `&uniq` place whose referent
  has blocked leaves can be given up (`tctx_drop_vplace_uniq`,
  `type_giveup_vplace_uniq_instr`), the final value tied by prophecy to the reborrow
  (`prfn_den`). Used in `examples/get_first.v`, `get_some_first.v`, `uniq_giveup.v`. This is
  what keeps cursor loops at one head signature (the root stays one `UniqBlocked κ` leaf), and
  it is also how NLL's "loan killed by assignment" is typed (E1).
- **P3**: a continuation may have several `cctx` entries; each jump picks one; the body is
  typed once per entry, with its own `L`, `T`, `tr`. Acyclic joins = tail duplication at the
  typing level. Signatures may only mention lifetimes in scope at the `letcont` (P3 §2.4), so the
  translation hoists `Newlft` to a dominator.
- **Loops**: there is no recursive continuation rule today (`cont.v` has only
  `type_cont_norec`, `type_cont_val`); P3 §2.5 plans `type_cont_multi` (Löb, a finite list `S`
  of head signatures closed under the body). Recursion exists only through `type_fnrec`
  (function.v:478), and no example uses it.
- Functions: `fn<A>(E; ityl) → oty` with lifetime parameters in `A`, extra bounds in
  `fp_E_ex`, implied bounds, `fp_live` for dangling lifetimes; `type_call(_unwind)`.

## 1. Summary table

Commonness: how often the pattern occurs in ordinary stable Rust code (my estimate).

| ID | pattern | NLL | Polonius | Pol.-next | VerusBelt + P3 | gap kind | what would close it | commonness |
|---|---|---|---|---|---|---|---|---|
| L0 | any `loop`/`while`/`for` | ok | ok | ok | **no** (no recursive continuation rule) | P | P3 §2.5 `type_cont_multi` (and risk R1: why `type_cont` was dropped) | ubiquitous |
| A2 | borrows that end in non-LIFO order (`let a=&mut x; let b=&mut y; *a+=1; x+=1; *b+=1`) | ok | ok | ok | only if the translation orders `Newlft` by end point; impossible when the end order differs per path | R | `typed_body` invariant under a permutation of `L` (`llctx_interp_permut` already exists) | very common |
| B5 | loop that `break`s with a borrow made in the iteration (`let s = loop { let e = &mut v[i]; if … { break e } i += 1 }`) | ok | ok | ok | **no**: the exit signature needs a lifetime created inside the loop body | P / T | P3 §2.7 indexed signatures (∃ lifetime), or inline the exit tail at the `break` | common |
| B3 | loop-carried borrow that ends in the next iteration (`loop { *r+=1; x+=1; r=&mut x; }`) | ok | ok | ok | **no** at a fixed head; yes after rotating the loop head past the lifetime's end | P / T | §2.7, or loop rotation (code peeling) | uncommon |
| B4 | two staggered loop-carried borrows (no point of the body is free of a carried loan) | ok | ok | ok | **no** (rotation does not help) | P | §2.7 indexed signatures | rare |
| F1/F3 | `&mut a[i].0` with `&mut a[j].1`, or with `a[k].1 += 1` (runtime indices) | ok | ok | ok | **no**: `type_borrow_proj_instr` blocks the whole leaf; the split-at-`i` state cannot reach `a[k]` | P | slice-unfold-design.md (uniform phantom blocking, focus/absorb) | uncommon |
| F5/F7 | `&mut` slice patterns (`[x, rest @ ..]`, `[x, .., y]` on `&mut [T]`) | ok | ok | ok | **no** (one `&mut` element from the end works: `borrow_uniq_last`) | N | SL-a/b/c (G5, 10–15 d, F5 risk) | medium (recursive slice code) |
| I1 | user ADT with a `Drop` impl (guards) | ok | ok | ok | **no** drop-tree node | N | `OpenDtor` node (elaborated-drop §8, S4), or the drop shim as an `EStatic` function | common |
| J1 | trait objects (`&mut dyn T`, `Box<dyn T>`) | ok | ok | ok | **no** | P | vtables.md (design only); `Box<dyn T>` also needs unsized drops (E11) | common |
| U1 | unsized drops (`Box<[T]>` with drop-needing `T`, `Box<dyn T>`) | ok | ok | ok | **no** | N | G6 (`DropBlocked` at fat positions, drop loop) | medium |
| H1 | closures (disjoint field capture, `FnMut` in loops) | ok | ok | ok | no closure type; typeable after desugaring | T | env struct of references + monomorphized function; no new rule *(guess)* | very common (translation only) |
| I2 | `Vec<&T>` dropped after `T` (`#[may_dangle]`) | ok | ok | ok | `Box` yes (`fp_live`, dangle.v); a `Vec`-like drop loop is out of scope | N / library | Vec's drop as a library function of dangling type, or the slice drop loop | common (library) |
| D2 | two-phase borrow while a shared loan is live (`let r=&v; v.push(r.len())`) | ok | ok | ok | **no**: the reservation needs `OfTy` | S | a reservation from `ShrBlocked (OfTy ty) β` with `κ' = β` (the α-borrow created at †β) | rare |
| G5 | move out of an array by pattern, then reassign it (`let [a, _] = arr; arr = …`) | ok | ok | ok | yes (struct view of arrays, `examples/array_move_reassign.v`) | — | — | rare |
| X1 | many independent live join differences (2^n signatures) | ok | ok | ok | yes in principle; proof/VC size 2^n | practical | merges (`MaybeMoved`, `SumAnyLty`, P1/P2 weakenings) | occasional |
| C2 | conditional return of a reborrow, then reuse of the parent (`let r=&mut *x; if *r>0 {return r} *x=0; x`) | **rej** | ok | ok | **no** | S (research) | an "un-reborrow" rule: give a same-lifetime reborrow back to its lender *(guess: plausible with borrow merging; prophecy of the reborrow forgotten)*; or move the borrow into the branch (T) | none in stable code |
| C1/B7/B13 | problem case #3 through a call (`map.get_mut` / `iter_mut` then fallback insert), also in loops | **rej** | ok | ok | **no** | F (at Rust signatures) | callee verified at a richer type that returns the borrow on the `None` path; otherwise a new lifetime-logic idea | none in stable code |
| B1/B1c | cursor returning the cursor after `while let Some(n) = cur.next.as_mut()` / `= &mut cur.next` | **rej** | ok | **rej** | **no** for `as_mut`; the `&mut cur.next` form like C2 | F / S | as C1 / C2; the `ref mut` form B1b is NLL-ok and typeable | none in stable code |

Covered (no gap, given loops for the loop rows): A1, A3, A4–A6, B1b, B1d, B1e, B2, B8,
B9, B10, B12, C3, C4, D1, D3, E1, F2, F4 *(guess)*, F6, G1, G3, G4, G6 *(guess)*, I3, K1
*(guess)*, L1, L2 (§3).

## 2. The gaps

### L0. Loops at all (planned)

Every loop in MIR is a back edge to a block. VerusBelt has `type_cont_norec` and
`type_cont_val` only; the Löb-based `type_cont` of λRust was removed in the memory-model squash
(P3 §2.5). A loop today must be rewritten as a recursive function (`type_fnrec`), with one
function type per loop, and that changes lifetimes: a callee cannot end the caller's lifetimes,
so a loop body that ends a borrow taken before the loop cannot become a function body.

What P3 + `type_cont_multi` covers: every NLL loop whose head state is one of finitely many
states over lifetimes created **before** the loop. I checked the common shapes:
- cursor traversal with a reborrow at the same lifetime and give-up of the old cursor (B1b,
  B1d, B1e, B8, B10): one head signature `cur: &uniq{κ} Node`;
- `to_refs` (NLL problem case #4, B2): one signature `{list: &uniq{κ} Node, result: Vec<&uniq{κ}
  i32>}`. `&mut list.val` and `list.next.as_mut()` borrow at `κ`, `list` is given up with
  blocked leaves;
- double buffering with `mem::swap` of two `&mut` (B9): both borrowed at one `κ` (swap forces
  one type), one signature;
- index loops with a returning branch (B12): the returned borrow exists only in that branch.

NLL-accepted programs never grow a per-iteration set of live disjoint sub-borrows of one place
without a library abstraction (index projections conflict in NLL; `Vec`, `IterMut`,
`split_at_mut` hide the growth in their types). So the "unbounded families" of P3 §2.5 do not
come from NLL-accepted code. The only real loop gaps are the lifetime ones (B3, B4, B5).

Risk R1 (P3 §6): why `type_cont` was dropped (time receipts / credits in `type_jump`). The
estimate of 2–4 days depends on it.

### A2. Non-LIFO lifetime ends (missing rule, trivial)

```rust
pub fn a2() { let (mut x, mut y) = (0, 0); let a = &mut x; let b = &mut y; *a += 1; x += 1; *b += 1; y += 1; }
```
NLL/Polonius: ok. `type_endlft` ends only the head of `L` (programs.v:256–304), and `L` grows
only by `type_newlft` (cons). On one path the translation can create the lifetimes early, in the
reverse order of their ends. That fails when two paths end the same lifetimes in different
orders, and in loops whose head `L` must stay fixed. I found no lemma that reorders `L` in a
`typed_body` (`grep` in programs.v/lft_contexts.v: only `llctx_interp_permut`, lft_contexts.v:68).
Fix: `typed_body E L I C T e tr ⊣⊢ typed_body E L' I C T e tr` for `L ≡ₚ L'` (and the same for
`typed_instr`). The proof is a rewrite with `llctx_interp_permut`. Jumps still need the entry's
`L` syntactically, so the translation permutes back before a jump. Also useful for P3: two
signatures that end lifetimes at different points can use hoisted "dummy" lifetimes that block
nothing (`unblock_tctx_just`). With the permutation rule, no `Endlft`-as-no-op rule is needed.

### B5. A borrow created in a loop iteration escapes through `break` (P3 §2.7, or translation)

```rust
pub fn b5(v: &mut Vec<i32>) { let mut i = 0; let s = loop { let e = &mut v[i]; if *e > 0 { break e; } i += 1; }; *s += 1; v.push(1); }
pub fn b5(mut a: [i32; 8]) -> [i32; 8] { let mut i = 0; let s = loop { let e = &mut a[i]; if *e > 0 { break e; } i += 1; }; *s += 1; a[0] = 1; a }
```
NLL/Polonius: ok. The region of `e` is the current iteration plus the code after the loop, so
iterations that do not break must end it, and the next iteration borrows again. In VerusBelt
each iteration needs a fresh `κ_i` (a lifetime ended in iteration `i` cannot be reused). The
exit continuation is bound before the loop, so its signature cannot name `κ_i` (P3 §2.4, the
scope restriction; the loop head has the same problem). A single hoisted `κ` does not work
either: the non-breaking path cannot give the borrow back without ending `κ`.
- Planned fix: P3 §2.7 indexed signatures (`cctxe_X := lft`), with the jump choosing `x := κ_i`.
  The `cctx_elt` record and every `∈ C` lemma change (about a week, P3 §7). The same thing could
  be done with an existential over lifetimes inside a context element (not designed).
- Translation workaround: bind the exit continuation inside the loop body, after the `Newlft`.
  This duplicates the exit tail at each `break` that carries a borrow. It is semantics-preserving,
  but the verified program is no longer the MIR's literal CFG.
- With iterators (`for x in v.iter_mut() { if … { break x } }`) there is no gap: `iter_mut`
  borrows once, at a lifetime hoisted before the loop.

### B3 / B4. Loop-carried lifetimes that end inside the loop (P3 §2.7)

```rust
pub fn b3(c: fn() -> bool) { let mut x = 0; let mut r = &mut x; loop { *r += 1; x += 1; r = &mut x; if c() { break } } }
pub fn b4(c: fn() -> bool) { let (mut x, mut y) = (0, 0); let mut r1 = &mut x; let mut r2 = &mut y;
  loop { *r1 += 1; x += 1; r1 = &mut x; *r2 += 1; y += 1; r2 = &mut y; if c() { break } } }
```
NLL/Polonius: ok (`r` is dead between its last use and its reassignment, so the loan does not
cover `x += 1`). At the loop head the live borrow was made in the previous iteration, at a
lifetime that must end in this one. A fixed signature names a fixed lifetime, and
`Newlft` binds a new one each time, so the back edge cannot match.
- B3: rotate the loop head to a point where no carried loan is live (just after `x += 1`). This
  needs code peeling of the first part of the body (T).
- B4: every point of the body has a carried loan, so rotation does not help. This needs §2.7
  (an indexed head signature `∀ κ1 κ2`, or `∃` lifetimes in the context).
- P1 §2.5 notes the same constraint ("the lifetimes used across iterations must exist before the
  loop"). It is intrinsic to fixed-`L` continuation signatures, not to P3.

### F1 / F3. Field borrows across runtime-indexed slice elements (planned: slice-unfold)

```rust
pub fn f1(a: &mut [(u64, u64)], i: usize, j: usize) { let x = &mut a[i].0; let y = &mut a[j].1; std::mem::swap(x, y); }
pub fn f3(a: &mut [(u64, u64)], i: usize, k: usize) { let x = &mut a[i].0; a[k].1 += 1; *x += 1; }
```
NLL/Polonius: ok (Index vs Index is "equal or disjoint", fields are disjoint). Today
`type_borrow_proj_instr` (place_proj_rules.v:498) blocks the **whole leaf**, so nothing else in
`a` can be touched. The split route (`type_vplace_slice_split_path_instr`) gives
`ConcatLty … (ArrayLty 1 (StructLty [UniqBlocked; OfTy])) … (VariableLength i)`, which cannot
reach `a[k]` for an unrelated `k` (slice-unfold-design §3.2). The design (§3.1, §3.4) closes this
with uniform phantom blocking plus focus/absorb. All its decisions (§6) are still open. Shared
borrows at two runtime indices (F2) already work: `type_share_proj_instr` shares the whole leaf
(`ShrBlocked`), and the second share comes from the shared-blocked leaf, which does not change.

### F5 / F7. `&mut` slice patterns (not doing: E3)

```rust
pub fn f5(s: &mut [i32]) { if let [x, rest @ ..] = s { *x += 1; f5(rest) } }
pub fn f7(s: &mut [i32]) { if let [x, .., y] = s { std::mem::swap(x, y) } }
```
NLL/Polonius: ok (ConstantIndex/Subslice projections at different offsets are disjoint). What
exists: one `&mut` element from the end (`examples/slice_patterns.v`, `borrow_uniq_last`),
sub-arrays of arrays (`subslice.v`, `borrow_mid`), and shared/owned slice patterns (G4 done).
Missing: a `&mut` borrow of a slice part (SL-b, element-wise prophecies of a split blocked slice
leaf, flag F5), and several projections into one split (SL-c, D6). Together with SL-a this is
G5, 10–15 days, high risk, deferred (gaps-evaluation §9 E3). `split_first_mut` /
`split_at_mut` (library calls) are the common alternative, and they are typeable as calls.
Constant-index patterns on **arrays** (F4, `let [x, y] = &mut arr`) should work through
`_split_const_` on `AsSliceLty` *(guess; there is no example with two live `&mut`)*.

### I1. ADTs with a `Drop` impl (not doing)

```rust
pub struct G<'a>(&'a mut i32);
impl Drop for G<'_> { fn drop(&mut self) { *self.0 += 1; } }
pub fn i1() { let mut x = 0; { let g = G(&mut x); } x += 1; }
```
NLL/Polonius: ok (dropck: `'a` must be live at the drop, which it is). Borrowck treats such
ADTs as `Static` (nothing can be moved out of them), and so would the drop tree. What is
missing is the drop shim: `Drop::drop(&mut place)` followed by the fields' ladder, with the
unwind edge into the fields' cleanup (elaborated-drop.md §1.7, the optional `OpenDtor` node of
S4). The dropck side already exists: a drop function with implied bounds requires the lifetime
alive (`drop_fn_live_ty`), and `fp_live` is the `may_dangle` variant. Kind: N, probably modest.
The cost depends on converting the `&uniq_droppable` argument into a `&uniq` for the user's
`drop` call *(guess)*.

### J1 / U1. Trait objects and unsized drops (planned / not doing)

```rust
pub fn j1(mut s: S) { let r: &mut dyn T = &mut s; r.m(); s.f = 1; }
```
The borrow structure is trivial (a leaf borrow, an unsize coercion, a call through the vtable).
The gap is the type `dyn Tr`, the vtable machine state and the method lookup (vtables.md,
design only). `Box<dyn T>` and `Box<[T]>` with drop-needing `T` also need unsized drops (E11 / G6:
`DropBlocked` at fat positions, a runtime-length drop loop with a moved prefix
`ConcatLty … (VariableLength)`).

### H1. Closures (translation)

```rust
pub fn h1(mut s: S) { let mut c = || s.a.push(1); let r = &s.b; c(); let n = r.len(); }
```
NLL/Polonius: ok (edition 2021 captures `&mut s.a` only). VerusBelt has function types and
function pointers, but no closure type. MIR already desugars a closure into an ADT of the
captured references plus a function. With that desugaring the borrows are ordinary field
borrows of `s` (`GStructLty`) stored in a struct, and the call is `type_call`. Generic
higher-order callees (`map(f)`) need monomorphization, or a `fn` type quantified over the
environment *(guess)*. No borrow-checking gap.

### I2. `#[may_dangle]` containers (library)

```rust
pub fn i2() { let mut v: Vec<&i32> = Vec::new(); let x = 1; v.push(&x); }
```
`Box<&'a T>` dropped after `'a` works (`fp_live`, `drop_fn_ty` vs `drop_fn_live_ty`,
examples/dangle.v). A `Vec`-like drop loop over elements is out of scope
(dangling-lifetimes.md §5, §7 D8). If `Vec` is a trusted or library type, giving its drop glue a
`fn<…>(live []; …)` type is enough. There is no borrowck-level gap.

### D2. Two-phase borrow over a live shared loan (semantic)

```rust
pub fn d2(mut v: Vec<usize>) { let r = &v; v.push(r.len()); }
```
NLL/Polonius: **ok** (rustc 1.100 accepts it; the old reservation-conflict lint is gone). MIR:
`_t = &two_phase mut v` while `r`'s loan is live, then `r.len()`, then activation. VerusBelt: `v`
is `ShrBlocked (OfTy Vec) β`, and `type_two_phase_borrow_place_instr` requires `OfTy ty`. The
reservation today creates the full borrow at `α` immediately and reshares it at `κ'`. That is
impossible while the memory sits in `β`'s fractured borrow. A fix: a reservation whose shared
lifetime is the existing `β` (`RsvBlocked ty α β`), whose α-borrow is created at `†β` from the
share's inheritance (activation needs `†β` anyway). So `&rsv` gets a second variant, or
`RsvBlocked` a second interpretation. Several earlier shares collapse to the place's single `β`
(`lty_sleaf_shrblk` shares again without changing the place), so one `β` suffices. Kind S, about
1 week *(guess)*. The common `v.push(v.len())` (D1) and `self.v.push(self.v.len())` (D3) work.

### G5. Reassigning an array after a pattern move

```rust
pub fn g5(mut arr: [String; 2]) -> [String; 2] { let [a, _] = arr; arr = [a, String::new()]; arr }
```
Typed through the struct view of arrays (`examples/array_move_reassign.v`): the unfolded array
is a `StructLty`, `lty_forget` holds of a struct of moved-out and unblocked leaves, and the whole
array is overwritten at `pctx_wty_keep`. By-value subslice patterns (`rest @ ..`) and the
subslice drops of the MIR are translated element by element. Slice-form array places with
moved parts (W-b, gaps-evaluation §6) are still not in `lty_forget`; no rustc-accepted program
found needs them.

### X1. Exponential signature sets (practical limit, not a typeability gap)

`if c1 { x = &mut a } else { y = &a }; if c2 { u = &mut b } else { v = &b }; …` with all the
differences live together gives 2^n signatures. NLL's union-based loan sets do not blow up.
P3 still types it, at 2^n proof and VC size (P3 §2.6). The mitigations are merges (`MaybeMoved`,
`SumAnyLty`, future P1/P2 weakenings) and a front-end merge policy (P3 D6).

### C2. Polonius only: conditional return of a direct reborrow (semantic, research)

```rust
pub fn c2<'a>(x: &'a mut i32) -> &'a mut i32 { let r = &mut *x; if *r > 0 { return r; } *x = 0; x }
```
NLL: **rejected** (E0506). Polonius and Polonius-next: ok. VerusBelt: `r` must be at `'a` (it is
returned), so `*x` is `UniqBlocked 'a`. On the fall-through path `'a` cannot end, so `*x` never
comes back. The missing piece is an **un-reborrow** rule: a `&uniq{κ}` value that is intact (not
moved from, not reborrowed), whose lender leaf is `UniqBlocked ty κ` at `κ = pctx_blft K`
(reborrowed at the lender's own lifetime), may be merged back into the leaf, and the reborrow's
prophecy is forgotten. *(Guess:)* semantically this needs the referent of a unique borrow to be
held as per-leaf full borrows at `κ` that can be recombined (the lifetime logic's
`bor_combine`), plus a check that nothing in the spec mentions the dropped prophecy variable. It
has not been designed, and it might clash with how `cpd_rebody`/opened nodes hold the body.
Translation alternative: when `r` is only read before the test, move the borrow into the
returning branch (`if *x > 0 { return &mut *x }`).

*Update (eternalization):* reborrow at a fresh `'b`; on the `return r` path eternalize `'b` and
coerce `r` to `'a` (`x` is given up by `tctx_drop_vplace_uniq`); on the other path end `'b`, which
unblocks `*x`. Expected to be typeable once `type_eternalize` exists (queued).

### C1 / B7 / B13 / B1. Polonius only: problem case #3 through a call

```rust
pub fn get_default<'r>(map: &'r mut HashMap<u32, String>, k: u32) -> &'r mut String {
    match map.get_mut(&k) { Some(v) => v, None => { map.insert(k, String::new()); map.get_mut(&k).unwrap() } } }
pub fn get_or_insert(map: &mut HashMap<u32, String>) -> &String {
    loop { match map.get(&22) { Some(v) => return v, None => { map.insert(22, String::new()); } } } }
pub fn b13<'a>(v: &'a mut Vec<Vec<i32>>) -> &'a mut Vec<i32> {
    for x in v.iter_mut() { if x.is_empty() { return x; } } v.push(vec![]); v.last_mut().unwrap() }
pub fn last(mut cur: &mut Node) -> &mut Node { while let Some(n) = cur.next.as_mut() { cur = n; } cur }
```
NLL: all rejected. Polonius: all ok. Polonius-next accepts C1, B7 and B13 but **rejects** B1 and
B1c (the cursor cases stay rejected by the alpha). VerusBelt: the call instantiates the
callee's lifetime once, before the branch, so on the `None` path the lender stays blocked
until `'r`/`'a` ends. A callee typed at its Rust signature promises the lender back only at the
end of the lifetime. So this is **out of reach at Rust signatures** (F). The way around it is
per callee: verify `get_mut`/`as_mut`/`IterMut::next` at a richer type whose `None` result also
returns the borrow (a sum of `&'a mut V` and the original `&'a mut Self`). Then the caller
branches on that sum. That is a different spec of a library function, not a new rule. B1c (`&mut
cur.next` before the match) is the direct-reborrow case C2. B1b (`while let Some(ref mut n) =
cur.next`) is NLL-accepted, because `cur = n` kills the payload loan, and it is typeable (§3).

Ranking note: stable Rust uses NLL, so no compiled stable code contains C1/C2/B1/B7/B13. They
matter only if Polonius(-next) stabilizes. People write the NLL workarounds instead (B1d, B12),
and those are typeable.

*Update (eternalization):* call the callee at a fresh `'b` (its Rust signature unchanged); on the
`Some` path eternalize `'b` and return the result at `'a`; on the `None` path the value holds no
borrow, so `'b` can be ended and the lender comes back. In a loop (`get_or_insert`, the cursor
`last`) the fresh `'b` is created inside the body and does not survive to the loop head (it is
either ended or eternalized and coerced away), so the head signature stays fixed. Expected to
be typeable once `type_eternalize` exists (queued); the cursor forms still need checking.

## 3. Patterns checked and covered (with the rules that type them)

All accepted by NLL, Polonius and Polonius-next (test files kept outside the repository).
The loop rows assume `type_cont_multi`.

| ID | program (abridged) | VerusBelt derivation |
|---|---|---|
| A1 | `let r=&mut v; r.push(1); v.len()` (liveness) | `Newlft`, borrow, call, `Endlft` placed after the last use; `unblock_tctx_vplace_uniq`/`unblock_tctx_oplace` |
| A3 | `let r=&mut a; if c { *r+=1; a+=1 } else { b+=1; *r+=2 } a+=1` | `Endlft` per branch before the join (same `L` after) |
| A4 | J1: `if c { x=Some(&mut a) } else { y=Some(&a) }` then use both | P3 two signatures, `unblock_tctx_oplace` / `unblock_tctx_oplace_shr` (P3 §3) |
| A5 | J6: `let r = if c {&mut a} else {&mut b}; *r+=1` | P3, `Newlft` hoisted |
| A6 | J3: `&mut a` vs `&a.0` | P3, different trees per signature |
| B1b | `while let Some(ref mut n) = cur.next { cur = n } cur` | case below `&uniq` (`type_case_vplace_deep`), borrow the payload at `κ`, `tctx_drop_vplace_uniq` on the old `cur`; one head signature |
| B1d | `while cur.next.is_some() { cur = cur.next.as_mut().unwrap() } cur` | as B1b, with a shared call for the test |
| B1e | `while let Some(n) = cur.next.as_mut() { cur = n } cur.val = 5` | exit state `cur ◁ₗ{κ} Struct[OfTy; UniqBlocked κ]`; write to the disjoint field |
| B2 | `to_refs` (NLL problem case #4) | one signature; `&mut list.val` at `κ`, give-up |
| B8 | the cursor over a local owned list, `list` used after | `list` is one `UniqBlocked κ` leaf; unblock after the loop |
| B9 | `mem::swap(&mut cur, &mut nxt)` in a loop | both borrowed at one `κ` |
| B10 | `while let Some(n) = cur { cur = n.next.as_deref_mut() }` (`Option<&mut _>`) | move out of a local `SumLty`, reborrow by call, give-up |
| B12 | index loop that returns `&mut v[i]` in one branch, `push` after the loop | the borrow exists only in the returning branch |
| C3 | `match x { Some(v) => return v, None => {} } *x = Some(0); …` | the payload is borrowed only in the `Some` arm |
| C4 | problem case #2: `match map.get_mut(&k) { Some(v)=>v.push(1), None=>{map.insert(..);} }` | `Endlft` of the call's lifetime per arm |
| D1/D3 | `v.push(v.len())`, `self.v.push(self.v.len())` | `type_two_phase_borrow_place_instr`, read/share of `RsvBlocked` (`lty_rleaf_rsvblk`, `lty_sleaf_rsvblk`), `unblock_tctx_vplace_rsv_deep` |
| E1 | `let q = &mut *p; p = &mut y; *q+=1; *p+=1` (loan killed by assignment) | `type_giveup_vplace_uniq_instr` on the old `p` (blocked referent), then `type_write_place_instr` |
| F2 | `let x=&a[i]; let y=&a[j]` | `type_share_proj_instr` (whole leaf `ShrBlocked`), then a share from the shared-blocked leaf |
| F4 | `let [x, y] = &mut arr` | `_split_const_` on `AsSliceLty`, two element borrows *(guess)* |
| F6 | `let a=&mut s.a; let b=&s.b` | `GStructLty` below `PUniq` (examples/uniq_partial.v) |
| G1 | partial move of `s.a`, use `s.b`, reinitialize `s.a` | `type_move_place_instr` (`Moved`), `type_write_place_instr` |
| G3 | J4: `if c { drop(a) } else { let x=&mut a; … }; a = String::new()` | the borrow ends inside the arm; join with `MaybeMoved` + drop flag (or P3); the conditional drop at the overwrite (P3 D5) |
| G4 | conditional move and reinitialization inside a loop | the head state is always initialized |
| G6 | `let [a, _] = arr; a` | per-element drop ladder of the rest *(guess)* |
| I3 | `Box<&i32>` dropped after the referent | `fp_live` drop function (examples/dangle.v) |
| K1 | `&u.a` and `&u.b` on a union | union field shares, several valid entries without cells (G7) *(guess)* |
| L1 | `fn f<'a,'b:'a>(x: &'a mut &'b mut i32) -> &'a mut i32 { &mut **x }` and a caller | lifetime parameters in `A`, bound in `fp_E_ex`, nested reborrow plus give-up (uniq_giveup.v) |
| L2 | one `'a` for two borrows made at different times | instantiate `'a := κa ⊓ κb`, `uniq_ty_subtype`/`shr_ty_subtype` covariance in the lifetime |

Notes:
- **Per-path liveness in general.** NLL's loan sets are a union over paths, so an
  NLL-accepted program is fine on each syntactic path. P3 types each path (P3 §4), and the
  scope restriction is handled by hoisting `Newlft`, plus the `L` permutation (A2) when the end
  orders differ.
- **Unbounded reborrow chains** (`cur = &mut cur.next` repeated) do not grow the context: each
  step reborrows at the same `κ` and gives the old cursor up, and the root stays one leaf. The
  chain of prophecy equations ends up in the loop's spec (the user's invariant), not in the
  types.
- **Unwinding** paths are ordinary continuations (`type_call_unwind`) and can take several
  signatures.
- Not examined: `async` (out of scope), raw borrows (`&raw mut`, which create no loan),
  promoted constants (`&5: &'static`), `static`/thread-local data.
