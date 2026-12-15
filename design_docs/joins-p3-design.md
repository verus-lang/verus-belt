# Joins, Possibility 3: continuations typed in several ways

Status: **chosen** (user, 2026-12-14); queued for implementation together with the recursive continuation rule `type_cont` (loops) and examples of the join cases of §3.

Design evaluation only (no code changes). Written 2026-12-14 against `main` at `6441a2e5`.
Paths are relative to `src/lambda_verus/typing/` unless stated otherwise.

## 0. Verdict

P3 is **already sound in the current semantics, and nearly derivable from the printed rules**.
The continuation context is a list, its interpretation is a conjunction over the list, and nothing
stops the same continuation value from appearing in it several times with different signatures.
Two applications of `type_cont_val` (printed) plus `typed_body_cctx_mono` (printed) already give
a closure continuation two signatures. The `letcont:` form needs one new lemma, a copy of
`type_cont_norec` that adds a list of entries for the same `k`; its proof is about 15 lines.

P3 types every acyclic join that typing each path separately (tail duplication) can type. That
covers all the problem cases listed (§3), partial overlaps and differently shaped trees included,
with no new place types and no change to any printed statement. The cost is duplicated proof
work: the body of the continuation is typed once per signature, and the VC is the VC of the
tail-duplicated program. In the worst case that is 2^n for n independent diamonds whose
differences stay alive together. Loops are a separate gap: there is no recursive continuation
rule today (§2.4). P3 for loops needs that rule back, with a finite set of loop-head signatures
that the body preserves. Unbounded families need an indexed version or abstraction (P1/P2).

Recommendation: adopt P3 as the general fallback for joins (cheap, complete for acyclic code), and
keep the merging place types (`SumAnyLty`, `MaybeMoved`, later P1/P2 pieces) as ways to merge
signatures and bound the blow-up.

## 1. How joins work today

### 1.1 Judgments

- `cctx_elt 𝔄 := CCtxe { k: val; L: llctx; I: invctx; Al: syn_typel; n: nat;
  T: vec val n → tctx Al; tr: predl_trans' Al 𝔄 }` (cont_context.v:14-22). Each entry has its
  own `L`, `I`, refinement list `Al` and transformer `tr`. Notation `k ◁cont{L, I, T} tr`.
- `cctx_elt_interp tid iκs post (CCtxe k L I T tr) := ∀ vl xl mask, llctx_interp L -∗
  invctx_interp … I -∗ tctx_interp tid (T vl) xl -∗ ⟨π, tr post xl mask π⟩ -∗ WP k vl {{True}}`
  (cont_context.v:25-29).
- `cctx_interp … C := ∀ c, ⌜c ∈ C⌝ -∗ cctx_elt_interp … c` (cont_context.v:31-33). This is a
  **conjunction** over the entries. Nothing requires the `k`s to be distinct.
- `typed_body E L I C T e tr` (programs.v:15-19): given `L`, `I`, `cctx_interp C`, `T` and
  `⟨π, tr post xl mask π⟩`, `WP e`.
- `type_jump` (cont.v:21-49): `k ◁cont{L, I, T'} tr ∈ C`, `tctx_extract_ctx E L (T' vl) T Tx
  trx`, `resolve_tctx E L Tx Φ`. The jump's `L` and `I` must be syntactically those of the
  entry. `type_jump_ctx` (cont.v:53, printed) is the special case where the context is exactly
  `T' vl`.
- `type_cont_norec` (cont.v:62-77, not printed): `letcont: kb bl := ec in e`. It adds one entry
  `k ◁cont{L', I', T'} trk` for an abstract `k` (`∀ k`) and types the body **once**, under the
  outer `C`. `type_cont_val` (cont.v:79-92, printed) does the same for a closure value
  `RecV BAnon bl ec`, without a binder.
- `type_if_val` (value_ctx.v:707) types both branches under the same `T'` and `C`. Its
  transformer is `if b then tr1 else tr2`, so the transformer is already path-sensitive.
- Lifetimes: `type_newlft` (programs.v:244) binds `∀ κ` over the **rest of the body**.
  `type_endlft(_gen)` (programs.v:256-304) ends the head `κ` of `L = κ ⊑ₗ κl :: L'`, by
  `resolve_unblock_tctx` and then `unblock_tctx E L' κ T' T'' f` (type_context.v:370).
  `Endlft` takes no argument: which lifetime it ends is decided by the typing (the head of `L`).

### 1.2 Consequence: a join needs one common context

Every jump to `k` must turn its own context into the single `T'` of `k`, using
`tctx_extract_ctx`/`tctx_incl` (plus resolution of the rest). So two paths join only if their
states have a common weakening in the place-type language. Existing weakenings:

- `SumAnyLty EL lts` (ltype.v, constructor comment; `tctx_oplace_sum_sumany`): an enum at "any
  variant", with one place type per variant. It is indexed by the **runtime variant**, so it joins
  paths that opened different variants (examples/sum_any.v: `move_join_drop_type`,
  `borrow_join_unblock_type`, `borrow_skip_join_type`). It covers "a borrow on one path, nothing
  on the other" only when the two paths are different variants.
- `MaybeMoved φ ty` (maybe_moved.v, drop_flag.v, design_docs/maybe-moved.md): `OfTy ty` or
  `Moved ty` depending on the runtime drop flag `φ`, which is tied to `f ◁ᵇ{φ, lk} o`.
  It covers "moved on one path, initialized on the other" at a leaf.
- `type_forget_place_instr` (place_forget.v): forgets a place into `Moved`, leaking it. It always
  gives a join, but loses the place. Not acceptable for a borrowed place that must come back.

### 1.3 What is impossible today (concrete)

There is no common weakening of the two states in each of these cases:

| # | Rust | path 1 state | path 2 state | today |
|---|------|--------------|--------------|-------|
| J1 | `if c { x = &mut a } else { y = &a }` | `a: UniqBlocked t κ` | `a: ShrBlocked (OfTy t) κ` | impossible |
| J2 | `if c { x = &mut a.0 } else { y = &a.1 }` | `Struct[UniqBlocked; OfTy]` | `Struct[OfTy; ShrBlocked]` | impossible |
| J3 | `if c { x = &mut a } else { y = &a.0 }` | leaf `UniqBlocked` | `Struct[ShrBlocked; OfTy]` | impossible (different tree shapes) |
| J4 | `if c { drop(a) } else { x = &mut a }` | `Moved t` (+ flag false) | `UniqBlocked t κ` | impossible (`MaybeMoved` is only `OfTy`/`Moved`) |
| J5 | `if c { x = &mut a }` (no else) | `UniqBlocked t κ` | `OfTy t` | impossible for `if` (only via `SumAnyLty` when paths are variants) |
| J6 | `let r = if c { &mut a } else { &mut b }; *r += 1;` | `a` blocked, `b` free, `r ↦ a` | `a` free, `b` blocked, `r ↦ b` | impossible (needs "a or b", P2-like) |
| J7 | same place at two lifetimes `κ1`/`κ2` | `UniqBlocked t κ1` | `UniqBlocked t κ2` | impossible (no lifetime join of blocked leaves) |
| J8 | same enum variant, different payload states (multi-variant-sum.md D12) | `Left.0` moved | `Left.0` present | via `MaybeMoved` only |
| J9 | loops whose back edge brings a different state | any | any | no loop rule at all (§2.4) |

## 2. Design of P3

### 2.1 Judgment changes

None to the semantic definitions. `cctx_elt`, `cctx_elt_interp`, `cctx_interp`, `typed_body`,
`type_jump`, `type_jump_ctx` are unchanged. A multi-signature continuation is a list of ordinary
entries with the same `k`:

```coq
(* A signature of a continuation of arity n, with result 𝔇. *)
Record csig 𝔇 n := CSig {
  cs_L: llctx; cs_I: invctx; cs_Al: syn_typel;
  cs_T: vec val n → tctx cs_Al; cs_tr: predl_trans' cs_Al 𝔇 }.

Definition csigs_cctx {𝔇 n} (k: val) (S: list (csig 𝔇 n)) : cctx 𝔇 :=
  (λ s, CCtxe k s.(cs_L) s.(cs_I) s.(cs_T) s.(cs_tr)) <$> S.
```

New rule (cont.v), a list version of `type_cont_norec`:

```coq
Lemma type_cont_norec_multi {𝔄l ℭ} bl (S: list (csig ℭ (length bl)))
    (T: tctx 𝔄l) kb ec e tr E L I (C: cctx ℭ) :
  Closed (kb :b: bl +b+ []) ec → Closed (kb :b: []) e →
  (∀ k: val, typed_body E L I (csigs_cctx k S ++ C) T (subst' kb k e) tr) -∗
  ([∗ list] s ∈ S, ∀ (k: val) (vl: vec val (length bl)),
     typed_body E s.(cs_L) s.(cs_I) C (s.(cs_T) vl) (subst' kb k $ subst_v bl vl ec) s.(cs_tr)) -∗
  typed_body E L I C T (letcont: kb bl := ec in e) tr.
```

Proof: as `type_cont_norec`. After `wp_let`, build `cctx_interp (csigs_cctx k S ++ C)`: an entry
of the first part is the image of some `s ∈ S`; take that `s`'s body from the big separating
conjunction (`big_sepL_elem_of`, affine) and continue as in the single case with `wp_rec`.

A two-signature instance `type_cont_norec2` is convenient for examples. For closures, the
derivation from printed rules is:

```
typed_body E L I C T e tr
  ⇐ type_cont_val (sig 1)   : typed_body … (c1 :: C) T e tr  ∗  body₁ under C
  ⇐ type_cont_val (sig 2)   : typed_body … (c2 :: c1 :: C) T e tr  ∗  body₂ under c1 :: C
                               (body₂ under C suffices by typed_body_cctx_mono, C ⊆ c1 :: C)
```

So **no new trusted rule is needed for closures**, and the `letcont` lemma only adds a
convenience form. Its statement uses only printed notions (`typed_body`, `cctx`), plus the
`csig` record and `csigs_cctx` (to be printed, by the self-containment rule).

Jumps: unchanged. A jump picks its entry by the membership proof
(`elem_of_list_here`/`elem_of_list_further`, as in examples/sum_any.v:147). `type_jump`'s
`T'`/`tr` are fixed by that choice. The `𝔅l:=` annotations already used in the examples remain
necessary, because unification would otherwise pick the first entry for `k`. A small Ltac
`jump_sig i` (the i-th entry) helps.

Each signature has its own `L` and `I` (the record already has them), its own refinement list
`Al`, and its own transformer. The arity `n = length bl` is shared, because it is the code's.

### 2.2 Checking the body per signature

The body `ec` is typed once per signature: `|S|` typing derivations of the same code, each from
its own context. In the cases of §1.3 these derivations really differ (for J1, `unblock_tctx_oplace`
in signature 1 and `unblock_tctx_oplace_shr` in signature 2, plus the resolution of `x` in
signature 1 only). A shared proof script therefore works only when the derivations have the same
shape. Tools:

- **Per-signature lemmas.** State each body as its own lemma `body_i_type`. The Qeds stay
  separate and small, and slow kernel checks stay isolated (AGENT-WORKFLOW §3).
- **Parametric bodies.** When the signatures differ only in a parameter (a lifetime, a flag
  value, a variant index), prove one lemma `∀ κ, typed_body … (T κ) ec (tr κ)` and instantiate
  it. This shares both proof and Qed time. It covers J7 and the flag-known half of J4/J8.
- **Automation.** `tyapply`/`solve_typing` run per goal. `all: <script>` or a per-signature
  tactic replays a uniform script. The examples' proofs are largely manual (explicit
  unblock/fold lemmas), so in practice expect a separate script for each differing signature.

Proof size: linear in Σ over continuations of (#signatures × body size). In the worst case this
equals the size of the derivation for the fully tail-duplicated program.

### 2.3 Specs

Each signature has its own `cs_tr`. In practice `cs_tr` is the transformer obtained by typing
the body under that signature (left as an evar and filled in by the body proof, or written out as
in the examples). The jump on path i contributes `cs_tr_i`, and `type_if_val` already gives
`if b then … tr₁ … else … tr₂ …`. The final VC is therefore exactly the VC of the tail-duplicated
program. There is no join of specs, and no case split in the spec. That is a precision advantage
over P2, where the spec of the continuation must case on an `Either`.

The VC grows with the number of signatures in the same way as the proof. Coq terms can be shared
by naming each `cs_tr_i`, but the user's VC proof still has to treat each path.

### 2.4 Lifetimes after the join

- **Per-signature `L`.** Signature i may have its own `L_i`, and `Endlft` ends the head of the
  current `L`. The same `Endlft;;` in the body therefore ends `κ1` in signature 1 and `κ2` in
  signature 2 when `L_1 = κ1 ⊑ₗ _ :: L0` and `L_2 = κ2 ⊑ₗ _ :: L0`.
- **Scope restriction (important).** The signatures are fixed at the `letcont`, so they can only
  mention lifetimes in scope there. `type_newlft` binds `∀ κ` over the rest of the body, so a
  `Newlft` *inside* a branch, still alive at the join, cannot appear in a signature. The same
  restriction holds today for single signatures. Two ways around it:
  1. (Recommended, no new semantics.) The translation from MIR places `Newlft` for each region
     at a dominator of all its uses, before the `letcont`, as rustc regions are function-wide
     anyway. Then both signatures share `L`. A signature in which `κ` blocks nothing just ends
     `κ` with `unblock_tctx_just`. J1, J6 and J7 then work with one `L`.
  2. Indexed signatures (§2.7): an entry `∀ x: X, (L x, I x, T x, tr x)` with `X` a type of
     lifetimes. The jump chooses `x`. This needs a change to `cctx_elt`.
- `resolve_unblock_tctx` + `unblock_tctx` run per signature. They already support places that
  are unblocked by nothing (`unblock_tctx_just`, `unblock_tctx_cons_just`).

### 2.5 Loops

Today there is **no recursive continuation rule**. Lambda-rust's `type_cont` (with
`□(∀ k vl, typed_body … (k ◁cont … :: C) …)` and Löb) was in commit 8d4907c2 and is gone from
cont.v since the memory-model squash (cced8f7f). Only `type_cont_norec` and `type_cont_val` exist,
and recursion exists only through `fnrec` (function.v:478-500). Loops can currently be written
only as recursive functions, each with one function type. So a loop with a P3-style head needs
the rule back. Its multi-signature version:

```coq
Lemma type_cont_multi … :
  (∀ k, typed_body E L I (csigs_cctx k S ++ C) T (subst' kb k e) tr) -∗
  □ ([∧ list] s ∈ S, ∀ k vl, typed_body E s.(cs_L) s.(cs_I) (csigs_cctx k S ++ C)
        (s.(cs_T) vl) (subst' kb k $ subst_v bl vl ec) s.(cs_tr)) -∗
  typed_body E L I C T (letcont: kb bl := ec in e) tr.
```

The proof is Löb over `cctx_interp (csigs_cctx k S)`, as the old `type_cont`. One open point is
why `type_cont` was dropped: time receipts or later credits in `type_jump` (the `Skip` steps) may
interact with the `□`. Check this before committing to it.

- **Finiteness.** `S` is a finite list chosen by the user, like a loop invariant. The body under
  each `s ∈ S` must jump back to some `s' ∈ S`, so `S` must be closed under the body.
  Automation could compute it by iterating to a fixpoint over contexts, but the place-type
  lattice has infinite ascending chains (new lifetimes, deeper blocked trees). Termination
  needs widening, which means a weakening (P1/P2/`SumAnyLty`/`MaybeMoved`) at the head.
- **Typical RustHorn loops** have one head signature: a reborrow `r = &mut *r.next` resolves
  the old borrow by prophecy, and the head context is the same each time. P3 helps when the back
  edge comes from branches that leave different finite states. P3 does not help when the state
  grows with the iteration count (e.g. an iteration-indexed set of blocked elements); those need
  an abstraction.
- **Loop-carried lifetimes** (a borrow created in iteration i, alive in i+1) need a lifetime
  bound at the head: either indexed signatures (§2.7), or an existential over lifetimes inside
  the context. Neither exists today.

### 2.6 Blow-up and mitigation

- The number of signatures at a block is the number of **distinct incoming contexts**, not the
  number of paths. Signatures re-converge as soon as the differences are gone. In J1, after
  `Endlft` both signatures have `a: OfTy t`, so the next continuation has one signature.
  Blow-up happens only when several independent differences are alive at the same time:
  `if c1 { x=&mut a } else { y=&a }; if c2 { u=&mut b } else { v=&b }; …` gives 2 signatures at
  the first join and 4 at the second. n such diamonds give 2^n.
- **A signature may be a weakening.** A jump goes through `tctx_extract_ctx`/`tctx_incl`, so
  several incoming states can share a signature whenever a common weakening exists. Candidate
  weakenings: `MaybeMoved` for moved/initialized, `SumAnyLty` for different variants, `forget`
  for places that are never used again, and any P1/P2 weakening added later. Possible policy:
  merge when a weakening exists, otherwise split.
- Independent differences on disjoint places could in principle be factored ("product
  signatures"). With entries that are whole contexts, they cannot. This would need a frame
  rule for continuations. Not proposed.

### 2.7 Optional generalization: indexed signatures

```coq
Record cctx_elt 𝔄 := CCtxe {
  cctxe_k: val; cctxe_X: Type;
  cctxe_L: cctxe_X → llctx; cctxe_I: cctxe_X → invctx;
  cctxe_Al: cctxe_X → syn_typel; cctxe_n: nat;
  cctxe_T: ∀ x, vec val cctxe_n → tctx (cctxe_Al x);
  cctxe_tr: ∀ x, predl_trans' (cctxe_Al x) 𝔄 }.
(* interp: ∀ x vl xl mask, … (the single interpretation at x) *)
```

With this, signatures can range over lifetimes created after the `letcont` (§2.4.2), over
loop-carried lifetimes and over infinite families. The singleton notation `k ◁cont{L, I, T} tr`
would become the `X := unit` case, so existing statements keep their form. The printed record
and interpretation would change, as would every `∈ C` lemma. That is medium churn, and nothing
in the current examples needs it. Defer it.

### 2.8 Soundness sketch

The interpretation of a multi-signature continuation is the conjunction of the single
interpretations: `cctx_interp (csigs_cctx k S ++ C) = (∧_{s∈S} cctx_elt_interp (k, s)) ∧
cctx_interp C`, which is literally the existing `∀ c ∈ C` definition. The `letcont` rule must
provide each conjunct. Conjunct s is `wp_rec` followed by body s. All body proofs are framed in
with `∗`, which is allowed because a jump uses only one conjunct (`∧` elimination). A jump to
`k` uses one conjunct, by the unchanged `type_jump`. For the recursive version (§2.5), Löb is
applied to the whole conjunction, and the body proofs are under `□` as in the old `type_cont`.
There are no new resources and no ghost state. Everything is first-order over the existing
`cctx_interp`.

### 2.9 Effect on printed rules

No existing printed statement changes. Additions: `csig`, `csigs_cctx`, `type_cont_norec_multi`
(and `type_cont_norec2` if wanted), and later `type_cont_multi` for loops. Optional:
`type_if_dflag_known` (`f ◁ᵇ{φ} b` known, so only one branch is typed). That is useful for J4/J8,
where each signature knows its flag and the elaborated `Conditional` drop `if flag {drop}` should
need only the live branch.

## 3. Coverage table

| # | Case | P3 handling | Extra work |
|---|------|-------------|------------|
| J1 | `&mut a` / `&a` | sig1 `{a: UniqBlocked κ, x: &uniq, y: uninit}`, sig2 `{a: ShrBlocked κ, x: uninit, y: &shr}`; body: resolve `x` (sig1), `Endlft` with `unblock_tctx_oplace` (sig1) / `unblock_tctx_oplace_shr` (sig2) | none (both unblock lemmas exist) |
| J2 | `&mut a.0` / `&a.1` | each signature has its own struct tree; per-signature unblock and fold | none |
| J3 | `&mut a` / `&a.0` | different tree shapes, one per signature | none |
| J4 | moved / borrowed | sig1 `{a: Moved, f ◁ᵇ false}`, sig2 `{a: UniqBlocked κ, f ◁ᵇ true}`; after `Endlft`, merge into one signature with `MaybeMoved φ` | known-flag `if` rule (small) |
| J5 | borrow / nothing | sig1 `{a: UniqBlocked κ, x}`, sig2 `{a: OfTy}`; sig2 ends `κ` with `unblock_tctx_just` | none |
| J6 | `if c {&mut a} else {&mut b}`, used after the join | sig1 `r ↦ a`, sig2 `r ↦ b`; `*r += 1` typed twice | none; P1 cannot do this without a disjunction |
| J7 | two lifetimes | shared `L` (regions hoisted): each signature ends its lifetime and the other ends nothing; or per-signature `L_i`; parametric body lemma | `Newlft` before the `letcont` |
| J8 | same variant, different states | one signature per state (or `MaybeMoved`) | none |
| J9 | loops | finite set of head signatures closed under the body | recursive cont rule (missing today); widening for growing states; indexed signatures for loop-carried lifetimes |
| — | enums at different variants | works (one signature per variant), but `SumAnyLty` keeps one signature | keep `SumAnyLty` as a merge |
| — | function return | the return continuation has one signature; each path resolves before `return` (per-signature bodies make this local) | none |
| — | unwind continuations | multi-signature like any continuation; a call in branch i passes `ku`'s signature i | none |
| — | lifetime `Newlft`'d inside a branch, alive at the join | not expressible (scope) | hoist `Newlft`, or §2.7 |

## 4. Relation to Rust and to code duplication

- **Tail duplication.** P3 is tail duplication at the typing level without duplicating code. The
  derivation and the VC are those of the program with every join's tail copied per incoming state.
  Completeness for acyclic code: if each path's tail can be typed from that path's state, P3 types
  the join, with signatures = the distinct states.
- **NLL.** rustc's borrowck computes loans in scope as a union over incoming paths (a "may"
  dataflow) and rejects an access that conflicts with any of them. So a program NLL accepts is
  fine on each path separately, and P3 (path by path) accepts it, given regions placed at
  dominators (§2.4). P3 also accepts more: per-path rather than per-union, roughly Polonius-like
  on acyclic code. It still has to type infeasible syntactic paths (correlated conditions),
  because `type_if_val` types both branches. This permissiveness is **not a problem**:
  soundness is semantic, and VerusBelt verifies programs that rustc already accepted. The only
  practical consequence is that a front end cannot reuse rustc's union-based loan sets directly
  as signatures. It must compute per-path state sets (a disjunctive dataflow), which can blow up
  where rustc's does not, so a merging policy is needed (§2.6).
- **Where P3 falls short of rustc:** loops (no rule today; then finite head sets) and
  lifetimes local to a branch (scope).

## 5. Pros / cons

Pros
- Sound by construction. The semantics is unchanged: it reuses the conjunction in
  `cctx_interp`. Closures can already do it with printed rules.
- Handles every non-loop case uniformly, including partial overlaps and differently shaped
  trees, because no place-type join is ever computed.
- Specs are exact (path-sensitive). No `Either` case analysis.
- Composes with the existing merges (`SumAnyLty`, `MaybeMoved`). A signature can be a weakening.
- Very small implementation. No changes to place types, side conditions or the place rules.

Cons
- Duplicated typing proofs and duplicated VCs, exponential in the worst case. Qed times
  multiply (example Qeds are already 5-25 s, AGENT-WORKFLOW §3).
- The annotation burden grows: one `T'` and `tr` per signature, and jumps must name their
  signature.
- Loops need a recursive continuation rule, which is currently absent. Unbounded state families
  are out of reach without abstraction.
- Lifetimes created inside a branch and alive at the join are not expressible without §2.7.
- It does not remove the need for P1/P2 abstractions to keep signature sets small in large
  functions. It is a fallback, not a replacement.

## 6. Risks

- **R1** Why was `type_cont` (recursive) removed? If it was removed because of the time
  receipts or credits of `type_jump`, the loop part costs more than estimated.
- **R2** Automation picking the wrong entry for `k` (first-match unification). Mitigation:
  explicit membership or a `jump_sig i` tactic.
- **R3** Proof-size growth in larger examples, and kernel time in the full build (the memory
  guard caps `coqc` at 16 GiB). Mitigation: per-signature lemmas and parametric bodies.
- **R4** Front-end scalability (disjunctive dataflow). This is a policy question, not a
  soundness question.

## 7. Estimate

- `csig`, `csigs_cctx`, `type_cont_norec_multi`, `type_cont_norec2`, `jump_sig` tactic: 0.5-1 day.
- Examples J1, J2/J3, J4 (with `type_if_dflag_known`), J5, J6, J7: 3-5 days. The proofs are
  manual, about the size of examples/sum_any.v (each about 60-120 lines per case).
- Interface manifest entries and `make interface`: 0.5 day.
- Optional loops (`type_cont_multi` with Löb, investigation of R1, one loop example): 2-4 days.
- Optional indexed signatures (§2.7): about 1 week (record change and all `∈ C` uses).

Core with examples: about 1-1.5 weeks; with loops: about 2 weeks.

## 8. Open decisions

- **D1** Adopt P3 as the general join mechanism (with merges as an optimization), or only as a
  fallback where P1/P2 fail?
- **D2** List-of-signatures only (recommended), or indexed signatures (§2.7) now?
- **D3** Reinstate a recursive continuation rule (needed for any loop story, P3 or not), and in
  multi-signature form?
- **D4** Lifetime placement convention: `Newlft` for every region at a dominator before the
  `letcont`s (recommended), or branch-local lifetimes plus §2.7?
- **D5** Add `type_if_dflag_known` so that each signature drops only the live branch of a
  `Conditional` drop?
- **D6** Merge policy: who decides when two incoming states share a signature (by hand in the
  examples now; in a front end later)?
