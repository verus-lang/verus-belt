# Unwinding: function calls with an unwind continuation

Status: implemented (branch `unwinding`, merged into `memory-model`).

## 1. Calls and continuations today

**Language** (`lang/lang.v`, `lang/notation.v`). There is no primitive for calls or
returns. A function value is a closure `RecV fb ("return" :: bl) e` (`fnrec: fb bl := e`,
`fn: bl := e`); its first parameter is the *return continuation*. A call is a plain
application whose first argument is a wrapper around the caller's continuation:

    call: f args → k  :=  App f ((λ: ["_r"], Skip;; k ["_r"]) :: args)

(the `Skip` is the step at which the caller ends the callee's function lifetime `ϝ`).
Continuations are closures too: `letcont: k xl := e1 in e2` binds `k` to `rec: k xl := e1`;
`jump: k el` is `App (Skip;; k) el`; `return: el` is `jump: "return" el`;
`letcall: x := f args in e` is `letcont: "_k" [x] := e in call: f args → "_k"`.

**Typing** (`typing/programs.v`, `cont_context.v`, `cont.v`, `function.v`).
- `typed_body E L I C T e tr`: `e` runs to the end in the contexts; `C: cctx 𝔅` is the
  continuation context, a list of `k ◁cont{L, I, T'} trk`; every continuation's
  predicate transformer `trk: predl_trans' Al 𝔅` maps the one *final* postcondition
  `post: pred' (~~𝔅)` of the body to a precondition of jumping to `k`.
- `type_jump` (jump to a continuation of `C`: extract its context, resolve the rest),
  `type_cont`/`type_cont_norec` (define a continuation).
- `fn fp spec : type (exec_funₛ ℭ)`: a function value `RecV fb (kb :: bl) e` whose
  body, for every `ϝ`, return continuation `k` and argument values `wl`, satisfies
  `typed_body (fp_E ϝ) [ϝ ⊑ₗ []] (InvCtx [] ϝ _) [k ◁cont{.., λ v, +[vhd v ◁ᵥ oty]} tr_ret]
  (args) e (spec c)`. `fn_spec 𝔄l 𝔅 ℭ := ~~ℭ → predl_trans' 𝔄l 𝔅`: a predicate
  transformer from the postcondition on the result to a precondition on the arguments.
- `type_call` (`call: p ql → k` with `k ∈ C`), `type_letcall`, `type_fnrec`, `type_fn`;
  `type_call_iris(')` is the semantic core (also used by `spawn.v`).

## 2. Proposal

### 2.1 Language: two continuations, uniformly

Every function takes **two** continuations, return and unwind:

    fnrec: fb bl := e   :=  rec: fb ("return" :: "unwind" :: bl) := e
    call: f args → k ⇝ ku :=
      App f ((λ: ["_r"], Skip;; k ["_r"]) :: (λ: [], Skip;; ku []) :: args)
    call: f args → k    :=  call: f args → k ⇝ (λ: [], #☠)      (no unwind continuation)
    unwind:             :=  jump: "unwind" []

The unwind continuation takes **no arguments** (no return value, no panic payload).
Unwinding *is* a jump to the unwind continuation: no change to `lang.v`, `head_step` or
adequacy. Rust's `panic!()` is `unwind:` (after the body has dropped its locals: the jump
must resolve everything, as any jump does); MIR's `UnwindResume` in a cleanup block is
the same jump. A call without an unwind continuation passes a dummy closure: the callee
is typed so that it can never jump to it (below).

The arity is uniform (always two continuations) so that a function value has one shape
whatever its type, `fn false` and `fn true` share `fnrec:`, and the closure shape in the
type interpretation does not depend on the flag.

### 2.2 Types: `fn (may_unwind: bool) fp spec`

    fn (u: bool) (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) : type (exec_funₛ ℭ)

The flag is a parameter of the type, **checked**, not inferred: the body is typed with
the continuation context

    k  ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ oty]} tr_ret ::
    if u then [ku ◁cont{[ϝ ⊑ₗ []], I, λ _: vec val 0, +[]} tr_unwind] else []

so a `false` body cannot jump to `ku` (an `unwind:` does not type-check), and a call to a
`true` function must provide an unwind continuation. The notations `fn<p>(E; ..) → oty`
keep meaning `fn false`; `fn↯<p>(E; ..) → oty` etc. mean `fn true`.

### 2.3 Specifications: two postconditions

    fn_spec 𝔄l 𝔅 ℭ := ~~ℭ → pred' (~~𝔅) → (Mask → proph_asn → Prop) → predl 𝔄l

`spec c post post_u args mask π`: `post` is the postcondition of the return path (on the
result), `post_u` the one of the unwind path (no value). Internally the body's final
postcondition is over `optionₛ 𝔅` (`None` = unwound): `tr_ret post -[b] := post (Some b)`,
`tr_unwind post -[] := post None`, and the body must satisfy
`fn_spec_opt (spec c) := λ post, spec c (λ b, post (Some b)) (post None)`. (Currying the
`option` keeps the user-facing form with two postconditions while reusing the single-`post`
continuation machinery unchanged.) For `u = false` the body can only reach `post (Some _)`,
so `post_u` is irrelevant; a caller of a `false` function instantiates it with `False`.

### 2.4 Contexts at unwind; borrows and prophecies

- **Callee side.** The unwind continuation's context is empty (`+[]`), with the same
  lifetime and invariant contexts as the return continuation (`[ϝ ⊑ₗ []]`,
  `InvCtx [] ϝ _`). So before unwinding the callee must resolve/drop everything it owns —
  its arguments included: a `&mut` argument is resolved (prophecy of its final value :=
  current value) exactly as at a return. This is Rust's semantics (cleanup blocks drop
  the frame's locals before `UnwindResume`), and it is what `type_jump` already enforces
  (`resolve_tctx` of the rest of the context). The spec's `post_u` can therefore speak
  about the final values of the `&mut` arguments, which the caller observes after a catch.
- **Caller side.** `type_call` with `u = true` requires `ku ◁cont{L, I, Tku} trku ∈ C`
  and `tctx_incl E L T' (Tku [#]) triu`, where `T'` is the caller's context minus the
  function and the arguments — the same `T'` as for the return continuation, minus the
  return value. Lifetime and invariant contexts at `ku` are the caller's, as for `k`
  (the call ends `ϝ` before entering either). The caller's borrows (e.g. a blocked place
  lent to the callee) are in `T'`; the unwind continuation ends their lifetimes,
  unblocks and resolves them with the ordinary rules, like any cleanup block.
- **Propagation** needs no special rule: a `true` function passes its own `"unwind"`
  continuation (or a cleanup continuation that ends in `unwind:`) as `ku`. A `false`
  function calling a `true` one must catch: supply a local `ku` whose body returns
  normally, or aborts, or is typed vacuously (`typed_body_vacuous`, precondition `False`)
  when the callee's spec lets the caller prove that the unwind path is not taken.

### 2.5 Rules (`typing/function.v`)

    type_call (u = false)  x fp spec p ql ql' (k: val) (ku: expr) …
      AsVal ku → … → tctx_extract_ctx E L (p ◁ᶠ fn false fp spec +:: args) T T' trx →
      k ◁cont{L, I, Tk} trk ∈ C → (∀ret, tctx_incl E L (ret ◁ᵥ oty +:: T') (Tk [#ret]) tri) →
      ⊢ typed_body E L I C T (call: p ql → k ⇝ ku)
          (trx ∘ λ post '(f -:: adl) mask π, let '(al, dl) := psep adl in
             spec f.2 (λ b, tri (trk post) (b -:: dl)) (λ _ _, False) al mask π)

    type_call_unwind (u = true)  … (k ku: val) …
      … tctx_extract_ctx E L (p ◁ᶠ fn true fp spec +:: args) T T' trx →
      k  ◁cont{L, I, Tk}  trk  ∈ C → (∀ret, tctx_incl E L (ret ◁ᵥ oty +:: T') (Tk [#ret]) tri) →
      ku ◁cont{L, I, Tku} trku ∈ C → tctx_incl E L T' (Tku [#]) triu →
      ⊢ typed_body E L I C T (call: p ql → k ⇝ ku)
          (trx ∘ λ post '(f -:: adl) mask π, let '(al, dl) := psep adl in
             spec f.2 (λ b, tri (trk post) (b -:: dl)) (λ mask π, triu (trku post) dl mask π)
               al mask π)

- `type_call_iris'` (semantic core) is parametric in `u`: its continuation premise is
  `(return branch) ∧ (if u then unwind branch else True)`; `type_call_iris` (empty
  lifetime context, used by `spawn`) is the `u = false` instance.
- `type_letcall`: `letcall:` (no unwind continuation), for `fn false`.
- `type_fnrec`/`type_fn u`: the body is typed with `fn_cctx u ϝ I oty k ku` and
  `fn_spec_opt (spec c)`; helper lemmas `fn_cctx_ret`, `fn_cctx_unwind` give the
  memberships for `type_jump` (`return:` and `unwind:`).

### 2.6 `spawn`, closures, `main`

- `spawn` takes a `fn false` closure (`call_once`), and is itself `fn false`. A
  `fn true` thread body would need the join handle to carry `Result<T, Box<dyn Any>>`;
  left for later.
- `main` (soundness) is `fn false`; the theorem runs `main [exit_cont; exit_cont]`. (A
  `fn true` main would be equally sound — unwinding out of main exits — but is not needed.)
- Closures are not first-class beyond `RecV`; no change.
- Not done: subtyping `fn false ≤ fn true` (a non-unwinding function where an
  unwinding one is expected); it holds semantically (the unwind continuation is just not
  used) and can be added when needed.

### 2.7 Migration

All existing functions are `fn false`; the notations default to `false`. Specs gain an
ignored `post_u` argument (`λ c post _ '-[..], ..`). Bodies are typed with result type
`optionₛ 𝔅`, which only shows in the final `tr` implications (`tr_ret` now yields
`post (Some _)`). Existing callers use `call:`/`letcall:` without unwind continuation.

### 2.8 Example (`typing/examples/unwind.v`)

- `may_panic(b: bool)`, `fn true`: `if b { panic!() } else { () }`, spec
  `λ _ post post_u '-[b], if b then post_u else post ()`.
- `catch(x: &mut i32, b: bool) -> i32`, `fn false`, holds a `&mut` borrow across a call
  of `may_panic` (`type_call_unwind`), and resolves it on both paths: on return, resolve
  `x`, return `1`; on unwind (its own continuation `ku`, context `+[x]`), resolve `x`,
  return `0`. Spec: `uniq_resolved m → post (if b then 0 else 1)`.
- `propagate(x: &mut i32, b: bool)`, `fn true`: on unwind, resolve `x`, then `unwind:`
  (jump to its own unwind continuation). Spec:
  `uniq_resolved m → if b then post_u else post ()`.
