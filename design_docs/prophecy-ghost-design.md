# `ProphecyGhost<T>`: a proof-only prophecy type

This note describes the model of vstd's `ProphecyGhost<T>` (`source/vstd/proph.rs` in the
Verus repository; the `Prophecy` type of that file is not modelled). The code is in
`src/lambda_verus/typing/proph_ghost.v`, the syntactic type in
`src/lambda_verus/prophecy/syn_type.v`, the example in
`src/lambda_verus/typing/examples/proph_ghost.v`.

## 1. The vstd API

```rust
pub tracked struct ProphecyGhost<T> { _t: Ghost<T> }
impl<T> ProphecyGhost<T> {
    #[verifier::prophetic] pub uninterp spec fn value(&self) -> T;
    pub axiom fn new() -> (tracked s: Self);
    pub axiom fn resolve(tracked self, value: T) ensures self.value() == value;
    pub axiom fn resolve_dependent<U>(tracked self, tracked u: &ProphecyGhost<U>,
        f: spec_fn(U) -> T) ensures self.value() == f(u.value());
    pub axiom fn resolve_dependent_2<U, V>(tracked self, tracked u: &ProphecyGhost<U>,
        tracked v: &ProphecyGhost<V>, f: spec_fn(U, V) -> T)
        ensures self.value() == f(u.value(), v.value());
    pub proof fn resolve_dependent_3<U, V, W>(...)   // derived from resolve_dependent_2
}
```

No operation has a `requires` clause.

## 2. The syntactic type

A value of `ProphecyGhost<T>` must carry a prophecy variable: its value under a prophecy
assignment `π` is `π ξ`. No existing syntactic type has such a value at a zero-sized
MiniRust type (`uniq_borₛ` has a variable, but is a pointer and its value is a pair), so
there is a new constructor `proph_ghostₛ 𝔄` (the last one of `syn_type`):

- indep value `~~(proph_ghostₛ 𝔄) = ~~𝔄 * positive`: a witness `x₀` of the inhabitation of
  `~~𝔄` and the id `ξi` of the variable (as `blockedₛ` and `uniq_borₛ`, the witness makes the
  type of the variable an inhabited `syn_typei`);
- the variable `proph_ghost_prvar x₀ ξi` has the syntactic type `ghostₛ 𝔄`, whose values are
  the indep values `~~𝔄`: a ghost value of `T` in VerusBelt is an indep value (`ghost_ty`),
  so the variable ranges over the same values as a `Ghost<T>`, and a resolution to a ghost
  value needs no dependency;
- value `vπ (x₀, ξi) π = π (proph_ghost_prvar x₀ ξi)` (prophetic interpretation `~~𝔄`),
  `ξl (x₀, ξi) = [proph_ghost_prvar x₀ ξi]`;
- every layout function takes its default case: the MiniRust type is the empty tuple, no
  cells, Freeze, the MiniRust value `()`.

## 3. The type

`proph_ghost_ty 𝔄 : type (proph_ghostₛ 𝔄)` has no lifetimes. Its ownership is the full
token `1:[ξ]` and the trivial constraint `proph_constr ξ (λ _, True)` of the variable (the
resolution lemmas of the prophecy library need a constraint). Its resolved ownership is its
ownership. Its sharing predicate at `κ` is `@[κ] &&{↑NllftG; g+1}&&> 1:[ξ]`, obtained by
freezing the borrow of the ownership into a guard (`llftl_bor_guard`), as the shared state of
a unique borrow; `ty_shr_guard_proph` is then the guard itself. It is `Send` and `Sync`, not
`Copy`, and resolved by `resolve_just` (a dropped variable is never resolved, as in vstd).

## 4. The rules

All rules are ghost operations (`GhostOp`) whose result is the MiniRust value `()`.

- `typed_proph_ghost_new w`: a fresh variable (`proph_intro`); `w : ~~𝔄` is the witness of
  inhabitation (vstd's spec types are inhabited; without a witness the rule would be
  vacuous for an empty `~~𝔄`). The predicate transformer quantifies over the new value.
- `value`: the prophetic `value()` is the model of the value in the predicate transformers,
  `vπ x π`, which is `π (pg_var x)` (`proph_ghost_value`). It is not a ghost value: a ghost
  value is independent of `π`, as a prophetic spec function of vstd cannot be used in a
  ghost assignment.
- `typed_proph_ghost_resolve`: consumes the variable and a ghost value `v`
  (`p2 ◁ᵥ ghost_ty ty`) and resolves the variable to `v` (`proph_resolve` with no
  dependency).
- `typed_proph_ghost_resolve_dependent{,_2,_3}`: consume the variable and take shared
  references `&shr{κ} (proph_ghost_ty 𝔅)` at alive lifetimes (vstd's `&ProphecyGhost<U>`),
  which they give back; the variable is resolved to `f` of the values of the referents
  (`proph_resolve_guarded`): the tokens of their variables are guarded by `@[κ]`, so by the
  lifetime context, with `S d` laters for the depth `d` of the reference, paid by the later
  credits of a time receipt. `f` is a Coq function on indep values, as in `ghost_compute`.

### Dependencies and acyclicity

The prophecy library only resolves a variable `ξ` (consuming `1:[ξ]`) to a prophecy that
depends on variables of which some token is held (here through a guard). These are then
distinct from `ξ` and unresolved, so the dependency graph stays acyclic without a side
condition: vstd's rules need none either. The two references of `resolve_dependent_2` may
be the same variable: the guards are combined over the list of variables without duplicates
(`combine_guard_proph_vars`).

### `resolve_dependent_3`

vstd derives it from `resolve_dependent_2` with an intermediate variable. A typing-level
derivation would be a program of several ghost operations with a borrow of the
intermediate variable; instead, the three rules are proved from the same semantic lemma
`proph_ghost_resolve_guarded` (a resolution with guarded tokens of any list of
dependencies).

## 5. Changes to the printed interface

New entries: `proph_ghost_ty`, `pg_var`, `proph_ghost_value`, `typed_proph_ghost_new`,
`typed_proph_ghost_resolve`, `typed_proph_ghost_resolve_dependent{,_2,_3}`,
`proph_ghost_tyi`, `proph_ghost_prvar`, the instances `proph_ghost_send`, `proph_ghost_sync`,
and the example `examples/proph_ghost.v` (`ex_type`, axioms checked).

The printed definitions over syntactic types get a case for the new constructor, their other
cases unchanged: `syn_type`, `indep_interp_of_syn_type`, `proph_interp_of_syn_type`,
`abstracted_syn_type`, `inh_syn_type'`, `inh_syn_type`, `vπ`, `ξl`, `syn_abstract`. No
printed statement changes otherwise.
