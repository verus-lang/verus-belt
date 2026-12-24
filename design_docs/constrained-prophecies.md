# Constrained prophecy variables

Status: **implemented (item 16, option (a1), D-CP1 = (A)), merged into `memory-model`**
(branch `constrained-proph-2`, 2026-11-12). `type_unsize_uniq_instr` no longer has the
`parray_set` default. See §11 (Outcome); §9 records the stage-2 work as it was before the
decision, §10 the decision. The earlier statuses follow.

Original status (2026-11-08): **not implemented**. On 2026-11-07 the user chose option (a) of item 1 of "Outcome: slice
follow-ups (step 1)" in `layout-meta-and-slices.md`. The design (below) showed that the sound
version (a1) is a large change to the uniq and place layers. On 2026-11-08 the user decided to keep
option (c) for now: `type_unsize_uniq_instr` keeps the `parray_set` default. This document records
the full (a1) plan so that it can be taken up later. It was written against `memory-model` at
`7468027`; the file names, lemma names and counts below are those of that commit.

## 1. The problem: the `parray_set` default

`type_unsize_uniq_instr` (`typing/slice_uniq.v`) turns a unique borrow `a` of an array
`&uniq [T; n]` into a unique borrow `b` of the slice of its elements `&uniq [T]`. It uses
`uniq_body_transform_dep`: the old borrow `a` is replaced by a fresh borrow `b`, and the variable of
`a` is resolved at once to `fp` of the final value of `b`, where `fp` maps a list to an array:

    uniq_bor_future a π = parray_set n (vπ (uniq_bor_current a) inhabitant) (uniq_bor_future b π)

`parray_set n x₀ ys` is the array of the elements of `ys` when `length ys = n`, and the default
`x₀` otherwise. The intended statement is "the final array is the final slice as an array":
`array_to_list (uniq_bor_future a π) = uniq_bor_future b π`. To get it, the rule needs the
observation `⟨π, length (uniq_bor_future b π) = n⟩`.

That observation cannot be derived today.
- The final value of `b` is `(π (uniq_prvar x₀ ζi)).1` for the fresh variable `ζi`, of type
  `sliceₛ 𝔄` (any list).
- In `prophecy/prophecy.v`, an observation is only produced by resolving a variable
  (`proph_resolve`, `proph_resolve_reserved`). `proph_sat` leaves the unresolved variables free,
  and nothing restricts the value a variable will later be resolved to.
- The body of a unique borrow fixes the metadata of its values (V5b: `uniq_persγ` is at
  `syn_pmeta x₀`, and `rfbytes` requires `syn_pmeta x = pm`). So every value given back to the
  lender has length `n`, and the length is known once `b` is resolved: by dropping it
  (`fut = cur`), or by `type_slice_borrow_mut_instr` (`fut = <[i := _]> cur`).
- But a borrow can be leaked, and then it is never resolved. So no observation about its final
  value can be produced in general.

For the same reason there is no general lemma "the final value of a `&uniq [T]` has the length of
its current value" as an observation. What is available is the lender-side fact (V5b, `BackG` of
`uniq_body_transform_dep`).

## 2. The idea: constrained variables

A variable can be introduced with a constraint `P` on its value. The observation `⟨π, P (π ξ)⟩`
then holds at once, and every resolution of `ξ` must respect `P`. The fresh variable of the slice
borrow made by `type_unsize_uniq_instr` would be constrained by `length = n`.

## 3. The model (`prophecy/prophecy.v`)

### Ghost state
- A second authoritative camera, with its own ghost name in `prophG` and an extra `inG` in
  `prophPreG`/`prophΣ`. It is a map from variables to agreed constraints `P : pv_ty ξ → Prop`.
  The persistent fragment is `proph_constr ξ P`.
- Every variable gets a constraint when it is introduced; `proph_intro` gives `λ _, True`.
- The invariant also keeps `∃ w, P w` (inhabitedness). This is a `Prop`, so no choice axiom is
  needed (see the base assignment below).
- The existing camera (tokens, reservations, resolved values) and its proofs are unchanged. This
  is why a second ghost name is better than a product camera.

### Observations

    proph_obs φπ := ∃ L C, ⌜∀π, π ◁ L → π ⊨ C → φπ π⌝ ∗ atoms L ∗ constraint atoms C

Here `π ⊨ C` is `∀ (ξ, P) ∈ C, P (π ξ)`. The laws `proph_obs_true`, `_impl`, `_eq`, `_and` and the
instances are proved as now.

### API
- `proph_intro_constr P : (∃ w, P w) → proph_ctx ={E}=∗ ∃ i, 1:[ξ] ∗ proph_constr ξ P ∗ ⟨π, P (π ξ)⟩`
  (with `ξ := PrVar 𝔄i i`, `i` fresh for both maps).
- `proph_resolve_constr : proph_constr ξ P -∗ ⟨π, P (vπ π)⟩ -∗ (tokens of the deps) -∗ 1:[ξ] ={E}=∗ ⟨π, π ξ = vπ π⟩`.
  `proph_resolve_reserved_constr` is the same for `proph_resolve_reserved_gen`.
- Resolutions are justified by an *observation*, not by `∀ π`. A `∀ π` justification is the special
  case given by `proph_obs_true`.
- The existing `proph_resolve*` lemmas and `proph_eqz_token` keep their statements, plus the
  premise `proph_constr ξ (λ _, True)`.
- A constrained equalizer replaces `proph_eqz_token` for constrained variables:
  `proph_constr ξ P -∗ ⟨π, P (vπ π)⟩ -∗ 1:[ξ] -∗ (.$ ξ) :== vπ`.
- `proph_reserve`, `proph_unreserve`, `proph_reserve_extend`: unchanged.

### Reservations

The placeholder value of a reserved entry (`λ _, inhabitant`) may violate the constraint. So
`proph_modify` *skips* reserved entries: a reserved variable keeps the value of the base
assignment, as an unresolved one does. The satisfaction of the log is that of its resolved entries,
which are the only ones with atoms. `proph_log_ok` is unchanged.

The proof of `proph_ok_modify_sat` adapts directly. `π ! L` agrees with `π` outside the variables
resolved in `L` (a subset of `res L`). The value of a resolved entry depends only on variables
outside `ξ :: res L'`.

### Invariant

Let `free L` be the variables that are not resolved in `L` (unresolved or reserved):

    Inv L C := ∀ π, (∀ (ξ, P) ∈ C, ξ ∈ free L → P (π ξ)) → π ! L ⊨ C

### Soundness (`proph_obs_sat`)
- A base assignment that satisfies the constraints of the free variables exists. This is by
  induction on the finite constraint map, since each constraint is inhabited; again, no choice
  axiom is needed.
- `π ! L` satisfies the resolved entries (`proph_ok_modify_sat`) and, by `Inv`, all the
  constraints. So every observation holds at `π ! L`.
- This covers the variables that are never resolved: they keep the base value, which satisfies
  their constraint.

### Preservation of `Inv`
- **Intro of a constrained variable.** It is free and not in `res L`, so `(π ! L) ξ = π ξ`. A base
  of the new state is a base of the old one.
- **Reserve, unreserve, extend.** `π ! L` does not change, because reserved entries are skipped.
- **Resolution at the head, `ξ := vπ`**, with the justification
  `J: ∀ ρ, ρ ◁ L' → ρ ⊨ C' → P (vπ ρ)` (where `L' ⊆ L` and `C' ⊆ C`).
  - Let `π` be a base of the new state, and `w` a witness of `P`.
  - `π'' := π[ξ := w]` is a base of the old state, so `ρ'' := π'' ! L` satisfies `L` and `C`.
    Hence `P (vπ ρ'')` by `J`.
  - Since `vπ ./~ ξ :: res L`, and `ρ''` agrees with `π` outside `ξ :: res L`, we get
    `vπ ρ'' = vπ π`.
  - Then `π' := π[ξ := vπ π]` is a base of the old state, so `Inv L C` gives `π' ! L ⊨ C`.
  - Finally `π ! ((ξ := vπ) :: L) = π' ! L`.
- **Resolution of a reserved entry in place**, `L1 ++ (ξ := vπ) :: L2`. This is the same argument
  with `σ := π ! L1`.
  - The newer entries `L1` neither resolve `ξ` nor depend on it (`ξ` is in `res` of their suffix).
    So `π[ξ := v] ! L1 = (π ! L1)[ξ := v]`. This needs a small lemma on `proph_modify`.
  - The dependencies of `vπ` are `ζl` (not in `ξ :: res L2`, by `rsv_ok`) and `ηl` (not in `res L`,
    by the tokens). They give `vπ ρ'' = vπ σ`.

The justification may use the constraint of `ξ` itself, and the constraints of variables that
depend on `ξ`. The argument above evaluates it at a base where `ξ` has the witness `w`; this is why
it is not circular.

Size: about 300–400 lines in `prophecy.v`, plus `soundness.v` (`proph_init` allocates the second
map). Risk: low; the change is local, and the existing camera lemmas are reused.

## 4. The obstacle: what a unique borrow is resolved to

Option (a), as first recorded, assumed that "for slices, `length (vπ y π) = n` holds for every
`π`" at every resolution of the variable of a `&uniq [T]`. This is false. The variable of a unique
borrow is resolved, in `typing/uniq_cmra.v`, to one of these:
- the prophecy of its controller `.PC[ξ] c wπ`: `uniq_resolve*`, `uniq_preresolve*`,
  `proph_ctrl_eqz`, `proph_eqz_reserved`;
- `s ∘ uπ` for an equalizer target `uπ`: `proph_ctrl_eqz_compose`, used by `uniq_ctrl_eqz_fst` in
  `uniq_lender_settle`.

The controller prophecy is set by the closers of the generalized prophetic borrows
(`util/proph_bor.v`). In the bodies of `typing/uniq_util.v`, it is the denotation of a place
refinement: `uniq_gbody` (and `cpd_body`) has `⌜∀ π, (wπ π).1 = prfn_den r π⌝`. That denotation
is only *observationally* of length `n` in these cases:
- **Blocked leaves.** A blocked leaf has `prfn_den r = (π ζ).1`, the final value of a reborrow
  (`PlaceGhost`, `uniq_body_reborrow` (which works for any `𝔄`), `uniq_restored`). Its length is
  `n` only through the constraint of `ζ`, never `∀ π`.
- **Structured slice refinements.** Their length is the length of the refinement list, but their
  elements may be reborrows.
- **Partial resolution** (step 2, `uniq-partial-resolve`). There
  `uniq_bor_future = prfn_den (lty_rfn lt cur ζm [])`, and its leaves may be blocked.
- **Equalizer targets.** `uπ` in `uniq_ctrl_eqz_fst` is an arbitrary prophecy.

So:
- a `∀ π` justification is not available at these resolutions. The observation-justified model of
  §3 is needed, and it is enough for the model;
- the justification `⟨π, length (wπ π).1 = n⟩` must come from the place layer. Every place that
  closes a unique-borrow body of a slice type (or of a generic `𝔄`) must provide it. The burden
  goes through `uniq_gbody`/`cpd_body`, the closers of `proph_bor.v`, and their callers.

## 5. The uniform constraint

Give *every* unique-borrow variable the constraint

    λ c, sem_pmeta c.1 = syn_pmeta x₀

- `x₀` is the value at the creation of the body, and `pm = syn_pmeta x₀` is the metadata the body
  already fixes (`uniq_persγ`, `rfbytes`).
- `sem_pmeta : 𝔄 → ptr_meta` is the semantic metadata: `PMLen (length _)` for `sliceₛ`, `PMThin`
  otherwise. It is a new definition in `prophecy/syn_type.v`, next to `syn_pmeta`.
- Lemma `sem_pmeta_vπ : sem_pmeta (vπ x π) = syn_pmeta x` (immediate: `vπ` maps lists
  elementwise).
- For a `Sized` type both sides are `PMThin` (`syn_pmeta_sized`). So the obligation is discharged
  by `proph_obs_true` at every sized site; one lemma, `uniq_constr_sized`, covers them all.
- It is only a real obligation for `sliceₛ`: bodies of `&uniq [T]`, of `&uniq Box<[T]>`, and
  slice place roots.
- For a current value (`wπ = vπ x'` with `syn_pmeta x' = pm`), it holds `∀ π` by `sem_pmeta_vπ`.

`uniq_prvar x₀ ξi` does not depend on `x₀` except through a proof-irrelevant inhabitant, so the
constraint cannot be read off the variable. It must be recorded with the variable (the
`proph_constr` fragment) and passed along by the loan layer.

## 6. Implementation plan for (a1)

The counts are from `7468027`. Resolution sites are uses of the resolving and equalizer lemmas of
the uniq and loan layers. Body sites are uses of `uniq_gbody`, `cpd_body`, `uniq_persγ` and
`pbor_body_gen`.

| file | resolution sites | body sites |
|---|---|---|
| `util/proph_bor.v` | 39 | 34 |
| `typing/uniq_cmra.v` | 12 | – |
| `typing/uniq_util.v` | 24 | 123 |
| `typing/ltype.v` | – | 31 |
| `typing/place_puniq.v` | 7 | 15 |
| `typing/uniq_bor.v` | 7 | 3 |
| `typing/place_res_rslv.v` | 6 | – |
| `typing/pcell.v` | 3 | – |
| `typing/slice_uniq.v` | 3 | 1 |
| `typing/place_res.v`, `type.v` | 2 each | – |
| `typing/gmb_uniq.v` | 1 | 5 |
| `typing/pctx_acc.v` | – | 3 |
| `typing/place_res_view.v` | 1 | 2 |
| `typing/place_resolve.v` | 1 | 1 |
| `typing/pptr.v`, `rptr.v` | 1 each | – |
| examples (13 files) | 1–2 each | – |

In total there are about 60 resolution sites outside `proph_bor.v`/`uniq_cmra.v`, and about 150
body sites outside `proph_bor.v`.

### Stage 1: the model (`prophecy/prophecy.v`, `typing/soundness.v`)
- §3 in full: the second ghost map, `proph_constr`, the new `proph_obs`, `proph_modify` skipping
  reserved entries, `Inv`, and the lemmas `proph_intro_constr`, `proph_resolve_constr`,
  `proph_resolve_reserved_constr` and the constrained equalizer.
- `proph_intro` gives `proph_constr ξ (λ _, True)` too. The old resolution lemmas take it as a
  premise.
- Size: about 400 lines. Risk: low.
- Tests: the file builds; `make vos` shows the users. The only users are `uniq_cmra.v` and
  `uniq_util.v:1487–1490` (the `at_thin_ptrₛ` variable `ζ` of `alloc_uniq_body`, unconstrained).

### Stage 2: the uniq camera (`typing/uniq_cmra.v`)
- `uniq_intro` takes a constraint `C` (inhabited by the current value) and returns
  `proph_constr ξ C ∗ ⟨π, C (π ξ)⟩`.
- The controller `.PC[ξ] x vπ` keeps `proph_constr ξ C` in all three states; `C` is a new
  parameter, `.PC[ξ; C]`.
- The resolving lemmas take `⟨π, C (vπ' π)⟩`: `uniq_resolve`, `uniq_preresolve`, the reserved
  variants, the `_guarded` variants, `proph_eqz_reserved`, `proph_ctrl_eqz` and
  `proph_ctrl_eqz_compose`. The last one needs `⟨π, C (s (uπ π))⟩`.
- Size: about 12 lemmas, 150 lines changed. Risk: low.

### Stage 3: the loan layer (`util/proph_bor.v`)
- `proph_loan_intro` takes the constraint. `proph_loan`, `proph_bor_tok` and the bodies carry
  `C`; the cleanest is a section variable or an extra argument of `pbor_body_gen`.
- The lemma families that resolve or produce an equalizer (18 lemmas) take a justification
  `□ (∀ x wπ, P x wπ -∗ ⟨π, C (wπ π)⟩)` (or, for the generalized bodies, the observation is part
  of the payload, see stage 4):
  - `proph_loan_borrow`, `proph_loan_borrow_gen`, `proph_loan_borrow_gen_pc` (the lender gets an
    equalizer or the controller);
  - `proph_ibor_resolve`, `proph_ibor_resolve_share`, `proph_ibor_resolve_reserved`;
  - `proph_bor_tok_share`, `proph_bor_tok_share_gen`, `proph_idx_bor_gen_resolve_share`;
  - `proph_idx_bor_gen_map`, `_map_rsv`, `_map_special`, `_map_special_dead`,
    `_acc_rebody_special_guarded`, `_acc_rebody_special_guarded_dead`;
  - `proph_idx_bor_gen_preresolve_rsv`, `proph_idx_bor_gen_split`,
    `proph_idx_bor_gen_reborrow`.
- The closers that only change the value (`_acc`, `_acc_idx`, `_rebody*`) need nothing more, if
  the justification is part of the payload.
- Size: about 18 lemmas, 400 lines. Risk: medium (the `_map`/`_split`/`_reborrow` proofs are long).

### Stage 4: bodies of unique borrows (`typing/uniq_util.v`)
- `uniq_gbody` and `cpd_body` get the observation
  `⟨π, sem_pmeta (wπ π).1 = pm⟩` (persistent). This makes it the payload's justification for
  stage 3.
- Helper lemmas:
  - `uniq_constr_sized` (any sized `𝔄`: `proph_obs_true`);
  - `uniq_constr_val` (a current value: `sem_pmeta_vπ`);
  - `uniq_constr_ghost` (a `PlaceGhost` leaf: the reborrow's constraint);
  - `uniq_constr_struct` (a structured refinement: the length of the list, the elements being
    sized).
- `alloc_uniq_body`, `uniq_body_reborrow`/`uniq_restored`, `resolve_uniq_body`,
  `uniq_lender_settle`, `uniq_body_transform*`, `uniq_gbody_map_dep`: each closer re-establishes
  the observation with a helper.
- Size: 24 resolution and 123 body sites, about 600 lines changed; most are a destructuring
  pattern gaining one `#Hc` and a closing `iFrame "Hc"` or a helper. Risk: medium–high. This is
  the bulk of the work; do it lemma by lemma, with `.vos` builds.

### Stage 5: the place layer
Grouped by file:
- `typing/ltype.v` (31 body sites): the place bodies (`cpd_own` and the leaf bodies) re-establish
  the observation. The slice places (`SliceLty`, `ArrayLty`, `ConcatLty`, `AsSliceLty`) need the
  length of the refinement list, which the place interpretation fixes.
- `typing/place_puniq.v` (7 + 15): `type_borrow_vplace_uniq` (sized hole: `uniq_constr_sized` for
  the reborrow; the root keeps its observation via `uniq_constr_ghost`), `uniq_restored_settle'`.
- `typing/place_res_rslv.v`, `place_res.v`, `place_res_view.v`, `place_resolve.v`, `pctx_acc.v`
  (about 11 + 6): partial resolution (`vroot_res_uniq_cpd`, `tctx_drop_vplace_uniq`,
  `type_giveup_vplace_uniq_instr`); the final value `prfn_den (lty_rfn …)` gets its observation
  from the place's.
- `typing/gmb_uniq.v` (1 + 5), `typing/pcell.v` (3), `typing/pptr.v`, `typing/rptr.v` (1 each),
  `typing/uniq_bor.v` (7 + 3), `typing/type.v` (2): mostly sized, discharged by
  `uniq_constr_sized`. `typed_pptr_borrow_mut_slice` (`rptr.v`) is a slice case: there the new
  borrow's body is at `PMLen (length xs)`.
- Size: about 35 resolution and 60 body sites, 500 lines. Risk: medium (`ltype.v` slice places).

### Stage 6: the slice rules and the end state (`typing/slice_uniq.v`)
- `type_unsize_uniq_instr`. The fresh variable `ζi` of `uniq_body_transform_dep` has the uniform
  constraint at `pm = PMLen n`, so `⟨π, length (uniq_bor_future b π) = n⟩` holds at once. With
  `array_to_list_set`, the postcondition becomes:

      (λ post '-[a], λ mask π, ∀ b: ~~(uniq_borₛ (sliceₛ 𝔄)),
        uniq_bor_current b = array_to_list (uniq_bor_current a) →
        array_to_list (uniq_bor_future a π) = uniq_bor_future b π →
        post -[b] mask π)

  that is, the final array is the final slice as an array of length `n`, without `parray_set`.
- A general lemma `uniq_bor_future_pmeta`: for a `&uniq T` value `b` in the context,
  `⟨π, sem_pmeta (uniq_bor_future b π) = syn_pmeta (uniq_bor_current b)⟩`. Its slice instance:
  `⟨π, length (uniq_bor_future b π) = length (uniq_bor_current b)⟩`.
- `type_slice_borrow_mut_instr` and `typed_pptr_borrow_mut_slice` keep their statements.

### Stage 7: examples, docs, interface
- Examples: `typing/examples/slice.v` (`elem_mut_type`: the spec without the default) and the 13
  example files with a resolution (`array.v`, `function.v`, `get_first.v`, `get_some_first.v`,
  `new.v`, `pcell_borrows.v`, `place_deep.v`, `place_own.v`, `place_pshr.v`, `place_res.v`,
  `uniq_partial.v`). These should not change, because the rules keep their statements.
- `make clean && make -j8`, `make interface`; add `proph_intro_constr`, `proph_resolve_constr`,
  `sem_pmeta` and `uniq_bor_future_pmeta` to `tools/interface/manifest.txt`.

### Order and size

Do the stages in the order 1 → 2 → 3 → 4 → 5 → 6 → 7. After each stage, run `make vos` to check
the users downstream, and commit. In total this is about 2000 changed lines in about 20 files,
several sessions of work. The risk is mostly in stages 4 and 5 (the slice places and the partial
resolution).

A fallback that limits the risk: the constraint is real only for `sliceₛ`. The stages could first
be done with `C := λ _, True` for every variable (a pure refactoring), and then switch to the
uniform constraint and fix the remaining slice obligations.

## 7. Options

- **(a1)**: the plan above. Full option (a), with observation-justified resolutions. It is sound,
  general (it also gives `uniq_bor_future_pmeta`), and large.
- **(a2)**: option (a) with `∀ π` justifications only, recorded as
  `⌜∀ π, sem_pmeta (wπ π).1 = pm⌝` in `uniq_gbody`. The model is simpler (`Inv` would not need
  the witness argument). It cannot be closed for blocked slice leaves (§4): it would need a proof
  that slice-typed leaves are never blocked as a whole, which `uniq_body_reborrow` (generic in
  `𝔄`) does not give, and the equalizer targets of `uniq_ctrl_eqz_fst` are arbitrary. Not
  recommended.
- **(b)**: normalise the future in the model. `vπ (uniq_borₛ 𝔄)` truncates or pads the final value
  to the metadata of the current one, so the length holds `∀ π` without any observation. This
  changes `syn_type.v` (`vπ`, `ξl`, `syn_indep`) and every user of the `vπ_uniq_bor`/`uniq_prvar`
  observations. The resolution observations would read `uniq_bor_future b π = norm (…)`, which is
  the identity for the sized types.
- **(c)**: keep the `parray_set n (vπ x₀ inhabitant)` default. This is the current choice.

**Why (c), for now (user decision 2026-11-08).**
- The default is harmless as soon as the slice borrow is resolved, which every consumer of `b`
  does (dropping it, or `type_slice_borrow_mut_instr`).
- The example `elem_mut_type` states its spec without it.
- (a1) costs about 2000 lines over the uniq and place layers, which is out of proportion with
  removing one default in one rule.
- (a1) stays available, with this plan, if a client needs the length of the final value of a
  slice borrow that may be leaked.

## 8. Re-check against `memory-model` at `95dfe4a` (2026-11-12)

The plan above was written against `7468027` (2026-11-07). Since then about 240 commits were
merged (GMB, places, `lty_wf`, fat nodes, the unsizing classes, D1/M7, the simplification stages).
What changed for this plan:

- **The rule.** `type_unsize_uniq_instr` is no longer in `typing/slice_uniq.v`. It is the
  `unsize_array_uniq` instance of the generic `type_unsize_uniq_gen_instr` (`typing/unsize_uniq.v`,
  class `UnsizeUniq ty ty' n f g fπ gπ P`, with a second instance `unsize_tail_uniq` for the slice
  tail of a struct). The default is now `gπ (vπ x₀ inhabitant) (uniq_bor_future b π)`; the class
  fields `unsize_setπ_full` (the default does not matter at length `n`) and `unsize_set_P` are
  there only to make the default harmless. The old borrow is resolved by
  `uniq_body_transform_dep` (`typing/uniq_util.v`), which is still built on
  `uniq_gbody_map_dep`/`proph_idx_bor_gen_map`.
- **The loan layer.** The ordinary prophetic borrows of `util/proph_bor.v` (`proph_bor`,
  `proph_ibor*`, `proph_idx_bor`, `proph_loan_borrow`, `proph_bor_tok_share`, …: about 650 lines)
  are no longer used outside that file: every client uses the generalized ones
  (`proph_idx_bor_gen*`). They are deleted (superseded), so the resolution sites of the table of
  §6 in `proph_bor.v` drop from 39 to the generalized lemmas.
- **Users of the generalized borrows** (outside `proph_bor.v`; current counts): `uniq_util.v` 21,
  `ltype.v` 12, `place_puniq.v` 10, `place_res_rslv.v` 4, `place_res_view.v` 4,
  `place_resolve.v` 3, `pctx_acc.v` 1, and the GMB files `lifetime/guarded_bor_proph.v` 12 (the
  `_special` lemmas) and `guarded_bor_proph_tests.v` 4. `uniq_ctrl_eqz_fst` has 6 uses
  (`uniq_util.v`, `gmb_uniq.v`, `place_puniq.v`). The examples use no lemma of these layers (the
  `uniq_resolve` of the examples is the type-level rule of `typing/uniq_bor.v`), so they should not
  change.
- **Prophetic leaves.** `PlaceProph` refinements are now made only by `PlaceGhost` (reborrows),
  `prfn_dummy` (a constant prophecy), `prfn_place` (of a structured refinement) and the
  transformation lemmas (`uniq_gbody_map_dep`, `gmb_uniq.v`: `fp` of the new variable).
- **Metadata of the current value.** The accessors of a unique borrow already require the new
  value to have the metadata of the old one (`⌜syn_pmeta x1 = syn_pmeta x⌝` in
  `uniq_body_acc_lazy` & co., V5b). So the metadata of the current value of a unique borrow never
  changes: it is the metadata of its value at creation.

**Realization of the uniform constraint (§5).** The plan left open how the constraint is "passed
along by the loan layer" (a section variable, an argument of `pbor_body_gen`, or a justification in
the payload). Since the metadata of the current value is fixed (above), the constraint can be read
off the *current value of the controller*: `pc_cstr x v := cell_smeta v = cell_pmeta x`
(`typing/uniq_cmra.v`; `cell_pmeta` is the metadata of the first component of a pair, i.e.
`syn_pmeta` of the value of a unique-borrow cell, `PMThin` for other types). The controller
`.PC[ξ] x vπ` keeps, in its unresolved and reserved states, the fragment
`proph_constr ξ (pc_cstr x)` and the observation `⟨π, pc_cstr x (vπ π)⟩` (`pc_cstr_ok`). Then:
- the resolving lemmas of `uniq_cmra.v` (`uniq_resolve*`, `proph_ctrl_eqz`) keep their statements:
  the justification is the observation of the controller;
- the obligation moves to the places that *change* the controller: `uniq_update`,
  `uniq_rsv_update` (and so the closers of `proph_bor.v`) take `⌜pc_cstr x'' = pc_cstr x⌝` (same
  metadata) and the observation for the new prophecy, as a transfer from the old one; the
  pre-resolutions (`uniq_preresolve*`, `proph_ctrl_eqz_compose`) take the observation for the
  value they resolve to.
This is the "justification is part of the payload" variant of stage 3, with the observation next
to the controller instead of inside the payload: the payloads (`uniq_gbody`, `cpd_body`) and their
~150 destructuring sites do not change; the closers get one premise. It is an implementation choice
inside (a1) (same model, same statements of the rules), not a new design decision.

## 9. Status of the implementation (2026-11-12)

### Stage 1 (merged): the model
`prophecy/prophecy.v`, as §3, with these details:
- a second authoritative camera `prophCUR` (ghost name `proph_cname`; `prophΣ`, `prophPreG` and
  `prophG` extended; `proph_init` allocates it), with the persistent fragment
  `proph_constr ξ P` (agreement: `proph_constr_agree`);
- `proph_obs φπ := ∃ L Cl, ⌜∀ π, π ◁ L → π ⊨ Cl → φπ π⌝ ∗ atoms L ∗ constraint atoms Cl`;
  `proph_constr_obs : proph_constr ξ P ⊢ ⟨π, P (π ξ)⟩`;
- `proph_modify` skips reserved entries; the log satisfaction is that of the resolved entries
  (`resd`);
- the invariant keeps a list of constraints with distinct variables and inhabited constraints and
  `proph_cinv L Cl := … ∧ ∀ π, π ⊨ Cl → π ! L ⊨ Cl` (simpler than the `free L` version of §3: the
  base satisfies *all* constraints; the resolution of `ξ` is justified at `π ! L` for the old log,
  where `π ξ` satisfies the constraint of `ξ`, and the value does not depend on `ξ`);
  `proph_obs_sat` builds the base assignment from the witnesses (no choice axiom;
  `type_soundness` stays closed);
- API: `proph_intro_constr 𝔄i I P w : P w → … ={E}=∗ ∃ i, ⌜i ∉ I⌝ ∗ 1:[PrVar 𝔄i i] ∗
  proph_constr (PrVar 𝔄i i) P`; `proph_intro` gives `proph_constr ξ (λ _, True)`;
  `proph_resolve`, `proph_resolve_toks`, `proph_resolve_reserved(_gen)`, `proph_eqz_token` take
  `proph_constr ξ C -∗ ⟨π, C (vπ π)⟩` (the observation-justified resolution of §3);
- `typing/uniq_cmra.v`: the controller `.PC[ξ] x vπ` carries, in the unresolved and reserved
  states, `pc_cstr_ok ξ x vπ := proph_constr ξ (pc_cstr x) ∗ ⟨π, pc_cstr x (vπ π)⟩`; in this
  stage `pc_cstr x := λ _, True`, so no statement outside `prophecy.v` changes.

### Stage 2 (merged with stages 3–6, see §11; was the `git stash` "constrained-proph stage 2 WIP"): the uniq and loan layers
Done in the stash, each file building, up to `typing/ltype.v`:
- `prophecy/syn_type.v`: `sem_pmeta` (the metadata of a prophetic value), `sem_pmeta_vπ`,
  `sem_kind_pmeta`, `sem_pmeta_sized`, `sem_pmeta_tstruct`;
- `typing/uniq_cmra.v`: the real constraint `pc_cstr x v := cell_smeta v = cell_pmeta x` (§8);
  the resolved state of the controller also keeps the fragment; `pc_upd x vπ x' vπ'`
  (same metadata, and a transfer of the observation) is a premise of `uniq_update` and
  `uniq_rsv_update`; `uniq_preresolve*` and `proph_ctrl_eqz_compose` take the observation for
  their value, and `uniq_preresolve*` give `∀ x', ⌜cell_pmeta x' = cell_pmeta x⌝ -∗ .PC[ξ] x' uπ`;
  `uniq_intro` takes `∀ π, pc_cstr x (vπ π)`; new: `proph_ctrl_cstr`, `proph_ctrl_cstr_agree`,
  `proph_ctrl_timeless`, `pc_upd_refl`, `pc_upd_vπ`, `pc_upd_obs`, `pc_cstr_vπ`, `pc_cstr_eq`,
  `pc_cstr_inj`;
- `util/proph_bor.v`: the ordinary prophetic borrows are deleted (unused, §8), and so are the
  unused `proph_idx_bor_gen_acc`, `_rsv_acc_ext`, `_rsv_acc_idx`, `_split`, `_map_rsv`; every
  closer takes `pc_upd x wπ x1 wπ1`; `proph_loan_borrow_gen(_pc)` take `⟨π, pc_cstr x (wπ π)⟩`;
  `proph_idx_bor_gen_map(_special)(_dead)` take `∀ v, pc_cstr y v → pc_cstr x (fπ v)`, their
  transformation gives `⟨π, pc_cstr y (wζ π)⟩` and their way back the metadata of the old value;
  `proph_idx_bor_gen_preresolve_rsv` gets the observation of the current controller and gives the
  one of `uπ`; `proph_idx_bor_gen_reborrow` takes `∀ x', cell_pmeta (F x') = cell_pmeta x'` and
  gives the metadata of the final value; new `proph_loan_constr`;
- `lifetime/guarded_bor_proph.v` (+ tests), `typing/gmb_uniq.v`: adapted (all their types are
  sized, so the obligations are trivial);
- `typing/uniq_util.v`: `uniq_lender` and `uniq_restored` record the metadata of the value of the
  controller; `uniq_ctrl_eqz_fst` takes `⟨π, sem_pmeta (uπ π) = syn_pmeta c.1⟩`;
  `uniq_gbody_map(_dep)` take `syn_pmeta y.1 = pm'` and give the body at an explicit cell;
  `uniq_body_transform*` require `Sized 𝔄` (the old type; true for every caller) and
  `uniq_body_transform_dep` returns the constraint of the fresh variable,
  `⟨π, sem_pmeta (π (uniq_prvar x' ζi)).1 = syn_pmeta x'⟩` (what stage 6 needs); new
  `uniq_pc_upd`, `uniq_pc_upd_vπ`, `uniq_pc_upd_rfn`, `cell_pmeta_uniq_cell`;
- `typing/ltype.v`: the closers of the place bodies; `cpd_rebody` takes
  `⌜∀ π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⌝`;
- `typing/unsize_uniq.v` (stage 6, written, not compiled yet): `UnsizeUniq` loses its `P`
  parameter and `unsize_set_P`; `unsize_setπ_full`/`unsize_setπ_back` are stated at
  `sem_pmeta y = PMLen n`; the statement of `type_unsize_uniq_gen_instr` becomes
  `fπ (uniq_bor_future a π) = uniq_bor_future b π`, that of `type_unsize_uniq_instr`
  `parray_to_list (uniq_bor_future a π) = uniq_bor_future b π` (no default).

Not done: `typing/pctx_acc.v` (`cpd_rebody_gen` and the access closers) and everything that
depends on it (the place rules, the examples). This is where decision D-CP1 (§10) is needed.

## 10. Decision D-CP1: how the place layer provides the constraint

### The problem
Every change of the controller of a place body needs the observation that the new controller
prophecy has the metadata of the body (`pc_upd`). For a place body, the controller prophecy is the
denotation of the refinement (`(wπ π).1 = prfn_den r π`), so a change of the refinement `r` to
`r'` needs `⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩`. In `ltype.v`
(`cpd_rebody`) this is a premise; `cpd_rebody_gen` (`pctx_acc.v`) is called by the closers of
every access to a place below a unique borrow (`pctx_gcloser`), which already take
`⌜prfn_pmeta r' = prfn_pmeta r⌝` for the new hole.

When does the semantic metadata of a denotation differ from the metadata of the witness
(`prfn_pmeta`)? Only at a prophetic leaf (`PlaceProph x₀ f`) on the tail spine of an unsized
refinement: for `PlaceIn x` it is `syn_pmeta x` (`sem_pmeta_vπ`), for a structured slice the
number of its elements, for a struct with a tail that of the tail, and for a sized type `PMThin`.
The prophetic leaves are made by `prfn_dummy` (a constant: fine), `prfn_place` (inherits), the
transformations (`fp` of a sized type: fine) and `PlaceGhost` (a reborrow): only the reborrow of a
whole unsized subplace (D1 (c), the G5 whole-tail reborrows) makes a leaf whose metadata holds
only as an observation (the constraint of the fresh variable).

### Options
- **(A) Thread the observation through the place layer (the plan of §6, stage 5).** Add
  `⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩` (or the pure `∀ π` version, with an
  observational exception for the whole-unsized reborrows) to `cpd_rebody(_gen)`,
  `pctx_gcloser`, and the closers built on them (`place_res_view.v`, `vplace.v`, `lpath.v`, the
  view closers), with a lemma for `pctx_rfn` (the context keeps the metadata of the hole). Each
  call site proves it: by `sem_pmeta_sized` for a sized hole (most sites), by the length for slice
  operations, and by the constraint of the fresh variable at the whole-unsized reborrows.
  Cost: the closers are called at about 70–100 sites in 15 files (`place_read.v`,
  `place_write.v`, `place_share.v`, `place_puniq.v`, `place_res_*.v`, `pctx_acc.v`, `lpath.v`,
  `vplace.v`, `lty_wf.v`, `place_pshr.v`, `place_deep.v`, `place_memcpy.v`, `place_res.v`, …),
  each a mechanical premise; no rule statement changes. One or two dedicated sessions.
- **(B) Make the metadata of denotations a pure invariant of refinements.** Give `PlaceProph`
  a proof field `∀ π, sem_pmeta (f π) = syn_pmeta x₀`, so that
  `∀ π, sem_pmeta (prfn_den r π) = prfn_pmeta r` holds for every refinement (by induction), and
  the obligation of `cpd_rebody` follows from the existing `prfn_pmeta r' = prfn_pmeta r`: no
  closer changes at all. `PlaceGhost x₀ ζi` then denotes `pm_fix x₀ ((π ζ).1)`, where `pm_fix`
  (defined by a match on the type: the identity except for slices, tails and unsized cells) puts a
  value of other metadata back to `x₀`. For the sized types this is the identity by computation, so
  the examples over sized places do not change. For unsized ghost leaves, `pm_fix x₀ (π ζ).1 =
  (π ζ).1` holds only as an observation (the constraint of `ζ`); the whole-unsized reborrow rules
  (D1 (c), G5) and the unblocking of their leaves must use it, and their examples
  (`uniq_slice_whole.v`, `box_slice_whole.v`, `tstruct_uniq_fat.v`) may see `pm_fix` in
  intermediate goals. About 15 construction sites of `PlaceProph`/`PlaceGhost` plus the uses of the
  denotation of unsized ghost leaves; the risk is in how often the library unfolds the
  denotation of a ghost leaf for a generic type.

Decision (user, 2026-11-12): **(A)**.

### Recommendation
(A). It is the plan, it changes no rule statement and no denotation, and every obligation is
local and mostly discharged by `sem_pmeta_sized`; its cost is volume, not risk. (B) is cheaper but
changes the meaning of the refinements of unsized blocked leaves (a normalisation in the spirit of
option (b) of §7, which was not chosen), and its cost is harder to bound. If (A) is chosen, the
first step is a lemma `pctx_rfn_sem` (the semantic metadata of `pctx_rfn K x ζm q r` depends on
the hole only through its semantic metadata) and the premise in `pctx_gcloser`.

## 11. Outcome (2026-11-12, branch `constrained-proph-2`)

The stage-2 WIP (stash `29d1fb7`) was applied to `memory-model` (`caecd21`), and stages 3–6 were
finished per D-CP1 (A). The only conflict was the union generalization `cpd_unfold_uniq_gen`
(`ltype.v`), whose controller changes to the denotation of the structured refinement: its
`pc_upd` comes from the value `x'` of `Q` given by the payload (`HQ`: the denotation is
`vπ x'`, of the metadata of `x`).

### The observation in the place layer
- The observation is `⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩` (new hole
  refinement `r'`, old `r`). It is a premise of `cpd_rebody` (`ltype.v`), `cpd_rebody_gen`
  (`pctx_acc.v`) and of the closers `pctx_gcloser`, `pctx_vcloser`, `pctx_vfcloser` (right after
  the depth premise). `uniq_pc_upd_rfn` takes it as an observation.
- `pctx_rfn_sem` (`lpath.v`): below a context with well-formed slice steps (`pctx_swf`), the
  semantic metadata of `pctx_rfn K x ζm q r` depends on `r` only through that of its denotation
  (slice steps have the length of their values, struct tails that of their last field, the
  other steps are sized). `pctx_acc_uniq_cpd` and `vroot_acc_uniq_cpd` use it for the
  observation of the enclosing borrow's `cpd_rebody_gen`.
- Helpers (`ltype.v`): `prfn_sem_sized`, `prfn_sem_den`, `prfn_sem_refl`, `prfn_sem_in`, and
  the tactic `solve_prfn_sem`, registered as a `done` hint, so that the spec pattern `[//]`
  proves the observation for sized holes, equal refinements and current values of the same
  metadata. Most call sites (all sized holes, unions included) are `[//]`.
- The conversions of the hole (`vplace_conv`, `place_puniq.v`; `vplace_conv_gen`,
  `place_slice_uniq.v`) give the observation for their new refinement; `vplace_conv_sized` and
  the sized instances prove it by `prfn_sem_sized`, the slice and struct-tail instances by the
  denotation (`lty_rfn_slice_den`, `tstruct_fplace_den`, `lty_rfn_sem_sshape`, new),
  `vplace_conv_tstruct_tail_gen` (local) takes it for its tails.
- The real (observational) cases: the unblocking of a leaf (`unblock_tctx_vplace_deep` & co.:
  the observation of the final value, `proph_eqz_obs_by_share`), and the whole-unsized
  reborrows (`place_puniq.v`, D1 (c)/G5 and the reborrow of a value): the constraint of the
  fresh variable. For it, `uniq_body_reborrow` now also returns
  `⟨π, sem_pmeta (π (uniq_prvar x ζi)).1 = syn_pmeta x⟩`, and the reborrows that create the loan
  directly keep `proph_constr` (`proph_loan_constr`) to build the lender
  (`proph_ctrl_cstr_agree`, `pc_cstr_inj`).
- Pre-resolution (`place_resolve.v`, `place_puniq.v`) and the reserved resolution by sharing
  (`proph_idx_bor_gen_resolve_share_rsv`, `place_res_rslv.v`): the premise that turns the body
  into the body at the resolved value now takes the observation of the current controller and
  gives the one of the new value (here the same denotation).

### Public statement changes (beyond §9)
- `type_unsize_uniq_instr`: the premise of the postcondition was
  `uniq_bor_future a π = parray_set n (vπ (uniq_bor_current a) inhabitant) (uniq_bor_future b π)`;
  it is now `parray_to_list (uniq_bor_future a π) = uniq_bor_future b π`.
- `type_unsize_uniq_gen_instr`: `fπ (uniq_bor_future a π) = uniq_bor_future b π`; `UnsizeUniq`
  has no `P`/`unsize_set_P`; `unsize_setπ_full`/`unsize_setπ_back` are at
  `sem_pmeta y = PMLen n`; `unsize_tail_uniq` follows.
- `uniq_body_reborrow`: an extra conjunct (the constraint of the fresh variable).
- `cpd_rebody`, `cpd_rebody_gen`, `pctx_gcloser`, `pctx_vcloser`, `pctx_vfcloser`,
  `vplace_conv`, `vplace_conv_gen`: the observation (above).
- `proph_idx_bor_gen_resolve_share_rsv`: the observation in its first premise.
- The rule statements of the place layer do not change.

### Deleted (superseded)
The ordinary prophetic borrows of `util/proph_bor.v` (`proph_bor`, `proph_ibor*`,
`proph_idx_bor*` of a one-argument payload, `proph_loan_borrow`, `proph_bor_tok_share`,
`pbor_body`, …) and the unused `proph_idx_bor_gen_acc`, `_rsv_acc_ext`, `_rsv_acc_idx`,
`_split`, `_map_rsv`, as listed in §9.

### Examples
`examples/tstruct_uniq.v` (`len_elem_type`, `set_give_type`): the specs keep their statement
(with `parray_set` of the default, which they state explicitly); the proofs get the old form of
the final value from the new one by a local lemma `tail_array_future`. The other examples are
unchanged.

### Build
Clean full build (`make clean && make -j8`, including iris and stdpp): 1741 s, no `Admitted`.

### Not done
The general lemma `uniq_bor_future_pmeta` of stage 6 (the final value of any `&uniq T` in the
context has the metadata of its current value, as an observation) was not added; nothing uses
it yet. Done in the follow-up below.

### Follow-up (2026-11-13, branch `future-pmeta`)
- `proph_idx_bor_gen_constr` (`util/proph_bor.v`): with `κ` alive, the borrow is opened and
  closed unchanged, and the controller in it gives `proph_constr ξ (pc_cstr x)`.
- `uniq_own_future_pmeta` (`typing/uniq_bor.v`): the ownership of `&uniq{κ} ty` at `b`, with `κ`
  alive, gives `⟨π, sem_pmeta (uniq_bor_future b π) = syn_pmeta (uniq_bor_current b)⟩`
  (`proph_constr_obs` of the constraint).
- `uniq_bor_future_pmeta` (`typing/slice_uniq.v`, for `◁ᵥ`): the typing form, a `tctx_incl` of
  `+[p ◁ᵥ &uniq{κ} ty]` to itself (with `lctx_lft_alive E L κ`) whose transformer adds the
  observation as a hypothesis; its slice instance `uniq_bor_future_len`:
  `length (uniq_bor_future b π) = length (uniq_bor_current b)`.
- Example `len_keep_type` (`examples/slice.v`): `fn len_keep(s: &mut [i32]) -> (usize, &mut [i32])`
  promises `length (^s) = length (*s)` although `s` is returned, not resolved.
- `examples/tstruct_uniq.v` (`len_elem_type`, `set_give_type`): the specs are now in the natural
  form of `type_unsize_uniq_gen_instr`, the head field and
  `parray_to_list (plast (uniq_bor_future a π)) = <[i := …]> (array_to_list (plast xs))`, without
  `parray_set` and its default; `tail_array_future` is deleted (a local `plast_map_pair` splits
  the observation of the rule).
- `array_to_list_set` (`slice_uniq.v`, unused) is deleted. `parray_set` itself stays: it is the
  array update of the place layer (`pctx_set` of `PAsSlice`, the refinements of array places in
  `lpath.v`, the index rules of `place_proj_base.v`/`place_proj.v`), the `g`/`gπ` of the
  `unsize_array_uniq` instance (`UnsizeUniq` needs the way back from a list to an array), and the
  full-length updates `parray_set 3 a (<[i := v]> (array_to_list a))` of the specs of
  `examples/place_proj.v`, `slice_index.v`, `slice_nested.v`, where the base `a` is overwritten
  everywhere (no default). No public spec uses it with a default any more.

