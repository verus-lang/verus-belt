# Joins by continuations typed at several signatures: handover

Branch `joins-p3` (from `main` at `8205c2c2`). Design: `design_docs/joins-p3-design.md`
(§2 mechanism, §2.5 loops) and `design_docs/nll-polonius-gaps.md` (L0, A2, C1, C2, the
eternalization update). Paths are relative to `src/lambda_verus/` unless stated otherwise.

## Status per step

| # | item | status |
|---|---|---|
| 1 | `csig`, `csigs_cctx`, `type_cont_norec_multi`, `type_cont_val_multi`; jump tactic `jump_sig` | done (`typing/cont.v`, `typing/tyapply.v`) |
| 2 | permutation of the local lifetime context (gap A2) | done: `typed_body_llctx_permut` (`typing/programs.v`) |
| 3 | recursive continuations / loops (gap L0) | done: `type_cont_multi` (`typing/cont.v`), Löb over all signatures |
| 4 | lifetime eternalization | done: `llftl_eternalize` (`lifetime/lifetime_full.v`), `type_eternalize` (`typing/programs.v`) |
| 5 | examples | done, with the gaps listed under "Findings" |
| 6 | closing checks | see "Checks" |

Routine decisions taken (design §8): a plain list of signatures (indexed signatures, §2.7,
deferred); lifetimes created by `Newlft` before the `letcont` of a join (D4); the known-flag
branch rule `type_if_dflag_known` added (D5), because the counterpart of `cond_drop_type` needs
it.

### Step 3: why `type_cont` had disappeared (risk R1)

Lambda-rust's recursive `type_cont` was still in `typing/cont.v` at `8d4907c2` (with the same
time-receipt / later-credit machinery in `type_jump` as today, and a complete proof). It was
deleted by the redundancy cleanup `8edcd594` ("delete the unused internal items … by a
reachability check from the interface, the instances, the examples"), because no example used
it, and the squash `cced8f7f` carries that deletion. There was no semantic obstacle: the Löb
proof goes through unchanged with the receipts and credits (the jump's `Skip` steps are before
the call of the continuation, and `wp_rec` gives the later that strips the induction
hypothesis). `type_cont_multi` is that proof over the conjunction of all signatures.

### Step 4: eternalization in `llft`

`llftl_eternalize E κ : @[κ] ={E}=∗ □ (∀ κ', κ' ⊑ κ)`: the token is put into a Leaf invariant
(`guards_alloc` at `NllftG`), which gives the guard `True &&{↑NllftG}&&> @[κ]`, and hence the
inclusion guard from any lifetime. It is proved from the generic Leaf rules only, so it does not
interact with the swelling atoms, the special openings or the model's invariants (which live in
`Nmain`/`NllftO`, outside the guard). The typing rule takes the lifetime at the head of `L`
(count 0), ends its count (`llctx_elt_end`), and adds `lft_intersect_list κl ⊑ₑ κ` to `E`.

## Examples (new files in `typing/examples/`)

Qed times measured with `coq-goals` on a `/tmp` copy with `Time Qed.`; proof lines between
`Proof.` and `Qed.`.

| file | lemma | case | signatures | proof lines | Qed |
|---|---|---|---|---|---|
| joins.v | `mut_or_shr_type` | J1 `&mut a` / `&a` | 2 | 40 | 4.5 s |
| joins_struct.v | `mut_or_shr_fields_type` | J2 `&mut a.0` / `&a.1` | 2 | 65 | 8.3 s |
| joins_struct.v | `mut_whole_or_shr_field_type` | J3 `&mut a` / `&a.0` | 2 | 64 | 9.2 s |
| joins_lft.v | `mut_or_none_type` | J5 a borrow on one path only | 2 | 40 | 4.2 s |
| joins_lft.v | `mut_a_or_b_type` | J6 `if c {&mut a} else {&mut b}; *r += 1` | 2 | 54 | 16.0 s |
| joins_lft.v | `mut_two_lfts_type` | J7 two lifetimes | 2 | 41 | 6.5 s |
| joins_lft.v | `non_lifo_type` | A2 non-LIFO ends (`typed_body_llctx_permut`) | – | 30 | 12.8 s |
| joins_lft.v | `non_lifo_if_type` | A2, opposite end orders on two paths, then a join | 1 | 48 | 36.6 s |
| joins_moved.v | `moved_or_borrowed_type` | J4 moved / borrowed, merged into `MaybeMoved` after the borrow ends | 2, then 1 | 116 | 12.7 s |
| loops.v | `count_up_type` | counter loop on values | 1 | 33 | 1.9 s |
| loops.v | `bump_to_type` | `while *r < n { *r += 1 }` through `&mut` | 1 | 47 | 4.0 s |
| loops.v | `last_count_type` | loop head at two signatures (a local uninitialized on entry, initialized on the back edge) | 2 | 63 | 5.0 s |
| polonius.v | `c2_type` | C2 conditional return of a reborrow (eternalization) | – | 59 | 3.6 s |
| polonius.v | `get_default_type` | C1 `get_default` through a call at a fresh `κ` | – | 71 | 10.4 s |

All specs of J1–J7 and A2 are path-sensitive (e.g. J1: `a` is 5 after the first path and
unchanged after the second). The loop specs are exact (`max 0 n`; the final value of `*r` is
`max (current) n`).

### Counterparts of the `SumAnyLty` / `MaybeMoved` examples

The originals are untouched; the counterparts have the same programs and the same outer specs
(`post ()`; the joined states never appear in the spec).

| original | counterpart | proof lines (orig → new) | Qed (orig → new) | merging type left |
|---|---|---|---|---|
| sum_any.move_join_drop_type | sum_any_p3.move_join_drop_type | 73 → 63 | 1.73 → 1.48 s | inside the drop body |
| sum_any.borrow_join_unblock_type | sum_any_p3.borrow_join_unblock_type | 101 → 64 | 1.84 → 2.68 s | none |
| sum_any.borrow_skip_join_type | sum_any_p3.borrow_skip_join_type | 88 → 49 | 1.28 → 1.47 s | none (no receipt payment) |
| niche_moved.niche_move_drop_type | niche_moved_p3.niche_move_drop_type | 62 → 55 | 1.28 → 1.32 s | inside the drop body |
| sum_any_uniq.join_uniq_type | sum_any_uniq_p3.join_uniq_multi_type | 106 → 65 | 5.07 → 4.0 s | none |
| sum_any_uniq.get_type | sum_any_uniq_p3.get_multi_type | 60 → 47 | 4.0 → 3.1 s | none |
| sum_any_uniq.get_snd_type | sum_any_uniq_p3.get_snd_multi_type | 88 → 57 | 4.8 → 3.7 s | none |
| sum_any_uniq.get_other_type | sum_any_uniq_p3.get_other_multi_type | 90 → 75 | 6.0 → 5.4 s | after the join (the case) |
| sum_any_uniq.own_other_type | sum_any_uniq_p3.own_other_multi_type | 89 → 69 | 4.3 → 4.0 s | after the join (the case) |
| sum_any_uniq.join_skip_uniq_type | sum_any_uniq_p3.join_skip_uniq_multi_type | 88 → 76 | 5.4 → 4.25 s | after the join (the case) |
| maybe_moved.cond_drop_type | maybe_moved_p3.cond_drop_sigs_type | 71 → 76 | 2.87 → 2.93 s | none (`type_if_dflag_known`) |

The table is the state at the end of `joins-p3`; the rows whose merging type is left after the
join or inside the drop body were redone with the known-variant rules, and
`maybe_moved.match_drop_type` got a counterpart, in the follow-up (section "Follow-up" below). `res_view_case.v` has no join (its `SumAnyLty` places are
preconditions, "as left by a join"), so it has no counterpart.

Summary: where the code after the join only unblocks and folds, the counterparts are shorter
(no `SumAnyLty` well-formedness/receipt side conditions, no `…_sumany_elim`) at about the same
Qed time; where the code after the join reads the discriminant (drops, `case`), the
counterparts must convert to `SumAnyLty` inside each signature's body, so they save little.

## Findings

1. **No rule for an enum place at a known variant after a join.** The code after a join that
   reads the discriminant needs either `edt_okf (EOpenEnum ts) (SumLty EL tyl i lt)` (drop of
   an opened enum at a known variant) or a `case` on `GetDiscr` of a `SumLty … i …` place (own
   and unique modes) that types only branch `i`. Today only `OfTy (enum_ty …)` and `SumAnyLty`
   have these rules. With them, `get_other`, `own_other`, `join_skip_uniq`, both drop examples
   and `match_drop_type` would lose their remaining `SumAnyLty`.
2. **`ECond` at a known flag.** `edt_ok_cond` needs `MaybeMoved` with a linked unknown flag;
   an `edt_ok_cond_known` (and flags carrying a known value in `dflags`) would let each
   signature drop only its live branch inside an elaborated drop tree.
3. **Lifetimes in transformer evars.** The transformer evar of a continuation (or of the whole
   body) is created outside `type_newlft`'s `∀ κ`, so it cannot mention `κ`: put
   `typed_body_impl` (with a fixed transformer) after the `Newlft`, or `simpl` away the `κ`
   before `reflexivity`.
4. **`lctx_lft_incl α κ` after `type_eternalize`** is not found by `solve_typing` from
   `α ⊓ static ⊑ₑ κ` (3 manual lines in polonius.v). A `solve_typing` hint for an external
   inclusion whose left side is an intersection would remove this.
5. **`jump_sig`** gives the entry's types and transformer to `type_jump` explicitly (the
   entries of a multi-signature continuation share `k`, and unification with a transformer of
   another type does not work); leftover integers and moved-out values need
   `jump_sig i with apply resolve_tctx_just`.
6. **`Closed` through `pctx_vptr`/`pctx_vexpr`** is not found by type-class search inside
   `type_let`/`type_newlft` (joins_lft.v writes the simplified `vx` instead); a `Closed` hint
   would help.
7. **Matching on a sum value** needs an owned slot (`type_case_vplace_deep` needs a place root),
   as in `get_default_type`.

## Interface (statement diff of `design_docs/interface.md` against `main`)

No existing printed statement changed (only source locations moved). New entries, all new
(none is a weakening or a strengthening of an existing statement):

| entry | file | kind |
|---|---|---|
| `type_cont_norec_multi` | typing/cont.v | new rule |
| `type_cont_multi` | typing/cont.v | new rule (recursive continuations) |
| `type_cont_val_multi` | typing/cont.v | new rule |
| `typed_body_llctx_permut` | typing/programs.v | new rule |
| `type_eternalize` | typing/programs.v | new rule |
| `type_if_dflag_known` | typing/drop_flag.v | new rule |
| `csig`, `csigs_cctx` | typing/cont.v | new definitions used by the statements |

`type_cont_val` (printed) and `type_cont_norec` keep their statements; they are now proved as
the one-signature instances of `type_cont_val_multi` / `type_cont_norec_multi`.
`llftl_eternalize` (lifetime logic) is not printed (the report lists typing rules). 21 example
lemmas have `!assumptions` lines.

## Checks

On `joins-p3` after the examples commit (`main` had not moved since `8205c2c2`):
- `make clean && make -j16`: no error; `make -j16 vos && make -j16 vok`: no error.
- `MINIRUST_SRC=$HOME/minirust make interface`: no warning.
- `make interface-axioms`: 281 theorems, only `functional_extensionality_dep`,
  `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`.
- `tools/unused_items.py`: 0 items; `tools/interface/closure_check.py`: 0 referenced
  definitions without an entry.
- `git grep` for private names and paths: nothing.

## Next steps

- The known-variant rules of findings 1–2, then shrink the counterparts that still use
  `SumAnyLty` after the join, and do `match_drop_type`.
- Indexed signatures (design §2.7) for loop-carried lifetimes and borrows that escape a loop
  through `break` (gaps B3, B4, B5).
- A `solve_typing` hint for the inclusions added by `type_eternalize` (finding 4).

## Follow-up: known variants after a join (branch `p3-followup`)

Branch `p3-followup` from `main` at `ba24d24d` (findings 1, 2, 4 above).

| item | status |
|---|---|
| F1 `case` on a sum place at a known variant | done: `type_case_vplace_sum_deep` (`typing/place_sum_any_deep.v`) |
| F1 drop of an opened enum at a known variant | done: `edt_ok_enum_known`, a new constructor of `edt_okf` (`typing/elaborated_drop.v`) |
| F2 `ECond` at a known flag | done: `edt_okk` with the known flags `Fk`, `edt_ok_cond_known_true`/`_false`, `type_elaborated_drop_known` (`typing/elaborated_drop.v`) |
| F3 `lctx_lft_incl α κ` from `α ⊓ static ⊑ₑ κ` | done: hint `lctx_lft_incl_external_glb` (`typing/lft_contexts.v`, not printed) |
| examples | done, see the table |

### F1

`type_case_vplace_sum_deep`: for `p ◁ₗ pctx_plug K (SumLty EL tyl i lt)` (`PctxNoShr K`,
`PctxVRoot K`: owned, or below unique borrows and boxes, also the whole referent of the innermost
borrow), the case `case: GetDiscr … (pctx_vexpr K p) of el` is typed by branch `i` alone, at the
same context and with the transformer of that branch. Side conditions: the lifetimes of the path
alive (`pctx_lft K`, as for the other case rules) and `discr_rest EL 𝔄l i ∨ lty_forget lt`, the
condition of `sumany_discr` at the one variant (the discriminant is read from the rest of the
bytes of the variant, or with the payload if it owns its bytes, as for niche layouts with a
moved-out payload). No `PctxNoExclBlockedUnderUnion` premise: the place type does not change.
The proof reads the hole without converting it (`wp_get_discr_hole_sum`, the
`wp_get_discr_hole_sumany` of a hole that stays a sum place; at a value of another variant the
node is `False`).

`edt_ok_enum_known`: `discr_rest EL 𝔄l i ∨ lty_forget lt → edt_okf E L Fs (ts +!! i) lt →
edt_okf E L Fs (EOpenEnum ts) (SumLty EL tyl i lt)` (with a default payload `w`, as
`edt_ok_variant`). The tree must be `EOpenEnum` (not `EVariant i`) because the code after a
join is one program for all signatures; each signature uses only its subtree. Proof:
`edrop_enum_known_stmt` (`type_case_vplace_sum_deep`, then `edrop_variant_stmt`).

Not added: the same case rule below shared references or in the view of a resolved borrow
(`type_case_vplace_pshr*`, `type_case_*_res_view*`); no example needs them.

### F2: a conditional drop at a known flag

The code of `ECond f t` is `if: !f then (drop along t) else jump kn`. The judgment of a drop
tree is `edt_okk E L Fs Fk t lt`, with the linked flags of unknown value `Fs : list (val *
dflag_id)` (in the context as `dflags Fs`: `f ◁ᵇ{φ, true} None`) and the unlinked flags of
known value `Fk : list (val * dflag_id * bool)` (in the context as `kflags Fk`: `f ◁ᵇ{φ} b`).
`edt_okf E L Fs` is the notation for `edt_okk E L Fs []` (and `edt_ok E L` for
`edt_okf E L []`), so the rules, constructors and examples written with `edt_okf`/`edt_ok`
keep their form; `Fk` is an implicit argument of the constructors. Two constructors use `Fk`:

- `edt_ok_cond_known_true`: `(f, φ, true) ∈ Fk → edt_okk … t lt → edt_okk … (ECond f t) lt`
  (any place, sized);
- `edt_ok_cond_known_false`: `(f, φ, false) ∈ Fk → edt_okk … (ECond f t) (Moved ty)` (sized).

The rule `type_elaborated_drop_known` has the context
`p ◁ₗown{n} lt +:: dflags Fs h++ kflags Fk h++ T`; after the drop (`kn`, `ku`) the context is
`p ◁ₗown{n} Moved (lty_fold lt) +:: dflags Fs h++ kflags Fk h++ T`: the flags stay as they
are (known flags stay known). `type_elaborated_drop_flags` (statement unchanged) is its
instance at `Fk = []`. The semantic statement of a subtree (`edrop_stmt`, not printed) takes
the flags out of the context through `dflags_in Fs T ∧ kflags_in Fk T`; the proofs of the two
new nodes (`edrop_cond_known_true_stmt`, `edrop_cond_known_false_stmt`) read the flag
(`wp_if_dflag`) and continue with the subtree, or jump to `kn` with the place moved-out.

A single `ECond` at the root of a drop (as in `cond_drop_sigs_type`) can also use
`type_if_dflag_known` directly.

### Examples

The counterparts that converted to `SumAnyLty` after the join now use the known-variant rules;
the original (non-P3) examples are unchanged. Proof lines between `Proof.` and `Qed.`, summed
over the lemma and its helper lemmas (tree, body, case and well-formedness lemmas); Qed times
summed over the same lemmas, measured with `coq-goals` on `/tmp` copies with `Time Qed.` (before
and after on the same machine and library).

| counterpart | helper lemmas | proof lines (before → after) | Qed (before → after) | merging type left |
|---|---|---|---|---|
| sum_any_p3.move_join_drop_type | `tree_ok`, `move_join_drop_body` | 61 → 53 | 1.83 → 1.74 s | none (`edt_ok_enum_known`) |
| niche_moved_p3.niche_move_drop_type | `tree_ok`, `niche_move_drop_body` | 53 → 45 | 1.66 → 1.76 s | none (`edt_ok_enum_known`, the niche read in the moved-out payload) |
| sum_any_uniq_p3.get_other_multi_type | `get_other_case_type` (`ltsb_wf_to` deleted) | 79 → 70 | 8.83 → 7.54 s | none (`type_case_vplace_sum_deep`) |
| sum_any_uniq_p3.own_other_multi_type | `own_other_case_type` (`ltsb_own_wf_to` deleted) | 73 → 62 | 5.13 → 4.60 s | none |
| sum_any_uniq_p3.join_skip_uniq_multi_type | `join_skip_case_type` (`ltsa_wf_to` deleted) | 80 → 74 | 7.35 → 6.28 s | none (no receipt payment) |
| maybe_moved_p3.match_drop_sigs_type (new; original `maybe_moved.match_drop_type`) | `tree2_ok_left`, `tree2_ok_right`, `kj_body_type`, the local tactic `drop_sig` (original also `lts_wf_to`, `lts_nrc`) | 118 (original) → 85 | 4.27 (original) → 4.19 s | none (F2: the flag known at each signature) |

Spec shape: the outer specs are those of the originals (`post ()`, or `∀ x y, post -[x; y]`
etc.); the case lemmas are now one per signature (a variant `i` as argument), with the
transformer of the branch only. The programs lose the conversion steps after the join
(`Seq Skip Skip` in `get_other_multi`, `skips 2 (Seq Skip Skip)` in `join_skip_uniq_multi`).
`join_skip_uniq_multi` no longer pays receipts at the join: there is no enum at any variant
whose receipts the paths must match. `match_drop_sigs_type` has three signatures (`Left` with the box moved out and the flag known
to be `false`; `Left` with the box initialized and the flag known to be `true`; `Right`, the flag
known to be `true`), and no `MaybeMoved`: the flag stays unlinked. Its drop
(`type_elaborated_drop_known`) types only the branch of the variant of each signature
(`edt_ok_enum_known`), at `Left` the conditional drop at the known flag
(`edt_ok_cond_known_false`: the jump past the drop; `edt_ok_cond_known_true`: the drop of the
box). The continuations after the drop have a signature per value of the flag (the flag is
then abandoned). Before F2 the example had two signatures (the box maybe-moved at `Left`, 102
proof lines, Qed 4.42 s).

Summary: with the known-variant rules, no P3 counterpart has an enum at any variant left. The
proofs are 7–15 % shorter and the Qed times about the same (lower for the cases below `&mut`,
which lose a conversion and the branch at the other variant; within 0.1 s for the drops).

F3: `polonius.v` (`c2_type`, `get_default_type`) proves `lctx_lft_incl α κ` after
`type_eternalize` by `solve_typing` (3 lines each before).

### Interface (statement diff against `main` at `96577732`)

| entry | file | kind |
|---|---|---|
| `type_case_vplace_sum_deep` | typing/place_sum_any_deep.v | new rule (F1) |
| `edt_okk` | typing/elaborated_drop.v | new: the inductive of drop trees with the linked flags `Fs` and the known flags `Fk`; its constructors are those of the former inductive `edt_okf`, the new `edt_ok_enum_known` (F1), and the new `edt_ok_cond_known_true`, `edt_ok_cond_known_false` (F2) |
| `edt_okf` | typing/elaborated_drop.v | approved F2 change: from an inductive to the notation `edt_okk E L Fs []`. At `Fk = []` the two known-flag constructors never apply, so it accepts the trees of the former inductive and those of `edt_ok_enum_known` (F1, a weakening of the premise `edt_okf …` of `type_elaborated_drop(_flags)`) |
| `edt_ok` | typing/elaborated_drop.v | text unchanged (`edt_okf E L []`); the same new case `edt_ok_enum_known` |
| `kflags` | typing/elaborated_drop.v | new definition: the unlinked flags of known values in the context |
| `type_elaborated_drop_known` | typing/elaborated_drop.v | new rule (F2) |

No other printed statement changed; `type_elaborated_drop_flags` and `type_elaborated_drop` keep
their statements (`type_elaborated_drop_flags` is now proved as the instance `Fk = []` of
`type_elaborated_drop_known`). `discr_rest` (printed) is used by the new statements. Not
printed (a `solve_typing` hint and proof lemmas): `lctx_lft_incl_external_glb`,
`wp_get_discr_hole_sum`, `edrop_enum_known_stmt`, `kflags_in`, `edrop_cond_known_true_stmt`,
`edrop_cond_known_false_stmt`. One new `!assumptions` line
(`maybe_moved_p3.match_drop_sigs_type`).

### Checks

On `p3-followup` after merging `main` at `96577732`:
- `make clean`, then `make -j16 vos`, `make -j16 vok` and `make -j16`: no error; no `Admitted`.
- `MINIRUST_SRC=$HOME/minirust make interface-axioms`: 295 theorems, only
  `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`.
- `tools/interface/closure_check.py`: 0 referenced definitions without an entry.
