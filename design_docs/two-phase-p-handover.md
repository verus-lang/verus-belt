# Two-phase borrows P: handover

Branch `two-phase-p` (from `main` at `e82c18be`). Design: `design_docs/two-phase-p-design.md`.
Paths are relative to `src/lambda_verus/typing/`.

## Status

| step | content | state |
|---|---|---|
| 1 | P rules and lemmas | done |
| 2 | examples (with `!assumptions` lines), old examples ported to P | done |
| 3 | delete the `RsvBlocked` / `&rsv` family | not started |
| 4 | G5 example `examples/array_move_reassign.v` | not started |
| 5 | closing checks | not started (see the checks run below) |

### Step 1 (`place_raw.v`, new, after `place_puniq.v`)

- `type_reserve_place_instr`: the program `&ᵘ (pctx_vptr K p)` of `type_borrow_place_instr`;
  the result `w ◁ᵥ rptr_ty (syn_kind 𝔅)` at `(pctx_vloc K (syn_bsize 𝔅) x.1, syn_pmeta
  (pctx_get K x.1))`; the place unchanged. Premises: `pctx_uniq_bor_ok K`,
  `¬ lty_snode lt`, `lctx_lft_alive E L (pctx_lft K)`. The proof is an access
  (`vroot_bacc_gen`) closed at the same hole; the pointer validity comes from the pointer cells
  (`pctx_vbptrs_rptr_valid`, with the new `pctx_ptrs_uend_pm_valid`).
- `type_activate_place_instr`: the statement of the design (§4.1). The proof is
  `borrow_place_wp` with the pointer expression `w`.
- `place_puniq.v`: `borrow_wp E L p K α ty b e P` takes a predicate `P` on the value of the
  place, and the borrow case lemmas take `pctx_bevalP K p b e n P` (`pctx_beval` at the size
  `n`, for the values that satisfy `P`; `pctx_bevalP_of` from `pctx_beval`). The existing
  rules use `P := λ _, True`; the activation uses `P := (= x₀)`, with the equation from the
  observation (`proph_obs_sat`). No printed statement changed.
- `tctx_shr_to_rptr`: a shared reference is a raw pointer to its referent.

### Step 2 (`examples/two_phase.v`, rewritten; `examples/whole_referent.v`)

| example | Rust | design case |
|---|---|---|
| `rsv_read` | `v.push(v.len())`, `v: &mut i32` | D1/t02 (port) |
| `rsv_share_write` | reserved place shared and read, then written | port |
| `rsv_set_snd` | `v.push(v.len())` for a field of a box | D1 (port) |
| `d2_box` | `let r = &*v; v.push(r.len())`, `v: Box<i32>` | t01 (D2) |
| `d2_uniq` | `let r = &*s; s.push(r.len())`, `s: &mut i32` | t09 |
| `rsv_struct` | `let r = &x.0; x.set({ x.1 = 3; r.len() })` | t03 + t30 (sibling written in phase 1) |
| `rsv_in_shared` | `let r = &*x; x.0.push(r.1)` | t08 |
| `rsv_shr_uniq` | `let r = &m; m.push(r.len())`, `m: &mut i32` in a box | t33 |
| `rsv_slice` | `s.swap(0, s.len() - 1)`, `s: &mut [i32]` | t36 |
| `whole_referent.rsv_give` | `s` given up while the activated borrow lives | port |

The manifest has an `!assumptions` line for each and `check` lines for the three new rules
(section "Two-phase borrows", before the old rules).

## Interface diff (interface.md vs `main`)

| item | change |
|---|---|
| `type_reserve_place_instr` | new |
| `type_activate_place_instr` | new |
| `tctx_shr_to_rptr` | new |
| two-phase example descriptions | the examples are now P examples |

No existing printed statement changed. The `RsvBlocked` family is still printed (step 3).

## Findings

1. **The reservation of a projection inside a shared leaf (P3 of the design) needs no new
   rule** (accepted for the branch: the reservation of a projection is `type_share_proj_instr`
   at the leaf's own lifetime and `tctx_shr_to_rptr`). `type_share_proj_instr` at the leaf's own lifetime `β` (`lty_sleaf_shrblk_ofty`, the
   place unchanged) followed by `tctx_shr_to_rptr` gives the raw pointer to the projection
   (`rsv_in_shared`). After `†β` the struct is unfolded and the field activated by
   `type_activate_place_instr`. The program is `Skip;; &ˢ (projection)` instead of
   `&ᵘ (projection)` (the number of steps does not matter). There is no separate
   `type_reserve_proj_instr`; the activation of `type_borrow_proj_instr` at a given pointer
   (runtime indices, t41/t42) is not done (it also needs gap F1).
2. **`¬ lty_snode lt`** is a premise of `type_reserve_place_instr`: the access needs a hole
   that is not a slice node (`pctx_hnsl`), which `pctx_uniq_bor_ok K` gives only for sized or
   whole-referent holes.
3. **Transformers must not mention lifetimes created inside the body.** The reservation's
   result uses `syn_bsize 𝔅` rather than `lty_size lt`: with `lt` containing a lifetime `β`
   created by `Newlft`, the body's transformer evar (created before `β`) cannot be
   instantiated. The same holds for `type_share_proj_instr` at a hole that mentions `β`;
   `rsv_in_shared` restates its transformer with `typed_instr_tr_eq`.
4. **`rsv_give` changed meaning.** Under P nothing is borrowed before the activation, so `s`
   cannot be given up between the reservation and the activation (the activation needs the
   place). The port gives `s` up after the activation, while the borrow lives.
5. **t33** (`rsv_shr_uniq`, the referent of a shared `&mut`) follows the route of finding 1:
   `type_share_proj_instr` at `[PjDeref]` through the shared leaf of `m` at its lifetime
   (`PShr β (PUniq κ PHole)`, restated with `typed_instr_tr_eq` by finding 3),
   `tctx_shr_to_rptr`, and after `†β` the unfold of `m` (`type_unfold_oplace_uniq_instr`) and
   the activation at `POwn PTR_SIZE (PUniq κ PHole)`. The read `**r` in phase 1 is
   `type_read_proj_instr` through the same shared leaf. No new rule.

## Checks at this checkpoint

- `make -j16`: clean (a full build after each step).
- `make interface` (with `MINIRUST_SRC`): no warnings; `make interface-axioms`: only
  `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`
  (286 checked theorems).
- `tools/interface/closure_check.py`: 0 missing.
- `tools/unused_items.py`: 1 item, `unblock_tctx_oplace_rsv_deep` (place_two_phase.v), used only
  by the old `rsv_set_snd`; it goes away with step 3.
- No private paths or names in the tracked files.
- Not run yet: `make clean && make -j16`, `make vos && make vok`, the merge of `main`.

## Next steps

- Step 3: delete `reserved_uniq.v`, `place_two_phase.v`, the `RsvBlocked` constructor,
  `PatRsvBlocked`, `rsv_lview`, `rsv_bleaf`, `lty_not_rsv` / `lty_nrsv` premises and their
  cases (about 30 files, the `lty_ind'` binder at every use), and the manifest lines of the
  old two-phase section, `lty_rleaf_rsvblk`, `lty_sleaf_rsvblk`, `lty_not_rsv`. The examples
  no longer use them (`grep -rn "RsvBlocked\|&rsv\|two_phase_borrow" examples/` is empty).
- Step 4: the G5 example.
- Step 5: the closing checks of the task.
