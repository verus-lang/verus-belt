# `OpenedLty` for VerusBelt, guard-based counting permissions for lifetimes, and `Send` for `local_inv_ty` (plan)

Design pass, 2026-11-12. VerusBelt read at branch `share-place-sok`, HEAD `8bc9d08` (read only;
another agent works there). **No code was changed in the repository.** Scratch Coq files are
in `/tmp/olty` (built against the repository's `.vo`s), the downloaded Leaf sources in
`/tmp/leafdl`.

User request: "Make a design plan for implementing OpenedLty in verus-belt based on
RefinedRust's strategy. This plan should include solving the Send local_inv_ty problem. …
it will need a guard-based formulation of counting permissions … the lifetime context will
have `open_count(κ, n)` where `n` counts the number of associated tokens `open(κ)` where
`open(κ) &&{...}&&> @[κ]`."

User facts taken as given: the number of `Skip`s is irrelevant; slices have `Sized`
elements; standard axioms are fine; superseded code is deleted eagerly.

Tags: **(checked)** = verified in this pass, by reading the proof or by a scratch Coq file;
**(expected)** = believed from reading definitions and statements, to be confirmed at the
start of the stage that relies on it.

References without a directory:
- VerusBelt: `src/lambda_verus/typing/…` (`typing/…`), `src/lambda_verus/lifetime/…`,
  `src/guarding/…`, `design_docs/…`.
- RefinedRust (RR): `refinedrust-artifact/src/the_artifact/refinedrust/theories/rust_typing/…`.
- Leaf: `https://github.com/secure-foundations/leaf/blob/main/src/examples/counting.v`
  (`/tmp/leafdl/counting.v`).
- Thesis: T. Hance, PhD thesis (`hance_thesis.pdf`), §4.5.4 "Using &&> to construct
  read-write permissions", pp. 86–87; the guard rules are in Fig. 4.7 (p. 85) and the storage
  protocols in §4.5.5 (pp. 88–90, Fig. 4.9).
- RR review: `verus-belt-notes/refinedrust-opened-ltype.md` ("review §n").

---

## Implementation status (branch `opened-lty`)

Updated by the implementing agent. The branch is merged into `memory-model` only after
stages A, B and C′ are all done.

### Stage A: counting in the lifetime context — DONE (clean full build, no Admitted); commits 9c5d661, a388e5d; `lcnt_ctx` as a separate premise (deviation 2, user decision 2026-11-14): commits 375e92e (code) and the following docs/interface commit, clean `make -j8` 1864 s, interface.md regenerated (the `lft_ctx` entry replaced by `lcnt_ctx`, statements show `llft_ctx`/`llft_ctx -∗ lcnt_ctx`, axioms unchanged); clean `make -j8` 1866 s (was ~1875 s); axioms unchanged (interface.md table); interface.md regenerated with a new section "Lifetime contexts and counting permissions"

Files:
- `src/guarding/lib/counting.v` (new): Leaf's counting protocol `Co` lifted pointwise to a
  keyed protocol `KP K` (a wrapper of `gmap K Co`, equivalence up to `Refs 0` entries),
  storage monoid `gmultiset K`, interpretation `multiplicity k (sp_interp p) = co_interp
  (kp_get p k)`. Laws (all proved): `cnt_alloc`, `cnt_issue` (`⊣⊢`), `cnt_deposit`,
  `cnt_withdraw`, `cnt_ref_guard`, `cnt_counter_guard`, timeless/persistent instances.
  O1 (a) as planned; the expected ~250-line mixin was ~270 lines and had no surprises.
- `src/lambda_verus/typing/lft_count.v` (new): `lkey`, `lcntGS` (class with the global
  gname `lcnt_name`), `lcnt_R`, `lcnt_ctx`, `open_count`, `open_tok`, `open_toks`,
  `lft_open` (the stage-A bundle `lft_ctx := llft_ctx ∗ lcnt_ctx` was removed again on
  2026-11-14, see deviation 2); laws `open_count_issue`,
  `open_count_deposit`, `open_count_withdraw`, `open_tok_guard`, `open_count_guard`,
  `lcnt_R_guard`, `lft_open_dead`, `lft_open_dead_later` (the key lemma of the nested plan,
  proved directly, without `uniq_util.v`), `lcnt_alloc`.
- `typing/lft_contexts.v`: `llctx_elt := lkey * nat`, notations `κ ⊑ₗ{n} κl` and
  `κ ⊑ₗ κl` (count 0); `llctx_elt_interp x := ⌜∃ κ0, x.1.1 = ⊓x.1.2 ⊓ κ0⌝ ∗ open_count x.1
  x.2` (still `Timeless`, as is `llctx_interp`, per O2); `llctx_elt_new`, `llctx_elt_end`;
  `lctx_lft_incl_local(')` and `lctx_lft_alive_local` for any count;
  `lctx_lft_alive_count` with constructors `_static`, `_intersect`, `_local`, `_incl`;
  `llctx_release` (inductive) and `llctx_release_sound`; a test `lctx_count_test`.
- `typing/programs.v`: `typed_ctx_instr E L I T e L' I' T' tr`; `typed_inv_instr` is a
  notation for it with `L' = L` (O4 (a)); `type_let(')_with_inv`, `type_seq_with_inv` take
  `L'`; `type_newlft`/`type_endlft` keep their statements (proofs via
  `llctx_elt_new`/`llctx_elt_end`).
- `typing/ghost.v`: `typed_inv_instr_ghost_op` generalized and renamed
  `typed_ctx_instr_ghost_op` (with `L'`).
- `typing/type.v`: `typeG` gets `type_lcntGS :: lcntGS Σ`; `soundness.v`: `typePreG` gets
  `lcntGpreS`, `typeΣ` gets `lcntΣ`, `lcnt_alloc` at adequacy.
- `function.v`, `spawn.v`, `inv_context.v`: the callee's `ϝ` element is deposited/withdrawn;
  the `lctx_ictx_alive_*` guard lemmas take `lcnt_ctx`.

Deviations and consequences found while implementing:
1. **`lctx_lft_alive` needs `lcnt_ctx` (consequence of O2).** Under O2 the protocol's
   persistent part is not in `llctx_interp`, so the counter alone cannot guard the deposited
   token: the guard needs the storage invariant. The plan's claim "`lctx_lft_alive` keeps its
   definition" (§1.4) was made for O2 (a) and does not hold. New definition:
   `lctx_lft_alive E L κ := ⊢ lcnt_ctx -∗ llctx_interp L -∗ elctx_interp E -∗ (llctx_interp L
   &&{↑NllftG}&&> @[κ])`. All semantic call sites pass the context (`with "LFT L E"`).
   `lctx_lft_alive_get_guards` and the three `lctx_ictx_alive_*_guards` lemmas get an
   `lcnt_ctx` premise.
2. **How `lcnt_ctx` is threaded (user decision 2026-11-14: a separate premise).** First
   implemented as a bundle `lft_ctx := llft_ctx ∗ lcnt_ctx` in the position of `llft_ctx`
   (with two `FromAssumption` instances), commit a388e5d. Undone in commit 375e92e:
   `lft_ctx` and its instances are deleted, and `lcnt_ctx` is a separate curried premise,
   placed right after `llft_ctx`, threaded like `proph_ctx`/`uniq_ctx`/`time_ctx`.
   **Rule (which statements take it):** every judgment or lemma over a lifetime context,
   i.e. whose statement has the premise `elctx_interp E`, takes `llft_ctx -∗ lcnt_ctx -∗ …`;
   every other semantic lemma (no `E`/`L`: borrows, place accessors, `ty_share`,
   `SendUpd`, `pctx_acc_stmt`, `vplace_conv`, …) takes `llft_ctx` only, exactly as before
   stage A (none of them needs `lcnt_ctx`). The counting lemmas take what they use.
   New shapes of the definitions (the rest of each definition is unchanged):
   - `typed_body`, `typed_instr`, `typed_ctx_instr` (so `typed_inv_instr`, `typed_val`):
     `∀tid …, llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗ …`;
   - `unblock_tctx`: `∀G tid xl, Timeless G → llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗
     uniq_ctx -∗ elctx_interp E -∗ …`;
   - `tctx_incl`: `… llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗ …`;
   - `cctx_incl`: `∀tid iκs postπ, llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗
     elctx_interp E -∗ …`;
   - `resolve`, `resolve_keep` (so `resolvel`, `resolve'`), `resolve_tctx`,
     `resolve_unblock_tctx`, `lty_sresolve`, `lty_fresolve` (so `lty_resolve`), `lty_srslv`,
     `lty_frslv`, the fields of the records `lty_res` and `vroot_res`:
     `… llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗ …`;
   - lemmas of the same kind: `type_type`, `typed_ctx_instr_ghost_op`/`typed_instr_ghost_op`
     (premise), `typed_atomic_ghost_op` (premise), `type_call_iris(')`,
     `res_leaf_uniq_to_shr`, `resolve_uniq_body`, `uniq_res_leaf`, `uniq_nval_res_leaf`,
     `uniq_res_cpd`, `uniq_nval_res_cpd`, `lty_wold_resolve`, `oplace_resolve_steps`,
     `oplace_rslv_steps` and the fields lemmas of `place_resolve.v`/`place_puniq.v`/
     `place_res_rslv.v`;
   - counting: `llctx_elt_new : llft_ctx -∗ lcnt_ctx ={E}=∗ …`, `llctx_elt_end : lcnt_ctx -∗ …`,
     `lctx_equalize_lft : llft_ctx -∗ lcnt_ctx -∗ …` (was `llft_ctx -∗` before stage A);
     `lctx_lft_alive`, `lctx_lft_alive_count`, `lctx_lft_alive_get_guards` and the
     `lctx_ictx_alive_*_guards` lemmas take `lcnt_ctx` only (unchanged from stage A).
   No other statement changed. The place judgments (`place_*` rules) are stated with
   `typed_instr`/`tctx_incl`/… and change only through these definitions. Proofs: the
   intro patterns and applications of these judgments got `#LCNT`/`LCNT` after `LFT`
   (or one more `_`, `[]`, `[$]`, `f_equiv`), by script (≈430 sites); uses of a
   `lctx_lft_alive` hypothesis pass `"LCNT L E"`.
3. `llctx_interp_make_guarded` is unchanged (statement and proof): with O2, `llctx_interp`
   is still timeless.
4. `lctx_lft_alive_count` is stated as `⊢ lcnt_ctx -∗ elctx_interp E -∗ llctx_interp L -∗
   llctx_interp L' ∗ lft_open κ κl`; the local constructor takes the output as an equation
   `L' = <[i := κ ⊑ₗ{S m} κs]> L1` (so derivations can compute it). No automation for it
   yet (stage B adds what its rules need).
5. `type_call` & co.: the premise `Forall (lctx_lft_alive E L) L.*1` and `elctx_sat (map …
   L.*1 ++ E)` become `L.*1.*1` (the element now carries a count).

Unchanged statements (as planned): `type_newlft`, `type_endlft`, `llctx_interp_make_guarded`,
`lctx_lft_incl` and its lemmas, `elctx_sat`, every place rule, every example (the
`κ ⊑ₗ κl` surface notation means count 0).

Re-check against the current code (adb32a5, after byte prophecies P2′): the stage-A claims
of §1 hold, except the `lctx_lft_alive` claim (deviation 1). §1.2's mention of
`proph_idx_bor_gen_acc` (proph_bor.v:771) is obsolete: that accessor was deleted
(constrained-prophecies.md §11); stage A does not use it. The re-check of the stage-C′
claims against P2′ (byte state in `uniq_gbody`/`cpd_body`, `ltype_bown`, `pbrel`,
`cpd_rebody`, `lty_rok` closers, `prfn_mobs`, `prfn_bdep`) is still to do, at the start
of stage C′ (see the status note in `opened-lty-nested-plan.md`).

### Stage B0: later-tolerant inclusions in the lifetime logic (O14 (a), user decision 2026-11-14) — DONE; commit 898a33f

Clean build (`make -j8`, 1570 s wall after the change of `lifetime_full.v`), no Admitted, axioms unchanged.

- Only `lifetime/lifetime_full.v` changed (plus a test in `lifetime_special_tests.v`); the
  files of `lifetime_internals/` did not need to change: they only see the pure outlives set.
  (The estimate was 300–600 lines; the change is ~150 lines.)
- Model: the body of the `NllftO` invariant (in `llft_ctx`, sealed) is now
  `∃ outlives, £1 ∗ Delayed d_name None ∗ Outlives o_name outlives ∗ ∃ m, £ m ∗ ∀ o, ⌜o ∈
  outlives⌝ -∗ (llft_alive_def' o.1 &&{↑NllftG; m}&&> Alive llft_name o.2)`: one pool of `m`
  credits and one later count `m` for all entries (weakened by `lguards_weaken_later` when an
  entry with more laters is added). `augment_outlives` takes an inclusion with `n` laters and
  `£ n` (the pool becomes `m + n`). The end procedure spends the pool only in the refuted
  branch (`llftl_incl_dead_implies_dead_unswell_later`, which opens the chained guard with
  `guards_open_later` and `lc_fupd_add_laterN`).
- New (public): `llftl_bor_idx_acc_guarded_later E G κ idx P n : Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ &{κ, idx} P -∗ idx_bor_tok idx -∗ (G &&{↑NllftG; n}&&> @[κ]) -∗ £ n -∗ G ={E}=∗
  ▷ P ∗ (▷ P ={↑Nllft}=∗ idx_bor_tok idx ∗ G)`; the close needs no credits.
  `llftl_bor_idx_acc_later` (the "idx_bor variant"): the same with `@[κ']` and
  `@[κ'] &&{↑NllftG; n}&&> @[κ]` (instance `G := @[κ']`).
  `llftl_incl_dead_implies_dead_unswell_later` (hidden, like its laterless version).
  Local helpers generalized with `n`: `llftl_idx_acc_fwd_later`,
  `llftl_bor_idx_acc_maybe_swell_later`, `llftl_guarded_tok_to_tmp_later` (the laterless
  versions are derived with `£ 0`); `llftl_idx_acc_back_at_same_idx` takes only the slice.
- Every existing lifetime-logic statement is unchanged.
- Test: `test_idx_acc_guarded_later` (lifetime_special_tests.v): open an indexed borrow
  through a guard with 2 laters, close, end the lifetime, inherit.

### Stage B: `Send` for `local_inv_ty` — DONE (on top of B0); commit 818e9f5 (code) and the following interface commit; clean `make clean && make -j8` 1896 s (31:36), no Admitted, axioms unchanged (interface.md table); interface.md regenerated (local invariants, atomic invariants, `spawn_type`, the `SendUpd` group and class description removed, `local_inv_ty_send` in the `Send` group)

Implemented as planned in §3 with the O14 (a) sharing predicate. Statement changes:
- `local_invₛ ℭ` values are `(N, c)` (O10; syn_type.v: the interpretations, `vπ`,
  `syn_abstract`, the inhabitants).
- `local_inv_ty`: ownership `local_inv_contents ty pred c tid := ∃ x' d' g', ⧖(S d' `max` g') ∗
  ty_gho_own x' d' g' tid ∗ ⌜pred (syn_abstract x') c⌝` (new definition); `ty_shr κ (N, c) d g
  tid := ∃ κ0 i γ, (@[κ] &&{↑NllftG; g}&&> @[κ0]) ∗ &{κ0, i} (local_inv_contents …) ∗ cna_inv γ
  tid N (idx_bor_tok i) ∗ (@[κ0] &&{↑NllftG}&&> ▷ cna_active γ)`; `ty_share` takes no steps.
- `local_closer_ty κ κl ty pred` (new parameter `κl`): ownership `local_closer_own` = `∃ i,
  (▷ contents ={↑Nllft}=∗ idx_bor_tok i ∗ open_toks κl) ∗ cna_closer κ tid N (idx_bor_tok i)`.
- `local_inv_ty_send : Send ty → Send (local_inv_ty ty pred)` (a `Global Instance`; replaces
  `local_inv_ty_send_upd`).
- `typed_local_inv_alloc`: spec `pred (syn_abstract v) c ∧ post -[(N, c)] mask π` (was
  `∀ γ, post -[(N, γ, c)]`).
- `typed_local_inv_destroy`: no `lctx_ictx_alive` premise; spec over `(N, c)`.
- `typed_local_inv_open … E L L' Il ϝ 𝛼 κ κl : lctx_lft_alive_count E L κ κl L' →
  typed_ctx_instr E L (InvCtx Il ϝ 𝛼) +[p ◁ᵥ &shr{κ} (local_inv_ty ty pred)] GhostOp L'
  (InvCtx (InvCtx_open κ :: Il) ϝ 𝛼) (λ v, +[v ◁ᵥ tracked_ty ty; v ◁ᵥ local_closer_ty κ κl ty
  pred]) (λ post '-[(_, (N, c))], λ mask π, ↑N ⊆ mask ∧ ∀ v, pred (syn_abstract v) c → post
  -[v; (N, c)] (mask ∖ ↑N) π)` (was: `lctx_lft_alive E L κ`, `lctx_ictx_alive`, `L` unchanged,
  `∀ v γ'`). The open pays `£(g+2)` (non-atomic invariant), `£g` (borrow, B0) and `£1`
  (contents) from the time receipt of the `&shr` value.
- `typed_local_inv_close … κ κl : llctx_release L κl L' → typed_ctx_instr E L (InvCtx
  (InvCtx_open κ :: Il) ϝ 𝛼) +[p1 ◁ᵥ tracked_ty ty; p2 ◁ᵥ local_closer_ty κ κl ty pred] GhostOp
  L' (InvCtx Il ϝ 𝛼) (λ _, +[]) (λ post '-[v; (N, c)], …)`.
- O13: `atomic_inv_ty`/`atomic_closer_ty` case on `classic (Send ty)`;
  `atomic_inv_ty_send`/`atomic_inv_ty_sync` take `Send ty`; `typed_atomic_inv_alloc`,
  `typed_atomic_inv_open`, `typed_atomic_inv_close`, `typed_atomic_inv_destroy` lose their
  `lctx_ictx_alive` premises (confirmed: `change_tid_in/out` are rewrites; they take only
  `£(d+1)`, `⧖(d+1)` and the contents).
- `spawn_type`: `Send fty`, `Send retty` (the two `send_upd_change_tid` steps are rewrites).
- `uniq_ctx := inv uniqN uniq_inv` (the guard of `cna_lifetimes atomic_pool_name ∅`, which
  only `SendUpd` used, is deleted, with `SendN` and `uniq_ctx_get_cna_lifetimes_inv`).
- New automation (lft_contexts.v): `lctx_lft_alive_count_nil`, `_cons`, `_local'` (looks the
  element up in `L` first, to know its parents), `llctx_lookup_here/there`, tactics
  `solve_lctx_lft_alive_count`, `solve_llctx_release` (hints in `lrust_typing`, so
  `solve_typing` solves both premises and computes `L'`).

Deleted: `SendUpd`, `ListSendUpd`, `send_upd_change_tid`, `send_upd_equiv`,
`send_send_upd`, the 14 `SendUpd` instances (struct 5, slice_ty 2, sum, fixpoint, mod_ty, own,
pcell, pptr, tracked), `local_inv_ty_send_upd`, the two `SendUpd` tests, the `dg_tok`
utility of local_inv.v.

Example `typing/examples/local_inv.v`: `open_close_type` (open through `&shr{κ}
(local_inv_ty ty pred)` with `L = [κ ⊑ₗ [ϝ]; ϝ ⊑ₗ []]`, close, `Endlft` of `κ`, return; the
spec is `↑N ⊆ mask ∧ post tt mask π`), and `spawn_local_inv_type` (`spawn_type` at a
`local_inv_ty` argument, whose `Send` is found by type classes).

Deviations: (1) in the example, the `κl` of the close is given explicitly
(`@typed_local_inv_close … κ [(κ, [ϝ]); (ϝ, [])]`): it is determined by the extraction of
the closer from the context, which `tyapply` solves after the instruction premise; (2) the
body unfolds `GhostOp` before `simpl_subst` (which cannot reflect the opaque `GhostOp`);
(3) the lifetime-logic internals were not touched (B0).


Re-check of the stage-B claims (§3, §4 stage B) against `opened-lty` d30727b (after P2′ and
stage A), before any edit:

Hold:
- `local_inv_ty`/`local_closer_ty` are used only in `typing/local_inv.v` (and a comment in
  `type.v`); `local_invₛ` is at syn_type.v:25, 109, 147, 179, 210, 254, 268, 471, 540, 621;
  its `ξl` is `[]` (syn_type.v:540), so `ty_shr_guard_proph` is trivial (**checked**).
- `llftl_bor_idx` (lifetime_full.v:956), `llftl_bor_idx_acc_guarded` (:2007),
  `llftl_borrow_shared` (:865), `cna_alloc` / `cna_inv_acc_with_lifetime_guard` /
  `cna_close` (util/cancellable.v:63, 69, 93) have the signatures §3 assumes; the active
  guard of `cna_inv_acc_with_lifetime_guard` may have laters (`@[κ] &&{↑NllftG; d}&&>
  cna_active γ`, paid by `£(d+1)`), the lifetime guard `G &&{↑NllftG}&&> @[κ]` may not.
- `lft_open κ κl = open_toks κl ∗ □ (open_toks κl &&{↑NllftG}&&> @[κ])` (lft_count.v:49):
  a laterless guard of the *outer* lifetime, as §3.4 assumes.
- Today's `typed_local_inv_open` does not use `lctx_ictx_alive`; `typed_local_inv_destroy`
  uses it only for `cna_destroy`, which the new model does not need.
- Every `SendUpd` instance has a `Send` twin. Actual list (the plan's counts were off): struct.v 5
  (`fields_cons`, `fields_nil`, `fields`, `struct_of`, `struct`), slice_ty.v 2 (`array`,
  `slice`), sum.v 1 (`enum`), fixpoint.v, mod_ty.v, own.v, pcell.v (`cell_points_to`),
  pptr.v (`points_to`), tracked.v 1 each; local_inv.v 1; ref_send_sync_tests.v 2 goals; and
  comments in syn_type.v:1586 and type.v.
- O13 (atomic invariants) is confirmed by reading: with `Send`, `change_tid_in/out` become
  rewrites (case on `classic (Send ty)`), which need no credits, guards or `cna_lifetimes`.
  So `lctx_ictx_alive` can go from `typed_atomic_inv_alloc` and `typed_atomic_inv_close` (its
  only use there is `change_tid_in`). The `lctx_ictx_alive` premises of
  `typed_atomic_inv_open` and `typed_atomic_inv_destroy` are already unused today, so they can
  go too. `spawn_type`'s two `send_upd_change_tid` uses become `send_change_tid` rewrites.

Fails — the sharing predicate of §3.1 is not lifetime-monotone:
- Since the guard-based inclusions, `ty_shr_lft_mono` (type.v:451) takes an inclusion *with
  laters*, `(@[κ'] &&{↑NllftG; n}&&> @[κ]) -∗ ty_shr κ x d g tid -∗ ty_shr κ' x d (g+n) tid`,
  and nonzero `n` occurs (protocol.v:268–273 shares at `κ` through a guard with `S d + 1`
  laters; `uniq_bor`'s sharing predicate is designed to absorb such laters into `g`).
- §3.1's `ty_shr κ := ∃ i γ, &{κ,i} C ∗ cna_inv γ tid N (idx_bor_tok i) ∗ (@[κ] &&> cna_active γ)`
  proves it with `llftl_idx_shorten` (lifetime_full.v:971), which needs a *laterless*
  `κ' ⊑ κ`. With laters, the best the predicate can record is `∃ κ0, (@[κ] &&{↑NllftG; g}&&>
  @[κ0]) ∗ &{κ0,i} C ∗ …`.
- The open then has `open_toks κl &&{↑NllftG}&&> @[κ] &&{↑NllftG; g}&&> @[κ0]`. But
  `llftl_bor_idx_acc_guarded` (and the tmp-lifetime lemma `llftl_guarded_tok_to_tmp` under
  it) needs a laterless `G &&{↑NllftG}&&> @[κ0]` *held across the open*: the borrow stays open
  from the open instruction to the close.
- Laters on a guard cannot be removed (the guard's frame is the non-timeless storage-bulk
  invariant, guard.v:137). There is no other laterless source of `@[κ0]` (guards only lend
  it). Inside the lifetime logic the inclusion is stored in the outlives registry
  (`augment_outlives`, lifetime_full.v:1044) and used without credits when a lifetime ends.
- So the stage-B model needs a decision (O14, §5) before any code is written.

### Stage C′ (nested plan) — NOT STARTED (next)

---

## 0. Summary

1. **Counting permissions.** Every local-lifetime element `x = κ ⊑ₗ κs` of `L` gets a count
   `n`, written `κ ⊑ₗ{n} κs`; `κ ⊑ₗ κs` stays the notation for count 0. The element's old
   contents (`∃ κ0, ⌜κ = ⊓κs ⊓ κ0⌝ ∗ @[κ0] ∗ ⌜κ0 ≠ ∅⌝`) are *deposited* into one global
   Leaf storage protocol, the counting protocol of `counting.v` lifted pointwise to keys `x`.
   `L` holds the counter `open_count x n`. Each of the `n` tokens `open_tok x` guards the
   element's contents. Issuing and returning a token are **entailments**
   (`open_count x n ⊣⊢ open_count x (n+1) ∗ open_tok x`); `open_count x 0` withdraws the
   contents, so the element can be ended.
2. `open(κ)` of the request is the bundle `lft_open κ κl := open_toks κl ∗ □ (open_toks κl
   &&{↑NllftG}&&> @[κ])`, with `κl` the elements whose counts were bumped. This is RR's
   `llft_elt_toks κs` (lft_contexts.v:176) as a guard.
3. **`type_newlft`/`type_endlft` keep their statements.** `type_endlft` still ends the head
   element `κ ⊑ₗ κl :: L`, which now means "count 0". This is the decidable, syntactic side
   condition (RR's `LlctxFindLftFull`, lft_contexts.v:1028). Function continuations
   (`[ϝ ⊑ₗ []]`, function.v:110) therefore require all opens to be closed before a return.
4. **`lctx_lft_alive` keeps its definition.** The counter guards the element contents too
   (checked in scratch), so `L` still guards `@[κ]` within an instruction. Across
   instructions, the open token is the witness. New: `lctx_lft_alive_count E L κ κl L'`
   (RR's, lft_contexts.v:740, without the update) and `llctx_release L κl L'` (RR's
   `llctx_release_toks`, lft_contexts.v:938).
5. **Feasibility against the guarding API.** Leaf's `counting.v` compiles unchanged against
   VerusBelt's `src/guarding` (only the import of `misc_tactics` changes) **(checked)**. I
   also proved the needed extra laws: the counter guards the stored resource, the tokens and
   counters are `Timeless`, and issue/return is `⊣⊢` **(checked)**. The global keyed
   instance is needed for name agreement between counter and tokens (§1.3). It is about 250
   lines of new storage-protocol mixin **(expected)**.
6. One semantic snag: `sp_sto` contains an `ownI`, which is not `Timeless` **(checked)**.
   So `llctx_interp` loses its `Timeless` instance (lft_contexts.v:77), and
   `llctx_interp_make_guarded` (lft_contexts.v:113) is reproved by splitting off the
   persistent part (`guards_include_pers`, guard.v:1146). Every client uses
   `make_guarded`'s timeless halves anyway (26 files) **(expected)**.
7. **`OpenedLty`.** A new place-type node `OpenedLty (lt: lty 𝔄) (ty: type 𝔄) (κ: lft)
   (κl: list lkey) : lty (uniq_borₛ 𝔄)` is the **opened unique borrow**. It merges RR's
   `MutLtype (OpenedLtype lt_cur lt_inner lt_full Cpre Cpost) κ`. It holds:
   - the pointer bytes;
   - the referent contents **owned** (`lt` at `Owned`, like a box's pointee);
   - the borrow closer from `proph_idx_bor_gen_acc` (proph_bor.v:771), run with
     `G := open_toks κl`;
   - the other half of the pinning ghost variable;
   - `lft_open κ κl`.

   It has the **same index as `UniqLty`** (closed type `𝔄`), so its value is the borrow's
   value and the borrow's prophecy is unchanged and meaningful while the borrow is open.
8. Placement: only along an owned path from the root, i.e. never below an *intact*
   `&uniq`, a view or a resolved borrow (`lty_uok (OpenedLty …) = False`). This is RR's
   "never below an intact mutable reference" (ltypes.v:5347). Nesting below intact borrows
   is not possible with VerusBelt's state-indexed prophetic bodies, because an opened state
   cannot be unblocked to the core at the end of the outer lifetime (§2.2). Below an opened
   node everything is owned: the new step `POpened` counts as owned for
   `pctx_owned`/`PctxOwnedPath`. So the **existing** move (`type_move_place_instr`), `Moved`,
   write, memcpy, borrow and unfold rules work below `&uniq` once it is opened, with no new
   access rules.
9. **Rules (v1).**
   - `type_open_uniq_instr`: `UniqLty (OfTy ty) κ ⇝ OpenedLty (OfTy ty) ty κ κl`, which
     bumps `L ⇝ L'`.
   - `type_close_uniq_instr`: `OpenedLty (OfTy ty) ty κ κl ⇝ UniqLty (OfTy ty) κ`, which
     releases `L ⇝ L'`. The prophecy is unchanged and the value is the current one.
   - `pctx_wty_strong_same`: a same-index type-changing write, allowed below `POpened`.
   - Index-changing writes stop at `POpened` (`pctx_noopen`).

   The closing obligation is that the contents are back at `OfTy ty`. Pure invariants are
   obligations of the owned conversions used to get there. v2 (optional) closes with
   blocked leaves into a compound `UniqLty` state, the analogue of RR's `CoreableLtype`.
10. **Unions** (the planned `UnionFieldLTy fi lt` with model `bytes * option f1 * …`) do
    not need Opened. Field writes and moves are same-type updates of the union's model.
    Opened is only needed when a union sits inside a type with an invariant across fields,
    or for a `Moved` leaf of a non-union type below `&uniq` (§2.10).
11. **`Send` for `local_inv_ty`** (a refined option C of minirust-memory-model.md):
    - ownership is the contents (so `Send ty → Send (local_inv_ty …)` is immediate);
    - `ty_share` allocates `∃ i, &{κ,i} C ∗ cna_inv γ tid N (idx_bor_tok i)`;
    - the non-scoped shared open bumps `L` and opens `&{κ,i} C` with
      `llftl_bor_idx_acc_guarded` (lifetime_full.v:2007) at `G := open_toks κl`, whose
      closer (holding the tokens) goes into `local_closer_ty κ κl …`;
    - the close returns the tokens to `L`;
    - `lctx_ictx_alive` is no longer a premise of open or destroy, and the `type_endlft`
      side condition is the count.

    `SendUpd` and all its instances are deleted. `spawn_type` and `atomic_inv_ty` use
    `Send`.
12. **Soundness intuition.** The only new resource is the protocol state. Issuing a token
    never creates `@[κ0]`, it only lets the token *guard* the deposited copy. Withdrawal
    (needed to end) requires the counter at 0, i.e. no outstanding token for that element.
    The window "open; …; close" keeps the element's contents in the protocol because the
    token is held by the closer or the opened node.
13. **Size.**
    - stage A (counting in the lifetime context, generalized judgment): about 1000–1300
      lines;
    - stage B (`local_inv_ty` Send, `SendUpd` deletion): about 700–1000 lines touched, net
      deletion;
    - stage C (`OpenedLty` v1): about 2500–3500 lines;
    - optional stage D (compound open/close, blocked leaves): about 1000–1500;
    - optional stage E (index-changing writes below `&uniq`, user invariant types).
14. Decisions O1–O13 are in §5. The main ones:
    - O1: the keyed global protocol;
    - O5: the same-index combined node;
    - O6/O7: v1 opens and closes only folded leaves;
    - O9: the cancellable-invariant bookkeeping stays for now.

---

## 1. Guard-based counting permissions for lifetimes

### 1.1 The Leaf construction

**Thesis §4.5.4 (pp. 86–87).** From an RA with `Reading`, `Writing`, `Counter(n)`,
`ReadRef`, Guard-Forever gives `True &&{N}&&> ▷(Writing ∨ (Reading ∗ P))`. Guard-Trans and
Guard-Or-Cancel (Fig. 4.7, p. 85) then give the counting permissions:

```
▷P  ⇚⇛_N  Counter(0)                         (deposit / withdraw)
Counter(n)  ⇚⇛  Counter(n+1) ∗ ReadRef        (issue / return a token)
ReadRef &&{N}&&> ▷P                           (a token guards P)
```

The thesis calls this "the deposit/withdraw/guard pattern again" (p. 87). §4.5.5 (pp. 88–90)
generalizes it to storage protocols.

**`counting.v` (Leaf).** The storage-protocol version. The protocol monoid `Co` has
`Refs n` and `Counters z c`, with `c` the number of counters minus one; the storage monoid
is `nat`; the interpretation is `family Q n := sep_pow n Q`. Lemmas:
- `count_init : True ={E}=∗ ∃ γ, m γ Q` (allocation via `sp_alloc_ns`);
- `co_deposit : m γ R ⊢ R ={{[γ]}}=∗ own_counter γ 0`;
- `co_withdraw : m γ R ⊢ own_counter γ 0 ={{[γ]}}=∗ ▷ R`;
- `co_join : own_counter γ z ∗ own_ref γ ⊣⊢ own_counter γ (z - 1)`;
- `co_guard : m γ R ⊢ own_ref γ &&{ {[γ]} }&&> ▷ R`.

So `own_counter γ n` means `n` refs are out (`co_join` read right to left issues a ref).

**What VerusBelt's guarding has.**
- `storage_protocol/protocol.v`: `sp_sto` (:371), `sp_guard` (:458), `sp_own_op` (:939),
  `sp_own_unit` (:1013), `sp_deposit` (:1023), `sp_withdraw` (:1048), `sp_alloc_ns`
  (:1106).
- `lib/fractional.v`: the fractional instance (`sto_frac`, `own_frac`, `frac_guard`
  :419, `frac_split_guard_in_half` :484), already used by `llctx_interp_make_guarded` at
  `NllftG` (lft_contexts.v:113) and by `llftl_split_token` (lifetime_full.v:2465).
- There is no counting instance: `lib/` has `boxes`, `cancellable`, `fractional`,
  `lifetime`, `non_atomic_map`, `rwlock`. `non_atomic_map.v` is a racy heap, not reusable
  here.

**Scratch checks (`/tmp/olty`).**
- `counting.v` compiles against VerusBelt's guarding with the single change
  `examples.misc_tactics → guarding.internal.misc_tactics` **(checked)**.
- `cnt_ext.v` proves **(checked)**:

```coq
Lemma co_counter_guard (R: iProp Σ) γ z :           (* the counter guards R too *)
  m γ R ⊢ own_counter γ z &&{ {[γ]} }&&> ▷ R.       (* sp_guard: interp (Counters _ c) = c+1 ≥ 1 *)
Lemma own_counter_timeless γ z : Timeless (own_counter γ z).
Lemma own_ref_timeless γ : Timeless (own_ref γ).
Lemma co_alloc_ref γ z : own_counter γ z ⊣⊢ own_counter γ (z+1) ∗ own_ref γ.
```

- `ownI i P` has no `Timeless` instance (`Fail apply _`) **(checked)**. So `sp_sto` is not
  `Timeless`. This matters for §1.4.

### 1.2 Requirements from VerusBelt's lifetime context

- `llctx_elt_interp (κ, κs) := ∃ κ0, ⌜κ = ⊓κs ⊓ κ0⌝ ∗ @[κ0] ∗ ⌜κ0 ≠ ∅⌝`
  (lft_contexts.v:50). `llctx_interp` is its big separating conjunction (:74).
- `lctx_lft_alive E L κ := llctx_interp L ⊢ elctx_interp E -∗ (llctx_interp L
  &&{↑NllftG}&&> @[κ])` (:219), proved for locals by combining the element guard and the
  parents' guards with `guards_and_point` (:244–267).
- Accessors in the lifetime logic take `G` with `Timeless G` and
  `G &&{↑NllftG}&&> @[κ]`:
  - `llftl_bor_idx_acc_guarded` (lifetime_full.v:2007) and `llftl_bor_acc_guarded`
    (:2028);
  - `proph_idx_bor_gen_acc` (proph_bor.v:771).

  Each keeps `G` until its closer runs. That is exactly what an open across instructions
  needs, *if* `G` can be something other than `llctx_interp L`.
- `type_endlft` (programs.v:259) takes the head element's token, `llftl_end'` (:791).
- Typed instructions must return `llctx_interp L` unchanged (programs.v:62, :70). This was
  the blocker of minirust-memory-model.md "The side condition is not semantically
  sufficient".

### 1.3 The counting instance: one global protocol keyed by the element

**Name agreement problem.** With one counting instance per element (gname `γ` existential
in the element, `∃ γ, m γ R ∗ own_counter γ n`), a token `∃ γ', own_ref γ'` cannot be
returned: `own_counter γ n ∗ own_ref γ'` only combines if `γ = γ'`. RR solves this with a
global `lft_has_gname κ γ` map (lft_contexts.v:94) in an invariant `llctx_ctx` (lft_contexts.v:292), filled
at `startlft` with `lft_create_strong` (lft_contexts.v:1060ff), which chooses an atom fresh
for the map. VerusBelt's `llftl_begin'` (lifetime_full.v:574) has no such strong variant.
I considered:
- choosing the instance at a name derived from the atom: `sp_alloc_ns` only gives
  `γ ∈ ↑N`;
- a freshness argument through the exclusivity of `@[κ0]`: it would need to open two
  storage invariants at once, and `guards_open_two_simultaneously` (guard.v:953) is "either
  one", not both.

Neither works cleanly.

**Solution: one global instance, keyed by the syntactic element.** Let
`lkey := lft * list lft` (the element without the count; `Countable`). Lift the counting
protocol pointwise:

```coq
(* typing/lft_count.v (new), on top of guarding/lib/counting.v (ported) *)
Definition KP := gmap lkey Co.            (* pointwise op (union_with co_op), unit ∅,
                                             equivalence up to [Refs 0] entries *)
Definition KB := gmultiset lkey.          (* stored copies *)
Instance kp_inv : SPInv KP := λ p, ∀ x, co_inv (p !!! x).
Instance kp_interp : SPInterp KP KB :=
  λ p, [^ disj_union map] x ↦ c ∈ p, co_interp c *: {[+ x +]}.
Definition lcnt_R (x: lkey) : iProp Σ :=   (* the old element interpretation *)
  ∃ κ0, ⌜x.1 = lft_intersect_list x.2 ⊓ κ0⌝ ∗ @[κ0] ∗ ⌜κ0 ≠ ∅⌝.
Definition lcnt_f (b: KB) : iProp Σ := [∗ mset] x ∈ b, lcnt_R x.     (* wf: big_sepMS_disj_union *)

Class lcntGS Σ := { lcnt_sp :: sp_logicG (storage_mixin_from_ii kp_storage_mixin_ii) Σ;
                    lcnt_name : gname }.
Definition NllftC := NllftG .@ "count".
Definition lcnt_ctx : iProp Σ := ⌜lcnt_name ∈ ↑NllftC⌝ ∗ sp_sto lcnt_name lcnt_f.  (* persistent *)
Definition open_count (x: lkey) (n: nat) : iProp Σ := sp_own lcnt_name {[x := Counters n 0]}.
Definition open_tok   (x: lkey)          : iProp Σ := sp_own lcnt_name {[x := Refs 1]}.
Definition open_toks (xs: list lkey) : iProp Σ := [∗ list] x ∈ xs, open_tok x.
```

The sign convention is chosen so that `open_count x n` means n tokens are out (counting.v's
`own_counter γ n`).

Laws (statements; the proofs are those of counting.v at key `x`, plus `sp_own_op` and the
mask weakening `{[lcnt_name]} ⊆ ↑NllftC ⊆ ↑NllftG`):

```coq
Lemma open_count_issue x n  : open_count x n ⊣⊢ open_count x (S n) ∗ open_tok x.   (* checked at one key *)
Lemma open_count_deposit x  : lcnt_ctx -∗ lcnt_R x ={↑NllftC}=∗ open_count x 0.   (* any frame: co_deposit *)
Lemma open_count_withdraw x : lcnt_ctx -∗ open_count x 0 ={↑NllftC}=∗ ▷ lcnt_R x.  (* co_withdraw *)
Lemma open_tok_guard x      : lcnt_ctx -∗ open_tok x &&{↑NllftG}&&> lcnt_R x.     (* co_guard + guards_remove_later_rhs *)
Lemma open_count_guard x n  : lcnt_ctx -∗ open_count x n &&{↑NllftG}&&> lcnt_R x. (* co_counter_guard *)
Instance open_count_timeless, open_tok_timeless.                                 (* checked at one key *)
```

- `lcnt_R x` is timeless (pure parts and `@[κ0]`, lifetime_full.v:291), so
  `guards_remove_later_rhs` (guard.v:1030) removes the `▷`.
- Deposit and withdraw are sound for every frame. This was checked in counting.v's proofs
  of `co_deposit`/`co_withdraw` (they quantify over the frame `q`), and pointwise lifting
  keeps this **(expected)**.
- So two elements with the same key, or a key used again after an element ended, are
  harmless: the stored multiset just holds several copies.
- Allocation: `sp_alloc_ns (∅ : KP) ε lcnt_f E NllftC` once, at adequacy
  (`typing/soundness.v:66–84`), with an `lcntGpreS` class.

Size: about 250 lines for the mixin (`gmap` merge laws, the custom equivalence, interp
additivity) plus about 100 for the laws **(expected)**. It could be a generic lemma "a
`StorageMixinII P nat` whose unit interprets as 0 lifts to `gmap K P`, `gmultiset K`", but
the counting-specific version is enough.

Fallbacks, if the mixin is unexpectedly hard (decision O1):
- (b) the counting gname in the syntax of the element (`∀ κ γ` in `type_newlft`): this
  breaks the `κ ⊑ₗ κs` notation used in 45 example files;
- (c) a strong `llftl_begin` returning an atom fresh for a client map: a lifetime-logic
  change.

### 1.4 The lifetime context with counts

```coq
Definition llctx_elt : Type := lkey * nat.                  (* was: lft * list lft *)
Notation "κ ⊑ₗ{ n } κl" := ((κ, κl), n).
Notation "κ ⊑ₗ κl" := ((κ, κl), 0%nat).                       (* unchanged surface *)

Definition llctx_elt_interp (x: llctx_elt) : iProp Σ := open_count x.1 x.2.
Definition llctx_interp (L: llctx) : iProp Σ := lcnt_ctx ∗ [∗ list] x ∈ L, llctx_elt_interp x.
```

**Timelessness.** `lcnt_ctx` contains `sp_sto` (an `ownI`), so `llctx_interp_timeless`
(lft_contexts.v:77) is deleted. Its only real client is `llctx_interp_make_guarded`
(lft_contexts.v:113, through `frac_split_guard_in_half`'s `Timeless G`, fractional.v:484),
which keeps its statement. New proof: split `llctx_interp L ⊣⊢ lcnt_ctx ∗ Lt` with `Lt`
timeless, `frac_split_guard_in_half` on `Lt`, then `guards_include_pers` (guard.v:1146) adds
`lcnt_ctx` to the guard `half &&> Lt`, and the back wand re-adds it. Every one of the 74
`…_guarded` call sites in `typing/` that I grepped passes a `make_guarded` half, never `L`
itself **(checked by grep)**. Remaining direct uses will show up as compile errors
**(expected)**.

**Aliveness from `L`.** `lctx_lft_alive` keeps its definition (:219). `lctx_lft_alive_local`
(:244) generalizes to `κ ⊑ₗ{n} κs ∈ L` for any `n`, with proof `L &&> open_count x n`
(`big_sepL_lookup_acc`), then `open_count_guard`, then the old `guards_and_point` argument.
The `Hint Resolve` list (lft_contexts.v:373) is unchanged.

**Issuing open tokens (RR's `lctx_lft_alive_count`, lft_contexts.v:740).** In VerusBelt it
is an *entailment*, not an update:

```coq
Definition lft_open (κ: lft) (κl: list lkey) : iProp Σ :=
  open_toks κl ∗ □ (open_toks κl &&{↑NllftG}&&> @[κ]).

Definition lctx_lft_alive_count (E: elctx) (L: llctx) (κ: lft) (κl: list lkey) (L': llctx) : Prop :=
  llctx_interp L ⊢ elctx_interp E -∗ llctx_interp L' ∗ lft_open κ κl.
```

Constructors, as RR's lft_contexts.v:760–918:
- `static` (`[]`, `L`);
- `local`: for `L !! i = Some (κ ⊑ₗ{n} κs)`, iterate over `κs` (giving `κl'`, `L1`), then
  bump `i`, giving `κ :: κl'` and `<[i := κ ⊑ₗ{S n} κs]> L1`;
- `intersect`;
- `incl`/`external`, through `lctx_lft_incl`, which is persistent (`□ (E -∗ κ ⊑ κ')`,
  :126), composed with `guards_transitive` (guard.v:789).

The guard for a list of tokens comes from `guards_weaken_sep_l/r` (guard.v:818–830), then
`open_tok_guard`, then the `guards_and_point` argument of `lctx_lft_alive_local`. Parents
**must** be bumped too. A child element only stores `@[κ0]`, `@[κ]` needs the parents'
atoms, and `type_endlft` may end a parent while children remain (RustBelt semantics: the
children become dead). Decision O3.

**Returning (RR's `llctx_release_toks`, lft_contexts.v:938, `llctx_return_elt_toks` :947,
`introduce_with_hooks_lft_toks` programs.v:2427).**

```coq
Fixpoint llctx_release (L: llctx) (κl: list lkey) (L': llctx) : Prop := …  (* decrement each, by lookup *)
Lemma llctx_release_sound L κl L' : llctx_release L κl L' → llctx_interp L ∗ open_toks κl ⊢ llctx_interp L'.
```

Also an entailment (`open_count_issue` right to left). RR's "release only a subset"
disjunct is not needed, since VerusBelt never drops elements with outstanding tokens in the
rules (dropping an element is affine and sound anyway: its lifetime then never ends).

**Begin and end of an element.**

```coq
Lemma llctx_elt_new E κl : ↑Nllft ∪ ↑NllftC ⊆ E →
  llft_ctx -∗ lcnt_ctx ={E}=∗ ∃ Λ, llctx_elt_interp (lft_intersect_list κl ⊓ Λ ⊑ₗ κl)
                                ∗ ⌜Λ ≠ ∅⌝.        (* llftl_begin' + open_count_deposit *)
Lemma llctx_elt_end E κ κl : ↑Nllft ∪ ↑NllftC ⊆ E →
  llft_ctx -∗ lcnt_ctx -∗ llctx_elt_interp (κ ⊑ₗ κl) ={E}=∗ ∃ κ0, ⌜κ = ⊓κl ⊓ κ0 ∧ κ0 ≠ ∅⌝ ∗ @[κ0].
                                                   (* open_count_withdraw, count 0 *)
```

Users of the old element internals, each switched to these lemmas:
- `type_newlft` (programs.v:247–257) and `type_endlft` (programs.v:259–303). **Both keep
  their statements**: `κ ⊑ₗ κl :: L` now reads "count 0".
- `lctx_equalize_lft` (lft_contexts.v:99): withdraw, then eternalize.
- `type_call_iris'` (function.v:263, :298, :310: `llftl_begin'`/`llftl_end'` of `ϝ`).
- `spawn.v:183` and `soundness.v:66–84` (`llctx_interp [ϝ ⊑ₗ []]` built by hand).

### 1.5 A judgment that may change `L`

Opening and closing change `L` (counts), so the instruction judgment needs an output `L'`.
Generalize `typed_inv_instr` (programs.v:70):

```coq
Definition typed_ctx_instr {𝔄l 𝔅l} E (L: llctx) (I: invctx) (T: tctx 𝔄l) (e: expr)
    (L': llctx) (I': invctx) (T': val → tctx 𝔅l) (tr: predl_trans 𝔄l 𝔅l) : Prop :=
  ∀tid post mask iκs xl, llft_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ invctx_interp tid mask iκs I -∗ tctx_interp tid T xl -∗
    ⟨π, tr post xl mask π⟩ -∗ WP e {{ v, ∃xl' mask',
      llctx_interp L' ∗ invctx_interp tid mask' iκs I' ∗ tctx_interp tid (T' v) xl' ∗ ⟨π, post xl' mask' π⟩ }}.
Notation typed_inv_instr E L I T e I' T' tr := (typed_ctx_instr E L I T e L I' T' tr).
```

- `type_let_with_inv`/`type_seq_with_inv` (programs.v:199, 240) get an `L'`.
- `typed_instr` stays as is, and a lemma lifts it to `typed_ctx_instr` with `L' = L`,
  `I' = I`.
- The 20 uses of `typed_inv_instr` (atomic_inv.v 7, ghost.v 2, local_inv.v 5, programs.v 4,
  programs_util_atomic.v 2) keep their statements through the notation. Only the local-inv
  open/close and the Opened open/close use `L' ≠ L`. Decision O4.

### 1.6 Aliveness witnesses: `L` vs. an open token

- **Within one instruction**, aliveness comes from `L` as today: `lctx_lft_alive E L κ`,
  then `llctx_interp_make_guarded` and a timeless half as `G`. Counts do not change this
  (the counter guards the element contents).
- **Across instructions**, the only witness is a token held by a typed resource:
  - the `OpenedLty` node (§2);
  - the `local_closer_ty` value (§3).

  Either one passes `open_toks κl` (timeless) as `G` to the accessor and keeps the
  persistent guard beside it.
- `lctx_lft_alive E L' κ` still holds after a bump, so instructions that need `κ` alive
  while something is open (calls, `lctx_ictx_alive` for the call rules, inv_context.v:78)
  are typed as before.
- `endlft` of any bumped element is syntactically impossible until the release. Ending an
  unrelated element `x_e` is sound: the bumped elements' contents stay in the protocol
  (withdrawal needs count 0). Atoms are exclusive, so `@[κ]` from the tokens and `[†κ0_e]`
  with `κ0_e ⊆ κ` cannot both be reachable.

### 1.7 Soundness sketch of the lifetime part

- **Invariant.** `llctx_interp L` ∗ (outstanding token holders) ⊢ the protocol state has,
  at key `x`, a total counter `Σ n` equal to the number of tokens, and `Σ n + 1` stored
  copies of `lcnt_R x` per counter (counting.v's `co_inv`/`co_interp_instance`). This is
  the storage-protocol invariant itself. Nothing new is assumed.
- **`type_endlft`.** The head element has count 0, so `open_count_withdraw` gives
  `▷ lcnt_R x`, i.e. `@[κ0]` with `κ = ⊓κl ⊓ κ0`. Then `llftl_end'`, and the rest of the
  proof is unchanged.
- **Open window.** The holder has `open_toks κl` and `□(open_toks κl &&> @[κ])`. The
  lifetime-logic accessor keeps `G := open_toks κl` until the closer runs and gives `G`
  back. After the closer, `llctx_release` turns the tokens back into lower counts.
- **Leaks.** A dropped holder makes the counts stay positive forever. Its elements can then
  never be ended, and no continuation with count 0 can be reached: typing fails, soundness
  is unaffected.

---

## 2. `OpenedLty`

### 2.1 RR's strategy and the mapping (review §1–3)

| RR (`OpenedLtype lt_cur lt_inner lt_full Cpre Cpost` at `Uniq κ γ`, the referent of `MutLtype _ κ`) | VerusBelt v1 |
|---|---|
| node in referent position, `MutLtype` intact above it (ltypes.v:1602–1633) | one combined node `OpenedLty lt ty κ κl : lty (uniq_borₛ 𝔄)` in the position of `UniqLty` |
| `lt_cur` at `Owned false` | `lt` at `Owned` (box-pointee position) |
| `lt_inner = lt_full = ◁ ty`, `Cpre = (=)` | target `ty`; the close rule requires `OfTy ty` at the current value |
| `Cpost = llft_elt_toks κs` (lctx_lft_alive_count) | `open_toks κl`, returned by `llctx_release` |
| stored closer in a `logical_step` (pinned borrow) | the closer of `proph_idx_bor_gen_acc` (proph_bor.v:771) and the other half of `uniq_tokγ`'s ghost variable (uniq_util.v:186) |
| `gvar_obs γ r'` given back at close | prophecy variable `uniq_prvar x ξi` unchanged (`uniq_prvar_irrel`, syn_type.v:542) |
| closing by stratification (program_rules.v:1142, 1250) | explicit rule `type_close_uniq_instr` (no Lithium) |
| `CoreableLtype` when blocked parts remain | v2: close into a compound `UniqLty lt' κ` state (VerusBelt's state-indexed bodies already hold blocked leaves) |
| `Owned`-mode Opened for `ex_plain_t` | not needed: no `ex_plain_t`; owned places allow strong updates (O12) |
| `Shared` = `False`; no core change; no weak updates | no views, `lty_core` pointwise, no resolution of the node; *weak* updates below are just owned updates |
| bubbles up to the owned root (references.v:979) | the same: open the outer borrow first; `POpened` counts as owned, so an inner borrow can then be opened |

### 2.2 Where it may appear; no nesting below intact borrows

A `UniqLty` referent is held by a prophetic borrow whose body is in a pinned, state-indexed
state (`uniq_body`, uniq_util.v:1047; `cpd_own`, ltype.v:924). Each state persistently
carries its unblocking to the core (ltype.v:80–120; `pat_ok κp`).

An opened inner borrow inside an intact outer body would be a state whose unblocking at the
end of the outer lifetime must close the inner borrow. That requires its contents to be at
the target type, which is not guaranteed: the contents may be `Moved` or a different type.
It would also put open tokens inside a borrow at the outer lifetime. GMB (L3p,
guarded-mutable-borrows-plan.md §1) does not change this: it maps the prophecy of the
contents; it does not let a body stay opened.

So `OpenedLty` sits only where the path from the root is owned (fields, sum payloads, owned
pointers, other opened borrows): `lty_uok _ (OpenedLty …) = False` (ltype.v:3048 gets a
`False` case); `lty_wfg` rejects it in views and resolved positions (lty_wf.v:55). This is
RR's `opened_ltype_imp_unblockable` comment (ltypes.v:5347–5349).

Bubbling is explicit: to move out below `&uniq{κ1} &uniq{κ2} T`, open `κ1`, then `κ2`.
This bumps both elements' counts.

### 2.3 Constructor and index

```coq
| OpenedLty {𝔄} (lt: lty 𝔄) (ty: type 𝔄) (κ: lft) (κl: list lkey) : lty (uniq_borₛ 𝔄)
```

with the context step

```coq
| POpened {𝔅 𝔄} (ty: type 𝔄) (κ: lft) (κl: list lkey) (K: pctx 𝔅 𝔄) : pctx 𝔅 (uniq_borₛ 𝔄)
```

- **Same index.** The current contents `lt` have the index `𝔄` of the closed type. The
  node's value is the borrow's value `(l, x, ξi, d, g, idx)` (`indep_interp` of
  `uniq_borₛ`, syn_type.v:80). Its prophetic model `(current, π ξ)` (syn_type.v:113) stays
  meaningful while open: the spec keeps talking about the borrow's final value. There is no
  new syn type, no retyping of the parent path, and the node may sit where a `UniqLty`
  sits.
- **Covered:**
  - moves out and back in (`Moved ty : lty 𝔄`, same index);
  - same-index type changes (a different `type 𝔄`, e.g. a subset/invariant type unwrapped
    and rewrapped, or `mod_ty` variants with the same syn type);
  - all owned rules below.
- **Not covered:** writes of a different syn type below `&uniq` (RR's general strong update
  with `rt` change). They need a heterogeneous node with a new syn type
  `opened_uniqₛ 𝔄c 𝔄` and many new `syn_type` cases (syn_type.v:14–37 and every function
  on it), or a split box-like node plus a ghost closer value with a location-association
  obligation. Decision O5; stage E.
- `κl` is syntactic: the close rule must know what to release. RR has the same: `Cpost`
  is the token list.

### 2.4 Interpretation

The node in its parent at `Owned m` mirrors `uniq_node` (ltype.v:748) and `own_node`
(ltype.v:765):

```coq
Definition opened_node {𝔅} (m: nat) (κ: lft) (ty: type 𝔅) (κl: list lkey)
    (child: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
    (r: prfn (uniq_borₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
  match r with
  | inl _ => False
  | inr (l', r', ξi) =>
      ptr_vcell l l' (prfn_pmeta r') ∗ ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ ⧗(2 + m) ∗ time_ctx ∗
      ▷^m (κ ⊑ ty_lft ty ∗ ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
             child r' d' g' tid l' ∗                    (* contents, owned, fat position *)
             uniq_opened ty (prfn_wit r') ξi κ κl tid l')
  end%I.

(* The opened borrow (uniq_body = ∃ κp γ, uniq_pat_lft κ κp ∗ uniq_tokγ … ∗ ⧗1 ∗ uniq_persγ …,
   uniq_util.v:1047, opened with proph_idx_bor_gen_acc at G := open_toks κl). *)
Definition uniq_opened {𝔄} (ty: type 𝔄) (x0: ~~𝔄) ξi κ κl tid l' : iProp Σ :=
  ∃ κp γ, uniq_pat_lft κ κp ∗ ghost_var γ (1/2) (lstate_triv x0) ∗ ghost_var γ (1/2) (lstate_triv x0)?
    ∗ lft_open κ κl ∗ ⌜κl-guard covers κ⌝
    ∗ (∀ x1 wπ1 Q, ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ uniq_gbody' … x2 wπ2) -∗
         ▷ Q x1 wπ1 ={↑Nllft}=∗
         ∃ idx', proph_bor_tok (uniq_prvar x0 ξi) x1 idx' ∗ proph_idx_bor_gen κ (uniq_prvar x0 ξi) idx' Q
                 ∗ open_toks κl).
```

The `?` marks a detail to fix in stage C: which half of the pin is in the body and whether
both halves are needed while open **(expected)**.

- `child := ltype_own_gcp true false lt (Owned 0) (lty_pat lt)`, the fat position as for
  `own_node` (ltype.v:1279).
- Uniq mode: `ltype_own (Uniq _ _) (OpenedLty …) := False` (never below an intact borrow;
  the `Moved` precedent is ltype.v "it has no interpretation in Uniq mode").
- `lty_vown (OpenedLty …)` (ltype.v:1404) gets an `opened_rnval` case like `uniq_rnval`,
  for value-rooted places `p ◁ₗ OpenedLty …`.

### 2.5 Structural functions (one case each)

- **ltype.v:**
  - `lty_fold (OpenedLty _ ty κ _) = &uniq{κ} ty` (lifetimes only, as `Moved`);
  - `lty_core` pointwise;
  - `lty_pat`: a dummy, never used in a body (`PatLeaf`);
  - `lty_lfts`: `κ :: lty_lfts lt` like `UniqLty`;
  - `lty_feq`, `lty_vin`, `lty_rfn` as `UniqLty` (the refinement of the node is that of a
    pointer node with the contents' refinement);
  - `lty_simple`, `lty_view`, `lty_vok`: `False`;
  - `lty_nrc`/`lty_nblk` from `lt`;
  - the induction principle at ltype.v:304.
- **lpath.v** (`pctx_plug`/`get`/`set` like `PUniq`, lpath.v:512–540):
  - `pctx_vexpr` like `PUniq` (`shr_root_expr`);
  - `pctx_alv`/`pctx_ulft`/`pctx_blft`/`pctx_slft`/`pctx_salv` like `POwn`: the contents
    are owned, no `κ` or `ty_lft` is needed to reach them; `κ` is kept alive by the token
    anyway;
  - `pctx_nosum`, `pctx_noshr` recurse;
  - `pctx_owned (POpened …) = pctx_owned K` (owned);
  - new `pctx_noopen` (false at `POpened`), added to `pctx_wty_strong`'s premises
    (place_write.v:57), because `pctx_retype` (lpath.v:2984) cannot cross a fixed-index
    node;
  - `pctx_uok` like `POwn`.
- **lty_wf.v:** `lty_wfg` for `OpenedLty` only at non-view, non-resolved positions, child
  at the owned-pointee position; `lty_wf_plug_change`.
- **Elsewhere:** `pctx_rleaf` (place_read.v:62), `pctx_vsleaf` (place_share.v:68), resolve
  and unblock functions (place_res*.v, place_resolve.v), and the access layer
  (`pctx_acc.v`, 40 `PUniq` occurrences; `POpened` mirrors `POwn`).

### 2.6 Rules

Creation (v1, folded leaf; decision O7):

```coq
Lemma type_open_uniq_instr {𝔅 𝔄} `{!Sized 𝔅} E L L' I p (K: pctx (uniq_borₛ 𝔅) 𝔄)
    `{!PctxVRoot K} `{!PctxOwnedPath K} κ (ty: type 𝔅) κl :
  lctx_lft_alive_count E L κ κl L' →
  lctx_lft_alive E L (pctx_alv K (UniqLty (OfTy ty) κ) ⊓ ty_lft ty) →
  typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (UniqLty (OfTy ty) κ)] Skip
    L' I (λ _, +[p ◁ₗ pctx_plug K (OpenedLty (OfTy ty) ty κ κl)])
    (λ post '-[x], post -[x]).
```

Proof steps:
1. Bump: `lctx_lft_alive_count` gives `L'` and `lft_open κ κl`.
2. Reach the node with the owned access of `K` (`wp_vplace_macc`-style).
3. Open the body with `proph_idx_bor_gen_acc` at `G := open_toks κl`, which keeps the
   closer.
4. Run the lazy payload (`uniq_payload`, uniq_util.v:894, guarded by `@[ty_lft ty]` from a
   half of `L`) to get `cbytes ty x l' ∗ ty_gho_own`, i.e. `OfTy ty` at `Owned 0`. This is
   the same step as the leaf accesses below `&uniq` (`pctx_acc_uniq_*`).
5. Build `opened_node`.

**(Expected)**; the laters come from `£` of the instruction's time receipt, as in
`uniq_body_transform_dep` (interface.md "Unique borrows", uniq_util.v:1948).

Below an opened node, every existing owned rule applies, through `PctxOwnedPath` with
`POpened` counted as owned:
- moves: `type_move_place_instr` (place_own.v:364);
- writes: `pctx_wty_same`/`pctx_wty_moved`;
- memcpy, borrows/shares (leaving `Blocked`/`ShrBlocked`), unfold/fold, deep rules.

New same-index strong write:

```coq
| pctx_wty_strong_same (ty ty': type 𝔅) :
    pctx_owned K → ty_bsize ty' = ty_bsize ty → ty_align ty' = ty_align ty →
    pctx_wty K (OfTy ty) ty' K (pctx_set K)
```

Whether it needs `pctx_nosum` depends on `SumLty`'s `hlist_set` fold (ltype.v:30–37); it
probably does not, since the index is unchanged **(expected)**.

Closing (v1, decision O6):

```coq
Lemma type_close_uniq_instr {𝔅 𝔄} `{!Sized 𝔅} E L L' I p (K: pctx (uniq_borₛ 𝔅) 𝔄)
    `{!PctxVRoot K} `{!PctxOwnedPath K} κ (ty: type 𝔅) κl :
  llctx_release L κl L' →
  typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (OpenedLty (OfTy ty) ty κ κl)] Skip
    L' I (λ _, +[p ◁ₗ pctx_plug K (UniqLty (OfTy ty) κ)])
    (λ post '-[x], λ mask π, ∀ x', uniq_bor_current (pctx_get' K x) = uniq_bor_current x' … →
       post -[x'] mask π).
```

The new value only changes the borrow's meta (`d g idx`, `uniq_bor_set_meta`, lpath.v:443).
The current value and `ξi` stay, so the lender's prophecy relation is untouched. Proof:
1. Rebuild `uniq_payload ty …` from the owned `OfTy ty` contents.
2. Run the stored closer with `Q :=` the original body shape (identity back-map), which
   gives `proph_bor_tok`, the new `proph_idx_bor_gen` and `open_toks κl`.
3. Reassemble `uniq_body` (new `idx'`, ghost variable halves set to the current state).
4. `llctx_release` gives `L'`.

The closing obligation of RR (`Cpre`) is the requirement that the place is back at
`OfTy ty`. Conversions that carry pure obligations (e.g. re-establishing an invariant
type's predicate) are done before closing with the owned conversion rules
(`type_change_vplace_instr`, place_puniq.v:135, or the same-index write). Their
preconditions land in the spec.

v2 (stage D, optional):
- open a compound referent (`UniqLty lt κ` at a state `(lty_pat lt, r)`: the Uniq-mode
  `Blocked` leaves become Owned-mode `Blocked` leaves);
- close an owned compound `lt'` with `lty_uok URoot lt'` and blocked leaves into the
  compound body (`cpd_gbody`, ltype.v:886), with the pattern conditions (`pat_ok κp`,
  `pat_blk_lfts`) as RR's `lctx_lft_incl κ' κ` side condition (program_rules.v:1270).

This is the `Vec::get_unchecked_mut` story (paper p. 11): reborrow below the opened place,
close while the reborrow is live.

### 2.7 Interactions

- **Borrows below the opened place.** v1: reborrows and shares below are ordinary owned
  borrows, leaving `Blocked α`/`ShrBlocked α` leaves. Their lifetime must end before closing
  (v1 closes only from `OfTy ty`). v2 lifts this (§2.6).
- **`endlft`.**
  - Ending a bumped element is impossible (count > 0, syntactic).
  - Ending an unrelated `α`: `resolve_unblock_tctx`/`unblock_tctx` descend into the owned
    contents of an `OpenedLty` (unblocking `Blocked α` leaves there). The node itself is
    neither resolved nor unblocked (RR: `lty_blocked_lfts (Opened…) = []`,
    `uniq_deinitializable = False`, ltypes.v:4036, 4063).
- **Prophecies.** The borrow's prophecy variable concerns only the closed type `𝔄`
  (`uniq_prvar x ξi`, unchanged by the closer; `uniq_prvar_irrel`). Nothing is resolved
  while open.
  - Resolving or dropping an opened borrow is not allowed: `lty_wres (OpenedLty …) = False`
    (place_write.v:101), no `resolve` case. Close first.
  - Borrows with reservations (constrained-prophecies.md, deferred) would need
    `proph_idx_bor_gen_rsv_acc` (proph_bor.v:803) instead. v1 has none.
- **`lty_wf` / `lty_uok`.** As §2.2/§2.5. `Moved` leaves become legal below `&uniq` exactly
  under an `OpenedLty` (owned position), so the rule-simplification invariant "nothing is
  moved out from under `&mut`" (rule-simplification.md §0 table) becomes "nothing is moved
  out from under an *intact* `&mut`".
- **GMB cells.** Contents with cells (`gcont`) become owned contents of the node, like a
  box's. Closing uses the identity back-map, so the L3p prophecy map is untouched. The masks
  (`↑gmbN` in the accessors, `uniq_body_transform_dep`'s
  `↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN`) must include `↑NllftC` **(expected)**.
- **Function return / jumps.** Continuations require `[ϝ ⊑ₗ []]` (count 0), and the
  `tctx` at return cannot hold an `OpenedLty` (not droppable). So every opened borrow is
  closed before return. Verus has the same discipline for invariants.
- **Unsized referents.** v1 asks `Sized 𝔅`, as moves do (place_own.v:364). Slices of sized
  elements below an opened `&uniq [T]` can follow, as the owned-box slice places do (stage C
  or D).

### 2.8 Examples (stage C)

1. Move out and back below `&uniq`:
   `fn f(x: &mut T) { let t = move *x; …; *x = t2 }`. Steps:
   - `type_open_uniq_instr`;
   - `type_move_place_instr` with `K = POpened ty κ κl PHole`;
   - `type_write_place_instr` with `pctx_wty_moved`;
   - `type_close_uniq_instr`.
2. `swap` through two opened borrows (both open, moves, closes).
3. Nested: move out of `**x` with `x: &mut &mut T` (open outer, open inner, …, close
   inner, close outer).

### 2.9 Statement changes for Opened

There are no changes to existing statements except:
- `pctx_wty_strong` gets `pctx_noopen K`, discharged by `done`;
- `PctxOwnedPath` instances get a `POpened` case.

The existing rules gain applicability below opened borrows without new statements.

### 2.10 Unions (the planned `UnionFieldLTy fi (OfTy u)` / `Moved`)

With the union's model `(list (list fancy_abstract_byte)) * option f1 * … * option fn` and
MiniRust's "a union value is bytes":
- a field write (any field, any variant of the active field) is a **same-type** update of
  the union's model;
- moving a field out sets its `option` to `None` (or leaves bytes) without breaking the
  union's type.

So `UnionFieldLTy fi lt` below `&uniq` is weak-updatable, as `SumLty`'s `hlist_set` fold is
(ltype.v:30–37), and **Opened is not needed for unions themselves**. It is needed:
- when the union sits inside a type whose invariant ties the active field to other state
  (tag plus payload written in separate instructions below `&uniq`: RR's enum "Variant 2",
  enum.v:330–345);
- for a `Moved` leaf of a non-union type below `&uniq`.

`UnionFieldLTy` should be designed with `lty_uok` true, so that it can live below intact
borrows (it never needs `pctx_noopen`).

---

## 3. `Send` for `local_inv_ty` with counting permissions

### 3.1 New definitions (`typing/local_inv.v`)

The contents `C x c := ∃ x' d' g', ⧖(S d' `max` g') ∗ ty_gho_own ty x' d' g' tid ∗
⌜pred (syn_abstract x') c⌝` (today inside the `cna_inv`, local_inv.v:60–123):

```coq
ty_gho_own (N, _, c) d g tid := C ty pred c tid                     (* ownership = contents *)
ty_shr κ (N, _, c) d g tid :=
  ∃ i γ, &{κ,i} (C ty pred c tid) ∗ cna_inv γ tid N (idx_bor_tok i)
       ∗ (@[κ] &&{↑NllftG}&&> cna_active γ)                          (* RustBelt's na_bor *)
```

- `ty_share` (type.v:459) splits `&{κ} C` into `&{κ,i} C ∗ idx_bor_tok i`
  (`llftl_bor_idx`, lifetime_full.v:956), allocates `cna_inv γ tid N (idx_bor_tok i)`
  (`cna_alloc`, util/cancellable.v:63), and puts `cna_active γ` under `llftl_borrow_shared`
  at `κ` (lifetime_full.v:865: a guard from `@[κ]`). It takes no steps.
- `ty_shr_lft_mono`: `llftl_idx_shorten` (lifetime_full.v:971) plus transitivity.
- `ty_shr_guard_proph`: the value has no prophecy variables (`ξl` of `local_invₛ` is `[]`,
  syn_type.v:482) **(expected)**.
- The `dg_tok` and "credits make up the difference" machinery (local_inv.v:11–42, 70–90)
  is deleted. It existed only for the `SendUpd` proof.
- `local_closer_ty κ κl ty pred`: ownership is
  - the borrow closer `▷ C ={↑Nllft}=∗ idx_bor_tok i ∗ open_toks κl` (from
    `llftl_bor_idx_acc_guarded` at `G := open_toks κl`);
  - the `cna_closer κ tid N (idx_bor_tok i)` (util/cancellable.v:55);
  - the persistent `&{κ,i} C`.

  `κl` is a syntactic parameter of the type (used by the close rule).

### 3.2 Rules

- **`typed_local_inv_alloc`**: unchanged statement; ownership is now just `C`.
- **`typed_local_inv_destroy`**: drop the premise `lctx_ictx_alive E L I`. The proof is
  trivial (contents to `tracked_ty ty`).
- **Open** (non-scoped, as today, local_inv.v:306), with the new premise and output `L'`;
  the `lctx_ictx_alive` premise is dropped (unused in today's proof too) **(checked by
  reading)**:

```coq
Lemma typed_local_inv_open {𝔄 ℭ} p (ty: type 𝔄) pred E L L' Il ϝ 𝛼 κ κl :
  lctx_lft_alive_count E L κ κl L' →
  typed_ctx_instr E L (InvCtx Il ϝ 𝛼)
    +[p ◁ᵥ &shr{κ} (local_inv_ty ty pred)] GhostOp
    L' (InvCtx (InvCtx_open κ :: Il) ϝ 𝛼)
    (λ v, +[v ◁ᵥ tracked_ty ty; v ◁ᵥ local_closer_ty κ κl ty pred])
    (λ post '-[(_, (N, γ, c))], λ mask π, ↑N ⊆ mask ∧
       ∀ v, pred (syn_abstract v) c → post -[v; (N, γ, c)] (mask ∖ ↑N) π).
```

- **Close** (local_inv.v:368):

```coq
Lemma typed_local_inv_close {𝔄 ℭ} p1 p2 (ty: type 𝔄) pred E L L' Il ϝ 𝛼 κ κl :
  llctx_release L κl L' →
  typed_ctx_instr E L (InvCtx (InvCtx_open κ :: Il) ϝ 𝛼)
    +[p1 ◁ᵥ tracked_ty ty; p2 ◁ᵥ local_closer_ty κ κl ty pred] GhostOp
    L' (InvCtx Il ϝ 𝛼) (λ _, +[])
    (λ post '-[v; (N, γ, c)], λ mask π, pred (syn_abstract v) c ∧ post -[] (mask ∪ ↑N) π).
```

### 3.3 `Send`, `SendUpd`, atomic invariants, spawn

- **`local_inv_ty_send : Send ty → Send (local_inv_ty ty pred)`.** `Send` is the thread
  equivalence of `ty_gho_own` (type.v:1604), so it is by `setoid_rewrite` under the
  existential of `C`.
- **Delete `SendUpd`** (type.v:1617) and `send_send_upd`, and every `SendUpd` instance
  (grep: fixpoint.v 2, mod_ty.v 1, own.v 1, pcell.v 1, pptr.v 1, slice_ty.v 2, struct.v 5,
  sum.v 2, tracked.v 1, local_inv.v 2, ref_send_sync_tests.v 5). minirust-memory-model.md
  "Send as a thread-equivalence / Design" says every structural `SendUpd` instance has a
  `Send` twin.
- **`spawn_type`** takes `Send` (spawn.v).
- **`atomic_inv_ty`** cases on `Send ty` (atomic_inv.v, 20 occurrences). With an
  equivalence, `change_tid_in/out` are rewrites, not updates. Their `lctx_ictx_alive`
  premises (for the guards of `change_tid`) can probably go **(expected; decision O13)**.

### 3.4 Soundness sketch

1. **Open.**
   - The bump gives `L'`, `open_toks κl` and `□(open_toks κl &&> @[κ])`.
   - From `p ◁ᵥ &shr{κ} (local_inv_ty …)` (persistent sharing predicate): `&{κ,i} C`,
     `cna_inv γ tid N (idx_bor_tok i)` and the guard of `cna_active γ`.
   - `cna_inv_acc_with_lifetime_guard` (util/cancellable.v:69) at `G := open_toks κl` (the
     guard composed with the active guard by `guards_transitive_right`, as today
     local_inv.v:330ff) gives `idx_bor_tok i`, the `cna_closer` and `G` back. It registers
     `κ` in `cna_lifetimes` (the invariant context `InvCtx_open κ`, as today).
   - `llftl_bor_idx_acc_guarded` at the same `G` gives `▷ C` and the closer, which keeps
     `G`.
   - Strip the later with `£` from the time receipt of the `&shr` value (as today), and
     produce `tracked_ty ty` from `C`.
   - `L'` is returned. That `L` must be returned whole is now satisfied by the *new* `L'`;
     the tokens are elsewhere.
2. **Close.**
   - The borrow closer with `▷ C` (built from the tracked value and `pred`) gives
     `idx_bor_tok i ∗ open_toks κl`.
   - `cna_close` (util/cancellable.v:93) gives back the pool mask and unregisters `κ`.
   - `llctx_release_sound` gives `L'`.
3. **`endlft`.**
   - Each bumped element has count ≥ 1 while the closer exists, so it cannot be the head
     of a `type_endlft`.
   - The borrow `&{κ,i} C` is never inherited while open, since its lifetime stays alive.
   - After the close, `type_endlft` of an element of `κ` makes `C` go back to the lender.
     The lender of `ty_share`'s borrow is the owner who shared the invariant; after `κ` the
     owner owns the contents again.
4. **`Send`.** Sending a `local_inv_ty` sends its contents (`Send ty`). An outstanding
   share cannot be sent: `&shr{κ} (local_inv_ty …)` is not `Send` (`shr_send` needs
   `Sync`, and `local_inv_ty` has no `Sync`). The closer value has no `Send` instance (its
   ownership mentions `tid`). So the thread-local invariant never changes threads.

### 3.5 Comparison with options A–E (minirust-memory-model.md "Design analysis …")

- **A (keep).** Rejected: keeps `SendUpd`.
- **B (scoped open).** Sound with existing primitives, but changes the rule shapes to a
  block and forbids early exits. The counting design keeps today's non-scoped open/close
  shapes.
- **C (lending lifetime context).** This plan is a refined C. Instead of "elements are
  whole or lent, and `I` records the frozen elements", there are:
  - per-element counts in `L` (syntactic, so `type_endlft`'s condition is the pattern);
  - guard-based tokens from a storage protocol (no half-and-guard bookkeeping in `L`);
  - the closer, not `I`, holding the tokens.

  The cost estimate of C ("changes `llctx_elt_interp` and every proof that frames `L` or
  takes its tokens: `type_newlft`, `type_endlft`, the call rules, and the ~25 files that use
  `llctx_interp_make_guarded`") shrinks: `make_guarded` keeps its statement, and only the
  begin/end sites (§1.4) change.
- **D (new lifetime-logic primitive).** Not needed. The "registry consulted by `llftl_end'`"
  is replaced by the typing-level count, and the storage protocol lives outside the
  lifetime logic.
- **E.** Not needed.

---

## 4. Staged plan

Each stage ends with a clean build and a commit (memory: commit after a clean build).

### Stage A: counting in the lifetime context

About 1000–1300 lines; medium risk; files:
- `src/guarding/lib/counting.v` (port, about 240 lines; or the keyed protocol directly);
- `typing/lft_count.v` (new: keyed protocol, `lcnt_ctx`, `open_count`, `open_tok`, laws);
- `typing/lft_contexts.v`;
- `typing/programs.v` (`typed_ctx_instr`, `type_newlft`/`type_endlft` proofs,
  `type_let/seq_with_inv`);
- `typing/function.v` (`type_call_iris'` proofs);
- `typing/spawn.v`;
- `typing/soundness.v` (`lcntGpreS`, allocation);
- the `typeG`/`typeGS` class list (wherever `frac_logicG` is registered).

Statement changes:
- `llctx_elt` (adds the count);
- notation `κ ⊑ₗ{n} κl`;
- `llctx_elt_interp`, `llctx_interp` (redefined);
- `llctx_interp_timeless`, `llctx_elt_interp_timeless` deleted;
- `lctx_lft_alive_local` generalized (`κ ⊑ₗ{n} κs ∈ L`);
- `typed_inv_instr` becomes a notation for `typed_ctx_instr`;
- `type_let_with_inv`/`type_seq_with_inv` (`L'`);
- new: `lctx_lft_alive_count` (+ hints), `llctx_release`, `llctx_elt_new/end`, `lft_open`.

Unchanged statements: `type_newlft`, `type_endlft`, `llctx_interp_make_guarded`,
`lctx_lft_alive` and its lemmas, `lctx_lft_incl`, every place rule, the 17 example files
that use `Newlft`/`Endlft` and the 45 that mention `⊑ₗ` **(expected)**.

Risks:
- the keyed mixin (fallback O1(b));
- hidden uses of `Timeless (llctx_interp L)`: compile errors, fixed with a helper lemma
  "`L ⊣⊢ lcnt_ctx ∗ Lt`, `Timeless Lt`".

Test: a scratch derivation that opens and returns a token and ends the lifetime.

### Stage B: `Send` for `local_inv_ty`; delete `SendUpd`

About 700–1000 lines touched, net deletion; low-medium risk. Files:
- `typing/local_inv.v` (rewrite; `dg_tok` util deleted);
- `typing/type.v` (`SendUpd` deleted);
- the files with `SendUpd` instances (§3.3);
- `typing/atomic_inv.v`, `typing/spawn.v`;
- `typing/ref_send_sync_tests.v`;
- design_docs/interface.md (regenerated).

Statement changes:
- `local_inv_ty_send_upd` becomes `local_inv_ty_send`;
- `typed_local_inv_open/close` (premises and `L'`; `local_closer_ty` gets `κl`);
- `typed_local_inv_destroy` (premise dropped);
- `spawn_type` and `atomic_inv_ty_*` (`Send` for `SendUpd`).

Example: a new `examples/local_inv.v` (alloc, share, open from `&shr`, close, end the
sharing lifetime, destroy; and `spawn` of a `local_inv_ty`). There are no local-invariant
examples today (minirust-memory-model.md).

### Stage C: `OpenedLty` v1

About 2500–3500 lines; medium-high risk. Files:
- `typing/ltype.v` (constructor, `opened_node`, the Fixpoint cases, laws such as
  `opened_node_mono` and `opened_node_nval`);
- `typing/lpath.v` (`POpened`, all `pctx_*` functions, the fold/uok/plug lemmas; 56 `PUniq`
  occurrences as the guide);
- `typing/lty_wf.v`;
- `typing/pctx_acc.v` (the `POpened` access case, mirroring `POwn`);
- `typing/place_read.v`, `place_share.v`, `place_res*.v`, `place_resolve.v`,
  `place_write.v` (`pctx_noopen`, `pctx_wty_strong_same`);
- `typing/uniq_util.v` (`uniq_body_open`/`uniq_body_close` semantic lemmas);
- new `typing/place_opened.v` (open/close rules);
- `examples/opened_uniq.v`.

Risks:
- the lazy payload at open (it must run inside the opening instruction);
- the stored closer under `▷^m` in nested positions;
- the exact pin halves.

For scale, the `Moved` addition touched 49 occurrences; a pointer node like `UniqLty` has
about 150 `UniqLty` and 150 `PUniq` occurrences.

### Stage D (optional): compound open/close (RR's `CoreableLtype` analogue)

About 1000–1500 lines; high risk. Opening `UniqLty lt κ` at a compound state and closing an
owned compound `lt'` with blocked leaves back into `cpd_gbody`, with `pat_ok` conditions.

### Stage E (optional, future)

- index-changing writes below `&uniq` (heterogeneous node, new syn type);
- user invariant types (a subset type `{x | P x}` opened below `&uniq`: with v1 already
  possible as unwrap and rewrap through same-index conversions);
- the follow-up O9 (drop the cancellable-invariant lifetime bookkeeping).

---

## 5. Decisions for the user

- **O1. Counting construction.**
  - (a) one global storage protocol keyed by the element (§1.3);
  - (b) one instance per element, its gname in the element syntax;
  - (c) one instance per element plus a global gname map, needing a strong `llftl_begin`
    (lifetime-logic change).

  **Recommended: (a).** No syntax change beyond the count, no lifetime-logic change;
  (b) is the fallback.
- **O2. Where the persistent part lives.**
  - (a) a conjunct `lcnt_ctx` of `llctx_interp`, dropping its `Timeless` instance;
  - (b) inside `llft_ctx` (lifetime_full.v change);
  - (c) a new persistent context in every judgment.
  - **User decision (2026-11-13): a separate persistent ctx proposition `lcnt_ctx`, alongside `llft_ctx`/`proph_ctx`/`uniq_ctx` (assumed by the judgments the same way), not inside `llctx_interp`; `llctx_interp` keeps its `Timeless` instance.**

  **Recommended: (a).** It is local to `lft_contexts.v`.
- **O3. Token granularity.**
  - (a) per element, bumping the element and its parents, with the list `κl` recorded
    syntactically (RR);
  - (b) one token per lifetime that stores the parents' tokens in the protocol, which
    forbids ending a parent before its children.

  **Recommended: (a).**
- **O4. Judgment for `L`-changing instructions.**
  - (a) `typed_ctx_instr` with `L'`, `typed_inv_instr` as a notation;
  - (b) a separate judgment only for the new rules.

  **Recommended: (a).**
- **O5. Index of the opened node.**
  - (a) same index, combined node `OpenedLty lt ty κ κl : lty (uniq_borₛ 𝔄)`;
  - (b) heterogeneous, with a new syn type `opened_uniqₛ 𝔄c 𝔄`;
  - (c) a box-like node `lty (at_thin_ptrₛ 𝔄)` plus a ghost closer value (Verus style, with a
    location-equality obligation in the spec).

  **Recommended: (a) now, (b) as stage E if index-changing writes below `&uniq` are
  needed.**
- **O6. Closing.**
  - (a) v1: only from `OfTy ty` (no blocked leaves);
  - (b) v2: with blocked leaves into a compound state.

  **Recommended: (a) first; (b) only when an example needs it** (reborrow while opened and
  return at the outer lifetime).
- **O7. Opening.**
  - (a) v1: only a folded referent `UniqLty (OfTy ty) κ` (fold first with the existing
    rules);
  - (b) any compound referent.

  **Recommended: (a).**
- **O8. Strong writes below opened.** Same index only (`pctx_wty_strong_same`, `Moved`), and
  index-changing writes stop at `POpened` (`pctx_noopen`). **Recommended: yes**, with O5(a).
- **O9. Shared local invariant.**
  - (a) keep the cancellable-invariant pool and `InvCtx_open`/`cna_lifetimes`;
  - (b) follow-up: with destroy trivial (and atomic invariants redesigned the same way, own
    = contents), no shared invariant is ever cancelled, so plain `na_inv` suffices and
    `cna_lifetimes`, `iκs` and `lctx_ictx_alive` could be deleted.

  **Recommended: (a) in this plan, (b) as a separate design pass.**
- **O10. `local_invₛ` value shape.**
  - (a) keep `(N, (γ, γt, d1), c)` with the middle unused;
  - (b) simplify to `(N, c)` (syn_type.v:86, 122, 429, 571; `local_closer_ty`).

  **Recommended: (b)** (eager deletion), unless the closer needs `γ` in its value (it does
  not: the closer owns the names).
- **O11. Extra `type_endlft` side condition `lctx_ictx_alive E L I`** (the earlier
  proposal). **Recommended: no.** The count makes it unnecessary.
- **O12. Opened at `Owned` mode** (RR's unfolded invariants in locals). **Recommended: no.**
  Owned places allow strong updates.
- **O13. Atomic invariants after `SendUpd` is gone.** Switch `atomic_inv_ty` to `Send` and
  drop the `lctx_ictx_alive` premises of `change_tid_in/out` users if the equivalence makes
  them rewrites. **Recommended: yes**, in stage B, if the proofs confirm it.
- **O14. Lifetime monotonicity of the shared local invariant (found at the start of stage B).**
  `ty_shr_lft_mono` takes inclusions with laters, and an indexed borrow can only be held
  open through a laterless guard (status section, stage B). Options:
  - (a) **Later-tolerant inclusions in the lifetime logic.** Store each outlives-registry
    entry with its later count `n` and `£n` prepaid credits; the credits are spent only in the
    refuted branch when a lifetime ends, as `guarded_bor.v` already does for its lends.
    Derive `llftl_bor_idx_acc_guarded_later : Timeless G → £n -∗ … (G &&{↑NllftG; n}&&>
    @[κ]) -∗ G ={E}=∗ ▷ P ∗ (▷ P ={↑Nllft}=∗ idx_bor_tok idx ∗ G)` (with `£n` at the close
    too, if the close re-checks the inclusion) and an `idx_bor` variant whose inclusion has
    laters. This is surgery in `lifetime_internals/` (`augment_outlives.v`, `inv.v`,
    `expire_lt.v`, `unborrow.v`) and `lifetime_full.v`. Medium-high risk; I estimate
    300–600 lines (expected). Then §3 goes through as planned, with
    `ty_shr κ := ∃ κ0 i γ, (@[κ] &&{↑NllftG; g}&&> @[κ0]) ∗ &{κ0,i} C ∗ cna_inv γ tid N
    (idx_bor_tok i) ∗ (@[κ0] &&{↑NllftG}&&> ▷ cna_active γ)`. The open pays `£g` from the
    time receipt of the `&shr` value.
  - (b) Restrict `ty_shr_lft_mono` to laterless inclusions (`n = 0`). This reverts a
    deliberate design: `uniq_bor`'s laters-into-`g` and protocol.v's sharing through a
    ghost guard would need another mechanism. High cost; not recommended.
  - (c) Keep today's model (the invariant is allocated at `alloc`; ownership is
    `cna_inv`; `SendUpd` stays). Stage B then shrinks to O9–O11's bookkeeping (counts on
    open/close, no `lctx_ictx_alive` on open), and `Send` for `local_inv_ty` is dropped as a
    goal.
  - (d) Scoped open (minirust-memory-model.md option B). The borrow must still be held
    open across the block's instructions, so it has the same problem as §3. Not a way
    out.

  **Recommended: (a)**, as a separate sub-stage B0 (lifetime logic only, with its own
  tests in `lifetime_special_tests.v`) before stage B. It is the only option that keeps both
  the plan's model and the later-tolerant lifetime monotonicity. Fallback: (c).

---

## 6. Checked and expected

**Checked:**
- `counting.v` compiles against `src/guarding` (one import changed);
- `co_counter_guard`, `own_counter_timeless`, `own_ref_timeless`, `co_alloc_ref`
  (`/tmp/olty/cnt_ext.v`);
- `ownI` is not `Timeless`;
- the accessor signatures (lifetime_full.v:2007, 2028; proph_bor.v:771) and
  `guards_include_pers` (guard.v:1146);
- `uniq_prvar_irrel`;
- the grep counts for uses;
- today's `typed_local_inv_open` does not use its `lctx_ictx_alive` premise;
- RR's count lemmas and `type_endlft` (lft_contexts.v:740–1056, program_rules.v:3339).

**Expected:**
- the keyed mixin and its laws;
- the new proof of `llctx_interp_make_guarded`;
- the absence of other `Timeless (llctx_interp L)` uses;
- the open/close proofs of §2.6 (lazy payload, pin halves);
- `ty_shr_guard_proph` for `local_inv_ty`;
- atomic invariants without `change_tid` updates;
- the stage sizes.


## User decisions (2026-11-13)
- O2: separate persistent ctx `lcnt_ctx` (see O2 above).
- O7: **(b)** — opening must work for any `UniqLty lt κ`, not only `OfTy` (stage D's compound open moves into v1). Consequence: closing must accept a compound `lt'` too (with `lty_uok URoot lt'`), including blocked leaves inherited from the opened referent (O6 (b), the Coreable-like close), since a referent opened with blocked leaves can only be closed with them.
