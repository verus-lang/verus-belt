# Simplifying `pctx_res` and the write rule: design

Status: 2026-11-30. Designed on branch `simplify-res-write-design` (from `memory-model` at
0ff090aa); D1–D7 approved with the recommendations (D7: optional); implemented on branch
`simplify-res-write` (stages R1–R3, W1–W5; W6 not done), see §7 for the deviations. Names
follow the renames on `memory-model` (`Blocked` → `UniqBlocked`, `lty_fg` → `lty_forget`).
References `typing/…` are `src/lambda_verus/typing/…`; line numbers are at 0ff090aa.

The user's request: (1) `pctx_res` should not treat the opened case specially; the places that
can be resolved should be given by a simple induction on the place context. (2) The write rule
should overwrite any place, compound places included, provided it has no blocked place
(`UniqBlocked`, `ShrBlocked`, `RsvBlocked`; the user counts all three as "blocked") that is not
behind a pointer, instead of the special cases `OfTy`, `Moved`, `OfRes` of `pctx_wty`.

Summary:
- Resolution. The lifetime premise of `pctx_res_open` can be dropped by the mechanism that made
  the move rules lifetime-free (the outer token flag (F), `pctx_olft_movable_guard`). The four
  equalities and inclusions are facts about `lt`/`lt'` that every `lty_res` instance satisfies
  by computation; they move into the `lty_res` record. The extra step stays (it pays for the
  access) but can be made uniform. Then the places that can be resolved are exactly
  `PctxMovable K` (the fixpoint `pctx_gmovable`, `typing/lpath.v:684`), and the rule takes
  `PctxVRoot K`, `PctxMovable K` and an `lty_res` at the hole. `pctx_res` goes away; the root
  (a unique borrow value, `vroot_res`) gets its own rule.
- Writes. The user's condition is already a predicate: `lty_forget` (`typing/place_forget.v:43`,
  the side condition of `type_forget_place_instr`): "no blocked, shared-blocked or
  reserved-blocked leaf outside the pointees of its pointers". `pctx_wty` becomes two
  constructors: the same folded type (`ty' = lty_fold lt`) at any writable hole, and a strong
  update on an owned path without sums, both for any `lt` with `lty_forget lt`. The statements of
  `type_write_place_instr`, `type_write_place_nocell_instr` and the memcpy rules do not change.
  One case needs a new lemma: a compound place that is the whole referent of a unique borrow
  that is not opened (its hole is in `Uniq` mode). It is the hardest stage.
- Soundness. The condition is right. `ShrBlocked` (frozen memory) and `RsvBlocked` (a
  reservation, which allows shared reads) must be excluded, and `lty_forget` excludes them. What
  is behind pointers is leaked, as `type_forget_place_instr` (proved) already does. The cost
  of opened nodes, which `lty_forget` allows, is in §2.4.

## 1. Resolution (`pctx_res`)

### 1.1 Current definition

`typing/place_res_rslv.v:707`:

```coq
Inductive pctx_res `{!typeG Σ} (E: elctx) (L: llctx) :
    ∀ {𝔅 𝔄}, pctx 𝔅 𝔄 → lty 𝔅 → lty 𝔅 → nat →
      (~~𝔅 → blk_map → lpath → proph_asn → Prop) → Prop :=
| pctx_res_root {𝔅} (lt lt': lty 𝔅) k Φ :
    vroot_res E L lt lt' k Φ → pctx_res E L PHole lt lt' k (λ x ζm _, Φ x ζm)
| pctx_res_own {𝔅 𝔄'} n (K: pctx 𝔅 𝔄') `{!PctxOwnedPath K} (lt lt': lty 𝔅) k Φ :
    lty_res E L lt lt' k Φ → pctx_res E L (POwn n K) lt lt' k Φ
| pctx_res_open {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt lt': lty 𝔅) k Φ :
    lctx_lft_alive E L (pctx_alv K lt) → lty_fold lt' = lty_fold lt →
    (∀ x ζm q, lty_rfn lt' x ζm q = lty_rfn lt x ζm q) →
    pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) →
    pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt) →
    lty_res E L lt lt' k Φ → pctx_res E L K lt lt' (S k) Φ.
```

The rule (`typing/place_res_rslv.v:749`):

```coq
Lemma type_resolve_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxMovable K}
    (lt lt': lty 𝔅) k Φ e :
  pctx_res E L K lt lt' k Φ → (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos K) lt lt' →
  place_resolve.skipn k = e →
  typed_instr E L I +[p ◁ₗ pctx_plug K lt] e (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[x], λ mask π, Φ (pctx_get K x.1) x.2 (pctx_vpath K) π → post -[x] mask π).
```

The three cases of the proof:
- the root: `vroot_res` on `vroot_own`;
- an owned path: the frame lemmas (`vroot_bown_gplug_open`, `vroot_bframe_change`,
  `vroot_bown_gplug_close`) without an access;
- the opened case: the access `vroot_bacc_gen` (guard `@[pctx_ulft K lt]`, obtained from the
  alive premise), a first `Skip` for its credits `£(pctx_vacc_cred K D)`, then `lty_res`, then
  the closer `pctx_vbcloser_gen` (`typing/pctx_acc.v:2897`).

The `lty_res` record (`typing/place_res_rslv.v:105`) has the fields `lty_res_size`,
`lty_res_nrc`, `lty_res_wit`, `lty_res_bmask` and `lty_res_upd`. Its instances:
- `lty_res_ofty` (:142): `OfTy ty ↦ OfRes ty`, 1 step;
- `lty_res_struct` (:236): fieldwise, the sum of the fields' steps;
- `lty_res_uniq_leaf` (:530), `lty_res_uniq_shr` (:555), `lty_res_uniq_cpd` (:581):
  `UniqLty lt κ ↦ ResUniqLty lt κ`, 1 step.

`vroot_res` (:617) has three instances, for a unique borrow at the root (:644, :658, :672).

Uses (all in examples; no library file uses `pctx_res`; `pctx_res_view_of_wf` in
`place_read.v`/`place_share.v` is unrelated):

| file:line | case |
|---|---|
| `examples/place_res.v:86`, `:228` | `pctx_res_own` (`POwn _ PHole`), `lty_res_struct` / `lty_res_impl` |
| `examples/place_rules.v:121` | `pctx_res_root`, `vroot_res_uniq_cpd` |
| `examples/place_res_root.v:61` | `pctx_res_root`, `vroot_res_uniq_leaf` |
| `examples/resolve_opened.v:51`, `:99` | `pctx_res_open` (`[done|solve_typing|done|done|done|done|]`) |
| `examples/untested_paths.v:62`, `:128`, `:215`, `:307` | `pctx_res_own` |
| `examples/untested_paths.v:384` | `pctx_res_root`, `vroot_res_uniq_shr` |

Interface: `tools/interface/manifest.txt:899` (`print pctx_res`), `:900` (`print lty_res`),
`:901`, `:1011` (`check type_resolve_place_instr`, whose comment mentions `pctx_res_open`),
`:145` (`!assumptions … resolve_whole`, whose comment mentions `pctx_res_open`).

### 1.2 Why the moves needed no lifetime, and why the same holds here

The move rules `type_move_place_instr` (`typing/place_own.v:684`) and
`type_memcpy_move_place_instr` (`typing/place_memcpy.v:234`) take `PctxVRoot K` and
`PctxMovable K` and have no lifetime premise. Two steps made them lifetime-free
(`design_docs/move-no-alive.md`):

1. **§1: no `ty_lft` in accesses.** At each `PUniq κ` the access needs `@[κ]` (to open the
   borrow) and `@[ty_lft]` of the referent's folded type. The second comes from the persistent
   `κ ⊑ ty_lft ty` that the uniq node keeps outside its borrow. So `pctx_ulft` (the folded
   types' lifetimes) is replaced by `pctx_blft K` (the borrow lifetimes).
2. **§5–§7: the outer token flag (F).** Opening a sub-place at keys `κl` issues two copies of
   `lft_open κo κl` (`lctx_lft_alive_count`, two units per count). One copy stays in the
   opened node, for the lender's vacuity argument (`opened_bnode_dead`). The other is held by
   the outermost enclosing unique borrow node outside its body (`utok false`, flag `o = false`
   of `ltype_own_ogcp`), or by the hole when the access reaches it at `o = false`. Every uniq
   node keeps `oincl κ p` (`κo ⊑ κ` for the opened nodes below it). So the outer tokens give
   `@[κ]` for every `PUniq κ` above the first `POpened` without opening anything.
   `pctx_olft K o` (`typing/pctx_acc.v:192`) is the lifetime the access still needs; it is
   `static` when every `PUniq` on the path is followed by a `POpened`, i.e. exactly under
   `PctxMovable K` (`pctx_olft_movable`, `pctx_olft_movable_guard`, `typing/pctx_acc.v:546–553`).
   The access lemma `vroot_bacc_gen_olft` (`typing/pctx_acc.v:3161`) takes a guard of
   `@[pctx_olft K false]`.

The opened case of `type_resolve_place_instr` uses the same access, at the same kind of
position (`PctxMovable K`, the hole in `Owned` mode, `o = false`). Only the guard is taken from
the old premise, through `vroot_bacc_gen` and `pctx_alv_noshr`. With `vroot_bacc_gen_olft` and
`pctx_olft_movable_guard` the guard is free, as in `wp_vplace_macc` (`typing/place_own.v:618`)
and `type_forget_place_instr` (`typing/place_forget.v:395`). The `lty_res` instances keep their
own premises. For example, `lty_res_uniq_leaf` needs the lifetime `κ` of the nested borrow it
resolves, which is a premise of the instance, not of the path. **So
`lctx_lft_alive E L (pctx_alv K lt)` can be dropped.**

### 1.3 The other premises of `pctx_res_open`

They are the premises of the access closer `pctx_vbcloser_gen` that an `lty_res` does not
provide:

| closer premise | provided now by | proposal |
|---|---|---|
| `lty_hok K lt'` | `lty_wf_to` (rule premise) | unchanged |
| `lty_fold lt' = lty_fold lt` | premise | new field `lty_res_fold` |
| `lty_size lt' = lty_size lt` | `lty_res_size` | trivial (`lty_size` depends only on `𝔄`); drop the field |
| `prfn_rsv r ζl → prfn_rsv r' (ζl ++ [])`, `prfn_pmeta r' = prfn_pmeta r`, `⟨sem_pmeta …⟩` | the refinement equality | new field `lty_res_rfn` |
| `hole_ok` (same bytes and marks) | `lty_res_upd`, `lty_res_bmask` | `lty_res_bmask` and `lty_res_wit` follow from `lty_res_rfn`; drop them |
| pattern: `pat_blk_lfts ⊆ ∧ pat_okeys ⊆` (or `pat_mix`) | two premises | new field `lty_res_pat` |
| credits `£(pctx_vacc_cred K D)` | the extra step (`S k`) | stays (§1.5) |

Every instance satisfies the new fields by computation:
- `OfTy ty ↦ OfRes ty`: `lty_fold` is `ty` for both, `lty_rfn` is `inl (PlaceIn x)` for both,
  `lty_pat` is `PatLeaf` for both (`typing/lpath.v:119`, `typing/ltype.v:233`, `:359`).
- `UniqLty lt κ ↦ ResUniqLty lt κ`: both fold to `uniq_ty κ (lty_fold lt)`, have the same
  `lty_rfn` expression (`inr (uniq_bor_thin_ptr x, lty_rfn lt … (false :: q), uniq_bor_ξi x)`), and
  have the pattern `PatUniq (lty_pat lt)`.
- `lty_res_struct`: fieldwise from `fields_res`.

§7.6 of `move-no-alive.md` rejected option (c) (a field of `lty_res`) as "larger, the same
information". Now that the goal is a uniform rule it is the right place: it is proved once per
instance (five instances, each by `done` or by a fieldwise induction), and no example has to
discharge these premises again.

### 1.4 Proposal: the rules

```coq
(* typing/place_res_rslv.v *)
Record lty_res `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt lt': lty 𝔄) (k: nat)
    (Φ: ~~𝔄 → blk_map → lpath → proph_asn → Prop) : Prop := LtyRes {
  lty_res_fold : lty_fold lt' = lty_fold lt;
  lty_res_rfn : ∀ x ζm q, lty_rfn lt' x ζm q = lty_rfn lt x ζm q;
  lty_res_pat : pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧
    pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt);
  lty_res_nrc : lty_nrc lt' = lty_nrc lt;
  lty_res_upd : (* unchanged *) …
}.

(** The root of a place rooted at a value (a unique borrow value). *)
Lemma type_resolve_vroot_instr {𝔅} E L I p (lt lt': lty 𝔅) k Φ e :
  vroot_res E L lt lt' k Φ → lty_wf_to (pctx_pos PHole) lt lt' →
  place_resolve.skipn k = e →
  typed_instr E L I +[p ◁ₗ lt] e (const +[p ◁ₗ lt'])
    (λ post '-[x], λ mask π, Φ x.1 x.2 π → post -[x] mask π).

(** The hole of [K]: any position a leaf can be moved out of ([PctxMovable]: an owned path,
    or the contents of an opened node below the innermost unique borrow). *)
Lemma type_resolve_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxMovable K}
    (lt lt': lty 𝔅) k Φ e :
  lty_res E L lt lt' k Φ → (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos K) lt lt' →
  place_resolve.skipn (S k) = e →
  typed_instr E L I +[p ◁ₗ pctx_plug K lt] e (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[x], λ mask π, Φ (pctx_get K x.1) x.2 (pctx_vpath K) π → post -[x] mask π).
```

The positions that can be resolved are then given by one structural induction on `K`,
`pctx_gmovable` (`typing/lpath.v:684`): owned steps keep the flag, `PUniq` clears it,
`POpened` sets it, `PShr`/`PResUniq` fail. The opened case is not special. In the statement it
is just one of the movable positions. In the proof it is the access, which the owned path does
not need (an internal case split; or the owned path also goes through `vroot_bacc_gen_olft`,
whose `POwn` case is `vroot_bacc_own`).

Why exactly the movable positions: a resolution produces states that a lender cannot fold back
(`OfRes` has no ghost ownership; `ResUniqLty` has its referent shared into a view). These are
the dead states, and well-formedness allows them only at movable positions (the owned part of
a place, or opened contents). The same reason restricts `Moved` (`pctx_movable_equiv`). The
premise `lty_wf_to (pctx_pos K) lt lt'` stays: it still excludes, for example, a `ResUniqLty`
where the position does not allow one (`wp_res`). That depends on the position, not on the
instance.

`pctx_owned_movable` (:723) stays; it is how an owned path gives `PctxMovable`, and it is
computed.

Whether `type_resolve_place_instr` can take just `PctxMovable K` and an `lty_res` at the hole:
yes, for `PctxVRoot K` (every hole below the root pointer). It cannot for `K = PHole`, where
the place is the value itself (`vroot_own`, a different interpretation). Hence the second
rule, or the two-constructor inductive of option D1 (b).

### 1.5 The extra step

The access needs `£(pctx_vacc_cred K D)` before `lty_res_upd` runs, since `lty_res_upd`
consumes the hole's ownership at once. `ctask` hands out credits only after each step, so the
credits come from one more step. This is a cost of the access, not of opened nodes, so it is
uniform across positions (D2). Removing the step would mean changing `lty_res_upd` so that it
takes the ownership after its first batch of credits. That changes the shape of the record,
and fails for `k = 0` (a struct without fields). It is not worth it.

### 1.6 Impact on examples

- `resolve_opened.v:51`, `:99`: drop the line `apply pctx_res_open; [done|solve_typing|done|…]`.
  The step count is already `S k` (2).
- `place_res.v:86`, `:228` and `untested_paths.v:62`, `:128`, `:215`, `:307` (owned paths):
  drop `apply pctx_res_own; [done|]`. Under D2 (a), add one `Skip` to the program at each site
  (6 program edits). Under D2 (b), no program change.
- `place_rules.v:121`, `place_res_root.v:61`, `untested_paths.v:384` (root):
  `type_resolve_vroot_instr` instead of `type_resolve_place_instr … PHole`, and drop
  `apply pctx_res_root`.
- Manifest: remove `print pctx_res` (:899), add `check type_resolve_vroot_instr`, update the
  comments at :1011 and :145, regenerate the interface report.

## 2. Writes (`pctx_wty`)

### 2.1 Current definition

`typing/place_write.v:59`:

```coq
Inductive pctx_wty {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    ∀ {𝔅' 𝔄'}, lty 𝔅 → type 𝔅' → pctx 𝔅' 𝔄' → (~~𝔄 → ~~𝔅' → ~~𝔄') → Prop :=
| pctx_wty_same (ty: type 𝔅) : pctx_wty K (OfTy ty) ty K (pctx_set K)
| pctx_wty_strong (ty: type 𝔅) {𝔅'} (ty': type 𝔅') :
    pctx_owned K → pctx_nosum K → ty_bsize ty' = ty_bsize ty → ty_align ty' = ty_align ty →
    syn_kind 𝔅' = syn_kind 𝔅 → pctx_wty K (OfTy ty) ty' (pctx_retype K 𝔅') (pctx_reset K)
| pctx_wty_moved (ty: type 𝔅) : pctx_wty K (Moved ty) ty K (pctx_set K)
| pctx_wty_moved_strong (ty: type 𝔅) {𝔅'} (ty': type 𝔅') :
    pctx_nosum K → ty_bsize ty' = ty_bsize ty → ty_align ty' = ty_align ty →
    syn_kind 𝔅' = syn_kind 𝔅 → pctx_wty K (Moved ty) ty' (pctx_retype K 𝔅') (pctx_reset K)
| pctx_wty_res (ty: type 𝔅) : pctx_wty K (OfRes ty) ty K (pctx_set K).
```

The helpers are `lty_wold` (:91; `False` for any other `lt`) and `lty_wres` (:101; `resolve`
for `OfTy`, trivial for `Moved`/`OfRes`, `False` otherwise).

The access `wp_vplace_wacc` (:404) splits by constructor and position:
- `OfTy`, same type: `wp_vplace_wacc_same` → `vplace_leaf_acc` (`typing/place_deep.v:57`), in
  both modes of the hole. In `Uniq` mode (the hole is the whole referent of the innermost
  borrow, `pctx_uend K = Some κ`) it opens the leaf's `uniq_body` and runs its payload with
  `@[ty_lft ty]`.
- `OfTy`/`Moved`, strong, and `Moved`/`OfRes` on an owned path: `wp_vplace_wacc_own` (:270),
  frame lemmas, any leaf `lty_lnode lt` without blocked leaves.
- `Moved`/`OfRes` in opened contents: `wp_vplace_wacc_dead` (:202), the access
  `vroot_bacc`, closer with `OfTy ty`.

Users of `pctx_wty`: `wp_write_place` (:505), `type_write_place_instr` (:579),
`type_write_place_nocell_instr` (:604), `type_memcpy_copy_place_instr`
(`typing/place_memcpy.v:126`), `type_memcpy_move_place_instr` (:234). Constructor uses in
examples (43 files): `pctx_wty_same` 55, `pctx_wty_strong` 24, `pctx_wty_moved` 20,
`pctx_wty_res` 4, `pctx_wty_moved_strong` 2.

### 2.2 The side condition: `lty_forget`

`typing/place_forget.v:43`:

```coq
Fixpoint lty_forget {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OfTy _ | Moved _ | OfRes _ | ShrLty _ _ | UniqLty _ _ | ResUniqLty _ _ | OwnPtrLty _ _ => True
  | GStructLty _ u lts => u = false ∧ (* each field: lty_sized ∧ lty_forget *) …
  | SumLty _ _ _ lt' | UnionFieldLty _ _ _ lt' => lty_sized lt' ∧ lty_forget lt'
  | OpenedLty lt' _ _ _ => lty_forget lt'
  | _ => False   (* UniqBlocked, ShrBlocked, RsvBlocked, SliceLty, ArrayLty, ConcatLty, AsSliceLty *)
  end.
```

This is the user's condition: it holds when no `UniqBlocked`/`ShrBlocked`/`RsvBlocked` node is
outside the pointees of the place's pointers. The pointer nodes (`OwnPtrLty`, `UniqLty`,
`ShrLty`, `ResUniqLty`) stop the recursion. It is already the side condition of
`type_forget_place_instr` (proved), which does the first half of an overwrite: drop the ghost
ownership, keep the bytes as plain bytes (`ltype_own_fg`, `typing/place_forget.v:354`, at any
flag `o`, and `ltype_obown_fgw` :266 for a byte witness). It has two more restrictions:
- sizes: struct fields, sum payloads and union fields must be sized. For a write the hole is
  sized (it has the type of the written value, or the same layout), and these follow from that.
- slice places (`ArrayLty`, `ConcatLty`, `SliceLty`, and `AsSliceLty`, an array viewed as a
  slice) are not supported. Only `AsSliceLty` can be the hole of a write (its type is an
  array). That is a gap (§2.6), not a soundness restriction.

Case by case, for an overwrite (the old place is forgotten, the new value is written over its
bytes):

| node of `lt` (not behind a pointer) | allowed | reason |
|---|---|---|
| `UniqBlocked ty α` | no | the memory is lent to a live reborrow, which may still write it |
| `ShrBlocked lt α` | no | the memory is frozen: shared references at `α` read it and rely on it not changing |
| `RsvBlocked ty α α'` | no | a two-phase reservation: shared reads are allowed until activation, and the reserved borrow will write it |
| `OfTy`, `OfRes`, `Moved` (junk bytes) | yes | owned bytes; the old value is resolved (`OfTy`) or forgotten |
| struct, sum, union field | yes, fieldwise | owned bytes; the union's other bytes are owned by the union node |
| `OwnPtrLty n lt'` (unfolded box) | yes, whatever `lt'` is | the pointer cell is overwritten; the pointee, blocked parts included, is leaked (not freed); a reborrow into it stays valid because the memory is never deallocated |
| `UniqLty lt' κ'` (unfolded `&uniq`) | yes, whatever `lt'` is | the pointer cell is overwritten; the borrow (and its body, blocked parts included) is leaked; see prophecies below |
| `ShrLty lt' κ'`, `ResUniqLty lt' κ'` | yes | the referent is not owned (shared, or a shared view) |
| `OpenedLty lt' ty κo κl` | sound; see §2.4 | its open tokens are lost |
| cells in the bytes | yes | dropped with `mem_cell_forget` (one later credit, the registry `gcells_ctx`), as in forget and in `lty_wold_resolve` |

**Prophecies.** An unfolded `UniqLty` that is dropped leaves its prophecy variable unresolved.
That is sound, and it is what `type_forget_place_instr` already does. An `OfTy (&uniq …)` leaf
overwritten with `resolve_keep_just`/no information also does it today. The lender of that
borrow (the place holding the `UniqBlocked κ'` leaf) is not affected: when `κ'` ends it gets the
body back through the borrow, with the prophecy control of the uniq protocol. Leaking the
borrower's half never lets anyone derive a false observation. The reborrows that are blocked
inside the dropped referent keep their own borrows and prophecies. The enclosing borrows
(when the hole is below `&uniq`s) see a new leaf state at the hole: its refinement is
`inl (PlaceIn y')`, which satisfies the closer's reservation condition for any list
(`prfn_rsv_in`), and its pattern is `PatLeaf`, whose blocked lifetimes and opened keys are
empty. The stale entries of the blocking map (`x.2`) for paths below the hole are never looked
up by the new leaf; a later borrow at the same path conses a new entry in front.

**Receipts.** The new place has no more blocked leaves than the old one, so the cumulative
receipts `⧗(lty_vnrc …)` of the old place cover the new one (monotonicity, as in forget).

### 2.3 Proposal: `pctx_wty` and the rule

```coq
(* typing/place_write.v *)
Inductive pctx_wty {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    ∀ {𝔅' 𝔄'}, lty 𝔅 → type 𝔅' → pctx 𝔅' 𝔄' → (~~𝔄 → ~~𝔅' → ~~𝔄') → Prop :=
(* Any place that owns its bytes, overwritten with a value of its folded type. *)
| pctx_wty_keep (lt: lty 𝔅) : lty_forget lt → pctx_wty K lt (lty_fold lt) K (pctx_set K)
(* On an owned path without sums, with a value of any type of the same layout. *)
| pctx_wty_retype (lt: lty 𝔅) {𝔅'} (ty': type 𝔅') :
    lty_forget lt → pctx_owned K → pctx_nosum K →
    ty_bsize ty' = lty_size lt → ty_align ty' = syn_align 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    pctx_wty K lt ty' (pctx_retype K 𝔅') (pctx_reset K).

Definition lty_wres {𝔅} (E: elctx) (L: llctx) (lt: lty 𝔅) (Φ: ~~𝔅 → proph_asn → Prop) : Prop :=
  match lt with OfTy ty => resolve E L ty Φ | _ => ∀ x π, Φ x π end.
```

The old constructors become one-line corollaries with their old names and statements, so the
43 example files do not change (D4):

```coq
Lemma pctx_wty_same (ty: type 𝔅) : pctx_wty K (OfTy ty) ty K (pctx_set K).          (* keep, I *)
Lemma pctx_wty_moved (ty: type 𝔅) : pctx_wty K (Moved ty) ty K (pctx_set K).
Lemma pctx_wty_res (ty: type 𝔅) : pctx_wty K (OfRes ty) ty K (pctx_set K).
Lemma pctx_wty_strong (ty: type 𝔅) {𝔅'} (ty': type 𝔅') :
  pctx_owned K → pctx_nosum K → ty_bsize ty' = ty_bsize ty → ty_align ty' = ty_align ty →
  syn_kind 𝔅' = syn_kind 𝔅 → pctx_wty K (OfTy ty) ty' (pctx_retype K 𝔅') (pctx_reset K).
Lemma pctx_wty_moved_strong (ty: type 𝔅) {𝔅'} (ty': type 𝔅') :
  pctx_owned K → (* NEW premise *)
  pctx_nosum K → ty_bsize ty' = ty_bsize ty → ty_align ty' = ty_align ty →
  syn_kind 𝔅' = syn_kind 𝔅 → pctx_wty K (Moved ty) ty' (pctx_retype K 𝔅') (pctx_reset K).
```

`pctx_wty_moved_strong` gets the premise `pctx_owned K`. The old proof derived it from the
place's well-formedness (`pctx_owned_of_wf_moved`: a `Moved` leaf with `pctx_nosum K` is on an
owned path). A lemma about `pctx_wty` alone has no well-formedness to derive it from. Its 2 uses
are on owned paths, where `done` closes it. (Alternative: keep `pctx_wty_moved_strong` as a
third constructor. That keeps a special case, against the request.)

The rules keep their statements:

```coq
Lemma type_write_place_instr {𝔅 𝔄 𝔅' 𝔄'} E L I p pb (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f Φ :
  pctx_wty K lt ty' K' f → lty_wres E L lt Φ → lctx_lft_alive E L (pctx_alv K lt) →
  typed_instr E L I +[p ◁ₗ pctx_plug K lt; pb ◁ᵥ ty']
    (pctx_vexpr K p <-{(ty_mty ty')} pb)
    (λ _, +[p ◁ₗ pctx_plug K' (OfTy ty')])
    (λ post '-[x; b], λ mask π, Φ (pctx_get K x.1) π → ∀ fb, syn_sbytes b fb →
      post -[(pctx_bset K' (f x.1 b) 0 fb, x.2)] mask π).
```

The same holds for `type_write_place_nocell_instr` (post with `syn_cfbytes b`) and the
destinations of `type_memcpy_copy_place_instr`/`type_memcpy_move_place_instr`. They become
stronger through `pctx_wty` and `lty_wres`; their text does not change. For a compound `lt`,
`lty_wres` gives nothing about the old value. To learn something, resolve first (at a movable
position) and then overwrite the resolved place (`OfRes`/`ResUniqLty` leaves are `lty_forget`).

The exact-bytes post is unchanged. The written bytes `fb` (`syn_sbytes b fb`) are recorded in
the records above the hole by `pctx_bset K' … 0 fb`, as for a leaf. The old bytes of the
compound place, and the records of its own inner unions, are gone with it: the new hole is a
leaf.

The proof of `wp_vplace_wacc`, by the mode of the hole:
- **Owned path** (`PctxOwnedPath`, also the strong case): `wp_vplace_wacc_own` with `lty_forget lt`
  instead of `lty_lnode lt ∧ lty_nrc lt = 0`, and `ltype_own_fg` for the old contents.
  `pctx_swf_of_wf_ns` needs `¬ lty_snode lt`, which `lty_forget` gives (no slice places).
- **`Owned` mode below unique borrows** (`pctx_uend K = None`, opened or not): generalize
  `wp_vplace_wacc_dead`. Access with `vroot_bacc_gen_olft`, forget the hole (`ltype_own_fg`),
  and close with `OfTy (lty_fold lt)` and `Some fb`. The closer's premises: the fold is equal
  by construction; `prfn_rsv_in`; `PatLeaf` is included in any pattern; `hole_cond (Some fb)`.
  This also covers what `vplace_leaf_acc` does today in `Owned` mode.
- **`Uniq` mode** (`pctx_uend K = Some κ`, the whole referent of a unique borrow that is not
  opened): `OfTy` as today (`vplace_leaf_acc`). A compound `lt` there is `cpd_own` (a protocol
  borrow, `typing/ltype.v:1836`) and must become `leaf_uniq` with the new value. That needs a
  new lemma, `cpd_overwrite_uniq` (stage W4), which combines:
  - the non-atomic opening of the compound body used by `pctx_acc_uniq_cpd` (its contents at
    `Owned 0`, `o = true`);
  - `ltype_own_fg` on the contents, then the store;
  - the second half of `cpd_fold_uniq_gen` (`typing/ltype.v:6142`): unreserve
    (`cpd_rtok_unreserve`), switch the body to its leaf state (`cpd_body_leaf`, `uniq_pc_upd`),
    and repackage as `ltype_own (Uniq κ ξi) (OfTy (lty_fold lt))`.

  `uniq_body`'s opening is already kept across the store in `vplace_leaf_acc`, so holding a
  body open across the store is not new. The risk is the unreserve with a non-empty reservation
  (blocked leaves behind pointers inside `lt`). `cpd_fold_uniq_gen` unreserves an arbitrary
  `ζl`, so it should go through.

The new place's well-formedness needs a small lemma:
`lty_wfg s lt → lty_forget lt → Sized 𝔅 → lty_wfg s (OfTy (lty_fold lt))`, as `lty_wfg_dead_ofty`
(:193). It also needs the `uok` of the lenders (an `OfTy` leaf folds) and `lty_hok K (OfTy _)`.

### 2.4 Opened nodes

`lty_forget (OpenedLty lt' …) = lty_forget lt'`. At a write position, an opened node can be in the hole
`lt` only below an unopened unique borrow (a field of a referent that was opened by
`type_open_vplace_instr`). It cannot be there on an owned path, and it cannot be in opened
contents (at most one opened node per path, `wp_op`). Behind a pointer inside `lt` there can be
opened nodes anywhere.

Overwriting it is sound: the contents (junk or not) are replaced by a valid value of the opened
node's type `ty` (= `lty_fold`), so the referent can be folded by its lender again. Both copies
of its open tokens (`lft_open_m`, and the outer copy at `o = false`) are dropped. The cost: the
counts of the keys `κl` in `L` can never return to 0, so those local lifetimes can never be
ended (`type_endlft` needs count 0). The rule becomes useless afterwards, but nothing unsound
follows. `type_forget_place_instr` behaves the same.

### 2.5 Lifetime premise

`lctx_lft_alive E L (pctx_alv K lt)` is unchanged, so no example changes. It could be weakened
(optional stage W6):
- in `Owned` mode the access only needs `@[pctx_olft K false]` (static at movable positions);
- in `Uniq` mode, `vplace_leaf_acc` runs the leaf's payload with `@[ty_lft ty]`, so there the
  folded type's lifetime is still needed.

So the weakest correct premise depends on the mode. A uniform weaker premise would be
`lctx_lft_alive E L (pctx_wlft K lt)`, with `pctx_wlft K lt := match pctx_uend K with Some _ =>
pctx_alv K lt | None => pctx_olft K false end` (a new printed definition). It is weaker than the
current premise. Not needed for the user's request.

### 2.6 What is still not covered

- `AsSliceLty` holes (an array viewed as a slice) and slice places: `lty_forget` is `False`. Fold
  first. Extending `lty_forget`/`ltype_own_fg` to slice places is separate work.
- Unsized holes: a typed store writes a sized value; `type_forget_oplace_uninit_gen_instr`
  covers unsized places on owned paths.
- `type_write_proj_instr` (`typing/place_proj_rules.v:99`) and `type_write_union_field_instr`
  (`typing/place_union.v:718`) are separate same-type leaf writes and are not changed.

## 3. Which statements change

| item | change | kind |
|---|---|---|
| `lty_res` (record, printed) | add `lty_res_fold`, `lty_res_rfn`, `lty_res_pat`; drop `lty_res_size`, `lty_res_wit`, `lty_res_bmask` (derivable) | **shape** (instances keep their statements) |
| `pctx_res` (printed) | deleted (D1 (a)), or two constructors (D1 (b)) | **shape** |
| `type_resolve_place_instr` | `PctxVRoot K` + `PctxMovable K` + `lty_res` instead of `pctx_res`; `skipn (S k)` (D2 (a)) | **shape**; weaker for the opened case |
| `type_resolve_vroot_instr` | new (the old `PHole` case) | new |
| `pctx_wty` (printed) | two constructors `pctx_wty_keep`, `pctx_wty_retype` | **shape** |
| `pctx_wty_same`, `pctx_wty_strong`, `pctx_wty_moved`, `pctx_wty_res` | become lemmas, same statements | none |
| `pctx_wty_moved_strong` | becomes a lemma with an extra premise `pctx_owned K` | **stronger premise** (2 uses, `done`) |
| `lty_wres` (printed) | trivial instead of `False` for non-`OfTy` places | weaker |
| `lty_wold` (internal) | the plain bytes for any `lty_forget` place | internal |
| `type_write_place_instr`, `type_write_place_nocell_instr`, `type_memcpy_*_place_instr` | none (stronger through `pctx_wty`) | none |

## 4. Implementation plan

On a dedicated branch (`simplify-res-write`), merged into `memory-model` once at the end.

| stage | content | difficulty |
|---|---|---|
| R1 | `lty_res`: new fields, drop the derivable ones (lemmas `lty_res_size`, `lty_res_wit`, `lty_res_bmask` from the new fields); the 5 instances and `lty_res_impl` | easy (0.5 day) |
| R2 | `type_resolve_place_instr` (new statement; the opened case through `vroot_bacc_gen_olft` + `pctx_olft_movable_guard`, the closer premises from R1), `type_resolve_vroot_instr`; delete `pctx_res` | easy–medium (0.5–1 day) |
| R3 | examples (§1.6), manifest, interface report | easy |
| W1 | make `lty_forget`, `ltype_own_fg`, `ltype_obown_fgw`, `fg_out` available to `place_write.v`: `place_write.v` can import `place_forget.v` (no file imports `place_forget.v`, and `place_forget.v` imports nothing that imports `place_write.v`), or move them to a small file below both (cheaper to rebuild) | easy |
| W2 | access lemmas: `wp_vplace_wacc_own` for `lty_forget`; generalize `wp_vplace_wacc_dead` to any `Owned`-mode hole; the wf and receipt lemmas (§2.3) | medium (1–2 days) |
| W3 | `pctx_wty` (2 constructors), corollaries with the old names, `lty_wres`/`lty_wold`/`lty_wold_resolve`, `wp_vplace_wacc` case split, `wp_write_place`, memcpy proofs | medium (1 day) |
| W4 | `cpd_overwrite_uniq` and the `Uniq`-mode compound case | hard (2–4 days; risk: the cpd protocol's state switch with a reservation) |
| W5 | examples (`pctx_wty_moved_strong` +`done`, a new example: overwrite an unfolded struct holding a box with a reborrowed pointee, and one below a `&uniq`), manifest (`print pctx_wty`, the comment of `:1011`), interface report, `make interface-axioms` for the new examples | easy–medium |
| W6 (optional) | weaker lifetime premise of the write rules (§2.5) | medium |

Until W4 is done, `pctx_wty_keep` would have to carry `pctx_uend K = None ∨ lty_ofty lt`, or
W4 must be finished before the merge. Recommendation: do R1–R3, then W1–W5 with W4 before the
merge, so that the statement has no such disjunct. If W4 turns out unprovable, keep the
disjunct and record why.

## 5. Open decisions

- **D1. The shape of the resolution rule.**
  - (a) No `pctx_res`: the rules `type_resolve_place_instr` (`PctxVRoot K`, `PctxMovable K`,
    `lty_res`) and `type_resolve_vroot_instr`. The allowed places are `pctx_gmovable`, the
    induction on `K` the user asked for.
  - (b) Keep one rule, with
    `pctx_res := pctx_res_root (vroot_res, PHole) | pctx_res_hole (PctxVRoot K, lty_res, S k)`
    and the rule's `PctxMovable K`.

  **Recommendation: (a).** `pctx_res` only stays in (b) to merge the root rule into the hole
  rule.
- **D2. The step count.**
  - (a) Uniform `skipn (S k)` below the root pointer: the owned-path examples get one `Skip`
    more (6 program edits).
  - (b) `skipn (if pctx_owned K then k else S k)`: no example program changes, but a computed
    count in the statement.

  **Recommendation: (a).** Step counts do not matter (the user said so earlier), and it keeps
  the statement uniform.
- **D3. The pattern field of `lty_res`.**
  - (a) The two inclusions (exactly what the closer needs).
  - (b) `lty_pat lt' = lty_pat lt` (simpler; all current instances satisfy it).

  **Recommendation: (a).** Future instances could drop blocked or opened parts. The same
  question for `lty_res_rfn`: equality now (all instances satisfy it; the owned path would
  allow a changed refinement, the closer below `&uniq` needs reservation and metadata
  preservation). Weaken it to those conditions only when an instance needs it.
- **D4. The names of the `pctx_wty` constructors.**
  - (a) New constructors `pctx_wty_keep`/`pctx_wty_retype`, the old names kept as corollaries
    (no change in the 43 example files except the 2 `pctx_wty_moved_strong` uses).
  - (b) The general constructors under the old names `pctx_wty_same`/`pctx_wty_strong` (with
    the premise `lty_forget lt`), the `Moved`/`OfRes` constructors deleted, and every example
    updated (55 + 24 + 24 sites get an extra `lty_forget` goal or a different constructor).

  **Recommendation: (a)**; the corollaries can be removed later.
- **D5. Opened nodes not behind a pointer in an overwritten place.**
  - (a) Allowed (reuse `lty_forget` as is; tokens lost, §2.4).
  - (b) Excluded (a variant of `lty_forget` with `OpenedLty … => False` at the top level, which
    still allows them behind pointers).

  **Recommendation: (a)**, for uniformity with forget; the consequence is documented. (b) only
  avoids a trap, and costs a second predicate.
- **D6. The whole-referent compound case (W4).**
  - (a) Do it before the merge.
  - (b) Ship with the disjunct `pctx_uend K = None ∨ lty_ofty lt` in `pctx_wty_keep`.

  **Recommendation: (a)**, falling back to (b) only if W4 fails.
- **D7 (optional).** Weaken the write rules' lifetime premise (§2.5, W6). **Recommendation:**
  later, separately.

## 6. Soundness notes

- "Anything except `UniqBlocked` not behind a pointer" would be unsound if `ShrBlocked` and
  `RsvBlocked` were not counted as blocked: writing frozen memory breaks the shared references
  at `α`, and writing reserved memory breaks the shared reads allowed during a two-phase
  reservation. With the user's clarification (all three count as blocked) the condition is
  `lty_forget`, which excludes all three. Nothing else needs to be excluded.
- Leaking the contents behind pointers (box pointees, `&uniq` referents with blocked parts,
  opened nodes, unresolved prophecies) is sound. `type_forget_place_instr` (proved, no
  `Admitted`) already does all of it.
- Strong updates stay restricted to owned paths without sums (`pctx_owned K ∧ pctx_nosum K`).
  Below a `&uniq` the lender expects the folded type (the closer's `lty_fold lt' = lty_fold lt`).
  In a sum payload or an opened node the type is fixed by the enclosing node.
- Resolution without the alive premise is as sound as the move rules: the same access, at the
  same positions, with the guard from the outer tokens (F).
- Not proved yet, so a risk: W4 (the cpd state switch with a non-empty reservation). The fallback
  D6 (b) is sound.

No `.v` file and no interface report were changed in this pass, so `design_docs/interface.md`
has no diff. The predicted changes to the report are the rows of §3 marked "shape" (`lty_res`,
`pctx_res`, `type_resolve_place_instr`, `pctx_wty`, `lty_wres`) and the new
`type_resolve_vroot_instr`.

## 7. Implementation (branch `simplify-res-write`) and deviations

Implemented as designed (D1 (a), D2 (a), D3 (a), D4 (a), D5 (a), D6 (a)), with these
differences:

- **`type_resolve_vroot_instr`** takes `lty_wf_to wpos_top lt lt'` (§1.4 wrote
  `pctx_pos PHole`, which is `wpos_top` by definition and does not elaborate without a type
  annotation on `PHole`).
- **One proof for all movable positions.** `type_resolve_place_instr` has no case split: the
  owned path also goes through `vroot_bacc_gen_olft` (its `POwn` case), with the guard
  `pctx_olft_movable_guard`. The local lemma `res_bown_pmeta` (only used by the old owned-path
  case) is deleted.
- **`lty_res` lemmas.** The derivable lemmas `lty_res_size`, `lty_res_wit`, `lty_res_bmask` of
  §4 (R1) are not added: nothing needs them (`lty_res_rfn` is rewritten directly).
- **W1** moved the predicate and the conversions (`lty_forget`, `ltys_forget`, `fg_out`,
  `ltype_own_fg_open`, `ltype_own_fg`, `ltype_obown_fgw`, …) to a new file `typing/lty_forget.v`
  below `place_write.v` and `place_forget.v`. It also has two new lemmas: `lty_forget_nsnode`
  and `ltype_own_forget_sized` (a place that owns its bytes, at a position that is not fat, is
  sized; used for the strong update of a compound place).
- **`lty_wold`** is the old leaf contents for `OfTy ty` and, for any other place,
  `lty_wold_fg lt` (its `Owned`-mode interpretation at an unblocked refinement); the bytes are
  obtained in `lty_wold_resolve` by `ltype_own_fg` (one later credit, the registry of cells), so
  `wp_vplace_wacc` keeps its statement.
- **Accesses** (internal): `wp_vplace_wacc_dead` is generalized to `wp_vplace_wacc_owned` (any
  `lty_forget` place in `Owned` mode, also on owned paths, so the keep case never needs
  `wp_vplace_wacc_own`); `wp_vplace_wacc_own` is only the strong update (no `pctx_wown`); W4 is
  `wp_vplace_wacc_uniq` (in `place_write.v`, not a separate `cpd_overwrite_uniq` in `ltype.v`).
  Besides the compound referents of §2.3 it covers a `ShrLty` referent (the leaf body of its
  folded type, in `Uniq` mode), which §2.3 did not list. `Moved`, `OfRes` and `ResUniqLty`
  are `False` in `Uniq` mode. The compound case unreserves the prophecy of the borrow
  (`cpd_rtok_unreserve`), opens the body with `proph_idx_bor_gen_acc_rebody_guarded` across the
  store, forgets the contents, and closes at the leaf body (`uniq_gbody_triv_close`,
  `uniq_body_from_parts`) at the new value and depths; the outer tokens (`utok`) of the opened
  nodes of the place are dropped. No fallback (D6 (b)) was needed.
- **`pctx_wty_moved_strong`** has no use in the examples (§2.3 counted 2); the lemma is kept
  with the premise `pctx_owned K` (D4 (a)).
- **W5 examples**: `examples/write_compound.v`, `overwrite_box_pair` (an unfolded pair whose
  box field points to a lent pointee, `OwnPtrLty 4 (UniqBlocked i32 α)`, overwritten as a whole
  in an owned place) and `overwrite_uniq_pair` (the whole referent of `&mut (i32, i32)` unfolded
  as a pair, overwritten as a whole). Both are `!assumptions` entries of the manifest.
- **W6 (D7)** is not done: the write rules keep `lctx_lft_alive E L (pctx_alv K lt)`.
